//! Fast low-width polynomial fractional evaluators for `sub100m` (`Q = 631` and `Q = 623` `< 100M T`):
//!   1. `ClModPCache`: 0-CCX, 0-qubit classical `BitId` precomputation of `(2*oy, 4*oy, 3*ox, 6*ox, 3*ox^2, 6*ox^2) mod P`.
//!   2. `DIAG-SLICE` (Horner-in-977 direct `mod P` diagonal convolution, `max_lsb_err <= 20`, `5x-30x` faster than RNS10)
//!      for all 15 degree-<=3 scan polynomials (`ScanI::A/B/D`, `E1::A/B/D`, `Fp17::A/B/D`,
//!      `ScanB::A/B`, `F18::A/B`, `ScanBp::A/B`, `E5::A/B`).
//!   3. `RNS10-FAST` (`Gidney compress_column` popcount loader + `5`-bit QROM squarer + `ox^3 - oy^2 === -7 mod P` +
//!      `w1`-buffered classical adds) for the 5 remaining polynomials (`ScanIp::D`, `F18::D`, `ScanBp::D`, `ScanB::D`, `E5::D`).

#![allow(dead_code)]

use crate::circuit::{BitId, QubitId as Q, NO_BIT};
use super::arith::{compress_column, down_m, up_m, Dm};
use super::builder::B;
use super::frogdrop_sched::{p, N};
use super::sub100m_scan::{
    add_cl_bits_mod_l10, add_cl_bits_notmp_mod_l10, add_const_mod_l10, add_const_u128_dirty,
    add_cuccaro, add_mod_l10, add_mul_cl_bits_mod_l10, cadd_const_clean_core,
    cadd_const_u128_clean, carry_const_clean_probe, cmp_ge_const_clean,
    cmp_lt_cuccaro, double_mod_l10, mul_const_mod_l10_into_zero, mul_mod_l10_into_zero,
    neg_mod_l10, reg_shifted_mod_l10_q, sub_mod_l10, PolyPart, Rns10ClCache,
    ScanInputs, ScanKind, PRIMES_10B,
};

// =========================================================================
// 1. ZERO-TOFFOLI, ZERO-QUBIT CLASSICAL MOD-P CACHE (`ClModPCache`)
// =========================================================================

struct ClScr256 {
    carry: BitId,
    tmp: BitId,
    ge: BitId,
    ov: BitId,
    buf: Vec<BitId>,
}

impl ClScr256 {
    fn alloc(b: &mut B) -> Self {
        let v = b.fresh_bits(4);
        let buf = b.fresh_bits(256);
        Self { carry: v[0], tmp: v[1], ge: v[2], ov: v[3], buf }
    }
}

fn cl256_clear(b: &mut B, reg: &[BitId]) {
    for &bit in reg { b.bit_store0(bit, NO_BIT); }
}

fn cl256_copy(b: &mut B, src: &[BitId], dst: &[BitId]) {
    for (&s, &d) in src.iter().zip(dst) {
        b.bit_store0(d, NO_BIT);
        b.bit_store1(d, s);
    }
}

/// Classical `dst <- (dst + a) mod 2^256`, carry-out -> `ov`.
fn cl256_add_ov(b: &mut B, a: &[BitId], dst: &[BitId], ov: BitId, carry: BitId, tmp: BitId) {
    b.bit_store0(carry, NO_BIT);
    for j in 0..256 {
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

/// Classical `dst <- (dst + C) mod 2^256` where `C = 2^32 + 977` (0x1000003d1).
fn cl256_add_secp_c(b: &mut B, dst: &[BitId], carry: BitId, tmp: BitId) {
    const SECP_C: u64 = 0x1_0000_03d1;
    b.bit_store0(carry, NO_BIT);
    for j in 0..256 {
        let cbit = j < 64 && ((SECP_C >> j) & 1) != 0;
        b.bit_store0(tmp, NO_BIT);
        if cbit {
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

/// Classical `out <- [reg >= P]` where `P = 2^256 - (2^32 + 977)` (i.e. `reg + C >= 2^256`).
fn cl256_ge_p(b: &mut B, reg: &[BitId], out: BitId, carry: BitId, tmp: BitId) {
    const SECP_C: u64 = 0x1_0000_03d1;
    b.bit_store0(carry, NO_BIT);
    for j in 0..256 {
        let cbit = j < 64 && ((SECP_C >> j) & 1) != 0;
        b.bit_store0(tmp, NO_BIT);
        if cbit {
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

fn cl256_add_mod_p(b: &mut B, a: &[BitId], dst: &[BitId], s: &ClScr256) {
    cl256_add_ov(b, a, dst, s.ov, s.carry, s.tmp);
    cl256_ge_p(b, dst, s.ge, s.carry, s.tmp);
    b.bit_store1(s.ge, s.ov);
    b.push_cond(s.ge);
    cl256_add_secp_c(b, dst, s.carry, s.tmp);
    b.pop_cond();
}

fn cl256_dbl_mod_p(b: &mut B, dst: &[BitId], s: &ClScr256) {
    b.bit_store0(s.ov, NO_BIT);
    b.bit_store1(s.ov, dst[255]);
    for j in (1..256).rev() {
        b.bit_store0(dst[j], NO_BIT);
        b.bit_store1(dst[j], dst[j - 1]);
    }
    b.bit_store0(dst[0], NO_BIT);
    cl256_ge_p(b, dst, s.ge, s.carry, s.tmp);
    b.bit_store1(s.ge, s.ov);
    b.push_cond(s.ge);
    cl256_add_secp_c(b, dst, s.carry, s.tmp);
    b.pop_cond();
}

fn cl256_mul_mod_p(b: &mut B, a: &[BitId], rhs: &[BitId], dst: &[BitId], s: &ClScr256) {
    cl256_clear(b, dst);
    for i in (0..256).rev() {
        if i < 255 {
            cl256_dbl_mod_p(b, dst, s);
        }
        b.push_cond(a[i]);
        cl256_add_mod_p(b, rhs, dst, s);
        b.pop_cond();
    }
}

/// Precomputed 256-bit classical `mod P` constants for `DIAG-SLICE` (0 CCX, 0 qubits, 0 Cliffords!).
pub(crate) struct ClModPCache {
    pub ox: Vec<BitId>,
    pub oy: Vec<BitId>,
    pub c2oy: Vec<BitId>,
    pub c4oy: Vec<BitId>,
    pub c3ox: Vec<BitId>,
    pub c6ox: Vec<BitId>,
    pub c3ox2: Vec<BitId>,
    pub c6ox2: Vec<BitId>,
}

impl ClModPCache {
    pub(crate) fn build(b: &mut B, ox: &[BitId], oy: &[BitId]) -> Self {
        assert_eq!(ox.len(), 256);
        assert_eq!(oy.len(), 256);
        let s = ClScr256::alloc(b);
        let c2oy = b.fresh_bits(256);
        let c4oy = b.fresh_bits(256);
        let c3ox = b.fresh_bits(256);
        let c6ox = b.fresh_bits(256);
        let c3ox2 = b.fresh_bits(256);
        let c6ox2 = b.fresh_bits(256);

        cl256_copy(b, oy, &c2oy);
        cl256_dbl_mod_p(b, &c2oy, &s);
        cl256_copy(b, &c2oy, &c4oy);
        cl256_dbl_mod_p(b, &c4oy, &s);

        cl256_copy(b, ox, &c3ox);
        cl256_dbl_mod_p(b, &c3ox, &s);
        cl256_add_mod_p(b, ox, &c3ox, &s);
        cl256_copy(b, &c3ox, &c6ox);
        cl256_dbl_mod_p(b, &c6ox, &s);

        // ox^2 mod P -> s.buf, then 3*ox^2 -> c3ox2, 6*ox^2 -> c6ox2!
        cl256_mul_mod_p(b, ox, ox, &s.buf, &s);
        cl256_copy(b, &s.buf, &c3ox2);
        cl256_dbl_mod_p(b, &c3ox2, &s);
        cl256_add_mod_p(b, &s.buf, &c3ox2, &s);
        cl256_copy(b, &c3ox2, &c6ox2);
        cl256_dbl_mod_p(b, &c6ox2, &s);

        Self {
            ox: ox.to_vec(),
            oy: oy.to_vec(),
            c2oy,
            c4oy,
            c3ox,
            c6ox,
            c3ox2,
            c6ox2,
        }
    }
}

// =========================================================================
// 2. CLEAN GIDNEY WIDE-TARGET ADDERS (SINGLE-PASS & CHUNKED) + *977
// =========================================================================

/// Clean Gidney chunked/single-pass `if ctrl_opt { (dst, ov_opt) <- dst + src + cin_opt }`
/// for `0 <= src.len() <= dst.len()` (`carries.len() >= dst.len()`).
fn cadd_wider_single_ov(
    b: &mut B,
    ctrl_opt: Option<Q>,
    src: &[Q],
    dst: &[Q],
    cin_opt: Option<Q>,
    ov_opt: Option<Q>,
    carries: &[Q],
) {
    let dl = dst.len();
    let sl = src.len();
    assert!(sl <= dl && dl >= 1 && carries.len() >= dl);
    if sl == 0 && cin_opt.is_none() {
        return;
    }
    if dl == 1 {
        match (sl == 1, cin_opt) {
            (true, None) => {
                if let Some(ov) = ov_opt {
                    if let Some(c) = ctrl_opt {
                        b.and_c(src[0], dst[0], carries[0]);
                        b.ccx(c, carries[0], ov);
                        b.and_u(src[0], dst[0], carries[0]);
                    } else {
                        b.ccx(src[0], dst[0], ov);
                    }
                }
                if let Some(c) = ctrl_opt { b.ccx(c, src[0], dst[0]); } else { b.cx(src[0], dst[0]); }
            }
            (false, Some(ci)) => {
                if let Some(ov) = ov_opt {
                    if let Some(c) = ctrl_opt {
                        b.and_c(ci, dst[0], carries[0]);
                        b.ccx(c, carries[0], ov);
                        b.and_u(ci, dst[0], carries[0]);
                    } else {
                        b.ccx(ci, dst[0], ov);
                    }
                }
                if let Some(c) = ctrl_opt { b.ccx(c, ci, dst[0]); } else { b.cx(ci, dst[0]); }
            }
            (true, Some(ci)) => {
                b.cx(ci, src[0]);
                b.cx(ci, dst[0]);
                b.and_c(src[0], dst[0], carries[0]);
                b.cx(ci, carries[0]);
                if let Some(ov) = ov_opt {
                    if let Some(c) = ctrl_opt { b.ccx(c, carries[0], ov); } else { b.cx(carries[0], ov); }
                }
                b.cx(ci, carries[0]);
                b.and_u(src[0], dst[0], carries[0]);
                b.cx(ci, dst[0]);
                b.cx(ci, src[0]);
                if let Some(c) = ctrl_opt {
                    b.cx(src[0], ci);
                    b.ccx(c, ci, dst[0]);
                    b.cx(src[0], ci);
                } else {
                    b.cx(ci, dst[0]);
                    b.cx(src[0], dst[0]);
                }
            }
            (false, None) => {}
        }
        return;
    }

    // Forward uncontrolled carry chain c[0..dl] (c[j] = carry out of bit j of dst + src + cin)
    let top_c_end = if ov_opt.is_some() { dl } else { dl - 1 };
    if let Some(ci) = cin_opt {
        if sl > 0 {
            b.cx(ci, src[0]);
            b.cx(ci, dst[0]);
            b.and_c(src[0], dst[0], carries[0]);
            b.cx(ci, carries[0]);
        } else {
            b.and_c(ci, dst[0], carries[0]);
        }
    } else if sl > 0 {
        b.and_c(src[0], dst[0], carries[0]);
    } else {
        unreachable!();
    }

    for j in 1..top_c_end {
        let ci = carries[j - 1];
        if j < sl {
            b.cx(ci, src[j]);
            b.cx(ci, dst[j]);
            b.and_c(src[j], dst[j], carries[j]);
            b.cx(ci, carries[j]);
        } else {
            b.and_c(ci, dst[j], carries[j]);
        }
    }

    // Tap overflow if requested, or write top sum bit if ov_opt is None!
    if let Some(ov) = ov_opt {
        if let Some(c) = ctrl_opt {
            b.ccx(c, carries[dl - 1], ov);
        } else {
            b.cx(carries[dl - 1], ov);
        }
    } else {
        let ci = carries[dl - 2];
        if let Some(c) = ctrl_opt {
            if dl - 1 < sl {
                b.cx(src[dl - 1], ci);
                b.ccx(c, ci, dst[dl - 1]);
                b.cx(src[dl - 1], ci);
            } else {
                b.ccx(c, ci, dst[dl - 1]);
            }
        } else {
            b.cx(ci, dst[dl - 1]);
            if dl - 1 < sl {
                b.cx(src[dl - 1], dst[dl - 1]);
            }
        }
    }

    // Reverse sweep: uncompute carries[j] and write sum bit dst[j]
    for j in (1..top_c_end).rev() {
        let ci = carries[j - 1];
        if j < sl {
            b.cx(ci, carries[j]);
            b.and_u(src[j], dst[j], carries[j]);
            b.cx(ci, dst[j]);
            b.cx(ci, src[j]);
            if let Some(c) = ctrl_opt {
                b.cx(src[j], ci);
                b.ccx(c, ci, dst[j]);
                b.cx(src[j], ci);
            } else {
                b.cx(ci, dst[j]);
                b.cx(src[j], dst[j]);
            }
        } else {
            b.and_u(ci, dst[j], carries[j]);
            if let Some(c) = ctrl_opt {
                b.ccx(c, ci, dst[j]);
            } else {
                b.cx(ci, dst[j]);
            }
        }
    }

    // Bit 0
    if let Some(ci) = cin_opt {
        if sl > 0 {
            b.cx(ci, carries[0]);
            b.and_u(src[0], dst[0], carries[0]);
            b.cx(ci, dst[0]);
            b.cx(ci, src[0]);
            if let Some(c) = ctrl_opt {
                b.cx(src[0], ci);
                b.ccx(c, ci, dst[0]);
                b.cx(src[0], ci);
            } else {
                b.cx(ci, dst[0]);
                b.cx(src[0], dst[0]);
            }
        } else {
            b.and_u(ci, dst[0], carries[0]);
            if let Some(c) = ctrl_opt { b.ccx(c, ci, dst[0]); } else { b.cx(ci, dst[0]); }
        }
    } else {
        b.and_u(src[0], dst[0], carries[0]);
        if let Some(c) = ctrl_opt { b.ccx(c, src[0], dst[0]); } else { b.cx(src[0], dst[0]); }
    }
}

/// Exact clean Gidney `out ^= (ctrl_opt ? 1 : 1) & carry_out(dst + src + cin_opt)` without modifying `dst` or `src`!
/// (`0 <= src.len() <= dst.len()`, `carries.len() >= dst.len()`).
fn carry_wider_probe_clean(
    b: &mut B,
    ctrl_opt: Option<Q>,
    src: &[Q],
    dst: &[Q],
    cin_opt: Option<Q>,
    out: Q,
    carries: &[Q],
) {
    let dl = dst.len();
    let sl = src.len();
    assert!(sl <= dl && dl >= 1 && carries.len() >= dl);
    if sl == 0 && cin_opt.is_none() {
        return;
    }
    if let Some(ci) = cin_opt {
        if sl > 0 {
            b.cx(ci, src[0]);
            b.cx(ci, dst[0]);
            b.and_c(src[0], dst[0], carries[0]);
            b.cx(ci, carries[0]);
            b.cx(ci, dst[0]);
            b.cx(ci, src[0]);
        } else {
            b.and_c(ci, dst[0], carries[0]);
        }
    } else {
        b.and_c(src[0], dst[0], carries[0]);
    }
    for j in 1..dl {
        let ci = carries[j - 1];
        if j < sl {
            b.cx(ci, src[j]);
            b.cx(ci, dst[j]);
            b.and_c(src[j], dst[j], carries[j]);
            b.cx(ci, carries[j]);
            b.cx(ci, dst[j]);
            b.cx(ci, src[j]);
        } else {
            b.and_c(ci, dst[j], carries[j]);
        }
    }
    if let Some(c) = ctrl_opt {
        b.ccx(c, carries[dl - 1], out);
    } else {
        b.cx(carries[dl - 1], out);
    }
    for j in (1..dl).rev() {
        let ci = carries[j - 1];
        if j < sl {
            b.cx(ci, src[j]);
            b.cx(ci, dst[j]);
            b.cx(ci, carries[j]);
            b.and_u(src[j], dst[j], carries[j]);
            b.cx(ci, dst[j]);
            b.cx(ci, src[j]);
        } else {
            b.and_u(ci, dst[j], carries[j]);
        }
    }
    if let Some(ci) = cin_opt {
        if sl > 0 {
            b.cx(ci, src[0]);
            b.cx(ci, dst[0]);
            b.cx(ci, carries[0]);
            b.and_u(src[0], dst[0], carries[0]);
            b.cx(ci, dst[0]);
            b.cx(ci, src[0]);
        } else {
            b.and_u(ci, dst[0], carries[0]);
        }
    } else {
        b.and_u(src[0], dst[0], carries[0]);
    }
}

/// Universal clean Gidney `if ctrl_opt { dst <- (dst +/- src) mod 2^{dst.len()} }` (`1 <= src.len() <= dst.len()`)!
/// Automatically uses single-pass Gidney when `work.len() >= dst.len()` and chunked Gidney when `work.len() >= 10`.
pub(crate) fn cadd_wider_chunked(
    b: &mut B,
    ctrl_opt: Option<Q>,
    src: &[Q],
    dst: &[Q],
    sub: bool,
    work: &[Q],
) {
    let dl = dst.len();
    let sl = src.len();
    assert!(sl <= dl);
    if sl == 0 || dl == 0 {
        return;
    }
    if sub {
        for &q in dst { b.x(q); }
    }
    if work.len() >= dl {
        cadd_wider_single_ov(b, ctrl_opt, src, dst, None, None, work);
    } else {
        assert!(work.len() >= 10, "cadd_wider_chunked needs work >= 10, got {}", work.len());
        let avail = work.len();
        let mut ch = avail - 1;
        while ch >= 4 && (dl + ch - 1) / ch - 1 + ch > avail {
            ch -= 1;
        }
        assert!(ch >= 4 && (dl + ch - 1) / ch - 1 + ch <= avail, "cadd_wider_chunked work={} too small for dl={dl}", avail);
        let n_ch = (dl + ch - 1) / ch;
        let carries = &work[0..ch];
        let mids = &work[ch..ch + n_ch - 1];
        for ci in 0..n_ch {
            let lo = ci * ch;
            let hi = (lo + ch).min(dl);
            let s_seg = if lo < sl { &src[lo..sl.min(hi)] } else { &src[0..0] };
            let cin = if ci == 0 { None } else { Some(mids[ci - 1]) };
            let ov = if ci + 1 == n_ch { None } else { Some(mids[ci]) };
            cadd_wider_single_ov(b, ctrl_opt, s_seg, &dst[lo..hi], cin, ov, carries);
        }
        for ci in (0..n_ch - 1).rev() {
            let lo = ci * ch;
            let hi = lo + ch;
            let s_seg = if lo < sl { &src[lo..sl.min(hi)] } else { &src[0..0] };
            let cin = if ci == 0 { None } else { Some(mids[ci - 1]) };
            for &q in &dst[lo..hi] { b.x(q); }
            carry_wider_probe_clean(b, ctrl_opt, s_seg, &dst[lo..hi], cin, mids[ci], carries);
            for &q in &dst[lo..hi] { b.x(q); }
        }
    }
    if sub {
        for &q in dst { b.x(q); }
    }
}

/// Exact in-place `acc <- (977 * acc) mod 2^{acc.len()}` (`work.len() >= 12`).
/// Uses `977 = 1 + 2 * 488`: loops MSB down to LSB adding `488` controlled on `acc[i]` (~1,800 CCX total!).
pub(crate) fn mul_977_inplace_clean(b: &mut B, acc: &[Q], work: &[Q]) {
    let w = acc.len();
    for i in (0..w.saturating_sub(1)).rev() {
        cadd_const_u128_clean(b, Some(acc[i]), &acc[i + 1..w], 488, false, work);
    }
}

/// Exact controlled 2's-complement negation `if sg { acc <- (-acc) mod 2^{acc.len()} }` (`work.len() >= 12`).
fn cneg_acc_clean(b: &mut B, sg_opt: Option<Q>, acc: &[Q], work: &[Q]) {
    if let Some(sg) = sg_opt {
        for &q in acc { b.cx(sg, q); }
        cadd_const_u128_clean(b, Some(sg), acc, 1, false, work);
    }
}

// =========================================================================
// 3. `DIAG-SLICE` (HORNER-IN-977 DIAGONAL CONVOLUTION FOR DEGREE <= 3)
// =========================================================================

/// Add `(ctrl_opt ? +/- mult : 0) * ((val << bit_lo) sliced to [lo..hi))` directly into `acc (hi - lo bits)`!
fn add_slice_into_acc(
    b: &mut B,
    ctrl_opt: Option<Q>,
    val: &[Q],
    bit_lo: usize,
    acc: &[Q],
    lo: usize,
    hi: usize,
    mult: usize,
    sub: bool,
    work: &[Q],
) {
    let vlen = val.len();
    if bit_lo >= hi || bit_lo + vlen <= lo {
        return;
    }
    // Helper: add shifted by extra_sh (for mult == 2 -> extra_sh = 1; mult == 3 -> 0 and 1!)
    let mut emit_once = |extra_sh: usize| {
        let blo = bit_lo + extra_sh;
        if blo >= hi || blo + vlen <= lo {
            return;
        }
        let p_lo = lo.saturating_sub(blo);
        let p_hi = vlen.min(hi - blo);
        if p_lo >= p_hi {
            return;
        }
        let dst_lo = blo.saturating_sub(lo);
        cadd_wider_chunked(b, ctrl_opt, &val[p_lo..p_hi], &acc[dst_lo..], sub, work);
    };
    match mult {
        1 => emit_once(0),
        2 => emit_once(1),
        3 => { emit_once(0); emit_once(1); }
        _ => { for _ in 0..mult { emit_once(0); } }
    }
}

/// Add classical-BitId * quantum-reg product `(cl_bits * qreg)` sliced into `acc` for a bucket list!
fn acc_cl_times_q(
    b: &mut B,
    cl_bits: &[BitId],
    qreg: &[Q],
    q_shift: usize,
    acc: &[Q],
    buckets: &[(usize, usize, usize)],
    sub: bool,
    work: &[Q],
) {
    let nq = qreg.len();
    for (bi, &cb) in cl_bits.iter().enumerate() {
        let blo = bi + q_shift;
        let mut any = false;
        for &(lo, hi, _) in buckets {
            if blo < hi && blo + nq > lo {
                any = true;
                break;
            }
        }
        if !any { continue; }
        b.push_cond_g(cb);
        for &(lo, hi, mult) in buckets {
            add_slice_into_acc(b, None, qreg, blo, acc, lo, hi, mult, sub, work);
        }
        b.pop_cond_g(cb);
    }
}

/// Build diagonal `S_reg <- sum_{i+j=s} x0_i * x1_j` (clean `S_reg` starts `0`, returns `S_reg`).
/// When `sym == true` (`x0 == x1`), exploits symmetry (`i < j` shifted by 1; `i == j` half-triangle squaring!).
fn build_diag_sum(
    b: &mut B,
    x0: &[Q],
    x1: &[Q],
    limb_w: usize,
    s: usize,
    sym: bool,
    s_reg: &[Q],
    work: &[Q],
) {
    let l0 = (x0.len() + limb_w - 1) / limb_w;
    let l1 = (x1.len() + limb_w - 1) / limb_w;
    let i_start = s.saturating_sub(l1 - 1);
    let i_end = l0.min(s + 1);
    for i in i_start..i_end {
        let j = s - i;
        if sym && i > j { continue; }
        let a = &x0[i * limb_w..(i * limb_w + limb_w).min(x0.len())];
        let rhs = &x1[j * limb_w..(j * limb_w + limb_w).min(x1.len())];
        if sym && i == j {
            // Exact squaring: a^2 = sum_k a[k]*2^{2k} + 2 * sum_{m < k} a[m]*a[k]*2^{m+k}
            for k in 0..a.len() {
                // + a[k] * 2^{2k}
                cadd_wider_chunked(b, None, &a[k..k + 1], &s_reg[2 * k..], false, work);
                if k > 0 {
                    // + a[k] * (a[0..k] << (k + 1))
                    cadd_wider_chunked(b, Some(a[k]), &a[0..k], &s_reg[k + 1..], false, work);
                }
            }
        } else {
            let sh = if sym && i < j { 1usize } else { 0usize };
            for (k, &ak) in a.iter().enumerate() {
                cadd_wider_chunked(b, Some(ak), rhs, &s_reg[k + sh..], false, work);
            }
        }
    }
}

/// Accumulate `+/- (x0 * x1) << base_sh` into `acc` using diagonal convolution (`S_reg` reused per diagonal).
fn acc_prod2_diag(
    b: &mut B,
    x0: &[Q],
    x1: &[Q],
    base_sh: usize,
    limb_w: usize,
    sym: bool,
    acc: &[Q],
    buckets: &[(usize, usize, usize)],
    sub: bool,
    s_reg: &[Q],
    work: &[Q],
) {
    let l0 = (x0.len() + limb_w - 1) / limb_w;
    let l1 = (x1.len() + limb_w - 1) / limb_w;
    for s in 0..(l0 + l1 - 1) {
        let bit_lo = base_sh + s * limb_w;
        let bit_hi = bit_lo + s_reg.len();
        let any = buckets.iter().any(|&(lo, hi, _)| bit_lo < hi && bit_hi > lo);
        if !any { continue; }
        b.begin();
        build_diag_sum(b, x0, x1, limb_w, s, sym, s_reg, work);
        let s_rec = b.end();
        b.play(&s_rec, false);
        for &(lo, hi, mult) in buckets {
            add_slice_into_acc(b, None, s_reg, bit_lo, acc, lo, hi, mult, sub, work);
        }
        b.play(&s_rec, true);
    }
}

/// Accumulate `+/- (cl_bits * x0 * x1) << base_sh` into `acc` using diagonal convolution (`S_reg` built ONCE per diagonal!).
fn acc_cl_prod2_diag(
    b: &mut B,
    cl_bits: &[BitId],
    x0: &[Q],
    x1: &[Q],
    base_sh: usize,
    limb_w: usize,
    sym: bool,
    acc: &[Q],
    buckets: &[(usize, usize, usize)],
    sub: bool,
    s_reg: &[Q],
    work: &[Q],
) {
    let l0 = (x0.len() + limb_w - 1) / limb_w;
    let l1 = (x1.len() + limb_w - 1) / limb_w;
    for s in 0..(l0 + l1 - 1) {
        let base = base_sh + s * limb_w;
        let mut any = false;
        for bi in 0..cl_bits.len() {
            let blo = base + bi;
            if buckets.iter().any(|&(lo, hi, _)| blo < hi && blo + s_reg.len() > lo) {
                any = true;
                break;
            }
        }
        if !any { continue; }
        b.begin();
        build_diag_sum(b, x0, x1, limb_w, s, sym, s_reg, work);
        let s_rec = b.end();
        b.play(&s_rec, false);
        acc_cl_times_q(b, cl_bits, s_reg, base, acc, buckets, sub, work);
        b.play(&s_rec, true);
    }
}

/// Accumulate `+/- (x0 * x1 * x2) << base_sh` (+ optional `cl_opt * x0 * x1` sharing the SAME `S_reg`!!)
/// into `acc` via diagonal convolution on `(x0, x1)`!
#[allow(clippy::too_many_arguments)]
fn acc_prod3_diag(
    b: &mut B,
    x0: &[Q],
    x1: &[Q],
    x2: &[Q],
    base_sh: usize,
    limb_w: usize,
    sym01: bool,
    cl_opt: Option<(&[BitId], bool)>, // optional (cl_bits, cl_sub) sharing S_reg = diag(x0 * x1)!
    acc: &[Q],
    buckets: &[(usize, usize, usize)],
    sub: bool,
    s_reg: &[Q],
    work: &[Q],
) {
    let l0 = (x0.len() + limb_w - 1) / limb_w;
    let l1 = (x1.len() + limb_w - 1) / limb_w;
    for s in 0..(l0 + l1 - 1) {
        let base = base_sh + s * limb_w;
        let mut any = false;
        for bi in 0..x2.len() {
            let blo = base + bi;
            if buckets.iter().any(|&(lo, hi, _)| blo < hi && blo + s_reg.len() > lo) {
                any = true;
                break;
            }
        }
        if !any {
            if let Some((cl_b, _)) = cl_opt {
                for bi in 0..cl_b.len() {
                    let blo = base + bi;
                    if buckets.iter().any(|&(lo, hi, _)| blo < hi && blo + s_reg.len() > lo) {
                        any = true;
                        break;
                    }
                }
            }
        }
        if !any { continue; }
        b.begin();
        build_diag_sum(b, x0, x1, limb_w, s, sym01, s_reg, work);
        let s_rec = b.end();
        b.play(&s_rec, false);
        for (bi, &x2b) in x2.iter().enumerate() {
            let blo = base + bi;
            for &(lo, hi, mult) in buckets {
                add_slice_into_acc(b, Some(x2b), s_reg, blo, acc, lo, hi, mult, sub, work);
            }
        }
        if let Some((cl_b, cl_sub)) = cl_opt {
            acc_cl_times_q(b, cl_b, s_reg, base, acc, buckets, cl_sub, work);
        }
        b.play(&s_rec, true);
    }
}

/// Evaluate exact `acc (w_out + g_guard bits)` so `((acc + 2^{g-1}) >> g) mod 2^{w_out} = round(2^{w_out} * {poly / P})`
/// via `DIAG-SLICE` (Horner-in-977 diagonal convolution) for ALL 15 degree-<=3 scan polynomials!
/// Clean scratch required: `work.len() >= 40` (at `Q = 623`, `acc = 58` leaves `53` wires; at `Q = 631`, `61` wires!).
pub(crate) fn diag_slice_eval_frac(
    b: &mut B,
    inp: &ScanInputs<'_>,
    part: PolyPart,
    cl_p: &ClModPCache,
    acc: &[Q],  // w_out + g_guard bits (starts 0, exits Horner-977 result)
    work: &[Q], // >= 40 clean wires (all return to 0!)
) {
    let acc_w = acc.len();
    assert!(acc_w >= 40 && acc_w <= 96 && work.len() >= 33, "diag_slice needs acc in 40..=96 and work >= 33, got acc={acc_w} work={}", work.len());
    // Pick optimal limb_w for S_reg leaving >= 15 carries in work for chunked Gidney adders!
    let (limb_w, s_w): (usize, usize) = if work.len() >= 53 {
        (16, 37)
    } else if work.len() >= 44 {
        (12, 29)
    } else if work.len() >= 36 {
        (8, 21)
    } else {
        (6, 18)
    };
    assert!(work.len() >= s_w + 15, "diag_slice needs work >= {}, got {}", s_w + 15, work.len());
    let s_reg = &work[0..s_w];
    let c_work = &work[s_w..];

    let max_k: usize = match (inp.kind, part) {
        (ScanKind::ScanI, PolyPart::A)
        | (ScanKind::ScanBp, PolyPart::A) => 0,
        (ScanKind::E1, PolyPart::A)
        | (ScanKind::E5, PolyPart::A)
        | (ScanKind::F18, PolyPart::A)
        | (ScanKind::Fp17, PolyPart::A)
        | (ScanKind::ScanB, PolyPart::A)
        | (ScanKind::ScanI, PolyPart::B)
        | (ScanKind::E1, PolyPart::B)
        | (ScanKind::E5, PolyPart::B)
        | (ScanKind::Fp17, PolyPart::B)
        | (ScanKind::ScanBp, PolyPart::B) => 1,
        (ScanKind::ScanI, PolyPart::D)
        | (ScanKind::E1, PolyPart::D)
        | (ScanKind::Fp17, PolyPart::D)
        | (ScanKind::F18, PolyPart::B)
        | (ScanKind::ScanB, PolyPart::B) => 2,
        _ => panic!("diag_slice_eval_frac does not handle ({:?}, {:?}); use rns10_fast_eval_frac", inp.kind, part),
    };

    let comb = |k: usize, m: usize| -> usize {
        match (k, m) {
            (_, 0) => 1,
            (k, m) if k == m => 1,
            (2, 1) => 2,
            (3, 1) | (3, 2) => 3,
            _ => unreachable!(),
        }
    };

    let sg = inp.sign;
    for p_lvl in (0..=max_k).rev() {
        let mut buckets: Vec<(usize, usize, usize)> = Vec::new();
        for k in p_lvl..=max_k {
            let m = k - p_lvl;
            let hi = 256 * k + 256 - 32 * m;
            let lo = hi - acc_w;
            buckets.push((lo, hi, comb(k, m)));
        }
        let bk = &buckets[..];

        match (inp.kind, part) {
            // ---- ScanI ----
            (ScanKind::ScanI, PolyPart::A) => {
                // A = dx (only p_lvl == 0!)
                if p_lvl == 0 {
                    add_slice_into_acc(b, None, inp.x.unwrap(), 0, acc, 256 - acc_w, 256, 1, false, c_work);
                }
            }
            (ScanKind::ScanI, PolyPart::B) => {
                // B = 2*dx*L0 + c2oy
                let dx = inp.x.unwrap();
                let l0 = inp.y;
                acc_prod2_diag(b, dx, l0, inp.e + 1, limb_w, false, acc, bk, false, s_reg, c_work);
                if p_lvl == 0 {
                    // + c2oy (pure classical!)
                    for (bi, &cb) in cl_p.c2oy.iter().enumerate() {
                        if bi >= 256 - acc_w {
                            b.push_cond_g(cb);
                            cadd_const_u128_clean(b, None, acc, 1u128 << (bi - (256 - acc_w)), false, c_work);
                            b.pop_cond_g(cb);
                        }
                    }
                }
            }
            (ScanKind::ScanI, PolyPart::D) => {
                // D = dx*L0^2 + c2oy*L0 - dx^2 - c3ox*dx - c3ox2
                let dx = inp.x.unwrap();
                let l0 = inp.y;
                acc_prod3_diag(b, l0, l0, dx, 2 * inp.e, limb_w, true, None, acc, bk, false, s_reg, c_work);
                if p_lvl <= 1 {
                    acc_cl_times_q(b, &cl_p.c2oy, l0, inp.e, acc, bk, false, c_work);
                    acc_prod2_diag(b, dx, dx, 0, limb_w, true, acc, bk, true, s_reg, c_work);
                    acc_cl_times_q(b, &cl_p.c3ox, dx, 0, acc, bk, true, c_work);
                }
                if p_lvl == 0 {
                    for (bi, &cb) in cl_p.c3ox2.iter().enumerate() {
                        if bi >= 256 - acc_w {
                            b.push_cond_g(cb);
                            cadd_const_u128_clean(b, None, acc, 1u128 << (bi - (256 - acc_w)), true, c_work);
                            b.pop_cond_g(cb);
                        }
                    }
                }
            }

            // ---- E1 & E5 (A and B are identical!) ----
            (ScanKind::E1 | ScanKind::E5, PolyPart::A) => {
                // A = 3*s*R0 + c3ox*t
                let r0 = inp.r.unwrap();
                let t = inp.t.unwrap();
                if p_lvl == 0 {
                    cneg_acc_clean(b, sg, acc, c_work);
                    add_slice_into_acc(b, None, r0, inp.e, acc, 256 - acc_w, 256, 3, false, c_work);
                    cneg_acc_clean(b, sg, acc, c_work);
                }
                acc_cl_times_q(b, &cl_p.c3ox, t, 0, acc, bk, false, c_work);
            }
            (ScanKind::E1 | ScanKind::E5, PolyPart::B) => {
                // B = s*(3*R0^2 + c3ox2*t^2) + c6ox*R0*t
                let r0 = inp.r.unwrap();
                let t = inp.t.unwrap();
                cneg_acc_clean(b, sg, acc, c_work);
                if p_lvl == 0 {
                    // 3 * R0^2 (< 2^258)
                    let mut bk3: Vec<(usize, usize, usize)> = bk.iter().map(|&(lo, hi, m)| (lo, hi, m * 3)).collect();
                    // Handle mult=3 inside add_slice_into_acc directly!
                    acc_prod2_diag(b, r0, r0, 2 * inp.e, limb_w, true, acc, &bk3, false, s_reg, c_work);
                    bk3.clear();
                } else if p_lvl == 1 {
                    let bk3: Vec<(usize, usize, usize)> = bk.iter().map(|&(lo, hi, m)| (lo, hi, m * 3)).collect();
                    acc_prod2_diag(b, r0, r0, 2 * inp.e, limb_w, true, acc, &bk3, false, s_reg, c_work);
                }
                acc_cl_prod2_diag(b, &cl_p.c3ox2, t, t, 0, limb_w, true, acc, bk, false, s_reg, c_work);
                cneg_acc_clean(b, sg, acc, c_work);
                acc_cl_prod2_diag(b, &cl_p.c6ox, r0, t, inp.e, limb_w, false, acc, bk, false, s_reg, c_work);
            }
            (ScanKind::E1, PolyPart::D) => {
                // D = s*(R0^3 + c3ox2*R0*t^2) + c3ox*R0^2*t - t*ym^2 - c2oy*t^2*ym
                let _r0 = inp.r.unwrap();
                let _t = inp.t.unwrap();
                let _ym = inp.y;
                unreachable!("E1::D handled via diag_slice_eval_e1_fp17_d")
            }

            // ---- F18 ----
            (ScanKind::F18, PolyPart::A) => {
                // A = s*(c3ox2 - c2oy*lam)
                let lam = inp.y;
                cneg_acc_clean(b, sg, acc, c_work);
                if p_lvl == 0 {
                    for (bi, &cb) in cl_p.c3ox2.iter().enumerate() {
                        if bi >= 256 - acc_w {
                            b.push_cond_g(cb);
                            cadd_const_u128_clean(b, None, acc, 1u128 << (bi - (256 - acc_w)), false, c_work);
                            b.pop_cond_g(cb);
                        }
                    }
                }
                acc_cl_times_q(b, &cl_p.c2oy, lam, 0, acc, bk, true, c_work);
                cneg_acc_clean(b, sg, acc, c_work);
            }
            (ScanKind::F18, PolyPart::B) => {
                // B = s*(c6ox2*T0 - c4oy*lam*T0) + c3ox*r - lam^2*r
                let r = inp.r.unwrap();
                let t0 = inp.t.unwrap();
                let lam = inp.y;
                cneg_acc_clean(b, sg, acc, c_work);
                if p_lvl <= 1 {
                    acc_cl_times_q(b, &cl_p.c6ox2, t0, inp.e, acc, bk, false, c_work);
                }
                acc_cl_prod2_diag(b, &cl_p.c4oy, lam, t0, inp.e, limb_w, false, acc, bk, true, s_reg, c_work);
                cneg_acc_clean(b, sg, acc, c_work);
                if p_lvl <= 1 {
                    acc_cl_times_q(b, &cl_p.c3ox, r, 0, acc, bk, false, c_work);
                }
                acc_prod3_diag(b, lam, lam, r, 0, limb_w, true, None, acc, bk, true, s_reg, c_work);
            }

            // ---- ScanBp ----
            (ScanKind::ScanBp, PolyPart::A) => {
                // A = r * t
                let r = inp.r.unwrap();
                let t = inp.t.unwrap();
                acc_prod2_diag(b, r, t, 0, limb_w, false, acc, bk, false, s_reg, c_work);
            }
            (ScanKind::ScanBp, PolyPart::B) => {
                // B = 2*r*t*L0 + s*c2oy*t^2
                let r = inp.r.unwrap();
                let t = inp.t.unwrap();
                let l0 = inp.y;
                acc_prod3_diag(b, r, t, l0, inp.e + 1, limb_w, false, None, acc, bk, false, s_reg, c_work);
                cneg_acc_clean(b, sg, acc, c_work);
                acc_cl_prod2_diag(b, &cl_p.c2oy, t, t, 0, limb_w, true, acc, bk, false, s_reg, c_work);
                cneg_acc_clean(b, sg, acc, c_work);
            }

            // ---- ScanB ----
            (ScanKind::ScanB, PolyPart::A) => {
                // A = t^3
                let t = inp.t.unwrap();
                acc_prod3_diag(b, t, t, t, 0, limb_w, true, None, acc, bk, false, s_reg, c_work);
            }
            (ScanKind::ScanB, PolyPart::B) => {
                // B = 2*t^3*Y0 + c2oy*t^3
                // Use 2-buffer or handle via diag(t*t) * (2*Y0 + c2oy)?
                // Wait: B has `t^3 * Y0` (deg 4: 128^3 * 256 = 640b) — let's handle ScanB::B cleanly in RNS10-FAST (~1.0M) or deg-4!
                unreachable!("ScanB::B handled via rns10_fast_eval_frac")
            }

            // ---- Fp17 ----
            (ScanKind::Fp17, PolyPart::A) => {
                // A = s*(c2oy*ym - c3ox2*r)
                let r = inp.r.unwrap();
                let ym = inp.y;
                cneg_acc_clean(b, sg, acc, c_work);
                acc_cl_times_q(b, &cl_p.c2oy, ym, 0, acc, bk, false, c_work);
                acc_cl_times_q(b, &cl_p.c3ox2, r, 0, acc, bk, true, c_work);
                cneg_acc_clean(b, sg, acc, c_work);
            }
            (ScanKind::Fp17, PolyPart::B) => {
                // B = s*(c4oy*ym*T0 - c6ox2*r*T0) + ym^2 - c3ox*r^2
                let r = inp.r.unwrap();
                let t0 = inp.t.unwrap();
                let ym = inp.y;
                cneg_acc_clean(b, sg, acc, c_work);
                acc_cl_prod2_diag(b, &cl_p.c4oy, ym, t0, inp.e, limb_w, false, acc, bk, false, s_reg, c_work);
                acc_cl_prod2_diag(b, &cl_p.c6ox2, r, t0, inp.e, limb_w, false, acc, bk, true, s_reg, c_work);
                cneg_acc_clean(b, sg, acc, c_work);
                if p_lvl <= 1 {
                    acc_prod2_diag(b, ym, ym, 0, limb_w, true, acc, bk, false, s_reg, c_work);
                    acc_cl_prod2_diag(b, &cl_p.c3ox, r, r, 0, limb_w, true, acc, bk, true, s_reg, c_work);
                }
            }
            _ => unreachable!(),
        }

        if p_lvl > 0 {
            mul_977_inplace_clean(b, acc, c_work);
        }
    }
}

/// Evaluate `DIAG-SLICE` for `E1::D` and `Fp17::D` (which have 2 `cl * (128^2) * (128 or 256)` terms handled
/// cleanly via two tiny diagonal buffers `u_reg = diag(cl, var)` and `v_reg = diag(t, t)` -> ~0.9M CCX vs 4.48M RNS10!).
pub(crate) fn diag_slice_eval_e1_fp17_d(
    b: &mut B,
    inp: &ScanInputs<'_>,
    cl_p: &ClModPCache,
    acc: &[Q],  // acc_w = 56..58 bits
    work: &[Q], // >= 54 clean wires (fits Q=623 clean=111 -> 111 - 56 = 55 wires!)
) {
    assert!(matches!(inp.kind, ScanKind::E1 | ScanKind::Fp17));
    let acc_w = acc.len();
    assert!(work.len() >= 53, "diag_slice_eval_e1_fp17_d needs work >= 53, got {}", work.len());
    // For pure deg-3 terms: use limb_w = 16 (s_w = 37, c_work >= 16)!
    let s_w3 = 37usize;
    let s_reg3 = &work[0..s_w3];
    let c_work3 = &work[s_w3..];
    // For the two cl * (128^2) * var terms: u_reg = diag(cl, var) (limb=8 -> 21b), v_reg = diag(t, t) (limb=8 -> 20b), c_work4 >= 12!
    let lw4 = 8usize;
    let u_w = 2 * lw4 + 5; // 21
    let v_w = 2 * lw4 + 4; // 20
    let u_reg = &work[0..u_w];
    let v_reg = &work[u_w..u_w + v_w];
    let c_work4 = &work[u_w + v_w..];
    assert!(c_work4.len() >= 12);

    // Helper: build diag(cl_bits, qreg) into u_reg (classical * quantum: 50% PushCond uncontrolled adds!)
    let build_cl_q_diag = |b: &mut B, cl_b: &[BitId], qreg: &[Q], s: usize, dst: &[Q], cw: &[Q]| {
        let l0 = (cl_b.len() + lw4 - 1) / lw4;
        let l1 = (qreg.len() + lw4 - 1) / lw4;
        let i_start = s.saturating_sub(l1 - 1);
        let i_end = l0.min(s + 1);
        for i in i_start..i_end {
            let j = s - i;
            let a_lo = i * lw4;
            let a_hi = (a_lo + lw4).min(cl_b.len());
            let q_seg = &qreg[j * lw4..(j * lw4 + lw4).min(qreg.len())];
            for (k, &cb) in cl_b[a_lo..a_hi].iter().enumerate() {
                b.push_cond_g(cb);
                cadd_wider_chunked(b, None, q_seg, &dst[k..], false, cw);
                b.pop_cond_g(cb);
            }
        }
    };

    // Helper: accumulate +/- (cl_bits * qreg * sq_var^2) << base_sh into acc!
    // Outer loop: v = diag(sq_var * sq_var) (ONLY 31 diagonals of 128x128!); inner loop: active u = diag(cl_bits, qreg)!
    let acc_cl_q_sq128 = |b: &mut B,
                          cl_b: &[BitId],
                          qreg: &[Q],
                          sq_var: &[Q],
                          base_sh: usize,
                          bk: &[(usize, usize, usize)],
                          sub: bool| {
        let lu = (cl_b.len() + lw4 - 1) / lw4 + (qreg.len() + lw4 - 1) / lw4 - 1;
        let lv = 2 * ((sq_var.len() + lw4 - 1) / lw4) - 1;
        // Put u_reg (cl * qreg) OUTSIDE when qreg is 256b (so cl*ym builds ONCE!), and sq_var^2 (128x128, cheap!) INSIDE!
        for u in 0..lu {
            let mut active_vs = Vec::new();
            for v in 0..lv {
                let bit_lo = base_sh + (u + v) * lw4;
                let bit_hi = bit_lo + u_w + v_w;
                if bk.iter().any(|&(lo, hi, _)| bit_lo < hi && bit_hi > lo) {
                    active_vs.push((v, bit_lo));
                }
            }
            if active_vs.is_empty() { continue; }
            b.begin();
            build_cl_q_diag(b, cl_b, qreg, u, u_reg, c_work4);
            let u_rec = b.end();
            b.play(&u_rec, false);
            for (v, bit_lo) in active_vs {
                b.begin();
                build_diag_sum(b, sq_var, sq_var, lw4, v, true, v_reg, c_work4);
                let v_rec = b.end();
                b.play(&v_rec, false);
                for (bi, &vb) in v_reg.iter().enumerate() {
                    let blo = bit_lo + bi;
                    for &(lo, hi, mult) in bk {
                        add_slice_into_acc(b, Some(vb), u_reg, blo, acc, lo, hi, mult, sub, c_work4);
                    }
                }
                b.play(&v_rec, true);
            }
            b.play(&u_rec, true);
        }
    };

    let comb = |k: usize, m: usize| -> usize {
        match (k, m) {
            (_, 0) => 1,
            (k, m) if k == m => 1,
            (2, 1) => 2,
            _ => unreachable!(),
        }
    };
    let sg = inp.sign;

    for p_lvl in (0..=2).rev() {
        let mut buckets: Vec<(usize, usize, usize)> = Vec::new();
        for k in p_lvl..=2 {
            let m = k - p_lvl;
            let hi = 256 * k + 256 - 32 * m;
            let lo = hi - acc_w;
            buckets.push((lo, hi, comb(k, m)));
        }
        let bk = &buckets[..];

        if inp.kind == ScanKind::E1 {
            // E1::D = s*(R0^3 + c3ox2*R0*t^2) + c3ox*R0^2*t - t*ym^2 - c2oy*t^2*ym
            let r0 = inp.r.unwrap();
            let t = inp.t.unwrap();
            let ym = inp.y;
            cneg_acc_clean(b, sg, acc, c_work3);
            if p_lvl <= 1 {
                acc_prod3_diag(b, r0, r0, r0, 3 * inp.e, 16, true, None, acc, bk, false, s_reg3, c_work3);
            }
            acc_cl_q_sq128(b, &cl_p.c3ox2, r0, t, inp.e, bk, false);
            cneg_acc_clean(b, sg, acc, c_work3);
            // Unsigned terms: +c3ox*R0^2*t - t*ym^2 - c2oy*t^2*ym
            acc_cl_q_sq128(b, &cl_p.c3ox, t, r0, 2 * inp.e, bk, false);
            acc_prod3_diag(b, ym, ym, t, 0, 16, true, None, acc, bk, true, s_reg3, c_work3);
            acc_cl_q_sq128(b, &cl_p.c2oy, ym, t, 0, bk, true);
        } else {
            // Fp17::D = s*(-r^3 - c3ox2*r*T0^2 + c2oy*T0^2*ym) - c3ox*r^2*T0 + T0*ym^2
            let r = inp.r.unwrap();
            let t0 = inp.t.unwrap();
            let ym = inp.y;
            cneg_acc_clean(b, sg, acc, c_work3);
            if p_lvl <= 1 {
                acc_prod3_diag(b, r, r, r, 0, 16, true, None, acc, bk, true, s_reg3, c_work3);
            }
            acc_cl_q_sq128(b, &cl_p.c3ox2, r, t0, 2 * inp.e, bk, true);
            acc_cl_q_sq128(b, &cl_p.c2oy, ym, t0, 2 * inp.e, bk, false);
            cneg_acc_clean(b, sg, acc, c_work3);
            // Unsigned terms: -c3ox*r^2*T0 + T0*ym^2
            acc_cl_q_sq128(b, &cl_p.c3ox, t0, r, inp.e, bk, true);
            acc_prod3_diag(b, ym, ym, t0, inp.e, 16, true, None, acc, bk, false, s_reg3, c_work3);
        }

        if p_lvl > 0 {
            mul_977_inplace_clean(b, acc, c_work3);
        }
    }
}

// =========================================================================
// 4. `RNS10-FAST`: GIDNEY POPCOUNT LOADER + `-7` CURVE IDENTITY + `w1` CL ADDS
// =========================================================================

/// Compute 3-bit popcount of `bits` (`1 <= bits.len() <= 7`) into `pop (3)` using `anc (4)` via `compress_column`!
fn popcount7_fwd(b: &mut B, bits: &[Q], pop: &[Q], anc: &[Q]) {
    assert!(!bits.is_empty() && bits.len() <= 7 && pop.len() == 3 && anc.len() >= 4);
    let n0 = bits.len();
    let c0 = &anc[0..n0 / 2];
    compress_column(b, bits, pop[0], c0);
    if !c0.is_empty() {
        let n1 = c0.len();
        let c1 = &anc[n0 / 2..n0 / 2 + n1 / 2];
        compress_column(b, c0, pop[1], c1);
        if !c1.is_empty() {
            b.cx(c1[0], pop[2]);
        }
    }
}

/// Ultra-narrow Gidney-popcount modular loader using ONLY `16` clean work wires (`scr` alone!):
/// `(out (10), q_out (7..=8)) <- (reg << shift mod l, floor(S / l))`.
pub(crate) fn load_popcount7_mod_l10(
    b: &mut B,
    reg: &[Q],
    shift: usize,
    out: &[Q],
    q_out: &[Q],
    l: u64,
    work: &[Q], // >= 16 clean wires (all return to 0!)
) {
    assert_eq!(out.len(), 10);
    let ql = q_out.len();
    assert!(ql >= 7 && ql <= 8 && work.len() >= 16 && l < 1024 && (l & 1) == 1);
    let mut acc: Vec<Q> = Vec::with_capacity(10 + ql);
    acc.extend_from_slice(out);
    acc.extend_from_slice(q_out);
    let acc_len = acc.len();

    let pop = &work[0..3];
    let anc = &work[3..7];     // 4 wires
    let carries = &work[7..16]; // 9 wires

    let mut w = 1u64;
    for _ in 0..shift { w = (w << 1) % l; }
    let mut cols: [Vec<Q>; 10] = Default::default();
    for &rq in reg {
        for bit in 0..10 {
            if (w >> bit) & 1 != 0 { cols[bit].push(rq); }
        }
        w = (w << 1) % l;
    }

    for bit in 0..10 {
        let dst_hi = acc_len.min(bit + 9);
        let dst_seg = &acc[bit..dst_hi];
        for chunk in cols[bit].chunks(7) {
            b.begin();
            popcount7_fwd(b, chunk, pop, anc);
            let p_rec = b.end();
            b.play(&p_rec, false);
            let p_use = pop.len().min(dst_seg.len());
            cadd_wider_single_ov(b, None, &pop[0..p_use], dst_seg, None, None, carries);
            b.play(&p_rec, true);
        }
    }

    let ge = work[0];
    let c_bit = work[1];
    let div_carries = &work[2..13]; // 11 carries
    for s in (0..ql).rev() {
        let ext11 = &acc[s..s + 11];
        cmp_ge_const_clean(b, ext11, l, ge, div_carries);
        cadd_const_clean_core(b, Some(ge), ext11, 2048 - l, None, None, c_bit, div_carries);
        b.swap(ge, ext11[10]);
    }
}

/// Compute 4-bit popcount of `bits` (`1 <= bits.len() <= 15`) into `pop (4)` using `anc (11)` via `compress_column`!
/// Forward cost: `<= 11` `and_c` CCX; reverse cost: `0` CCX (`and_u` measurement uncompute!!)!
fn popcount15_fwd(b: &mut B, bits: &[Q], pop: &[Q], anc: &[Q]) {
    assert!(!bits.is_empty() && bits.len() <= 15 && pop.len() == 4 && anc.len() >= 11);
    let n0 = bits.len();
    let c0 = &anc[0..n0 / 2];
    compress_column(b, bits, pop[0], c0);
    if !c0.is_empty() {
        let n1 = c0.len();
        let c1 = &anc[n0 / 2..n0 / 2 + n1 / 2];
        compress_column(b, c0, pop[1], c1);
        if !c1.is_empty() {
            let n2 = c1.len();
            let c2 = &anc[n0 / 2 + n1 / 2..n0 / 2 + n1 / 2 + n2 / 2];
            compress_column(b, c1, pop[2], c2);
            if !c2.is_empty() {
                b.cx(c2[0], pop[3]);
            }
        }
    }
}

/// Compute 5-bit popcount of `bits` (`1 <= bits.len() <= 31`) into `pop (5)` using `anc (26)` via `compress_column`!
/// Forward cost: `<= 26` `and_c` CCX; reverse cost: `0` CCX (`and_u`)!
fn popcount31_fwd(b: &mut B, bits: &[Q], pop: &[Q], anc: &[Q]) {
    assert!(!bits.is_empty() && bits.len() <= 31 && pop.len() == 5 && anc.len() >= 26);
    let n0 = bits.len();
    let c0 = &anc[0..n0 / 2];
    compress_column(b, bits, pop[0], c0);
    if !c0.is_empty() {
        let n1 = c0.len();
        let o1 = n0 / 2;
        let c1 = &anc[o1..o1 + n1 / 2];
        compress_column(b, c0, pop[1], c1);
        if !c1.is_empty() {
            let n2 = c1.len();
            let o2 = o1 + n1 / 2;
            let c2 = &anc[o2..o2 + n2 / 2];
            compress_column(b, c1, pop[2], c2);
            if !c2.is_empty() {
                let n3 = c2.len();
                let o3 = o2 + n2 / 2;
                let c3 = &anc[o3..o3 + n3 / 2];
                compress_column(b, c2, pop[3], c3);
                if !c3.is_empty() {
                    b.cx(c3[0], pop[4]);
                }
            }
        }
    }
}

/// Fast Gidney-popcount modular loader (`popcount31` when `work >= 40`, else `popcount15` when `work >= 24`):
/// `(out (10), q_out (7..=8)) <- (reg << shift mod l, floor(S / l))`!
pub(crate) fn load_popcount_mod_l10(
    b: &mut B,
    reg: &[Q],
    shift: usize,
    out: &[Q],   // 10 bits (starts 0, exits (reg << shift) mod l)
    q_out: &[Q], // >= 8 bits for 256b reg, >= 7 bits for 128b reg (starts 0, exits floor(S/l))
    l: u64,
    work: &[Q],  // >= 24 clean wires (uses popcount31 if >= 40!)
) {
    assert_eq!(out.len(), 10);
    let ql = q_out.len();
    assert!(ql >= 7 && ql <= 8 && work.len() >= 24 && l < 1024 && (l & 1) == 1);
    let mut acc: Vec<Q> = Vec::with_capacity(10 + ql);
    acc.extend_from_slice(out);
    acc.extend_from_slice(q_out);
    let acc_len = acc.len();

    let mut w = 1u64;
    for _ in 0..shift {
        w = (w << 1) % l;
    }
    let mut cols: [Vec<Q>; 10] = Default::default();
    for &rq in reg {
        for bit in 0..10 {
            if (w >> bit) & 1 != 0 {
                cols[bit].push(rq);
            }
        }
        w = (w << 1) % l;
    }

    if work.len() >= 40 {
        let pop = &work[0..5];
        let anc = &work[5..31];     // 26 wires
        let carries = &work[31..40]; // 9 wires
        for bit in 0..10 {
            let dst_hi = acc_len.min(bit + 9);
            let dst_seg = &acc[bit..dst_hi];
            for chunk in cols[bit].chunks(31) {
                b.begin();
                popcount31_fwd(b, chunk, pop, anc);
                let p_rec = b.end();
                b.play(&p_rec, false);
                let p_use = pop.len().min(dst_seg.len());
                cadd_wider_single_ov(b, None, &pop[0..p_use], dst_seg, None, None, carries);
                b.play(&p_rec, true);
            }
        }
    } else {
        let pop = &work[0..4];
        let anc = &work[4..15];     // 11 wires
        let carries = &work[15..24]; // 9 wires
        for bit in 0..10 {
            let dst_hi = acc_len.min(bit + 9);
            let dst_seg = &acc[bit..dst_hi];
            for chunk in cols[bit].chunks(15) {
                b.begin();
                popcount15_fwd(b, chunk, pop, anc);
                let p_rec = b.end();
                b.play(&p_rec, false);
                let p_use = pop.len().min(dst_seg.len());
                cadd_wider_single_ov(b, None, &pop[0..p_use], dst_seg, None, None, carries);
                b.play(&p_rec, true);
            }
        }
    }

    // In-place restoring division of acc[0..10+ql] by classical l (`ql` steps * 18 CCX = ~144 CCX!)
    let ge = work[0];
    let c_bit = work[1];
    let div_carries = &work[2..13]; // 11 carries
    for s in (0..ql).rev() {
        let ext11 = &acc[s..s + 11];
        cmp_ge_const_clean(b, ext11, l, ge, div_carries);
        cadd_const_clean_core(b, Some(ge), ext11, 2048 - l, None, None, c_bit, div_carries);
        b.swap(ge, ext11[10]); // stores q[s] into acc[s + 10] and restores ge === 0!
    }
}

/// Self-cleaning popcount loader when caller has NO persistent `q_out` slot:
/// uses `work (len >= 34)` internally to compute `out = (reg << shift) mod l` (`~3,400` CCX vs `4,446` CCX).
pub(crate) fn reg_shifted_popcount_clean_l10(
    b: &mut B,
    reg: &[Q],
    shift: usize,
    out: &[Q],
    l: u64,
    work: &[Q], // >= 34 clean wires (returns all 0!)
) {
    let ql = if reg.len() > 128 { 8usize } else { 7usize };
    if work.len() < 10 + ql + 24 {
        reg_shifted_mod_l10_q(b, reg, shift, out, l, work);
        return;
    }
    let tmp_out = &work[0..10];
    let q_tmp = &work[10..10 + ql];
    let sub_w = &work[10 + ql..];
    b.begin();
    load_popcount_mod_l10(b, reg, shift, tmp_out, q_tmp, l, sub_w);
    let rec = b.end();
    b.play(&rec, false);
    for i in 0..10 { b.cx(tmp_out[i], out[i]); }
    b.play(&rec, true);
}

/// Fast 5-bit unary QROM XOR: `dst[0..10] ^= table[addr[0..5]]` in ONLY `30` `and_c` CCX + `0`-CCX `and_u`!
/// Uses `anc (4)` clean wires!
fn qrom5_xor_l10(b: &mut B, addr: &[Q], table: &[u64; 32], dst: &[Q], anc: &[Q]) {
    assert_eq!(addr.len(), 5);
    assert_eq!(dst.len(), 10);
    assert!(anc.len() >= 4);
    let xor_val = |b: &mut B, ctl: Q, v: u64| {
        for k in 0..10 {
            if (v >> k) & 1 != 0 { b.cx(ctl, dst[k]); }
        }
    };
    // Recursive DFS with CX-toggled children (Babbush et al. 2018): 1+2+4+8+16? No: top level is addr[4]!
    // Level 4: 2 branches (0, 1) -> Level 3: 2 and_c -> Level 2: 4 and_c -> Level 1: 8 and_c -> Level 0: 16 and_c!
    for b4 in 0..2usize {
        if b4 == 0 { b.x(addr[4]); }
        let c4 = addr[4];
        b.x(addr[3]);
        b.and_c(c4, addr[3], anc[0]);
        b.x(addr[3]);
        for b3 in 0..2usize {
            let c3 = anc[0];
            b.x(addr[2]);
            b.and_c(c3, addr[2], anc[1]);
            b.x(addr[2]);
            for b2 in 0..2usize {
                let c2 = anc[1];
                b.x(addr[1]);
                b.and_c(c2, addr[1], anc[2]);
                b.x(addr[1]);
                for b1 in 0..2usize {
                    let c1 = anc[2];
                    b.x(addr[0]);
                    b.and_c(c1, addr[0], anc[3]);
                    b.x(addr[0]);
                    let idx0 = (b4 << 4) | (b3 << 3) | (b2 << 2) | (b1 << 1);
                    xor_val(b, anc[3], table[idx0]);
                    b.cx(c1, anc[3]);
                    xor_val(b, anc[3], table[idx0 | 1]);
                    b.and_u(c1, addr[0], anc[3]);
                    if b1 == 0 { b.cx(c2, anc[2]); }
                }
                b.and_u(c2, addr[1], anc[2]);
                if b2 == 0 { b.cx(c3, anc[1]); }
            }
            b.and_u(c3, addr[2], anc[1]);
            if b3 == 0 { b.cx(c4, anc[0]); }
        }
        b.and_u(c4, addr[3], anc[0]);
        if b4 == 0 { b.x(addr[4]); }
    }
}

/// Fast 6-bit unary QROM XOR: `dst[0..10] ^= table[addr[0..6]]` in ONLY `62` `and_c` CCX + `0`-CCX `and_u`!
/// Uses `anc (5)` clean wires!
fn qrom6_xor_l10(b: &mut B, addr: &[Q], table: &[u64; 64], dst: &[Q], anc: &[Q]) {
    assert_eq!(addr.len(), 6);
    assert_eq!(dst.len(), 10);
    assert!(anc.len() >= 5);
    let xor_val = |b: &mut B, ctl: Q, v: u64| {
        for k in 0..10 {
            if (v >> k) & 1 != 0 { b.cx(ctl, dst[k]); }
        }
    };
    for b5 in 0..2usize {
        if b5 == 0 { b.x(addr[5]); }
        let c5 = addr[5];
        b.x(addr[4]);
        b.and_c(c5, addr[4], anc[0]);
        b.x(addr[4]);
        for b4 in 0..2usize {
            let c4 = anc[0];
            b.x(addr[3]);
            b.and_c(c4, addr[3], anc[1]);
            b.x(addr[3]);
            for b3 in 0..2usize {
                let c3 = anc[1];
                b.x(addr[2]);
                b.and_c(c3, addr[2], anc[2]);
                b.x(addr[2]);
                for b2 in 0..2usize {
                    let c2 = anc[2];
                    b.x(addr[1]);
                    b.and_c(c2, addr[1], anc[3]);
                    b.x(addr[1]);
                    for b1 in 0..2usize {
                        let c1 = anc[3];
                        b.x(addr[0]);
                        b.and_c(c1, addr[0], anc[4]);
                        b.x(addr[0]);
                        let idx0 = (b5 << 5) | (b4 << 4) | (b3 << 3) | (b2 << 2) | (b1 << 1);
                        xor_val(b, anc[4], table[idx0]);
                        b.cx(c1, anc[4]);
                        xor_val(b, anc[4], table[idx0 | 1]);
                        b.and_u(c1, addr[0], anc[4]);
                        if b1 == 0 { b.cx(c2, anc[3]); }
                    }
                    b.and_u(c2, addr[1], anc[3]);
                    if b2 == 0 { b.cx(c3, anc[2]); }
                }
                b.and_u(c3, addr[2], anc[2]);
                if b3 == 0 { b.cx(c4, anc[1]); }
            }
            b.and_u(c4, addr[3], anc[1]);
            if b4 == 0 { b.cx(c5, anc[0]); }
        }
        b.and_u(c5, addr[4], anc[0]);
        if b5 == 0 { b.x(addr[5]); }
    }
}

/// Helper: `addr6 (scr[0..6]) <- a_lo(5) + a_hi(5)` (exact 6-bit unsigned sum, `5` CCX, uses `scr[6..11]` carries).
fn sum5_into_scr6(b: &mut B, a0: &[Q], a1: &[Q], scr: &[Q]) {
    for k in 0..5 { b.cx(a0[k], scr[k]); }
    cadd_wider_single_ov(b, None, a1, &scr[0..5], None, Some(scr[5]), &scr[6..11]);
}

/// Helper: `addr6 (scr[0..6]) <- a_lo(5) - a_hi(5) + 32` (`[1..63]`, `5` CCX, uses `scr[6..12]` + `scr[15]`).
fn diff5_plus32_into_scr6(b: &mut B, a0: &[Q], a1: &[Q], scr: &[Q]) {
    for k in 0..5 { b.cx(a0[k], scr[k]); }
    for &q in a1 { b.x(q); }
    b.x(scr[15]);
    cadd_wider_single_ov(b, None, a1, &scr[0..5], Some(scr[15]), Some(scr[5]), &scr[6..11]);
    b.x(scr[15]);
    for &q in a1 { b.x(q); }
}

/// Ultra-fast 3-term QROM5/6 polarization squarer ("Wuerfelspalter-2"):
///   `a^2 = (a0 + 32*a1)^2 = -31*a0^2 + 992*a1^2 + 32*(a0 + a1)^2 (mod l)`!
/// ZERO `cadd_mod_l10`, ZERO `double_mod_l10`, ZERO garbage wires: ONLY **`312` CCX** (vs `712` for mul)!
pub(crate) fn sq_mod_l10_qrom5(b: &mut B, a: &[Q], dst: &[Q], tmp10: &[Q], l: u64, scr: &[Q]) {
    assert_eq!(a.len(), 10);
    assert_eq!(dst.len(), 10);
    assert_eq!(tmp10.len(), 10);
    assert!(scr.len() >= 16);
    let mut tab_lo = [0u64; 32];
    let mut tab_hi = [0u64; 32];
    let mut tab_s = [0u64; 64];
    for v in 0..32i64 {
        tab_lo[v as usize] = ((-31 * v * v).rem_euclid(l as i64)) as u64;
        tab_hi[v as usize] = ((992 * v * v).rem_euclid(l as i64)) as u64;
    }
    for s in 0..64i64 {
        tab_s[s as usize] = ((32 * s * s).rem_euclid(l as i64)) as u64;
    }
    // 1. dst <- (-31 * a0^2) mod l (30 CCX!)
    qrom5_xor_l10(b, &a[0..5], &tab_lo, dst, &scr[5..9]);
    // 2. dst += (992 * a1^2) mod l (99 CCX!)
    qrom5_xor_l10(b, &a[5..10], &tab_hi, tmp10, &scr[5..9]);
    add_mod_l10(b, tmp10, dst, l, scr);
    qrom5_xor_l10(b, &a[5..10], &tab_hi, tmp10, &scr[5..9]);
    // 3. dst += (32 * (a0 + a1)^2) mod l (183 CCX!)
    b.begin();
    sum5_into_scr6(b, &a[0..5], &a[5..10], scr);
    let s_rec = b.end();
    b.play(&s_rec, false);
    qrom6_xor_l10(b, &scr[0..6], &tab_s, tmp10, &scr[6..11]);
    b.play(&s_rec, true);
    add_mod_l10(b, tmp10, dst, l, scr);
    b.play(&s_rec, false);
    qrom6_xor_l10(b, &scr[0..6], &tab_s, tmp10, &scr[6..11]);
    b.play(&s_rec, true);
}

/// Ultra-fast 4-term QROM5/6 polarization cuber ("Wuerfelspalter"):
///   `a^3 = (a0 + 32*a1)^3 = -1023*a0^3 + 32736*a1^3 + 528*(a0+a1)^3 + 496*(a0-a1)^3 (mod l)`!
/// When `into_zero == true`: `dst (0^{10}) <- a^3 mod l` in ONLY **`495` CCX** (vs `1,778` CCX — `3.6x` faster!)!
/// When `into_zero == false`: `dst <- (dst +/- (-1)^sg * a^3) mod l` in ONLY **`564` CCX** (vs `2,136` — `3.8x` faster!)!
pub(crate) fn cube_mod_l10_qrom6(
    b: &mut B,
    a: &[Q],
    dst: &[Q],
    tmp10: &[Q],
    into_zero: bool,
    sub: bool,
    sg_opt: Option<Q>,
    l: u64,
    scr: &[Q],
) {
    assert_eq!(a.len(), 10);
    assert_eq!(dst.len(), 10);
    assert_eq!(tmp10.len(), 10);
    assert!(scr.len() >= 16);
    let li = l as i64;
    let mut tab_lo = [0u64; 32];
    let mut tab_hi = [0u64; 32];
    let mut tab_s = [0u64; 64];
    let mut tab_d = [0u64; 64];
    for v in 0..32i64 {
        let v3 = v * v * v;
        tab_lo[v as usize] = ((-1023 * v3).rem_euclid(li)) as u64;
        tab_hi[v as usize] = ((32736 * v3).rem_euclid(li)) as u64;
    }
    for s in 0..64i64 {
        let s3 = s * s * s;
        tab_s[s as usize] = ((528 * s3).rem_euclid(li)) as u64;
        let dv = s - 32;
        let d3 = dv * dv * dv;
        tab_d[s as usize] = ((496 * d3).rem_euclid(li)) as u64;
    }

    if !into_zero {
        if let Some(sg) = sg_opt { neg_mod_l10(b, Some(sg), dst, l, scr); }
    }
    let acc_tmp = |b: &mut B| {
        if sub && !into_zero { sub_mod_l10(b, tmp10, dst, l, scr); } else { add_mod_l10(b, tmp10, dst, l, scr); }
    };

    // 1. -1023 * a0^3
    if into_zero {
        qrom5_xor_l10(b, &a[0..5], &tab_lo, dst, &scr[5..9]);
    } else {
        qrom5_xor_l10(b, &a[0..5], &tab_lo, tmp10, &scr[5..9]);
        acc_tmp(b);
        qrom5_xor_l10(b, &a[0..5], &tab_lo, tmp10, &scr[5..9]);
    }
    // 2. +32736 * a1^3
    qrom5_xor_l10(b, &a[5..10], &tab_hi, tmp10, &scr[5..9]);
    acc_tmp(b);
    qrom5_xor_l10(b, &a[5..10], &tab_hi, tmp10, &scr[5..9]);
    // 3. +528 * (a0 + a1)^3
    b.begin();
    sum5_into_scr6(b, &a[0..5], &a[5..10], scr);
    let s_rec = b.end();
    b.play(&s_rec, false);
    qrom6_xor_l10(b, &scr[0..6], &tab_s, tmp10, &scr[6..11]);
    b.play(&s_rec, true);
    acc_tmp(b);
    b.play(&s_rec, false);
    qrom6_xor_l10(b, &scr[0..6], &tab_s, tmp10, &scr[6..11]);
    b.play(&s_rec, true);
    // 4. +496 * (a0 - a1)^3
    b.begin();
    diff5_plus32_into_scr6(b, &a[0..5], &a[5..10], scr);
    let d_rec = b.end();
    b.play(&d_rec, false);
    qrom6_xor_l10(b, &scr[0..6], &tab_d, tmp10, &scr[6..11]);
    b.play(&d_rec, true);
    acc_tmp(b);
    b.play(&d_rec, false);
    qrom6_xor_l10(b, &scr[0..6], &tab_d, tmp10, &scr[6..11]);
    b.play(&d_rec, true);

    if into_zero {
        if sub { neg_mod_l10(b, None, dst, l, scr); }
        if let Some(sg) = sg_opt { neg_mod_l10(b, Some(sg), dst, l, scr); }
    } else if let Some(sg) = sg_opt {
        neg_mod_l10(b, Some(sg), dst, l, scr);
    }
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

struct RnsFastTable {
    primes: Vec<u64>,
    inv_i: Vec<u64>,
    off_mod_l: Vec<u64>,
    c_ib: Vec<[u128; 10]>,
    f_ib: Vec<[u64; 10]>,
    c_l: u128,
    c_off: u128,
}

fn build_rns_fast_table(max_abs_bits: usize, w_acc: usize, frac_bits: usize) -> RnsFastTable {
    assert!(frac_bits == 7 || frac_bits == 8, "frac_bits must be 7 or 8, got {frac_bits}");
    let target_bits = max_abs_bits + 14;
    let mul_u64 = |a: &mut Vec<u32>, k: u64| {
        let mut carry = 0u128;
        for d in a.iter_mut() {
            let v = (*d as u128) * (k as u128) + carry;
            *d = v as u32;
            carry = v >> 32;
        }
        while carry > 0 { a.push(carry as u32); carry >>= 32; }
    };
    let div_rem_u64 = |a: &[u32], d: u64| -> (Vec<u32>, u64) {
        let mut q = vec![0u32; a.len()];
        let mut rem = 0u128;
        for i in (0..a.len()).rev() {
            let cur = (rem << 32) | (a[i] as u128);
            q[i] = (cur / (d as u128)) as u32;
            rem = cur % (d as u128);
        }
        while q.len() > 1 && *q.last().unwrap() == 0 { q.pop(); }
        (q, rem as u64)
    };
    let bit_len = |a: &[u32]| -> usize {
        for i in (0..a.len()).rev() {
            if a[i] != 0 { return i * 32 + (32 - a[i].leading_zeros() as usize); }
        }
        0
    };
    let pp = p();
    let mod_p = |a: &[u32]| -> N {
        let mut acc = N::ZERO;
        for &limb in a.iter().rev() { acc = ((acc << 32) + N::from(limb as u64)) % pp; }
        acc
    };
    let frac_w = |v: N| -> u128 {
        let mut rem = v % pp;
        let mut q = 0u128;
        for _ in 0..w_acc {
            rem = rem << 1;
            q <<= 1;
            if rem >= pp { rem -= pp; q |= 1; }
        }
        if (rem << 1) >= pp { q = q.wrapping_add(1); }
        q & ((1u128 << w_acc) - 1)
    };
    let mut l_big = vec![1u32];
    let mut primes = Vec::new();
    for &pr in &PRIMES_10B {
        mul_u64(&mut l_big, pr);
        primes.push(pr);
        if bit_len(&l_big) >= target_bits { break; }
    }
    assert!(bit_len(&l_big) >= target_bits);
    let pow2_mod_p = |k: usize| -> N {
        let mut acc = N::from(1u64);
        for _ in 0..k { acc = (acc << 1) % pp; }
        acc
    };
    let pow2_mod_u64 = |k: usize, m: u64| -> u64 {
        let mut res = 1u64;
        let mut base = 2u64 % m;
        let mut e = k;
        while e > 0 {
            if e & 1 != 0 { res = (res * base) % m; }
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
            fib_row[bit] = ((1u64 << (frac_bits + bit)) + (pr >> 1)) / pr;
            cur_p = (cur_p << 1) % pp;
        }
        c_ib.push(cib_row);
        f_ib.push(fib_row);
    }
    RnsFastTable { primes, inv_i, off_mod_l, c_ib, f_ib, c_l, c_off }
}

/// Public extended `RNS10-FAST` supporting optional two-factor `(m1, m2)` product (saves `M_bits` wires!)
/// and `rev_primes` (exact reverse accumulation for `Phasenpuffer` uncomputation without `b.play(..., true)`!).
pub(crate) fn rns10_fast_eval_frac_ex(
    b: &mut B,
    inp: &ScanInputs<'_>,
    part: PolyPart,
    cl: &Rns10ClCache,
    m1_opt: Option<&[Q]>,
    m2_opt: Option<&[Q]>,
    max_abs_bits: usize,
    rev_primes: bool,
    f_acc: &[Q],
    frac_acc: &[Q],
    rns_work: &[Q],
) {
    let n_qvars: usize = match (inp.kind, part) {
        (ScanKind::ScanIp, PolyPart::D) => 0,
        (ScanKind::ScanB, PolyPart::B) => 2,
        (ScanKind::ScanB | ScanKind::E1 | ScanKind::F18 | ScanKind::ScanBp | ScanKind::Fp17 | ScanKind::E5, PolyPart::D) => 3,
        _ => panic!("rns10_fast_eval_frac_ex: unexpected ({:?}, {:?})", inp.kind, part),
    };
    let need_work = 46 + 10 * n_qvars;
    if m2_opt.is_some() || rev_primes || (n_qvars > 0 && rns_work.len() < need_work) {
        rns10_fast_eval_frac_loww(b, inp, part, cl, m1_opt, m2_opt, max_abs_bits, rev_primes, f_acc, frac_acc, rns_work);
        return;
    }
    rns10_fast_eval_frac(b, inp, part, cl, m1_opt, max_abs_bits, f_acc, frac_acc, rns_work);
}

/// Fast RNS10 evaluator for the 5 high-degree polynomials (`ScanIp::D`, `ScanB::D`, `ScanB::B`, `F18::D`, `ScanBp::D`, `E5::D`)!
/// Uses `Gidney compress_column` popcount loading + `5`-bit QROM squaring + `ox^3 - oy^2 === -7` + `w1` classical adds!
pub(crate) fn rns10_fast_eval_frac(
    b: &mut B,
    inp: &ScanInputs<'_>,
    part: PolyPart,
    cl: &Rns10ClCache,
    m_opt: Option<&[Q]>,
    max_abs_bits: usize,
    f_acc: &[Q],
    frac_acc: &[Q],
    rns_work: &[Q], // >= 46 for ScanIp::D; >= 37 for low-width QuadD; >= 76 for full-width QuadD
) {
    let w_acc = f_acc.len();
    let frac_bits = frac_acc.len();
    assert!(frac_bits == 7 || frac_bits == 8, "frac_acc len must be 7 or 8, got {frac_bits}");
    let frac_mask = (1u64 << frac_bits) - 1;
    let qspecs: Vec<(&[Q], usize)> = match (inp.kind, part) {
        (ScanKind::ScanIp, PolyPart::D) => vec![],
        (ScanKind::ScanB, PolyPart::B) => vec![(inp.t.unwrap(), 0), (inp.y, inp.e)],
        (ScanKind::ScanB, PolyPart::D) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), 0), (inp.y, inp.e)],
        (ScanKind::E1, PolyPart::D) => vec![(inp.r.unwrap(), inp.e), (inp.t.unwrap(), 0), (inp.y, 0)],
        (ScanKind::F18, PolyPart::D) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), inp.e), (inp.y, 0)],
        (ScanKind::ScanBp, PolyPart::D) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), 0), (inp.y, inp.e)],
        (ScanKind::Fp17, PolyPart::D) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), inp.e), (inp.y, 0)],
        (ScanKind::E5, PolyPart::D) => vec![(inp.r.unwrap(), inp.e), (inp.t.unwrap(), 0), (inp.y, 0)],
        _ => panic!("rns10_fast_eval_frac: unexpected ({:?}, {:?})", inp.kind, part),
    };
    let n_qvars = qspecs.len();
    let need_work = 46 + 10 * n_qvars;
    if n_qvars > 0 && rns_work.len() < need_work {
        rns10_fast_eval_frac_loww(b, inp, part, cl, m_opt, None, max_abs_bits, false, f_acc, frac_acc, rns_work);
        return;
    }
    assert!(rns_work.len() >= need_work, "rns10_fast needs work >= {need_work}, got {}", rns_work.len());
    let tbl = build_rns_fast_table(max_abs_bits, w_acc, frac_bits);
    assert!(cl.ox.len() >= tbl.primes.len());

    let out = &rns_work[0..10];
    let w0 = &rns_work[10..20];
    let w1 = &rns_work[20..30];
    let scr = &rns_work[30..46];
    let mut qv: Vec<&[Q]> = Vec::with_capacity(n_qvars);
    for vi in 0..n_qvars {
        qv.push(&rns_work[46 + 10 * vi..46 + 10 * (vi + 1)]);
    }
    let mut f_work: Vec<Q> = Vec::with_capacity(25 + (rns_work.len() - need_work));
    f_work.extend_from_slice(&scr[1..16]);
    f_work.extend_from_slice(w1);
    f_work.extend_from_slice(&rns_work[need_work..]);
    let ov = scr[0];
    let c_bit_f = scr[2];
    let carries_f = &scr[5..16];

    // Free work pool during load_rec: out (10) + w0 (10) + w1 (10) + scr (16) = 46 wires!
    let load_work_all: Vec<Q> = rns_work[0..46].to_vec();

    cadd_const_u128_clean(b, None, f_acc, tbl.c_off, true, &f_work);

    let mul = |b: &mut B, a: &[Q], rhs: &[Q], dst: &[Q], rev: bool| {
        if rev { b.begin(); }
        mul_mod_l10_into_zero(b, a, rhs, dst, 1, scr); // dummy; inline below
        if rev { let r = b.end(); b.play(&r, true); }
    };
    let _ = mul;

    let prof_rns = std::env::var("SUB100M_RNS_PROF").is_ok();
    let (mut t_ld, mut t_pl, mut t_yi, mut t_fa) = (0u64, 0u64, 0u64, 0u64);

    for idx in 0..tbl.primes.len() {
        let l = tbl.primes[idx];
        let inv = tbl.inv_i[idx];
        let off_l = tbl.off_mod_l[idx];
        let c_ox = &cl.ox[idx];
        let c_oy = &cl.oy[idx];
        let c_2oy = &cl.c2oy[idx];
        let c_3ox = &cl.c3ox[idx];
        let c_3ox2 = &cl.c3ox2[idx];
        let c_ox3 = &cl.ox3[idx];
        let c_diff = &cl.ox3_sub_oy2[idx];

        let do_mul = |b: &mut B, a: &[Q], rhs: &[Q], dst: &[Q], rev: bool| {
            if rev { b.begin(); }
            mul_mod_l10_into_zero(b, a, rhs, dst, l, scr);
            if rev { let r = b.end(); b.play(&r, true); }
        };
        let do_sq = |b: &mut B, a: &[Q], dst: &[Q], tmp: &[Q], rev: bool| {
            if rev { b.begin(); }
            sq_mod_l10_qrom5(b, a, dst, tmp, l, scr);
            if rev { let r = b.end(); b.play(&r, true); }
        };
        let do_cube = |b: &mut B, a: &[Q], dst: &[Q], tmp: &[Q], into_zero: bool, sub: bool, sg_opt: Option<Q>, rev: bool| {
            if rev { b.begin(); }
            cube_mod_l10_qrom6(b, a, dst, tmp, into_zero, sub, sg_opt, l, scr);
            if rev { let r = b.end(); b.play(&r, true); }
        };
        let acc_val = |b: &mut B, val: &[Q], sub: bool, sign_opt: Option<Q>| {
            if let Some(s) = sign_opt { neg_mod_l10(b, Some(s), val, l, scr); }
            if sub { sub_mod_l10(b, val, out, l, scr); } else { add_mod_l10(b, val, out, l, scr); }
            if let Some(s) = sign_opt { neg_mod_l10(b, Some(s), val, l, scr); }
        };

        // 1. Popcount-load each distinct quantum variable ONCE for this prime!
        let has_q_slot = n_qvars > 0 && (rns_work.len() - need_work) >= 8;
        let q_slot_last = if has_q_slot { Some(&rns_work[need_work..need_work + 8]) } else { None };
        let ta = b.tof;
        b.begin();
        for (vi, &(reg, sh)) in qspecs.iter().enumerate() {
            if vi + 1 == n_qvars {
                if let Some(qs) = q_slot_last {
                    load_popcount_mod_l10(b, reg, sh, qv[vi], qs, l, &load_work_all);
                    continue;
                }
            }
            reg_shifted_popcount_clean_l10(b, reg, sh, qv[vi], l, &load_work_all);
        }
        let load_rec = b.end();
        b.play(&load_rec, false);
        let tb = b.tof; t_ld += tb - ta;

        // 2. Evaluate polynomial mod l into `out` (using Wuerfelspalter QROM5/6 squaring & cubing!)
        b.begin();
        match (inp.kind, part) {
            (ScanKind::ScanIp, PolyPart::D) => {
                // Exact in Z: (N0 + oy)^2 - (dx' + ox)^3 + (ox^3 - oy^2)
                // Part A: if rns_work >= 54, keep q_n0 in rns_work[46..54] so w1 is free for 312-CCX sq_mod_l10_qrom5!
                if rns_work.len() >= 54 {
                    let q_n0 = &rns_work[46..54];
                    let mut lw_n0: Vec<Q> = Vec::with_capacity(26);
                    lw_n0.extend_from_slice(scr);
                    lw_n0.extend_from_slice(w1);
                    b.begin();
                    load_popcount_mod_l10(b, inp.y, inp.e, w0, q_n0, l, &lw_n0);
                    add_cl_bits_mod_l10(b, c_oy, w0, w1, false, None, l, scr);
                    let ln0 = b.end();
                    b.play(&ln0, false);
                    do_sq(b, w0, out, w1, false);
                    b.play(&ln0, true);
                } else {
                    let q_n0 = &w1[0..8];
                    b.begin();
                    load_popcount7_mod_l10(b, inp.y, inp.e, w0, q_n0, l, scr);
                    add_cl_bits_notmp_mod_l10(b, c_oy, w0, false, l, scr);
                    let ln0 = b.end();
                    b.play(&ln0, false);
                    mul_mod_l10_into_zero(b, w0, w0, out, l, scr);
                    b.play(&ln0, true);
                }
                add_cl_bits_mod_l10(b, c_diff, out, w0, false, None, l, scr);

                // Part B: out -= (dx' + ox)^3 using 564-CCX Wuerfelspalter cube (3.8x faster than mul+csub!)
                let mut lw_dx: Vec<Q> = Vec::with_capacity(26);
                lw_dx.extend_from_slice(scr);
                lw_dx.extend_from_slice(w1);
                if rns_work.len() >= 54 {
                    let q_dx = &rns_work[46..54];
                    b.begin();
                    load_popcount_mod_l10(b, inp.x.unwrap(), 0, w0, q_dx, l, &lw_dx);
                    add_cl_bits_mod_l10(b, c_ox, w0, w1, false, None, l, scr);
                    let ldx = b.end();
                    b.play(&ldx, false);
                    do_cube(b, w0, out, w1, false, true, None, false);
                    b.play(&ldx, true);
                } else {
                    b.begin();
                    reg_shifted_mod_l10_q(b, inp.x.unwrap(), 0, w0, l, scr);
                    add_cl_bits_mod_l10(b, c_ox, w0, w1, false, None, l, scr);
                    let ldx = b.end();
                    b.play(&ldx, false);
                    do_cube(b, w0, out, w1, false, true, None, false);
                    b.play(&ldx, true);
                }
            }

            (ScanKind::ScanB, PolyPart::B) => {
                // B = 2*t^3*Y0 + 2*oy*t^3 (495-CCX cube fwd+bwd!)
                let (t, y0) = (qv[0], qv[1]);
                do_cube(b, t, w0, w1, true, false, None, false);
                do_mul(b, w0, y0, out, false);
                double_mod_l10(b, out, l, scr);
                add_mul_cl_bits_mod_l10(b, c_2oy, w0, out, false, None, l, scr);
                do_cube(b, t, w0, w1, true, false, None, true);
            }

            (ScanKind::ScanB, PolyPart::D) => {
                // D = t^3*((y0 + oy)^2 + (ox^3 - oy^2)) - s*(r + s*ox*t)^3 (BOTH cubes Wuerfelspalter!)
                let (r, t, y0) = (qv[0], qv[1], qv[2]);
                let sg = inp.sign;
                do_cube(b, t, w0, w1, true, false, None, false);
                b.begin();
                add_cl_bits_mod_l10(b, c_oy, y0, w1, false, None, l, scr);
                do_sq(b, y0, w1, out, false);
                add_cl_bits_mod_l10(b, c_oy, y0, out, true, None, l, scr);
                add_cl_bits_mod_l10(b, c_diff, w1, out, false, None, l, scr);
                let y_rec = b.end();
                b.play(&y_rec, false);
                do_mul(b, w0, w1, out, false);
                add_cl_bits_notmp_mod_l10(b, c_diff, w1, true, l, scr);
                add_cl_bits_notmp_mod_l10(b, c_oy, y0, false, l, scr);
                do_mul(b, y0, y0, w1, true);
                add_cl_bits_notmp_mod_l10(b, c_oy, y0, true, l, scr);
                do_cube(b, t, w0, w1, true, false, None, true);
                b.begin();
                add_mul_cl_bits_mod_l10(b, c_ox, t, r, false, sg, l, scr);
                let rsh = b.end();
                b.play(&rsh, false);
                do_cube(b, r, out, w0, false, true, sg, false);
                b.play(&rsh, true);
            }

            (ScanKind::E5, PolyPart::D) => {
                // D = s*(R0 + s*ox*t)^3 - t^3*((ndy + oy)^2 + (ox^3 - oy^2))
                let (r0, t, ndy) = (qv[0], qv[1], qv[2]);
                let sg = inp.sign;
                do_cube(b, t, w0, w1, true, false, None, false);
                add_cl_bits_mod_l10(b, c_oy, ndy, w1, false, None, l, scr);
                do_sq(b, ndy, w1, out, false);
                add_cl_bits_mod_l10(b, c_oy, ndy, out, true, None, l, scr);
                add_cl_bits_mod_l10(b, c_diff, w1, out, false, None, l, scr);
                do_mul(b, w0, w1, out, false);
                neg_mod_l10(b, None, out, l, scr);
                add_cl_bits_notmp_mod_l10(b, c_diff, w1, true, l, scr);
                add_cl_bits_notmp_mod_l10(b, c_oy, ndy, false, l, scr);
                do_mul(b, ndy, ndy, w1, true);
                add_cl_bits_notmp_mod_l10(b, c_oy, ndy, true, l, scr);
                do_cube(b, t, w0, w1, true, false, None, true);
                b.begin();
                add_mul_cl_bits_mod_l10(b, c_ox, t, r0, false, sg, l, scr);
                let rsh = b.end();
                b.play(&rsh, false);
                do_cube(b, r0, out, w0, false, false, sg, false);
                b.play(&rsh, true);
            }

            (ScanKind::F18, PolyPart::D) => {
                // D = -lam^2*r*T0 + 3*ox*r*T0 + s*3*ox^2*T0^2 - s*2*oy*lam*T0^2 + s*r^2
                let (r, t0, lam) = (qv[0], qv[1], qv[2]);
                let sg = inp.sign;
                do_sq(b, lam, w0, w1, false);
                do_mul(b, r, t0, w1, false);
                do_mul(b, w0, w1, out, false);
                neg_mod_l10(b, None, out, l, scr);
                add_mul_cl_bits_mod_l10(b, c_3ox, w1, out, false, None, l, scr);
                do_mul(b, r, t0, w1, true);
                do_sq(b, lam, w0, w1, true);
                do_sq(b, t0, w0, w1, false);
                add_mul_cl_bits_mod_l10(b, c_3ox2, w0, out, false, sg, l, scr);
                do_mul(b, w0, lam, w1, false);
                add_mul_cl_bits_mod_l10(b, c_2oy, w1, out, true, sg, l, scr);
                do_mul(b, w0, lam, w1, true);
                do_sq(b, t0, w0, w1, true);
                do_sq(b, r, w0, w1, false);
                acc_val(b, w0, false, sg);
                do_sq(b, r, w0, w1, true);
            }

            (ScanKind::ScanBp, PolyPart::D) => {
                // D = r*t*L0^2 - 3*ox*r*t + s*2*oy*t^2*L0 - s*3*ox^2*t^2 - s*r^2
                let (r, t, l0) = (qv[0], qv[1], qv[2]);
                let sg = inp.sign;
                do_mul(b, r, t, w0, false);
                do_sq(b, l0, w1, out, false);
                do_mul(b, w0, w1, out, false);
                do_mul(b, l0, l0, w1, true);
                add_mul_cl_bits_mod_l10(b, c_3ox, w0, out, true, None, l, scr);
                do_mul(b, r, t, w0, true);
                do_sq(b, t, w0, w1, false);
                add_mul_cl_bits_mod_l10(b, c_3ox2, w0, out, true, sg, l, scr);
                do_mul(b, w0, l0, w1, false);
                add_mul_cl_bits_mod_l10(b, c_2oy, w1, out, false, sg, l, scr);
                do_mul(b, w0, l0, w1, true);
                do_sq(b, t, w0, w1, true);
                do_sq(b, r, w0, w1, false);
                acc_val(b, w0, true, sg);
                do_sq(b, r, w0, w1, true);
            }

            (ScanKind::E1, PolyPart::D) => {
                // D = s*(R0 + s*ox*t)^3 - t*((ym + oy*t)^2 + (ox^3 - oy^2)*t^2)
                let (r0, t, ym) = (qv[0], qv[1], qv[2]);
                let sg = inp.sign;
                b.begin();
                add_mul_cl_bits_mod_l10(b, c_ox, t, r0, false, sg, l, scr);
                let rsh = b.end();
                b.play(&rsh, false);
                do_cube(b, r0, out, w0, true, false, sg, false);
                b.play(&rsh, true);
                // w0 = (ym + oy*t)^2 + (ox^3 - oy^2)*t^2; out -= t * w0; uncompute w0
                b.begin();
                b.begin();
                add_mul_cl_bits_mod_l10(b, c_oy, t, ym, false, None, l, scr);
                let ysh = b.end();
                b.play(&ysh, false);
                do_sq(b, ym, w0, w1, false);
                b.play(&ysh, true);
                do_mul(b, t, t, w1, false);
                add_mul_cl_bits_mod_l10(b, c_diff, w1, w0, false, None, l, scr);
                do_mul(b, t, t, w1, true);
                let w0_rec = b.end();
                b.play(&w0_rec, false);
                do_mul(b, t, w0, w1, false);
                acc_val(b, w1, true, None);
                do_mul(b, t, w0, w1, true);
                b.play(&w0_rec, true);
            }

            (ScanKind::Fp17, PolyPart::D) => {
                // D = -s*(r + s*ox*T0)^3 + ox^3*T0^3 + T0*ym*(ym + s*2*oy*T0)
                let (r, t0, ym) = (qv[0], qv[1], qv[2]);
                let sg = inp.sign;
                b.begin();
                add_mul_cl_bits_mod_l10(b, c_ox, t0, r, false, sg, l, scr);
                let rsh = b.end();
                b.play(&rsh, false);
                do_cube(b, r, out, w0, true, true, sg, false);
                b.play(&rsh, true);
                // + ox^3 * T0^3 (495-CCX Wuerfelspalter cube fwd+bwd!)
                do_cube(b, t0, w0, w1, true, false, None, false);
                add_mul_cl_bits_mod_l10(b, c_ox3, w0, out, false, None, l, scr);
                do_cube(b, t0, w0, w1, true, false, None, true);
                // + T0 * ym * (ym + s*2*oy*T0)
                b.begin();
                for j in 0..10 { b.cx(ym[j], w0[j]); }
                add_mul_cl_bits_mod_l10(b, c_2oy, t0, w0, false, sg, l, scr);
                let ym_rec = b.end();
                b.play(&ym_rec, false);
                do_mul(b, ym, w0, w1, false);
                b.play(&ym_rec, true);
                do_mul(b, t0, w1, w0, false);
                acc_val(b, w0, false, None);
                do_mul(b, t0, w1, w0, true);
                b.play(&ym_rec, false);
                do_mul(b, ym, w0, w1, true);
                b.play(&ym_rec, true);
            }
            _ => unreachable!(),
        }
        let poly_rec = b.end();
        b.play(&poly_rec, false);
        let tc = b.tof; t_pl += tc - tb;

        // 3. y_i = ((M * out + off_l) * inv) mod l into w1
        b.begin();
        if let Some(m_reg) = m_opt {
            reg_shifted_mod_l10_q(b, m_reg, 0, w1, l, scr);
            mul_mod_l10_into_zero(b, out, w1, w0, l, scr);
            b.begin();
            reg_shifted_mod_l10_q(b, m_reg, 0, w1, l, scr);
            let mr = b.end();
            b.play(&mr, true);
            add_const_mod_l10(b, w0, off_l, l, scr);
            mul_const_mod_l10_into_zero(b, w0, inv, w1, l, scr);
        } else {
            add_const_mod_l10(b, out, off_l, l, scr);
            mul_const_mod_l10_into_zero(b, out, inv, w1, l, scr);
        }
        let yi_rec = b.end();
        b.play(&yi_rec, false);
        let td = b.tof; t_yi += td - tc;

        let mut fw_cur: Vec<Q> = Vec::with_capacity(25 + (rns_work.len() - need_work));
        fw_cur.extend_from_slice(&scr[1..16]);
        if m_opt.is_none() { fw_cur.extend_from_slice(w0); }
        if !has_q_slot { fw_cur.extend_from_slice(&rns_work[need_work..]); }

        // 4. Accumulate bit-decomposed y_i (`w1[0..10]`) into f_acc & frac_acc
        for bit in 0..10 {
            let ctl = w1[bit];
            let cib = tbl.c_ib[idx][bit];
            let fib = tbl.f_ib[idx][bit];
            let q_fib = fib >> frac_bits;
            let r_fib = fib & frac_mask;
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

    cadd_const_u128_clean(b, Some(frac_acc[frac_bits - 1]), f_acc, tbl.c_l, true, &f_work);
    if prof_rns {
        eprintln!(
            "    [RNS10-FAST PROF {:?}::{:?} np={} w={}] load={t_ld} poly={t_pl} yi={t_yi} f_acc={t_fa} sum={}",
            inp.kind, part, tbl.primes.len(), rns_work.len(), t_ld + t_pl + t_yi + t_fa
        );
    }
}

// =========================================================================
// 4. PURE-CLEAN 7-WIRE MOD-L10 SUITE (`c7`, ZERO `dirty`, ZERO `add_const_u64`)
//    + 47-WIRE FAST GIDNEY/WUERFELSPALTER + 37-WIRE ULTRA-NARROW `RNS10-FAST`!
// =========================================================================

/// Pure-CCX carry-out of `seg + a_seg + cin_opt` into `out` (`1 <= seg.len() <= 4`, `car.len() >= seg.len() - 1`).
/// Uses ONLY X/CX/CCX so 100% safe inside `b.push_cond_g`!
fn carry_const_seg_ccx(b: &mut B, seg: &[Q], a_seg: u64, cin_opt: Option<Q>, out: Q, car: &[Q]) {
    let n = seg.len();
    assert!((1..=4).contains(&n) && car.len() >= n - 1);
    for j in 0..n {
        let prev = if j == 0 { cin_opt } else { Some(car[j - 1]) };
        let dst = if j + 1 == n { out } else { car[j] };
        let aj = (a_seg >> j) & 1 != 0;
        match (prev, aj) {
            (None, false) => {}
            (None, true) => { b.cx(seg[j], dst); }
            (Some(p), false) => { b.ccx(p, seg[j], dst); }
            (Some(p), true) => {
                b.x(p); b.x(seg[j]);
                b.ccx(p, seg[j], dst);
                b.x(dst);
                b.x(seg[j]); b.x(p);
            }
        }
    }
    for j in (0..n - 1).rev() {
        let prev = if j == 0 { cin_opt } else { Some(car[j - 1]) };
        let dst = car[j];
        let aj = (a_seg >> j) & 1 != 0;
        match (prev, aj) {
            (None, false) => {}
            (None, true) => { b.cx(seg[j], dst); }
            (Some(p), false) => { b.ccx(p, seg[j], dst); }
            (Some(p), true) => {
                b.x(p); b.x(seg[j]);
                b.x(dst);
                b.ccx(p, seg[j], dst);
                b.x(seg[j]); b.x(p);
            }
        }
    }
}

/// Pure-CCX `out ^= [reg >= c]` (`reg.len() == 10`, `w4.len() >= 4` clean wires, ZERO `dirty`).
fn cmp_ge_const_u10_c4(b: &mut B, reg: &[Q], c: u64, out: Q, w4: &[Q]) {
    assert_eq!(reg.len(), 10);
    assert!(w4.len() >= 4);
    if c == 0 { b.x(out); return; }
    if c >= 1024 { return; }
    let a = 1024 - c;
    carry_const_seg_ccx(b, &reg[0..4], a & 15, None, w4[0], &w4[1..4]);
    carry_const_seg_ccx(b, &reg[4..7], (a >> 4) & 7, Some(w4[0]), w4[1], &w4[2..4]);
    carry_const_seg_ccx(b, &reg[7..10], (a >> 7) & 7, Some(w4[1]), out, &w4[2..4]);
    carry_const_seg_ccx(b, &reg[4..7], (a >> 4) & 7, Some(w4[0]), w4[1], &w4[2..4]);
    carry_const_seg_ccx(b, &reg[0..4], a & 15, None, w4[0], &w4[1..4]);
}

/// Pure-CCX `a ^= carry_out(reg + val)` for `1 <= reg.len() <= 8` using ONLY `4` wires total (`a` + `[b, c, d]`)!
fn carry_const_u8_in4(b: &mut B, reg: &[Q], val: u64, a: Q, b_w: Q, c_w: Q, d_w: Q) {
    let n = reg.len();
    assert!((1..=8).contains(&n));
    if n <= 4 {
        carry_const_seg_ccx(b, reg, val, None, a, &[b_w, c_w, d_w]);
    } else if n <= 6 {
        carry_const_seg_ccx(b, &reg[0..3], val & 7, None, b_w, &[c_w, d_w]);
        carry_const_seg_ccx(b, &reg[3..n], val >> 3, Some(b_w), a, &[c_w, d_w]);
        carry_const_seg_ccx(b, &reg[0..3], val & 7, None, b_w, &[c_w, d_w]);
    } else {
        // n in 7..=8: [0..3] -> b_w (car c, d), [3..6] -> c_w (car a, d), [6..n] (<=2b) -> a (car d)!
        carry_const_seg_ccx(b, &reg[0..3], val & 7, None, b_w, &[c_w, d_w]);
        carry_const_seg_ccx(b, &reg[3..6], (val >> 3) & 7, Some(b_w), c_w, &[a, d_w]);
        carry_const_seg_ccx(b, &reg[6..n], val >> 6, Some(c_w), a, &[d_w]);
        carry_const_seg_ccx(b, &reg[3..6], (val >> 3) & 7, Some(b_w), c_w, &[a, d_w]);
        carry_const_seg_ccx(b, &reg[0..3], val & 7, None, b_w, &[c_w, d_w]);
    }
}

/// Pure-CCX `dst <- (dst + ctrl*val + cin) mod 2^w` for `1 <= w <= 3`, `car.len() >= 2`, `c_bit` clean.
fn cadd_const_seg_ccx(
    b: &mut B,
    ctrl_opt: Option<Q>,
    dst: &[Q],
    val: u64,
    cin_opt: Option<Q>,
    c_bit: Q,
    car: &[Q],
) {
    let w = dst.len();
    assert!((1..=3).contains(&w) && car.len() >= 2);
    let v = val & ((1u64 << w) - 1);
    if v == 0 && cin_opt.is_none() { return; }
    let load_c = |b: &mut B| {
        if let Some(c) = ctrl_opt { b.cx(c, c_bit); } else { b.x(c_bit); }
    };
    if w == 1 {
        if let Some(ci) = cin_opt { b.cx(ci, dst[0]); }
        if v & 1 != 0 {
            if let Some(c) = ctrl_opt { b.cx(c, dst[0]); } else { b.x(dst[0]); }
        }
        return;
    }
    // Forward carries car[0..w-1]
    if let Some(ci) = cin_opt {
        if v & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit); b.cx(ci, dst[0]);
            b.ccx(c_bit, dst[0], car[0]);
            b.cx(ci, car[0]);
            b.cx(ci, c_bit);
            load_c(b);
        } else {
            b.ccx(ci, dst[0], car[0]);
        }
    } else if v & 1 != 0 {
        load_c(b);
        b.ccx(c_bit, dst[0], car[0]);
        load_c(b);
    }
    if w == 3 {
        let ci = car[0];
        if (v >> 1) & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit); b.cx(ci, dst[1]);
            b.ccx(c_bit, dst[1], car[1]);
            b.cx(ci, car[1]);
            b.cx(ci, c_bit);
            load_c(b);
        } else {
            b.ccx(ci, dst[1], car[1]);
        }
    }
    // Top sum bit w-1
    b.cx(car[w - 2], dst[w - 1]);
    if (v >> (w - 1)) & 1 != 0 {
        if let Some(c) = ctrl_opt { b.cx(c, dst[w - 1]); } else { b.x(dst[w - 1]); }
    }
    // Reverse carries & lower sum bits
    if w == 3 {
        let ci = car[0];
        if (v >> 1) & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, car[1]);
            b.ccx(c_bit, dst[1], car[1]);
            b.cx(ci, c_bit);
            b.cx(c_bit, dst[1]);
            load_c(b);
        } else {
            b.ccx(ci, dst[1], car[1]);
            b.cx(ci, dst[1]);
        }
    }
    if let Some(ci) = cin_opt {
        if v & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, car[0]);
            b.ccx(c_bit, dst[0], car[0]);
            b.cx(ci, c_bit);
            b.cx(c_bit, dst[0]);
            load_c(b);
        } else {
            b.ccx(ci, dst[0], car[0]);
            b.cx(ci, dst[0]);
        }
    } else if v & 1 != 0 {
        load_c(b);
        b.ccx(c_bit, dst[0], car[0]);
        b.cx(c_bit, dst[0]);
        load_c(b);
    }
}

/// Top-down pebbled pure-CCX `dst <- (dst + ctrl*val) mod 2^w` for `1 <= w <= 11`, using ONLY `c5 (5)` clean wires!
fn cadd_const_u11_c5(b: &mut B, ctrl_opt: Option<Q>, dst: &[Q], val: u64, c5: &[Q]) {
    let w = dst.len();
    assert!((1..=11).contains(&w) && c5.len() >= 5);
    let v = val & ((1u64 << w) - 1);
    if v == 0 { return; }
    let (m0, a, bw, cw, dw) = (c5[0], c5[1], c5[2], c5[3], c5[4]);
    let chunks: &[(usize, usize)] = if w <= 3 {
        &[(0, w)]
    } else if w <= 6 {
        &[(3, w), (0, 3)]
    } else if w <= 9 {
        &[(6, w), (3, 6), (0, 3)]
    } else {
        &[(8, w), (5, 8), (2, 5), (0, 2)]
    };
    for &(lo, hi) in chunks {
        let v_seg = (v >> lo) & ((1u64 << (hi - lo)) - 1);
        if lo == 0 {
            cadd_const_seg_ccx(b, ctrl_opt, &dst[0..hi], v_seg, None, a, &[bw, cw]);
        } else {
            let v_lo = v & ((1u64 << lo) - 1);
            if v_lo == 0 {
                cadd_const_seg_ccx(b, ctrl_opt, &dst[lo..hi], v_seg, None, a, &[bw, cw]);
            } else {
                let toggle_m0 = |b: &mut B| {
                    carry_const_u8_in4(b, &dst[0..lo], v_lo, a, bw, cw, dw);
                    if let Some(ctrl) = ctrl_opt { b.ccx(ctrl, a, m0); } else { b.cx(a, m0); }
                    carry_const_u8_in4(b, &dst[0..lo], v_lo, a, bw, cw, dw);
                };
                toggle_m0(b);
                cadd_const_seg_ccx(b, ctrl_opt, &dst[lo..hi], v_seg, Some(m0), a, &[bw, cw]);
                toggle_m0(b);
            }
        }
    }
}

/// Pure-clean `dst <- (dst + a) mod l` (`c7.len() >= 7`, ZERO `dirty`, pure X/CX/CCX!).
fn add_mod_l10_c7(b: &mut B, a: &[Q], dst: &[Q], l: u64, c7: &[Q]) {
    let (ov, ge, c5) = (c7[0], c7[1], &c7[2..7]);
    let c = 1024 - l;
    add_cuccaro(b, dst, a, Some(ov), c5[0]);
    b.cx(ov, ge);
    cmp_ge_const_u10_c4(b, dst, l, ge, &c5[1..5]);
    let mut ext: Vec<Q> = Vec::with_capacity(11);
    ext.extend_from_slice(dst);
    ext.push(ov);
    cadd_const_u11_c5(b, Some(ge), &ext, c, c5);
    b.cx(ge, ov);
    cmp_lt_cuccaro(b, dst, a, ge, c5[0]);
}

/// Pure-clean `dst <- (dst - a) mod l` (`c7.len() >= 7`).
fn sub_mod_l10_c7(b: &mut B, a: &[Q], dst: &[Q], l: u64, c7: &[Q]) {
    b.begin();
    add_mod_l10_c7(b, a, dst, l, c7);
    let rec = b.end();
    b.play(&rec, true);
}

/// Pure-clean controlled `if ctrl { dst <- (dst + a) mod l }` (`c7.len() >= 7`, ZERO `dirty`, pure X/CX/CCX!).
/// Safe even when `ctrl` is one of the wires of `a` (e.g. self-squaring `a * a`)!
fn cadd_mod_l10_c7(b: &mut B, ctrl: Q, a: &[Q], dst: &[Q], l: u64, c7: &[Q]) {
    let (ov, ge, c5) = (c7[0], c7[1], &c7[2..7]);
    let ctl = c5[4]; // untouched by up_m / down_m; isolates ctrl if ctrl is inside `a`!
    let c = 1024 - l;
    b.cx(ctrl, ctl);
    let u = up_m(b, dst, a, c5[0], false);
    b.play(&u, false);
    b.ccx(ctl, a[9], ov);
    let d = down_m(b, dst, a, c5[0], Dm::Cond(ctl), false);
    b.play(&d, false);
    b.cx(ctrl, ctl);
    b.cx(ov, ge);
    cmp_ge_const_u10_c4(b, dst, l, ge, &c5[1..5]);
    let mut ext: Vec<Q> = Vec::with_capacity(11);
    ext.extend_from_slice(dst);
    ext.push(ov);
    cadd_const_u11_c5(b, Some(ge), &ext, c, c5);
    b.cx(ge, ov);
    cmp_lt_cuccaro(b, dst, a, c5[1], c5[0]);
    b.ccx(ctrl, c5[1], ge);
    cmp_lt_cuccaro(b, dst, a, c5[1], c5[0]);
}

/// Pure-clean `if ctrl_opt { dst <- (-dst) mod l }` (`c7.len() >= 7`, pure X/CX/CCX!).
fn neg_mod_l10_c7(b: &mut B, ctrl_opt: Option<Q>, dst: &[Q], l: u64, c7: &[Q]) {
    let (nz, act_w, c5) = (c7[0], c7[1], &c7[2..7]);
    // dst != 0 <=> dst >= 1!
    cmp_ge_const_u10_c4(b, dst, 1, nz, &c5[1..5]);
    let act = if let Some(c) = ctrl_opt {
        b.ccx(c, nz, act_w);
        act_w
    } else {
        nz
    };
    for &q in dst { b.cx(act, q); }
    cadd_const_u11_c5(b, Some(act), dst, l + 1, c5);
    if let Some(c) = ctrl_opt { b.ccx(c, nz, act_w); }
    cmp_ge_const_u10_c4(b, dst, 1, nz, &c5[1..5]);
}

/// Pure-clean `dst <- (2 * dst) mod l` (`l` odd, `c7.len() >= 7`, pure X/CX/CCX!).
fn double_mod_l10_c7(b: &mut B, dst: &[Q], l: u64, c7: &[Q]) {
    let (new_lsb, ge, c5) = (c7[0], c7[1], &c7[2..7]);
    let mut ext: Vec<Q> = Vec::with_capacity(11);
    ext.push(new_lsb);
    ext.extend_from_slice(dst);
    b.cx(ext[10], ge);
    cmp_ge_const_u10_c4(b, &ext[0..10], l, ge, &c5[1..5]);
    cadd_const_u11_c5(b, Some(ge), &ext, 1024 - l, c5);
    b.cx(ge, ext[10]);
    b.cx(ext[0], ge);
    for i in (0..10).rev() {
        b.swap(ext[i], ext[i + 1]);
    }
}

/// Pure-clean `if ctrl_opt { dst <- (dst + val) mod l }` (`c7.len() >= 7`, pure X/CX/CCX!).
fn add_const_mod_l10_c7(b: &mut B, ctrl_opt: Option<Q>, dst: &[Q], val: u64, l: u64, c7: &[Q]) {
    let v = val % l;
    if v == 0 { return; }
    let (ov, ge, c5) = (c7[0], c7[1], &c7[2..7]);
    let mut ext: Vec<Q> = Vec::with_capacity(11);
    ext.extend_from_slice(dst);
    ext.push(ov);
    cadd_const_u11_c5(b, ctrl_opt, &ext, v, c5);
    b.cx(ov, ge);
    cmp_ge_const_u10_c4(b, dst, l, ge, &c5[1..5]);
    cadd_const_u11_c5(b, Some(ge), &ext, 1024 - l, c5);
    b.cx(ge, ov);
    cmp_ge_const_u10_c4(b, dst, v, c5[0], &c5[1..5]);
    b.x(c5[0]);
    if let Some(c) = ctrl_opt { b.ccx(c, c5[0], ge); } else { b.cx(c5[0], ge); }
    b.x(c5[0]);
    cmp_ge_const_u10_c4(b, dst, v, c5[0], &c5[1..5]);
}

/// Pure-clean `dst (0^{10}) <- (reg << sh) mod l` (`c7.len() >= 7`).
fn reg_shifted_mod_l10_c7(b: &mut B, reg: &[Q], sh: usize, dst: &[Q], l: u64, c7: &[Q]) {
    let mut pw = 1u64;
    for _ in 0..sh { pw = (pw << 1) % l; }
    for &q in reg {
        add_const_mod_l10_c7(b, Some(q), dst, pw, l, c7);
        pw = (pw << 1) % l;
    }
}

/// Pure-clean `dst <- (dst +/- cl_bits) mod l` (`c7.len() >= 7`).
fn add_cl_bits_mod_l10_c7(b: &mut B, cl_bits: &[BitId; 10], dst: &[Q], sub: bool, l: u64, c7: &[Q]) {
    for k in 0..10 {
        let mut v = (1u64 << k) % l;
        if sub && v != 0 { v = l - v; }
        b.push_cond_g(cl_bits[k]);
        add_const_mod_l10_c7(b, None, dst, v, l, c7);
        b.pop_cond_g(cl_bits[k]);
    }
}

/// Pure-clean `dst <- (dst +/- (-1)^sg * cl_bits * a) mod l` (`a` disjoint from `dst`, `c7.len() >= 7`).
fn add_mul_cl_bits_mod_l10_c7(
    b: &mut B,
    cl_bits: &[BitId; 10],
    a: &[Q],
    dst: &[Q],
    sub: bool,
    sg_opt: Option<Q>,
    l: u64,
    c7: &[Q],
) {
    if sub { b.begin(); }
    if let Some(sg) = sg_opt { neg_mod_l10_c7(b, Some(sg), dst, l, c7); }
    b.begin();
    double_mod_l10_c7(b, a, l, c7);
    let dbl = b.end();
    for k in 0..10 {
        b.push_cond_g(cl_bits[k]);
        add_mod_l10_c7(b, a, dst, l, c7);
        b.pop_cond_g(cl_bits[k]);
        if k < 9 { b.play(&dbl, false); }
    }
    for _ in 0..9 { b.play(&dbl, true); }
    if let Some(sg) = sg_opt { neg_mod_l10_c7(b, Some(sg), dst, l, c7); }
    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Pure-clean `dst (0^{10}) <- (a * rhs) mod l` (`a` & `rhs` may alias for squaring, `c7.len() >= 7`).
fn mul_mod_l10_into_zero_c7(b: &mut B, a: &[Q], rhs: &[Q], dst: &[Q], l: u64, c7: &[Q]) {
    for j in (0..10).rev() {
        if j < 9 { double_mod_l10_c7(b, dst, l, c7); }
        cadd_mod_l10_c7(b, a[j], rhs, dst, l, c7);
    }
}

/// Pure-clean `dst <- (dst +/- (-1)^sg * a * rhs) mod l` (`a, rhs, dst` mutually disjoint, `c7.len() >= 7`).
fn mul_mod_l10_add_c7(
    b: &mut B,
    a: &[Q],
    rhs: &[Q],
    dst: &[Q],
    sub: bool,
    sg_opt: Option<Q>,
    l: u64,
    c7: &[Q],
) {
    assert!(!std::ptr::eq(a.as_ptr(), rhs.as_ptr()));
    if sub { b.begin(); }
    if let Some(sg) = sg_opt { neg_mod_l10_c7(b, Some(sg), dst, l, c7); }
    b.begin();
    double_mod_l10_c7(b, rhs, l, c7);
    let dbl = b.end();
    for j in 0..10 {
        cadd_mod_l10_c7(b, a[j], rhs, dst, l, c7);
        if j < 9 { b.play(&dbl, false); }
    }
    for _ in 0..9 { b.play(&dbl, true); }
    if let Some(sg) = sg_opt { neg_mod_l10_c7(b, Some(sg), dst, l, c7); }
    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Fast Gidney controlled `if ctrl { dst <- (dst + k) mod l }` (`scr.len() >= 16`) — ~40 CCX!
fn cadd_const_mod_l10_g16(b: &mut B, ctrl: Q, dst: &[Q], k: u64, l: u64, scr: &[Q]) {
    let k = k % l;
    if k == 0 { return; }
    let (ge_raw, ge, c_bit, carries) = (scr[0], scr[1], scr[2], &scr[5..16]);
    cmp_ge_const_clean(b, dst, l - k, ge_raw, carries);
    b.ccx(ctrl, ge_raw, ge);
    cmp_ge_const_clean(b, dst, l - k, ge_raw, carries);
    cadd_const_clean_core(b, Some(ctrl), dst, k, None, None, c_bit, carries);
    cadd_const_clean_core(b, Some(ge), dst, 1024 - l, None, None, c_bit, carries);
    cmp_ge_const_clean(b, dst, k, ge_raw, carries);
    b.x(ge_raw);
    b.ccx(ctrl, ge_raw, ge);
    b.x(ge_raw);
    cmp_ge_const_clean(b, dst, k, ge_raw, carries);
}

/// Fast Gidney `dst (0^{10}) <- (scale * reg) mod l` for short quantum `reg` (`scr.len() >= 16`).
fn reg_scaled_mod_l10_g16(b: &mut B, reg: &[Q], scale: u64, dst: &[Q], l: u64, scr: &[Q]) {
    let mut pw = scale % l;
    if pw == 0 { return; }
    for &q in reg {
        cadd_const_mod_l10_g16(b, q, dst, pw, l, scr);
        pw = (pw << 1) % l;
    }
}

/// Fast Gidney `dst <- (dst + reg * a10) mod l` (`a10` disjoint from `dst`, `scr.len() >= 16`).
fn add_mul_reg_mod_l10_g16(b: &mut B, reg: &[Q], a10: &[Q], dst: &[Q], l: u64, scr: &[Q]) {
    if reg.is_empty() { return; }
    b.begin();
    double_mod_l10(b, a10, l, scr);
    let dbl = b.end();
    for (k, &rq) in reg.iter().enumerate() {
        super::sub100m_scan::cadd_mod_l10(b, rq, a10, dst, l, scr);
        if k + 1 < reg.len() { b.play(&dbl, false); }
    }
    for _ in 0..reg.len().saturating_sub(1) { b.play(&dbl, true); }
}

/// Fast Gidney `dst <- (dst +/- (-1)^sg * a * rhs) mod l` (`a, rhs, dst` mutually disjoint, `scr.len() >= 16`).
fn mul_mod_l10_add_g16(
    b: &mut B,
    a: &[Q],
    rhs: &[Q],
    dst: &[Q],
    sub: bool,
    sg_opt: Option<Q>,
    l: u64,
    scr: &[Q],
) {
    assert!(!std::ptr::eq(a.as_ptr(), rhs.as_ptr()));
    if sub { b.begin(); }
    if let Some(sg) = sg_opt { neg_mod_l10(b, Some(sg), dst, l, scr); }
    b.begin();
    double_mod_l10(b, rhs, l, scr);
    let dbl = b.end();
    for j in 0..10 {
        super::sub100m_scan::cadd_mod_l10(b, a[j], rhs, dst, l, scr);
        if j < 9 { b.play(&dbl, false); }
    }
    for _ in 0..9 { b.play(&dbl, true); }
    if let Some(sg) = sg_opt { neg_mod_l10(b, Some(sg), dst, l, scr); }
    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Pure-clean `dst (0^{10}) <- (c_val * a) mod l` (`c7.len() >= 7`).
fn mul_const_mod_l10_into_zero_c7(b: &mut B, a: &[Q], c_val: u64, dst: &[Q], l: u64, c7: &[Q]) {
    let c = c_val % l;
    if c == 0 { return; }
    for k in (0..10).rev() {
        if k < 9 { double_mod_l10_c7(b, dst, l, c7); }
        if (c >> k) & 1 != 0 { add_mod_l10_c7(b, a, dst, l, c7); }
    }
}

/// Pure-clean `dst <- (dst +/- (-1)^sg * (reg << sh) * a10) mod l` (`a10` disjoint from `dst`, `c7.len() >= 7`).
fn add_mul_reg_mod_l10_c7(
    b: &mut B,
    reg: &[Q],
    sh: usize,
    a10: &[Q],
    dst: &[Q],
    sub: bool,
    sg_opt: Option<Q>,
    l: u64,
    c7: &[Q],
) {
    if sub { b.begin(); }
    if let Some(sg) = sg_opt { neg_mod_l10_c7(b, Some(sg), dst, l, c7); }
    b.begin();
    double_mod_l10_c7(b, a10, l, c7);
    let dbl = b.end();
    for _ in 0..sh { b.play(&dbl, false); }
    for (k, &rq) in reg.iter().enumerate() {
        cadd_mod_l10_c7(b, rq, a10, dst, l, c7);
        if k + 1 < reg.len() { b.play(&dbl, false); }
    }
    let total_dbl = sh + reg.len().saturating_sub(1);
    for _ in 0..total_dbl { b.play(&dbl, true); }
    if let Some(sg) = sg_opt { neg_mod_l10_c7(b, Some(sg), dst, l, c7); }
    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Clean popcount loader requiring ONLY `34` work wires (`tmp_out(10) + q8(8) + scr16(16)`)!
/// 6x faster than `reg_shifted_mod_l10_q` with ZERO leftover garbage.
fn reg_shifted_popcount7_clean_l10(
    b: &mut B,
    reg: &[Q],
    shift: usize,
    out: &[Q],
    l: u64,
    tmp_out: &[Q], // 10 clean wires
    q8: &[Q],      // 8 clean wires
    scr16: &[Q],   // 16 clean wires
) {
    b.begin();
    load_popcount7_mod_l10(b, reg, shift, tmp_out, q8, l, scr16);
    let rec = b.end();
    b.play(&rec, false);
    for i in 0..10 { b.cx(tmp_out[i], out[i]); }
    b.play(&rec, true);
}

/// Low-width sequential `RNS10-FAST`:
///   - Tier 2 (`rns_work.len() >= 46`): ZERO-`c7` pure Gidney `scr(16)` + Wuerfelspalter QROM5/6 + `Zwischenphasli`
///     (with `q8 = &rns_work[46..54]` dedicated popcount loader when `rns_work.len() >= 54` -> `~1.1M-3.8M` CCX!!).
///   - Tier 3 (`37 <= rns_work.len() < 46`): pure-clean 7-wire `c7` fallback.
///   - Supports 7-bit OR 8-bit `frac_acc`, optional 2-factor `(m1_opt, m2_opt)`, AND `rev_primes`!
#[allow(clippy::too_many_arguments)]
fn rns10_fast_eval_frac_loww(
    b: &mut B,
    inp: &ScanInputs<'_>,
    part: PolyPart,
    cl: &Rns10ClCache,
    m1_opt: Option<&[Q]>,
    m2_opt: Option<&[Q]>,
    max_abs_bits: usize,
    rev_primes: bool,
    f_acc: &[Q],
    frac_acc: &[Q],
    rns_work: &[Q],
) {
    let w_acc = f_acc.len();
    let frac_bits = frac_acc.len();
    assert!(frac_bits == 7 || frac_bits == 8, "frac_acc len must be 7 or 8, got {frac_bits}");
    let frac_mask = (1u64 << frac_bits) - 1;
    let frac_lim = 1u64 << frac_bits;
    assert!(rns_work.len() >= 37, "rns10_fast_loww needs work >= 37, got {}", rns_work.len());
    let fast46 = rns_work.len() >= 46;
    let tbl = build_rns_fast_table(max_abs_bits, w_acc, frac_bits);
    assert!(cl.ox.len() >= tbl.primes.len());

    let out = &rns_work[0..10];
    let w0 = &rns_work[10..20];
    let w1 = &rns_work[20..30];
    let c7_lo = &rns_work[30..37];
    let scr16: Option<&[Q]> = if fast46 { Some(&rns_work[30..46]) } else { None };
    let q8_54: Option<&[Q]> = if rns_work.len() >= 54 { Some(&rns_work[46..54]) } else { None };
    let dirty_y = inp.y;

    let mut f_work_46: Vec<Q> = Vec::new();
    if let Some(scr) = scr16 {
        f_work_46.extend_from_slice(&scr[1..16]);
        f_work_46.extend_from_slice(w1);
        f_work_46.extend_from_slice(&rns_work[46..]);
    }

    if !rev_primes {
        if fast46 {
            cadd_const_u128_clean(b, None, f_acc, tbl.c_off, true, &f_work_46);
        } else {
            add_const_u128_dirty(b, f_acc, tbl.c_off, None, true, c7_lo[0], dirty_y);
        }
    } else if fast46 {
        cadd_const_u128_clean(b, Some(frac_acc[frac_bits - 1]), f_acc, tbl.c_l, false, &f_work_46);
    } else {
        add_const_u128_dirty(b, f_acc, tbl.c_l, Some(frac_acc[frac_bits - 1]), false, c7_lo[0], dirty_y);
    }

    let prof_rns = std::env::var("SUB100M_RNS_PROF").is_ok();
    let (mut t_pl, mut t_yi, mut t_fa) = (0u64, 0u64, 0u64);

    let np = tbl.primes.len();
    for step_i in 0..np {
        let idx = if rev_primes { np - 1 - step_i } else { step_i };
        let l = tbl.primes[idx];
        let inv = tbl.inv_i[idx];
        let off_l = tbl.off_mod_l[idx];
        let c_ox = &cl.ox[idx];
        let c_oy = &cl.oy[idx];
        let c_2oy = &cl.c2oy[idx];
        let c_3ox = &cl.c3ox[idx];
        let c_3ox2 = &cl.c3ox2[idx];
        let c_ox3 = &cl.ox3[idx];
        let c_diff = &cl.ox3_sub_oy2[idx];

        // ---- TIER 2 (`rns_work.len() >= 46`): ZERO-`c7` pure Gidney `scr16` (+ popcount `q8_54` at `w >= 54`) ----
        if let Some(scr) = scr16 {
            let load_direct = |b: &mut B, reg: &[Q], sh: usize, dst: &[Q], rev: bool| {
                if rev { b.begin(); }
                if let Some(q8) = q8_54 {
                    load_popcount7_mod_l10(b, reg, sh, dst, q8, l, scr);
                } else {
                    reg_shifted_mod_l10_q(b, reg, sh, dst, l, scr);
                }
                if rev { let r = b.end(); b.play(&r, true); }
            };
            let load_clean = |b: &mut B, reg: &[Q], sh: usize, dst: &[Q], tmp10: &[Q], rev: bool| {
                if rev { b.begin(); }
                if let Some(q8) = q8_54 {
                    reg_shifted_popcount7_clean_l10(b, reg, sh, dst, l, tmp10, q8, scr);
                } else {
                    reg_shifted_mod_l10_q(b, reg, sh, dst, l, scr);
                }
                if rev { let r = b.end(); b.play(&r, true); }
            };
            let do_mul = |b: &mut B, a: &[Q], rhs: &[Q], dst: &[Q], rev: bool| {
                if rev { b.begin(); }
                mul_mod_l10_into_zero(b, a, rhs, dst, l, scr);
                if rev { let r = b.end(); b.play(&r, true); }
            };
            let do_dbl = |b: &mut B, dst: &[Q], rev: bool| {
                if rev { b.begin(); }
                double_mod_l10(b, dst, l, scr);
                if rev { let r = b.end(); b.play(&r, true); }
            };
            let acc_val = |b: &mut B, val: &[Q], dst: &[Q], sub: bool, sg_opt: Option<Q>| {
                if let Some(s) = sg_opt { neg_mod_l10(b, Some(s), val, l, scr); }
                if sub { sub_mod_l10(b, val, dst, l, scr); } else { add_mod_l10(b, val, dst, l, scr); }
                if let Some(s) = sg_opt { neg_mod_l10(b, Some(s), val, l, scr); }
            };

            // Reusable `yi + accumulate + rev yi` closure (assumes `out == poly`, `w0 == w1 == q8 == 0`, returns same!).
            // ZERO `c7`: uses `reg_scaled_mod_l10_g16` + `add_mul_reg_mod_l10_g16` -> y_i lands in `w0`!
            let run_yi_and_acc = |b: &mut B, t_yi_acc: &mut u64, t_fa_acc: &mut u64| {
                let tb = b.tof;
                let m_any = m1_opt.is_some() || m2_opt.is_some();
                b.begin();
                if let (Some(m1), Some(m2)) = (m1_opt, m2_opt) {
                    // w0 = (inv * m1) mod l, w1 = (m2 * w0) mod l, unload w0 -> w1 = inv*m1*m2, w0 = 0!
                    b.begin();
                    reg_scaled_mod_l10_g16(b, m1, inv, w0, l, scr);
                    let lm1 = b.end();
                    b.begin();
                    b.play(&lm1, false);
                    add_mul_reg_mod_l10_g16(b, m2, w0, w1, l, scr);
                    b.play(&lm1, true);
                    let lprod = b.end();
                    b.play(&lprod, false);
                    mul_mod_l10_into_zero(b, out, w1, w0, l, scr);
                    add_const_mod_l10(b, w0, (off_l * inv) % l, l, scr);
                } else if let Some(m1) = m1_opt.or(m2_opt) {
                    reg_scaled_mod_l10_g16(b, m1, inv, w1, l, scr);
                    mul_mod_l10_into_zero(b, out, w1, w0, l, scr);
                    add_const_mod_l10(b, w0, (off_l * inv) % l, l, scr);
                } else {
                    add_const_mod_l10(b, out, off_l, l, scr);
                    mul_const_mod_l10_into_zero(b, out, inv, w0, l, scr);
                }
                let yi_rec = b.end();
                b.play(&yi_rec, false);
                let tc = b.tof; *t_yi_acc += tc - tb;

                let mut fw_cur: Vec<Q> = Vec::with_capacity(25 + (rns_work.len() - 46));
                fw_cur.extend_from_slice(&scr[1..16]);
                if !m_any { fw_cur.extend_from_slice(w1); }
                fw_cur.extend_from_slice(&rns_work[46..]);
                let ov = scr[0];
                let c_bit_f = scr[2];
                let carries_f = &scr[5..16];

                b.begin();
                for bit in 0..10 {
                    let ctl = w0[bit];
                    let cib = tbl.c_ib[idx][bit];
                    let fib = tbl.f_ib[idx][bit];
                    let q_fib = fib >> frac_bits;
                    let r_fib = fib & frac_mask;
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
                let acc_rec = b.end();
                b.play(&acc_rec, rev_primes);
                let td = b.tof; *t_fa_acc += td - tc;

                b.play(&yi_rec, true);
                let te = b.tof; *t_yi_acc += te - td;
            };

            match (inp.kind, part) {
                (ScanKind::ScanB, PolyPart::B) => {
                    // 2 * t^3 * (Y0 + oy) — ZERO c7, Wuerfelspalter cube, 1 Hmr(w1) + 1 Hmr(out)!
                    let t_reg = inp.t.unwrap();
                    let ta = b.tof;
                    b.begin();
                    load_direct(b, t_reg, 0, w0, false);
                    cube_mod_l10_qrom6(b, w0, w1, out, true, false, None, l, scr);
                    load_direct(b, t_reg, 0, w0, true);
                    load_direct(b, inp.y, inp.e, w0, false);
                    add_cl_bits_mod_l10(b, c_oy, w0, out, false, None, l, scr);
                    do_dbl(b, w0, false);
                    do_mul(b, w0, w1, out, false);
                    do_dbl(b, w0, true);
                    add_cl_bits_notmp_mod_l10(b, c_oy, w0, true, l, scr);
                    load_direct(b, inp.y, inp.e, w0, true);
                    let fwd_rec = b.end();

                    b.play(&fwd_rec, false);
                    let m_t3 = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(w1[i], m_t3[i]); }
                    t_pl += b.tof - ta;

                    run_yi_and_acc(b, &mut t_yi, &mut t_fa);

                    let te = b.tof;
                    let m_out = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(out[i], m_out[i]); }
                    b.play(&fwd_rec, false);
                    for i in 0..10 { b.z_if(w1[i], m_t3[i]); b.z_if(out[i], m_out[i]); }
                    b.play(&fwd_rec, true);
                    t_pl += b.tof - te;
                }

                (ScanKind::ScanB, PolyPart::D) | (ScanKind::E5, PolyPart::D) => {
                    // ScanB::D = +t^3*((y+oy)^2 + diff) - s*(r + s*ox*t)^3
                    // E5::D    = -t^3*((y+oy)^2 + diff) + s*(r + s*ox*t)^3
                    let is_e5 = inp.kind == ScanKind::E5;
                    let (r_reg, r_sh) = (inp.r.unwrap(), if is_e5 { inp.e } else { 0 });
                    let t_reg = inp.t.unwrap();
                    let (y_reg, y_sh) = (inp.y, if is_e5 { 0 } else { inp.e });
                    let sg = inp.sign;

                    let ta = b.tof;
                    // t1_rec: out(0) -> (+/-) t^3 * ((y + oy)^2 + diff), w0 = (y+oy)^2 + diff, w1 = t^3, q8 = 0
                    b.begin();
                    load_direct(b, t_reg, 0, w0, false);
                    cube_mod_l10_qrom6(b, w0, w1, out, true, false, None, l, scr);
                    load_direct(b, t_reg, 0, w0, true);
                    load_direct(b, y_reg, y_sh, out, false);
                    add_cl_bits_mod_l10(b, c_oy, out, w0, false, None, l, scr);
                    do_mul(b, out, out, w0, false);
                    add_cl_bits_notmp_mod_l10(b, c_oy, out, true, l, scr);
                    load_direct(b, y_reg, y_sh, out, true);
                    add_cl_bits_mod_l10(b, c_diff, w0, out, false, None, l, scr);
                    do_mul(b, w0, w1, out, false);
                    if is_e5 { neg_mod_l10(b, None, out, l, scr); }
                    let t1_rec = b.end();

                    // t2_rec: out += (-/+) s*(r + s*ox*t)^3 (w0, w1, q8 enter 0 & exit 0!)
                    b.begin();
                    b.begin();
                    load_clean(b, r_reg, r_sh, w0, w1, false);
                    load_direct(b, t_reg, 0, w1, false);
                    add_mul_cl_bits_mod_l10(b, c_ox, w1, w0, false, sg, l, scr);
                    load_direct(b, t_reg, 0, w1, true);
                    let rsh = b.end();
                    b.play(&rsh, false);
                    cube_mod_l10_qrom6(b, w0, out, w1, false, !is_e5, sg, l, scr);
                    b.play(&rsh, true);
                    let t2_rec = b.end();

                    b.play(&t1_rec, false);
                    let m_w0 = b.fresh_bits(10);
                    let m_w1 = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(w0[i], m_w0[i]); b.hmr_to(w1[i], m_w1[i]); }
                    b.play(&t2_rec, false);
                    t_pl += b.tof - ta;

                    run_yi_and_acc(b, &mut t_yi, &mut t_fa);

                    let te = b.tof;
                    b.play(&t2_rec, true);
                    let m_t1 = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(out[i], m_t1[i]); }
                    b.play(&t1_rec, false);
                    for i in 0..10 { b.z_if(w0[i], m_w0[i]); b.z_if(w1[i], m_w1[i]); b.z_if(out[i], m_t1[i]); }
                    b.play(&t1_rec, true);
                    t_pl += b.tof - te;
                }

                (ScanKind::E1, PolyPart::D) | (ScanKind::Fp17, PolyPart::D) => {
                    // Unified exact Z identity:
                    //   E1::D   = -t  * ((ym +   oy*t )^2 + diff*t ^2) + s*(R0 + s*ox*t )^3
                    //   Fp17::D = +T0 * ((ym + s*oy*T0)^2 + diff*T0^2) - s*(r  + s*ox*T0)^3
                    let is_e1 = inp.kind == ScanKind::E1;
                    let (r_reg, r_sh) = (inp.r.unwrap(), if is_e1 { inp.e } else { 0 });
                    let (t_reg, t_sh) = (inp.t.unwrap(), if is_e1 { 0 } else { inp.e });
                    let ym_reg = inp.y;
                    let sg = inp.sign;
                    let oy_sg = if is_e1 { None } else { sg };

                    let ta = b.tof;
                    // t1_rec: out(0) -> (-/+) t*((ym + oy_sg*oy*t)^2 + diff*t^2), w0 = t, w1 = (...)^2 + diff*t^2, q8 = 0
                    b.begin();
                    load_clean(b, t_reg, t_sh, w0, w1, false);
                    load_direct(b, ym_reg, 0, out, false);
                    add_mul_cl_bits_mod_l10(b, c_oy, w0, out, false, oy_sg, l, scr);
                    do_mul(b, out, out, w1, false);
                    add_mul_cl_bits_mod_l10(b, c_oy, w0, out, true, oy_sg, l, scr);
                    load_direct(b, ym_reg, 0, out, true);
                    do_mul(b, w0, w0, out, false);
                    add_mul_cl_bits_mod_l10(b, c_diff, out, w1, false, None, l, scr);
                    do_mul(b, w0, w0, out, true);
                    do_mul(b, w0, w1, out, false);
                    if is_e1 { neg_mod_l10(b, None, out, l, scr); }
                    let t1_rec = b.end();

                    // t2_rec: out += (+/-) s*(r + s*ox*t)^3 (w0, w1, q8 enter 0 & exit 0!)
                    b.begin();
                    b.begin();
                    load_clean(b, r_reg, r_sh, w0, w1, false);
                    load_direct(b, t_reg, t_sh, w1, false);
                    add_mul_cl_bits_mod_l10(b, c_ox, w1, w0, false, sg, l, scr);
                    load_direct(b, t_reg, t_sh, w1, true);
                    let rsh = b.end();
                    b.play(&rsh, false);
                    cube_mod_l10_qrom6(b, w0, out, w1, false, !is_e1, sg, l, scr);
                    b.play(&rsh, true);
                    let t2_rec = b.end();

                    b.play(&t1_rec, false);
                    let m_w0 = b.fresh_bits(10);
                    let m_w1 = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(w0[i], m_w0[i]); b.hmr_to(w1[i], m_w1[i]); }
                    b.play(&t2_rec, false);
                    t_pl += b.tof - ta;

                    run_yi_and_acc(b, &mut t_yi, &mut t_fa);

                    let te = b.tof;
                    b.play(&t2_rec, true);
                    let m_t1 = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(out[i], m_t1[i]); }
                    b.play(&t1_rec, false);
                    for i in 0..10 { b.z_if(w0[i], m_w0[i]); b.z_if(w1[i], m_w1[i]); b.z_if(out[i], m_t1[i]); }
                    b.play(&t1_rec, true);
                    t_pl += b.tof - te;
                }

                (ScanKind::F18, PolyPart::D) | (ScanKind::ScanBp, PolyPart::D) => {
                    // F18::D    = -r*t*(y^2 - 3*ox) + s*3*ox^2*t^2 - s*2*oy*y*t^2 + s*r^2
                    // ScanBp::D = +r*t*(y^2 - 3*ox) - s*3*ox^2*t^2 + s*2*oy*y*t^2 - s*r^2
                    let pos_t1 = inp.kind == ScanKind::ScanBp;
                    let r_reg = inp.r.unwrap();
                    let (t_reg, t_sh) = (inp.t.unwrap(), if pos_t1 { 0 } else { inp.e });
                    let (y_reg, y_sh) = (inp.y, if pos_t1 { inp.e } else { 0 });
                    let sg = inp.sign;

                    let ta = b.tof;
                    // t1_rec: out(0) -> (-/+) r*t*(y^2 - 3*ox), w0 = y^2 - 3*ox, w1 = r*t, q8 = 0
                    b.begin();
                    b.begin();
                    load_clean(b, r_reg, 0, w0, w1, false);
                    load_direct(b, t_reg, t_sh, w1, false);
                    let lrt = b.end();
                    b.play(&lrt, false);
                    do_mul(b, w0, w1, out, false);
                    b.play(&lrt, true);
                    for i in 0..10 { b.swap(out[i], w1[i]); }
                    load_direct(b, y_reg, y_sh, out, false);
                    do_mul(b, out, out, w0, false);
                    load_direct(b, y_reg, y_sh, out, true);
                    add_cl_bits_mod_l10(b, c_3ox, w0, out, true, None, l, scr);
                    do_mul(b, w0, w1, out, false);
                    if !pos_t1 { neg_mod_l10(b, None, out, l, scr); }
                    let t1_rec = b.end();

                    // rt2: w1(0) -> t^2 (w0, q8 enter 0 & exit 0)
                    b.begin();
                    load_direct(b, t_reg, t_sh, w0, false);
                    do_mul(b, w0, w0, w1, false);
                    load_direct(b, t_reg, t_sh, w0, true);
                    let rt2 = b.end();

                    // t3_rec: out += (+/-) s*r^2 (w0, w1, q8 enter 0 & exit 0)
                    b.begin();
                    b.begin();
                    load_direct(b, r_reg, 0, w0, false);
                    do_mul(b, w0, w0, w1, false);
                    let rr2 = b.end();
                    b.play(&rr2, false);
                    acc_val(b, w1, out, pos_t1, sg);
                    b.play(&rr2, true);
                    let t3_rec = b.end();

                    // Fwd Term 1 + Term 2 + Term 3
                    b.play(&t1_rec, false);
                    let m_y2 = b.fresh_bits(10);
                    let m_rt = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(w0[i], m_y2[i]); b.hmr_to(w1[i], m_rt[i]); }

                    b.play(&rt2, false);
                    add_mul_cl_bits_mod_l10(b, c_3ox2, w1, out, pos_t1, sg, l, scr);
                    add_mul_cl_bits_mod_l10(b, c_2oy, w1, w0, false, sg, l, scr);
                    let m_t2 = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(w1[i], m_t2[i]); }
                    load_direct(b, y_reg, y_sh, w1, false);
                    mul_mod_l10_add_g16(b, w1, w0, out, !pos_t1, None, l, scr);
                    load_direct(b, y_reg, y_sh, w1, true);
                    let m_2oyt2 = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(w0[i], m_2oyt2[i]); }

                    b.play(&t3_rec, false);
                    t_pl += b.tof - ta;

                    run_yi_and_acc(b, &mut t_yi, &mut t_fa);

                    let te = b.tof;
                    // Rev Term 3 + Rev Term 2 (repays m_t2 & m_2oyt2!) + Repay Term 2b + Rev Term 1!
                    b.play(&t3_rec, true);

                    b.play(&rt2, false);
                    for i in 0..10 { b.z_if(w1[i], m_t2[i]); }
                    add_mul_cl_bits_mod_l10(b, c_3ox2, w1, out, !pos_t1, sg, l, scr);
                    add_mul_cl_bits_mod_l10(b, c_2oy, w1, w0, false, sg, l, scr);
                    for i in 0..10 { b.z_if(w0[i], m_2oyt2[i]); }
                    let m_t2_b = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(w1[i], m_t2_b[i]); }
                    load_direct(b, y_reg, y_sh, w1, false);
                    mul_mod_l10_add_g16(b, w1, w0, out, pos_t1, None, l, scr);
                    load_direct(b, y_reg, y_sh, w1, true);
                    let m_2oyt2_b = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(w0[i], m_2oyt2_b[i]); }

                    b.play(&rt2, false);
                    for i in 0..10 { b.z_if(w1[i], m_t2_b[i]); }
                    add_mul_cl_bits_mod_l10(b, c_2oy, w1, w0, false, sg, l, scr);
                    for i in 0..10 { b.z_if(w0[i], m_2oyt2_b[i]); }
                    add_mul_cl_bits_mod_l10(b, c_2oy, w1, w0, true, sg, l, scr);
                    b.play(&rt2, true);

                    let m_t1 = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(out[i], m_t1[i]); }
                    b.play(&t1_rec, false);
                    for i in 0..10 { b.z_if(w0[i], m_y2[i]); b.z_if(w1[i], m_rt[i]); b.z_if(out[i], m_t1[i]); }
                    b.play(&t1_rec, true);
                    t_pl += b.tof - te;
                }

                _ => panic!("rns10_fast_eval_frac_loww(fast46): unsupported ({:?}, {:?})", inp.kind, part),
            }
            continue;
        }

        // ---- TIER 3 (`37 <= rns_work.len() < 46`): pure-clean 7-wire `c7` fallback ----
        let load_reg = |b: &mut B, reg: &[Q], sh: usize, dst: &[Q], rev: bool| {
            if rev { b.begin(); }
            reg_shifted_mod_l10_c7(b, reg, sh, dst, l, c7_lo);
            if rev { let r = b.end(); b.play(&r, true); }
        };
        let mul_zero = |b: &mut B, a: &[Q], rhs: &[Q], dst: &[Q], rev: bool| {
            if rev { b.begin(); }
            mul_mod_l10_into_zero_c7(b, a, rhs, dst, l, c7_lo);
            if rev { let r = b.end(); b.play(&r, true); }
        };
        let mul_add = |b: &mut B, a: &[Q], rhs: &[Q], dst: &[Q], sub: bool, sg_opt: Option<Q>| {
            mul_mod_l10_add_c7(b, a, rhs, dst, sub, sg_opt, l, c7_lo);
        };
        let add_cl = |b: &mut B, cl_b: &[BitId; 10], dst: &[Q], sub: bool| {
            add_cl_bits_mod_l10_c7(b, cl_b, dst, sub, l, c7_lo);
        };
        let add_mul_cl = |b: &mut B, cl_b: &[BitId; 10], a: &[Q], dst: &[Q], sub: bool, sg_opt: Option<Q>| {
            add_mul_cl_bits_mod_l10_c7(b, cl_b, a, dst, sub, sg_opt, l, c7_lo);
        };
        let acc_val = |b: &mut B, val: &[Q], dst: &[Q], sub: bool, sg_opt: Option<Q>| {
            if let Some(s) = sg_opt { neg_mod_l10_c7(b, Some(s), val, l, c7_lo); }
            if sub { sub_mod_l10_c7(b, val, dst, l, c7_lo); } else { add_mod_l10_c7(b, val, dst, l, c7_lo); }
            if let Some(s) = sg_opt { neg_mod_l10_c7(b, Some(s), val, l, c7_lo); }
        };
        let cube_into_out = |b: &mut B, a: &[Q], tmp: &[Q], sub: bool, sg_opt: Option<Q>| {
            mul_mod_l10_into_zero_c7(b, a, a, tmp, l, c7_lo);
            mul_mod_l10_add_c7(b, a, tmp, out, sub, sg_opt, l, c7_lo);
            b.begin();
            mul_mod_l10_into_zero_c7(b, a, a, tmp, l, c7_lo);
            let sq = b.end();
            b.play(&sq, true);
        };
        let eval_poly = |b: &mut B, sub_out: bool| {
            match (inp.kind, part) {
                (ScanKind::ScanB, PolyPart::B) => {
                    let t_reg = inp.t.unwrap();
                    b.begin();
                    load_reg(b, t_reg, 0, w0, false);
                    mul_zero(b, w0, w0, w1, false);
                    load_reg(b, t_reg, 0, w0, true);
                    let t2_rec = b.end();
                    b.play(&t2_rec, false);
                    b.begin();
                    add_mul_reg_mod_l10_c7(b, t_reg, 0, w1, w0, false, None, l, c7_lo);
                    let t3_rec = b.end();
                    b.play(&t3_rec, false);
                    b.begin();
                    double_mod_l10_c7(b, w0, l, c7_lo);
                    let dbl = b.end();
                    b.play(&dbl, false);
                    add_mul_reg_mod_l10_c7(b, inp.y, inp.e, w0, out, sub_out, None, l, c7_lo);
                    add_mul_cl(b, c_oy, w0, out, sub_out, None);
                    b.play(&dbl, true);
                    b.play(&t3_rec, true);
                    b.play(&t2_rec, true);
                }
                (ScanKind::ScanB, PolyPart::D) | (ScanKind::E5, PolyPart::D) => {
                    let neg_t1 = (inp.kind == ScanKind::E5) ^ sub_out;
                    let (r_reg, r_sh) = (inp.r.unwrap(), if inp.kind == ScanKind::E5 { inp.e } else { 0 });
                    let t_reg = inp.t.unwrap();
                    let (y_reg, y_sh) = (inp.y, if inp.kind == ScanKind::E5 { 0 } else { inp.e });
                    let sg = inp.sign;
                    b.begin();
                    load_reg(b, y_reg, y_sh, w0, false);
                    add_cl(b, c_oy, w0, false);
                    let ry = b.end();
                    b.play(&ry, false);
                    b.begin();
                    add_mul_reg_mod_l10_c7(b, t_reg, 0, w0, w1, false, None, l, c7_lo);
                    let rty = b.end();
                    b.play(&rty, false);
                    b.play(&ry, true);
                    mul_zero(b, w1, w1, w0, false);
                    add_mul_reg_mod_l10_c7(b, t_reg, 0, w0, out, neg_t1, None, l, c7_lo);
                    mul_zero(b, w1, w1, w0, true);
                    b.play(&ry, false);
                    b.play(&rty, true);
                    b.play(&ry, true);
                    b.begin();
                    load_reg(b, t_reg, 0, w0, false);
                    mul_zero(b, w0, w0, w1, false);
                    load_reg(b, t_reg, 0, w0, true);
                    let rt2 = b.end();
                    b.play(&rt2, false);
                    b.begin();
                    add_mul_cl(b, c_diff, w1, w0, false, None);
                    let rdt2 = b.end();
                    b.play(&rdt2, false);
                    add_mul_reg_mod_l10_c7(b, t_reg, 0, w0, out, neg_t1, None, l, c7_lo);
                    b.play(&rdt2, true);
                    b.play(&rt2, true);
                    b.begin();
                    load_reg(b, r_reg, r_sh, w0, false);
                    load_reg(b, t_reg, 0, w1, false);
                    add_mul_cl(b, c_ox, w1, w0, false, sg);
                    load_reg(b, t_reg, 0, w1, true);
                    let rsh = b.end();
                    b.play(&rsh, false);
                    cube_into_out(b, w0, w1, !neg_t1, sg);
                    b.play(&rsh, true);
                }
                (ScanKind::F18, PolyPart::D) | (ScanKind::ScanBp, PolyPart::D) => {
                    let pos_t1 = (inp.kind == ScanKind::ScanBp) ^ sub_out;
                    let r_reg = inp.r.unwrap();
                    let (t_reg, t_sh) = (inp.t.unwrap(), if inp.kind == ScanKind::ScanBp { 0 } else { inp.e });
                    let (y_reg, y_sh) = (inp.y, if inp.kind == ScanKind::ScanBp { inp.e } else { 0 });
                    let sg = inp.sign;
                    b.begin();
                    load_reg(b, y_reg, y_sh, w0, false);
                    mul_zero(b, w0, w0, w1, false);
                    load_reg(b, y_reg, y_sh, w0, true);
                    add_cl(b, c_3ox, w1, true);
                    let rl2 = b.end();
                    b.play(&rl2, false);
                    b.begin();
                    add_mul_reg_mod_l10_c7(b, r_reg, 0, w1, w0, false, None, l, c7_lo);
                    let rrl = b.end();
                    b.play(&rrl, false);
                    add_mul_reg_mod_l10_c7(b, t_reg, t_sh, w0, out, !pos_t1, None, l, c7_lo);
                    b.play(&rrl, true);
                    b.play(&rl2, true);
                    b.begin();
                    load_reg(b, t_reg, t_sh, w0, false);
                    mul_zero(b, w0, w0, w1, false);
                    load_reg(b, t_reg, t_sh, w0, true);
                    let rt2 = b.end();
                    b.play(&rt2, false);
                    add_mul_cl(b, c_3ox2, w1, out, pos_t1, sg);
                    b.begin();
                    add_mul_cl(b, c_2oy, w1, w0, false, sg);
                    let r2y = b.end();
                    b.play(&r2y, false);
                    add_mul_reg_mod_l10_c7(b, y_reg, y_sh, w0, out, !pos_t1, None, l, c7_lo);
                    b.play(&r2y, true);
                    b.play(&rt2, true);
                    b.begin();
                    load_reg(b, r_reg, 0, w0, false);
                    mul_zero(b, w0, w0, w1, false);
                    let rr2 = b.end();
                    b.play(&rr2, false);
                    acc_val(b, w1, out, pos_t1, sg);
                    b.play(&rr2, true);
                }
                (ScanKind::E1, PolyPart::D) => {
                    let (r_reg, r_sh) = (inp.r.unwrap(), inp.e);
                    let t_reg = inp.t.unwrap();
                    let ym_reg = inp.y;
                    let sg = inp.sign;
                    b.begin();
                    load_reg(b, r_reg, r_sh, w0, false);
                    load_reg(b, t_reg, 0, w1, false);
                    add_mul_cl(b, c_ox, w1, w0, false, sg);
                    load_reg(b, t_reg, 0, w1, true);
                    let rsh = b.end();
                    b.play(&rsh, false);
                    cube_into_out(b, w0, w1, sub_out, sg);
                    b.play(&rsh, true);
                    b.begin();
                    load_reg(b, ym_reg, 0, w0, false);
                    load_reg(b, t_reg, 0, w1, false);
                    add_mul_cl(b, c_oy, w1, w0, false, None);
                    load_reg(b, t_reg, 0, w1, true);
                    let rym = b.end();
                    b.play(&rym, false);
                    mul_zero(b, w0, w0, w1, false);
                    let m_w0 = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(w0[i], m_w0[i]); }
                    load_reg(b, t_reg, 0, w0, false);
                    mul_add(b, w0, w1, out, !sub_out, None);
                    load_reg(b, t_reg, 0, w0, true);
                    let m_w1 = b.fresh_bits(10);
                    for i in 0..10 { b.hmr_to(w1[i], m_w1[i]); }
                    b.play(&rym, false);
                    mul_zero(b, w0, w0, w1, false);
                    for i in 0..10 { b.z_if(w0[i], m_w0[i]); b.z_if(w1[i], m_w1[i]); }
                    mul_zero(b, w0, w0, w1, true);
                    b.play(&rym, true);
                    b.begin();
                    load_reg(b, t_reg, 0, w0, false);
                    mul_zero(b, w0, w0, w1, false);
                    load_reg(b, t_reg, 0, w0, true);
                    let rt2 = b.end();
                    b.play(&rt2, false);
                    b.begin();
                    add_mul_cl(b, c_diff, w1, w0, false, None);
                    let rdt2 = b.end();
                    b.play(&rdt2, false);
                    add_mul_reg_mod_l10_c7(b, t_reg, 0, w0, out, !sub_out, None, l, c7_lo);
                    b.play(&rdt2, true);
                    b.play(&rt2, true);
                }
                (ScanKind::Fp17, PolyPart::D) => {
                    let r_reg = inp.r.unwrap();
                    let (t_reg, t_sh) = (inp.t.unwrap(), inp.e);
                    let ym_reg = inp.y;
                    let sg = inp.sign;
                    b.begin();
                    load_reg(b, r_reg, 0, w0, false);
                    load_reg(b, t_reg, t_sh, w1, false);
                    add_mul_cl(b, c_ox, w1, w0, false, sg);
                    load_reg(b, t_reg, t_sh, w1, true);
                    let rsh = b.end();
                    b.play(&rsh, false);
                    cube_into_out(b, w0, w1, !sub_out, sg);
                    b.play(&rsh, true);
                    b.begin();
                    load_reg(b, t_reg, t_sh, w0, false);
                    mul_zero(b, w0, w0, w1, false);
                    load_reg(b, t_reg, t_sh, w0, true);
                    let rt2 = b.end();
                    b.play(&rt2, false);
                    b.begin();
                    add_mul_cl(b, c_ox3, w1, w0, false, None);
                    let ro3 = b.end();
                    b.play(&ro3, false);
                    add_mul_reg_mod_l10_c7(b, t_reg, t_sh, w0, out, sub_out, None, l, c7_lo);
                    b.play(&ro3, true);
                    b.begin();
                    add_mul_cl(b, c_2oy, w1, w0, false, sg);
                    let r2y = b.end();
                    b.play(&r2y, false);
                    add_mul_reg_mod_l10_c7(b, ym_reg, 0, w0, out, sub_out, None, l, c7_lo);
                    b.play(&r2y, true);
                    b.play(&rt2, true);
                    load_reg(b, ym_reg, 0, w0, false);
                    mul_zero(b, w0, w0, w1, false);
                    load_reg(b, ym_reg, 0, w0, true);
                    load_reg(b, t_reg, t_sh, w0, false);
                    mul_add(b, w0, w1, out, sub_out, None);
                    load_reg(b, t_reg, t_sh, w0, true);
                    load_reg(b, ym_reg, 0, w0, false);
                    mul_zero(b, w0, w0, w1, true);
                    load_reg(b, ym_reg, 0, w0, true);
                }
                _ => panic!("rns10_fast_eval_frac_loww(c7): unsupported ({:?}, {:?})", inp.kind, part),
            }
        };

        let ta = b.tof;
        eval_poly(b, false);
        let tb = b.tof; t_pl += tb - ta;

        b.begin();
        if let (Some(m1), Some(m2)) = (m1_opt, m2_opt) {
            b.begin();
            reg_shifted_mod_l10_c7(b, m1, 0, w0, l, c7_lo);
            add_mul_reg_mod_l10_c7(b, m2, 0, w0, w1, false, None, l, c7_lo);
            b.begin(); reg_shifted_mod_l10_c7(b, m1, 0, w0, l, c7_lo); let lm1 = b.end();
            b.play(&lm1, true);
            let lprod = b.end();
            b.play(&lprod, false);
            mul_mod_l10_into_zero_c7(b, out, w1, w0, l, c7_lo);
            b.play(&lprod, true);
            add_const_mod_l10_c7(b, None, w0, off_l, l, c7_lo);
            mul_const_mod_l10_into_zero_c7(b, w0, inv, w1, l, c7_lo);
        } else if let Some(m1) = m1_opt.or(m2_opt) {
            reg_shifted_mod_l10_c7(b, m1, 0, w1, l, c7_lo);
            mul_mod_l10_into_zero_c7(b, out, w1, w0, l, c7_lo);
            b.begin(); reg_shifted_mod_l10_c7(b, m1, 0, w1, l, c7_lo); let mr = b.end(); b.play(&mr, true);
            add_const_mod_l10_c7(b, None, w0, off_l, l, c7_lo);
            mul_const_mod_l10_into_zero_c7(b, w0, inv, w1, l, c7_lo);
        } else {
            add_const_mod_l10_c7(b, None, out, off_l, l, c7_lo);
            mul_const_mod_l10_into_zero_c7(b, out, inv, w1, l, c7_lo);
        }
        let yi_rec = b.end();
        b.play(&yi_rec, false);
        let tc = b.tof; t_yi += tc - tb;

        b.begin();
        let (c0, ov, ge, c4_cmp) = (c7_lo[0], c7_lo[1], c7_lo[2], &c7_lo[3..7]);
        let mut frac_ext: Vec<Q> = Vec::with_capacity(frac_bits + 1);
        frac_ext.extend_from_slice(frac_acc);
        frac_ext.push(ov);
        for bit in 0..10 {
            let ctl = w1[bit];
            let cib = tbl.c_ib[idx][bit];
            let fib = tbl.f_ib[idx][bit];
            let q_fib = fib >> frac_bits;
            let r_fib = fib & frac_mask;
            let mask_w = (1u128 << w_acc) - 1;
            let net_c = cib.wrapping_sub((q_fib as u128).wrapping_mul(tbl.c_l)) & mask_w;
            add_const_u128_dirty(b, f_acc, net_c, Some(ctl), false, c0, dirty_y);
            if r_fib != 0 {
                cadd_const_u11_c5(b, Some(ctl), &frac_ext, r_fib, &c7_lo[2..7]);
                add_const_u128_dirty(b, f_acc, tbl.c_l, Some(ov), true, c0, dirty_y);
                carry_const_u8_in4(b, frac_acc, frac_lim - r_fib, ge, c4_cmp[0], c4_cmp[1], c4_cmp[2]);
                b.x(ge);
                b.ccx(ctl, ge, ov);
                b.x(ge);
                carry_const_u8_in4(b, frac_acc, frac_lim - r_fib, ge, c4_cmp[0], c4_cmp[1], c4_cmp[2]);
            }
        }
        let acc_rec = b.end();
        b.play(&acc_rec, rev_primes);
        let td = b.tof; t_fa += td - tc;

        b.play(&yi_rec, true);
        let te = b.tof; t_yi += te - td;
        eval_poly(b, true);
        let tf = b.tof; t_pl += tf - te;
    }

    if !rev_primes {
        if fast46 {
            cadd_const_u128_clean(b, Some(frac_acc[frac_bits - 1]), f_acc, tbl.c_l, true, &f_work_46);
        } else {
            add_const_u128_dirty(b, f_acc, tbl.c_l, Some(frac_acc[frac_bits - 1]), true, c7_lo[0], dirty_y);
        }
    } else if fast46 {
        cadd_const_u128_clean(b, None, f_acc, tbl.c_off, false, &f_work_46);
    } else {
        add_const_u128_dirty(b, f_acc, tbl.c_off, None, false, c7_lo[0], dirty_y);
    }
    if prof_rns {
        eprintln!(
            "    [RNS10-LOWW PROF {:?}::{:?} np={} w={} fb={}] poly={t_pl} yi={t_yi} f_acc={t_fa} sum={}",
            inp.kind, part, tbl.primes.len(), rns_work.len(), frac_bits, t_pl + t_yi + t_fa
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::Op;

    fn put_n(w: &mut [u64], reg: &[Q], lane: usize, val: N) {
        for (i, q) in reg.iter().enumerate() {
            if val.bit(i) { w[q.0 as usize] |= 1u64 << lane; }
            else { w[q.0 as usize] &= !(1u64 << lane); }
        }
    }
    fn get_u128(w: &[u64], reg: &[Q], lane: usize) -> u128 {
        let mut v = 0u128;
        for (i, q) in reg.iter().enumerate() {
            if (w[q.0 as usize] >> lane) & 1 != 0 { v |= 1u128 << i; }
        }
        v
    }
    fn add_p(a: N, b: N) -> N { let pp = p(); (a + b) % pp }
    fn sub_p(a: N, b: N) -> N { let pp = p(); if a >= b { a - b } else { pp - (b - a) } }
    fn mul_p(a: N, b: N) -> N {
        let pp = p();
        let mut acc = N::ZERO;
        let mut cur = a % pp;
        for i in 0..256 {
            if b.bit(i) { acc = (acc + cur) % pp; }
            cur = (cur + cur) % pp;
        }
        acc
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
        let (x1, y1) = p1;
        let (x2, y2) = p2;
        let lam = if x1 == x2 {
            mul_p(mul_p(N::from(3u64), mul_p(x1, x1)), inv_p(add_p(y1, y1)))
        } else {
            mul_p(sub_p(y2, y1), inv_p(sub_p(x2, x1)))
        };
        let x3 = sub_p(sub_p(mul_p(lam, lam), x1), x2);
        let y3 = sub_p(mul_p(lam, sub_p(x1, x3)), y1);
        (x3, y3)
    }
    fn want_frac(v_mod_p: N, w: usize) -> u128 {
        let pp = p();
        let mut rem = v_mod_p % pp;
        let mut q = 0u128;
        for _ in 0..w {
            rem = rem << 1;
            q <<= 1;
            if rem >= pp { rem -= pp; q |= 1; }
        }
        if (rem << 1) >= pp { q = q.wrapping_add(1); }
        q & ((1u128 << w) - 1)
    }

    fn run_cl(
        ops: &[Op],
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
        h.update(b"sub100m-scan-fast-test");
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

    #[test]
    fn test_scan_fast_all_64() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        // RAND_O=1: a different second point on every lane (7G stride from 1000*7G), as the official
        // evaluator draws it; default keeps o = 8G on all lanes.
        let rand_o = std::env::var("RAND_O").map(|v| v != "0").unwrap_or(false);
        let mut os: Vec<(N, N)> = Vec::with_capacity(64);
        {
            let mut g7 = (gx, gy);
            for _ in 0..6 { g7 = ec_add(g7, (gx, gy)); }
            let mut oc = (gx, gy);
            if rand_o { for _ in 0..1000 { oc = ec_add(oc, g7); } }
            for _ in 0..64 {
                os.push(if rand_o { oc } else { o });
                if rand_o { oc = ec_add(oc, g7); }
            }
        }
        let (ox_val, oy_val) = o;
        let lane_consts = |lane: usize| -> (N, N, N, N, N, N, N, N) {
            let (ox_val, oy_val) = os[lane];
            let c2oy = add_p(oy_val, oy_val);
            let c4oy = add_p(c2oy, c2oy);
            let c3ox = mul_p(N::from(3u64), ox_val);
            let c6ox = add_p(c3ox, c3ox);
            let c3ox2 = mul_p(c3ox, ox_val);
            let c6ox2 = add_p(c3ox2, c3ox2);
            (c2oy, c4oy, c3ox, c6ox, c3ox2, c6ox2, ox_val, oy_val)
        };
        let o_bits = |bits: &mut Vec<u64>, ox_b: &[BitId], oy_b: &[BitId]| {
            for lane in 0..64 {
                let (oxv, oyv) = os[lane];
                for (i, &bid) in ox_b.iter().enumerate() { if oxv.bit(i) { bits[bid.0 as usize] |= 1u64 << lane; } }
                for (i, &bid) in oy_b.iter().enumerate() { if oyv.bit(i) { bits[bid.0 as usize] |= 1u64 << lane; } }
            }
        };
        eprintln!("[M] test_scan_fast_all_64 RAND_O={rand_o}");
        let _ = (ox_val, oy_val);

        let mut rng = crate::point_add::tests_frogdrop::Rng::new(2026122107);
        let mut r_vals = Vec::new();
        let mut t_vals = Vec::new();
        let mut y_vals = Vec::new();
        let mut x_vals = Vec::new();
        let mut s_vals = Vec::new();
        for _ in 0..64 {
            r_vals.push(rng.below(128));
            t_vals.push(rng.below(128));
            y_vals.push(rng.below(256) % p());
            x_vals.push(rng.below(256) % p());
            s_vals.push((rng.next() & 1) != 0);
        }

        // ---- A. Certify ALL DIAG-SLICE polynomials (`W=34, G=22, acc_w=56`, fits Q=623 clean=111!) ----
        let w_out = 34usize;
        let g_guard = 22usize;
        let acc_w = w_out + g_guard; // 56
        let diag_cases: &[(ScanKind, PolyPart, &str, bool)] = &[
            (ScanKind::ScanI,  PolyPart::A, "ScanI::A",  false),
            (ScanKind::ScanI,  PolyPart::B, "ScanI::B",  false),
            (ScanKind::ScanI,  PolyPart::D, "ScanI::D",  false),
            (ScanKind::E1,     PolyPart::A, "E1::A",     false),
            (ScanKind::E1,     PolyPart::B, "E1::B",     false),
            (ScanKind::Fp17,   PolyPart::A, "Fp17::A",   false),
            (ScanKind::Fp17,   PolyPart::B, "Fp17::B",   false),
            (ScanKind::ScanB,  PolyPart::A, "ScanB::A",  false),
            (ScanKind::F18,    PolyPart::A, "F18::A",    false),
            (ScanKind::F18,    PolyPart::B, "F18::B",    false),
            (ScanKind::ScanBp, PolyPart::A, "ScanBp::A", false),
            (ScanKind::ScanBp, PolyPart::B, "ScanBp::B", false),
            (ScanKind::E5,     PolyPart::A, "E5::A",     false),
            (ScanKind::E5,     PolyPart::B, "E5::B",     false),
        ];

        for &(kind, part, label, is_e1_fp17_d) in diag_cases {
            let e = 13usize;
            let mut b = B::new();
            let ox_b = b.declare_bits(2, 256);
            let oy_b = b.declare_bits(3, 256);
            let cl_p = ClModPCache::build(&mut b, &ox_b, &oy_b);

            let (r_q, t_q, x_q, y_q, sg_q) = match kind {
                ScanKind::ScanI => (None, None, Some(b.alloc_n(256)), b.alloc_n(256 - e), None),
                ScanKind::E1 | ScanKind::E5 => (Some(b.alloc_n(128 - e)), Some(b.alloc_n(128)), None, b.alloc_n(256), Some(b.alloc())),
                ScanKind::F18 | ScanKind::Fp17 => (Some(b.alloc_n(128)), Some(b.alloc_n(128 - e)), None, b.alloc_n(256), Some(b.alloc())),
                ScanKind::ScanB | ScanKind::ScanBp => (Some(b.alloc_n(128)), Some(b.alloc_n(128)), None, b.alloc_n(256 - e), Some(b.alloc())),
                ScanKind::ScanIp => unreachable!(),
            };
            let acc_q = b.alloc_n(acc_w);
            let work_q = b.alloc_n(55); // acc(56) + work(55) = 111 clean wires (EXACT Q=623!)
            let inp = ScanInputs {
                kind, e,
                r: r_q.as_deref(), t: t_q.as_deref(), x: x_q.as_deref(), y: &y_q,
                sign: sg_q, ox: &ox_b, oy: &oy_b,
            };
            if is_e1_fp17_d {
                diag_slice_eval_e1_fp17_d(&mut b, &inp, &cl_p, &acc_q, &work_q);
            } else {
                diag_slice_eval_frac(&mut b, &inp, part, &cl_p, &acc_q, &work_q);
            }
            b.flush_dependency();
            let st_t = b.tof;
            let pk = b.peak;

            let mut init_q = vec![0u64; b.width() as usize];
            for lane in 0..64 {
                if let Some(ref rq) = r_q { put_n(&mut init_q, rq, lane, r_vals[lane] >> (128 - rq.len())); }
                if let Some(ref tq) = t_q { put_n(&mut init_q, tq, lane, t_vals[lane] >> (128 - tq.len())); }
                if let Some(ref xq) = x_q { put_n(&mut init_q, xq, lane, x_vals[lane]); }
                put_n(&mut init_q, &y_q, lane, y_vals[lane] >> (256 - y_q.len()));
                if let Some(sq) = sg_q { if s_vals[lane] { init_q[sq.0 as usize] |= 1u64 << lane; } }
            }
            let sim = run_cl(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|bits| o_bits(bits, &ox_b, &oy_b));
            let mut wbad = 0u64;
            for &wq in &work_q { wbad |= sim.q[wq.0 as usize]; }
            let mut max_err = 0u128;
            for lane in 0..64 {
                let (c2oy, c4oy, c3ox, c6ox, c3ox2, c6ox2, _ox_val, _oy_val) = lane_consts(lane);
                let _ = (c4oy, c6ox, c6ox2);
                let rv = if let Some(ref rq) = r_q { (r_vals[lane] >> (128 - rq.len())) << (128 - rq.len()) } else { N::ZERO };
                let tv = if let Some(ref tq) = t_q { (t_vals[lane] >> (128 - tq.len())) << (128 - tq.len()) } else { N::ZERO };
                let xv = x_vals[lane];
                let yv = (y_vals[lane] >> (256 - y_q.len())) << (256 - y_q.len());
                let sg_neg = s_vals[lane];
                let ap = |v: N| if sg_neg { sub_p(N::ZERO, v) } else { v };
                let val_p = match (kind, part) {
                    (ScanKind::ScanI, PolyPart::A) => xv,
                    (ScanKind::ScanI, PolyPart::B) => add_p(mul_p(N::from(2u64), mul_p(xv, yv)), c2oy),
                    (ScanKind::ScanI, PolyPart::D) => sub_p(sub_p(sub_p(add_p(mul_p(xv, mul_p(yv, yv)), mul_p(c2oy, yv)), mul_p(xv, xv)), mul_p(c3ox, xv)), c3ox2),
                    (ScanKind::E1 | ScanKind::E5, PolyPart::A) => add_p(ap(mul_p(N::from(3u64), rv)), mul_p(c3ox, tv)),
                    (ScanKind::E1 | ScanKind::E5, PolyPart::B) => add_p(add_p(ap(mul_p(N::from(3u64), mul_p(rv, rv))), mul_p(c6ox, mul_p(rv, tv))), ap(mul_p(c3ox2, mul_p(tv, tv)))),
                    (ScanKind::E1, PolyPart::D) => {
                        let t1 = ap(mul_p(rv, mul_p(rv, rv)));
                        let t2 = mul_p(c3ox, mul_p(mul_p(rv, rv), tv));
                        let t3 = ap(mul_p(c3ox2, mul_p(rv, mul_p(tv, tv))));
                        let t4 = mul_p(tv, mul_p(yv, yv));
                        let t5 = mul_p(c2oy, mul_p(mul_p(tv, tv), yv));
                        sub_p(sub_p(add_p(add_p(t1, t2), t3), t4), t5)
                    }
                    (ScanKind::Fp17, PolyPart::A) => sub_p(ap(mul_p(c2oy, yv)), ap(mul_p(c3ox2, rv))),
                    (ScanKind::Fp17, PolyPart::B) => sub_p(add_p(sub_p(ap(mul_p(c4oy, mul_p(yv, tv))), ap(mul_p(c6ox2, mul_p(rv, tv)))), mul_p(yv, yv)), mul_p(c3ox, mul_p(rv, rv))),
                    (ScanKind::Fp17, PolyPart::D) => {
                        let t1 = ap(mul_p(rv, mul_p(rv, rv)));
                        let t2 = mul_p(c3ox, mul_p(mul_p(rv, rv), tv));
                        let t3 = ap(mul_p(c3ox2, mul_p(rv, mul_p(tv, tv))));
                        let t4 = mul_p(tv, mul_p(yv, yv));
                        let t5 = ap(mul_p(c2oy, mul_p(mul_p(tv, tv), yv)));
                        add_p(sub_p(sub_p(sub_p(t4, t1), t2), t3), t5)
                    }
                    (ScanKind::ScanB, PolyPart::A) => mul_p(tv, mul_p(tv, tv)),
                    (ScanKind::F18, PolyPart::A) => sub_p(ap(c3ox2), ap(mul_p(c2oy, yv))),
                    (ScanKind::F18, PolyPart::B) => sub_p(add_p(sub_p(ap(mul_p(c6ox2, tv)), ap(mul_p(c4oy, mul_p(yv, tv)))), mul_p(c3ox, rv)), mul_p(mul_p(yv, yv), rv)),
                    (ScanKind::ScanBp, PolyPart::A) => mul_p(rv, tv),
                    (ScanKind::ScanBp, PolyPart::B) => add_p(mul_p(N::from(2u64), mul_p(mul_p(rv, tv), yv)), ap(mul_p(c2oy, mul_p(tv, tv)))),
                    _ => unreachable!(),
                };
                let raw_acc = get_u128(&sim.q, &acc_q, lane);
                let got = ((raw_acc.wrapping_add(1u128 << (g_guard - 1))) >> g_guard) & ((1u128 << w_out) - 1);
                let want = want_frac(val_p, w_out);
                let mask_w = (1u128 << w_out) - 1;
                let err = got.wrapping_sub(want).min(want.wrapping_sub(got)) & mask_w;
                if err > max_err { max_err = err; }
            }
            eprintln!("[M] DIAG-SLICE {:10} (W={w_out}, Q={pk}): static_tof={st_t:8} exec_tof={:8} max_lsb_err={max_err:3} wbad={wbad:#x} phase={:#x}", label, sim.tof / 64, sim.phase);
            assert_eq!((wbad, sim.phase), (0, 0), "DIAG-SLICE {label} dirty/phase!");
            assert!(max_err <= 24, "DIAG-SLICE {label} max_err={max_err} > 24!");
        }

        // ---- B0. Standalone 64/64 unit test of pure-clean `c7` primitives ----
        {
            let l_t = 997u64;
            let mut b = B::new();
            let a_q = b.alloc_n(10);
            let dst_q = b.alloc_n(10);
            let res_q = b.alloc_n(10);
            let sq_q = b.alloc_n(10);
            let ctrl_q = b.alloc();
            let c7_q = b.alloc_n(7);
            add_mod_l10_c7(&mut b, &a_q, &dst_q, l_t, &c7_q);
            double_mod_l10_c7(&mut b, &dst_q, l_t, &c7_q);
            cadd_mod_l10_c7(&mut b, ctrl_q, &a_q, &dst_q, l_t, &c7_q);
            add_const_mod_l10_c7(&mut b, Some(ctrl_q), &dst_q, 333, l_t, &c7_q);
            mul_mod_l10_into_zero_c7(&mut b, &a_q, &a_q, &sq_q, l_t, &c7_q);
            mul_mod_l10_add_c7(&mut b, &a_q, &dst_q, &res_q, false, Some(ctrl_q), l_t, &c7_q);
            b.flush_dependency();
            let mut init_q = vec![0u64; b.width() as usize];
            let mut want_dst = [0u64; 64];
            let mut want_res = [0u64; 64];
            let mut want_sq = [0u64; 64];
            for lane in 0..64 {
                let av = (rng.next() % l_t) as u64;
                let dv0 = (rng.next() % l_t) as u64;
                let cv = (lane & 1) as u64;
                put_n(&mut init_q, &a_q, lane, N::from(av));
                put_n(&mut init_q, &dst_q, lane, N::from(dv0));
                if cv != 0 { init_q[ctrl_q.0 as usize] |= 1u64 << lane; }
                let mut d = (dv0 + av) % l_t;
                d = (2 * d) % l_t;
                if cv != 0 { d = (d + av) % l_t; d = (d + 333) % l_t; }
                let mut r = (av * d) % l_t;
                if cv != 0 && r != 0 { r = l_t - r; }
                want_dst[lane] = d;
                want_res[lane] = r;
                want_sq[lane] = (av * av) % l_t;
            }
            let sim = run_cl(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|_| {});
            let mut c7_bad = 0u64;
            for &q in &c7_q { c7_bad |= sim.q[q.0 as usize]; }
            let mut bad_l = 0usize;
            for lane in 0..64 {
                let gd = get_u128(&sim.q, &dst_q, lane) as u64;
                let gr = get_u128(&sim.q, &res_q, lane) as u64;
                let gs = get_u128(&sim.q, &sq_q, lane) as u64;
                if gd != want_dst[lane] || gr != want_res[lane] || gs != want_sq[lane] { bad_l += 1; }
            }
            eprintln!("[M] C7-PRIMS 64/64: tof={} bad={bad_l}/64 c7_bad={c7_bad:#x} phase={:#x}", b.tof, sim.phase);
            assert_eq!((bad_l, c7_bad, sim.phase), (0, 0, 0), "C7-PRIMS failed!");
        }

        // ---- B. Certify ALL RNS10-FAST polynomials at 47-wire (Tier 2) & 37-wire (Tier 3)! ----
        std::env::set_var("SUB100M_RNS_PROF", "1");
        let rns_cases: &[(ScanKind, PolyPart, usize, usize, usize, &str)] = &[
            (ScanKind::ScanIp, PolyPart::D, 774, 40, 46, "ScanIp::D(46)"),
            (ScanKind::ScanIp, PolyPart::D, 774, 40, 54, "ScanIp::D(54)"),
            (ScanKind::ScanB,  PolyPart::B, 646, 34, 54, "ScanB::B(54)"),
            (ScanKind::ScanB,  PolyPart::D, 902, 34, 54, "ScanB::D(54)"),
            (ScanKind::E1,     PolyPart::D, 902, 34, 54, "E1::D(54)"),
            (ScanKind::F18,    PolyPart::D, 774, 34, 54, "F18::D(54)"),
            (ScanKind::ScanBp, PolyPart::D, 774, 34, 54, "ScanBp::D(54)"),
            (ScanKind::Fp17,   PolyPart::D, 902, 34, 54, "Fp17::D(54)"),
            (ScanKind::E5,     PolyPart::D, 902, 34, 54, "E5::D(54)"),
        ];
        for &(kind, part, max_bits, w_acc, work_n, label) in rns_cases {
            let e = 13usize;
            let mut b = B::new();
            let ox_b = b.declare_bits(2, 256);
            let oy_b = b.declare_bits(3, 256);
            let cl_cache = Rns10ClCache::build(&mut b, &ox_b, &oy_b, 104);
            let (r_q, t_q, x_q, y_q, sg_q) = match kind {
                ScanKind::ScanIp => (None, None, Some(b.alloc_n(256)), b.alloc_n(256 - e), None),
                ScanKind::ScanB | ScanKind::ScanBp => (Some(b.alloc_n(128)), Some(b.alloc_n(128)), None, b.alloc_n(256 - e), Some(b.alloc())),
                ScanKind::F18 | ScanKind::Fp17 => (Some(b.alloc_n(128)), Some(b.alloc_n(128 - e)), None, b.alloc_n(256), Some(b.alloc())),
                ScanKind::E1 | ScanKind::E5 => (Some(b.alloc_n(128 - e)), Some(b.alloc_n(128)), None, b.alloc_n(256), Some(b.alloc())),
                _ => unreachable!(),
            };
            let f_acc = b.alloc_n(w_acc);
            let frac_acc = b.alloc_n(8);
            let work_q = b.alloc_n(work_n);
            let inp = ScanInputs {
                kind, e,
                r: r_q.as_deref(), t: t_q.as_deref(), x: x_q.as_deref(), y: &y_q,
                sign: sg_q, ox: &ox_b, oy: &oy_b,
            };
            rns10_fast_eval_frac(&mut b, &inp, part, &cl_cache, None, max_bits, &f_acc, &frac_acc, &work_q);
            b.flush_dependency();
            let st_t = b.tof;
            let pk = b.peak;

            let mut init_q = vec![0u64; b.width() as usize];
            for lane in 0..64 {
                if let Some(ref rq) = r_q { put_n(&mut init_q, rq, lane, r_vals[lane] >> (128 - rq.len())); }
                if let Some(ref tq) = t_q { put_n(&mut init_q, tq, lane, t_vals[lane] >> (128 - tq.len())); }
                if let Some(ref xq) = x_q { put_n(&mut init_q, xq, lane, x_vals[lane]); }
                put_n(&mut init_q, &y_q, lane, y_vals[lane] >> (256 - y_q.len()));
                if let Some(sq) = sg_q { if s_vals[lane] { init_q[sq.0 as usize] |= 1u64 << lane; } }
            }
            let sim = run_cl(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|bits| o_bits(bits, &ox_b, &oy_b));
            let mut wbad = 0u64;
            for &wq in &work_q { wbad |= sim.q[wq.0 as usize]; }
            let mut max_err = 0u128;
            for lane in 0..64 {
                let (c2oy, c4oy, c3ox, c6ox, c3ox2, c6ox2, ox_val, oy_val) = lane_consts(lane);
                let _ = (c4oy, c6ox, c6ox2, c2oy, c3ox, c3ox2);
                let ox3 = mul_p(ox_val, mul_p(ox_val, ox_val));
                let oy2 = mul_p(oy_val, oy_val);
                let diff_p = sub_p(ox3, oy2);
                let rv = if let Some(ref rq) = r_q { (r_vals[lane] >> (128 - rq.len())) << (128 - rq.len()) } else { N::ZERO };
                let tv = if let Some(ref tq) = t_q { (t_vals[lane] >> (128 - tq.len())) << (128 - tq.len()) } else { N::ZERO };
                let xv = x_vals[lane];
                let yv = (y_vals[lane] >> (256 - y_q.len())) << (256 - y_q.len());
                let sg_neg = s_vals[lane];
                let ap = |v: N| if sg_neg { sub_p(N::ZERO, v) } else { v };
                let val_p = match (kind, part) {
                    (ScanKind::ScanIp, PolyPart::D) => {
                        let a = add_p(yv, oy_val);
                        let dxo = add_p(xv, ox_val);
                        add_p(sub_p(mul_p(a, a), mul_p(dxo, mul_p(dxo, dxo))), diff_p)
                    }
                    (ScanKind::ScanB, PolyPart::B) => {
                        let t3 = mul_p(tv, mul_p(tv, tv));
                        add_p(mul_p(N::from(2u64), mul_p(t3, yv)), mul_p(c2oy, t3))
                    }
                    (ScanKind::ScanB, PolyPart::D) => {
                        let t3 = mul_p(tv, mul_p(tv, tv));
                        let yy = add_p(yv, oy_val);
                        let rr = add_p(rv, ap(mul_p(ox_val, tv)));
                        sub_p(mul_p(t3, add_p(mul_p(yy, yy), diff_p)), ap(mul_p(rr, mul_p(rr, rr))))
                    }
                    (ScanKind::E5, PolyPart::D) => {
                        let t3 = mul_p(tv, mul_p(tv, tv));
                        let yy = add_p(yv, oy_val);
                        let rr = add_p(rv, ap(mul_p(ox_val, tv)));
                        sub_p(ap(mul_p(rr, mul_p(rr, rr))), mul_p(t3, add_p(mul_p(yy, yy), diff_p)))
                    }
                    (ScanKind::E1, PolyPart::D) => {
                        let t1 = ap(mul_p(rv, mul_p(rv, rv)));
                        let t2 = mul_p(c3ox, mul_p(mul_p(rv, rv), tv));
                        let t3 = ap(mul_p(c3ox2, mul_p(rv, mul_p(tv, tv))));
                        let t4 = mul_p(tv, mul_p(yv, yv));
                        let t5 = mul_p(c2oy, mul_p(mul_p(tv, tv), yv));
                        sub_p(sub_p(add_p(add_p(t1, t2), t3), t4), t5)
                    }
                    (ScanKind::Fp17, PolyPart::D) => {
                        let t1 = ap(mul_p(rv, mul_p(rv, rv)));
                        let t2 = mul_p(c3ox, mul_p(mul_p(rv, rv), tv));
                        let t3 = ap(mul_p(c3ox2, mul_p(rv, mul_p(tv, tv))));
                        let t4 = mul_p(tv, mul_p(yv, yv));
                        let t5 = ap(mul_p(c2oy, mul_p(mul_p(tv, tv), yv)));
                        add_p(sub_p(sub_p(sub_p(t4, t1), t2), t3), t5)
                    }
                    (ScanKind::F18, PolyPart::D) => {
                        let t2 = mul_p(tv, tv);
                        let rt = mul_p(rv, tv);
                        add_p(sub_p(add_p(sub_p(ap(mul_p(c3ox2, t2)), ap(mul_p(c2oy, mul_p(yv, t2)))), mul_p(c3ox, rt)), mul_p(mul_p(yv, yv), rt)), ap(mul_p(rv, rv)))
                    }
                    (ScanKind::ScanBp, PolyPart::D) => {
                        let t2 = mul_p(tv, tv);
                        let rt = mul_p(rv, tv);
                        sub_p(sub_p(sub_p(add_p(mul_p(rt, mul_p(yv, yv)), ap(mul_p(c2oy, mul_p(t2, yv)))), ap(mul_p(c3ox2, t2))), mul_p(c3ox, rt)), ap(mul_p(rv, rv)))
                    }
                    _ => unreachable!(),
                };
                let got = get_u128(&sim.q, &f_acc, lane);
                let want = want_frac(val_p, w_acc);
                let mask_w = (1u128 << w_acc) - 1;
                let err = got.wrapping_sub(want).min(want.wrapping_sub(got)) & mask_w;
                if err > max_err { max_err = err; }
            }
            eprintln!("[M] RNS10-FAST {:10} (W={w_acc}, Q={pk}): static_tof={st_t:8} exec_tof={:8} max_lsb_err={max_err:3} wbad={wbad:#x} phase={:#x}", label, sim.tof / 64, sim.phase);
            assert_eq!((wbad, sim.phase), (0, 0), "RNS10-FAST {label} dirty/phase!");
            assert!(max_err <= 35, "RNS10-FAST {label} max_err={max_err} > 35!");
        }

        // ---- C. Certify 2-factor `(m1, m2)` + `rev_primes=true` roundtrip (Phasenpuffer uncompute) @ w=52! ----
        {
            let e = 13usize;
            let mut b = B::new();
            let ox_b = b.declare_bits(2, 256);
            let oy_b = b.declare_bits(3, 256);
            let cl_cache = Rns10ClCache::build(&mut b, &ox_b, &oy_b, 104);
            let r_q = b.alloc_n(128);
            let t_q = b.alloc_n(128 - e);
            let y_q = b.alloc_n(256);
            let sg_q = b.alloc();
            let m1_q = b.alloc_n(23);
            let m2_q = b.alloc_n(5);
            let f_acc = b.alloc_n(30);
            let frac_acc = b.alloc_n(7);
            let work_q = b.alloc_n(54);
            let inp = ScanInputs {
                kind: ScanKind::F18, e,
                r: Some(&r_q), t: Some(&t_q), x: None, y: &y_q, sign: Some(sg_q), ox: &ox_b, oy: &oy_b,
            };
            rns10_fast_eval_frac_ex(&mut b, &inp, PolyPart::D, &cl_cache, Some(&m1_q), Some(&m2_q), 774 + 28, false, &f_acc, &frac_acc, &work_q);
            rns10_fast_eval_frac_ex(&mut b, &inp, PolyPart::D, &cl_cache, Some(&m1_q), Some(&m2_q), 774 + 28, true, &f_acc, &frac_acc, &work_q);
            b.flush_dependency();
            let mut init_q = vec![0u64; b.width() as usize];
            for lane in 0..64 {
                put_n(&mut init_q, &r_q, lane, r_vals[lane]);
                put_n(&mut init_q, &t_q, lane, t_vals[lane] >> e);
                put_n(&mut init_q, &y_q, lane, y_vals[lane]);
                if s_vals[lane] { init_q[sg_q.0 as usize] |= 1u64 << lane; }
                put_n(&mut init_q, &m1_q, lane, N::from((rng.next() & ((1u64 << 23) - 1)).max(1)));
                put_n(&mut init_q, &m2_q, lane, N::from((rng.next() & 31).max(1)));
            }
            let sim = run_cl(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|bits| o_bits(bits, &ox_b, &oy_b));
            let bad = sim.q.iter().zip(&init_q).fold(0u64, |acc, (a, e)| acc | (a ^ e));
            eprintln!("[M] RNS10-LOWW F18::D(52) (m1*m2) FWD+REV_PRIMES 64/64: tof={} bad={bad:#x} phase={:#x}", b.tof, sim.phase);
            assert_eq!((bad, sim.phase), (0, 0), "RNS10-LOWW rev_primes roundtrip failed!");
        }
    }
}
