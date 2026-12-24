//! `Chli-Pruefer`: Exact Direct Finite-Difference Quadratic Scanner for `Q = 640` (`E1, F18, Fp17, E5, ScanB, ScanBp, ScanI`).
//!
//! Recovers the exact `e`-bit erased low limb `dst[0..e]` (`0^e -> delta`, with phase repayment `Z_if(dst, m_bits)`)
//! solving `A * delta^2 + B * delta + D == 0 (mod P)` over `delta in [0, 2^e)` using:
//!   - `f0 = {D / P}` (`RNS10-FAST` or `DIAG-SLICE`, `0` kept guard wires for `RNS10-FAST`)
//!   - `f1 = {B / P}` (`DIAG-SLICE` or compact `56`-wire `RNS10-FAST` for `ScanB::B`)
//!   - `f2 = {A / P}` (zero-`mul_977` exact Cuccaro evaluator: degree-1 mod-P classical doubling for `E1/E5/F18/Fp17`,
//!     direct `r*t` for `ScanBp`, direct `t^3` for `ScanB`, direct wire view `dx` for `ScanI`)
//!   - Reversible `2^e`-step finite-difference sweep `(v += d1, d1 += 2*f2)` with zero-test `hit` -> CNOT into `dst`!

#![allow(dead_code)]

use crate::circuit::{BitId, QubitId as Q};
use super::arith::{down_m, up_m, Dm};
use super::builder::B;
use super::sub100m_scan::{
    add_const_u128_dirty, add_cuccaro, cadd_cuccaro, cmp_lt_cuccaro, csub_cuccaro, sub_cuccaro,
    zero_test_dirty, PolyPart, Rns10ClCache, ScanInputs, ScanKind,
};
use super::sub100m_scan_fast::{
    diag_slice_eval_frac, rns10_fast_eval_frac, ClModPCache,
};

// =========================================================================
// 1. LOW-WIRE EXACT CUCCARO FRACTIONAL EVALUATORS FOR `A` (`f2`)
// =========================================================================

/// Controlled `acc[dst_off..] += (or -=) src[0..]` (truncated at `acc.len()`), propagating carry
/// into `acc[dst_off + len .. acc.len()]` using ONLY 2 clean wires (`c0`, `ov`) + `dirty`!
fn cadd_slice_cuccaro(
    b: &mut B,
    ctrl: Q,
    acc: &[Q],
    dst_off: usize,
    src: &[Q],
    sub: bool,
    c0: Q,
    ov: Q,
    dirty: &[Q],
) {
    let acc_w = acc.len();
    if dst_off >= acc_w || src.is_empty() {
        return;
    }
    let len = src.len().min(acc_w - dst_off);
    let dst_lo = &acc[dst_off..dst_off + len];
    let dst_hi = &acc[dst_off + len..acc_w];
    let src_sl = &src[..len];

    if dst_hi.is_empty() {
        if sub {
            csub_cuccaro(b, ctrl, dst_lo, src_sl, c0);
        } else {
            cadd_cuccaro(b, ctrl, dst_lo, src_sl, c0);
        }
        return;
    }
    if len == 1 {
        // Controlled +/- 1 into acc[dst_off..acc_w] gated on (ctrl & src_sl[0])!
        b.and_c(ctrl, src_sl[0], ov);
        add_const_u128_dirty(b, &acc[dst_off..acc_w], 1, Some(ov), sub, c0, dirty);
        b.and_u(ctrl, src_sl[0], ov);
        return;
    }
    // Exact Cuccaro carry-out `ov` into `dst_hi`, then uncompute `ov` using the inverted carry tree!
    if sub {
        let u = up_m(b, dst_lo, src_sl, c0, true);
        b.play(&u, false);
        b.ccx(ctrl, src_sl[len - 1], ov);
        let d = down_m(b, dst_lo, src_sl, c0, Dm::Cond(ctrl), true);
        b.play(&d, false);
        add_const_u128_dirty(b, dst_hi, 1, Some(ov), true, c0, dirty);
        let u2 = up_m(b, dst_lo, src_sl, c0, false);
        b.play(&u2, false);
        b.ccx(ctrl, src_sl[len - 1], ov);
        b.play(&u2, true);
    } else {
        let u = up_m(b, dst_lo, src_sl, c0, false);
        b.play(&u, false);
        b.ccx(ctrl, src_sl[len - 1], ov);
        let d = down_m(b, dst_lo, src_sl, c0, Dm::Cond(ctrl), false);
        b.play(&d, false);
        add_const_u128_dirty(b, dst_hi, 1, Some(ov), false, c0, dirty);
        let u2 = up_m(b, dst_lo, src_sl, c0, true);
        b.play(&u2, false);
        b.ccx(ctrl, src_sl[len - 1], ov);
        b.play(&u2, true);
    }
}

/// Conditional two's-complement negation of `acc` gated on `sg_opt` (`1` clean wire `c0` + `dirty`).
fn cneg_acc_cuccaro(b: &mut B, sg_opt: Option<Q>, acc: &[Q], c0: Q, dirty: &[Q]) {
    if let Some(s) = sg_opt {
        for &q in acc {
            b.cx(s, q);
        }
        add_const_u128_dirty(b, acc, 1, Some(s), false, c0, dirty);
    }
}

/// Exact `dst <- (dst +/- src) mod 2^{dst.len()}` for `1 <= src.len() <= dst.len()`
/// using ONLY `2` clean wires (`c0, ov`) + `dirty`.
fn add_ext_cuccaro(b: &mut B, dst: &[Q], src: &[Q], sub: bool, c0: Q, ov: Q, dirty: &[Q]) {
    let sl = src.len();
    let dl = dst.len();
    assert!(sl >= 1 && sl <= dl);
    if sub {
        b.begin();
    }
    if sl == dl {
        add_cuccaro(b, dst, src, None, c0);
    } else if sl == 1 {
        add_const_u128_dirty(b, dst, 1, Some(src[0]), false, c0, dirty);
    } else {
        add_cuccaro(b, &dst[..sl], src, Some(ov), c0);
        add_const_u128_dirty(b, &dst[sl..], 1, Some(ov), false, c0, dirty);
        cmp_lt_cuccaro(b, &dst[..sl], src, ov, c0);
    }
    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Exact controlled `if ctrl { dst <- (dst +/- src) mod 2^{dst.len()} }` (`1 <= src.len() <= dst.len()`)
/// using ONLY `2` clean wires (`c0, ov`) + `dirty`.
fn cadd_ext_cuccaro(b: &mut B, ctrl: Q, dst: &[Q], src: &[Q], sub: bool, c0: Q, ov: Q, dirty: &[Q]) {
    let sl = src.len();
    let dl = dst.len();
    assert!(sl >= 1 && sl <= dl);
    if sub {
        b.begin();
    }
    if sl == dl {
        cadd_cuccaro(b, ctrl, dst, src, c0);
    } else if sl == 1 {
        b.and_c(ctrl, src[0], ov);
        add_const_u128_dirty(b, dst, 1, Some(ov), false, c0, dirty);
        b.and_u(ctrl, src[0], ov);
    } else {
        let u = up_m(b, &dst[..sl], src, c0, false);
        b.play(&u, false);
        b.ccx(ctrl, src[sl - 1], ov);
        let d = down_m(b, &dst[..sl], src, c0, Dm::Cond(ctrl), false);
        b.play(&d, false);
        add_const_u128_dirty(b, &dst[sl..], 1, Some(ov), false, c0, dirty);
        let uc = up_m(b, &dst[..sl], src, c0, true);
        b.play(&uc, false);
        b.ccx(ctrl, src[sl - 1], ov);
        b.play(&uc, true);
    }
    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Exact in-place `acc <- (977 * acc) mod 2^{acc.len()}` using ONLY `1` clean wire (`c0`) + `dirty`!
fn mul_977_inplace_cuccaro(b: &mut B, acc: &[Q], c0: Q, dirty: &[Q]) {
    let w = acc.len();
    for i in (0..w.saturating_sub(1)).rev() {
        add_const_u128_dirty(b, &acc[i + 1..w], 488, Some(acc[i]), false, c0, dirty);
    }
}

/// Add `(+/- mult) * ((val << bit_lo) sliced to [lo..hi))` directly into `acc` using ONLY `2` clean wires (`c0, ov`)!
#[allow(clippy::too_many_arguments)]
fn add_slice_cuccaro(
    b: &mut B,
    ctrl_opt: Option<Q>,
    val: &[Q],
    bit_lo: usize,
    acc: &[Q],
    lo: usize,
    hi: usize,
    mult: usize,
    sub: bool,
    c0: Q,
    ov: Q,
    dirty: &[Q],
) {
    let vlen = val.len();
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
        if let Some(c) = ctrl_opt {
            cadd_ext_cuccaro(b, c, &acc[dst_lo..], &val[p_lo..p_hi], sub, c0, ov, dirty);
        } else {
            add_ext_cuccaro(b, &acc[dst_lo..], &val[p_lo..p_hi], sub, c0, ov, dirty);
        }
    };
    match mult {
        1 => emit_once(0),
        2 => emit_once(1),
        3 => { emit_once(0); emit_once(1); }
        _ => { for _ in 0..mult { emit_once(0); } }
    }
}

/// Add classical `cl_bits * qreg` sliced into `acc` using ONLY `2` clean wires (`c0, ov`)!
#[allow(clippy::too_many_arguments)]
fn acc_cl_times_q_cuccaro(
    b: &mut B,
    cl_bits: &[BitId],
    qreg: &[Q],
    q_shift: usize,
    acc: &[Q],
    buckets: &[(usize, usize, usize)],
    sub: bool,
    c0: Q,
    ov: Q,
    dirty: &[Q],
) {
    let nq = qreg.len();
    for (bi, &cb) in cl_bits.iter().enumerate() {
        let blo = bi + q_shift;
        if !buckets.iter().any(|&(lo, hi, _)| blo < hi && blo + nq > lo) {
            continue;
        }
        b.push_cond_g(cb);
        for &(lo, hi, mult) in buckets {
            add_slice_cuccaro(b, None, qreg, blo, acc, lo, hi, mult, sub, c0, ov, dirty);
        }
        b.pop_cond_g(cb);
    }
}

/// Ultra-narrow 3-wire `DIAG-SLICE` evaluator for middle-scan `A` polynomials (`E1, E5, F18, Fp17`)!
/// Requires ONLY `scr3.len() >= 3` (`[c0, ov, flag]`) clean wires above `acc` (~35k T vs ~1.0M T!).
fn diag_slice_eval_a_narrow(
    b: &mut B,
    inp: &ScanInputs<'_>,
    cl_p: &ClModPCache,
    acc: &[Q],
    scr3: &[Q],
) {
    assert!(scr3.len() >= 3 && acc.len() >= 24 && acc.len() <= 96);
    let (c0, ov, _flag) = (scr3[0], scr3[1], scr3[2]);
    let acc_w = acc.len();
    let sg = inp.sign;
    let max_k: usize = 1;
    let comb = |k: usize, m: usize| -> usize {
        if m == 0 || m == k { 1 } else { 2 }
    };
    let dirty_y = inp.y;

    for p_lvl in (0..=max_k).rev() {
        let mut buckets: Vec<(usize, usize, usize)> = Vec::new();
        for k in p_lvl..=max_k {
            let m = k - p_lvl;
            let hi = 256 * k + 256 - 32 * m;
            let lo = hi - acc_w;
            buckets.push((lo, hi, comb(k, m)));
        }
        let bk = &buckets[..];

        match inp.kind {
            ScanKind::E1 | ScanKind::E5 => {
                let r0 = inp.r.unwrap();
                let t = inp.t.unwrap();
                if p_lvl == 0 {
                    cneg_acc_cuccaro(b, sg, acc, c0, dirty_y);
                    add_slice_cuccaro(b, None, r0, inp.e, acc, 256 - acc_w, 256, 3, false, c0, ov, dirty_y);
                    cneg_acc_cuccaro(b, sg, acc, c0, dirty_y);
                }
                acc_cl_times_q_cuccaro(b, &cl_p.c3ox, t, 0, acc, bk, false, c0, ov, dirty_y);
            }
            ScanKind::F18 => {
                let lam = inp.y;
                let dirty_r = inp.r.unwrap();
                cneg_acc_cuccaro(b, sg, acc, c0, dirty_r);
                if p_lvl == 0 {
                    for (bi, &cb) in cl_p.c3ox2.iter().enumerate() {
                        if bi >= 256 - acc_w {
                            b.push_cond_g(cb);
                            add_const_u128_dirty(b, acc, 1u128 << (bi - (256 - acc_w)), None, false, c0, dirty_r);
                            b.pop_cond_g(cb);
                        }
                    }
                }
                acc_cl_times_q_cuccaro(b, &cl_p.c2oy, lam, 0, acc, bk, true, c0, ov, dirty_r);
                cneg_acc_cuccaro(b, sg, acc, c0, dirty_r);
            }
            ScanKind::Fp17 => {
                let r = inp.r.unwrap();
                let ym = inp.y;
                cneg_acc_cuccaro(b, sg, acc, c0, ym);
                acc_cl_times_q_cuccaro(b, &cl_p.c2oy, ym, 0, acc, bk, false, c0, ov, r);
                acc_cl_times_q_cuccaro(b, &cl_p.c3ox2, r, 0, acc, bk, true, c0, ov, ym);
                cneg_acc_cuccaro(b, sg, acc, c0, ym);
            }
            _ => panic!("diag_slice_eval_a_narrow: unsupported {:?}", inp.kind),
        }

        if p_lvl > 0 {
            mul_977_inplace_cuccaro(b, acc, c0, dirty_y);
        }
    }
}

/// Exact `f2_acc += (or -=) { (r * t) / P }` for `ScanBp::A` (`r, t < 2^128 => r*t < 2^256`,
/// so `(r*t)/P == (r*t)/2^256` to 223 bits — ZERO `mul_977`!).
/// Uses ONLY `2` clean work wires (`c0`, `ov`) + `dirty`. Exact adjoint is `!sub`.
fn eval_rt_a_frac(
    b: &mut B,
    r: &[Q],
    t: &[Q],
    acc: &[Q],
    sub: bool,
    c0: Q,
    ov: Q,
    dirty: &[Q],
) {
    assert_eq!(r.len(), 128);
    assert_eq!(t.len(), 128);
    let acc_w = acc.len();
    let lo = 256 - acc_w;
    for i in 0..128 {
        if i + 127 < lo {
            continue;
        }
        let k_start = lo.saturating_sub(i);
        let dst_off = i + k_start - lo;
        cadd_slice_cuccaro(b, r[i], acc, dst_off, &t[k_start..128], sub, c0, ov, dirty);
    }
}

/// Exact `f2_acc += (or -=) { t^3 / P }` for `ScanB::A` (`t < 2^128 => t^3 < 2^384`,
/// so `{t^3 / P} == {t^3 / 2^256}` to 95 fractional bits — ZERO `mul_977`!).
/// Uses ONLY `3` clean work wires (`anc`, `c0`, `ov`) + `dirty`.
/// Wait: we decompose `t^3 = sum_{i} t[i]*2^{3i} + 3*sum_{i!=j} t[i]*t[j]*2^{2i+j} + 6*sum_{i<j<k} t[i]*t[j]*t[k]*2^{i+j+k}`
/// — NO, even simpler & cleaner: `t^3 = sum_{i=0..128} t[i]*2^{2i}*t + 2*sum_{0<=i<j<128} (t[i]&t[j])*2^{i+j}*t`!
/// Exact adjoint is `!sub`!
fn eval_t3_a_frac(
    b: &mut B,
    t: &[Q],
    acc: &[Q],
    sub: bool,
    anc: Q,
    c0: Q,
    ov: Q,
    dirty: &[Q],
) {
    assert_eq!(t.len(), 128);
    let acc_w = acc.len();
    let lo = 256 - acc_w;
    // Helper: add/sub `ctrl * (t << shift)` restricted to bit positions `[lo .. 256)` into `acc`!
    let acc_t_shifted = |b: &mut B, ctrl: Q, shift: usize| {
        if shift >= 256 || shift + 127 < lo {
            return;
        }
        let k_start = lo.saturating_sub(shift);
        let k_end = 128usize.min(256 - shift);
        if k_start >= k_end {
            return;
        }
        let dst_off = shift + k_start - lo;
        cadd_slice_cuccaro(b, ctrl, acc, dst_off, &t[k_start..k_end], sub, c0, ov, dirty);
    };
    // Diagonal terms i == j: t[i] * t * 2^{2i} (copy t[i] -> anc so ctrl is strictly disjoint from `t`!)
    for i in 0..128 {
        let sh = 2 * i;
        if sh >= 256 || sh + 127 < lo {
            continue;
        }
        b.cx(t[i], anc);
        acc_t_shifted(b, anc, sh);
        b.cx(t[i], anc);
    }
    // Off-diagonal terms i < j: 2 * (t[i] & t[j]) * t * 2^{i+j} = (t[i] & t[j]) * t * 2^{i+j+1}
    for i in 0..128 {
        for j in (i + 1)..128 {
            let sh = i + j + 1;
            if sh >= 256 || sh + 127 < lo {
                continue;
            }
            b.and_c(t[i], t[j], anc);
            acc_t_shifted(b, anc, sh);
            b.and_u(t[i], t[j], anc);
        }
    }
}

// =========================================================================
// 2. UNIFIED `Chli-Pruefer` DIRECT FINITE-DIFFERENCE QUADRATIC SCANNER
// =========================================================================

/// Build-time knob (the circuit is a fixed program; the value is read while emitting ops).
fn scan_env_usize(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}


/// Complete `Chli-Pruefer` reversible quadratic scan for ALL 7 quadratic scans at `Q = 640`:
///   - `E1, F18, Fp17, E5`: `e = 4` (`dst.len() == 4`, `clean.len() >= 127`, total `131` clean with `dst`)
///   - `ScanI`:             `e = 8` (`dst.len() == 8`, `clean.len() >= 128`, total `136` clean with `dst`)
///   - `ScanBp`:            `e = 8` (`dst.len() == 8`, `clean.len() >= 127`, total `135` clean with `dst`)
///   - `ScanB`:             `e = 8` (`dst.len() == 8`, `clean.len() >= 127`, total `135` clean with `dst`)
///
/// Entry: `dst[0..e] == 0^e` (erased via `Hmr -> m_bits`), `clean == 0^C`.
/// Exit : `dst[0..e] == exact delta`, `Z_if(dst, m_bits)` applied, `clean == 0^C`, `0` phase!
pub(crate) fn chli_pruefer_scan(
    b: &mut B,
    inp: &ScanInputs<'_>,
    dst: &[Q],
    m_bits: &[BitId],
    cl_rns: &Rns10ClCache,
    cl_p: &ClModPCache,
    clean: &[Q],
    dirty: &[Q],
) {
    let e = dst.len();
    assert_eq!(e, inp.e);
    assert_eq!(m_bits.len(), e);
    assert!(dirty.len() >= 64);

    // Combined temporary pool `all_clean = [clean, dst]` (dst is |0> during f0/f1/f2 evaluation!)
    let mut all_clean: Vec<Q> = Vec::with_capacity(clean.len() + e);
    all_clean.extend_from_slice(clean);
    all_clean.extend_from_slice(dst);

    match inp.kind {
        // -----------------------------------------------------------------
        // A. All 4 Middle Scans (`E1, F18, Fp17, E5`): `e = 4`, `clean >= 127`!
        //    Upgraded `Wuerfelspalter` QROM5/6 + `popcount31` `RNS10-FAST(D)` (2x ONLY!)
        //    + `DIAG-SLICE(B)` (`limb_w=12`, 2x ONLY!) + 3-wire `diag_slice_eval_a_narrow`
        //    (`48b = 16g + 32 f2` w/ `Bruch-Buegel` on 0.03M `f2` ONLY!).
        //    Layout in `clean[0..127]`:
        //      v        = clean[0..29]    (len 29; k_check = 21, tol = 128 ULPs >> RNS bias!)
        //      frac_acc = clean[29..36]   (len 7; KEPT UNTOUCHED until f0_rec reverse!)
        //      d1_acc   = clean[36..80]   (len 44 = 12g + 32 d1; KEPT UNTOUCHED -> 2x ONLY!)
        //      f2       = clean[80..112]  (len 32; computed w/ 16g = [clean[112..124], dst[0..4]]!)
        //      scr3     = clean[124..127] ([c0, ov, hit])
        // -----------------------------------------------------------------
        ScanKind::E1 | ScanKind::F18 | ScanKind::Fp17 | ScanKind::E5 => {
            assert_eq!(e, 4, "middle scans expect e=4 at Q=640");
            assert!(clean.len() >= 127, "middle scan needs clean >= 127, got {}", clean.len());
            let w_v = 29usize;
            let frac_w = 7usize;
            let w_d1 = 32usize;
            let w2 = 32usize;
            let k_check = 21usize;
            let d1_acc_w = 44usize;
            let g_f2 = 16usize; // 16g + 32 = 48 -> err <= 1 ULP of 32-bit f2!
            let max_bits_d = if inp.kind == ScanKind::F18 { 774usize } else { 902usize };

            let v = &clean[0..w_v]; // 0..29
            let frac_acc = &clean[w_v..w_v + frac_w]; // 29..36 (KEPT UNTOUCHED!)
            let d1_base = w_v + frac_w; // 36
            let d1_acc = &clean[d1_base..d1_base + d1_acc_w]; // 36..80
            let d1 = &d1_acc[d1_acc_w - w_d1..d1_acc_w]; // top 32 bits
            let f2_base = d1_base + d1_acc_w; // 80
            let f2 = &clean[f2_base..f2_base + w2]; // 80..112
            let scr3 = &clean[124..127];
            let (c0, hit) = (scr3[0], scr3[2]);

            // Step 1: f0 = D via Wuerfelspalter+popcount31 RNS10-FAST (work = clean[36..127] = 91 >= 84!)
            b.begin();
            rns10_fast_eval_frac(
                b, inp, PolyPart::D, cl_rns, None, max_bits_d,
                v, frac_acc, &clean[d1_base..],
            );
            let f0_rec = b.end();
            b.play(&f0_rec, false);

            // Step 2: f1 = B via DIAG-SLICE into d1_acc (work = clean[80..127] = 47 >= 44 -> limb_w = 12!)
            b.begin();
            diag_slice_eval_frac(b, inp, PolyPart::B, cl_p, d1_acc, &clean[f2_base..]);
            let f1_rec = b.end();
            b.play(&f1_rec, false);

            // Step 3: f2 = A via 3-wire diag_slice_eval_a_narrow into [f2_g(16), f2(32)] = 48 wires!
            // f2_g uses clean[112..124] (12) + dst[0..4] (4, |0> right now!), immediately Hmr-erased!
            let mut f2_g: Vec<Q> = Vec::with_capacity(g_f2);
            f2_g.extend_from_slice(&clean[f2_base + w2..124]); // 12
            f2_g.extend_from_slice(dst); // 4 -> 16 == g_f2
            let mut f2_full: Vec<Q> = Vec::with_capacity(g_f2 + w2);
            f2_full.extend_from_slice(&f2_g);
            f2_full.extend_from_slice(f2);
            diag_slice_eval_a_narrow(b, inp, cl_p, &f2_full, scr3);
            let m_f2g = b.fresh_bits(g_f2);
            for i in 0..g_f2 {
                b.hmr_to(f2_g[i], m_f2g[i]);
            }

            // Step 4: 16-step zero-bias Chli-Pruefer finite-difference loop (w_v=29, w_d1=32, sh_d1=3!)
            let sh_d1 = w_d1 - w_v; // 3
            let tol: u128 = 1u128 << (w_v - k_check - 1); // 128
            let rnd_d1: u128 = 1u128 << (sh_d1 - 1); // 4 (zero-bias rounding!)
            add_const_u128_dirty(b, v, tol, None, false, c0, dirty);
            add_cuccaro(b, d1, f2, None, c0);
            add_const_u128_dirty(b, d1, rnd_d1, None, false, c0, dirty);
            if scan_env_usize("NC90_SCAN_STOP", 0) == 1 { return; } // diagnostic: leave v/d1/f2 as loop inputs
            let steps = 1usize << e;
            for k in 0..steps {
                zero_test_dirty(b, &v[w_v - k_check..w_v], hit, dirty);
                for j in 0..e {
                    if (k >> j) & 1 != 0 {
                        b.cx(hit, dst[j]);
                    }
                }
                zero_test_dirty(b, &v[w_v - k_check..w_v], hit, dirty);
                if k + 1 < steps {
                    add_cuccaro(b, v, &d1[sh_d1..w_d1], None, c0);
                    add_cuccaro(b, &d1[1..w_d1], &f2[0..w2 - 1], None, c0);
                }
            }

            // Phase repayment!
            for j in 0..e {
                b.z_if(dst[j], m_bits[j]);
            }

            // Uncompute loop (15 reverse steps, no zero_test!)
            for _ in 0..(steps - 1) {
                sub_cuccaro(b, &d1[1..w_d1], &f2[0..w2 - 1], None, c0);
                sub_cuccaro(b, v, &d1[sh_d1..w_d1], None, c0);
            }
            add_const_u128_dirty(b, d1, rnd_d1, None, true, c0, dirty);
            sub_cuccaro(b, d1, f2, None, c0);
            add_const_u128_dirty(b, v, tol, None, true, c0, dirty);

            // Step 5A: Hmr-erase f2 (32b -> m_f2) so clean[80..127] == |0>, then reverse f1_rec & f0_rec ONCE!
            let m_f2 = b.fresh_bits(w2);
            for i in 0..w2 {
                b.hmr_to(f2[i], m_f2[i]);
            }
            b.play(&f1_rec, true);
            b.play(&f0_rec, true);

            // Step 5B: Bruch-Buegel repay f2_full (~0.05M T total!)
            let b5_f2 = &clean[0..g_f2 + w2]; // 0..48
            let scr5 = &clean[g_f2 + w2..g_f2 + w2 + 3]; // 48..51
            b.begin();
            diag_slice_eval_a_narrow(b, inp, cl_p, b5_f2, scr5);
            let r5_f2 = b.end();
            b.play(&r5_f2, false);
            for i in 0..g_f2 { b.z_if(b5_f2[i], m_f2g[i]); }
            for i in 0..w2 { b.z_if(b5_f2[g_f2 + i], m_f2[i]); }
            b.play(&r5_f2, true);
        }

        // -----------------------------------------------------------------
        // B. `ScanI`: `e = 10` (`clean >= 128`, `dst = 10`), `A = dx` uses 0 clean wires!
        //    Uses `Bruch-Buegel` (`Hmr`-deferred guard + value phase-paid uncomputation)
        //    so BOTH `ScanI::D` (`work=78`) and `ScanI::B` (`work=72`) run in fast `limb_w=16`
        //    and `ScanI::D` only runs 3x instead of 4x!
        // -----------------------------------------------------------------
        ScanKind::ScanI => {
            assert_eq!(e, 10, "ScanI expects e=10 at Q=640");
            assert!(clean.len() >= 128, "ScanI needs clean >= 128, got {}", clean.len());
            let w_v = 32usize;
            let w_d1 = 44usize;
            let k_check = scan_env_usize("NC90_SCANI_KCHECK", 25); // checked top bits of v; window = +-2^(w_v-k_check-1) ULP
            let g_f0 = 20usize; // f0_full = 52 = 20g + 32 v -> work = 76 >= 53 (limb_w=16!)
            let g_d1 = 12usize; // d1_full = 56 = 12g + 44 d1
            let dx = inp.x.unwrap();
            let f2 = &dx[256 - w_d1..256]; // exact {dx / P} to 223 bits!
            let dirty_i = inp.y; // 246 wires, 100% disjoint from dx and clean!

            // Step 1: f0 = ScanI::D into [clean[32..50](18g), clean[0..32](32 v)], work = clean[50..128] (78 >= 53!)
            let v_dst = &clean[0..w_v]; // 0..32
            let f0_g = &clean[w_v..w_v + g_f0]; // 32..50
            let mut f0_full: Vec<Q> = Vec::with_capacity(g_f0 + w_v);
            f0_full.extend_from_slice(f0_g);
            f0_full.extend_from_slice(v_dst);
            diag_slice_eval_frac(b, inp, PolyPart::D, cl_p, &f0_full, &clean[w_v + g_f0..]);
            let m_f0g = b.fresh_bits(g_f0);
            for i in 0..g_f0 {
                b.hmr_to(f0_g[i], m_f0g[i]);
            }

            // Step 2: f1 = ScanI::B into [clean[76..88](12g), clean[32..76](44 d1)], work = [clean[88..128](40), dst(10)] = 50 >= 43!
            let d1 = &clean[w_v..w_v + w_d1]; // 32..76
            let d1_g = &clean[w_v + w_d1..w_v + w_d1 + g_d1]; // 76..88
            let mut d1_full: Vec<Q> = Vec::with_capacity(g_d1 + w_d1);
            d1_full.extend_from_slice(d1_g);
            d1_full.extend_from_slice(d1);
            let mut f1_work: Vec<Q> = Vec::with_capacity(128 - (w_v + w_d1 + g_d1) + e);
            f1_work.extend_from_slice(&clean[w_v + w_d1 + g_d1..]);
            f1_work.extend_from_slice(dst); // dst == |0> right now!
            diag_slice_eval_frac(b, inp, PolyPart::B, cl_p, &d1_full, &f1_work);
            let m_dg = b.fresh_bits(g_d1);
            for i in 0..g_d1 {
                b.hmr_to(d1_g[i], m_dg[i]);
            }

            // Step 3: 1024-step zero-bias Chli-Pruefer loop!
            let c0 = clean[w_v + w_d1]; // clean[76]
            let hit = clean[w_v + w_d1 + 1]; // clean[77]
            // Halbbitschlurf (half-bit shuffle) fix: `f2` is a floor of the true second difference, so
            // `d1 += 2 f2` drifts `v` by up to -k^2/2^12 = -256 ULP at k = 1023, the whole tolerance.
            // Adding `2 f2 + 1` (a |1> wire as bit 0 of the addend, clean[78] is |0> after the d1_g Hmr)
            // centres the step error at zero: +2 Toffolis per step.
            let one = clean[w_v + w_d1 + 2]; // clean[78]
            // Bruchschwaenzli (fraction tail) fix: `v += d1 >> 12` dropped 12 bits of d1 EVERY step; for lanes
            // whose step (2 f2 + 1) mod 2^12 is a slowly drifting fraction the rounding loss accumulates
            // coherently to +-k/4 ULP (the whole tolerance). Extend v downward by x_v clean bits and d1/f2 by
            // y_d bits (f2 is exact from dx), so the step adds d1 exactly and the second-difference drift
            // shrinks by 2^y_d. clean[79..99] are |0> here (d1_g and the f1 work were erased/returned).
            let x_v = 12usize;
            let y_d = 8usize;
            let v_lo = &clean[79..79 + x_v];
            let d1_lo = &clean[79 + x_v..79 + x_v + y_d];
            let mut v_ext: Vec<Q> = Vec::with_capacity(x_v + w_v);
            v_ext.extend_from_slice(v_lo);
            v_ext.extend_from_slice(v_dst);
            let mut d1_ext: Vec<Q> = Vec::with_capacity(y_d + w_d1);
            d1_ext.extend_from_slice(d1_lo);
            d1_ext.extend_from_slice(d1);
            let f2_ext = &dx[256 - w_d1 - y_d..256]; // 52 exact bits of {dx / P}
            let mut f2x1: Vec<Q> = Vec::with_capacity(w_d1 + y_d);
            f2x1.push(one);
            f2x1.extend_from_slice(&f2_ext[0..w_d1 + y_d - 1]);
            let sh_d1 = (w_d1 + y_d) - (w_v + x_v); // 8
            let tol: u128 = scan_env_usize("NC90_SCANI_TOL", 85) as u128; // window centred on the measured -21 ULP bias
            let rnd_d1: u128 = 1u128 << (sh_d1 - 1); // 128 (zero-bias rounding of the 8 dropped bits)
            add_const_u128_dirty(b, v_dst, tol, None, false, c0, dirty_i);
            add_cuccaro(b, &d1_ext, f2_ext, None, c0);
            add_const_u128_dirty(b, &d1_ext, rnd_d1, None, false, c0, dirty_i);
            b.x(one);
            if scan_env_usize("NC90_SCAN_STOP", 0) == 1 { return; } // diagnostic: leave v/d1/f2 as loop inputs
            let steps = 1usize << e;
            for k in 0..steps {
                zero_test_dirty(b, &v_dst[w_v - k_check..w_v], hit, dirty_i);
                for j in 0..e {
                    if (k >> j) & 1 != 0 {
                        b.cx(hit, dst[j]);
                    }
                }
                zero_test_dirty(b, &v_dst[w_v - k_check..w_v], hit, dirty_i);
                if k + 1 < steps {
                    add_cuccaro(b, &v_ext, &d1_ext[sh_d1..], None, c0);
                    add_cuccaro(b, &d1_ext, &f2x1, None, c0);
                }
            }
            for j in 0..e {
                b.z_if(dst[j], m_bits[j]);
            }
            for _ in 0..(steps - 1) {
                sub_cuccaro(b, &d1_ext, &f2x1, None, c0);
                sub_cuccaro(b, &v_ext, &d1_ext[sh_d1..], None, c0);
            }
            b.x(one);
            add_const_u128_dirty(b, &d1_ext, rnd_d1, None, true, c0, dirty_i);
            sub_cuccaro(b, &d1_ext, f2_ext, None, c0);
            add_const_u128_dirty(b, v_dst, tol, None, true, c0, dirty_i);

            // Step 4: Bruch-Buegel uncompute of d1 and v_dst (all clean[0..128] freed to |0>!)
            let m_d1 = b.fresh_bits(w_d1);
            for i in 0..w_d1 {
                b.hmr_to(d1[i], m_d1[i]);
            }
            let m_v = b.fresh_bits(w_v);
            for i in 0..w_v {
                b.hmr_to(v_dst[i], m_v[i]);
            }
            // Step 5A: Repay ScanI::D phases (work = 78 >= 53, fast limb_w=16!)
            let b5_f0 = &clean[0..g_f0 + w_v];
            b.begin();
            diag_slice_eval_frac(b, inp, PolyPart::D, cl_p, b5_f0, &clean[g_f0 + w_v..]);
            let r5_f0 = b.end();
            b.play(&r5_f0, false);
            for i in 0..g_f0 { b.z_if(b5_f0[i], m_f0g[i]); }
            for i in 0..w_v { b.z_if(b5_f0[g_f0 + i], m_v[i]); }
            b.play(&r5_f0, true);
            // Step 5B: Repay ScanI::B phases (MUST match Step 2's work=50 -> limb_w=12 so guard bits match bit-for-bit!)
            let b5_d1 = &clean[0..g_d1 + w_d1];
            b.begin();
            diag_slice_eval_frac(b, inp, PolyPart::B, cl_p, b5_d1, &clean[g_d1 + w_d1..g_d1 + w_d1 + 50]);
            let r5_d1 = b.end();
            b.play(&r5_d1, false);
            for i in 0..g_d1 { b.z_if(b5_d1[i], m_dg[i]); }
            for i in 0..w_d1 { b.z_if(b5_d1[g_d1 + i], m_d1[i]); }
            b.play(&r5_d1, true);
        }

        // -----------------------------------------------------------------
        // C. `ScanBp`: `e = 10` (`clean >= 127`, `dst = 10`), zero-bias + `Bruch-Buegel`!
        //    Layout in `clean[0..127]`:
        //      v      = clean[0..31]   (len 31; f0 = top 30 bits via RNS10-FAST, k_check = 22!)
        //      frac_d = clean[31..38]  (len 7; KEPT UNTOUCHED until Step 5B f0_rec reverse!)
        //      d1     = clean[38..81]  (len 43; computed w/ 13g in clean[81..94], work=44 -> limb_w=12!)
        //      f2     = clean[81..124] (len 43; computed w/ 6g in dst[0..6] + Hmr guard!)
        //      c0     = clean[124], hit = clean[125]
        // -----------------------------------------------------------------
        ScanKind::ScanBp => {
            assert_eq!(e, 10, "ScanBp expects e=10 at Q=640");
            assert!(clean.len() >= 127, "ScanBp needs clean >= 127, got {}", clean.len());
            let w0 = 30usize;
            let w_v = 31usize;
            let frac_w = 7usize;
            let w_d1 = 43usize;
            let w2 = 43usize;
            let k_check = scan_env_usize("NC90_SCANBP_KCHECK", 22); // checked top bits of v; window = +-2^(w_v-k_check-1) ULP
            let g_d1 = 13usize; // 13g + 43 = 56
            let g_f2 = 10usize; // 10g (dst[0..10]) + 43 = 53 -> r*t error < 8 ULPs!

            let v = &clean[0..w_v]; // 0..31
            let frac_d = &clean[w_v..w_v + frac_w]; // 31..38 (KEPT UNTOUCHED!)
            let d1_base = w_v + frac_w; // 38
            let d1 = &clean[d1_base..d1_base + w_d1]; // 38..81
            let f2_base = d1_base + w_d1; // 81
            let f2 = &clean[f2_base..f2_base + w2]; // 81..124
            let c0 = clean[124];
            let hit = clean[125];
            let rt_dirty = inp.y; // 246 wires, 100% disjoint from r and t!

            // Step 1: f0 = ScanBp::D via RNS10-FAST into v[1..31] + frac_d(7), work = clean[38..127] = 89 >= 84!
            b.begin();
            rns10_fast_eval_frac(
                b, inp, PolyPart::D, cl_rns, None, 774,
                &v[w_v - w0..w_v], frac_d, &clean[d1_base..],
            );
            let f0_rec = b.end();
            b.play(&f0_rec, false);

            // Step 2: f1 = ScanBp::B via DIAG-SLICE into [clean[81..94](13g), d1(43)] = 56 wires!
            // work = [v[0..1](1), clean[94..127](33), dst[0..10](10)] = 44 >= 44 -> limb_w = 12!
            let d1_g = &clean[f2_base..f2_base + g_d1]; // 81..94
            let mut d1_full: Vec<Q> = Vec::with_capacity(g_d1 + w_d1);
            d1_full.extend_from_slice(d1_g);
            d1_full.extend_from_slice(d1);
            let mut f1_work: Vec<Q> = Vec::with_capacity(44);
            f1_work.extend_from_slice(&v[0..w_v - w0]); // 1
            f1_work.extend_from_slice(&clean[f2_base + g_d1..127]); // 33
            f1_work.extend_from_slice(dst); // 10 (dst == |0> right now!)
            diag_slice_eval_frac(b, inp, PolyPart::B, cl_p, &d1_full, &f1_work);
            let m_dg = b.fresh_bits(g_d1);
            for i in 0..g_d1 {
                b.hmr_to(d1_g[i], m_dg[i]);
            }

            // Step 3: f2 = ScanBp::A = (r*t) >> (256 - 49) into [dst[0..6](6g), f2(43)]!
            let mut f2_full: Vec<Q> = Vec::with_capacity(g_f2 + w2);
            f2_full.extend_from_slice(&dst[0..g_f2]);
            f2_full.extend_from_slice(f2);
            eval_rt_a_frac(b, inp.r.unwrap(), inp.t.unwrap(), &f2_full, false, c0, hit, rt_dirty);
            let m_f2g = b.fresh_bits(g_f2);
            for i in 0..g_f2 {
                b.hmr_to(dst[i], m_f2g[i]);
            }

            // Step 4: 1024-step zero-bias Chli-Pruefer loop!
            // Halbbitschlurf (half-bit shuffle) fix as in ScanI: `d1 += 2 f2 + 1` with clean[126] as the |1> bit.
            let one = clean[126];
            let mut f2x1: Vec<Q> = Vec::with_capacity(w_d1);
            f2x1.push(one);
            f2x1.extend_from_slice(&f2[0..w_d1 - 1]);
            // Bruchschwaenzli (fraction tail) fix: extend v downward by the 7 kept wires `frac_d` (the RNS CRT
            // fraction accumulator: a per-lane constant F, i.e. an offset F/128 < 1 ULP of v, restored exactly by
            // the mirrored subtractions before the f0 reverse), so the step adds d1 >> 5 instead of d1 >> 12 and
            // the coherent rounding loss (+-k/4 ULP) disappears.
            let mut v_ext: Vec<Q> = Vec::with_capacity(frac_w + w_v);
            v_ext.extend_from_slice(frac_d);
            v_ext.extend_from_slice(v);
            let sh_d1 = w_d1 - (w_v + frac_w); // 5
            let tol: u128 = scan_env_usize("NC90_SCANBP_TOL", 267) as u128; // outer window [-267, 245) (root error at k >= 512: -145..122)
            // Kegel-Fenster (step-adaptive zero-test window, a cross-lane transfer): the root error grows with the
            // step index k (sd 12 ULP for k < 512, 47 for k >= 512), so the inner half uses a 256-ULP window
            // (k_check + 1, tol_in centred on the inner range -55..36) and the outer half the full 512-ULP window.
            // Halves the chance hits of the inner half (-25% FP) at ~+1k T; the window is re-centred at k = K.
            let kegel_k = scan_env_usize("NC90_KEGEL_K", 512);
            let tol_in: u128 = scan_env_usize("NC90_SCANBP_TOL_IN", 138) as u128;
            let rnd_d1: u128 = 1u128 << (sh_d1 - 1); // 16
            add_const_u128_dirty(b, v, if kegel_k > 0 { tol_in } else { tol }, None, false, c0, rt_dirty);
            add_cuccaro(b, d1, f2, None, c0);
            add_const_u128_dirty(b, d1, rnd_d1, None, false, c0, rt_dirty);
            b.x(one);
            if scan_env_usize("NC90_SCAN_STOP", 0) == 1 { return; } // diagnostic: leave v/d1/f2 as loop inputs
            let steps = 1usize << e;
            for k in 0..steps {
                if kegel_k > 0 && k == kegel_k {
                    add_const_u128_dirty(b, v, tol.wrapping_sub(tol_in) & ((1u128 << w_v) - 1), None, false, c0, rt_dirty);
                }
                let kc = if kegel_k > 0 && k < kegel_k { k_check + 1 } else { k_check };
                zero_test_dirty(b, &v[w_v - kc..w_v], hit, rt_dirty);
                for j in 0..e {
                    if (k >> j) & 1 != 0 {
                        b.cx(hit, dst[j]);
                    }
                }
                zero_test_dirty(b, &v[w_v - kc..w_v], hit, rt_dirty);
                if k + 1 < steps {
                    add_cuccaro(b, &v_ext, &d1[sh_d1..w_d1], None, c0);
                    add_cuccaro(b, d1, &f2x1, None, c0);
                }
            }
            for j in 0..e {
                b.z_if(dst[j], m_bits[j]);
            }
            for _ in 0..(steps - 1) {
                sub_cuccaro(b, d1, &f2x1, None, c0);
                sub_cuccaro(b, &v_ext, &d1[sh_d1..w_d1], None, c0);
            }
            b.x(one);
            add_const_u128_dirty(b, d1, rnd_d1, None, true, c0, rt_dirty);
            sub_cuccaro(b, d1, f2, None, c0);
            add_const_u128_dirty(b, v, tol, None, true, c0, rt_dirty);

            // Step 5A: Hmr-erase f2 and d1 so clean[38..127] == |0>, then reverse ScanBp::D ONCE!
            let m_f2 = b.fresh_bits(w2);
            for i in 0..w2 { b.hmr_to(f2[i], m_f2[i]); }
            let m_d1 = b.fresh_bits(w_d1);
            for i in 0..w_d1 { b.hmr_to(d1[i], m_d1[i]); }
            b.play(&f0_rec, true);

            // Step 5B: Bruch-Buegel repay ScanBp::B phases (EXACT work=44 -> limb_w=12 matching Step 2!)
            let b5_d1 = &clean[0..g_d1 + w_d1];
            b.begin();
            diag_slice_eval_frac(b, inp, PolyPart::B, cl_p, b5_d1, &clean[g_d1 + w_d1..g_d1 + w_d1 + 44]);
            let r5_d1 = b.end();
            b.play(&r5_d1, false);
            for i in 0..g_d1 { b.z_if(b5_d1[i], m_dg[i]); }
            for i in 0..w_d1 { b.z_if(b5_d1[g_d1 + i], m_d1[i]); }
            b.play(&r5_d1, true);

            // Step 5C: Bruch-Buegel repay ScanBp::A (eval_rt_a_frac, 0.018M T total!)
            let b5_f2 = &clean[0..g_f2 + w2];
            let (c5, ov5) = (clean[g_f2 + w2], clean[g_f2 + w2 + 1]);
            eval_rt_a_frac(b, inp.r.unwrap(), inp.t.unwrap(), b5_f2, false, c5, ov5, rt_dirty);
            for i in 0..g_f2 { b.z_if(b5_f2[i], m_f2g[i]); }
            for i in 0..w2 { b.z_if(b5_f2[g_f2 + i], m_f2[i]); }
            eval_rt_a_frac(b, inp.r.unwrap(), inp.t.unwrap(), b5_f2, true, c5, ov5, rt_dirty);
        }

        // -----------------------------------------------------------------
        // D. `ScanB`: `e = 10` (`clean >= 127`, `dst = 10`), zero-bias + `Bruch-Buegel`!
        //    Layout in `clean[0..127]`:
        //      v      = clean[0..31]   (len 31; f0 = top 30 bits in clean[1..31], k_check = 22!)
        //      frac_d = clean[31..38]  (len 7; KEPT UNTOUCHED until Step 5B f0_rec reverse!)
        //      d1     = clean[38..81]  (len 43; f1 = top 40 bits in clean[41..81]!)
        //      f2     = clean[81..124] (len 43; `t^3` w/ 14g + exact bias offset +760, anc=dst[9]!)
        //      c0     = clean[124], hit = clean[125], spare = clean[126]
        // -----------------------------------------------------------------
        ScanKind::ScanB => {
            assert_eq!(e, 10, "ScanB expects e=10 at Q=640");
            assert!(clean.len() >= 127, "ScanB needs clean >= 127, got {}", clean.len());
            let w0 = 30usize;
            let w_v = 31usize;
            let frac_w = 7usize;
            let w1 = 40usize;
            let w_d1 = 43usize;
            let w2 = 43usize;
            let k_check = scan_env_usize("NC90_SCANB_KCHECK", 22); // checked top bits of v; window 512 ULP, centred by NC90_SCANB_TOL
            let g_f2 = 14usize; // 14g + 43 = 57 -> bias-centered err <= 1 ULP!
            const T3_TRUNC_BIAS: u128 = 760;

            let v = &clean[0..w_v]; // 0..31
            let v_dst = &v[w_v - w0..w_v]; // 1..31 (len 30)
            let frac_d = &clean[w_v..w_v + frac_w]; // 31..38 (len 7, KEPT UNTOUCHED!)
            let d1_base = w_v + frac_w; // 38
            let d1 = &clean[d1_base..d1_base + w_d1]; // 38..81 (len 43)
            let d1_dst = &d1[w_d1 - w1..w_d1]; // 41..81 (len 40)
            let f2_base = d1_base + w_d1; // 81
            let f2 = &clean[f2_base..f2_base + w2]; // 81..124 (len 43)
            let c0 = clean[124];
            let hit = clean[125];
            let t3_dirty = inp.y; // 246 wires, 100% disjoint from t!

            // Step 1: f0 = ScanB::D via RNS10-FAST into v_dst (30) + frac_d (7), work = clean[38..127] = 89 >= 84!
            b.begin();
            rns10_fast_eval_frac(b, inp, PolyPart::D, cl_rns, None, 902, v_dst, frac_d, &clean[d1_base..]);
            let f0_rec = b.end();
            b.play(&f0_rec, false);

            // Step 2: f1 = ScanB::B via 47-wire+ RNS10-FAST into d1_dst (40) + frac_b (clean[81..88], len 7)!
            // b_work = v[0..1](1) + d1[0..3](3) + clean[88..127](39) + dst[0..10](10) = 53 >= 47!
            let frac_b = &clean[f2_base..f2_base + frac_w]; // 81..88
            let mut b_work: Vec<Q> = Vec::with_capacity(53);
            b_work.extend_from_slice(&v[0..w_v - w0]); // 1
            b_work.extend_from_slice(&d1[0..w_d1 - w1]); // 3
            b_work.extend_from_slice(&clean[f2_base + frac_w..127]); // 39
            b_work.extend_from_slice(dst); // 10 (dst == |0> right now!)
            rns10_fast_eval_frac(b, inp, PolyPart::B, cl_rns, None, 646, d1_dst, frac_b, &b_work);
            let m_fb = b.fresh_bits(frac_w);
            for i in 0..frac_w {
                b.hmr_to(frac_b[i], m_fb[i]);
            }

            // Step 3: f2 = ScanB::A = {t^3 / 2^256} into [f2_g(14), f2(43)] = 57 wires, anc = dst[9]!
            // Uses 14 currently-|0> wires: v[0..1](1) + d1[0..3](3) + clean[126](1) + dst[0..9](9)!
            let mut f2_g: Vec<Q> = Vec::with_capacity(g_f2);
            f2_g.extend_from_slice(&v[0..w_v - w0]); // 1
            f2_g.extend_from_slice(&d1[0..w_d1 - w1]); // 3
            f2_g.push(clean[126]); // 1
            f2_g.extend_from_slice(&dst[0..9]); // 9 -> total 14 == g_f2
            let mut f2_full: Vec<Q> = Vec::with_capacity(g_f2 + w2);
            f2_full.extend_from_slice(&f2_g);
            f2_full.extend_from_slice(f2);
            eval_t3_a_frac(b, inp.t.unwrap(), &f2_full, false, dst[9], c0, hit, t3_dirty);
            add_const_u128_dirty(b, &f2_full, T3_TRUNC_BIAS, None, false, c0, t3_dirty);
            let m_f2g = b.fresh_bits(g_f2);
            for i in 0..g_f2 {
                b.hmr_to(f2_g[i], m_f2g[i]);
            }

            // Step 4: 1024-step zero-bias Chli-Pruefer loop!
            // Halbbitschlurf (half-bit shuffle) fix, as in ScanI/ScanBp: `f2` is a floor, so `d1 += 2 f2`
            // drifts `v` by up to -k^2/2^12 = -256 ULP at k = 1023 (the whole tolerance). Add `2 f2 + 1`
            // with a |1> wire as bit 0 (clean[126] is |0> again after the f2_g Hmr above).
            let one = clean[126];
            let mut f2x1: Vec<Q> = Vec::with_capacity(w2);
            f2x1.push(one);
            f2x1.extend_from_slice(&f2[0..w2 - 1]);
            // Bruchschwaenzli (fraction tail) fix, as in ScanBp: v extended downward by the 7 `frac_d` wires (the
            // RNS CRT fraction accumulator, a per-lane constant F < 1 ULP of v that the mirrored subtractions
            // restore exactly); the step adds d1 >> 5 and the coherent rounding loss (+-k/4 ULP) disappears.
            let mut v_ext: Vec<Q> = Vec::with_capacity(frac_w + w_v);
            v_ext.extend_from_slice(frac_d);
            v_ext.extend_from_slice(v);
            let sh_d1 = w_d1 - (w_v + frac_w); // 5
            let tol: u128 = scan_env_usize("NC90_SCANB_TOL", 297) as u128; // outer window [-297, 215) (root error at k >= 512: -201..88)
            // Kegel-Fenster (step-adaptive zero-test window): inner half k < 512 has root error -90..-2 (sd 13), so it
            // uses a 256-ULP window (k_check + 1) centred at -46; see ScanBp for the rationale.
            let kegel_k = scan_env_usize("NC90_KEGEL_K", 512);
            let tol_in: u128 = scan_env_usize("NC90_SCANB_TOL_IN", 174) as u128;
            let rnd_d1: u128 = 1u128 << (sh_d1 - 1); // 16
            add_const_u128_dirty(b, v, if kegel_k > 0 { tol_in } else { tol }, None, false, c0, t3_dirty);
            add_cuccaro(b, d1, f2, None, c0);
            add_const_u128_dirty(b, d1, rnd_d1, None, false, c0, t3_dirty);
            b.x(one);
            if scan_env_usize("NC90_SCAN_STOP", 0) == 1 { return; } // diagnostic: leave v/d1/f2 as loop inputs
            let steps = 1usize << e;
            for k in 0..steps {
                if kegel_k > 0 && k == kegel_k {
                    add_const_u128_dirty(b, v, tol.wrapping_sub(tol_in) & ((1u128 << w_v) - 1), None, false, c0, t3_dirty);
                }
                let kc = if kegel_k > 0 && k < kegel_k { k_check + 1 } else { k_check };
                zero_test_dirty(b, &v[w_v - kc..w_v], hit, t3_dirty);
                for j in 0..e {
                    if (k >> j) & 1 != 0 {
                        b.cx(hit, dst[j]);
                    }
                }
                zero_test_dirty(b, &v[w_v - kc..w_v], hit, t3_dirty);
                if k + 1 < steps {
                    add_cuccaro(b, &v_ext, &d1[sh_d1..w_d1], None, c0);
                    add_cuccaro(b, d1, &f2x1, None, c0);
                }
            }
            for j in 0..e {
                b.z_if(dst[j], m_bits[j]);
            }
            for _ in 0..(steps - 1) {
                sub_cuccaro(b, d1, &f2x1, None, c0);
                sub_cuccaro(b, &v_ext, &d1[sh_d1..w_d1], None, c0);
            }
            b.x(one);
            add_const_u128_dirty(b, d1, rnd_d1, None, true, c0, t3_dirty);
            sub_cuccaro(b, d1, f2, None, c0);
            add_const_u128_dirty(b, v, tol, None, true, c0, t3_dirty);

            // Step 5A: Hmr-erase f2 and d1_dst so clean[38..127] == |0>, then reverse ScanB::D ONCE!
            let m_f2 = b.fresh_bits(w2);
            for i in 0..w2 { b.hmr_to(f2[i], m_f2[i]); }
            let m_f1 = b.fresh_bits(w1);
            for i in 0..w1 { b.hmr_to(d1_dst[i], m_f1[i]); }
            b.play(&f0_rec, true);

            // Step 5B: Bruch-Buegel repay ScanB::B phases (work = 80 >= 66 fast 2-qvar!)
            let b5_f1 = &clean[0..w1]; // 0..40
            let b5_fb = &clean[w1..w1 + frac_w]; // 40..47
            let b5_wk = &clean[w1 + frac_w..]; // 47..127 (80 >= 66!)
            b.begin();
            rns10_fast_eval_frac(b, inp, PolyPart::B, cl_rns, None, 646, b5_f1, b5_fb, b5_wk);
            let b5_rec = b.end();
            b.play(&b5_rec, false);
            for i in 0..w1 { b.z_if(b5_f1[i], m_f1[i]); }
            for i in 0..frac_w { b.z_if(b5_fb[i], m_fb[i]); }
            b.play(&b5_rec, true);

            // Step 5C: Bruch-Buegel repay ScanB::A (t^3 + T3_TRUNC_BIAS) phases!
            let b5_f2 = &clean[0..g_f2 + w2]; // 0..57
            let (anc5, c5, ov5) = (clean[g_f2 + w2], clean[g_f2 + w2 + 1], clean[g_f2 + w2 + 2]);
            eval_t3_a_frac(b, inp.t.unwrap(), b5_f2, false, anc5, c5, ov5, t3_dirty);
            add_const_u128_dirty(b, b5_f2, T3_TRUNC_BIAS, None, false, c5, t3_dirty);
            for i in 0..g_f2 { b.z_if(b5_f2[i], m_f2g[i]); }
            for i in 0..w2 { b.z_if(b5_f2[g_f2 + i], m_f2[i]); }
            add_const_u128_dirty(b, b5_f2, T3_TRUNC_BIAS, None, true, c5, t3_dirty);
            eval_t3_a_frac(b, inp.t.unwrap(), b5_f2, true, anc5, c5, ov5, t3_dirty);
        }

        ScanKind::ScanIp => panic!("Use scan_ip_linear for ScanIp"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::Op;
    use crate::point_add::frogdrop_sched::{p, N};

    fn put_n(w: &mut [u64], reg: &[Q], lane: usize, val: N) {
        for (i, q) in reg.iter().enumerate() {
            if val.bit(i) { w[q.0 as usize] |= 1u64 << lane; }
            else { w[q.0 as usize] &= !(1u64 << lane); }
        }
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
    fn euclid_tstop(dx: N) -> (N, N, bool) {
        let pp = p();
        let half = (pp + N::from(1u64)) >> 1;
        let mut sig = dx >= half;
        let xr = if sig { pp - dx } else { dx };
        let (mut r0, mut r1) = (pp, xr);
        let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
        let lim = N::from(1u64) << 128;
        loop {
            let q = r0 / r1;
            let r2 = r0 - q * r1;
            let t2 = q * t1 + t0;
            if t2 >= lim {
                break;
            }
            r0 = r1; r1 = r2;
            t0 = t1; t1 = t2;
            sig = !sig;
        }
        assert!(r1 < lim && t1 < lim, "euclid_tstop overflow!");
        let s_out = if mul_p(dx, t1) == r1 { false } else { assert_eq!(add_p(mul_p(dx, t1), r1), N::ZERO); true };
        assert_eq!(s_out, sig);
        (r1, t1, s_out)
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

    fn get_u128(w: &[u64], reg: &[Q], lane: usize) -> u128 {
        let mut v = 0u128;
        for (i, q) in reg.iter().enumerate() {
            if (w[q.0 as usize] >> lane) & 1 != 0 { v |= 1u128 << i; }
        }
        v
    }

    #[test]
    fn test_a_evaluators_fast() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let mut pt = o;
        for _ in 0..19 { pt = ec_add(pt, (gx, gy)); }
        let (ox_val, oy_val) = o;
        let c3ox = mul_p(N::from(3u64), ox_val);
        let c2oy = mul_p(N::from(2u64), oy_val);
        let c3ox2 = mul_p(c3ox, ox_val);

        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let (x, y) = pt;
            pt = ec_add(pt, (gx, gy));
            let dx = sub_p(x, ox_val);
            let dy = sub_p(y, oy_val);
            let lam = mul_p(dy, inv_p(dx));
            let dxp = sub_p(sub_p(mul_p(lam, lam), dx), mul_p(N::from(3u64), ox_val));
            let (r1, t1, sig1) = euclid_tstop(dx);
            let (r2, t2, sig2) = euclid_tstop(dxp);
            let ym1 = mul_p(dy, t1);
            let ym2 = mul_p(lam, r2);
            cases.push((r1, t1, sig1, ym1, lam, r2, t2, sig2, ym2));
        }

        // 1. Test eval_deg1_a_frac on E1, F18, Fp17
        for (kind, label) in [(ScanKind::E1, "E1::A"), (ScanKind::F18, "F18::A"), (ScanKind::Fp17, "Fp17::A")] {
            let mut b = B::new();
            let ox_b = b.declare_bits(2, 256);
            let oy_b = b.declare_bits(3, 256);
            let cl_p = ClModPCache::build(&mut b, &ox_b, &oy_b);
            let r_q = b.alloc_n(128);
            let t_q = b.alloc_n(128);
            let y_q = b.alloc_n(256);
            let sg_q = b.alloc();
            let acc = b.alloc_n(48);
            let scr3 = b.alloc_n(3);
            let inp = ScanInputs {
                kind, e: 4,
                r: Some(&r_q[4..]), t: Some(&t_q[..]), x: None, y: &y_q,
                sign: Some(sg_q), ox: &ox_b, oy: &oy_b,
            };
            let inp_fixed = match kind {
                ScanKind::E1 => inp,
                ScanKind::F18 | ScanKind::Fp17 => ScanInputs {
                    kind, e: 4,
                    r: Some(&r_q[..]), t: Some(&t_q[4..]), x: None, y: &y_q,
                    sign: Some(sg_q), ox: &ox_b, oy: &oy_b,
                },
                _ => unreachable!(),
            };
            diag_slice_eval_a_narrow(&mut b, &inp_fixed, &cl_p, &acc, &scr3);
            b.flush_dependency();
            let mut init_q = vec![0u64; b.width() as usize];
            for (lane, &(r1, t1, s1, ym1, lam, r2, t2, s2, ym2)) in cases.iter().enumerate() {
                let (rv, tv, sv, yv) = match kind {
                    ScanKind::E1 => (r1, t1, s1, ym1),
                    ScanKind::F18 => (r1, t1, s1, lam),
                    ScanKind::Fp17 => (r2, t2, s2, ym2),
                    _ => unreachable!(),
                };
                put_n(&mut init_q, &r_q, lane, rv);
                put_n(&mut init_q, &t_q, lane, tv);
                put_n(&mut init_q, &y_q, lane, yv);
                if sv { init_q[sg_q.0 as usize] |= 1u64 << lane; }
            }
            let sim = run_cl(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|bits| {
                for (i, &bid) in ox_b.iter().enumerate() { if ox_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                for (i, &bid) in oy_b.iter().enumerate() { if oy_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
            });
            let mut max_err = 0u128;
            let mask33 = (1u128 << 33) - 1;
            for (lane, &(r1, t1, s1, _ym1, lam, r2, _t2, s2, ym2)) in cases.iter().enumerate() {
                let ap = |v: N, s: bool| if s { sub_p(N::ZERO, v) } else { v };
                let val_p = match kind {
                    ScanKind::E1 => add_p(ap(mul_p(N::from(3u64), (r1 >> 4) << 4), s1), mul_p(c3ox, t1)),
                    ScanKind::F18 => sub_p(ap(c3ox2, s1), ap(mul_p(c2oy, lam), s1)),
                    ScanKind::Fp17 => sub_p(ap(mul_p(c2oy, ym2), s2), ap(mul_p(c3ox2, r2), s2)),
                    _ => unreachable!(),
                };
                let got = get_u128(&sim.q, &acc[16..48], lane);
                let want = want_frac(val_p, 32);
                let err = got.wrapping_sub(want).min(want.wrapping_sub(got)) & ((1u128 << 32) - 1);
                if err > max_err { max_err = err; }
            }
            let scr_bad = sim.q[scr3[0].0 as usize] | sim.q[scr3[1].0 as usize] | sim.q[scr3[2].0 as usize];
            eprintln!("[M] FAST {label}: tof={} max_err32={max_err} scr={scr_bad:#x} phase={:#x}", sim.tof / 64, sim.phase);
            assert_eq!((scr_bad, sim.phase), (0, 0));
            assert!(max_err <= 2, "{label} max_err32={max_err}");
        }

        // 2. Test eval_rt_a_frac (ScanBp::A) and eval_t3_a_frac (ScanB::A)
        {
            let mut b = B::new();
            let r_q = b.alloc_n(128);
            let t_q = b.alloc_n(128);
            let d_q = b.alloc_n(128);
            let acc = b.alloc_n(45);
            let c0 = b.alloc();
            let ov = b.alloc();
            eval_rt_a_frac(&mut b, &r_q, &t_q, &acc, false, c0, ov, &d_q);
            b.flush_dependency();
            let mut init_q = vec![0u64; b.width() as usize];
            for (lane, c) in cases.iter().enumerate() {
                put_n(&mut init_q, &r_q, lane, c.5);
                put_n(&mut init_q, &t_q, lane, c.6);
            }
            let sim = run_cl(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|_| {});
            let mut max_err = 0u128;
            let mask39 = (1u128 << 39) - 1;
            for (lane, c) in cases.iter().enumerate() {
                let got = get_u128(&sim.q, &acc[6..45], lane);
                let want = want_frac(mul_p(c.5, c.6), 39);
                let err = got.wrapping_sub(want).min(want.wrapping_sub(got)) & mask39;
                if err > max_err { max_err = err; }
            }
            eprintln!("[M] FAST ScanBp::A (rt): tof={} max_err39={max_err} c0={:#x} ov={:#x} phase={:#x}", sim.tof / 64, sim.q[c0.0 as usize], sim.q[ov.0 as usize], sim.phase);
            assert_eq!((sim.q[c0.0 as usize], sim.q[ov.0 as usize], sim.phase), (0, 0, 0));
            assert!(max_err <= 2, "rt max_err39={max_err}");
        }
        {
            let mut b = B::new();
            let t_q = b.alloc_n(128);
            let dirty = b.alloc_n(128);
            let acc = b.alloc_n(49);
            let anc = b.alloc();
            let c0 = b.alloc();
            let ov = b.alloc();
            eval_t3_a_frac(&mut b, &t_q, &acc, false, anc, c0, ov, &dirty);
            b.flush_dependency();
            let mut init_q = vec![0u64; b.width() as usize];
            for (lane, c) in cases.iter().enumerate() {
                put_n(&mut init_q, &t_q, lane, c.1);
                put_n(&mut init_q, &dirty, lane, c.0);
            }
            let sim = run_cl(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|_| {});
            let mut max_err = 0u128;
            let mask38 = (1u128 << 38) - 1;
            for (lane, c) in cases.iter().enumerate() {
                let got = get_u128(&sim.q, &acc[11..49], lane);
                let t3 = mul_p(c.1, mul_p(c.1, c.1));
                let want = want_frac(t3, 38);
                let err = got.wrapping_sub(want).min(want.wrapping_sub(got)) & mask38;
                if err > max_err { max_err = err; }
            }
            eprintln!("[M] FAST ScanB::A (t3): tof={} max_err38={max_err} anc={:#x} c0={:#x} ov={:#x} phase={:#x}", sim.tof / 64, sim.q[anc.0 as usize], sim.q[c0.0 as usize], sim.q[ov.0 as usize], sim.phase);
            assert_eq!((sim.q[anc.0 as usize], sim.q[c0.0 as usize], sim.q[ov.0 as usize], sim.phase), (0, 0, 0, 0));
            assert!(max_err <= 2, "t3 max_err38={max_err}");
        }
    }

    struct ClSim { q: Vec<u64>, phase: u64, tof: u64 }
    fn run_cl(ops: &[Op], nq: usize, init_q: &dyn Fn(&mut [u64]), init_c: &dyn Fn(&mut [u64])) -> ClSim {
        use crate::circuit::{OperationType::*, NO_BIT};
        let nb = ops.iter().flat_map(|o| [o.c_condition, o.c_target]).filter(|&c| c != NO_BIT).map(|c| c.0 as usize + 1).max().unwrap_or(1);
        let mut q = vec![0u64; nq];
        let mut c = vec![0u64; nb];
        init_q(&mut q);
        init_c(&mut c);
        let mut phase = 0u64;
        let mut tof = 0u64;
        let mut stack: Vec<u64> = Vec::new();
        let mut mask = !0u64;
        let mut hmr_idx = 0u64;
        for op in ops {
            let m = if op.c_condition != NO_BIT { mask & c[op.c_condition.0 as usize] } else { mask };
            match op.kind {
                PushCondition => { stack.push(mask); mask &= c[op.c_condition.0 as usize]; }
                PopCondition => { mask = stack.pop().unwrap(); }
                X => q[op.q_target.0 as usize] ^= m,
                Z => phase ^= m & q[op.q_target.0 as usize],
                CX => q[op.q_target.0 as usize] ^= m & q[op.q_control1.0 as usize],
                CZ => phase ^= m & q[op.q_control1.0 as usize] & q[op.q_target.0 as usize],
                CCX => {
                    tof += m.count_ones() as u64;
                    q[op.q_target.0 as usize] ^= m & q[op.q_control1.0 as usize] & q[op.q_control2.0 as usize];
                }
                CCZ => {
                    tof += m.count_ones() as u64;
                    phase ^= m & q[op.q_control1.0 as usize] & q[op.q_control2.0 as usize] & q[op.q_target.0 as usize];
                }
                Swap => {
                    let a = op.q_control1.0 as usize;
                    let b = op.q_target.0 as usize;
                    let diff = (q[a] ^ q[b]) & m;
                    q[a] ^= diff;
                    q[b] ^= diff;
                }
                BitStore0 => c[op.c_target.0 as usize] &= !m,
                BitStore1 => c[op.c_target.0 as usize] |= m,
                BitInvert => c[op.c_target.0 as usize] ^= m,
                Register | AppendToRegister => {}
                Neg => phase ^= m,
                Hmr => {
                    hmr_idx = hmr_idx.wrapping_add(1);
                    let r = hmr_idx.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(17) ^ 0xA5A5_5A5A_F0F0_0F0Fu64;
                    let qb = q[op.q_target.0 as usize];
                    phase ^= m & qb & r;
                    c[op.c_target.0 as usize] = (c[op.c_target.0 as usize] & !m) | (r & m);
                    q[op.q_target.0 as usize] &= !m;
                }
                R => {
                    hmr_idx = hmr_idx.wrapping_add(1);
                    let r = hmr_idx.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(17) ^ 0xA5A5_5A5A_F0F0_0F0Fu64;
                    phase ^= m & q[op.q_target.0 as usize] & r;
                    q[op.q_target.0 as usize] &= !m;
                }
                _ => panic!("unsupported op {:?}", op.kind),
            }
        }
        assert!(stack.is_empty());
        ClSim { q, phase, tof }
    }

    #[test]
    fn test_chli_pruefer_all7_q640_64() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let mut pt = o;
        for _ in 0..19 { pt = ec_add(pt, (gx, gy)); }
        let (ox_val, oy_val) = o;

        struct Case {
            dx: N, dy: N, lam: N, dxp: N, ndy: N,
            r1: N, t1: N, sig1: bool, ym1: N,
            r2: N, t2: N, sig2: bool, ym2: N,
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
            let ym1 = mul_p(dy, t1);
            let ym2 = mul_p(lam, r2);
            cases.push(Case { dx, dy, lam, dxp, ndy, r1, t1, sig1, ym1, r2, t2, sig2, ym2 });
        }

        let specs: &[(ScanKind, usize, &str)] = &[
            (ScanKind::E1,     4, "E1"),
            (ScanKind::F18,    4, "F18"),
            (ScanKind::Fp17,   4, "Fp17"),
            (ScanKind::E5,     4, "E5"),
            (ScanKind::ScanI,  10, "ScanI"),
            (ScanKind::ScanBp, 10, "ScanBp"),
            (ScanKind::ScanB,  10, "ScanB"),
        ];

        for &(kind, e, label) in specs {
            for poison in [false, true] {
                if poison && kind != ScanKind::E1 && kind != ScanKind::ScanB {
                    continue;
                }
                let mut b = B::new();
                let ox_b = b.declare_bits(2, 256);
                let oy_b = b.declare_bits(3, 256);
                let cl_rns = Rns10ClCache::build(&mut b, &ox_b, &oy_b, 104);
                let cl_p = ClModPCache::build(&mut b, &ox_b, &oy_b);

                let (r_q, t_q, x_q, y_q, sg_q) = match kind {
                    ScanKind::ScanI => (None, None, Some(b.alloc_n(256)), b.alloc_n(256), None),
                    _ => (Some(b.alloc_n(128)), Some(b.alloc_n(128)), None, b.alloc_n(256), Some(b.alloc())),
                };
                let live_base = b.live as usize; // 512 for ScanI, 513 for others
                let clean_q = b.alloc_n(640 - live_base); // EXACT Q = 640!
                assert_eq!(b.peak as usize, 640);

                // Select erased target register slice (low `e` bits) & Hmr-erase it!
                let (dst_slice, inp_r, inp_t, inp_y): (Vec<Q>, Option<Vec<Q>>, Option<Vec<Q>>, Vec<Q>) = match kind {
                    ScanKind::E1 | ScanKind::E5 => {
                        let r = r_q.as_ref().unwrap();
                        (r[0..e].to_vec(), Some(r[e..].to_vec()), t_q.clone(), y_q.clone())
                    }
                    ScanKind::F18 | ScanKind::Fp17 => {
                        let t = t_q.as_ref().unwrap();
                        (t[0..e].to_vec(), r_q.clone(), Some(t[e..].to_vec()), y_q.clone())
                    }
                    ScanKind::ScanI | ScanKind::ScanBp | ScanKind::ScanB => {
                        (y_q[0..e].to_vec(), r_q.clone(), t_q.clone(), y_q[e..].to_vec())
                    }
                    ScanKind::ScanIp => unreachable!(),
                };

                let m_bits = b.fresh_bits(e);
                for i in 0..e {
                    b.hmr_to(dst_slice[i], m_bits[i]);
                }
                let m_pass = if poison {
                    let mut mp = m_bits.clone();
                    mp[0] = b.fresh_bits(1)[0]; // zero bit -> breaks Z_if phase repayment!
                    mp
                } else {
                    m_bits.clone()
                };

                let mut dirty_pool: Vec<Q> = Vec::new();
                dirty_pool.extend_from_slice(&inp_y);
                if let Some(ref rq) = inp_r { dirty_pool.extend_from_slice(rq); }
                if let Some(ref xq) = x_q { dirty_pool.extend_from_slice(xq); }

                let inp = ScanInputs {
                    kind, e,
                    r: inp_r.as_deref(),
                    t: inp_t.as_deref(),
                    x: x_q.as_deref(),
                    y: &inp_y,
                    sign: sg_q,
                    ox: &ox_b,
                    oy: &oy_b,
                };
                chli_pruefer_scan(&mut b, &inp, &dst_slice, &m_pass, &cl_rns, &cl_p, &clean_q, &dirty_pool);
                b.flush_dependency();
                let st_tof = b.tof;
                let pk = b.peak;
                assert_eq!(pk as usize, 640, "{label} exceeded Q=640 (peak={pk})!");

                let mut init_q = vec![0u64; 640];
                for (lane, c) in cases.iter().enumerate() {
                    if let Some(ref rq) = r_q {
                        let v = if matches!(kind, ScanKind::E1 | ScanKind::F18 | ScanKind::ScanB) { c.r1 } else { c.r2 };
                        put_n(&mut init_q, rq, lane, v);
                    }
                    if let Some(ref tq) = t_q {
                        let v = if matches!(kind, ScanKind::E1 | ScanKind::F18 | ScanKind::ScanB) { c.t1 } else { c.t2 };
                        put_n(&mut init_q, tq, lane, v);
                    }
                    if let Some(ref xq) = x_q {
                        put_n(&mut init_q, xq, lane, c.dx);
                    }
                    let yv = match kind {
                        ScanKind::ScanB => c.dy,
                        ScanKind::E1 => c.ym1,
                        ScanKind::F18 | ScanKind::ScanI | ScanKind::ScanBp => c.lam,
                        ScanKind::Fp17 => c.ym2,
                        ScanKind::E5 => c.ndy,
                        ScanKind::ScanIp => unreachable!(),
                    };
                    put_n(&mut init_q, &y_q, lane, yv);
                    if let Some(sq) = sg_q {
                        let sv = if matches!(kind, ScanKind::E1 | ScanKind::F18 | ScanKind::ScanB) { c.sig1 } else { c.sig2 };
                        if sv { init_q[sq.0 as usize] |= 1u64 << lane; }
                    }
                }
                let sim = run_cl(&b.ops, 640, &|qv| qv.copy_from_slice(&init_q), &|bits| {
                    for (i, &bid) in ox_b.iter().enumerate() { if ox_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                    for (i, &bid) in oy_b.iter().enumerate() { if oy_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                });
                let bad = sim.q.iter().zip(&init_q).fold(0u64, |acc, (a, e)| acc | (a ^ e));
                if poison {
                    eprintln!("[M] CHLI-PRUEFER {label:6} MUTANT (Q={pk}): bad={bad:#x} phase={:#x} (MUST BE NONZERO!)", sim.phase);
                    assert_ne!(sim.phase, 0, "{label} phase-poison mutant NOT caught!");
                } else {
                    let clean_bad = clean_q.iter().fold(0u64, |acc, &q| acc | sim.q[q.0 as usize]);
                    let dst_bad = dst_slice.iter().fold(0u64, |acc, &q| acc | (sim.q[q.0 as usize] ^ init_q[q.0 as usize]));
                    eprintln!(
                        "[M] CHLI-PRUEFER {label:6} (e={e}, Q={pk}): static_tof={st_tof:8} exec_tof={:8} bad={bad:#x} (dst={dst_bad:#x} cln={clean_bad:#x}) phase={:#x}",
                        sim.tof / 64, sim.phase
                    );
                    assert_eq!((bad, sim.phase), (0, 0), "{label} FAILED 64/64! bad={bad:#x} phase={:#x}", sim.phase);
                }
            }
        }
    }
}
