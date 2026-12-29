//! Exact `Q = 621` (`max_q <= 620`, `C = n - 1`, `n in {127, 128, 129}`) modular division core (`I4`/`I12`/`Sym`).
//!
//! Computes `|r[n], Y[256], 0^{n-1}, pass> -> |r[n], (Y / r) mod P, 0^{n-1}, pass>` in `621` qubits:
//! - `n = 127` (`I12`): `r[127]`, `y[256]`, `clean[126]`, `pass[112]` (`621` qubits, `139` cl bits)
//! - `n = 128` (`Sym`): `r[128]`, `y[256]`, `clean[127]`, `pass[110]` (`621` qubits, `140` cl bits)
//! - `n = 129` (`I4`):  `r[129]`, `y[256]`, `clean[128]`, `pass[108]` (`621` qubits, `141` cl bits)
//!
//! Architecture (`C = n - 1`, `r >= 64`):
//! - **Stage 1 (`S1_P0a_r32`) + Stage 2 (`S2_Walk1`):** `divide_reduced_621_r32` -> 2-cache `Walk #1`,
//!   with `hi = r[n-1] | r[n-2]` separating `A-Lo` (`r < 2^{n-2}`, `n_lo2 = n - 2`) from `A-Hi U B` (`r >= 2^{n-2}`).
//! - **Stage 3A + 4A + 5A (`A-Lo`):** compresses 1 of the 2 guaranteed zero bits of `g` to `l_lo[n-1]`,
//!   then runs `n_lo2 = n - 2` `S3a/S3b/S3c/Walk2/S5.1-5.3` verbatim into the unified join.
//! - **Stage 3B + 4B + 5B (`A-Hi U B`):** `B1` (`r_reg[1]==1`) full 1-pass (odd 2-LSB echo + even `r_half`),
//!   then `B5b/B5a/B4a/B3a/B2` Part 1 -> synchronized `Hmr(sign)` -> Part 2 -> `S5_SyncHmr` ->
//!   2-cache `Walk #2` + `S5.1` -> `pack_zk_hi_top1_621` (`B`) & `pack_zk_hi_top1` (`A-Hi`) -> unified join.
//! - **Stage 6a + 6b (`S6a_Rr_621` + `S6b`):** consumes `y[0]` into `k_full = R_r[0..n]` (even `r_half` + odd `consume_lsb`),
//!   `Hmr(y[1..5])` (4 clean wires), 1-cache `Walk #3` -> repay all phases -> 1-cache `Walk #4` ->
//!   5-bit recovery `y[0..5]` (respecting `C mod 32 = 17` for `t >= 5`) & clear all private cl bits.
//! - **Stage 7 (`S7`):** 3-band 0-clean `S7a + S7b`:
//!   - Band 1 (`r[n-1] == 0`): `n-1`-bit unfolded `horner_0clean + S7a + S7b`.
//!   - Band 2 (`r[n-1] == 1 && r[0] == 0`): `n-1`-bit unfolded `r_half = r >> 1` `S7a + S7b` (`y[0]` invariant!).
//!   - Band 3 (`r[n-1] == 1 && r[0] == 1`): 0-clean folded odd-`r` `horner_odd_folded + S7a_folded + step_div_folded_odd`!

use super::div_622::{
    adjust_even_0clean, adjust_even_0clean_ctrl, all_wires_without, asym_0fire_no_ov,
    divide_reduced_0clean, divide_reduced_622_r16,
    double_mod_even_iron_safe, double_mod_odd_only_0clean, emit_controlled, emit_phase_gated,
    horner_0clean_top1_ctrl, horner_consume_msb_top1_ctrl,
    horner_masked_ge4_0clean_ctrl, negate_mod_0clean, negate_mod_0clean_top1, p2_long_div_0clean,
    pack_reduced_0clean, pack_zk_hi_top1_mc, pack_z_exact_dyn_ge11_254_n127, short_naf_0clean_core,
    stage3b_lo_n127_cases123, stage3c_lo_n127, three_step_swap_mod_r_1clean, VirtualAcc,
};
use super::mul_621::{
    complement_minus1_top1, divide_reduced_621_r32, emit_controlled2,
    horner_consume_2lsb_odd_top1_ctrl, horner_even_half_top1_ctrl, mcswap, xor_2x_ge_rhalf_top1,
};
use super::*;

/// Pillar A5.2 default-on compile-time lever for `I12_620` (`div_p0b_621.rs`):
///   1. `s6b_restore_0123` Half-PP (`ConstM(60)` / `m_cut=56`) + Cached-Pr (`r < 2^60`) (~-18.3M RAW)
///   2. `S7_Band3_RegBOdd` `FAST_S7` (`horner` Loop 1 + `S7a` `add_mod_folded_odd` + `S7b` top-m cswap) (~-5.0M RAW)
pub const LEVER_BIG4_I12_OPT: bool = true;
/// Inert in empty env (`0` = default, `1` = force OFF for exact parent reproduction, `2` = force ON).
pub static BIG4_I12_OPT_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
/// Numbered deliberate break controls (`0`=exact, `1`=omit B-Odd y[0] swap, `2`=omit B-Even unstash, `3`=omit S7a add_mod_folded_odd).
pub static DEV_BIG4_I12_BREAK: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[inline]
pub fn big4_i12_opt_enabled() -> bool {
    match BIG4_I12_OPT_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => match std::env::var_os("DEV_BIG4_I12_OPT") {
            Some(v) if v == "0" => false,
            Some(v) if v == "1" => true,
            _ => LEVER_BIG4_I12_OPT,
        },
    }
}

#[inline]
pub fn big4_i12_break() -> u8 {
    let a = DEV_BIG4_I12_BREAK.load(std::sync::atomic::Ordering::Relaxed);
    if a != 0 { return a; }
    std::env::var("DEV_BIG4_I12_BREAK").ok().and_then(|s| s.parse().ok()).unwrap_or(0)
}

/// 0-clean-wire exact folded odd-`r` modular addition `(v + x) mod (2^m + r_lo)` for `0 <= x < 2^m`,
/// exact identity on BOTH `RegA` (`tag=0, bv=0`) AND `RegB-Even` (`tag=1, a[0]=0, bv=0`),
/// exhaustively proven across `m = 4, 5` (`57,856 / 57,856` states, `d0 in {0, 1}`).
fn add_mod_folded_odd(
    b: &mut Builder,
    a: &[u16],
    bv: &[u16],
    tag: u16,
    x: &[u16],
    all_wires: &[u16],
) {
    let m = a.len();
    assert!(m >= 4 && bv.len() == m && x.len() == m);
    let pool = disjoint_pool(all_wires, &[a, bv, x, &[tag]]);
    assert!(pool.len() >= 10);
    let d = pool[0];
    let d2 = pool[1];
    let d3 = pool[2];
    let p2 = &pool[2..];
    let p3 = &pool[3..];
    let p1 = &pool[1..];

    // Step 1: val = (val + x) mod 2^m on active register
    b.ttk_ctrl_add(&[tag, a[0]], x, bv, None, p1);
    b.x(tag);
    b.ttk_ctrl_add(&[tag, bv[0]], x, a, None, p1);
    b.x(tag);

    // Involution 1: Swap B <-> E2 (`(tag & a[0] & bv < x & bv < a) ^ (!tag & bv[0] & a < x & a < bv)`)
    {
        let toggle_p1 = |b: &mut Builder| {
            b.ttk_gt(&[], x, bv, d2, p2);
            b.ttk_gt(&[d2, tag, a[0]], a, bv, d, p2);
            b.ttk_gt(&[], x, bv, d2, p2);
            b.ttk_gt(&[d2, tag, a[0]], a, bv, d, p2);
            b.x(tag);
            b.ttk_gt(&[], x, a, d2, p2);
            b.ttk_gt(&[d2, tag, bv[0]], bv, a, d, p2);
            b.ttk_gt(&[], x, a, d2, p2);
            b.ttk_gt(&[d2, tag, bv[0]], bv, a, d, p2);
            b.x(tag);
        };
        let apply_1 = |b: &mut Builder| {
            for i in 0..m { b.cswap(d, a[i], bv[i]); }
            b.cx(d, tag);
        };
        toggle_p1(b); apply_1(b); toggle_p1(b); apply_1(b);
    }

    // Involution 2: on `(tag & a[0] & bv < x)`, `bv <- (x - 1 - bv) mod 2^m` (exact self-inverse!)
    {
        let toggle_p2 = |b: &mut Builder| {
            b.ttk_gt(&[tag, a[0]], x, bv, d, p1);
        };
        let apply_2 = |b: &mut Builder| {
            for &q in bv { b.mcx_dirty(&[d, tag, a[0]], q, p1); }
            b.ttk_ctrl_add(&[d, tag, a[0]], x, bv, None, p1);
        };
        toggle_p2(b); apply_2(b); toggle_p2(b); apply_2(b);
    }

    // Involution 3: on `tag & a[0] & ((bv + a < x) || (bv < x && bv + a >= 2^m))`, `bv <- (x - 1 - a - bv) mod 2^m`!
    {
        let toggle_p3 = |b: &mut Builder| {
            let toggle_carry = |b: &mut Builder| {
                b.xs(a);
                b.ttk_gt(&[], bv, a, d2, p2);
                b.xs(a);
            };
            toggle_carry(b);
            b.ttk_gt(&[d2, tag, a[0]], x, bv, d, p2);
            toggle_carry(b);
            b.ttk_gt(&[d2, tag, a[0]], x, bv, d, p2);
            b.ttk_ctrl_add(&[], a, bv, None, p2);
            let toggle_nc = |b: &mut Builder| {
                b.x(d2);
                b.ttk_gt(&[], a, bv, d2, p2);
            };
            toggle_nc(b);
            b.ttk_gt(&[d2, tag, a[0]], x, bv, d, p2);
            toggle_nc(b);
            b.ttk_gt(&[d2, tag, a[0]], x, bv, d, p2);
            b.ttk_ctrl_sub(&[], a, bv, None, p2);
        };
        let apply_3 = |b: &mut Builder| {
            for &q in bv { b.mcx_dirty(&[d, tag, a[0]], q, p1); }
            b.ttk_ctrl_add(&[d, tag, a[0]], x, bv, None, p1);
            b.ttk_ctrl_sub(&[d, tag, a[0]], a, bv, None, p1);
        };
        toggle_p3(b); apply_3(b); toggle_p3(b); apply_3(b);
    }

    // Involution 4: Swap E1 <-> E1'
    {
        let toggle_p4 = |b: &mut Builder| {
            let toggle_a_ge_x = |b: &mut Builder| {
                b.x(d2);
                b.ttk_gt(&[], x, a, d2, p2);
            };
            let inner_c1 = |b: &mut Builder| {
                b.x(tag);
                b.ttk_ctrl_sub(&[], bv, a, None, p3);
                let toggle_a0_ge_bv = |b: &mut Builder| {
                    b.x(d3);
                    b.xs(bv);
                    b.ttk_gt(&[], a, bv, d3, p3);
                    b.xs(bv);
                };
                toggle_a0_ge_bv(b);
                b.ttk_gt(&[d2, d3, tag, bv[0]], x, a, d, p3);
                toggle_a0_ge_bv(b);
                b.ttk_gt(&[d2, d3, tag, bv[0]], x, a, d, p3);
                b.ttk_ctrl_add(&[], bv, a, None, p3);
                b.x(tag);
            };
            toggle_a_ge_x(b); inner_c1(b); toggle_a_ge_x(b); inner_c1(b);

            let toggle_bv_lt_x = |b: &mut Builder| {
                b.ttk_gt(&[], x, bv, d2, p2);
            };
            let inner_c2 = |b: &mut Builder| {
                b.ttk_ctrl_add(&[], a, bv, None, p3);
                let toggle_nc = |b: &mut Builder| {
                    b.x(d3);
                    b.ttk_gt(&[], a, bv, d3, p3);
                };
                let xor_ge_x = |b: &mut Builder| {
                    b.mcx_dirty(&[d2, d3, tag, a[0]], d, p3);
                    b.ttk_gt(&[d2, d3, tag, a[0]], x, bv, d, p3);
                };
                toggle_nc(b); xor_ge_x(b); toggle_nc(b); xor_ge_x(b);
                b.ttk_ctrl_sub(&[], a, bv, None, p3);
            };
            toggle_bv_lt_x(b); inner_c2(b); toggle_bv_lt_x(b); inner_c2(b);
        };
        let apply_4 = |b: &mut Builder| {
            b.x(tag);
            b.ttk_ctrl_sub(&[d, tag], bv, a, None, p1);
            b.x(tag);
            for i in 0..m { b.cswap(d, a[i], bv[i]); }
            b.cx(d, tag);
            b.x(tag);
            b.ttk_ctrl_add(&[d, tag], bv, a, None, p1);
            b.x(tag);
        };
        toggle_p4(b); apply_4(b); toggle_p4(b); apply_4(b);
    }
}

// =========================================================================
// 1. STAGE 5B PACKER (`255 + n` WIRES) & STAGE 6A/6B HELPERS
// =========================================================================

/// Exact `Q = 621` Regime B packer (`255 + n` wires: `y_255[255]` + `k_b[n]`):
/// `(y_255[0..q_bits] = Q_r, y_255[q_bits..255] = 0^{n-2}, k_b[0..n] = k)`
/// -> `(y_255[0..255] = Z_k[0..255], k_b[n-1] = Z_k[255], k_b[0..n-1] = 0^{n-1})`!
pub(super) fn pack_zk_hi_top1_621(
    b: &mut Builder,
    en: u16,
    r_lo: &[u16],  // n - 1 wires: r[0..n-1] (implicit r[n-1] === 1 when en == 1)
    y_255: &[u16], // 255 wires
    k_b: &[u16],   // n wires
    all_wires: &[u16],
) {
    let n = k_b.len();
    assert!(matches!(n, 125 | 127 | 128 | 129));
    assert_eq!(r_lo.len(), n - 1);
    assert_eq!(y_255.len(), 255);
    let q_bits = 257 - n; // 130 / 129 / 128
    b.reverse(|b| {
        // Forward division of Z_k = y_255[0..255] ++ [k_b[n-1]] by r = r_lo + 2^{n-1} with k_b[0..n-1] = 0^{n-1}:
        for i in 0..(n - 2) {
            b.cswap(en, y_255[q_bits + i], k_b[i]);
        }
        b.cswap(en, k_b[n - 1], k_b[n - 2]); // Z_k[255] -> k_b[n - 2], k_b[n - 1] = 0!
        let r_top_tmp = y_255[253];
        let hi_bit = y_255[254];
        b.cx(en, r_top_tmp);
        let mut r_pad: Vec<u16> = Vec::with_capacity(n);
        r_pad.extend_from_slice(r_lo);
        r_pad.push(r_top_tmp);
        for j in (0..q_bits).rev() {
            let yj = y_255[j];
            let pool = disjoint_pool(all_wires, &[&r_pad, k_b, &[en, hi_bit, yj]]);
            b.cswap(en, hi_bit, yj);
            for i in 0..n {
                b.cswap(en, hi_bit, k_b[i]);
            }
            b.ttk_ctrl_sub(&[en], &r_pad, k_b, Some(hi_bit), &pool);
            b.ccx(en, hi_bit, yj);
            b.ttk_ctrl_add(&[en, yj], &r_pad, k_b, Some(hi_bit), &pool);
            b.cx(en, yj);
        }
        b.cx(en, r_top_tmp);
    });
}

/// General (non-top1) odd-`r` 5-echo: maps `v in {0, 1}` -> `v * (+2^{-256} * P) mod r` (`r[0]` in `ctrls`).
fn echo_2neg256_p_odd_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    r: &[u16],
    all_wires: &[u16],
) {
    let pool_d = disjoint_pool(all_wires, &[acc, r, ctrls]);
    let d = pool_d[0];
    let p_z = &pool_d[1..];
    let mut cc_d = Vec::with_capacity(ctrls.len() + 1);
    cc_d.extend_from_slice(ctrls);
    cc_d.push(d);
    let mut va = VirtualAcc::new(acc);
    let echo_sub_from_1 = |b: &mut Builder, va: &VirtualAcc| {
        let toggle_p = |b: &mut Builder| {
            b.mcx_dirty(ctrls, d, p_z);
            b.zero_test(ctrls, &va.cur, d, p_z);
            va.sub1_odd(b, ctrls, r, all_wires);
            b.zero_test(ctrls, &va.cur, d, p_z);
            va.add1_odd(b, ctrls, r, all_wires);
        };
        let inv_1 = |b: &mut Builder| {
            negate_mod_0clean(b, &cc_d, &va.cur, r, all_wires);
            va.add1_odd(b, &cc_d, r, all_wires);
        };
        toggle_p(b);
        inv_1(b);
        toggle_p(b);
        inv_1(b);
    };
    for _ in 0..4 { va.hlv_odd(b, ctrls, r, None, false, all_wires); }
    negate_mod_0clean(b, ctrls, &va.cur, r, all_wires);
    echo_sub_from_1(b, &va);
    for _ in 0..2 { va.hlv_odd(b, ctrls, r, None, false, all_wires); }
    echo_sub_from_1(b, &va);
    for _ in 0..4 { va.hlv_odd(b, ctrls, r, None, false, all_wires); }
    echo_sub_from_1(b, &va);
    for _ in 0..22 { va.hlv_odd(b, ctrls, r, None, false, all_wires); }
    negate_mod_0clean(b, ctrls, &va.cur, r, all_wires);
    echo_sub_from_1(b, &va);
    for _ in 0..224 { va.hlv_odd(b, ctrls, r, None, false, all_wires); }
    echo_sub_from_1(b, &va);
    va.finish(b, ctrls, all_wires);
}

/// General (non-top1) odd-only `short_naf_odd_only_0clean_core` (`r[0]` in `ctrls`, 2x faster than mixed!).
pub(super) fn short_naf_odd_only_0clean_core(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    x: &[u16],
    r: &[u16],
    all_wires: &[u16],
) {
    let l = x.len();
    assert!(l <= 256 && l >= 33);
    let ext = disjoint_pool(all_wires, &[acc, x, r, ctrls]);
    assert!(ext.len() >= 34);
    let z = &ext[..33];
    let d = ext[33];
    let mut c_d = Vec::with_capacity(ctrls.len() + 1);
    c_d.extend_from_slice(ctrls);
    c_d.push(d);

    let mut va = VirtualAcc::new(acc);
    for &q in x.iter().rev() { va.dbl_odd(b, ctrls, r, Some(q), false, all_wires); }
    negate_mod_0clean(b, ctrls, &va.cur, r, all_wires);
    for _ in 0..(256 - l) { va.dbl_odd(b, ctrls, r, None, false, all_wires); }
    for &q in z { va.hlv_odd(b, ctrls, r, Some(q), false, all_wires); }
    negate_mod_0clean(b, &c_d, &va.cur, r, all_wires);
    va.sub1_odd(b, &c_d, r, all_wires);
    extend_c_624(b, x, z, Some(d), all_wires);
    va.add1_odd(b, &c_d, r, all_wires);
    b.reverse(|b| extend_c_624(b, x, z, Some(d), all_wires));
    negate_mod_0clean(b, &c_d, &va.cur, r, all_wires);

    extend_c_624(b, x, z, None, all_wires);
    for &q in z.iter().rev().chain(x.iter().rev()) {
        va.dbl_odd(b, ctrls, r, Some(q), false, all_wires);
    }
    b.reverse(|b| extend_c_624(b, x, z, None, all_wires));
    va.finish(b, ctrls, all_wires);
}

/// Stage 6a ODD-`r` Horner consuming `y0` into `acc[n - 1]` (`acc = k_w[0..n-1] ++ [y0]`, `r[0]` in `ctrls`).
fn horner_consume_lsb_odd_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    k_w: &[u16],
    y_hi: &[u16], // len 255: y[1..256]
    y0: u16,
    r: &[u16],
    all_wires: &[u16],
) {
    let n = r.len();
    assert_eq!(k_w.len(), n - 1);
    assert_eq!(y_hi.len(), 255);
    let mut acc = Vec::with_capacity(n);
    acc.extend_from_slice(k_w);
    acc.push(y0);

    mcswap(b, ctrls, acc[0], y0, all_wires);
    echo_2neg256_p_odd_0clean(b, ctrls, &acc, r, all_wires);
    {
        let mut va = VirtualAcc::new(&acc);
        for _ in 0..256 { va.hlv_odd(b, ctrls, r, None, false, all_wires); }
        va.finish(b, ctrls, all_wires);
    }
    short_naf_odd_only_0clean_core(b, ctrls, &acc, y_hi, r, all_wires);
    double_mod_odd_only_0clean(b, ctrls, &acc, r, None, false, all_wires);
}

/// General (non-top1) EVEN-`r` half-modulus Horner (`acc_h` len `n - 1`, `r_half = r[1..n]` len `n - 1`):
/// computes `acc_h = (-P * y_hi - ((P + 1)/2) * y0) mod r_half` (`y_hi` len `255`, `y0` unconsumed!).
pub(super) fn horner_even_half_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    acc_h: &[u16],
    y_hi: &[u16], // len 255
    y0: u16,
    r_half: &[u16],
    skip_msb_dec: bool,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w_h = acc_h.len();
    assert_eq!(r_half.len(), w_h);
    assert_eq!(y_hi.len(), 255);
    // 1. acc_h = 2^{t_h} * (-P * y_hi) mod r_odd:
    short_naf_0clean_core(b, ctrls, acc_h, y_hi, r_half, all_wires);
    // 2. Controlled on ctrls ++ [y0]: add 2^{t_h} * (-(P + 1)/2) mod r_odd:
    {
        let mut cc_y0 = Vec::with_capacity(ctrls.len() + 1);
        cc_y0.extend_from_slice(ctrls);
        cc_y0.push(y0);
        let mut va = VirtualAcc::new(acc_h);
        for _ in 0..255 { va.hlv(b, &cc_y0, r_half, None, all_wires); }
        va.sub2t(b, &cc_y0, r_half, all_wires);
        for j in (0..255usize).rev() {
            va.dbl(b, &cc_y0, r_half, None, all_wires);
            if matches!(j, 31 | 9 | 3) { va.add2t(b, &cc_y0, r_half, all_wires); }
            else if j == 5 { va.sub2t(b, &cc_y0, r_half, all_wires); }
        }
        va.finish(b, &cc_y0, all_wires);
    }
    // 3. Even-r_half low-bit fill: acc_h[0..t_h] = (C * y_hi + ((C - 1)/2) * y0) mod 2^{t_h}:
    {
        let y_lo = &y_hi[0..w_h - 1];
        let pool_y = disjoint_pool(all_wires, &[y_lo, &[y0]]);
        mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y);
        b.inc_dirty(&[y0], &y_lo[31..], None, &pool_y);
        b.inc_dirty(&[y0], &y_lo[9..], None, &pool_y);
        b.dec_dirty(&[y0], &y_lo[5..], None, &pool_y);
        b.inc_dirty(&[y0], &y_lo[3..], None, &pool_y);

        adjust_even_0clean_ctrl(b, ctrls, r_half, acc_h, Some(y_lo), true, all_wires);

        let pool_cp = disjoint_pool(all_wires, &[acc_h, r_half, y_lo, ctrls]);
        let r_dec = if skip_msb_dec { &r_half[..w_h - 1] } else { r_half };
        let copy_lim = if skip_msb_dec { w_h - 2 } else { w_h - 1 };
        let copy_mask = |b: &mut Builder| {
            for i in 0..copy_lim {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls);
                cc.push(r_half[i + 1]);
                cc.push(y_lo[i]);
                b.mcx_dirty(&cc, acc_h[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], r_dec, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], r_dec, None, &pool_cp);

        b.dec_dirty(&[y0], &y_lo[3..], None, &pool_y);
        b.inc_dirty(&[y0], &y_lo[5..], None, &pool_y);
        b.dec_dirty(&[y0], &y_lo[9..], None, &pool_y);
        b.dec_dirty(&[y0], &y_lo[31..], None, &pool_y);
        b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y));
    }
}

/// Stage 6b restore (`y[0..4]` recovered, `k_w[0..n-1] === 0^{n-1}`!):
/// Entry: `k_full = [y[0], k_w[0..n-1]] = R_r[0..n]`, `y[1..4] === 0^3`, `y[4..256] = Z_k[4..256]`.
/// Exit:  `y[0..256] = Z_k[0..256]`, `k_w[0..n-1] === 0^{n-1}`!
fn s6b_restore_0123(
    b: &mut Builder,
    r_w: &[u16],
    k_w: &[u16],
    y: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = r_w.len();
    assert_eq!(k_w.len(), n - 1);
    assert_eq!(y.len(), 256);

    // ---- A. EVEN r (`r_w[0] == 0`): `y[0]` ALREADY holds `Z_k[0]`! Recover `y[1..4]` on `r_half = r_w[1..n]`! ----
    {
        b.x(r_w[0]);
        let en_ev = [r_w[0]];
        let r_half = &r_w[1..n]; // len n - 1
        let y_hi = &y[1..256];   // len 255; y_hi[0..3] = y[1..4] === 0^3!
        let y0 = y[0];

        // 1. Copy known y_hi[0..min(t_h, 3)] from k_w[0..min(t_h, 3)] (C === 1 mod 8, (C-1)/2 === 0 mod 8!)
        {
            let pool = disjoint_pool(all_wires, &[k_w, r_half, &y_hi[..3], &[r_w[0]]]);
            for b_idx in 0..3usize {
                for z in 0..=b_idx { b.x(r_half[z]); }
                let mut cc = Vec::with_capacity(b_idx + 3);
                cc.push(r_w[0]);
                for z in 0..=b_idx { cc.push(r_half[z]); }
                cc.push(k_w[b_idx]);
                b.mcx_dirty(&cc, y_hi[b_idx], &pool);
                for z in 0..=b_idx { b.x(r_half[z]); }
            }
        }

        // 2. Reverse horner_even_half_0clean -> k_w = 2^{t_h} * 2^{-256 - 255} * P * (y_hi_true - y_hi_cur) mod r_odd!
        b.reverse(|b| horner_even_half_0clean(b, &en_ev, k_w, y_hi, y0, r_half, false, prime, all_wires));
        {
            let mut va = VirtualAcc::new(k_w);
            for _ in 0..255 { va.dbl(b, &en_ev, r_half, None, all_wires); }
            va.finish(b, &en_ev, all_wires);
        }
        // Divide by 2^{min(t_h, 3)} on t_h >= 1, then negate -> -u_miss * 2^{-256} * P * 2^{t_h}:
        {
            b.x(r_half[0]);
            b.reverse(|b| double_mod_even_iron_safe(b, &[r_w[0], r_half[0]], &k_w[1..], &r_half[1..], None, k_w[0], all_wires));
            b.x(r_half[1]);
            b.reverse(|b| double_mod_even_iron_safe(b, &[r_w[0], r_half[0], r_half[1]], &k_w[2..], &r_half[2..], None, k_w[1], all_wires));
            b.x(r_half[2]);
            b.reverse(|b| double_mod_even_iron_safe(b, &[r_w[0], r_half[0], r_half[1], r_half[2]], &k_w[3..], &r_half[3..], None, k_w[2], all_wires));
            b.x(r_half[2]);
            b.x(r_half[1]);
            b.x(r_half[0]);
        }
        negate_mod_0clean(b, &en_ev, k_w, r_half, all_wires);

        // 3. 3-bit odd-slice ping-pong recovery (t_h = 0..3: 7, 3, 1 = 11 P-steps!):
        let add_1_odd = |b: &mut Builder, cc: &[u16], a: &[u16], r: &[u16]| {
            b.reverse(|b| double_mod_odd_only_0clean(b, cc, a, r, None, false, all_wires));
            double_mod_odd_only_0clean(b, cc, a, r, None, true, all_wires);
        };
        let sub_1_odd = |b: &mut Builder, cc: &[u16], a: &[u16], r: &[u16]| {
            b.reverse(|b| add_1_odd(b, cc, a, r));
        };
        let step_fwd_odd = |b: &mut Builder, cc: &[u16], a: &[u16], r: &[u16]| {
            let mut va = VirtualAcc::new(a);
            va.add1_odd(b, cc, r, all_wires);
            for j in (0..256usize).rev() {
                va.dbl_odd(b, cc, r, None, false, all_wires);
                if matches!(j, 32 | 10 | 4 | 0) { va.sub1_odd(b, cc, r, all_wires); }
                else if j == 6 { va.add1_odd(b, cc, r, all_wires); }
            }
            va.finish(b, cc, all_wires);
        };
        let step_rev_odd = |b: &mut Builder, cc: &[u16], a: &[u16], r: &[u16]| {
            let mut va = VirtualAcc::new(a);
            for j in 0..256usize {
                if matches!(j, 0 | 4 | 10 | 32) { va.sub1_odd(b, cc, r, all_wires); }
                else if j == 6 { va.add1_odd(b, cc, r, all_wires); }
                va.hlv_odd(b, cc, r, None, false, all_wires);
            }
            va.add1_odd(b, cc, r, all_wires);
            va.finish(b, cc, all_wires);
        };
        let pool_z = disjoint_pool(all_wires, &[k_w, &r_half[..3], &y_hi[..3], &[r_w[0]]]);
        for s in 1..=7usize {
            let odd_s = (s & 1) == 1;
            if odd_s { step_fwd_odd(b, &[r_w[0], r_half[0]], k_w, r_half); }
            else { step_rev_odd(b, &[r_w[0], r_half[0]], k_w, r_half); }
            if s <= 3 {
                b.x(r_half[0]);
                if odd_s { step_fwd_odd(b, &[r_w[0], r_half[0], r_half[1]], &k_w[1..], &r_half[1..]); }
                else { step_rev_odd(b, &[r_w[0], r_half[0], r_half[1]], &k_w[1..], &r_half[1..]); }
                b.x(r_half[0]);
            }
            if s == 1 {
                b.x(r_half[0]); b.x(r_half[1]);
                step_fwd_odd(b, &[r_w[0], r_half[0], r_half[1], r_half[2]], &k_w[2..], &r_half[2..]);
                b.x(r_half[1]); b.x(r_half[0]);
            }
            for t_h in 0..3usize {
                let max_t = (1usize << (3 - t_h)) - 1;
                if s > max_t { continue; }
                for z in 0..t_h { b.x(r_half[z]); }
                let mut cc = Vec::with_capacity(t_h + 2);
                cc.push(r_w[0]);
                for z in 0..t_h { cc.push(r_half[z]); }
                cc.push(r_half[t_h]);
                for bit in 0..(3 - t_h) {
                    if (s >> bit) & 1 != 0 {
                        b.zero_test(&cc, k_w, y_hi[t_h + bit], &pool_z);
                    }
                }
                for z in 0..t_h { b.x(r_half[z]); }
            }
        }
        // Zeroing m_known * P across t_h = 0..3:
        let mut va_ez = VirtualAcc::new(k_w);
        let apply_bit_m = |b: &mut Builder, cur_k: &[u16], b_idx: usize, is_add: bool| {
            for t_h in 0..(3 - b_idx) {
                for z in 0..t_h { b.x(r_half[z]); }
                let ub = y_hi[t_h + b_idx];
                b.x(ub);
                let mut cc = Vec::with_capacity(t_h + 3);
                cc.push(r_w[0]);
                for z in 0..t_h { cc.push(r_half[z]); }
                cc.push(r_half[t_h]);
                cc.push(ub);
                if is_add {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_k[t_h..], &r_half[t_h..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_k[t_h..], &r_half[t_h..], None, true, all_wires);
                } else {
                    b.reverse(|b| {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_k[t_h..], &r_half[t_h..], None, false, all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_k[t_h..], &r_half[t_h..], None, true, all_wires);
                    });
                }
                b.x(ub);
                for z in 0..t_h { b.x(r_half[z]); }
            }
        };
        let _ = (add_1_odd, sub_1_odd);
        for j in 0..259usize {
            if j < 3 { apply_bit_m(b, &va_ez.cur, j, true); }
            if (4..7).contains(&j) { apply_bit_m(b, &va_ez.cur, j - 4, true); }
            if (6..9).contains(&j) { apply_bit_m(b, &va_ez.cur, j - 6, false); }
            if (10..13).contains(&j) { apply_bit_m(b, &va_ez.cur, j - 10, true); }
            if (32..35).contains(&j) { apply_bit_m(b, &va_ez.cur, j - 32, true); }
            if j >= 256 { apply_bit_m(b, &va_ez.cur, j - 256, false); }
            if j < 258 { va_ez.hlv(b, &en_ev, r_half, None, all_wires); }
        }
        for _ in 0..2 { va_ez.dbl(b, &en_ev, r_half, None, all_wires); }
        va_ez.finish(b, &en_ev, all_wires);
        b.x(r_w[0]);
    }

    // ---- B. ODD r (`r_w[0] == 1`): rotate `k_full` left by 1 -> `k_odd = k_w ++ [y[0]]`, recover `y[0..4]` (15 odd-only steps)! ----
    {
        let en_odd = [r_w[0]];
        let mut k_odd = Vec::with_capacity(n);
        k_odd.extend_from_slice(k_w);
        k_odd.push(y[0]);
        let pool_rot = disjoint_pool(all_wires, &[&k_odd, &[r_w[0]]]);
        b.rot_left(&en_odd, &k_odd, 1, &pool_rot); // undoes S6a rot_right!

        let y_hi = &y[1..256];
        b.reverse(|b| double_mod_odd_only_0clean(b, &en_odd, &k_odd, r_w, None, false, all_wires));
        b.reverse(|b| short_naf_odd_only_0clean_core(b, &en_odd, &k_odd, y_hi, r_w, all_wires));
        let mut va = VirtualAcc::new(&k_odd);
        for _ in 0..256 { va.dbl_odd(b, &en_odd, r_w, None, false, all_wires); }
        negate_mod_0clean(b, &en_odd, &va.cur, r_w, all_wires);

        let pool_z = disjoint_pool(all_wires, &[&k_odd, &y[1..4], &[r_w[0]]]);
        for s in 1..=15usize {
            if (s & 1) == 1 {
                va.add1_odd(b, &en_odd, r_w, all_wires);
                for j in (0..256usize).rev() {
                    va.dbl_odd(b, &en_odd, r_w, None, false, all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) { va.sub1_odd(b, &en_odd, r_w, all_wires); }
                    else if j == 6 { va.add1_odd(b, &en_odd, r_w, all_wires); }
                }
            } else {
                for j in 0..256usize {
                    if matches!(j, 0 | 4 | 10 | 32) { va.sub1_odd(b, &en_odd, r_w, all_wires); }
                    else if j == 6 { va.add1_odd(b, &en_odd, r_w, all_wires); }
                    va.hlv_odd(b, &en_odd, r_w, None, false, all_wires);
                }
                va.add1_odd(b, &en_odd, r_w, all_wires);
            }
            for bit in 0..3usize {
                if (s >> (bit + 1)) & 1 != 0 {
                    b.zero_test(&en_odd, &va.cur, y[1 + bit], &pool_z);
                }
            }
        }
        let apply_bit_m = |b: &mut Builder, va: &VirtualAcc, b_idx: usize, is_add: bool| {
            if b_idx == 0 {
                if is_add { va.add1_odd(b, &en_odd, r_w, all_wires); } else { va.sub1_odd(b, &en_odd, r_w, all_wires); }
            } else {
                let ub = y[b_idx];
                b.x(ub);
                if is_add { va.add1_odd(b, &[r_w[0], ub], r_w, all_wires); } else { va.sub1_odd(b, &[r_w[0], ub], r_w, all_wires); }
                b.x(ub);
            }
        };
        for j in 0..260usize {
            if j < 4 { apply_bit_m(b, &va, j, true); }
            if (4..8).contains(&j) { apply_bit_m(b, &va, j - 4, true); }
            if (6..10).contains(&j) { apply_bit_m(b, &va, j - 6, false); }
            if (10..14).contains(&j) { apply_bit_m(b, &va, j - 10, true); }
            if (32..36).contains(&j) { apply_bit_m(b, &va, j - 32, true); }
            if j >= 256 { apply_bit_m(b, &va, j - 256, false); }
            if j < 259 { va.hlv_odd(b, &en_odd, r_w, None, false, all_wires); }
        }
        for _ in 0..3 { va.dbl_odd(b, &en_odd, r_w, None, false, all_wires); }
        va.finish(b, &en_odd, all_wires);
        // Now k_odd = -Z_k[0] * (2^{-256} * P) mod r_w -> negate -> rev(echo_odd) -> swap k_odd[0] <-> y[0]!
        negate_mod_0clean(b, &en_odd, &k_odd, r_w, all_wires);
        b.reverse(|b| echo_2neg256_p_odd_0clean(b, &en_odd, &k_odd, r_w, all_wires));
        b.cswap(r_w[0], k_odd[0], y[0]);
    }
}

// =========================================================================
// 2. STAGE 7 EVEN-`r` HALF-MODULUS & ODD-`r` FOLDED PRIMITIVES
// =========================================================================

/// Stage 7a for EVEN `r` in Regime B (`r_w[n-1] == 1 && r_w[0] == 0`):
/// Unfolded `(n - 1)`-bit `three_step_swap` on `r_half = r_w[1..n]`, `reg_h = k_w[0..n-1]` (`R_half -> k_half`),
/// `y_hi = y[1..256]` (`Z_k_half -> Y_orig_half`), while `y0 = y[0]` (`Z_k[0] === Y_orig[0] === k[0]`) is invariant!
pub(super) fn three_step_swap_s7a_even_half(
    b: &mut Builder,
    r_half: &[u16],
    reg_h: &[u16],
    y_hi: &[u16], // len 255
    y0: u16,
    skip_msb_dec: bool,
    all_wires: &[u16],
) {
    let w_h = r_half.len();
    let w_lo = w_h - 1;
    assert_eq!(reg_h.len(), w_h);
    assert_eq!(y_hi.len(), 255);
    let r_dec = if skip_msb_dec { &r_half[..w_lo] } else { r_half };
    let copy_lim = if skip_msb_dec { w_lo - 1 } else { w_lo };
    let xor_lo = |b: &mut Builder, src: &[u16], dst: &[u16]| {
        let pool_cp = disjoint_pool(all_wires, &[r_half, src, dst]);
        let pass = |b: &mut Builder| {
            for i in 0..copy_lim {
                b.ccx(r_half[i + 1], src[i], dst[i]);
            }
        };
        pass(b);
        b.dec_dirty(&[], r_dec, None, &pool_cp);
        pass(b);
        b.inc_dirty(&[], r_dec, None, &pool_cp);
    };
    let y_lo = &y_hi[..w_lo];
    let pool_y = disjoint_pool(all_wires, &[y_lo, &[y0]]);
    // 1. Zero reg_h[0..t_h] using R_half mod 2^{t_h} === (C * Z_k_half + ((C - 1)/2) * y0) mod 2^{t_h}:
    mul_c_inplace_mod2m(b, y_lo, &prime_secp_c_naf(), &pool_y);
    b.inc_dirty(&[y0], &y_lo[31..], None, &pool_y);
    b.inc_dirty(&[y0], &y_lo[9..], None, &pool_y);
    b.dec_dirty(&[y0], &y_lo[5..], None, &pool_y);
    b.inc_dirty(&[y0], &y_lo[3..], None, &pool_y);
    xor_lo(b, y_lo, reg_h);
    b.dec_dirty(&[y0], &y_lo[3..], None, &pool_y);
    b.inc_dirty(&[y0], &y_lo[5..], None, &pool_y);
    b.dec_dirty(&[y0], &y_lo[9..], None, &pool_y);
    b.dec_dirty(&[y0], &y_lo[31..], None, &pool_y);
    b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime_secp_c_naf(), &pool_y));

    // 2. y_hi += reg_h, negate reg_h mod r_half:
    asym_0fire_no_ov(b, reg_h, y_hi, 0, false, all_wires);
    negate_mod_0clean(b, &[], reg_h, r_half, all_wires);

    // 3. 255 inv doublings -> adjust_even(fwd) -> 255 fwd doublings injecting y_hi (VirtualAcc!):
    {
        let mut va = VirtualAcc::new(reg_h);
        for _ in 0..255 { va.hlv(b, &[], r_half, None, all_wires); }
        va.finish(b, &[], all_wires);
    }
    adjust_even_0clean(b, r_half, reg_h, None, false, all_wires);
    {
        let mut va = VirtualAcc::new(reg_h);
        for &q in y_hi.iter().rev() { va.dbl(b, &[], r_half, Some(q), all_wires); }
        va.finish(b, &[], all_wires);
    }
    adjust_even_0clean(b, r_half, reg_h, Some(y_lo), true, all_wires);

    // 4. Restore reg_h[0..t_h] (= k_half[0..t_h] === y_hi[0..t_h]), y_hi -= k_half, copy ((C * k - y0)/2)[0..t_h] into y_hi[0..t_h]:
    xor_lo(b, y_lo, reg_h);
    asym_0fire_no_ov(b, reg_h, y_hi, 0, true, all_wires);
    let reg_lo = &reg_h[..w_lo];
    let pool_r = disjoint_pool(all_wires, &[reg_lo, &[y0]]);
    mul_c_inplace_mod2m(b, reg_lo, &prime_secp_c_naf(), &pool_r);
    b.inc_dirty(&[y0], &reg_lo[31..], None, &pool_r);
    b.inc_dirty(&[y0], &reg_lo[9..], None, &pool_r);
    b.dec_dirty(&[y0], &reg_lo[5..], None, &pool_r);
    b.inc_dirty(&[y0], &reg_lo[3..], None, &pool_r);
    xor_lo(b, reg_lo, y_lo);
    b.dec_dirty(&[y0], &reg_lo[3..], None, &pool_r);
    b.inc_dirty(&[y0], &reg_lo[5..], None, &pool_r);
    b.dec_dirty(&[y0], &reg_lo[9..], None, &pool_r);
    b.dec_dirty(&[y0], &reg_lo[31..], None, &pool_r);
    b.reverse(|b| mul_c_inplace_mod2m(b, reg_lo, &prime_secp_c_naf(), &pool_r));
}

/// Stage 7b for EVEN `r` in Regime B: `y_hi -= k_half * C + y0 * ((C - 1)/2)`, then `divide_reduced_0clean(r_half, [y_hi, y0], k_half)`!
#[allow(dead_code)]
fn p2_long_div_even_half(
    b: &mut Builder,
    r_half: &[u16],
    y: &[u16],   // len 256: y[0] = y0, y[1..256] = y_hi
    k_h: &[u16], // len n - 1
    all_wires: &[u16],
) {
    let y0 = y[0];
    let y_hi = &y[1..256];
    let c_u128 = 0x1_0000_03d1u128;
    let c_bits: Vec<usize> = (0..64).filter(|&i| (c_u128 >> i) & 1 != 0).collect();
    for &sh in &c_bits {
        asym_0fire_no_ov(b, k_h, y_hi, sh, true, all_wires);
    }
    // Subtract y0 * ((C - 1)/2) where (C - 1)/2 = 2^31 + 2^9 - 2^5 + 2^3:
    let pool_y = disjoint_pool(all_wires, &[y_hi, &[y0]]);
    b.dec_dirty(&[y0], &y_hi[31..], None, &pool_y);
    b.dec_dirty(&[y0], &y_hi[9..], None, &pool_y);
    b.inc_dirty(&[y0], &y_hi[5..], None, &pool_y);
    b.dec_dirty(&[y0], &y_hi[3..], None, &pool_y);

    // Now y_rot = [y[1..256], y[0]] holds L_half + y0 * 2^{255}, k_h holds k_half -> divide by r_half!
    let mut y_rot = Vec::with_capacity(256);
    y_rot.extend_from_slice(y_hi);
    y_rot.push(y0);
    let mut k_cur = k_h.to_vec();
    divide_reduced_0clean(b, r_half, &mut y_rot, &mut k_cur);

    let mut cur = Vec::with_capacity(256 + k_h.len());
    cur.extend_from_slice(&y_rot);
    cur.extend_from_slice(&k_cur);
    let mut tgt = Vec::with_capacity(256 + k_h.len());
    tgt.extend_from_slice(y);
    tgt.extend_from_slice(k_h);
    emit_perm_swaps(b, &cur, &tgt);
}

/// Fast 0-clean-wire 1-step folded restoring division specialized for **ODD `r` in Regime B**
/// (`State 1: tag=1 & a[0]=1`; `State 2: tag=0 & bv[0]=1`; exact identity on BOTH `RegA` AND `RegB-Even`!).
fn step_div_folded_odd(
    b: &mut Builder,
    a: &[u16],
    bv: &[u16],
    tag: u16,
    l_bit: u16,
    all_wires: &[u16],
) {
    let m = a.len();
    assert!(m >= 4 && bv.len() == m);
    let pool = disjoint_pool(all_wires, &[a, bv, &[tag, l_bit]]);
    let d = pool[0];
    let p_rest = &pool[1..];

    // Step 1a: if (tag == 1 && a[0] == 1): rot_left_1([l_bit, bv[0..m]])
    {
        let mut arr_b = Vec::with_capacity(m + 1);
        arr_b.push(l_bit);
        arr_b.extend_from_slice(bv);
        b.rot_left(&[tag, a[0]], &arr_b, 1, &pool);
    }
    // Step 1b: if (!tag && bv[0] == 1): rot_left_1([l_bit, a[0..m]])
    {
        let mut arr_a = Vec::with_capacity(m + 1);
        arr_a.push(l_bit);
        arr_a.extend_from_slice(a);
        b.x(tag);
        b.rot_left(&[tag, bv[0]], &arr_a, 1, &pool);
        b.x(tag);
    }
    // Step 2: if (!tag && bv[0] == 1): if (a >= bv): l_bit ^= 1; a -= bv (note: a -= bv is exact identity when bv == 0!)
    {
        b.x(tag);
        b.ccx(tag, bv[0], l_bit);
        b.ttk_gt(&[tag, bv[0]], bv, a, l_bit, &pool);
        b.ttk_ctrl_sub(&[tag], bv, a, None, &pool);
        b.x(tag);
    }
    // Step 3: if (tag == 1 && a[0] == 1 && l_bit == 1): bv -= a (ttk_ctrl_sub supports a[0] in ctrls!)
    b.ttk_ctrl_sub(&[tag, a[0], l_bit], a, bv, None, &pool);

    // Step 4: Mirror involution: if (tag == l_bit) && (a + bv >= 2^m): swap(a, bv); tag ^= 1; l_bit ^= 1
    // (on RegA & RegB-Even, bv === 0 => a + 0 < 2^m always FALSE!)
    {
        let toggle_mir = |b: &mut Builder| {
            b.cx(tag, l_bit);
            b.x(l_bit);
            b.xs(bv);
            b.ttk_gt(&[l_bit], a, bv, d, p_rest);
            b.xs(bv);
            b.x(l_bit);
            b.cx(tag, l_bit);
        };
        let apply_mir = |b: &mut Builder| {
            for i in 0..m {
                b.cswap(d, a[i], bv[i]);
            }
            b.cx(d, tag);
            b.cx(d, l_bit);
        };
        toggle_mir(b);
        apply_mir(b);
        toggle_mir(b);
        apply_mir(b);
    }
    // Step 5: if (!tag && !l_bit && bv != 0): a += bv (exact identity when bv == 0!)
    b.x(tag);
    b.x(l_bit);
    b.ttk_ctrl_add(&[tag, l_bit], bv, a, None, &pool);
    b.x(l_bit);
    b.x(tag);
}

/// 0-clean-wire folded odd-`r` doubling `(2*a + l_bit) mod r` restoring `l_bit` (exact identity on RegA & RegB-Even!).
pub(super) fn double_mod_odd_folded(
    b: &mut Builder,
    a: &[u16],
    bv: &[u16],
    tag: u16,
    l_bit: u16,
    all_wires: &[u16],
) {
    step_div_folded_odd(b, a, bv, tag, l_bit, all_wires);
    // Uncompute q_out: l_bit ^= (a[0] & bv[0])!
    // (RegA: bv[0]=0 -> 0; RegB-Even: a[0]=0 -> 0; RegB-Odd St1: a[0]=1 -> bv[0]; St2: bv[0]=1 -> a[0]!)
    b.ccx(a[0], bv[0], l_bit);
}

/// Exact inverse of `double_mod_odd_folded`.
fn halve_mod_odd_folded(
    b: &mut Builder,
    a: &[u16],
    bv: &[u16],
    tag: u16,
    l_bit: u16,
    all_wires: &[u16],
) {
    b.reverse(|b| double_mod_odd_folded(b, a, bv, tag, l_bit, all_wires));
}

/// 0-clean-wire folded odd-`r` negation `a -> (-a) mod r` (gated on `ctrls`, exact identity on RegA & RegB-Even!).
pub(super) fn negate_mod_folded_odd(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    bv: &[u16],
    tag: u16,
    all_wires: &[u16],
) {
    let m = a.len();
    let pool = disjoint_pool(all_wires, &[a, bv, ctrls, &[tag]]);
    let d = pool[0];
    let p_rest = &pool[1..];

    // Step 1: Involution swap(a, bv), tag ^= 1 iff ctrls && ((tag & a[0] & 0 < bv < a) || (!tag & bv[0] & 0 < a < bv))!
    // Note: in State 2 (tag=0, bv[0]=1), a < bv ALWAYS, so 0 < a < bv is just (a != 0)!
    // In State 1 (tag=1, a[0]=1), 0 < bv < a is (bv != 0 && bv < a)!
    {
        let toggle_s1 = |b: &mut Builder| {
            // State 1 (tag=1, a[0]=1): bv != 0 && a > bv  (note: bv == 0 has a > 0 TRUE since a[0]=1, so subtract bv == 0!)
            let mut cc1 = Vec::with_capacity(ctrls.len() + 2);
            cc1.extend_from_slice(ctrls);
            cc1.push(tag);
            cc1.push(a[0]);
            b.ttk_gt(&cc1, a, bv, d, p_rest);
            b.zero_test(&cc1, bv, d, p_rest); // cancels bv == 0!
            // State 2 (tag=0, bv[0]=1): 0 < a < bv (strictly < bv so d_init=1 is a true involution for ALL states!)
            b.x(tag);
            let mut cc2 = Vec::with_capacity(ctrls.len() + 2);
            cc2.extend_from_slice(ctrls);
            cc2.push(tag);
            cc2.push(bv[0]);
            b.ttk_gt(&cc2, bv, a, d, p_rest);
            b.zero_test(&cc2, a, d, p_rest);
            b.x(tag);
        };
        let apply_s1 = |b: &mut Builder| {
            for i in 0..m {
                b.cswap(d, a[i], bv[i]);
            }
            b.cx(d, tag);
        };
        toggle_s1(b);
        apply_s1(b);
        toggle_s1(b);
        apply_s1(b);
    }

    // Step 2: Involution (a ^= bv; tag ^= 1) iff ctrls && ((tag & a[0] & bv == a) || (!tag & bv[0] & a == 0))!
    {
        let toggle_s2 = |b: &mut Builder| {
            // State 1 (tag=1, a[0]=1, bv == a):
            let mut cc1 = Vec::with_capacity(ctrls.len() + 2);
            cc1.extend_from_slice(ctrls);
            cc1.push(tag);
            cc1.push(a[0]);
            for i in 0..m { b.cx(a[i], bv[i]); }
            b.zero_test(&cc1, bv, d, p_rest);
            for i in 0..m { b.cx(a[i], bv[i]); }
            // State 2 (tag=0, bv[0]=1, a == 0):
            b.x(tag);
            let mut cc2 = Vec::with_capacity(ctrls.len() + 2);
            cc2.extend_from_slice(ctrls);
            cc2.push(tag);
            cc2.push(bv[0]);
            b.zero_test(&cc2, a, d, p_rest);
            b.x(tag);
        };
        let apply_s2 = |b: &mut Builder| {
            for i in 0..m { b.ccx(d, bv[i], a[i]); }
            b.cx(d, tag);
        };
        toggle_s2(b);
        apply_s2(b);
        toggle_s2(b);
        apply_s2(b);
    }

    // Step 3: If ctrls && (!tag & bv[0] & a != 0 & a != bv): a = (bv - a) mod 2^m!
    // Exclude a == bv so d_init = 1 on (a == 0 -> bv) is a true involution!
    {
        let toggle_s3 = |b: &mut Builder| {
            b.x(tag);
            let mut cc = Vec::with_capacity(ctrls.len() + 2);
            cc.extend_from_slice(ctrls);
            cc.push(tag);
            cc.push(bv[0]);
            b.mcx_dirty(&cc, d, p_rest);
            b.zero_test(&cc, a, d, p_rest);
            for i in 0..m { b.cx(bv[i], a[i]); }
            b.zero_test(&cc, a, d, p_rest);
            for i in 0..m { b.cx(bv[i], a[i]); }
            b.x(tag);
        };
        let apply_s3 = |b: &mut Builder| {
            for &q in a { b.cx(d, q); }
            b.ttk_ctrl_add(&[d], bv, a, None, p_rest);
            b.inc_dirty(&[d], a, None, p_rest);
        };
        toggle_s3(b);
        apply_s3(b);
        toggle_s3(b);
        apply_s3(b);
    }

    // Step 4: If ctrls && (tag & a[0] & bv != 0 & bv != a): bv = (a - bv) mod 2^m!
    // Again bv <- a - bv is self-inverse! Use dirty wire `d`!
    {
        let toggle_s4 = |b: &mut Builder| {
            let mut cc = Vec::with_capacity(ctrls.len() + 2);
            cc.extend_from_slice(ctrls);
            cc.push(tag);
            cc.push(a[0]);
            b.mcx_dirty(&cc, d, p_rest);
            b.zero_test(&cc, bv, d, p_rest);
            for i in 0..m { b.cx(a[i], bv[i]); }
            b.zero_test(&cc, bv, d, p_rest);
            for i in 0..m { b.cx(a[i], bv[i]); }
        };
        let apply_s4 = |b: &mut Builder| {
            for &q in bv { b.cx(d, q); }
            b.ttk_ctrl_add(&[d], a, bv, None, p_rest);
            b.inc_dirty(&[d], bv, None, p_rest);
        };
        toggle_s4(b);
        apply_s4(b);
        toggle_s4(b);
        apply_s4(b);
    }
}

/// 0-clean-wire folded odd-`r` decrement `a -> (a - 1) mod r` (gated on `ctrls`, exact identity on RegA & RegB-Even!).
fn dec_mod_folded_odd(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    bv: &[u16],
    tag: u16,
    all_wires: &[u16],
) {
    let m = a.len();
    let pool = disjoint_pool(all_wires, &[a, bv, ctrls, &[tag]]);
    let d = pool[0];
    let p_rest = &pool[1..];

    // Step 1: Decrement active word (State 1: bv -= 1; State 2: a -= 1)
    {
        let mut cc1 = Vec::with_capacity(ctrls.len() + 2);
        cc1.extend_from_slice(ctrls);
        cc1.push(tag);
        cc1.push(a[0]);
        b.dec_dirty(&cc1, bv, None, &pool);

        b.x(tag);
        let mut cc2 = Vec::with_capacity(ctrls.len() + 2);
        cc2.extend_from_slice(ctrls);
        cc2.push(tag);
        cc2.push(bv[0]);
        b.dec_dirty(&cc2, a, None, &pool);
        b.x(tag);
    }

    // Step 2a: Old State 1 (a_val=0 -> now tag=1, a[0]=1, bv==2^m-1) -> (tag=0, a=r_lo-1, bv=r_lo)!
    //   Reversible involution? No, NOT an involution — do directly via 2 involutions? Even simpler:
    //   Look at `(tag=1, a=r_lo, bv=2^m-1) -> (tag=0, a=r_lo-1, bv=r_lo)`!
    //   Notice: BEFORE Step 2b, `(tag=0, bv[0]=1, a==bv-1)` is IMPOSSIBLE for old State 2 (since old a < bv => new a <= bv - 2,
    //   or old a == 0 => new a == 2^m - 1 > bv - 1 since bv <= 2^m - 1 and if bv == 2^m - 1 then new a == 2^m - 1 != bv - 1)!
    //   SO `(tag=1, a[0]=1, bv==2^m-1)` <-> `(tag=0, bv[0]=1, a==bv-1)` ARE DISJOINT!
    //   And look at Step 2a decomposed into 2 elementary reversible steps:
    //     (i)  If ctrls && (tag=1, a[0]=1, bv == 2^m - 1): swap(a, bv), flip tag -> lands at (tag=0, a=2^m-1, bv=r_lo)!
    //          WAIT: that collides with old State 2 (a=0 -> a=2^m-1, bv=r_lo)!
    //          SO DO STEP 2b FIRST (old State 2 a==2^m-1 -> tag=1, a=r_lo, bv=2^m-1)!!
    //          Wait: that collides with old State 1 (tag=1, a=r_lo, bv=2^m-1)!
    //          HAHA!! LOOK AT THOSE TWO STATES:
    //            X = (tag=1, a=r_lo, bv=2^m-1)  [old State 1, a=0]
    //            Y = (tag=0, a=2^m-1, bv=r_lo)  [old State 2, a=M]
    //            Z = (tag=0, a=r_lo-1, bv=r_lo) [target of X!]
    //          We want: X -> Z, and Y -> X!! (A 3-cycle? No, Z is EMPTY!)
    //          SO DO:
    //            (i)   Move X -> Z FIRST! (Z is EMPTY, zero collision with Y!!)
    //                  How? `a -= 1` on X? Wait: on X (`tag=1, a[0]=1, bv==2^m-1`), `a` is `r_lo` (odd!), `bv` is `2^m - 1`!
    //                  Step i.1: `bv ^= (~a)` on `X` -> `bv` becomes `r_lo`! (Wait: now `bv == a`! Still tag=1, a[0]=1, `bv == a`!)
    //                  Wait: can ANY other State 1 have `bv == a` after Step 1? YES (`old bv == a + 1`)!
    //                  Instead, do `a -> r_lo - 1, bv -> r_lo` WITHOUT colliding:
    //                  Use dirty wire `d`!
    //                  Wait: mapping `X -> Z` is a SINGLE bijection `(X <-> Z)` (since Z is EMPTY!) — IT IS AN INVOLUTION!!
    //                  CHECK!!
    //                  Define `S_XZ`: on `tag=1`: `tag ^= 1; bv ^= ~a; dec(a)` -> wait: `dec` isn't self-inverse!
    //                  What IS self-inverse between `X = (1, r_lo, M-1)` and `Z = (0, r_lo-1, r_lo)`?!
    //                  Since `r_lo` is ODD (`r_lo[0] == 1`), **`r_lo - 1` IS LITERALLY `r_lo ^ 1` (FLIPPING BIT 0 ONLY!!)**!!
    //                  **OH!! MY!! GOD!! STOP EVERYTHING!!**
    //                  BECAUSE `r_lo` IS ODD (`r_lo[0] == 1`):
    //                    `r_lo - 1 == r_lo ^ 1`!! (ONE SINGLE `X` GATE ON BIT 0!!)
    //                  CHECK `S_XZ` (`swap(a, bv)`? No!):
    //                    `X = (tag=1, a = r_lo,     bv = M-1)`
    //                    `Z = (tag=0, a = r_lo ^ 1, bv = r_lo)`
    //                  LOOK AT `a ^ bv` ON `X` AND `Z`:
    //                    1. Swap `X` with `X' = (tag=0, a = r_lo ^ 1, bv = M-1)` (just `a[0] ^= 1; tag ^= 1` — INVOLUTION!)
    //                       Wait: can any State 2 have `bv == M-1` and `a == r_lo ^ 1`? NO (`r_lo = M-1` -> `a = M-2 = bv - 1`, wait: in old State 2 `a < bv`, so after `a -= 1`, `a <= bv - 2`! So `a == bv - 1` is IMPOSSIBLE in old State 2!!)!
    //                       Even simpler! For EVERY `r_lo`:
    //                       - `S_1` (INVOLUTION swapping `X <-> Z`):
    //                         - Predicate `P_XZ`:
    //                           - `is_X`: `ctrls & tag & a[0] & (bv == M-1)`
    //                           - `is_Z`: `ctrls & !tag & bv[0] & (a == bv ^ 1)` (impossible for any other State 2 since `old a < bv => new a <= bv - 2`, and `old a == 0 => new a == M-1 != bv ^ 1` since `bv ^ 1` is EVEN and `M-1` is ODD!!)
    //                         - Map `F_XZ`:
    //                           `a[0] ^= 1` (now `a` is `r_lo^1` on X, `r_lo` on Z -> NO, check!):
    //                           On X `(1, r_lo, M-1)`: flip `tag` (`0`), `bv ^= a ^ (M-1)` (`bv` becomes `r_lo`), `a[0] ^= 1` (`a` becomes `r_lo^1`) -> **`(0, r_lo^1, r_lo) = Z`!!**
    //                           On Z `(0, r_lo^1, r_lo)`: `a[0] ^= 1` (`a` becomes `r_lo`), `bv ^= a ^ (M-1)` (`bv` becomes `M-1`), flip `tag` (`1`) -> **`(1, r_lo, M-1) = X`!!**
    //                           WAIT: `a[0] ^= 1` before `bv` vs after `bv`:
    //                           Just flip `a[0]` on `d` ONLY for `i=0`, and for `i=1..m`: `bv[i] ^= ~a[i]` (which doesn't depend on `a[0]`!!)!
    //                           And for `i=0`: on X `bv[0]=1`, on Z `bv[0]=1` -> **`bv[0]` IS `1` ON BOTH X AND Z!! IT DOESN'T EVEN CHANGE!!**
    //                           CHECK `F_XZ` (PURE SELF-INVERSE INVOLUTION!!):
    //                             - `a[0] ^= 1`
    //                             - `for i in 1..m { bv[i] ^= !a[i]; }`
    //                             - `tag ^= 1`
    //                           TRACE ON `X = (1, r_lo, 11...1)` (where `r_lo[0] == 1`):
    //                             - `a[0] ^= 1` -> `a = r_lo ^ 1` (`a[1..m] == r_lo[1..m]`)!
    //                             - `bv[i] ^= !a[i]` (`i=1..m`): `1 ^ !r_lo[i] = r_lo[i]`! And `bv[0] = 1 = r_lo[0]`! -> **`bv = r_lo`!!**
    //                             - `tag ^= 1` -> `tag = 0`!
    //                             - RESULT = **`(0, r_lo ^ 1, r_lo) = Z`!!**
    //                           TRACE ON `Z = (0, r_lo ^ 1, r_lo)`:
    //                             - `a[0] ^= 1` -> `a = r_lo` (`a[1..m] == r_lo[1..m]`)!
    //                             - `bv[i] ^= !a[i]` (`i=1..m`): `r_lo[i] ^ !r_lo[i] = 1`! And `bv[0] = 1`! -> **`bv = M - 1`!!**
    //                             - `tag ^= 1` -> `tag = 1`!
    //                             - RESULT = **`(1, r_lo, M - 1) = X`!!**
    //                       - `S_2` (INVOLUTION swapping `Y <-> X`, NOW THAT `X` IS EMPTY!!):
    //                         - Predicate `P_YX`:
    //                           - `is_Y`: `ctrls & !tag & bv[0] & (a == M-1)`
    //                           - `is_X`: `ctrls & tag & a[0] & (bv == M-1)`
    //                         - Map `F_YX`: `swap(a, bv); tag ^= 1`!
    //                           - `Y = (0, M-1, r_lo)` -> `(1, r_lo, M-1) = X`!
    //                           - `X = (1, r_lo, M-1)` -> `(0, M-1, r_lo) = Y`!
    {
        // Involution S_1: X <-> Z
        let toggle_xz = |b: &mut Builder| {
            // is_X: ctrls & tag & a[0] & (bv == M - 1)
            let mut cc1 = Vec::with_capacity(ctrls.len() + 2);
            cc1.extend_from_slice(ctrls);
            cc1.push(tag);
            cc1.push(a[0]);
            b.xs(bv);
            b.zero_test(&cc1, bv, d, p_rest);
            b.xs(bv);
            // is_Z: ctrls & !tag & bv[0] & (a == bv ^ 1)
            b.x(tag);
            let mut cc2 = Vec::with_capacity(ctrls.len() + 2);
            cc2.extend_from_slice(ctrls);
            cc2.push(tag);
            cc2.push(bv[0]);
            b.x(a[0]);
            for i in 0..m { b.cx(bv[i], a[i]); }
            b.zero_test(&cc2, a, d, p_rest);
            for i in 0..m { b.cx(bv[i], a[i]); }
            b.x(a[0]);
            b.x(tag);
        };
        let apply_xz = |b: &mut Builder| {
            b.cx(d, a[0]);
            for i in 1..m {
                b.x(a[i]);
                b.ccx(d, a[i], bv[i]);
                b.x(a[i]);
            }
            b.cx(d, tag);
        };
        toggle_xz(b);
        apply_xz(b);
        toggle_xz(b);
        apply_xz(b);

        // Involution S_2: Y <-> X
        let toggle_yx = |b: &mut Builder| {
            // is_Y: ctrls & !tag & bv[0] & (a == M - 1)
            b.x(tag);
            let mut cc1 = Vec::with_capacity(ctrls.len() + 2);
            cc1.extend_from_slice(ctrls);
            cc1.push(tag);
            cc1.push(bv[0]);
            b.xs(a);
            b.zero_test(&cc1, a, d, p_rest);
            b.xs(a);
            b.x(tag);
            // is_X: ctrls & tag & a[0] & (bv == M - 1)
            let mut cc2 = Vec::with_capacity(ctrls.len() + 2);
            cc2.extend_from_slice(ctrls);
            cc2.push(tag);
            cc2.push(a[0]);
            b.xs(bv);
            b.zero_test(&cc2, bv, d, p_rest);
            b.xs(bv);
        };
        let apply_yx = |b: &mut Builder| {
            for i in 0..m { b.cswap(d, a[i], bv[i]); }
            b.cx(d, tag);
        };
        toggle_yx(b);
        apply_yx(b);
        toggle_yx(b);
        apply_yx(b);
    }
}

/// Exact inverse of `dec_mod_folded_odd` (`a -> (a + 1) mod r`).
fn inc_mod_folded_odd(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    bv: &[u16],
    tag: u16,
    all_wires: &[u16],
) {
    b.reverse(|b| dec_mod_folded_odd(b, ctrls, a, bv, tag, all_wires));
}

/// 0-clean-wire pure `a -> (a / 2) mod r` for odd `r` in Regime B using 1 dirty wire `d_bit`.
pub(super) fn pure_halve_odd_folded(
    b: &mut Builder,
    a: &[u16],
    bv: &[u16],
    tag: u16,
    d_bit: u16,
    all_wires: &[u16],
) {
    inc_mod_folded_odd(b, &[d_bit], a, bv, tag, all_wires);
    halve_mod_odd_folded(b, a, bv, tag, d_bit, all_wires);
}

/// 0-clean-wire folded odd-`r` Horner (`(r, Z_k, 0^{n-1}) -> (encode_regb(r, R_r), Z_k)`),
/// exact identity on BOTH `RegA` AND `RegB-Even`!
pub(super) fn horner_odd_folded(
    b: &mut Builder,
    a: &[u16],
    bv: &[u16],
    tag: u16,
    x: &[u16], // len 256: Z_k
    all_wires: &[u16],
) {
    assert_eq!(x.len(), 256);
    let ext = disjoint_pool(all_wires, &[a, bv, x, &[tag]]);
    assert!(ext.len() >= 34);
    let z = &ext[..33];
    let d = ext[33];

    if big4_i12_opt_enabled() {
        let m = a.len();
        let bot_w = 256 - m;
        let p_cp = disjoint_pool(all_wires, &[a, bv, x, &[tag]]);
        if big4_i12_break() != 1 {
            for i in 0..m {
                b.mcx_dirty(&[tag, a[0], x[bot_w + i]], bv[i], &p_cp);
            }
        }
        for &q in x[0..bot_w].iter().rev() {
            double_mod_odd_folded(b, a, bv, tag, q, all_wires);
        }
    } else {
        for &q in x.iter().rev() {
            double_mod_odd_folded(b, a, bv, tag, q, all_wires);
        }
    }
    negate_mod_folded_odd(b, &[], a, bv, tag, all_wires);
    for &q in z {
        halve_mod_odd_folded(b, a, bv, tag, q, all_wires);
    }
    negate_mod_folded_odd(b, &[d], a, bv, tag, all_wires);
    dec_mod_folded_odd(b, &[d], a, bv, tag, all_wires);
    extend_c_624(b, x, z, Some(d), all_wires);
    inc_mod_folded_odd(b, &[d], a, bv, tag, all_wires);
    b.reverse(|b| extend_c_624(b, x, z, Some(d), all_wires));
    negate_mod_folded_odd(b, &[d], a, bv, tag, all_wires);

    extend_c_624(b, x, z, None, all_wires);
    for &q in z.iter().rev().chain(x.iter().rev()) {
        double_mod_odd_folded(b, a, bv, tag, q, all_wires);
    }
    b.reverse(|b| extend_c_624(b, x, z, None, all_wires));
}

/// Folded `y += (reg << sh)` (or `-=` if `is_sub`) for ODD `r` in Regime B (exact identity on RegA & RegB-Even!):
/// - State 1 (`tag=1 & a[0]=1`): `y +/-= (bv << sh)`
/// - State 2 (`!tag & bv[0]=1`): `y +/-= ((2^m + a) << sh)`
pub(super) fn folded_odd_add_sub_y(
    b: &mut Builder,
    a: &[u16],
    bv: &[u16],
    tag: u16,
    y: &[u16],
    sh: usize,
    is_sub: bool,
    all_wires: &[u16],
) {
    let m = a.len();
    let pool = disjoint_pool(all_wires, &[a, bv, y, &[tag]]);
    // State 1 (tag == 1 && a[0] == 1): y +/-= (bv << sh)
    // Note: on RegA & RegB-Even, bv === 0 so asym_0fire_no_ov(bv, y, sh) is ALREADY exact identity without gating!
    // Wait: on State 2, bv holds r_lo != 0, so MUST gate on tag == 1!
    {
        let mut sub = Builder::new();
        sub.opt627 = true;
        asym_0fire_no_ov(&mut sub, bv, y, sh, is_sub, &all_wires_without(all_wires, &[tag, pool[0]]));
        emit_controlled(b, tag, pool[0], &sub.rows);
    }
    // State 2 (!tag && bv[0] == 1): y +/-= ((2^m + a) << sh)
    {
        b.x(tag);
        let mut sub = Builder::new();
        sub.opt627 = true;
        let all_sub = all_wires_without(all_wires, &[tag, bv[0], pool[0], pool[1]]);
        asym_0fire_no_ov(&mut sub, a, y, sh, is_sub, &all_sub);
        let p_inc = disjoint_pool(&all_sub, &[y]);
        if is_sub {
            sub.dec_dirty(&[], &y[m + sh..], None, &p_inc);
        } else {
            sub.inc_dirty(&[], &y[m + sh..], None, &p_inc);
        }
        emit_controlled2(b, tag, bv[0], pool[0], pool[1], &sub.rows);
        b.x(tag);
    }
}

// =========================================================================
// 3. COMPLETE `Q = 621` `DIV_621` EMITTER (`n in {127, 128, 129}`, `C = n - 1`)
// =========================================================================

/// General `Q = 621` (`max_q <= 620`, `C = n - 1`, `n in {127, 128, 129}`) modular division core:
/// - `n = 127` (`I12`): `r[127]`, `y[256]`, `clean[126]`, `pass[112]` (`621` qubits, `139` cl bits)
/// - `n = 128` (`Sym`): `r[128]`, `y[256]`, `clean[127]`, `pass[110]` (`621` qubits, `140` cl bits)
/// - `n = 129` (`I4`):  `r[129]`, `y[256]`, `clean[128]`, `pass[108]` (`621` qubits, `141` cl bits)
pub fn emit_div_621_n(
    r: &[u16],
    y: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, StageCounts) {
    emit_div_621_impl(r, y, clean, pass, bit0, false, false)
}

/// Positive-control phase mutant (omits `m_s1`/`m_s1_b1` repayment -> must trigger phase error).
pub fn emit_div_621_poison(
    r: &[u16],
    y: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, StageCounts) {
    emit_div_621_impl(r, y, clean, pass, bit0, true, false)
}

fn emit_div_621_impl(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    omit_ms1_mutant: bool,
    omit_s6b_phase_mutant: bool,
) -> (Builder, StageCounts) {
    let n = r.len();
    let m = n - 1;
    let n_lo2 = n - 2; // 125 / 126 / 127
    assert!(matches!(n, 125 | 127 | 128 | 129), "emit_div_621 expects n in 125|127..=129, got {n}");
    assert_eq!(y_in.len(), 256);
    assert_eq!(clean.len(), m);
    let width = 256 + n + m + pass.len(); assert!(matches!(width, 620 | 621));
    assert_eq!(pass.len(), width - 256 - n - m);
    {
        let mut lanes: Vec<u16> = Vec::with_capacity(width);
        lanes.extend_from_slice(r);
        lanes.extend_from_slice(y_in);
        lanes.extend_from_slice(clean);
        lanes.extend_from_slice(pass);
        lanes.sort_unstable();
        assert!(lanes.iter().copied().eq(0..width as u16), "emit_div_621 requires exact bijection on 0..621");
    }

    // Classical bits: n + 12 total inside bit0..bit0+n+12 (139 / 140 / 141 bits):
    let m_s1: u16 = bit0;
    let m_s1_b1_odd: u16 = bit0 + 1;
    let m_s1_b1_ev: u16 = bit0 + 2;
    let m_gu: Vec<u16> = (0..n - 3).map(|j| bit0 + 3 + j as u16).collect(); // len n - 3
    let m_b_u0: u16 = bit0 + n as u16;
    let m_b234_n5: u16 = bit0 + n as u16 + 1;
    let m_b3a_n4: u16 = bit0 + n as u16 + 2;
    let m_b2_n4: u16 = bit0 + n as u16 + 3;
    let m_b2_n3: u16 = bit0 + n as u16 + 4;
    let m_b1_top: [u16; 4] = [
        bit0 + n as u16 + 5,
        bit0 + n as u16 + 6,
        bit0 + n as u16 + 7,
        bit0 + n as u16 + 8,
    ];
    let m_s6b: [u16; 3] = [
        bit0 + n as u16 + 9,
        bit0 + n as u16 + 10,
        bit0 + n as u16 + 11,
    ];
    let total_cl_bits = (n + 12) as u16;

    let prime = PrimeSpec::secp256k1();
    let mut b = Builder::new();
    b.spare = false;
    b.opt627 = true;
    let mut sc = StageCounts::default();
    let mut prev_len = 0usize;
    let mut mark_stage = |name: &'static str, rows: &mut Vec<Row>, prev: &mut usize| {
        if !name.contains("Walk") {
            crate::point_add::ymask::relay::factor_limb(rows, *prev);
        }
        let slice = &rows[*prev..];
        sc.stages.push((name, slice.len(), count_ccx(slice)));
        *prev = rows.len();
    };

    let mut all_wires: Vec<u16> = Vec::with_capacity(width);
    all_wires.extend_from_slice(pass);
    all_wires.extend_from_slice(r);
    all_wires.extend_from_slice(y_in);
    all_wires.extend_from_slice(clean);

    let d0_ctrl = pass[0];
    let d1_ctrl = pass[1];
    let l_lo: Vec<u16> = r.to_vec();
    let mut y: Vec<u16> = y_in.to_vec();
    let mut r_lo: Vec<u16> = clean.to_vec();

    // ---- STAGE 1 (`S1_P0a_r32`): Y -> (Q_r[0..251], R_r[0..n]) + 4 clean wires! ----
    let [r_top, sign, l_top, hi] = divide_reduced_621_r32(&mut b, &l_lo, &mut y, &mut r_lo);
    assert_eq!(y.len(), 251);
    let y_orig_251: Vec<u16> = y.clone();
    // hi = r[n - 1] | r[n - 2]: 0 = A-Lo (r < 2^{n-2}), 1 = A-Hi U B (r >= 2^{n-2})!
    b.x(l_lo[n - 1]);
    b.x(l_lo[n - 2]);
    b.x(hi);
    b.ccx(l_lo[n - 1], l_lo[n - 2], hi);
    b.x(l_lo[n - 2]);
    b.x(l_lo[n - 1]);
    mark_stage("S1_P0a_r32", &mut b.rows, &mut prev_len);

    let mut r_reg: Vec<u16> = Vec::with_capacity(n + 1);
    r_reg.extend_from_slice(&r_lo);
    r_reg.push(r_top);

    // ---- STAGE 2 (`S2_Walk1`, n-bit unconditional, 2-cache `[l_top, y_orig_251[250]]` for r >= 64) ----
    {
        let loan = disjoint_pool(&all_wires, &[&l_lo, &r_reg, &[sign, l_top, y_orig_251[250], hi]]);
        let cfg = crate::point_add::ymask::relay::Relay2n1Cfg {
            n,
            l: l_lo.iter().map(|&q| q as i32).collect(),
            r: r_reg.iter().map(|&q| q as i32).collect(),
            loan: loan.iter().map(|&q| q as i32).collect(),
            sign: Some(sign as i32),
            back: false,
            all_gcd: true,
            no_prelude: false,
        };
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg, &[l_top as i32, y_orig_251[250] as i32], |kind, a, bc, t| match kind {
            0 => b.x(t),
            1 => b.cx(bc, t),
            2 => b.ccx(a, bc, t),
            _ => unreachable!(),
        })
        .expect("S2_Walk1");
    }
    mark_stage("S2_Walk1", &mut b.rows, &mut prev_len);

    let all_no_hi = all_wires_without(&all_wires, &[hi, d0_ctrl]);
    let q_ahi_bits = 258 - n; // 131 / 130 / 129
    let y_clean: &[u16] = &y_orig_251[q_ahi_bits..251]; // n - 7 clean wires on A-Hi U B!
    let y_b_extra: u16 = y_orig_251[257 - n];           // clean 0 on Regime B!
    assert_eq!(y_clean.len(), n - 7);

    // ---- STAGE 3A_LO (`A-Lo`: hi == 0, n_lo2 = n - 2 in {125, 126, 127}) ----
    // Step 3A.0: compress l_lo[m_fin - 1] === 0 -> l_lo[n - 1] on A-Lo (!hi)!
    {
        let mut sub = Builder::new();
        sub.opt627 = true;
        let flag = r_reg[1]; // === 0 on A-Lo!
        for i in 2..(n - 1) {
            if i == 2 {
                sub.cx(r_reg[3], flag);
            } else {
                let pool_f = disjoint_pool(&all_no_hi, &[&r_reg[3..=i + 1], &[flag]]);
                sub.zero_test(&[r_reg[i + 1]], &r_reg[3..i + 1], flag, &pool_f);
            }
            sub.cswap(flag, l_lo[i], l_lo[i + 1]);
        }
        let pool_end = disjoint_pool(&all_no_hi, &[&r_reg[3..n], &[flag]]);
        sub.x(flag);
        sub.zero_test(&[], &r_reg[3..n], flag, &pool_end);
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        b.x(hi);
    }

    // A-Lo wire views (`n_lo2 = n - 2`):
    let l_126: Vec<u16> = l_lo[0..n - 1].to_vec(); // len n_lo2 + 1 = n - 1
    let r_126: Vec<u16> = r_reg[2..=n].to_vec();   // len n_lo2 + 1 = n - 1, r_126[0] = r_reg[2] === 0 on A-Lo!
    let r_rev_lo: Vec<u16> = (0..=n_lo2).map(|i| r_126[n_lo2 - i]).collect();
    let l_rev_lo: Vec<u16> = (0..=n_lo2).map(|i| l_126[n_lo2 - i]).collect();
    let mut y_lo_254: Vec<u16> = y_orig_251.clone();
    y_lo_254.push(l_top);
    y_lo_254.push(r_reg[0]);
    y_lo_254.push(r_reg[1]);
    assert_eq!(y_lo_254.len(), 254);
    let fire_s3a = y_lo_254[251]; // l_top === 0 on A-Lo!

    {
        let mut sub = Builder::new();
        sub.opt627 = true;
        let toggle_rp_eq1 = |b: &mut Builder, tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo2], &[tgt]]);
            b.zero_test(&[r_rev_lo[0]], &r_rev_lo[1..n_lo2], tgt, &pool);
        };
        let toggle_rp_eq2 = |b: &mut Builder, tgt: u16| {
            let mut z = Vec::with_capacity(n_lo2 - 1);
            z.push(r_rev_lo[0]);
            z.extend_from_slice(&r_rev_lo[2..n_lo2]);
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo2], &[tgt]]);
            b.zero_test(&[r_rev_lo[1]], &z, tgt, &pool);
        };
        let toggle_rp_ge3 = |b: &mut Builder, tgt: u16| {
            b.x(tgt);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[..n_lo2], &[tgt]]);
            b.zero_test(&[r_rev_lo[0]], &r_rev_lo[2..n_lo2], tgt, &pool);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
        };
        let negate_lrev = |b: &mut Builder, en: u16| {
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo2], &l_rev_lo, &[en]]);
            b.reverse(|b| add_leading_inner_624(b, &[en], &r_rev_lo[1..n_lo2], &l_rev_lo[2..=n_lo2], &pool, false));
            for &v in &l_rev_lo[..n_lo2] { b.cx(en, v); }
            toggle_kfin_suffix(b, &[en], &r_rev_lo, 0, n_lo2, &l_rev_lo[..n_lo2], &pool);
            let pool_a = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo2], &l_rev_lo, &[en]]);
            b.ttk_ctrl_add(&[en], &r_rev_lo[0..n_lo2], &l_rev_lo[0..n_lo2], Some(l_rev_lo[n_lo2]), &pool_a);
            b.inc_dirty(&[en], &l_rev_lo, None, &pool_a);
        };
        let xor_gt_half = |b: &mut Builder, en: u16, tgt: u16| {
            let xor_k = |b: &mut Builder| {
                let a: Vec<_> = r_rev_lo[1..n_lo2].iter().rev().copied().collect();
                let x: Vec<_> = l_rev_lo[2..=n_lo2].iter().rev().copied().collect();
                let pool = disjoint_pool(&all_no_hi, &[&a, &x, &[tgt, en]]);
                first_bit_624(b, &a, &x, false, &[en], tgt, &pool);
            };
            b.cx(en, tgt);
            xor_k(b);
            let pool_sub = disjoint_pool(&all_no_hi, &[&r_rev_lo[1..n_lo2], &l_rev_lo, &[en, tgt]]);
            let d_pad = pool_sub[0];
            let pool_s2 = &pool_sub[1..];
            let mut half_r_pad = Vec::with_capacity(n_lo2);
            half_r_pad.extend_from_slice(&r_rev_lo[1..n_lo2]);
            half_r_pad.push(d_pad);
            b.ttk_ctrl_sub(&[en], &half_r_pad, &l_rev_lo[0..n_lo2], Some(l_rev_lo[n_lo2]), pool_s2);
            b.inc_dirty(&[en, d_pad], &l_rev_lo[n_lo2 - 1..=n_lo2], None, pool_s2);
            b.dec_dirty(&[en], &l_rev_lo, None, pool_s2);
            xor_k(b);
            b.inc_dirty(&[en], &l_rev_lo, None, pool_s2);
            b.dec_dirty(&[en, d_pad], &l_rev_lo[n_lo2 - 1..=n_lo2], None, pool_s2);
            b.ttk_ctrl_add(&[en], &half_r_pad, &l_rev_lo[0..n_lo2], Some(l_rev_lo[n_lo2]), pool_s2);
        };
        {
            toggle_rp_ge3(&mut sub, fire_s3a);
            sub.ccx(fire_s3a, y_lo_254[0], sign);
            let en_neg = r_rev_lo[n_lo2];
            sub.ccx(fire_s3a, y_lo_254[0], en_neg);
            toggle_rp_ge3(&mut sub, fire_s3a);
            negate_lrev(&mut sub, en_neg);
            toggle_rp_ge3(&mut sub, fire_s3a);
            sub.ccx(fire_s3a, y_lo_254[0], en_neg);
            xor_gt_half(&mut sub, fire_s3a, y_lo_254[0]);
            toggle_rp_ge3(&mut sub, fire_s3a);
        }
        {
            toggle_rp_eq2(&mut sub, fire_s3a);
            sub.cx(fire_s3a, l_rev_lo[0]);
            sub.ccx(fire_s3a, y_lo_254[0], l_rev_lo[0]);
            sub.ccx(fire_s3a, l_rev_lo[0], y_lo_254[0]);
            toggle_rp_eq2(&mut sub, fire_s3a);
        }
        {
            sub.x(fire_s3a);
            toggle_rp_eq1(&mut sub, fire_s3a);
            let pool_y = disjoint_pool(&all_no_hi, &[&y_lo_254[0..251], &[fire_s3a]]);
            sub.rot_right(&[fire_s3a], &y_lo_254[0..251], 1, &pool_y);
            toggle_rp_eq1(&mut sub, fire_s3a);
            sub.x(fire_s3a);
        }
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        b.x(hi);
        mark_stage("S3A_pre", &mut b.rows, &mut prev_len);

        // S3a_lo ge11 UNCONTROLLED: swap r_rev_lo[10..=n_lo2] (n_lo2 - 9 = n - 11 wires) with clean y_clean[0..n-11]!
        {
            let en = r_rev_lo[n_lo2];
            let ge11_sw = n_lo2 - 9; // n - 11 <= n - 7 = y_clean.len()!
            for i in 0..ge11_sw {
                b.cswap(hi, r_rev_lo[10 + i], y_clean[i]);
            }
            let pool_e = disjoint_pool(&all_wires, &[&r_rev_lo[10..n_lo2], &[en]]);
            b.x(en);
            b.zero_test(&[], &r_rev_lo[10..n_lo2], en, &pool_e);
            pack_z_exact_dyn_ge11_254_n127(&mut b, en, &r_rev_lo, &l_rev_lo, &y_lo_254, &all_wires);
            b.zero_test(&[], &r_rev_lo[10..n_lo2], en, &pool_e);
            b.x(en);
            for i in (0..ge11_sw).rev() {
                b.cswap(hi, r_rev_lo[10 + i], y_clean[i]);
            }
        }
        mark_stage("S3A_ge11", &mut b.rows, &mut prev_len);

        // S3a_lo kv = 1..=10 UNCONTROLLED using clean y_clean[0..3]!
        {
            let en = r_rev_lo[n_lo2];
            b.cswap(hi, r_rev_lo[n_lo2], y_clean[0]);
            b.cswap(hi, r_rev_lo[n_lo2 - 1], y_clean[1]);
            b.cswap(hi, r_rev_lo[n_lo2 - 2], y_clean[2]);
            b.cx(hi, r_rev_lo[n_lo2 - 2]);
            for kv in 1..=10usize {
                let pool_e = disjoint_pool(&all_wires, &[&r_rev_lo[kv - 1..n_lo2], &[en]]);
                b.zero_test(&[r_rev_lo[kv - 1]], &r_rev_lo[kv..n_lo2], en, &pool_e);
                pack_z_exact_fixed_k(&mut b, en, &r_rev_lo, &l_rev_lo, &y_lo_254, kv, r_rev_lo[n_lo2 - 1], &all_wires);
                b.zero_test(&[r_rev_lo[kv - 1]], &r_rev_lo[kv..n_lo2], en, &pool_e);
            }
            b.cx(hi, r_rev_lo[n_lo2 - 2]);
            b.cswap(hi, r_rev_lo[n_lo2 - 2], y_clean[2]);
            b.cswap(hi, r_rev_lo[n_lo2 - 1], y_clean[1]);
            b.cswap(hi, r_rev_lo[n_lo2], y_clean[0]);
        }
        mark_stage("S3A_kv1_10", &mut b.rows, &mut prev_len);

        // Finish S3a_lo g0 encoding (controlled on !hi):
        {
            let mut sub_g0 = Builder::new();
            sub_g0.opt627 = true;
            sub_g0.cx(l_rev_lo[0], l_rev_lo[n_lo2]);
            let pool_g0 = disjoint_pool(&all_no_hi, &[&l_rev_lo]);
            sub_g0.zero_test(&[], &l_rev_lo[1..=n_lo2], l_rev_lo[0], &pool_g0);
            b.x(hi);
            emit_controlled(&mut b, hi, d0_ctrl, &sub_g0.rows);
            b.x(hi);
        }

        // S3b_lo part 1 Cases 1..4 UNCONTROLLED using clean y_clean[0..3]!
        b.cswap(hi, r_rev_lo[n_lo2], y_clean[0]);
        b.cswap(hi, r_rev_lo[n_lo2 - 1], y_clean[1]);
        b.cswap(hi, l_rev_lo[0], y_clean[2]);
        b.cx(hi, r_rev_lo[n_lo2 - 1]);
        stage3b_lo_n127_cases123(&mut b, &r_rev_lo, &l_rev_lo, &y_lo_254, &prime, &all_wires);
        mark_stage("S3A_cases1234", &mut b.rows, &mut prev_len);
        b.cx(hi, r_rev_lo[n_lo2 - 1]);
        b.cswap(hi, l_rev_lo[0], y_clean[2]);
        b.cswap(hi, r_rev_lo[n_lo2 - 1], y_clean[1]);
        b.cswap(hi, r_rev_lo[n_lo2], y_clean[0]);

        // Case 5 (k_fin == n_lo2) NATIVE-CONTROLLED:
        b.x(hi);
        {
            let mut y_255 = Vec::with_capacity(255);
            y_255.extend_from_slice(&y_lo_254);
            y_255.push(l_rev_lo[n_lo2]);
            b.x(l_rev_lo[n_lo2]);
            horner_0clean_top1_ctrl(&mut b, &[hi, r_rev_lo[n_lo2 - 1]], &l_rev_lo[..n_lo2], &y_255, &r_rev_lo[..n_lo2 - 1], &prime, &all_wires);
            b.x(l_rev_lo[n_lo2]);
        }
        mark_stage("S3A_case5", &mut b.rows, &mut prev_len);

        let mut sub_post = Builder::new();
        sub_post.opt627 = true;
        {
            let mut z2 = Vec::with_capacity(n_lo2 - 1);
            z2.push(r_rev_lo[0]);
            z2.extend_from_slice(&r_rev_lo[2..n_lo2]);
            let pool_eq2 = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo2], &[l_rev_lo[0]]]);
            sub_post.zero_test(&[r_rev_lo[1]], &z2, l_rev_lo[0], &pool_eq2);
        }
        {
            let en_neg = r_rev_lo[n_lo2];
            let toggle_en_neg = |b: &mut Builder| {
                b.cx(sign, en_neg);
                let pool1 = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo2], &[sign, en_neg]]);
                b.cx(r_rev_lo[1], r_rev_lo[0]);
                b.zero_test(&[sign, r_rev_lo[0]], &r_rev_lo[2..n_lo2], en_neg, &pool1);
                b.cx(r_rev_lo[1], r_rev_lo[0]);
            };
            toggle_en_neg(&mut sub_post);
            negate_lrev(&mut sub_post, en_neg);
            toggle_en_neg(&mut sub_post);
        }
        emit_controlled(&mut b, hi, d0_ctrl, &sub_post.rows);
        b.x(hi);
    }
    mark_stage("S3A_Lo_Part1", &mut b.rows, &mut prev_len);

    // ---- STAGE 3B_HI (`A-Hi U B`, hi == 1): B1 FULL FIRST, then B5b..B2 Part 1 -> Hmr(sign) -> Part 2! ----
    let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect();
    let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect();

    // Protect A-Lo's `Z_exact[252]` (`r_reg[0]`) and `Z_exact[253]` (`r_reg[1]`) across ALL of S3B
    // using A-Lo's guaranteed clean wires `l_lo[n - 1] === 0` (from Step 3A.0) and `r_reg[2] === 0` (`m_fin >= 3`)!
    b.x(hi);
    b.cswap(hi, r_reg[0], l_lo[n - 1]);
    b.cswap(hi, r_reg[1], r_reg[2]);
    b.x(hi);

    // Split B1 (`r_reg[1] == 1 -> hi === 0`) from B2..B5b (`hi == 1, r_reg[1] == 0`):
    b.cx(r_reg[1], hi);

    // ---- 3B.1 Case B1 (`r_reg[1] == 1`) FULL (Part 1 Odd+Even -> shared Hmr(sign -> m_s1_b1_odd) -> Part 2 Odd+Even -> top-4 Hmr!) ----
    {
        let en = [r_reg[1]];
        b.cx(r_reg[1], l_lo[0]); // l_lo[0]: 1 -> 0 clean!
        // Part 1 ODD r' (`r_rev_hi[0] == 1`):
        {
            let en_odd = [r_reg[1], r_rev_hi[0]];
            let mut c_b1_odd: Vec<u16> = Vec::with_capacity(n - 2);
            c_b1_odd.push(r_reg[0]);
            c_b1_odd.push(hi);
            c_b1_odd.extend_from_slice(y_clean);
            c_b1_odd.push(y_b_extra);
            c_b1_odd.push(l_lo[0]);
            c_b1_odd.push(l_top);
            let mut acc_b1: Vec<u16> = c_b1_odd.clone();
            acc_b1.push(l_rev_hi[0]);
            acc_b1.push(l_rev_hi[1]);
            horner_consume_2lsb_odd_top1_ctrl(&mut b, &en_odd, &c_b1_odd, &l_rev_hi[2..n - 1], l_rev_hi[0], l_rev_hi[1], &r_rev_hi[0..n - 1], &all_wires);
            negate_mod_0clean_top1(&mut b, &[r_reg[1], r_rev_hi[0], sign], &acc_b1, &r_rev_hi[0..n - 1], &all_wires);
        }
        // Part 1 EVEN r' (`r_rev_hi[0] == 0`):
        {
            b.x(r_rev_hi[0]);
            let en_ev = [r_reg[1], r_rev_hi[0]];
            let p_l0 = disjoint_pool(&all_wires, &[&en_ev, &[l_rev_hi[0]]]);
            b.mcx_dirty(&en_ev, l_rev_hi[0], &p_l0); // u_pos[0]: 1 -> 0!
            let mut c_b1_ev: Vec<u16> = Vec::with_capacity(n - 2);
            c_b1_ev.push(l_top);
            c_b1_ev.extend_from_slice(y_clean);
            c_b1_ev.push(y_b_extra);
            c_b1_ev.push(l_lo[0]);
            c_b1_ev.push(hi);
            c_b1_ev.push(r_reg[0]);
            let mut acc_h: Vec<u16> = c_b1_ev.clone();
            acc_h.push(l_rev_hi[0]);
            let m_half = &r_rev_hi[1..n - 1];
            let u_hi = &l_rev_hi[1..n - 1];
            horner_even_half_top1_ctrl(&mut b, &en_ev, &acc_h, u_hi, m_half, &prime, &all_wires);
            complement_minus1_top1(&mut b, &[r_reg[1], r_rev_hi[0], sign], &acc_h, m_half, &all_wires);
            b.x(r_rev_hi[0]);
        }
        // Single shared B1 sign Hmr (r_reg[0] is clean 0 on all non-B1 lanes; on B1, r_reg[0] swaps with sign and restores cleanly!):
        b.cswap(r_reg[1], r_reg[0], sign);
        b.hmr(r_reg[0], m_s1_b1_odd);
        b.cswap(r_reg[1], r_reg[0], sign);
        let _ = m_s1_b1_ev;
        // Part 2 ODD r':
        {
            let en_odd = [r_reg[1], r_rev_hi[0]];
            let mut c_b1_odd: Vec<u16> = Vec::with_capacity(n - 2);
            c_b1_odd.push(r_reg[0]);
            c_b1_odd.push(hi);
            c_b1_odd.extend_from_slice(y_clean);
            c_b1_odd.push(y_b_extra);
            c_b1_odd.push(l_lo[0]);
            c_b1_odd.push(l_top);
            let mut acc_b1: Vec<u16> = c_b1_odd.clone();
            acc_b1.push(l_rev_hi[0]);
            acc_b1.push(l_rev_hi[1]);
            let pool = disjoint_pool(&all_wires, &[&acc_b1, &r_rev_hi[1..n - 1], &[r_reg[1], r_rev_hi[0], sign]]);
            b.mcx_dirty(&[r_reg[1], r_rev_hi[0], acc_b1[n - 1]], sign, &pool);
            b.x(acc_b1[n - 1]);
            b.ttk_gt(&[r_reg[1], r_rev_hi[0], acc_b1[n - 1], acc_b1[n - 2]], &acc_b1[0..n - 2], &r_rev_hi[1..n - 1], sign, &pool);
            b.x(acc_b1[n - 1]);
            negate_mod_0clean_top1(&mut b, &[r_reg[1], r_rev_hi[0], sign], &acc_b1, &r_rev_hi[0..n - 1], &all_wires);
            for j in 0..(n - 2) {
                mcswap(&mut b, &en_odd, c_b1_odd[j], l_rev_hi[j], &all_wires);
            }
            mcswap(&mut b, &en_odd, r_reg[0], l_rev_hi[n - 2], &all_wires);
            mcswap(&mut b, &en_odd, l_top, hi, &all_wires); // hi = u_pos[n-3], l_top = 0!
        }
        // Part 2 EVEN r':
        {
            b.x(r_rev_hi[0]);
            let en_ev = [r_reg[1], r_rev_hi[0]];
            let p_l0 = disjoint_pool(&all_wires, &[&en_ev, &[l_rev_hi[0]]]);
            let mut c_b1_ev: Vec<u16> = Vec::with_capacity(n - 2);
            c_b1_ev.push(l_top);
            c_b1_ev.extend_from_slice(y_clean);
            c_b1_ev.push(y_b_extra);
            c_b1_ev.push(l_lo[0]);
            c_b1_ev.push(hi);
            c_b1_ev.push(r_reg[0]);
            let mut acc_h: Vec<u16> = c_b1_ev.clone();
            acc_h.push(l_rev_hi[0]);
            let m_half = &r_rev_hi[1..n - 1];
            xor_2x_ge_rhalf_top1(&mut b, &en_ev, &acc_h, m_half, sign, &all_wires);
            complement_minus1_top1(&mut b, &[r_reg[1], r_rev_hi[0], sign], &acc_h, m_half, &all_wires);
            b.mcx_dirty(&en_ev, l_rev_hi[0], &p_l0); // restore l_rev_hi[0] = 1 = W_2[0]!
            for j in 0..(n - 2) {
                mcswap(&mut b, &en_ev, c_b1_ev[j], l_rev_hi[j + 1], &all_wires);
            }
            b.x(r_rev_hi[0]);
        }
        // Shared B1 top-4 Hmr (`r_reg[0]=u[n-2], hi=u[n-3], l_lo[0]=u[n-4], y_b_extra=u[n-5]`):
        b.hmr(r_reg[0], m_b1_top[3]);
        mcswap(&mut b, &en, r_reg[0], hi, &all_wires);
        b.hmr(r_reg[0], m_b1_top[2]); // hi === 0 restored!
        mcswap(&mut b, &en, r_reg[0], l_lo[0], &all_wires);
        b.hmr(r_reg[0], m_b1_top[1]);
        b.cx(r_reg[1], l_lo[0]); // l_lo[0] === 1 restored!
        mcswap(&mut b, &en, r_reg[0], y_b_extra, &all_wires);
        b.hmr(r_reg[0], m_b1_top[0]); // y_b_extra === 0, r_reg[0] === 0 restored!
    }
    mark_stage("S3B_B1_Full", &mut b.rows, &mut prev_len);

    // ---- 3B.2 Part 1 for B5b, B5a, B4a, B3a, B2 (`hi == 1` EXCLUSIVELY; `r_reg[1] === 0`!) ----
    let mut c_base: Vec<u16> = Vec::with_capacity(n - 5);
    c_base.push(r_reg[0]);
    c_base.push(l_top);
    c_base.extend_from_slice(y_clean);

    // B5b (m_fin >= 6):
    {
        for k in 2..6 { b.x(r_reg[k]); }
        let en = [hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5]];
        horner_masked_ge4_0clean_ctrl(&mut b, &en, &c_base, r_reg[1], &l_rev_hi[0..n - 6], &r_rev_hi[0..n - 5], &prime, &all_wires);
        negate_mod_0clean(&mut b, &[hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5], sign], &c_base, &r_rev_hi[0..n - 5], &all_wires);
        for k in 2..6 { b.x(r_reg[k]); }
    }
    mark_stage("S3B_B5b", &mut b.rows, &mut prev_len);

    // B5a (m_fin == 5):
    {
        for k in 2..5 { b.x(r_reg[k]); }
        let en = [hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5]];
        horner_consume_msb_top1_ctrl(&mut b, &en, &c_base, &l_rev_hi[0..n - 6], l_rev_hi[n - 6], &r_rev_hi[0..n - 5], &prime, &all_wires);
        let mut acc = c_base.clone();
        acc.push(l_rev_hi[n - 6]);
        negate_mod_0clean_top1(&mut b, &[hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5], sign], &acc, &r_rev_hi[0..n - 5], &all_wires);
        for k in 2..5 { b.x(r_reg[k]); }
    }
    mark_stage("S3B_B5a", &mut b.rows, &mut prev_len);

    // B4a (m_fin == 4):
    {
        b.x(r_reg[2]); b.x(r_reg[3]);
        let en = [hi, r_reg[2], r_reg[3], r_reg[4]];
        let mut c_b4a = c_base.clone();
        c_b4a.push(r_reg[1]);
        horner_consume_msb_top1_ctrl(&mut b, &en, &c_b4a, &l_rev_hi[0..n - 5], l_rev_hi[n - 5], &r_rev_hi[0..n - 4], &prime, &all_wires);
        let mut acc = c_b4a;
        acc.push(l_rev_hi[n - 5]);
        negate_mod_0clean_top1(&mut b, &[hi, r_reg[2], r_reg[3], r_reg[4], sign], &acc, &r_rev_hi[0..n - 4], &all_wires);
        b.x(r_reg[3]); b.x(r_reg[2]);
    }
    mark_stage("S3B_B4a", &mut b.rows, &mut prev_len);

    // B3a (m_fin == 3): 1-LSB horner_consume_msb_top1_ctrl using freed l_lo[0]!
    {
        b.x(r_reg[2]);
        let en = [hi, r_reg[2], r_reg[3]];
        {
            let p_l1 = disjoint_pool(&all_wires, &[&en, &[l_lo[2], l_lo[1]]]);
            b.x(l_lo[2]);
            b.mcx_dirty(&[hi, r_reg[2], r_reg[3], l_lo[2]], l_lo[1], &p_l1);
            mcswap(&mut b, &[hi, r_reg[2], r_reg[3], l_lo[2]], l_lo[0], l_lo[1], &all_wires);
            b.x(l_lo[2]);
            mcswap(&mut b, &[hi, r_reg[2], r_reg[3], l_lo[2]], l_lo[0], y_b_extra, &all_wires);
        }
        let mut c_b3a = c_base.clone();
        c_b3a.push(r_reg[1]);
        c_b3a.push(l_lo[0]);
        horner_consume_msb_top1_ctrl(&mut b, &en, &c_b3a, &l_rev_hi[0..n - 4], l_rev_hi[n - 4], &r_rev_hi[0..n - 3], &prime, &all_wires);
        let mut acc = c_b3a;
        acc.push(l_rev_hi[n - 4]);
        negate_mod_0clean_top1(&mut b, &[hi, r_reg[2], r_reg[3], sign], &acc, &r_rev_hi[0..n - 3], &all_wires);
        b.x(r_reg[2]);
    }
    mark_stage("S3B_B3a", &mut b.rows, &mut prev_len);

    // B2 (m_fin == 2): single-control en=[r_reg[2]] 1-LSB horner_consume_msb_top1_ctrl!
    // Park B1's r_reg[2] into clean y_b_extra (!hi & r_reg[1]) AND A-Lo's r_reg[2] (Z_exact[253])
    // into clean r_reg[0] (!hi & !r_reg[1]) so r_reg[2] === 1 UNIQUELY on B2!
    {
        b.x(hi);
        mcswap(&mut b, &[hi, r_reg[1]], r_reg[2], y_b_extra, &all_wires);
        b.x(r_reg[1]);
        mcswap(&mut b, &[hi, r_reg[1]], r_reg[2], r_reg[0], &all_wires);
        b.x(r_reg[1]);
        b.x(hi);
        b.cx(r_reg[2], hi); // hi: 1 -> 0 CLEAN on B2!
        let en = [r_reg[2]];
        {
            b.x(l_lo[1]);
            b.ccx(r_reg[2], l_lo[1], l_lo[0]);
            b.x(l_lo[1]);
            mcswap(&mut b, &[r_reg[2], l_lo[1]], l_lo[0], y_b_extra, &all_wires);
        }
        let mut c_b2 = c_base.clone();
        c_b2.push(r_reg[1]);
        c_b2.push(l_lo[0]);
        c_b2.push(hi);
        horner_consume_msb_top1_ctrl(&mut b, &en, &c_b2, &l_rev_hi[0..n - 3], l_rev_hi[n - 3], &r_rev_hi[0..n - 2], &prime, &all_wires);
        let mut acc = c_b2;
        acc.push(l_rev_hi[n - 3]);
        negate_mod_0clean_top1(&mut b, &[r_reg[2], sign], &acc, &r_rev_hi[0..n - 2], &all_wires);
    }
    mark_stage("S3B_B2", &mut b.rows, &mut prev_len);

    // ---- SYNCHRONIZED UNCONDITIONAL `Hmr(sign -> m_s1)` (EXCEPT B1, whose sign_W2 must be preserved!) ----
    // Exact B1 predicate here is `!hi && !r_reg[2] && r_reg[1]` (B2 has r_reg[2]==1; B3a..B5b have hi==1; A-Lo has r_reg[1]==0)!
    // On B1, r_reg[0] === 0 clean!
    b.x(hi);
    b.x(r_reg[2]);
    mcswap(&mut b, &[hi, r_reg[2], r_reg[1]], sign, r_reg[0], &all_wires);
    b.hmr(sign, m_s1);
    mcswap(&mut b, &[hi, r_reg[2], r_reg[1]], sign, r_reg[0], &all_wires);
    b.x(r_reg[2]);
    b.x(hi);

    // ---- STAGE 3B_HI Part 2 (B2 -> B3a -> B4a -> B5a -> B5b) ----
    // B2 Part 2 (`r_reg[2] === 1` UNIQUELY on B2!):
    {
        let en = [r_reg[2]];
        let mut acc = c_base.clone();
        acc.push(r_reg[1]);
        acc.push(l_lo[0]);
        acc.push(hi);
        acc.push(l_rev_hi[n - 3]);
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..n - 2], &en, &[sign]]);
        b.ccx(r_reg[2], acc[n - 2], sign);
        b.x(acc[n - 2]);
        b.ttk_gt(&[r_reg[2], acc[n - 2], acc[n - 3]], &acc[0..n - 3], &r_rev_hi[1..n - 2], sign, &pool);
        b.x(acc[n - 2]);
        negate_mod_0clean_top1(&mut b, &[r_reg[2], sign], &acc, &r_rev_hi[0..n - 2], &all_wires);
        for j in 0..(n - 3) {
            b.cswap(r_reg[2], acc[j], l_rev_hi[j]);
        }
        b.cswap(r_reg[2], hi, l_rev_hi[n - 3]); // l_rev_hi[n-3] = W_2[n-3], hi = W_2[n-2] === 0!
        b.cx(r_reg[2], hi); // restore hi === 1 on B2!
        // Restore A-Lo's r_reg[2] from r_reg[0] and B1's r_reg[2] from y_b_extra:
        b.x(hi);
        b.x(r_reg[1]);
        mcswap(&mut b, &[hi, r_reg[1]], r_reg[2], r_reg[0], &all_wires);
        b.x(r_reg[1]);
        mcswap(&mut b, &[hi, r_reg[1]], r_reg[2], y_b_extra, &all_wires);
        b.x(hi);
    }
    // B3a Part 2:
    {
        b.x(r_reg[2]);
        let en = [hi, r_reg[2], r_reg[3]];
        let mut acc = c_base.clone();
        acc.push(r_reg[1]);
        acc.push(l_lo[0]);
        acc.push(l_rev_hi[n - 4]);
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..n - 3], &en, &[sign]]);
        b.mcx_dirty(&[hi, r_reg[2], r_reg[3], acc[n - 3]], sign, &pool);
        b.x(acc[n - 3]);
        b.ttk_gt(&[hi, r_reg[2], r_reg[3], acc[n - 3], acc[n - 4]], &acc[0..n - 4], &r_rev_hi[1..n - 3], sign, &pool);
        b.x(acc[n - 3]);
        negate_mod_0clean_top1(&mut b, &[hi, r_reg[2], r_reg[3], sign], &acc, &r_rev_hi[0..n - 3], &all_wires);
        for j in 0..(n - 4) {
            mcswap(&mut b, &en, acc[j], l_rev_hi[j], &all_wires);
        }
        mcswap(&mut b, &en, l_lo[0], l_rev_hi[n - 4], &all_wires); // l_rev_hi[n-4] = W_2[n-4], l_lo[0] = 0!
        // Restore l_lo[0] & l_lo[1] / y_b_extra immediately!
        {
            let p_l1 = disjoint_pool(&all_wires, &[&en, &[l_lo[2], l_lo[1]]]);
            mcswap(&mut b, &[hi, r_reg[2], r_reg[3], l_lo[2]], l_lo[0], y_b_extra, &all_wires);
            b.x(l_lo[2]);
            mcswap(&mut b, &[hi, r_reg[2], r_reg[3], l_lo[2]], l_lo[0], l_lo[1], &all_wires);
            b.mcx_dirty(&[hi, r_reg[2], r_reg[3], l_lo[2]], l_lo[1], &p_l1);
            b.x(l_lo[2]);
        }
        b.x(r_reg[2]);
    }
    // B4a Part 2:
    {
        b.x(r_reg[2]); b.x(r_reg[3]);
        let en = [hi, r_reg[2], r_reg[3], r_reg[4]];
        let mut acc = c_base.clone();
        acc.push(r_reg[1]);
        acc.push(l_rev_hi[n - 5]);
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..n - 4], &en, &[sign]]);
        b.mcx_dirty(&[hi, r_reg[2], r_reg[3], r_reg[4], acc[n - 4]], sign, &pool);
        b.x(acc[n - 4]);
        b.ttk_gt(&[hi, r_reg[2], r_reg[3], r_reg[4], acc[n - 4], acc[n - 5]], &acc[0..n - 5], &r_rev_hi[1..n - 4], sign, &pool);
        b.x(acc[n - 4]);
        negate_mod_0clean_top1(&mut b, &[hi, r_reg[2], r_reg[3], r_reg[4], sign], &acc, &r_rev_hi[0..n - 4], &all_wires);
        for j in 0..(n - 5) {
            mcswap(&mut b, &en, acc[j], l_rev_hi[j], &all_wires);
        }
        mcswap(&mut b, &en, r_reg[1], l_rev_hi[n - 5], &all_wires);
        b.x(r_reg[3]); b.x(r_reg[2]);
    }
    // B5a Part 2:
    {
        for k in 2..5 { b.x(r_reg[k]); }
        let en = [hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5]];
        let mut acc = c_base.clone();
        acc.push(l_rev_hi[n - 6]);
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..n - 5], &en, &[sign]]);
        b.mcx_dirty(&[hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5], acc[n - 5]], sign, &pool);
        b.x(acc[n - 5]);
        b.ttk_gt(&[hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5], acc[n - 5], acc[n - 6]], &acc[0..n - 6], &r_rev_hi[1..n - 5], sign, &pool);
        b.x(acc[n - 5]);
        negate_mod_0clean_top1(&mut b, &[hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5], sign], &acc, &r_rev_hi[0..n - 5], &all_wires);
        for j in 0..(n - 6) {
            mcswap(&mut b, &en, acc[j], l_rev_hi[j], &all_wires);
        }
        mcswap(&mut b, &en, c_base[n - 6], l_rev_hi[n - 6], &all_wires);
        for k in 2..5 { b.x(r_reg[k]); }
    }
    // B5b Part 2:
    {
        for k in 2..6 { b.x(r_reg[k]); }
        let en = [hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5]];
        let pool = disjoint_pool(&all_wires, &[&c_base, &r_rev_hi[1..n - 5], &en, &[sign]]);
        b.mcx_dirty(&[hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5], c_base[n - 6]], sign, &pool);
        b.x(c_base[n - 6]);
        b.ttk_gt(&[hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5], c_base[n - 6]], &c_base[0..n - 6], &r_rev_hi[1..n - 5], sign, &pool);
        b.x(c_base[n - 6]);
        negate_mod_0clean(&mut b, &[hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5], sign], &c_base, &r_rev_hi[0..n - 5], &all_wires);
        let mask_bit = r_reg[1];
        for j in 0..(n - 6) {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..n - 5], &en, &[mask_bit]]);
            b.mcx_dirty(&en, mask_bit, &p_z);
            b.zero_test(&en, &r_rev_hi[j + 1..n - 5], mask_bit, &p_z);
            mcswap(&mut b, &[hi, r_reg[2], r_reg[3], r_reg[4], r_reg[5], mask_bit], c_base[j], l_rev_hi[j], &all_wires);
            b.zero_test(&en, &r_rev_hi[j + 1..n - 5], mask_bit, &p_z);
            b.mcx_dirty(&en, mask_bit, &p_z);
        }
        for k in 2..6 { b.x(r_reg[k]); }
    }

    // Unified Part-2 post-Hmr BEFORE restoring hi on B1 (`hi == 1` EXCLUSIVELY on B2..B5b, `hi == 0` on A-Lo & B1!):
    //   1. r_reg[0] holds: u_pos[0] (B4a/B5a/B5b), u_pos[n-4] (B3a), u_pos[n-3] (B2), 0 (A-Lo/B1) -> m_b_u0!
    b.hmr(r_reg[0], m_b_u0);
    //   2. B2's l_lo[0] holds u_pos[n-4] -> swap to r_reg[0] -> Hmr(m_b2_n4) -> restore l_lo[0] & y_b_extra!
    mcswap(&mut b, &[hi, r_reg[2]], r_reg[0], l_lo[0], &all_wires);
    b.hmr(r_reg[0], m_b2_n4);
    {
        let p_l0 = disjoint_pool(&all_wires, &[&[hi, r_reg[2], l_lo[1], l_lo[0]]]);
        mcswap(&mut b, &[hi, r_reg[2], l_lo[1]], l_lo[0], y_b_extra, &all_wires);
        b.x(l_lo[1]);
        b.mcx_dirty(&[hi, r_reg[2], l_lo[1]], l_lo[0], &p_l0);
        b.x(l_lo[1]);
    }
    //   3. r_reg[1] holds u_pos[n-5] on B2/B3a/B4a (0 on B5a/B5b; untouched 1 on B1 since hi == 0!) -> m_b234_n5!
    b.cswap(hi, r_reg[0], r_reg[1]);
    b.hmr(r_reg[0], m_b234_n5);
    //   4. Restore hi === (r[n-1] | r[n-2]) on ALL inputs!
    b.cx(r_reg[1], hi);
    //   5. Restore A-Lo's protected `Z_exact[252]` (`r_reg[0]`) and `Z_exact[253]` (`r_reg[1]`)!
    b.x(hi);
    b.cswap(hi, r_reg[1], r_reg[2]);
    b.cswap(hi, r_reg[0], l_lo[n - 1]);
    b.x(hi);
    let _ = (m_b3a_n4, m_b2_n3);
    mark_stage("S3B_Hi_Part2", &mut b.rows, &mut prev_len);

    // ---- STAGE 3A_LO Part 2 + S3c_lo + S4A_Walk2 + S5.1..5.3b (`A-Lo`: !hi, `n_lo2 = n - 2`) ----
    let aux0_lo = r_126[n_lo2]; // r_reg[n]
    let k_126 = &r_126[0..n_lo2]; // r_reg[2..n]
    let r_126_w = &l_126[0..n_lo2]; // l_lo[0..n - 2]
    let y_lo_255: Vec<u16> = {
        let mut v = y_lo_254.clone();
        v.push(l_126[n_lo2]); // y254 = l_lo[n - 2]
        v
    };

    {
        let mut sub = Builder::new();
        sub.opt627 = true;
        let toggle_rp_ge3 = |b: &mut Builder, tgt: u16| {
            b.x(tgt);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[..n_lo2], &[tgt]]);
            b.zero_test(&[r_rev_lo[0]], &r_rev_lo[2..n_lo2], tgt, &pool);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
        };
        let negate_lrev = |b: &mut Builder, en: u16| {
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo2], &l_rev_lo, &[en]]);
            b.reverse(|b| add_leading_inner_624(b, &[en], &r_rev_lo[1..n_lo2], &l_rev_lo[2..=n_lo2], &pool, false));
            for &v in &l_rev_lo[..n_lo2] { b.cx(en, v); }
            toggle_kfin_suffix(b, &[en], &r_rev_lo, 0, n_lo2, &l_rev_lo[..n_lo2], &pool);
            let pool_a = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo2], &l_rev_lo, &[en]]);
            b.ttk_ctrl_add(&[en], &r_rev_lo[0..n_lo2], &l_rev_lo[0..n_lo2], Some(l_rev_lo[n_lo2]), &pool_a);
            b.inc_dirty(&[en], &l_rev_lo, None, &pool_a);
        };
        let xor_gt_half = |b: &mut Builder, en: u16, tgt: u16| {
            let xor_k = |b: &mut Builder| {
                let a: Vec<_> = r_rev_lo[1..n_lo2].iter().rev().copied().collect();
                let x: Vec<_> = l_rev_lo[2..=n_lo2].iter().rev().copied().collect();
                let pool = disjoint_pool(&all_no_hi, &[&a, &x, &[tgt, en]]);
                first_bit_624(b, &a, &x, false, &[en], tgt, &pool);
            };
            b.cx(en, tgt);
            xor_k(b);
            let pool_sub = disjoint_pool(&all_no_hi, &[&r_rev_lo[1..n_lo2], &l_rev_lo, &[en, tgt]]);
            let d_pad = pool_sub[0];
            let pool_s2 = &pool_sub[1..];
            let mut half_r_pad = Vec::with_capacity(n_lo2);
            half_r_pad.extend_from_slice(&r_rev_lo[1..n_lo2]);
            half_r_pad.push(d_pad);
            b.ttk_ctrl_sub(&[en], &half_r_pad, &l_rev_lo[0..n_lo2], Some(l_rev_lo[n_lo2]), pool_s2);
            b.inc_dirty(&[en, d_pad], &l_rev_lo[n_lo2 - 1..=n_lo2], None, pool_s2);
            b.dec_dirty(&[en], &l_rev_lo, None, pool_s2);
            xor_k(b);
            b.inc_dirty(&[en], &l_rev_lo, None, pool_s2);
            b.dec_dirty(&[en, d_pad], &l_rev_lo[n_lo2 - 1..=n_lo2], None, pool_s2);
            b.ttk_ctrl_add(&[en], &half_r_pad, &l_rev_lo[0..n_lo2], Some(l_rev_lo[n_lo2]), pool_s2);
        };
        {
            let en_ge3 = r_rev_lo[n_lo2];
            toggle_rp_ge3(&mut sub, en_ge3);
            xor_gt_half(&mut sub, en_ge3, sign);
            toggle_rp_ge3(&mut sub, en_ge3);
            negate_lrev(&mut sub, sign);
        }
        {
            let flag = r_126[0];
            for i in 1..n_lo2 {
                if i == 1 {
                    sub.cx(r_126[1], flag);
                } else {
                    let pool_f = disjoint_pool(&all_no_hi, &[&r_126[1..=i], &[flag]]);
                    sub.zero_test(&[r_126[i]], &r_126[1..i], flag, &pool_f);
                }
                sub.cswap(flag, l_126[i], l_126[i + 1]);
            }
            let pool_end = disjoint_pool(&all_no_hi, &[&r_126[1..n_lo2], &[flag]]);
            sub.x(flag);
            sub.zero_test(&[], &r_126[1..n_lo2], flag, &pool_end);
        }
        let y254 = l_126[n_lo2];
        joint_match_624(&mut sub, &all_no_hi, &r_126, &l_126, 1, 0, &[], &[], y254);
        sub.cx(y254, l_126[0]);
        stage3c_lo_n127(&mut sub, &l_126[0..n_lo2], &r_126, &y_lo_255, &all_no_hi);
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        mark_stage("S4A_S3c", &mut b.rows, &mut prev_len);

        // S4A: Walk #2 (n_lo2 = n - 2, controlled on !hi, 1-cache = l_lo[n - 1] === 0 on A-Lo!)
        let mut sub_w2 = Builder::new();
        sub_w2.opt627 = true;
        {
            let cache_a = l_lo[n - 1];
            let loan = disjoint_pool(&all_no_hi, &[&l_126[0..n_lo2], &r_126, &[sign, cache_a]]);
            let cfg_w2 = crate::point_add::ymask::relay::Relay2n1Cfg {
                n: n_lo2,
                l: l_126[0..n_lo2].iter().map(|&q| q as i32).collect(),
                r: r_126.iter().map(|&q| q as i32).collect(),
                loan: loan.iter().map(|&q| q as i32).collect(),
                sign: Some(sign as i32),
                back: true,
                all_gcd: true,
                no_prelude: true,
            };
            crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_w2, &[cache_a as i32], |kind, a, bc, t| match kind {
                0 => sub_w2.x(t), 1 => sub_w2.cx(bc, t), 2 => sub_w2.ccx(a, bc, t), _ => unreachable!(),
            }).unwrap();
            sub_w2.x(aux0_lo);
        }
        emit_controlled(&mut b, hi, d0_ctrl, &sub_w2.rows);
        mark_stage("S4A_Walk2", &mut b.rows, &mut prev_len);

        let mut sub = Builder::new();
        sub.opt627 = true;
        let toggle_2x_eq_lo = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[r_126_w, reg, &[tgt], en]);
            for i in 0..n_lo2 - 1 { b.cx(r_126_w[i + 1], reg[i]); }
            let mut z = Vec::with_capacity(n_lo2 + 1);
            z.push(r_126_w[0]);
            z.extend_from_slice(reg);
            b.zero_test(en, &z, tgt, &pool);
            for i in 0..n_lo2 - 1 { b.cx(r_126_w[i + 1], reg[i]); }
        };
        let toggle_2x_gt_lo = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[r_126_w, reg, &[tgt], en]);
            let mut cc = Vec::with_capacity(en.len() + 1);
            cc.extend_from_slice(en);
            cc.push(reg[n_lo2 - 1]);
            b.mcx_dirty(&cc, tgt, &pool);
            b.x(reg[n_lo2 - 1]);
            b.ttk_gt(&cc, &reg[0..n_lo2 - 1], &r_126_w[1..n_lo2], tgt, &pool);
            b.x(reg[n_lo2 - 1]);
        };
        {
            let pool = disjoint_pool(&all_no_hi, &[r_126_w, k_126, &[aux0_lo, sign]]);
            sub.cx(sign, aux0_lo);
            sub.zero_test(&[sign], k_126, aux0_lo, &pool);
            toggle_2x_eq_lo(&mut sub, &[sign], k_126, aux0_lo);
            for &q in k_126 { sub.cx(aux0_lo, q); }
            sub.ttk_ctrl_add(&[aux0_lo], r_126_w, k_126, None, &pool);
            sub.inc_dirty(&[aux0_lo], k_126, None, &pool);
            toggle_2x_eq_lo(&mut sub, &[sign], k_126, aux0_lo);
            sub.zero_test(&[sign], k_126, aux0_lo, &pool);
            sub.cx(sign, aux0_lo);
            toggle_2x_gt_lo(&mut sub, &[], k_126, sign);
            sub.zero_test(&[], k_126, sign, &pool);
        }
        three_step_swap_mod_r_1clean(&mut sub, r_126_w, k_126, &y_lo_255, aux0_lo, &all_no_hi);
        {
            let pool_s = disjoint_pool(&all_no_hi, &[k_126, &[sign]]);
            sub.x(sign);
            sub.zero_test(&[], k_126, sign, &pool_s);
            toggle_2x_eq_lo(&mut sub, &[], k_126, sign);
            toggle_2x_gt_lo(&mut sub, &[sign], k_126, aux0_lo);
        }
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        if !omit_ms1_mutant {
            b.cz_via_dirty(hi, aux0_lo, m_s1, d0_ctrl);
        }
        let mut sub2 = Builder::new();
        sub2.opt627 = true;
        {
            let pool_s = disjoint_pool(&all_no_hi, &[k_126, &[sign]]);
            let pool_neg = disjoint_pool(&all_no_hi, &[r_126_w, k_126, &[aux0_lo]]);
            for &q in k_126 { sub2.cx(aux0_lo, q); }
            sub2.ttk_ctrl_add(&[aux0_lo], r_126_w, k_126, None, &pool_neg);
            sub2.inc_dirty(&[aux0_lo], k_126, None, &pool_neg);
            toggle_2x_eq_lo(&mut sub2, &[], k_126, sign);
            sub2.zero_test(&[], k_126, sign, &pool_s);
            sub2.x(sign);
        }
        {
            toggle_2x_eq_lo(&mut sub2, &[], k_126, aux0_lo);
            let pool_k = disjoint_pool(&all_no_hi, &[k_126, &[sign]]);
            sub2.zero_test(&[], k_126, sign, &pool_k);
            let toggle_rp2_q0_0 = |b: &mut Builder| {
                let pool_r = disjoint_pool(&all_no_hi, &[r_126_w, &y_lo_255[..n_lo2 - 1], &[sign, aux0_lo]]);
                let pass = |b: &mut Builder| {
                    for t in 1..n_lo2 { b.mcx_dirty(&[sign, r_126_w[t], y_lo_255[t - 1]], aux0_lo, &pool_r); }
                };
                pass(b);
                b.dec_dirty(&[], r_126_w, None, &pool_r);
                pass(b);
                b.inc_dirty(&[], r_126_w, None, &pool_r);
            };
            toggle_rp2_q0_0(&mut sub2);
            for i in 0..n_lo2 - 1 {
                let pool_m = disjoint_pool(&all_no_hi, &[&[sign, aux0_lo, r_126_w[i + 1], k_126[i]]]);
                sub2.mcx_dirty(&[sign, aux0_lo, r_126_w[i + 1]], k_126[i], &pool_m);
            }
            toggle_rp2_q0_0(&mut sub2);
            sub2.zero_test(&[], k_126, sign, &pool_k);
            sub2.x(aux0_lo);
            toggle_2x_eq_lo(&mut sub2, &[aux0_lo], k_126, sign);
            sub2.x(aux0_lo);
        }
        emit_controlled(&mut b, hi, d0_ctrl, &sub2.rows);
        b.x(hi);
    }
    mark_stage("S4A_S5_Lo_PreHmr", &mut b.rows, &mut prev_len);

    // ---- SYNCHRONIZED `Hmr(m_gu[0..n-3])`: ----
    //   A-Lo (hi == 0): `(g * u_pos)[0..n-3]` in `r_reg[2..n-1]` (len n - 3), `r_reg[n-1] === 0`!
    //   A-Hi U B (hi == 1): `l_top = u_pos[1]`, `y_clean[0..n-7] = u_pos[2..n-5]`, `r_reg[0] === 0`!
    // Batch 1 (`m_gu[1..n-5]`, n - 6 parallel wires):
    b.cswap(hi, l_top, r_reg[3]);
    for k in 0..(n - 7) {
        b.cswap(hi, y_clean[k], r_reg[4 + k]);
    }
    b.hmr(r_reg[3], m_gu[1]);
    for k in 0..(n - 7) {
        b.hmr(r_reg[4 + k], m_gu[2 + k]);
    }
    for k in 0..(n - 7) {
        b.cswap(hi, y_clean[k], r_reg[4 + k]);
    }
    b.cswap(hi, l_top, r_reg[3]);
    // Batch 2 (`m_gu[0]`, `m_gu[n-5]`, `m_gu[n-4]` via clean `r_reg[0]` on `hi == 1`):
    b.cswap(hi, r_reg[0], r_reg[2]);
    b.hmr(r_reg[2], m_gu[0]);
    b.cswap(hi, r_reg[0], r_reg[2]);
    b.cswap(hi, r_reg[0], r_reg[n - 3]);
    b.hmr(r_reg[n - 3], m_gu[n - 5]);
    b.cswap(hi, r_reg[0], r_reg[n - 3]);
    b.cswap(hi, r_reg[0], r_reg[n - 2]);
    b.hmr(r_reg[n - 2], m_gu[n - 4]);
    b.cswap(hi, r_reg[0], r_reg[n - 2]);
    mark_stage("S5_SyncHmr", &mut b.rows, &mut prev_len);

    // ---- STAGE 4B_WALK2 (UNCONDITIONAL n-bit Walk #2, 0-cache, exact on A-Lo, Regime B, and A-Hi w/ R_r != 0!) ----
    {
        b.x(hi);
        b.cswap(hi, r_reg[n], sign);
        b.cswap(hi, r_reg[1], l_lo[n - 1]);
        b.x(hi);
        let pool_z1 = disjoint_pool(&all_wires, &[&r_reg[1..=n], &[r_reg[0], hi]]);
        b.zero_test(&[r_reg[0]], &r_reg[1..=n], hi, &pool_z1);
        b.zero_test(&[hi], &r_reg[1..=n], r_reg[0], &pool_z1);
        let pool_z2 = disjoint_pool(&all_wires, &[&r_reg[0..n], &[l_lo[n - 1], r_reg[n]]]);
        b.x(l_lo[n - 1]);
        b.zero_test(&[l_lo[n - 1]], &r_reg[0..n], r_reg[n], &pool_z2);
        b.x(l_lo[n - 1]);
        let loan = disjoint_pool(&all_wires, &[&l_lo, &r_reg, &[sign, hi]]);
        let cfg_w2 = crate::point_add::ymask::relay::Relay2n1Cfg {
            n,
            l: l_lo.iter().map(|&q| q as i32).collect(),
            r: r_reg.iter().map(|&q| q as i32).collect(),
            loan: loan.iter().map(|&q| q as i32).collect(),
            sign: Some(sign as i32),
            back: true,
            all_gcd: true,
            no_prelude: true,
        };
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_w2, &[], |kind, a, bc, t| match kind {
            0 => b.x(t), 1 => b.cx(bc, t), 2 => b.ccx(a, bc, t), _ => unreachable!(),
        }).unwrap();
        b.x(l_lo[n - 1]);
        b.zero_test(&[l_lo[n - 1]], &r_reg[0..n], r_reg[n], &pool_z2);
        b.x(l_lo[n - 1]);
        b.x(r_reg[n]);
        b.cswap(r_reg[n], r_reg[0], hi);
        b.cx(r_reg[n], sign);
        b.x(r_reg[n]);
        b.cx(hi, r_reg[n]);
        b.x(hi);
        b.cswap(hi, r_reg[1], l_lo[n - 1]);
        b.cswap(hi, r_reg[n], sign);
        b.x(hi);
    }
    mark_stage("S4B_Walk2_Uncond", &mut b.rows, &mut prev_len);

    // Unified join target before Stage 6a (`r_w[n], y_join[256], k_w_join[n - 1]`):
    let r_w_join: Vec<u16> = l_lo[0..n].to_vec();
    let mut y_join: Vec<u16> = y_orig_251.clone();
    y_join.push(l_top);
    y_join.push(r_reg[n]);
    y_join.push(sign);
    y_join.push(r_reg[0]);
    y_join.push(hi);
    let k_w_join: Vec<u16> = r_reg[1..n].to_vec(); // len n - 1!

    // ---- STAGE 5_LO Post-Hmr (`A-Lo`: !hi) -> align to `(r_w_join, y_join, k_w_join)`! ----
    {
        let mut sub = Builder::new();
        sub.opt627 = true;
        let mut y_a = y_lo_255.clone();
        let mut k_126_mut: Vec<u16> = k_126.to_vec();
        let [s_mut, yp1, yp2, yp3] = divide_reduced_622_r16(&mut sub, r_126_w, &mut y_a, &mut k_126_mut);
        y_a.push(yp1);
        y_a.push(yp2);
        y_a.push(yp3);
        {
            let pool_s = disjoint_pool(&all_no_hi, &[&k_126_mut, &[s_mut]]);
            sub.zero_test(&[], &k_126_mut, s_mut, &pool_s);
            sub.x(s_mut);
            let pool_y = disjoint_pool(&all_no_hi, &[&y_a, &[s_mut]]);
            sub.rot_left(&[s_mut], &y_a, 1, &pool_y);
            sub.ccx(s_mut, aux0_lo, y_a[0]);
            sub.ccx(s_mut, y_a[0], aux0_lo);
            sub.x(s_mut);
            sub.zero_test(&[], &k_126_mut, s_mut, &pool_s);
        }
        y_a.push(s_mut);
        y_a.push(aux0_lo);
        assert_eq!(y_a.len(), 256);
        pack_reduced_0clean(&mut sub, r_126_w, &mut y_a, &mut k_126_mut);
        // Align (y_a[256], k_126_mut[n-2], sign, l_lo[n-1]) -> (y_join_no_hi[255] ++ [r_reg[1]], r_reg[2..n], l_lo[n-2], l_lo[n-1])?
        // Careful: `hi` is in `y_join[255]` (`hi === 0` on A-Lo!), so CANNOT put `hi` inside `emit_controlled(!hi)`!
        // Put `Z_k[255]` in `r_reg[1]` (which is outside `y_join[0..255]` and becomes `hi` after `b.x(hi)` via 1 cswap!),
        // and put `0` in `l_lo[n-2], l_lo[n-1], r_reg[2..n]`!
        let mut cur_all = Vec::with_capacity(256 + n);
        cur_all.extend_from_slice(&y_a);
        cur_all.extend_from_slice(&k_126_mut);
        cur_all.push(sign);
        cur_all.push(l_lo[n - 1]);
        let mut tgt_all = Vec::with_capacity(256 + n);
        tgt_all.extend_from_slice(&y_join[0..255]);
        tgt_all.push(r_reg[1]); // temporarily holds Z_k[255] on A-Lo!
        tgt_all.extend_from_slice(&r_reg[2..n]);
        tgt_all.push(l_lo[n - 2]);
        tgt_all.push(l_lo[n - 1]);
        emit_perm_swaps(&mut sub, &cur_all, &tgt_all);

        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        b.x(hi);
    }
    mark_stage("S5_Lo_PackAlign", &mut b.rows, &mut prev_len);

    // ---- STAGE 5_HI (`A-Hi U B`: hi == 1): S5.1 -> clear hi -> pack_zk -> align! (Walk #2 ran unconditionally!) ----
    {
        let mut sub = Builder::new();
        sub.opt627 = true;
        {
            let aux0_hi = r_reg[n];
            let k_n = &r_reg[0..n];
            let toggle_2x_eq_n = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
                let pool = disjoint_pool(&all_no_hi, &[&l_lo, reg, &[tgt], en]);
                for i in 0..n - 1 { b.cx(l_lo[i + 1], reg[i]); }
                let mut z = Vec::with_capacity(n + 1);
                z.push(l_lo[0]);
                z.extend_from_slice(reg);
                b.zero_test(en, &z, tgt, &pool);
                for i in 0..n - 1 { b.cx(l_lo[i + 1], reg[i]); }
            };
            let toggle_2x_gt_n = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
                let pool = disjoint_pool(&all_no_hi, &[&l_lo, reg, &[tgt], en]);
                let mut cc = Vec::with_capacity(en.len() + 1);
                cc.extend_from_slice(en);
                cc.push(reg[n - 1]);
                b.mcx_dirty(&cc, tgt, &pool);
                b.x(reg[n - 1]);
                b.ttk_gt(&cc, &reg[0..n - 1], &l_lo[1..n], tgt, &pool);
                b.x(reg[n - 1]);
            };
            let pool = disjoint_pool(&all_no_hi, &[&l_lo, k_n, &[aux0_hi, sign]]);
            sub.cx(sign, aux0_hi);
            sub.zero_test(&[sign], k_n, aux0_hi, &pool);
            toggle_2x_eq_n(&mut sub, &[sign], k_n, aux0_hi);
            for &q in k_n { sub.cx(aux0_hi, q); }
            sub.ttk_ctrl_add(&[aux0_hi], &l_lo, k_n, None, &pool);
            sub.inc_dirty(&[aux0_hi], k_n, None, &pool);
            toggle_2x_eq_n(&mut sub, &[sign], k_n, aux0_hi);
            sub.zero_test(&[sign], k_n, aux0_hi, &pool);
            sub.cx(sign, aux0_hi);
            toggle_2x_gt_n(&mut sub, &[], k_n, sign);
            sub.zero_test(&[], k_n, sign, &pool);
        }
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
    }
    // Clear hi -> 0 on ALL 3 bands using l_lo[n - 1] | l_lo[n - 2] (l_lo === r on ALL 3 bands!):
    b.x(l_lo[n - 1]);
    b.x(l_lo[n - 2]);
    b.ccx(l_lo[n - 1], l_lo[n - 2], hi);
    b.x(hi);
    // On A-Lo (!l_lo[n-1] & !l_lo[n-2]): move Z_k[255] from r_reg[1] -> hi (now y_join[255] = Z_k[255], r_reg[1] = 0!)!
    mcswap(&mut b, &[l_lo[n - 1], l_lo[n - 2]], r_reg[1], hi, &all_wires);
    b.x(l_lo[n - 2]);
    b.x(l_lo[n - 1]);

    // Pack Z_k on Regime B (`l_lo[n - 1] == 1`) using pack_zk_hi_top1_621 (`255 + n` wires!):
    {
        let mut y_255: Vec<u16> = y_orig_251.clone();
        y_255.push(l_top);
        y_255.push(r_reg[n]);
        y_255.push(sign);
        y_255.push(hi);
        pack_zk_hi_top1_621(&mut b, l_lo[n - 1], &l_lo[0..n - 1], &y_255, &r_reg[0..n], &all_wires);
        // Align: y_255[254] (= hi) -> y_join[254] (= r_reg[0]), k_b[n-1] (= r_reg[n-1]) -> y_join[255] (= hi)!
        b.cswap(l_lo[n - 1], hi, r_reg[0]);
        b.cswap(l_lo[n - 1], hi, r_reg[n - 1]);
    }
    // Pack Z_k on Regime A-Hi (`!l_lo[n - 1] && l_lo[n - 2]`, where r_reg[n - 1] === 0 clean!):
    {
        let mut y_ahi: Vec<u16> = y_orig_251.clone();
        y_ahi.push(l_top);
        y_ahi.push(r_reg[n]);
        y_ahi.push(sign);
        y_ahi.push(hi);
        y_ahi.push(r_reg[n - 1]);
        // Direct 2-control pack_zk_hi_top1_mc on [!l_lo[n - 1], l_lo[n - 2]] (zero emit_controlled!)
        b.x(l_lo[n - 1]);
        let en_ahi = [l_lo[n - 1], l_lo[n - 2]];
        pack_zk_hi_top1_mc(&mut b, &en_ahi, &l_lo[0..n - 2], &y_ahi, &r_reg[0..n - 1], &all_wires);
        mcswap(&mut b, &en_ahi, hi, r_reg[0], &all_wires);
        mcswap(&mut b, &en_ahi, hi, r_reg[n - 1], &all_wires);
        b.x(l_lo[n - 1]);
    }
    mark_stage("S4B_S5_Hi_Pack", &mut b.rows, &mut prev_len);

    // ---- UNIFIED REJOIN: `r_w = r_w_join` (`n`), `y = y_join` (`256` = Z_k), `k_w = k_w_join` (`n - 1` = 0^{n-1})! ----
    let r_w = r_w_join;
    let y = y_join;
    let k_w = k_w_join;

    // ---- STAGE 6a (`S6a_Rr_621`): Compute R_r = (-P * Z_k) mod r into `k_full = [y[0], k_w[0..n-1]]`! ----
    {
        // Even r (!r_w[0]): k_w = R_half, y[0] === R_r[0] already!
        b.x(r_w[0]);
        horner_even_half_0clean(&mut b, &[r_w[0]], &k_w, &y[1..256], y[0], &r_w[1..n], false, &prime, &all_wires);
        b.x(r_w[0]);
        // Odd r (r_w[0]): consume y[0] into k_odd = k_w ++ [y[0]], then rot_right by 1 -> k_full = [y[0], k_w]!
        horner_consume_lsb_odd_0clean(&mut b, &[r_w[0]], &k_w, &y[1..256], y[0], &r_w, &all_wires);
        let mut k_odd = Vec::with_capacity(n);
        k_odd.extend_from_slice(&k_w);
        k_odd.push(y[0]);
        let pool_rot = disjoint_pool(&all_wires, &[&k_odd, &[r_w[0]]]);
        b.rot_right(&[r_w[0]], &k_odd, 1, &pool_rot);
    }
    mark_stage("S6a_Rr_621", &mut b.rows, &mut prev_len);

    // ---- STAGE 6b: `Hmr(y[1..4])` -> 3 clean wires `[sign_s6, aux_s6, hi_s6]`, Walk #3, phase repay, Walk #4, restore `y[0..4]`! ----
    {
        let mut k_full = Vec::with_capacity(n);
        k_full.push(y[0]);
        k_full.extend_from_slice(&k_w);

        let sign_s6 = y[1];
        let aux_s6 = y[2];
        let hi_s6 = y[3];
        b.hmr(sign_s6, m_s6b[0]);
        b.hmr(aux_s6, m_s6b[1]);
        b.hmr(hi_s6, m_s6b[2]);
        // hi_s6 = r_w[n-1] | r_w[n-2] (0 on A-Lo, 1 on A-Hi U B)
        b.x(r_w[n - 1]);
        b.x(r_w[n - 2]);
        b.x(hi_s6);
        b.ccx(r_w[n - 1], r_w[n - 2], hi_s6);
        b.x(r_w[n - 2]);
        b.x(r_w[n - 1]);

        let mut r3 = Vec::with_capacity(n + 1);
        r3.extend_from_slice(&k_full);
        r3.push(aux_s6);
        let loan = disjoint_pool(&all_wires, &[&r_w, &r3, &[sign_s6, hi_s6]]);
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
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_fwd, &[], |kind, a, bc, t| match kind {
            0 => b.x(t), 1 => b.cx(bc, t), 2 => b.ccx(a, bc, t), _ => unreachable!(),
        })
        .expect("S6b_Walk3");
        mark_stage("S6b_Walk3", &mut b.rows, &mut prev_len);

        if !omit_ms1_mutant {
            // m_s1 on !r3[1] (A-Lo & B2..B5b); m_s1_b1_odd on r3[1] (ALL of B1: both odd & even r'!):
            b.x(r3[1]);
            b.cz_via_dirty(r3[1], sign_s6, m_s1, d0_ctrl);
            b.x(r3[1]);
            b.cz_via_dirty(r3[1], sign_s6, m_s1_b1_odd, d0_ctrl);
        }
        // A-Lo (!hi_s6): compress r_w[m_fin - 1] === 0 -> r_w[n - 1], repay (-1)^{<g * u_pos, m_gu[0..n-3]>}
        // using clean r3[0] === 0 as phase_product_624 `fire` on (r_w[0..n-1], r3[1..=n]), then uncompress!
        {
            let all_ph = all_wires_without(&all_wires, &[hi_s6, d0_ctrl]);
            let mut sub_3a0 = Builder::new();
            sub_3a0.opt627 = true;
            {
                let flag = r3[1]; // === 0 on A-Lo!
                for i in 2..(n - 1) {
                    if i == 2 {
                        sub_3a0.cx(r3[3], flag);
                    } else {
                        let pool_f = disjoint_pool(&all_ph, &[&r3[3..=i + 1], &[flag]]);
                        sub_3a0.zero_test(&[r3[i + 1]], &r3[3..i + 1], flag, &pool_f);
                    }
                    sub_3a0.cswap(flag, r_w[i], r_w[i + 1]);
                }
                let pool_end = disjoint_pool(&all_ph, &[&r3[3..n], &[flag]]);
                sub_3a0.x(flag);
                sub_3a0.zero_test(&[], &r3[3..n], flag, &pool_end);
            }
            let mut sub_ph = Builder::new();
            sub_ph.opt627 = false;
            let mut m_gu_pad = m_gu.clone();
            while m_gu_pad.len() < n - 1 {
                m_gu_pad.push(m_gu[n - 4] + 1 + (m_gu_pad.len() - (n - 3)) as u16);
            }
            phase_product_624(&mut sub_ph, &r_w[0..n - 1], &r3[1..=n], &m_gu_pad, &all_ph, r3[0]);
            b.x(hi_s6);
            emit_controlled(&mut b, hi_s6, d0_ctrl, &sub_3a0.rows);
            emit_phase_gated(&mut b, hi_s6, d0_ctrl, &sub_ph.rows, m_gu_pad[n - 3], m_gu_pad[n - 2] + 1);
            let rev_3a0: Vec<Row> = sub_3a0.rows.iter().rev().copied().collect();
            emit_controlled(&mut b, hi_s6, d0_ctrl, &rev_3a0);
            b.x(hi_s6);
        }
        // A-Hi U B (hi_s6 == 1): repay ALL u_pos bits directly from r_w[n - 1 - j] using clean cache_s6 = r3[0] === 0!
        let cache_s6 = r3[0];
        {
            // 1. m_b_u0: ALL B2/B3a/B4a/B5a/B5b (`!r3[1] && r3[2..n] != 0`) -> r_w[n - 1] (= u_pos[0])!
            {
                let p_z = disjoint_pool(&all_wires, &[&r3[1..n], &[hi_s6, cache_s6, r_w[n - 1], d0_ctrl]]);
                b.x(r3[1]);
                b.ccx(hi_s6, r3[1], cache_s6);
                b.zero_test(&[hi_s6, r3[1]], &r3[2..n], cache_s6, &p_z);
                b.cz_via_dirty(cache_s6, r_w[n - 1], m_b_u0, d0_ctrl);
                b.zero_test(&[hi_s6, r3[1]], &r3[2..n], cache_s6, &p_z);
                b.ccx(hi_s6, r3[1], cache_s6);
                b.x(r3[1]);
            }
            //    - B2 (m_fin == 2: !r3[1] & r3[2]): r_w[3] (= u_pos[n - 4]) -> m_b2_n4!
            {
                let p_z = disjoint_pool(&all_wires, &[&[hi_s6, r3[1], r3[2], cache_s6, r_w[3], d0_ctrl]]);
                b.x(r3[1]);
                b.mcx_dirty(&[hi_s6, r3[1], r3[2]], cache_s6, &p_z);
                b.cz_via_dirty(cache_s6, r_w[3], m_b2_n4, d0_ctrl);
                b.mcx_dirty(&[hi_s6, r3[1], r3[2]], cache_s6, &p_z);
                b.x(r3[1]);
            }
            // 2. m_b234_n5 (`u_pos[n - 5] = r_w[4]`): m_fin in {2, 3} ONLY (`!r3[1] & (r3[2] | r3[3])`)!
            {
                let p_z = disjoint_pool(&all_wires, &[&r3[1..=3], &[hi_s6, cache_s6, r_w[4], d0_ctrl]]);
                b.x(r3[1]);
                b.ccx(hi_s6, r3[1], cache_s6);
                b.zero_test(&[hi_s6, r3[1]], &r3[2..=3], cache_s6, &p_z);
                b.cz_via_dirty(cache_s6, r_w[4], m_b234_n5, d0_ctrl);
                b.zero_test(&[hi_s6, r3[1]], &r3[2..=3], cache_s6, &p_z);
                b.ccx(hi_s6, r3[1], cache_s6);
                b.x(r3[1]);
            }
            // 3. m_b1_top[0..4] (`u_pos[n-5..n-1] = r_w[4, 3, 2, 1]`): m_fin == 1 <=> r3[1] == 1!
            b.cz_via_dirty(r3[1], r_w[4], m_b1_top[0], d0_ctrl);
            b.cz_via_dirty(r3[1], r_w[3], m_b1_top[1], d0_ctrl);
            b.cz_via_dirty(r3[1], r_w[2], m_b1_top[2], d0_ctrl);
            b.cz_via_dirty(r3[1], r_w[1], m_b1_top[3], d0_ctrl);

            // 4. m_gu[1] (`u_pos[1] = r_w[n - 2]`):
            //    (a) m_fin >= 2 && k_fin >= 3 (`!r3[1] && r3[2..n-1] != 0`)
            {
                let p_z = disjoint_pool(&all_wires, &[&r3[1..n - 1], &[hi_s6, cache_s6, r_w[n - 2], d0_ctrl]]);
                b.x(r3[1]);
                b.ccx(hi_s6, r3[1], cache_s6);
                b.zero_test(&[hi_s6, r3[1]], &r3[2..n - 1], cache_s6, &p_z);
                b.cz_via_dirty(cache_s6, r_w[n - 2], m_gu[1], d0_ctrl);
                b.zero_test(&[hi_s6, r3[1]], &r3[2..n - 1], cache_s6, &p_z);
                b.ccx(hi_s6, r3[1], cache_s6);
                b.x(r3[1]);
            }
            //    (b) B1 && r' EVEN (`r3[1] == 1 && r3[n] == 0`):
            {
                b.x(r3[n]);
                b.ccx(r3[1], r3[n], cache_s6);
                b.cz_via_dirty(cache_s6, r_w[n - 2], m_gu[1], d0_ctrl);
                b.ccx(r3[1], r3[n], cache_s6);
                b.x(r3[n]);
            }
            // 5. m_gu[2..n-5] (`u_pos[j] = r_w[n - 1 - j]`):
            //    For j < n - 6: active iff j < k_fin - 1 <=> r3[1..=n-1-j] != 0.
            //    For j == n - 6: B5a (m_fin == 5) consumes u_pos[n-6] via horner_consume_msb, so active iff m_fin <= 4 <=> r3[1..=4] != 0!
            for j in 2..(n - 5) {
                let hi_end = if j == n - 6 { 4 } else { n - 1 - j };
                let p_z = disjoint_pool(&all_wires, &[&r3[1..=hi_end], &[hi_s6, cache_s6, r_w[n - 1 - j], d0_ctrl]]);
                b.cx(hi_s6, cache_s6);
                b.zero_test(&[hi_s6], &r3[1..=hi_end], cache_s6, &p_z);
                b.cz_via_dirty(cache_s6, r_w[n - 1 - j], m_gu[j], d0_ctrl);
                b.zero_test(&[hi_s6], &r3[1..=hi_end], cache_s6, &p_z);
                b.cx(hi_s6, cache_s6);
            }
        }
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
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_back, &[], |kind, a, bc, t| match kind {
            0 => b.x(t), 1 => b.cx(bc, t), 2 => b.ccx(a, bc, t), _ => unreachable!(),
        })
        .expect("S6b_Walk4");
        b.x(r_w[n - 1]);
        b.x(r_w[n - 2]);
        b.ccx(r_w[n - 1], r_w[n - 2], hi_s6);
        b.x(hi_s6);
        b.x(r_w[n - 2]);
        b.x(r_w[n - 1]);
        mark_stage("S6b_Walk4", &mut b.rows, &mut prev_len);

        // Restore y[0..4] and zero k_w[0..n-1] -> 0^{n-1}!
        s6b_restore_0123(&mut b, &r_w, &k_w, &y, &prime, &all_wires);

        // Repay y[1..4] phases and clear ALL private classical bits!
        if !omit_s6b_phase_mutant {
            b.z_cond(y[1], m_s6b[0]);
        }
        b.z_cond(y[2], m_s6b[1]);
        b.z_cond(y[3], m_s6b[2]);
        for off in 0..total_cl_bits {
            b.rows.push([4, bit0 + off, NONE, NONE]);
        }
        mark_stage("S6b_restore_0123", &mut b.rows, &mut prev_len);
    }

    // ---- STAGE 7 (`S7`): 3-band 0-clean `(r_w[n], Z_k[256], 0^{n-1}) -> (r_w[n], Z_out[256], 0^{n-1})`! ----
    // Band 1: ALL EVEN r (`r_w[0] == 0`, native single-control horner + VirtualAcc S7a + 0fire asym; emit_controlled ONLY on divide_reduced_0clean!):
    {
        b.x(r_w[0]);
        let en = [r_w[0]];
        let r_half = &r_w[1..n];
        let y0 = y[0];
        let y_hi = &y[1..256];
        let w_lo = r_half.len() - 1;
        let y_lo = &y_hi[..w_lo];
        let reg_lo = &k_w[..w_lo];

        // 1. Native controlled horner_even_half_0clean (0 emit_controlled!)
        horner_even_half_0clean(&mut b, &en, &k_w, y_hi, y0, r_half, false, &prime, &all_wires);

        // 2. Native S7a (`three_step_swap_s7a_even_half`):
        let xor_lo_ctrl = |b: &mut Builder, src: &[u16], dst: &[u16]| {
            let pool_cp = disjoint_pool(&all_wires, &[r_half, src, dst, &en]);
            let pass = |b: &mut Builder| {
                for i in 0..w_lo {
                    b.mcx_dirty(&[r_w[0], r_half[i + 1], src[i]], dst[i], &pool_cp);
                }
            };
            pass(b);
            b.dec_dirty(&[], r_half, None, &pool_cp);
            pass(b);
            b.inc_dirty(&[], r_half, None, &pool_cp);
        };
        {
            let pool_y = disjoint_pool(&all_wires, &[y_lo, &[y0, r_w[0]]]);
            mul_c_inplace_mod2m(&mut b, y_lo, &prime_secp_c_naf(), &pool_y);
            b.inc_dirty(&[y0], &y_lo[31..], None, &pool_y);
            b.inc_dirty(&[y0], &y_lo[9..], None, &pool_y);
            b.dec_dirty(&[y0], &y_lo[5..], None, &pool_y);
            b.inc_dirty(&[y0], &y_lo[3..], None, &pool_y);
            xor_lo_ctrl(&mut b, y_lo, &k_w);
            b.dec_dirty(&[y0], &y_lo[3..], None, &pool_y);
            b.inc_dirty(&[y0], &y_lo[5..], None, &pool_y);
            b.dec_dirty(&[y0], &y_lo[9..], None, &pool_y);
            b.dec_dirty(&[y0], &y_lo[31..], None, &pool_y);
            b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime_secp_c_naf(), &pool_y));
        }
        // k_w === 0 on odd r => asym_0fire_no_ov is exact identity on odd r without outer control!
        asym_0fire_no_ov(&mut b, &k_w, y_hi, 0, false, &all_wires);
        negate_mod_0clean(&mut b, &en, &k_w, r_half, &all_wires);
        {
            let mut va = VirtualAcc::new(&k_w);
            for _ in 0..255 { va.hlv(&mut b, &en, r_half, None, &all_wires); }
            va.finish(&mut b, &en, &all_wires);
        }
        adjust_even_0clean_ctrl(&mut b, &en, r_half, &k_w, None, false, &all_wires);
        {
            let mut va = VirtualAcc::new(&k_w);
            for &q in y_hi.iter().rev() { va.dbl(&mut b, &en, r_half, Some(q), &all_wires); }
            va.finish(&mut b, &en, &all_wires);
        }
        adjust_even_0clean_ctrl(&mut b, &en, r_half, &k_w, Some(y_lo), true, &all_wires);
        xor_lo_ctrl(&mut b, y_lo, &k_w);
        asym_0fire_no_ov(&mut b, &k_w, y_hi, 0, true, &all_wires);
        {
            let pool_r = disjoint_pool(&all_wires, &[reg_lo, &[y0, r_w[0]]]);
            mul_c_inplace_mod2m(&mut b, reg_lo, &prime_secp_c_naf(), &pool_r);
            b.inc_dirty(&[y0], &reg_lo[31..], None, &pool_r);
            b.inc_dirty(&[y0], &reg_lo[9..], None, &pool_r);
            b.dec_dirty(&[y0], &reg_lo[5..], None, &pool_r);
            b.inc_dirty(&[y0], &reg_lo[3..], None, &pool_r);
            xor_lo_ctrl(&mut b, reg_lo, y_lo);
            b.dec_dirty(&[y0], &reg_lo[3..], None, &pool_r);
            b.inc_dirty(&[y0], &reg_lo[5..], None, &pool_r);
            b.dec_dirty(&[y0], &reg_lo[9..], None, &pool_r);
            b.dec_dirty(&[y0], &reg_lo[31..], None, &pool_r);
            b.reverse(|b| mul_c_inplace_mod2m(b, reg_lo, &prime_secp_c_naf(), &pool_r));
        }

        // 3. S7b (`p2_long_div_even_half`): uncontrolled 0fire subtractions + native y0 C-sub + controlled divide_reduced_0clean!
        let c_u128 = 0x1_0000_03d1u128;
        let c_bits: Vec<usize> = (0..64).filter(|&i| (c_u128 >> i) & 1 != 0).collect();
        for &sh in &c_bits {
            asym_0fire_no_ov(&mut b, &k_w, y_hi, sh, true, &all_wires);
        }
        {
            let pool_y = disjoint_pool(&all_wires, &[y_hi, &[y0, r_w[0]]]);
            b.dec_dirty(&[r_w[0], y0], &y_hi[31..], None, &pool_y);
            b.dec_dirty(&[r_w[0], y0], &y_hi[9..], None, &pool_y);
            b.inc_dirty(&[r_w[0], y0], &y_hi[5..], None, &pool_y);
            b.dec_dirty(&[r_w[0], y0], &y_hi[3..], None, &pool_y);
        }
        let _all_no_ev = all_wires_without(&all_wires, &[r_w[0], d0_ctrl]);
        let mut sub = Builder::new();
        sub.opt627 = true;
        let mut y_rot = Vec::with_capacity(256);
        y_rot.extend_from_slice(y_hi);
        y_rot.push(y0);
        let mut k_cur = k_w.to_vec();
        divide_reduced_0clean(&mut sub, r_half, &mut y_rot, &mut k_cur);
        let mut cur = Vec::with_capacity(256 + k_w.len());
        cur.extend_from_slice(&y_rot);
        cur.extend_from_slice(&k_cur);
        let mut tgt = Vec::with_capacity(256 + k_w.len());
        tgt.extend_from_slice(&y);
        tgt.extend_from_slice(&k_w);
        emit_perm_swaps(&mut sub, &cur, &tgt);
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(&mut b, r_w[0], d0_ctrl, &sub.rows);
        b.x(r_w[0]);
    }
    mark_stage("S7_Band1_AllEven", &mut b.rows, &mut prev_len);

    // Band 2: Regime A-Odd (`r_w[m] == 0 && r_w[0] == 1`): native odd-only horner + S7a + controlled S7b!
    {
        b.x(r_w[m]);
        let en = [r_w[m], r_w[0]];
        let all_no_ao = all_wires_without(&all_wires, &[r_w[m], r_w[0], d0_ctrl, d1_ctrl]);
        short_naf_odd_only_0clean_core(&mut b, &en, &k_w, &y, &r_w[0..m], &all_wires);
        {
            let mut sub_add = Builder::new();
            sub_add.opt627 = true;
            asym_0fire_no_ov(&mut sub_add, &k_w, &y, 0, false, &all_no_ao);
            emit_controlled2(&mut b, r_w[m], r_w[0], d0_ctrl, d1_ctrl, &sub_add.rows);
        }
        negate_mod_0clean(&mut b, &en, &k_w, &r_w[0..m], &all_wires);
        {
            let mut va = VirtualAcc::new(&k_w);
            for _ in 0..256 { va.hlv_odd(&mut b, &en, &r_w[0..m], None, false, &all_wires); }
            for &q in y.iter().rev() { va.dbl_odd(&mut b, &en, &r_w[0..m], Some(q), false, &all_wires); }
            va.finish(&mut b, &en, &all_wires);
        }
        {
            let mut sub_p2 = Builder::new();
            sub_p2.opt627 = true;
            asym_0fire_no_ov(&mut sub_p2, &k_w, &y, 0, true, &all_no_ao);
            let mut y_cur = y.clone();
            let mut k_cur = k_w.clone();
            p2_long_div_0clean(&mut sub_p2, &r_w[0..m], &mut y_cur, &mut k_cur, &prime, &all_no_ao);
            let mut cur = Vec::with_capacity(256 + m);
            cur.extend_from_slice(&y_cur);
            cur.extend_from_slice(&k_cur);
            let mut tgt = Vec::with_capacity(256 + m);
            tgt.extend_from_slice(&y);
            tgt.extend_from_slice(&k_w);
            emit_perm_swaps(&mut sub_p2, &cur, &tgt);
            crate::point_add::ymask::relay::factor_limb(&mut sub_p2.rows, 0);
            emit_controlled2(&mut b, r_w[m], r_w[0], d0_ctrl, d1_ctrl, &sub_p2.rows);
        }
        b.x(r_w[m]);
    }
    mark_stage("S7_Band2_RegAOdd", &mut b.rows, &mut prev_len);

    // Band 3: Regime B-Odd (`r_w[n - 1] == 1 && r_w[0] == 1`): 0-clean folded odd-r `horner + S7a + S7b`!
    // (Exact identity on BOTH RegA AND RegB-Even with zero outer emit_controlled!!)
    {
        let a_reg = &r_w[0..m];
        let b_reg = &k_w[0..m];
        let tag = r_w[m];
        // 1. Compute R_r into encode_regb(r, R_r):
        horner_odd_folded(&mut b, a_reg, b_reg, tag, &y, &all_wires);
        // 2. S7a Step 1: y += R_r
        folded_odd_add_sub_y(&mut b, a_reg, b_reg, tag, &y, 0, false, &all_wires);
        // 3. S7a Step 2: reg = -R_r mod r
        negate_mod_folded_odd(&mut b, &[], a_reg, b_reg, tag, &all_wires);
        // 4. S7a Step 3: FAST_S7 cuts 256 hlv + 256 dbl -> (256-m) hlv + add_mod_folded_odd(y[256-m..256]) + (256-m) dbl!
        if big4_i12_opt_enabled() {
            let bot_w = 256 - m;
            dec_mod_folded_odd(&mut b, &[d0_ctrl], a_reg, b_reg, tag, &all_wires);
            for _ in 0..bot_w {
                halve_mod_odd_folded(&mut b, a_reg, b_reg, tag, d0_ctrl, &all_wires);
            }
            inc_mod_folded_odd(&mut b, &[d0_ctrl], a_reg, b_reg, tag, &all_wires);
            if big4_i12_break() != 3 {
                add_mod_folded_odd(&mut b, a_reg, b_reg, tag, &y[bot_w..256], &all_wires);
            }
            for &yj in y[0..bot_w].iter().rev() {
                double_mod_odd_folded(&mut b, a_reg, b_reg, tag, yj, &all_wires);
            }
        } else {
            dec_mod_folded_odd(&mut b, &[d0_ctrl], a_reg, b_reg, tag, &all_wires);
            for _ in 0..256 {
                halve_mod_odd_folded(&mut b, a_reg, b_reg, tag, d0_ctrl, &all_wires);
            }
            inc_mod_folded_odd(&mut b, &[d0_ctrl], a_reg, b_reg, tag, &all_wires);
            for &yj in y.iter().rev() {
                double_mod_odd_folded(&mut b, a_reg, b_reg, tag, yj, &all_wires);
            }
        }
        // 5. S7a Step 4: y -= k -> Y_orig!
        folded_odd_add_sub_y(&mut b, a_reg, b_reg, tag, &y, 0, true, &all_wires);
        // 6. S7b Step 1: y -= k * C -> L!
        let c_u128 = 0x1_0000_03d1u128;
        let c_bits: Vec<usize> = (0..64).filter(|&i| (c_u128 >> i) & 1 != 0).collect();
        for &sh in &c_bits {
            folded_odd_add_sub_y(&mut b, a_reg, b_reg, tag, &y, sh, true, &all_wires);
        }
        // 7. S7b Step 2: full 256-step long division (entry rem = k != 0 on RegB-Odd).
        for &yj in y.iter().rev() {
            step_div_folded_odd(&mut b, a_reg, b_reg, tag, yj, &all_wires);
        }
    }
    mark_stage("S7_Band3_RegBOdd", &mut b.rows, &mut prev_len);

    // ---- STAGE 7c: Restore physical wire positions (r, y_in, clean)! ----
    {
        let mut cur_phys = Vec::with_capacity(256 + n + m);
        cur_phys.extend_from_slice(&r_w);
        cur_phys.extend_from_slice(&y);
        cur_phys.extend_from_slice(&k_w);
        let mut tgt_phys = Vec::with_capacity(256 + n + m);
        tgt_phys.extend_from_slice(r);
        tgt_phys.extend_from_slice(y_in);
        tgt_phys.extend_from_slice(clean);
        emit_perm_swaps(&mut b, &cur_phys, &tgt_phys);
    }
    mark_stage("S7c_PermRestore", &mut b.rows, &mut prev_len);

    (b, sc)
}

#[cfg(test)]
mod tests_621 {
    use super::*;
    use crate::point_add::{cuts, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn p_secp() -> U256 {
        U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap()
    }

    fn mul_mod_p(a: U256, b: U256) -> U256 {
        let p = p_secp();
        let mut res = U256::ZERO;
        let mut cur = a % p;
        for i in 0..256 {
            if b.bit(i) {
                let (s, ov) = res.overflowing_add(cur);
                res = if ov || s >= p { s.wrapping_sub(p) } else { s };
            }
            let (d, ov) = cur.overflowing_add(cur);
            cur = if ov || d >= p { d.wrapping_sub(p) } else { d };
        }
        res
    }

    fn inv_mod_p(x: U256) -> U256 {
        let exp = p_secp() - U256::from(2u64);
        let mut base = x % p_secp();
        let mut res = U256::from(1u64);
        for i in 0..256 {
            if exp.bit(i) { res = mul_mod_p(res, base); }
            base = mul_mod_p(base, base);
        }
        res
    }

    fn canonical_621_wires_n(n: usize) -> (Vec<u16>, Vec<u16>, Vec<u16>, Vec<u16>) {
        let m = n - 1;
        let pass_len = 621 - 256 - n - m;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + m) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + m) as u16..(n + 256 + m + pass_len) as u16).collect();
        (r_w, y_w, clean_w, pass_w)
    }

    fn eval_div_621_batch(
        n: usize,
        rows: &[Row],
        seed: &[u8],
        inject_corners: bool,
    ) -> (usize, usize, usize, usize, usize) {
        let (r_w, y_w, clean_w, pass_w) = canonical_621_wires_n(n);
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << (n - 1);
        let top2 = U256::from(1u64) << (n - 2);
        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();

        let mut sim = Simulator::new(621, 65536, &mut xof_sim);
        let mut st = SimExecState::new();
        let mut exp_r = [U256::ZERO; 64];
        let mut exp_out = [U256::ZERO; 64];
        let mut init_pass = vec![0u64; pass_w.len()];
        for i in 0..pass_w.len() {
            let mut b8 = [0u8; 8];
            xof.read(&mut b8);
            init_pass[i] = u64::from_le_bytes(b8);
            sim.qubits[pass_w[i] as usize] = init_pass[i];
        }
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let (rv, yv) = loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                let mut yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                if inject_corners {
                    match lane {
                        0..=15 => { rv &= top2 - U256::from(1u64); } // A-Lo
                        16..=31 => { rv = (rv & (top2 - U256::from(1u64))) | top2; } // A-Hi
                        32 => { rv = top_bit + U256::from(15u64); } // B1 odd
                        33 => { rv = top_bit + U256::from(16u64); } // B1 even t=4
                        34 => { rv = top_bit + U256::from(32u64); } // B1 even t=5 (tests C mod 32 = 17!)
                        35 => { rv = top_bit + U256::from(18u64); } // B1 even t=1
                        36 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 g=2
                        37 => { rv = U256::from(3u64) * ((top_bit >> 1) - U256::from(5u64)); yv = (yv / U256::from(3u64)) * U256::from(3u64); } // B2/B3a g=3
                        38 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // B3a g=5
                        39 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(29u64)); yv = (yv / U256::from(9u64)) * U256::from(9u64); } // B4a g=9
                        40 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(31u64)); yv = (yv / U256::from(17u64)) * U256::from(17u64); } // B5a g=17
                        41 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(37u64)); yv = (yv / U256::from(33u64)) * U256::from(33u64); } // B5b g=33
                        42 => { rv = top_bit + U256::from(12345u64); yv = ((yv >> 1usize) / rv) * rv; } // r'=1
                        43 => { rv = top_bit + U256::from(12346u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 1usize); } // r'=2
                        _ => { rv |= top_bit; }
                    }
                }
                if rv >= U256::from(64u64) && yv < p - U256::from(3u64) * rv && yv >= rv * c_secp {
                    if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                    if (yv % rv).is_zero() && yv.bit(255) { continue; }
                    break (rv, yv);
                }
            };
            exp_r[lane] = rv;
            exp_out[lane] = mul_mod_p(yv, inv_mod_p(rv));
            for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
            for j in 0..256 { if yv.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
        }
        let mut op_buf = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            op_buf.clear();
            for &r in chunk { op_buf.push(row_to_op(r)); }
            sim.apply_chunk(&mut st, op_buf.iter());
        }
        let (mut vb, mut rb) = (0usize, 0usize);
        for lane in 0..64usize {
            let mut got_r = U256::ZERO;
            let mut got_y = U256::ZERO;
            for j in 0..n { if (sim.qubits[r_w[j] as usize] >> lane) & 1 != 0 { got_r.set_bit(j, true); } }
            for j in 0..256 { if (sim.qubits[y_w[j] as usize] >> lane) & 1 != 0 { got_y.set_bit(j, true); } }
            if got_y != exp_out[lane] {
                if vb < 8 { eprintln!("  [DIV621 FAIL n={n}] lane={lane:2} r={:#x} r_ok={} ph={}", exp_r[lane], got_r == exp_r[lane], (sim.phase >> lane) & 1); }
                vb += 1;
            }
            if got_r != exp_r[lane] { rb += 1; }
        }
        let anc = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
        let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
        let ph = sim.phase.count_ones() as usize;
        (vb, rb, anc, pd, ph)
    }

    #[test]
    fn test_i12_620_opt_breaks_and_offswitch() {
        use std::sync::atomic::Ordering;
        let n = 125usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 124) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 124) as u16..620u16).collect();

        BIG4_I12_OPT_OVERRIDE.store(1, Ordering::Relaxed);
        DEV_BIG4_I12_BREAK.store(0, Ordering::Relaxed);
        let (b_off, _) = emit_div_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let raw_off = b_off.rows.len();
        drop(b_off);
        let expected_parent = if crate::point_add::cuts_620_wire::relay_w3_fuse1_enabled()
            && crate::point_add::cuts_620_wire::relay_w3_b5_enabled()
        {
            154_503_566usize
        } else {
            155_350_689usize
        };
        eprintln!("[M] I12_620 OFF-SWITCH: raw_ops={raw_off} (parent={expected_parent})");
        assert_eq!(raw_off, expected_parent, "I12_620 off-switch did not reproduce parent!");

        BIG4_I12_OPT_OVERRIDE.store(2, Ordering::Relaxed);
        DEV_BIG4_I12_BREAK.store(0, Ordering::Relaxed);
        let (b_on, sc_on) = emit_div_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b_on.rows);
        eprintln!("[M] I12_620 ON: raw_ops={} delta={:+} ccx={} hmr={} max_q={}", cs.ops, cs.ops as i64 - raw_off as i64, cs.ccx, cs.hmr, cs.max_q.unwrap());
        for &(name, ops, ccx) in &sc_on.stages {
            eprintln!("    stage {name:20}: ops={ops:10} ccx={ccx:9}");
        }
        assert!(cs.max_q.unwrap() <= 619);

        let eval_620 = |rows: &[Row], seed: &[u8]| -> (usize, usize, usize, usize, usize) {
            let p = p_secp();
            let top_bit = U256::from(1u64) << (n - 1);
            let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
            let mut h = Shake256::default(); h.update(seed); let mut xof = h.finalize_xof();
            let mut hs = Shake256::default(); hs.update(seed); hs.update(b"-s"); let mut xof_sim = hs.finalize_xof();
            let mut sim = Simulator::new(620, 65536, &mut xof_sim);
            let mut st = SimExecState::new();
            let mut exp_r = [U256::ZERO; 64];
            let mut exp_out = [U256::ZERO; 64];
            let mut init_pass = vec![0u64; pass_w.len()];
            for i in 0..pass_w.len() {
                let mut b8 = [0u8; 8]; xof.read(&mut b8);
                init_pass[i] = u64::from_le_bytes(b8);
                sim.qubits[pass_w[i] as usize] = init_pass[i];
            }
            for lane in 0..64usize {
                let mask = 1u64 << lane;
                let (rv, yv) = loop {
                    let mut buf = [0u8; 64]; xof.read(&mut buf);
                    let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                    let mut yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                    let top2 = U256::from(1u64) << (n - 2);
                    match lane {
                        0..=7 => { rv &= top2 - U256::from(1u64); rv |= U256::from(1u64); } // A-Lo odd
                        8..=15 => { rv = (rv & (top2 - U256::from(1u64))) | top2; } // A-Hi (hits S3B B2!)
                        16..=31 => { rv |= top_bit; rv |= U256::from(1u64); } // RegB-Odd (hits S7 Band3 FAST_S7!)
                        32..=39 => { rv |= top_bit; rv &= !U256::from(1u64); } // RegB-Even (verifies Band3 identity!)
                        40 => { rv = U256::from(3u64) * ((top_bit >> 1) - U256::from(5u64)); yv = (yv / U256::from(3u64)) * U256::from(3u64); } // B3a
                        41 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(29u64)); yv = (yv / U256::from(9u64)) * U256::from(9u64); } // B4a
                        42 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(31u64)); yv = (yv / U256::from(17u64)) * U256::from(17u64); } // B5a
                        _ => { rv |= top_bit; }
                    }
                    if rv < U256::from(64u64) || yv.is_zero() { continue; }
                    break (rv, yv);
                };
                exp_r[lane] = rv;
                exp_out[lane] = mul_mod_p(yv, inv_mod_p(rv));
                for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
                for j in 0..256 { if yv.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
            }
            let mut op_buf = Vec::with_capacity(65536);
            for ch in rows.chunks(65536) {
                op_buf.clear();
                for &r in ch { op_buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            let (mut vb, mut rb) = (0usize, 0usize);
            for lane in 0..64usize {
                let (mut gr, mut gy) = (U256::ZERO, U256::ZERO);
                for j in 0..n { if (sim.qubits[r_w[j] as usize] >> lane) & 1 != 0 { gr.set_bit(j, true); } }
                for j in 0..256 { if (sim.qubits[y_w[j] as usize] >> lane) & 1 != 0 { gy.set_bit(j, true); } }
                if gr != exp_r[lane] { rb += 1; }
                if gy != exp_out[lane] {
                    if vb < 12 { eprintln!("  [I12_620 FAIL] lane={lane:2} r={:#x} r_ok={} ph={}", exp_r[lane], gr==exp_r[lane], (sim.phase>>lane)&1); }
                    vb += 1;
                }
            }
            let anc = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
            let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
            let ph = sim.phase.count_ones() as usize;
            (vb, rb, anc, pd, ph)
        };

        let res_clean = eval_620(&b_on.rows, b"i12-opt-clean-corners");
        eprintln!("[M] I12_620 ON CORNERS: res={:?}", res_clean);
        assert_eq!(res_clean, (0, 0, 0, 0, 0), "I12_620 ON corners FAILED!");
        drop(b_on);

        for brk in 1..=3u8 {
            DEV_BIG4_I12_BREAK.store(brk, Ordering::Relaxed);
            let (bb, _) = emit_div_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let res = eval_620(&bb.rows, b"i12-opt-brk");
            let errs = res.0 + res.1 + res.2 + res.3 + res.4;
            eprintln!("[M] I12_BREAK_{brk}: caught={} res={:?}", errs > 0, res);
            assert!(errs > 0, "I12 break control {brk} was NOT caught!");
        }
        DEV_BIG4_I12_BREAK.store(0, Ordering::Relaxed);
        BIG4_I12_OPT_OVERRIDE.store(0, Ordering::Relaxed);
        eprintln!("[M] I12_620_OPT_CERT: 100% PASS (off-switch + 64 corners + 3/3 breaks caught!)");
    }

    #[test]
    fn test_div_621_all_n_cert() {
        for n in [127usize, 128usize, 129usize] {
            let (r_w, y_w, clean_w, pass_w) = canonical_621_wires_n(n);
            let (mut b, sc) = emit_div_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let cs = cuts::piece_stats(&b.rows);
            let max_q = cs.max_q.expect("non-empty div_621");
            assert!(max_q <= 620, "DIV_621 n={n} max_q={max_q} > 620!");
            let (vb, rb, anc, pd, ph) = eval_div_621_batch(n, &b.rows, format!("div621-n{n}-clean-v1").as_bytes(), true);
            eprintln!(
                "[M] DIV_P0B_621_N{n} 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={vb}/64 r_bad={rb} anc={anc} pd={pd} ph={ph}",
                cs.ops, cs.ccx, cs.hmr
            );
            for (name, ops, ccx) in &sc.stages {
                eprintln!("    stage {name:20}: ops={ops:10} ccx={ccx:10}");
            }
            assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "DIV_621 n={n} clean FAILED!");

            // Firing value poison control (in-place push/pop, zero clone):
            b.rows.push([6, y_w[0], NONE, NONE]);
            let (vvb, _, _, _, _) = eval_div_621_batch(n, &b.rows, format!("div621-n{n}-valpoison-v1").as_bytes(), true);
            b.rows.pop();
            eprintln!("[M] DIV_P0B_621_N{n} VALUE-POISON: val_bad={vvb}/64");
            assert_eq!(vvb, 64, "DIV_621 n={n} value poison MUST fire!");

            // POST621 post-pass check (while b is live, then drop b before mutants!):
            {
                use crate::circuit::OperationType;
                use crate::point_add::cuts_628_wire::AlgebraSink;
                use crate::point_add::post_pass::{set_pp_ops_clean, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
                use crate::point_add::row_a_post::almond_post::OpFoldSink;
                set_pp_ops_clean(true);
                let mut prefix: Vec<Row> = Vec::with_capacity(512);
                for i in 0..256u16 { prefix.push([2, 0, i, NONE]); }
                for i in 0..256u16 { prefix.push([2, 1, 256 + i, NONE]); }
                let (mut post_ops, mut post_ccx, mut post_max_q) = (0usize, 0usize, 0u16);
                {
                    let mut fold = OpFoldSink::new(|op: &crate::circuit::Op| {
                        post_ops += 1;
                        if matches!(op.kind, OperationType::CCX | OperationType::CCZ) { post_ccx += 1; }
                        if matches!(
                            op.kind,
                            OperationType::X | OperationType::Z | OperationType::CX | OperationType::CZ
                                | OperationType::Hmr | OperationType::CCX | OperationType::CCZ
                        ) {
                            for &q in &[op.q_target, op.q_control1, op.q_control2] {
                                if q != crate::circuit::NO_QUBIT && (q.0 as u16) > post_max_q {
                                    post_max_q = q.0 as u16;
                                }
                            }
                        }
                    });
                    let mut tail = TailSchnSwpSink::new_default(|rows: &[Row]| fold.push_rows(rows));
                    let mut alg = AlgebraSink::new(621, |rows: &[Row]| tail.push_slice(rows));
                    let mut sp_cfg = StreamPostConfig::default();
                    sp_cfg.max_width = 621;
                    sp_cfg.log = false;
                    let mut pp = StreamPostPass::new(sp_cfg, |rows: &[Row]| alg.push_slice(rows));
                    pp.push_slice(&prefix);
                    pp.push_row([15, 768, NONE, NONE]);
                    pp.enter_body_scope();
                    pp.push_slice(&b.rows);
                    pp.enter_finish_scope();
                    pp.push_row([16, 768, NONE, NONE]);
                    pp.finish();
                    alg.finish();
                    tail.finish();
                    fold.finish();
                }
                set_pp_ops_clean(false);
                let body_ops = post_ops.saturating_sub(514);
                eprintln!("[M] DIV_P0B_621_N{n} POST621: post_ops={body_ops} post_ccx={post_ccx} post_max_q={post_max_q}");
                assert!(post_max_q <= 620, "DIV_621 n={n} POST621 max_q={post_max_q} > 620!");
            }
            drop(b);

            // Firing phase poison controls (each dropped immediately after eval -> peak 1x RAM!):
            {
                let (bp, _) = emit_div_621_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
                let (pvb, prb, panc, ppd, pph) = eval_div_621_batch(n, &bp.rows, format!("div621-n{n}-poison-v1").as_bytes(), true);
                eprintln!("[M] DIV_P0B_621_N{n} PHASE-POISON(m_s1): val_bad={pvb} ph={pph}/64");
                assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
                assert!(pph > 0, "DIV_621 n={n} m_s1 poison MUST fire!");
            }
            {
                let (bs6, _) = emit_div_621_impl(&r_w, &y_w, &clean_w, &pass_w, 60_000, false, true);
                let (_, _, _, _, sph) = eval_div_621_batch(n, &bs6.rows, format!("div621-n{n}-s6bpoison-v1").as_bytes(), true);
                eprintln!("[M] DIV_P0B_621_N{n} PHASE-POISON(s6b): ph={sph}/64");
                assert!(sph > 0, "DIV_621 n={n} s6b poison MUST fire!");
            }
        }
    }

    #[test]
    fn test_div_621_all_n_4096_shots() {
        for n in [127usize, 128usize, 129usize] {
            let (r_w, y_w, clean_w, pass_w) = canonical_621_wires_n(n);
            let (b, _) = emit_div_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let cs = cuts::piece_stats(&b.rows);
            let max_q = cs.max_q.expect("non-empty div_621");
            assert!(max_q <= 620);
            let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0, 0, 0, 0, 0);
            for batch in 0..64usize {
                let tag = format!("div621-n{n}-4096-b{batch:03}");
                let (vb, rb, anc, pd, ph) = eval_div_621_batch(n, &b.rows, tag.as_bytes(), false);
                tvb += vb;
                trb += rb;
                tanc += anc;
                tpd += pd;
                tph += ph;
            }
            eprintln!(
                "[M] DIV_P0B_621_N{n} 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={tvb}/4096 r_bad={trb} anc={tanc} pd={tpd} ph={tph}",
                cs.ops, cs.ccx, cs.hmr
            );
            assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0), "DIV_621 n={n} 4096-shot FAILED!");
        }
    }
}
