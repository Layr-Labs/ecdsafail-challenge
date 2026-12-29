//! Exact `Q = 620` (`max_q <= 619`, `C = n - 4`, `n = 131`) Big-4 modular division & DIV-dual multiplication primitives.
//!
//! Architecture for `n = 131, C = 127` (`r[131], y[256], clean[127], pass[106] = 620` qubits):
//! - **31-band `g_band` 100%-unfolded `S7_620` (`|r, Z_k, 0^{n-4}> <-> |r, Y_in, 0^{n-4}>`):**
//!   - Uses 1-sweep `gated_reduce_const_top_cin` + zero-rot `VirtualAccConst` + `extend_c_624` (`short_naf`!).
//!   - Exploits secp256k1 `C = 0x1_0000_03d1 === 1 (mod 16)` (`16 | (P + 1)`), partitioning ALL `0 < r < 2^n` into
//!     30 odd-modulus bands (`t_shift = 0..=3`) + 1 `16 | r` band, ZERO folding, ZERO `Hmr`!
//! - **`divide_reduced_620_r256`:** 8 zero-gate shifts (`r >= 256`), leaving `y_orig[248]`, `r_lo[131]`, and 4 clean wires.

#![allow(dead_code)]

use super::div_622::{
    adjust_even_0clean_ctrl, all_wires_without, asym_0fire_no_ov, divide_reduced_0clean,
    emit_controlled, negate_mod_0clean, VirtualAcc,
};
use super::*;

/// Pillar A4 compile-time default-on switch: Half-PP + cached-Pr exact upgrade for `I4_620` (`S6b_restore_0to6`) & Big-4 `Q=620/619`.
pub const LEVER_BIG4_HALFPP_620: bool = true;
/// Runtime override (`0` = env/default, `1` = force OFF reproducing parent, `2` = force ON).
pub static BIG4_HALFPP_620_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
/// Fault-injection break control for `LEVER_BIG4_HALFPP_620`:
/// `0` = exact, `1` = omit `copy_known_low7` in Case A (`r < 2^62`), `2` = omit `y[0..7]` cswap in `B-t0`, `3` = omit `run_shared_pingpong_halfpp_gen` in `B-div16`.
pub static DEV_BIG4_HALFPP_620_BREAK: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[inline]
pub fn big4_halfpp_620_enabled() -> bool {
    match BIG4_HALFPP_620_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    match std::env::var("DEV_BIG4_HALFPP_620").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => LEVER_BIG4_HALFPP_620,
    }
}

#[inline]
pub fn big4_halfpp_620_break() -> u8 {
    let r = DEV_BIG4_HALFPP_620_BREAK.load(std::sync::atomic::Ordering::Relaxed);
    if r != 0 { return r; }
    match std::env::var("DEV_BIG4_HALFPP_620_BREAK") {
        Ok(s) => s.trim().parse::<u8>().unwrap_or(0),
        Err(_) => 0,
    }
}

/// Patch 18 (`[clean=125]`) default-on lever switch: Zero-`extend_c` 1/2-chunk C-NAF `horner_s7` +
/// single-pass `toggle_lt_reg_asym` + 1-sweep `ctrl_asym_sub_0clean(dst_hi=1)` + fused `toggle_lt_const_r_odd` +
/// modular NAF `ctrl_sub_const_small` + complementary `lt_const`!
pub const LEVER_BIG4_S7_FAST_NAF: bool = true;

#[inline]
pub fn big4_s7_fast_naf_enabled() -> bool {
    if let Ok(v) = std::env::var("DEV_BIG4_S7_FAST_NAF") {
        let v = v.trim();
        if v == "0" || v.eq_ignore_ascii_case("false") { return false; }
        if v == "1" || v.eq_ignore_ascii_case("true") { return true; }
    }
    LEVER_BIG4_S7_FAST_NAF
}

/// Fault-injection break controls for `LEVER_BIG4_S7_FAST_NAF`:
/// `1` = flip `2^6` NAF sign in `horner_s7`, `2` = drop `rem[s]` X guard in `toggle_lt_reg_asym`,
/// `3` = flip `+2^j` NAF sign in `ctrl_sub_const_small`, `4` = drop `1^` flip in complementary `lt_const`.
#[inline]
pub fn big4_s7_fast_naf_break() -> u8 {
    std::env::var("DEV_BIG4_S7_FAST_NAF_BREAK")
        .ok()
        .and_then(|s| s.trim().parse::<u8>().ok())
        .unwrap_or(0)
}

#[derive(Copy, Clone)]
enum CarryIn620 {
    Zero,
    One,
    Wire(u16),
}

// =========================================================================
// 1. FAST 1-SWEEP CONSTANT-TOP `gated_reduce` + ZERO-ROT `VirtualAccConst`
// =========================================================================

fn ctrl_dec_via_dirty_toggle<F: Fn(&mut Builder, u16)>(
    b: &mut Builder,
    dst_hi: &[u16],
    bout: Option<u16>,
    d: u16,
    toggle_cond: F,
    pool: &[u16],
) {
    if dst_hi.is_empty() {
        return;
    }
    for &q in dst_hi {
        b.cx(d, q);
    }
    toggle_cond(b, d);
    b.dec_dirty(&[d], dst_hi, bout, pool);
    toggle_cond(b, d);
    b.inc_dirty(&[d], dst_hi, bout, pool);
    for &q in dst_hi {
        b.cx(d, q);
    }
}

fn ctrl_sub_const_small(
    b: &mut Builder,
    ctrls: &[u16],
    dst: &[u16],
    val: usize,
    bout: Option<u16>,
    pool: &[u16],
) {
    let k = dst.len();
    debug_assert!(k >= 1 && k <= 6 && val < (1 << k));
    if val == 0 {
        return;
    }
    if big4_s7_fast_naf_enabled() && bout.is_none() {
        let mut u = val & ((1usize << k) - 1);
        for j in 0..k {
            if (u & 1) == 0 {
                u >>= 1;
            } else if j == k - 1 {
                b.dec_dirty(ctrls, &dst[j..], None, pool);
                u = 0;
            } else if (u & 3) == 3 {
                if big4_s7_fast_naf_break() == 3 {
                    b.dec_dirty(ctrls, &dst[j..], None, pool);
                } else {
                    b.inc_dirty(ctrls, &dst[j..], None, pool);
                }
                u = (u + 1) >> 1;
            } else {
                b.dec_dirty(ctrls, &dst[j..], None, pool);
                u = (u - 1) >> 1;
            }
        }
        return;
    }
    for j in 0..k {
        if (val >> j) & 1 != 0 {
            b.dec_dirty(ctrls, &dst[j..], bout, pool);
        }
    }
}

fn ctrl_add_const_small(
    b: &mut Builder,
    ctrls: &[u16],
    dst: &[u16],
    val: usize,
    cout: Option<u16>,
    pool: &[u16],
) {
    b.reverse(|b| ctrl_sub_const_small(b, ctrls, dst, val, cout, pool));
}

pub(super) fn ctrl_asym_sub_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    src: &[u16],
    dst: &[u16],
    sh: usize,
    bout: Option<u16>,
    all_wires: &[u16],
) {
    let m = src.len();
    let dlen = dst.len();
    if sh >= dlen || m == 0 {
        return;
    }
    let use_m = m.min(dlen - sh);
    let src_s = &src[..use_m];
    let dst_lo = &dst[sh..sh + use_m];
    let dst_hi = &dst[sh + use_m..];
    let excl_b: Vec<u16> = bout.into_iter().collect();
    let pool = disjoint_pool(all_wires, &[ctrls, src_s, dst, &excl_b]);
    if dst_hi.is_empty() {
        b.ttk_ctrl_sub(ctrls, src_s, dst_lo, bout, &pool);
        return;
    }
    if bout.is_none() && dst_hi.len() == 1 && big4_s7_fast_naf_enabled() {
        b.ttk_ctrl_sub(ctrls, src_s, dst_lo, Some(dst_hi[0]), &pool);
        return;
    }
    let d = pool[0];
    let p_rest = &pool[1..];
    b.ttk_ctrl_sub(ctrls, src_s, dst_lo, None, p_rest);
    ctrl_dec_via_dirty_toggle(
        b,
        dst_hi,
        bout,
        d,
        |b, tgt| {
            b.xs(dst_lo);
            b.ttk_lt(ctrls, dst_lo, src_s, tgt, p_rest);
            b.xs(dst_lo);
        },
        p_rest,
    );
}

pub(super) fn ctrl_asym_add_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    src: &[u16],
    dst: &[u16],
    sh: usize,
    cout: Option<u16>,
    all_wires: &[u16],
) {
    b.reverse(|b| ctrl_asym_sub_0clean(b, ctrls, src, dst, sh, cout, all_wires));
}

fn ctrl_sub_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    bout: Option<u16>,
    all_wires: &[u16],
) {
    let w = rem.len();
    debug_assert_eq!(w, 1 + r_mid.len() + top_bits);
    let excl_b: Vec<u16> = bout.into_iter().collect();
    let pool = disjoint_pool(all_wires, &[ctrls, rem, r_mid, &excl_b]);
    b.dec_dirty(ctrls, rem, bout, &pool);
    ctrl_asym_sub_0clean(b, ctrls, r_mid, &rem[1..w], 0, bout, all_wires);
    if top_bits > 0 && top_val > 0 {
        let p_top = disjoint_pool(all_wires, &[ctrls, &rem[w - top_bits..w], &excl_b]);
        ctrl_sub_const_small(b, ctrls, &rem[w - top_bits..w], top_val, bout, &p_top);
    }
}

fn ctrl_add_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    cout: Option<u16>,
    all_wires: &[u16],
) {
    b.reverse(|b| ctrl_sub_const_r_odd(b, ctrls, rem, r_mid, top_bits, top_val, cout, all_wires));
}

/// 1-sweep Iron-Law-safe `TTK` compare-and-subtract for `r_h = r_mid + (top_val << m)` (`0 <= top_bits <= 4`):
/// `f_new = f_old ^ (all(ctrls) & [x < r_h + cin])`, and if `all(ctrls) && !f_new`: `x <- (x - r_h - cin) mod 2^{m + top_bits}`!
fn gated_reduce_const_top_cin(
    b: &mut Builder,
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    x: &[u16],
    f: u16,
    ctrls: &[u16],
    cin: CarryIn620,
    pool: &[u16],
) {
    let m = r_mid.len();
    let k = m - 1;
    debug_assert!(k > 0 && x.len() == m + top_bits && top_bits <= 6 && !ctrls.is_empty());
    let x_lo = &x[0..m];
    let x_top = &x[m..m + top_bits];
    let d = pool[0];
    let d_c = pool[1];
    let p_d = &pool[2..];

    let mut c_f = Vec::with_capacity(ctrls.len() + 1);
    c_f.extend_from_slice(ctrls);
    c_f.push(f);

    if top_bits == 0 {
        // Standard `gated_reduce_many_622_cin` verbatim (zero top bits!):
        let mut c_ak = Vec::with_capacity(ctrls.len() + 1);
        c_ak.extend_from_slice(ctrls);
        c_ak.push(r_mid[k]);
        let mut c_xak = Vec::with_capacity(ctrls.len() + 2);
        c_xak.extend_from_slice(&c_ak);
        c_xak.push(x_lo[k]);

        b.xs(x_lo);
        for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
        b.mcx_dirty(&c_ak, f, p_d);
        for i in (1..k).rev() { b.cx(r_mid[i], r_mid[i + 1]); }
        b.cx(r_mid[0], r_mid[1]);
        match cin {
            CarryIn620::Zero => {}
            CarryIn620::One => b.x(r_mid[0]),
            CarryIn620::Wire(cw) => b.cx(cw, r_mid[0]),
        }
        for i in 0..k { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
        b.mcx_dirty(&c_xak, f, p_d);
        b.x(f);
        for i in 0..=k {
            b.ccx(d, r_mid[i], x_lo[i]);
            b.cx(d, x_lo[i]);
        }
        b.mcx_dirty(&c_f, d, p_d);
        b.ccx(d, r_mid[k], x_lo[k]);
        for i in (0..k).rev() {
            b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]);
            b.ccx(d, r_mid[i], x_lo[i]);
        }
        b.mcx_dirty(&c_f, d, p_d);
        for &v in x_lo { b.cx(d, v); }
        b.x(f);
        match cin {
            CarryIn620::Zero => {}
            CarryIn620::One => b.x(r_mid[0]),
            CarryIn620::Wire(cw) => b.cx(cw, r_mid[0]),
        }
        b.cx(r_mid[0], r_mid[1]);
        for i in 1..k { b.cx(r_mid[i], r_mid[i + 1]); }
        for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
        b.xs(x_lo);
        return;
    }

    if top_bits == 1 && top_val == 1 {
        // 1-sweep exact top-bit-1 TTK reduction (zero extra `ttk_lt` comparator!):
        let xt = x_top[0];
        let p_t = &pool[1..];
        let mut c_t_rk = Vec::with_capacity(ctrls.len() + 2);
        c_t_rk.extend_from_slice(ctrls);
        c_t_rk.push(xt);
        c_t_rk.push(r_mid[k]);
        let mut c_t_xrk = c_t_rk.clone();
        c_t_xrk.push(x_lo[k]);
        let mut c_t = Vec::with_capacity(ctrls.len() + 1);
        c_t.extend_from_slice(ctrls);
        c_t.push(xt);
        let mut c_f_xrk = Vec::with_capacity(ctrls.len() + 3);
        c_f_xrk.extend_from_slice(ctrls);
        c_f_xrk.push(f);
        c_f_xrk.push(x_lo[k]);
        c_f_xrk.push(r_mid[k]);
        let mut c_f_rk = Vec::with_capacity(ctrls.len() + 2);
        c_f_rk.extend_from_slice(ctrls);
        c_f_rk.push(f);
        c_f_rk.push(r_mid[k]);

        b.xs(x_lo);
        for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
        b.mcx_dirty(&c_t_rk, f, p_t);
        for i in (1..k).rev() { b.cx(r_mid[i], r_mid[i + 1]); }
        b.cx(r_mid[0], r_mid[1]);
        match cin {
            CarryIn620::Zero => {}
            CarryIn620::One => b.x(r_mid[0]),
            CarryIn620::Wire(cw) => b.cx(cw, r_mid[0]),
        }
        for i in 0..k { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
        b.mcx_dirty(&c_t_xrk, f, p_t);
        b.x(xt);
        b.mcx_dirty(&c_t, f, p_t);
        b.x(xt);

        b.x(f);
        b.mcx_dirty(&c_f, xt, p_t);
        b.mcx_dirty(&c_f_xrk, xt, p_t);
        for i in 0..=k {
            b.ccx(d, r_mid[i], x_lo[i]);
            b.cx(d, x_lo[i]);
        }
        b.mcx_dirty(&c_f, d, p_t);
        b.ccx(d, r_mid[k], x_lo[k]);
        for i in (0..k).rev() {
            b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]);
            b.ccx(d, r_mid[i], x_lo[i]);
        }
        b.mcx_dirty(&c_f, d, p_t);
        for &v in x_lo { b.cx(d, v); }
        b.x(f);

        match cin {
            CarryIn620::Zero => {}
            CarryIn620::One => b.x(r_mid[0]),
            CarryIn620::Wire(cw) => b.cx(cw, r_mid[0]),
        }
        b.cx(r_mid[0], r_mid[1]);
        for i in 1..k { b.cx(r_mid[i], r_mid[i + 1]); }
        b.x(f);
        b.mcx_dirty(&c_f_rk, xt, p_t);
        b.x(f);
        for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
        b.xs(x_lo);
        return;
    }

    // `top_bits in 1..=4`:
    let mut c_eq_rk = Vec::with_capacity(ctrls.len() + 1);
    c_eq_rk.extend_from_slice(ctrls);
    c_eq_rk.push(r_mid[k]);
    let mut c_eq_xrk = Vec::with_capacity(ctrls.len() + 2);
    c_eq_xrk.extend_from_slice(&c_eq_rk);
    c_eq_xrk.push(x_lo[k]);

    // P18.8: When `top_val` is odd, complement `lt_const`'s `i=0` term is `[x_top == top_val]`,
    // which absorbs into `eq_const` #1 via `b.x(r_mid[k])` -> deletes an entire (top_bits+1)-ctrl MCX!
    let absorb_eq1 = if big4_s7_fast_naf_enabled() && (top_val & 1) == 1 && top_val < (1usize << top_bits) {
        let mcx_w = |w: usize| -> usize { if w <= 2 { 1 } else { 4 * (w - 2) * 2 } };
        let cval = (1usize << top_bits) - top_val;
        let dc: usize = (0..top_bits).filter(|&i| (top_val >> i) & 1 == 1).map(|i| mcx_w(ctrls.len() + top_bits - i)).sum();
        let cc_abs: usize = mcx_w(ctrls.len()) + (1..top_bits).filter(|&i| (cval >> i) & 1 == 1).map(|i| mcx_w(ctrls.len() + top_bits - i)).sum::<usize>();
        cc_abs < dc
    } else {
        false
    };

    // Step 1: Forward TTK carry sweep on `x_lo` vs `r_mid + cin`:
    b.xs(x_lo);
    for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
    // f ^= ctrls & [x_top == top_val] & (r_mid_orig[k] ^ absorb_eq1)
    if absorb_eq1 {
        b.x(r_mid[k]);
        b.eq_const(&c_eq_rk, x_top, top_val, f, p_d);
        b.x(r_mid[k]);
    } else {
        b.eq_const(&c_eq_rk, x_top, top_val, f, p_d);
    }
    for i in (1..k).rev() { b.cx(r_mid[i], r_mid[i + 1]); }
    b.cx(r_mid[0], r_mid[1]);
    match cin {
        CarryIn620::Zero => {}
        CarryIn620::One => b.x(r_mid[0]),
        CarryIn620::Wire(cw) => b.cx(cw, r_mid[0]),
    }
    for i in 0..k { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
    // f ^= ctrls & [x_top == top_val] & (x_lo[k] & r_mid_cur[k])
    b.eq_const(&c_eq_xrk, x_top, top_val, f, p_d);
    // f ^= ctrls & ([x_top < top_val] ^ (absorb_eq1 & [x_top == top_val]))
    if absorb_eq1 {
        if big4_s7_fast_naf_break() != 4 {
            b.mcx_dirty(ctrls, f, p_d);
        }
        let cval = (1usize << top_bits) - top_val;
        for i in 1..top_bits {
            if (cval >> i) & 1 == 1 {
                for j in i + 1..top_bits {
                    if (cval >> j) & 1 == 1 { b.x(x_top[j]); }
                }
                let mut all = Vec::with_capacity(ctrls.len() + (top_bits - i));
                all.extend_from_slice(ctrls);
                all.extend_from_slice(&x_top[i..top_bits]);
                b.mcx_dirty(&all, f, p_d);
                for j in i + 1..top_bits {
                    if (cval >> j) & 1 == 1 { b.x(x_top[j]); }
                }
            }
        }
    } else {
        b.lt_const(ctrls, x_top, top_val, f, p_d);
    }

    // Step 2: d-controlled subtraction on `x_lo[0..=k]` (exact `x_lo <- x_lo - r_mid - cin` when `sub = ctrls & !f_new`!)
    b.x(f);
    for i in 0..=k {
        b.ccx(d, r_mid[i], x_lo[i]);
        b.cx(d, x_lo[i]);
    }
    b.mcx_dirty(&c_f, d, p_d);
    b.ccx(d, r_mid[k], x_lo[k]);
    for i in (0..k).rev() {
        b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]);
        b.ccx(d, r_mid[i], x_lo[i]);
    }
    b.mcx_dirty(&c_f, d, p_d);
    for &v in x_lo { b.cx(d, v); }

    // Unwind `r_mid` back to `r_mid_orig` (keeping `x_lo = (!x_lo_new) ^ r_mid_orig` for fused Step 3!):
    match cin {
        CarryIn620::Zero => {}
        CarryIn620::One => b.x(r_mid[0]),
        CarryIn620::Wire(cw) => b.cx(cw, r_mid[0]),
    }
    b.cx(r_mid[0], r_mid[1]);
    for i in 1..k { b.cx(r_mid[i], r_mid[i + 1]); }

    // Step 3: Subtract `top_val + c_lo` from `x_top` controlled on `c_f = sub`!
    // Here `c_lo = [x_lo_orig < r_mid + cin] === [(!x_lo_new) < r_mid + cin]` (EXACT when `sub == 1`!).
    // Fused 1-sweep TTK carry on already-prepared `x_lo = (!x_lo_new) ^ r_mid_orig` (saves 2x ttk_lt + 252 CX + zero_test!):
    const USE_FAST_GATED_REDUCE_TOP: bool = true;
    ctrl_sub_const_small(b, &c_f, x_top, top_val, None, p_d);
    if USE_FAST_GATED_REDUCE_TOP {
        b.xs(x_lo);
        let mut c_f_rk = Vec::with_capacity(c_f.len() + 1);
        c_f_rk.extend_from_slice(&c_f);
        c_f_rk.push(r_mid[k]);
        let mut c_f_xrk = Vec::with_capacity(c_f.len() + 2);
        c_f_xrk.extend_from_slice(&c_f);
        c_f_xrk.push(x_lo[k]);
        c_f_xrk.push(r_mid[k]);
        if big4_s7_fast_naf_enabled() && top_bits >= 4 && p_d.len() >= top_bits + c_f.len() + 2 {
            // P18.7: 2-TTK straddle (`ttk_add` + `ttk_sub`) replaces `dec_dirty` + `inc_dirty` (`4` -> `2` TTK)!
            let g = &p_d[0..top_bits];
            let p_rem = &p_d[top_bits..];
            b.ttk_add(g, x_top, None);
            for i in 0..top_bits { b.cx(d_c, x_top[i]); b.cx(d_c, g[i]); }
            b.mcx_dirty(&c_f_rk, d_c, p_rem);
            for i in (1..k).rev() { b.cx(r_mid[i], r_mid[i + 1]); }
            b.cx(r_mid[0], r_mid[1]);
            match cin {
                CarryIn620::Zero => {}
                CarryIn620::One => b.x(r_mid[0]),
                CarryIn620::Wire(cw) => b.cx(cw, r_mid[0]),
            }
            for i in 0..k { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
            b.mcx_dirty(&c_f_xrk, d_c, p_rem);
            for i in 0..top_bits { b.cx(d_c, x_top[i]); b.cx(d_c, g[i]); }
            b.ttk_sub(g, x_top, None);
            for i in 0..top_bits { b.cx(d_c, x_top[i]); b.cx(d_c, g[i]); }
            b.mcx_dirty(&c_f_xrk, d_c, p_rem);
            for i in (0..k).rev() { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
            match cin {
                CarryIn620::Zero => {}
                CarryIn620::One => b.x(r_mid[0]),
                CarryIn620::Wire(cw) => b.cx(cw, r_mid[0]),
            }
            b.cx(r_mid[0], r_mid[1]);
            for i in 1..k { b.cx(r_mid[i], r_mid[i + 1]); }
            b.mcx_dirty(&c_f_rk, d_c, p_rem);
            for i in 0..top_bits { b.cx(d_c, x_top[i]); b.cx(d_c, g[i]); }
        } else {
            for &q in x_top { b.cx(d_c, q); }
            b.mcx_dirty(&c_f_rk, d_c, p_d);
            for i in (1..k).rev() { b.cx(r_mid[i], r_mid[i + 1]); }
            b.cx(r_mid[0], r_mid[1]);
            match cin {
                CarryIn620::Zero => {}
                CarryIn620::One => b.x(r_mid[0]),
                CarryIn620::Wire(cw) => b.cx(cw, r_mid[0]),
            }
            for i in 0..k { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
            b.mcx_dirty(&c_f_xrk, d_c, p_d);
            b.dec_dirty(&[d_c], x_top, None, p_d);
            b.mcx_dirty(&c_f_xrk, d_c, p_d);
            for i in (0..k).rev() { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
            match cin {
                CarryIn620::Zero => {}
                CarryIn620::One => b.x(r_mid[0]),
                CarryIn620::Wire(cw) => b.cx(cw, r_mid[0]),
            }
            b.cx(r_mid[0], r_mid[1]);
            for i in 1..k { b.cx(r_mid[i], r_mid[i + 1]); }
            b.mcx_dirty(&c_f_rk, d_c, p_d);
            b.inc_dirty(&[d_c], x_top, None, p_d);
            for &q in x_top { b.cx(d_c, q); }
        }
        for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
    } else {
        for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
        b.xs(x_lo);
        ctrl_dec_via_dirty_toggle(
            b,
            x_top,
            None,
            d_c,
            |b, tgt| {
                b.xs(x_lo);
                match cin {
                    CarryIn620::Zero => {
                        b.ttk_lt(&c_f, x_lo, r_mid, tgt, p_d);
                    }
                    CarryIn620::One => {
                        b.mcx_dirty(&c_f, tgt, p_d);
                        b.ttk_lt(&c_f, r_mid, x_lo, tgt, p_d);
                    }
                    CarryIn620::Wire(cw) => {
                        b.ttk_lt(&c_f, x_lo, r_mid, tgt, p_d);
                        for i in 0..m { b.cx(r_mid[i], x_lo[i]); }
                        let mut c_fw = Vec::with_capacity(c_f.len() + 1);
                        c_fw.extend_from_slice(&c_f);
                        c_fw.push(cw);
                        b.zero_test(&c_fw, x_lo, tgt, p_d);
                        for i in 0..m { b.cx(r_mid[i], x_lo[i]); }
                    }
                }
                b.xs(x_lo);
            },
            p_d,
        );
    }
    b.x(f);
}

/// Zero-rotation modular doubling step `rem <- (2 * rem + bit_in) mod r_eff` for odd `r_eff = 1 + 2*r_mid + top_val*2^{w-top_bits}`!
/// Assumes `a` has ALREADY been virtually rotated right by 1 (`a[0]` holds `rem_old[w-1]`, `a[1..w]` holds `rem_old[0..w-1]`).
fn double_mod_const_r_odd_norot(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    bit_in: Option<u16>,
    const_one: bool,
    keep_qout_in_bit: bool,
    all_wires: &[u16],
) {
    let w = a.len();
    debug_assert_eq!(w, 1 + r_mid.len() + top_bits);
    let mut ex = ctrls.to_vec();
    if let Some(bq) = bit_in {
        if !ex.contains(&bq) { ex.push(bq); }
    }
    let pool = disjoint_pool(all_wires, &[a, r_mid, &ex]);
    if const_one {
        gated_reduce_const_top_cin(b, r_mid, top_bits, top_val, &a[1..w], a[0], ctrls, CarryIn620::Zero, &pool);
    } else if let Some(bq) = bit_in {
        b.x(bq);
        gated_reduce_const_top_cin(b, r_mid, top_bits, top_val, &a[1..w], a[0], ctrls, CarryIn620::Wire(bq), &pool);
        let mut xor_c = ctrls.to_vec();
        if !xor_c.contains(&bq) { xor_c.push(bq); }
        b.mcx_dirty(&xor_c, a[0], &pool);
        b.x(bq);
        if keep_qout_in_bit {
            // Now a[0] = l_in ^ q_out = rem_new[0], bq = l_in -> bq ^= ctrls & a[0] gives bq = q_out!
            let mut c_a0 = ctrls.to_vec();
            c_a0.push(a[0]);
            b.mcx_dirty(&c_a0, bq, &pool);
        }
    } else {
        gated_reduce_const_top_cin(b, r_mid, top_bits, top_val, &a[1..w], a[0], ctrls, CarryIn620::One, &pool);
        b.mcx_dirty(ctrls, a[0], &pool);
    }
}

/// Zero-gate virtual rotation wrapper for constant-top odd `r_eff`!
struct VirtualAccConst<'a> {
    orig: &'a [u16],
    cur: Vec<u16>,
    net_sh: isize,
}

impl<'a> VirtualAccConst<'a> {
    fn new(a: &'a [u16]) -> Self {
        Self { orig: a, cur: a.to_vec(), net_sh: 0 }
    }
    fn dbl(
        &mut self, b: &mut Builder, ctrls: &[u16], r_mid: &[u16], top_bits: usize, top_val: usize,
        bit_in: Option<u16>, const_one: bool, all: &[u16],
    ) {
        self.cur.rotate_right(1);
        self.net_sh += 1;
        double_mod_const_r_odd_norot(b, ctrls, &self.cur, r_mid, top_bits, top_val, bit_in, const_one, false, all);
    }
    fn step_div(
        &mut self, b: &mut Builder, ctrls: &[u16], r_mid: &[u16], top_bits: usize, top_val: usize,
        l_bit: u16, all: &[u16],
    ) {
        self.cur.rotate_right(1);
        self.net_sh += 1;
        double_mod_const_r_odd_norot(b, ctrls, &self.cur, r_mid, top_bits, top_val, Some(l_bit), false, true, all);
    }
    fn hlv(
        &mut self, b: &mut Builder, ctrls: &[u16], r_mid: &[u16], top_bits: usize, top_val: usize,
        bit_in: Option<u16>, const_one: bool, all: &[u16],
    ) {
        b.reverse(|b| double_mod_const_r_odd_norot(b, ctrls, &self.cur, r_mid, top_bits, top_val, bit_in, const_one, false, all));
        self.cur.rotate_left(1);
        self.net_sh -= 1;
    }
    fn add1(&self, b: &mut Builder, cc: &[u16], r_mid: &[u16], top_bits: usize, top_val: usize, all: &[u16]) {
        b.reverse(|b| double_mod_const_r_odd_norot(b, cc, &self.cur, r_mid, top_bits, top_val, None, false, false, all));
        double_mod_const_r_odd_norot(b, cc, &self.cur, r_mid, top_bits, top_val, None, true, false, all);
    }
    fn sub1(&self, b: &mut Builder, cc: &[u16], r_mid: &[u16], top_bits: usize, top_val: usize, all: &[u16]) {
        b.reverse(|b| self.add1(b, cc, r_mid, top_bits, top_val, all));
    }
    fn finish(self, b: &mut Builder, guard: &[u16], all: &[u16]) {
        let w = self.orig.len() as isize;
        let rem = self.net_sh.rem_euclid(w) as usize;
        if rem != 0 {
            let pool = disjoint_pool(all, &[self.orig, guard]);
            b.rot_left(guard, self.orig, rem, &pool);
        }
    }
}

fn negate_mod_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    if big4_halfpp_const1_enabled() {
        fast_negate_mod_const_r_odd(b, ctrls, rem, r_mid, top_bits, top_val, all_wires);
        return;
    }
    let pool = disjoint_pool(all_wires, &[ctrls, rem, r_mid]);
    let d = pool[0];
    let p_rest = &pool[1..];
    let apply_f = |b: &mut Builder, ctl: u16| {
        let p_c = disjoint_pool(all_wires, &[&[ctl], rem, r_mid]);
        for &q in rem { b.cx(ctl, q); }
        b.inc_dirty(&[ctl], rem, None, &p_c);
        ctrl_add_const_r_odd(b, &[ctl], rem, r_mid, top_bits, top_val, None, all_wires);
    };
    let toggle_in_open = |b: &mut Builder| {
        b.mcx_dirty(ctrls, d, p_rest);
        b.zero_test(ctrls, rem, d, p_rest);
        b.x(rem[0]);
        for (i, &rm) in r_mid.iter().enumerate() { b.cx(rm, rem[1 + i]); }
        for j in 0..top_bits {
            if (top_val >> j) & 1 != 0 { b.x(rem[rem.len() - top_bits + j]); }
        }
        b.zero_test(ctrls, rem, d, p_rest);
        for j in 0..top_bits {
            if (top_val >> j) & 1 != 0 { b.x(rem[rem.len() - top_bits + j]); }
        }
        for (i, &rm) in r_mid.iter().enumerate() { b.cx(rm, rem[1 + i]); }
        b.x(rem[0]);
    };
    apply_f(b, d);
    toggle_in_open(b);
    apply_f(b, d);
    toggle_in_open(b);
}

/// Lever switch (`F2c`): exact 0-clean-ancilla Fast-Horner (`381` vs `578` steps on 256-bit `y`,
/// `256` vs `451` on short `x`) + Fast-S7a.2+3 (`250` vs `512` steps) via self-inverse `G_s`/`H_s`.
const USE_FAST_S7_620: bool = true;

/// Toggle `tgt ^= all(ctrls) & [rem < r_eff]` where odd `r_eff = 1 + 2*r_mid + (top_val << (1 + r_mid.len()))`.
/// Exact for `top_bits >= 1` (`1 <= top_bits <= 6`). Zero clean ancillas.
fn toggle_lt_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    tgt: u16,
    all_wires: &[u16],
) {
    let m = r_mid.len();
    let w = rem.len();
    debug_assert_eq!(w, 1 + m + top_bits);
    debug_assert!(top_bits >= 1 && top_bits <= 6 && top_val < (1 << top_bits));
    let rem_lo = &rem[1..1 + m];
    let rem_top = &rem[1 + m..w];
    let pool = disjoint_pool(all_wires, &[ctrls, rem, r_mid, &[tgt]]);
    // Event 1: rem_top < top_val
    b.lt_const(ctrls, rem_top, top_val, tgt, &pool);
    // Flip 0-bits of top_val in rem_top so `rem_top == all-1` <=> `rem_top_orig == top_val`:
    for j in 0..top_bits {
        if (top_val >> j) & 1 == 0 {
            b.x(rem_top[j]);
        }
    }
    let mut c_eq = Vec::with_capacity(ctrls.len() + top_bits);
    c_eq.extend_from_slice(ctrls);
    c_eq.extend_from_slice(rem_top);
    if big4_s7_fast_naf_enabled() && m >= 2 {
        // Fused Event 2+3: `[2*rem_lo + rem[0] < 2*r_mid + 1] === [rem_lo < r_mid + !rem[0]]` in 1 TTK sweep (0 zero_test)!
        let k = m - 1;
        let mut c_rk = Vec::with_capacity(c_eq.len() + 1);
        c_rk.extend_from_slice(&c_eq);
        c_rk.push(r_mid[k]);
        let mut c_xrk = Vec::with_capacity(c_eq.len() + 2);
        c_xrk.extend_from_slice(&c_rk);
        c_xrk.push(rem_lo[k]);
        b.xs(rem_lo);
        for i in 0..m { b.cx(r_mid[i], rem_lo[i]); }
        b.mcx_dirty(&c_rk, tgt, &pool);
        for i in (1..k).rev() { b.cx(r_mid[i], r_mid[i + 1]); }
        b.cx(r_mid[0], r_mid[1]);
        b.x(rem[0]);
        b.cx(rem[0], r_mid[0]);
        for i in 0..k { b.ccx(rem_lo[i], r_mid[i], r_mid[i + 1]); }
        b.mcx_dirty(&c_xrk, tgt, &pool);
        for i in (0..k).rev() { b.ccx(rem_lo[i], r_mid[i], r_mid[i + 1]); }
        b.cx(rem[0], r_mid[0]);
        b.x(rem[0]);
        b.cx(r_mid[0], r_mid[1]);
        for i in 1..k { b.cx(r_mid[i], r_mid[i + 1]); }
        for i in 0..m { b.cx(r_mid[i], rem_lo[i]); }
        b.xs(rem_lo);
    } else {
        // Event 2: rem_top == top_val && rem_lo < r_mid
        b.ttk_lt(&c_eq, rem_lo, r_mid, tgt, &pool);
        // Event 3: rem_top == top_val && rem_lo == r_mid && rem[0] == 0
        for i in 0..m {
            b.cx(r_mid[i], rem_lo[i]);
        }
        b.x(rem[0]);
        let mut c_eq0 = Vec::with_capacity(c_eq.len() + 1);
        c_eq0.extend_from_slice(&c_eq);
        c_eq0.push(rem[0]);
        b.zero_test(&c_eq0, rem_lo, tgt, &pool);
        b.x(rem[0]);
        for i in 0..m {
            b.cx(r_mid[i], rem_lo[i]);
        }
    }
    for j in 0..top_bits {
        if (top_val >> j) & 1 == 0 {
            b.x(rem_top[j]);
        }
    }
}

/// Toggle `tgt ^= all(ctrls) & [rem < src]` for `1 <= src.len() <= rem.len() - 1` (zero clean ancillas).
fn toggle_lt_reg_asym(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    src: &[u16],
    tgt: u16,
    all_wires: &[u16],
) {
    let w = rem.len();
    let s = src.len();
    debug_assert!(s >= 1 && s < w);
    if s == w - 1 {
        let pool = disjoint_pool(all_wires, &[ctrls, rem, src, &[tgt]]);
        b.x(rem[w - 1]);
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        cc.push(rem[w - 1]);
        b.ttk_lt(&cc, &rem[0..s], src, tgt, &pool);
        b.x(rem[w - 1]);
    } else {
        let hi_len = w - s;
        let pool = disjoint_pool(all_wires, &[ctrls, rem, src, &[tgt]]);
        if big4_s7_fast_naf_enabled() && pool.len() >= ctrls.len() + hi_len + 2 {
            let brk2 = big4_s7_fast_naf_break() == 2;
            for j in s..w {
                if !(brk2 && j == s) { b.x(rem[j]); }
            }
            let mut cc = Vec::with_capacity(ctrls.len() + hi_len);
            cc.extend_from_slice(ctrls);
            cc.extend_from_slice(&rem[s..w]);
            b.ttk_lt(&cc, &rem[0..s], src, tgt, &pool);
            for j in s..w {
                if !(brk2 && j == s) { b.x(rem[j]); }
            }
        } else {
            ctrl_asym_sub_0clean(b, ctrls, src, rem, 0, Some(tgt), all_wires);
            ctrl_asym_add_0clean(b, ctrls, src, rem, 0, None, all_wires);
        }
    }
}

/// Exact 0-clean-ancilla modular addition `rem <- (rem + src) mod r_eff` via self-inverse `G_s`/`H_s`.
/// Precondition: `0 <= rem < r_eff < 2^w`, `0 <= src < 2^{w-1} <= r_eff` (`top_bits >= 1`, `top_val >= 2^{top_bits - 1}`).
/// Exact identity on inactive states (`all(ctrls) == 0`) because `G_s^2 = H_s^2 = I` on all `2^w` states!
fn add_mod_const_r_odd_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    src: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    debug_assert_eq!(w, 1 + r_mid.len() + top_bits);
    debug_assert!(src.len() >= 1 && src.len() <= w - 1);
    debug_assert!(top_bits >= 1 && top_val >= (1usize << (top_bits - 1)));
    let pool = disjoint_pool(all_wires, &[ctrls, rem, src, r_mid]);
    let d = pool[0];
    let p_rest = &pool[1..];

    // Step 0: rem <- (rem + src) mod 2^w (controlled on ctrls)
    ctrl_asym_add_0clean(b, ctrls, src, rem, 0, None, all_wires);

    // Stage 1: G_s(x) = (r_eff + src - 1 - x) mod 2^w controlled on P1 = [x < src] ^ [x >= r_eff]
    let apply_gs = |b: &mut Builder, ctl: u16| {
        for &q in rem { b.cx(ctl, q); }
        ctrl_asym_add_0clean(b, &[ctl], src, rem, 0, None, all_wires);
        ctrl_add_const_r_odd(b, &[ctl], rem, r_mid, top_bits, top_val, None, all_wires);
    };
    let toggle_p1 = |b: &mut Builder| {
        toggle_lt_reg_asym(b, ctrls, rem, src, d, all_wires);
        b.mcx_dirty(ctrls, d, p_rest);
        toggle_lt_const_r_odd(b, ctrls, rem, r_mid, top_bits, top_val, d, all_wires);
    };
    apply_gs(b, d);
    toggle_p1(b);
    apply_gs(b, d);
    toggle_p1(b);

    // Stage 2: H_s(x) = (src - 1 - x) mod 2^w controlled on P2 = [x < src]
    let apply_hs = |b: &mut Builder, ctl: u16| {
        for &q in rem { b.cx(ctl, q); }
        ctrl_asym_add_0clean(b, &[ctl], src, rem, 0, None, all_wires);
    };
    let toggle_p2 = |b: &mut Builder| {
        toggle_lt_reg_asym(b, ctrls, rem, src, d, all_wires);
    };
    apply_hs(b, d);
    toggle_p2(b);
    apply_hs(b, d);
    toggle_p2(b);
}

fn sub_mod_const_r_odd_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    src: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    b.reverse(|b| add_mod_const_r_odd_0clean(b, ctrls, rem, src, r_mid, top_bits, top_val, all_wires));
}

/// Exact 0-clean-ancilla `rem <- (rem + 2^{w-1}) mod r_eff` for odd `r_eff > 2^{w-1}` (`top_bits >= 1`, `top_val >= 2^{top_bits - 1}`).
/// Uses simplified `H_s(x) = (2^{w-1} - 1 - x) mod 2^w = flip(rem[0..w-1])` (ZERO adders in `H_s`!)!
fn add_2pow_wm1_mod_const_r_odd_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    debug_assert_eq!(w, 1 + r_mid.len() + top_bits);
    debug_assert!(top_bits >= 1 && top_val >= (1usize << (top_bits - 1)));
    let pool = disjoint_pool(all_wires, &[ctrls, rem, r_mid]);
    let d = pool[0];
    let p_rest = &pool[1..];

    // Step 0: rem <- (rem + 2^{w-1}) mod 2^w = flip rem[w-1]
    b.mcx_dirty(ctrls, rem[w - 1], p_rest);

    // Stage 1: G_s(x) = (r_eff + 2^{w-1} - 1 - x) mod 2^w controlled on P1 = [!rem[w-1]] ^ [rem >= r_eff]
    let apply_gs = |b: &mut Builder, ctl: u16| {
        for &q in &rem[0..w - 1] { b.cx(ctl, q); }
        ctrl_add_const_r_odd(b, &[ctl], rem, r_mid, top_bits, top_val, None, all_wires);
    };
    let toggle_p1 = |b: &mut Builder| {
        // !rem[w-1] ^ (1 ^ [rem < r_eff]) = rem[w-1] ^ [rem < r_eff]!
        let mut c_top = Vec::with_capacity(ctrls.len() + 1);
        c_top.extend_from_slice(ctrls);
        c_top.push(rem[w - 1]);
        b.mcx_dirty(&c_top, d, p_rest);
        toggle_lt_const_r_odd(b, ctrls, rem, r_mid, top_bits, top_val, d, all_wires);
    };
    apply_gs(b, d);
    toggle_p1(b);
    apply_gs(b, d);
    toggle_p1(b);

    // Stage 2: H_s(x) = flip(rem[0..w-1]) controlled on P2 = [!rem[w-1]]!
    // Wait: P2 only depends on rem[w-1], which H_s does NOT touch -> direct controlled flip, ZERO dirty sandwich needed!!
    b.x(rem[w - 1]);
    let mut c_p2 = Vec::with_capacity(ctrls.len() + 1);
    c_p2.extend_from_slice(ctrls);
    c_p2.push(rem[w - 1]);
    for &q in &rem[0..w - 1] {
        b.mcx_dirty(&c_p2, q, p_rest);
    }
    b.x(rem[w - 1]);
}

/// Fast `short_naf` Horner using `extend_c_624` + `VirtualAccConst` (`578` steps, ZERO `add1` loop!):
/// Computes `rem <- 2^{-t} * ((-P * Z_k) - y_lo) mod r_eff = R_hi`!
fn can_fast_horner_620(w: usize, y_len: usize, top_bits: usize, top_val: usize) -> bool {
    let chunk_w = w - 1;
    USE_FAST_S7_620
        && top_bits >= 1
        && top_val >= (1usize << (top_bits - 1))
        && chunk_w > 33
        && y_len + 33 >= chunk_w
}

fn horner_s7_const_r_odd_fast(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    y: &[u16],
    t_shift: usize,
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    horner_s7_const_r_odd_fast_ex(b, ctrls, rem, y, t_shift, r_mid, top_bits, top_val, all_wires, true, 0, None);
}

#[allow(clippy::too_many_arguments)]
fn horner_s7_const_r_odd_fast_ex(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    y: &[u16],
    t_shift: usize,
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
    rem_is_zero: bool,
    t_mode: u8,
    u1_opt: Option<u16>,
) {
    let u1_arr: Vec<u16> = u1_opt.into_iter().collect();
    let pool = disjoint_pool(all_wires, &[ctrls, rem, y, r_mid, &u1_arr]);
    assert!(pool.len() >= 34, "need 34 dirty wires for extend_c_624 + d");
    let z = &pool[0..33];
    let d = pool[33];
    let mut c_d = Vec::with_capacity(ctrls.len() + 1);
    c_d.extend_from_slice(ctrls);
    c_d.push(d);

    let w = rem.len();
    let chunk_w = w - 1;
    if big4_s7_fast_naf_enabled()
        && can_fast_horner_620(w, y.len(), top_bits, top_val)
        && t_mode == 0
        && !y.is_empty()
        && y.len() <= 2 * chunk_w
    {
        // Patch 18.1: ZERO-`extend_c_624` 1/2-chunk C-NAF Horner (`C = 2^32 + 2^10 - 2^6 + 2^4 + 1`)!
        // Deletes 4x `extend_c_624` + 2x 2-ctrl `negate` + 2x 2-ctrl `add_2pow_wm1` + `dbl(Some(q))`!
        let l = y.len();
        let mut va = VirtualAccConst::new(rem);
        let brk1 = big4_s7_fast_naf_break() == 1;
        let c_terms: [(usize, i8); 5] = [
            (32, 1),
            (10, 1),
            (6, if brk1 { 1 } else { -1 }),
            (4, 1),
            (0, 1),
        ];
        if l <= chunk_w {
            if rem_is_zero {
                let p_cp = disjoint_pool(all_wires, &[ctrls, rem, y]);
                for i in 0..l {
                    let mut cc = Vec::with_capacity(ctrls.len() + 1);
                    cc.extend_from_slice(ctrls);
                    cc.push(y[i]);
                    b.mcx_dirty(&cc, va.cur[i], &p_cp);
                }
            } else {
                add_mod_const_r_odd_0clean(b, ctrls, &va.cur, y, r_mid, top_bits, top_val, all_wires);
            }
            negate_mod_const_r_odd(b, ctrls, &va.cur, r_mid, top_bits, top_val, all_wires);
            let mut cur_e = 256usize;
            for &(exp, sgn) in &c_terms {
                for _ in 0..(cur_e - exp) {
                    va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
                }
                cur_e = exp;
                if sgn > 0 {
                    add_mod_const_r_odd_0clean(b, ctrls, &va.cur, y, r_mid, top_bits, top_val, all_wires);
                } else {
                    sub_mod_const_r_odd_0clean(b, ctrls, &va.cur, y, r_mid, top_bits, top_val, all_wires);
                }
            }
        } else {
            let s = l - chunk_w;
            let y_l = &y[0..s];
            let y_h = &y[s..l];
            if rem_is_zero {
                let p_cp = disjoint_pool(all_wires, &[ctrls, rem, y_h]);
                for i in 0..chunk_w {
                    let mut cc = Vec::with_capacity(ctrls.len() + 1);
                    cc.extend_from_slice(ctrls);
                    cc.push(y_h[i]);
                    b.mcx_dirty(&cc, va.cur[i], &p_cp);
                }
            } else {
                add_mod_const_r_odd_0clean(b, ctrls, &va.cur, y_h, r_mid, top_bits, top_val, all_wires);
            }
            negate_mod_const_r_odd(b, ctrls, &va.cur, r_mid, top_bits, top_val, all_wires);
            let mut events: Vec<(usize, i8, bool)> = Vec::with_capacity(11);
            events.push((256, -1, false));
            for &(exp, sgn) in &c_terms {
                events.push((s + exp, sgn, true));
                events.push((exp, sgn, false));
            }
            events.sort_by(|a, b| b.0.cmp(&a.0));
            let mut cur_e = 256 + s;
            for &(exp, sgn, is_hi) in &events {
                debug_assert!(exp <= cur_e);
                for _ in 0..(cur_e - exp) {
                    va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
                }
                cur_e = exp;
                let src = if is_hi { y_h } else { y_l };
                if sgn > 0 {
                    add_mod_const_r_odd_0clean(b, ctrls, &va.cur, src, r_mid, top_bits, top_val, all_wires);
                } else {
                    sub_mod_const_r_odd_0clean(b, ctrls, &va.cur, src, r_mid, top_bits, top_val, all_wires);
                }
            }
            for _ in 0..cur_e {
                va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
            }
        }
        for j in 0..t_shift {
            va.hlv(b, ctrls, r_mid, top_bits, top_val, Some(y[j]), false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
        return;
    }
    let bot_cy_ok = (y.len() + 33) >= chunk_w + 32;
    if can_fast_horner_620(w, y.len(), top_bits, top_val)
        && (t_mode == 0 || (rem_is_zero && y.len() <= chunk_w && bot_cy_ok && t_shift == 0))
    {
        let mut va = VirtualAccConst::new(rem);
        // 1. Load or add `y` into `rem` (0 reductions when `rem_is_zero`, exact 0-clean `add_mod_r` otherwise):
        if !rem_is_zero {
            if y.len() > chunk_w {
                let bot_y_w = y.len() - chunk_w;
                add_mod_const_r_odd_0clean(b, ctrls, &va.cur, &y[bot_y_w..], r_mid, top_bits, top_val, all_wires);
                for &q in y[0..bot_y_w].iter().rev() {
                    va.dbl(b, ctrls, r_mid, top_bits, top_val, Some(q), false, all_wires);
                }
            } else {
                add_mod_const_r_odd_0clean(b, ctrls, &va.cur, y, r_mid, top_bits, top_val, all_wires);
            }
        } else if y.len() > chunk_w {
            let bot_y_w = y.len() - chunk_w;
            let p_cp = disjoint_pool(all_wires, &[ctrls, rem, y]);
            for i in 0..chunk_w {
                let mut cc = Vec::with_capacity(ctrls.len() + 1);
                cc.extend_from_slice(ctrls);
                cc.push(y[bot_y_w + i]);
                b.mcx_dirty(&cc, va.cur[i], &p_cp);
            }
            for &q in y[0..bot_y_w].iter().rev() {
                va.dbl(b, ctrls, r_mid, top_bits, top_val, Some(q), false, all_wires);
            }
        } else {
            let p_cp = disjoint_pool(all_wires, &[ctrls, rem, y]);
            for i in 0..y.len() {
                let mut cc = Vec::with_capacity(ctrls.len() + 1);
                cc.extend_from_slice(ctrls);
                cc.push(y[i]);
                b.mcx_dirty(&cc, va.cur[i], &p_cp);
            }
        }
        // Optional fractional pre-fold for `t = 1` (+1/2) and `t = 2` (+(2*u_1 + 1)/4):
        if t_mode == 1 {
            va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
            va.add1(b, ctrls, r_mid, top_bits, top_val, all_wires);
            va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
        } else if t_mode == 2 {
            let u1 = u1_opt.expect("t_mode=2 needs u1");
            va.dbl(b, ctrls, r_mid, top_bits, top_val, Some(u1), false, all_wires);
            va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
            va.add1(b, ctrls, r_mid, top_bits, top_val, all_wires);
            va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
            va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
        }
        // 2. Negate -> -rem mod r_eff, shift by (256 - y.len()), subtract dirty z0, shift by (chunk_w - 33):
        negate_mod_const_r_odd(b, ctrls, &va.cur, r_mid, top_bits, top_val, all_wires);
        for _ in 0..(256 - y.len()) {
            va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
        }
        sub_mod_const_r_odd_0clean(b, ctrls, &va.cur, z, r_mid, top_bits, top_val, all_wires);
        for _ in 0..(chunk_w - 33) {
            va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
        }
        // 3. Add carry-out `d * 2^{chunk_w}` mod r_eff via dirty-d negate/sub/add sandwich:
        negate_mod_const_r_odd(b, &c_d, &va.cur, r_mid, top_bits, top_val, all_wires);
        b.reverse(|b| add_2pow_wm1_mod_const_r_odd_0clean(b, &c_d, &va.cur, r_mid, top_bits, top_val, all_wires));
        extend_c_624(b, y, z, Some(d), all_wires);
        add_2pow_wm1_mod_const_r_odd_0clean(b, &c_d, &va.cur, r_mid, top_bits, top_val, all_wires);
        b.reverse(|b| extend_c_624(b, y, z, Some(d), all_wires));
        negate_mod_const_r_odd(b, &c_d, &va.cur, r_mid, top_bits, top_val, all_wires);
        // 4. Add top `chunk_w` bits of `(z1, y1)` mod r_eff in 1 step, then `bot_cy_w` dbls on low bits:
        let bot_cy_w = (y.len() + 33) - chunk_w;
        let mut top_src: Vec<u16> = Vec::with_capacity(chunk_w);
        if bot_cy_w < y.len() {
            top_src.extend_from_slice(&y[bot_cy_w..]);
            top_src.extend_from_slice(z);
        } else {
            top_src.extend_from_slice(&z[bot_cy_w - y.len()..]);
        }
        debug_assert_eq!(top_src.len(), chunk_w);
        let mut cc_u1 = Vec::with_capacity(ctrls.len() + 1);
        if let Some(u1) = u1_opt {
            cc_u1.extend_from_slice(ctrls);
            cc_u1.push(u1);
        }
        extend_c_624(b, y, z, None, all_wires);
        add_mod_const_r_odd_0clean(b, ctrls, &va.cur, &top_src, r_mid, top_bits, top_val, all_wires);
        if bot_cy_w <= y.len() {
            for (k, &q) in y[0..bot_cy_w].iter().enumerate().rev() {
                va.dbl(b, ctrls, r_mid, top_bits, top_val, Some(q), false, all_wires);
                if t_mode == 1 {
                    if matches!(k, 31 | 9 | 3) { va.add1(b, ctrls, r_mid, top_bits, top_val, all_wires); }
                    else if k == 5 { va.sub1(b, ctrls, r_mid, top_bits, top_val, all_wires); }
                } else if t_mode == 2 {
                    if matches!(k, 31 | 9 | 3) { va.add1(b, &cc_u1, r_mid, top_bits, top_val, all_wires); }
                    else if k == 5 { va.sub1(b, &cc_u1, r_mid, top_bits, top_val, all_wires); }
                    if matches!(k, 30 | 8 | 2) { va.add1(b, ctrls, r_mid, top_bits, top_val, all_wires); }
                    else if k == 4 { va.sub1(b, ctrls, r_mid, top_bits, top_val, all_wires); }
                }
            }
        } else {
            assert_eq!(t_mode, 0);
            for &q in z[0..bot_cy_w - y.len()].iter().rev().chain(y.iter().rev()) {
                va.dbl(b, ctrls, r_mid, top_bits, top_val, Some(q), false, all_wires);
            }
        }
        b.reverse(|b| extend_c_624(b, y, z, None, all_wires));
        // 5. Divide out `2^{t_shift}` subtracting `y[0..t_shift]`:
        for j in 0..t_shift {
            va.hlv(b, ctrls, r_mid, top_bits, top_val, Some(y[j]), false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
        return;
    }

    let mut va = VirtualAccConst::new(rem);
    // 1. Compute (-P * Z_k) mod r_eff via exact `short_naf_odd_only` (`extend_c_624`):
    for &q in y.iter().rev() {
        va.dbl(b, ctrls, r_mid, top_bits, top_val, Some(q), false, all_wires);
    }
    negate_mod_const_r_odd(b, ctrls, &va.cur, r_mid, top_bits, top_val, all_wires);
    for _ in 0..(256 - y.len()) {
        va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
    }
    for &q in z {
        va.hlv(b, ctrls, r_mid, top_bits, top_val, Some(q), false, all_wires);
    }
    if big4_s7_comp_fuse_enabled() {
        // Exact dirty-`d` +1 sandwich: `Comp(x) = -x-1` on `d_0`, `add1` on `d_0^c`, `negate` on `d_0`
        // -> c=0: x->x (d=0), -((-x-1)+1)=x (d=1); c=1: x+1 (d=0), -(-x-1)=x+1 (d=1)!
        complement_minus1_const_r_odd(b, &c_d, &va.cur, r_mid, top_bits, top_val, all_wires);
        extend_c_624(b, y, z, Some(d), all_wires);
        if big4_s7_comp_fuse_break() != 2 {
            va.add1(b, &c_d, r_mid, top_bits, top_val, all_wires);
        }
        b.reverse(|b| extend_c_624(b, y, z, Some(d), all_wires));
        negate_mod_const_r_odd(b, &c_d, &va.cur, r_mid, top_bits, top_val, all_wires);
    } else {
        negate_mod_const_r_odd(b, &c_d, &va.cur, r_mid, top_bits, top_val, all_wires);
        va.sub1(b, &c_d, r_mid, top_bits, top_val, all_wires);
        extend_c_624(b, y, z, Some(d), all_wires);
        va.add1(b, &c_d, r_mid, top_bits, top_val, all_wires);
        b.reverse(|b| extend_c_624(b, y, z, Some(d), all_wires));
        negate_mod_const_r_odd(b, &c_d, &va.cur, r_mid, top_bits, top_val, all_wires);
    }

    extend_c_624(b, y, z, None, all_wires);
    for &q in z.iter().rev().chain(y.iter().rev()) {
        va.dbl(b, ctrls, r_mid, top_bits, top_val, Some(q), false, all_wires);
    }
    b.reverse(|b| extend_c_624(b, y, z, None, all_wires));

    // 2. For `t_shift in 1..=3`: subtract `y_lo = y[0..t_shift]` and divide by `2^{t_shift}`!
    //    Notice `hlv(..., Some(y[j]))` computes `(rem - y[j]) / 2 mod r_eff` IN ONE STEP!!
    //    CHECK: `dbl(..., Some(q))` computes `2*a + q`, so its exact inverse `hlv(..., Some(q))` computes `(a - q) / 2`!!
    //    Applying `hlv(Some(y[0]))`, `hlv(Some(y[1]))`, ..., `hlv(Some(y[t-1]))` computes:
    //      `((((a - y[0])/2 - y[1])/2) ... - y[t-1])/2 = (a - y_lo) * 2^{-t} mod r_eff` IN JUST `t` STEPS!!
    for j in 0..t_shift {
        va.hlv(b, ctrls, r_mid, top_bits, top_val, Some(y[j]), false, all_wires);
    }
    va.finish(b, ctrls, all_wires);
}

pub(crate) fn emit_s7_620_odd_band(
    b: &mut Builder,
    r_w: &[u16],
    y: &[u16],
    k_w: &[u16],
    t_shift: usize,
    hi_zero_bits: usize,
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    let n = r_w.len();
    debug_assert!(k_w.len() >= 1);
    debug_assert_eq!(y.len(), 256);
    debug_assert!(t_shift <= 3 && top_bits <= 7 && top_val < (1 << top_bits));
    let n_eff = n - hi_zero_bits;
    let top_start = n_eff - top_bits;
    let w_eff = n_eff - t_shift;

    let g_band = k_w[0];
    let toggle_g = |b: &mut Builder| {
        for z in 0..t_shift { b.x(r_w[z]); }
        for j in 0..top_bits {
            if (top_val >> j) & 1 == 0 { b.x(r_w[top_start + j]); }
        }
        for j in n_eff..n { b.x(r_w[j]); }
        let mut pred = Vec::with_capacity(t_shift + 1 + top_bits + hi_zero_bits);
        for z in 0..=t_shift { pred.push(r_w[z]); }
        for j in 0..top_bits { pred.push(r_w[top_start + j]); }
        for j in n_eff..n { pred.push(r_w[j]); }
        let pool = disjoint_pool(all_wires, &[&pred, &[g_band]]);
        b.mcx_dirty(&pred, g_band, &pool);
        for j in n_eff..n { b.x(r_w[j]); }
        for j in 0..top_bits {
            if (top_val >> j) & 1 == 0 { b.x(r_w[top_start + j]); }
        }
        for z in 0..t_shift { b.x(r_w[z]); }
    };

    toggle_g(b);
    b.cx(g_band, r_w[t_shift]);
    if top_val > 0 {
        for j in 0..top_bits {
            if (top_val >> j) & 1 != 0 {
                b.cx(g_band, r_w[top_start + j]);
            }
        }
    }

    let r_mid = &r_w[t_shift + 1..top_start];
    let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
    rem.extend_from_slice(&k_w[1..]);
    rem.push(r_w[t_shift]);
    for j in 0..top_bits {
        if rem.len() < w_eff { rem.push(r_w[top_start + j]); }
    }
    for j in n_eff..n {
        if rem.len() < w_eff { rem.push(r_w[j]); }
    }
    for z in 0..t_shift {
        if rem.len() < w_eff { rem.push(r_w[z]); }
    }
    let eff_top_bits = if top_val > 0 { top_bits } else { 0 };
    assert_eq!(rem.len(), w_eff);
    assert_eq!(rem.len(), 1 + r_mid.len() + eff_top_bits);

    let y_lo = &y[0..t_shift];
    let y_hi = &y[t_shift..256];
    let en = [g_band];

    // 1. Fast Horner via `extend_c_624` + `VirtualAccConst`:
    horner_s7_const_r_odd_fast(b, &en, &rem, y, t_shift, r_mid, eff_top_bits, top_val, all_wires);

    // 2. S7a.1: y_hi += rem
    ctrl_asym_add_0clean(b, &en, &rem, y_hi, 0, None, all_wires);

    // 3. S7a.2 + S7a.3: rem <- k_hi (net_sh == 0 => ZERO rot_left in VirtualAccConst::finish!!)
    negate_mod_const_r_odd(b, &en, &rem, r_mid, eff_top_bits, top_val, all_wires);
    if USE_FAST_S7_620 && eff_top_bits >= 1 && top_val >= (1usize << (eff_top_bits - 1)) && y_hi.len() > w_eff - 1 {
        let chunk_w = w_eff - 1;
        let bot_w = y_hi.len() - chunk_w;
        let mut va = VirtualAccConst::new(&rem);
        for _ in 0..bot_w {
            va.hlv(b, &en, r_mid, eff_top_bits, top_val, None, false, all_wires);
        }
        add_mod_const_r_odd_0clean(b, &en, &va.cur, &y_hi[bot_w..], r_mid, eff_top_bits, top_val, all_wires);
        for &yj in y_hi[0..bot_w].iter().rev() {
            va.dbl(b, &en, r_mid, eff_top_bits, top_val, Some(yj), false, all_wires);
        }
        va.finish(b, &en, all_wires);
    } else {
        let mut va = VirtualAccConst::new(&rem);
        for _ in 0..(256 - t_shift) {
            va.hlv(b, &en, r_mid, eff_top_bits, top_val, None, false, all_wires);
        }
        for &yj in y_hi.iter().rev() {
            va.dbl(b, &en, r_mid, eff_top_bits, top_val, Some(yj), false, all_wires);
        }
        va.finish(b, &en, all_wires);
    }

    // 4+5. S7a.4 + S7b.1: y_hi -= rem * (C + 1) + y_lo * ((C - 1) >> t)!
    if big4_halfpp_const1_enabled() && big4_s7_comp_fuse_enabled() {
        // C + 1 = 2^32 + 2^10 - 2^6 + 2^4 + 2 (5 calls instead of 6, drops 16 full `ctrl_asym_sub_0clean`!)
        if big4_s7_comp_fuse_break() != 1 {
            ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 1, None, all_wires);
        }
        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 4, None, all_wires);
        if big4_halfpp_const1_break() == 5 {
            ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 6, None, all_wires);
        } else {
            ctrl_asym_add_0clean(b, &en, &rem, y_hi, 6, None, all_wires);
        }
        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 10, None, all_wires);
        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 32, None, all_wires);
    } else if big4_halfpp_const1_enabled() {
        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 0, None, all_wires);
        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 0, None, all_wires);
        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 4, None, all_wires);
        if big4_halfpp_const1_break() == 5 {
            ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 6, None, all_wires);
        } else {
            ctrl_asym_add_0clean(b, &en, &rem, y_hi, 6, None, all_wires);
        }
        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 10, None, all_wires);
        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 32, None, all_wires);
    } else {
        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 0, None, all_wires);
        let c_u128 = 0x1_0000_03d1u128;
        for sh in 0..64usize {
            if (c_u128 >> sh) & 1 != 0 {
                ctrl_asym_sub_0clean(b, &en, &rem, y_hi, sh, None, all_wires);
            }
        }
    }
    if t_shift > 0 {
        let pool_y = disjoint_pool(all_wires, &[y_hi, y_lo, &en]);
        for j in 0..t_shift {
            let cc = [g_band, y_lo[j]];
            b.dec_dirty(&cc, &y_hi[32 - t_shift + j..], None, &pool_y);
            b.dec_dirty(&cc, &y_hi[10 - t_shift + j..], None, &pool_y);
            b.inc_dirty(&cc, &y_hi[6 - t_shift + j..], None, &pool_y);
            b.dec_dirty(&cc, &y_hi[4 - t_shift + j..], None, &pool_y);
        }
    }

    // 6. S7b.2: 256-step zero-rot `VirtualAccConst::step_div` -> y_rot = Y_in, rem = 0^{w_eff} (NO finish rot needed since rem == 0!)
    //    (Wait: on inactive bands `rem` holds other bands' `r_w` bits, so `finish` MUST restore `rem`'s rotation when `256 % w != 0`!)
    let mut y_rot: Vec<u16> = Vec::with_capacity(256);
    y_rot.extend_from_slice(y_hi);
    y_rot.extend_from_slice(y_lo);
    {
        let mut va = VirtualAccConst::new(&rem);
        for &yj in y_rot.iter().rev() {
            va.step_div(b, &en, r_mid, eff_top_bits, top_val, yj, all_wires);
        }
        va.finish(b, &en, all_wires);
    }
    if t_shift > 0 {
        let p_ry = disjoint_pool(all_wires, &[y, &en]);
        b.rot_right(&en, y, t_shift, &p_ry);
    }

    if top_val > 0 {
        for j in 0..top_bits {
            if (top_val >> j) & 1 != 0 {
                b.cx(g_band, r_w[top_start + j]);
            }
        }
    }
    b.cx(g_band, r_w[t_shift]);
    toggle_g(b);
}

fn emit_s7_620_div16_band(
    b: &mut Builder,
    r_w: &[u16],
    y: &[u16],
    k_w: &[u16],
    d0_ctrl: u16,
    all_wires: &[u16],
) {
    let n = r_w.len();
    debug_assert_eq!(k_w.len(), n - 4);
    let g_band = k_w[0];
    let p_g = disjoint_pool(all_wires, &[&r_w[0..4], &[g_band]]);
    b.zero_test(&[], &r_w[0..4], g_band, &p_g);

    let r_16 = &r_w[4..n];
    let mut rem: Vec<u16> = Vec::with_capacity(n - 4);
    rem.extend_from_slice(&k_w[1..n - 4]);
    rem.push(r_w[0]);
    let all_no_g = all_wires_without(all_wires, &[g_band, d0_ctrl]);

    let mut sub = Builder::new();
    sub.opt627 = true;
    let w_lo = r_16.len() - 1;
    let y_hi2 = &y[4..256];
    let y_m = &y[4..4 + w_lo];
    let reg_lo = &rem[..w_lo];
    let xor_lo = |s: &mut Builder, src: &[u16], dst: &[u16]| {
        let pool_cp = disjoint_pool(&all_no_g, &[r_16, src, dst]);
        let pass = |s: &mut Builder| {
            for i in 0..w_lo {
                s.ccx(r_16[i + 1], src[i], dst[i]);
            }
        };
        pass(s);
        s.dec_dirty(&[], r_16, None, &pool_cp);
        pass(s);
        s.inc_dirty(&[], r_16, None, &pool_cp);
    };
    let add_ylo_c4 = |s: &mut Builder, reg: &[u16], is_sub: bool| {
        let pool_y = disjoint_pool(&all_no_g, &[reg, &y[0..4]]);
        for j in 0..4usize {
            let q = y[j];
            if is_sub {
                s.dec_dirty(&[q], &reg[28 + j..], None, &pool_y);
                s.dec_dirty(&[q], &reg[6 + j..], None, &pool_y);
                s.inc_dirty(&[q], &reg[2 + j..], None, &pool_y);
                s.dec_dirty(&[q], &reg[j..], None, &pool_y);
            } else {
                s.inc_dirty(&[q], &reg[28 + j..], None, &pool_y);
                s.inc_dirty(&[q], &reg[6 + j..], None, &pool_y);
                s.dec_dirty(&[q], &reg[2 + j..], None, &pool_y);
                s.inc_dirty(&[q], &reg[j..], None, &pool_y);
            }
        }
    };
    // 1. Fast Horner for R_16 = 2^{-4} * ((-P * Z_k) - y_lo) mod r_16 using `extend_c_624` + `VirtualAcc`:
    {
        let ext = disjoint_pool(&all_no_g, &[&rem, y, r_16]);
        let z = &ext[..33];
        let d = ext[33];
        let mut va = VirtualAcc::new(&rem);
        for &zj in y.iter().rev() { va.dbl(&mut sub, &[], r_16, Some(zj), &all_no_g); }
        negate_mod_0clean(&mut sub, &[], &va.cur, r_16, &all_no_g);
        for &q in z { va.hlv(&mut sub, &[], r_16, Some(q), &all_no_g); }
        negate_mod_0clean(&mut sub, &[d], &va.cur, r_16, &all_no_g);
        va.sub2t(&mut sub, &[d], r_16, &all_no_g);
        extend_c_624(&mut sub, y, z, Some(d), &all_no_g);
        va.add2t(&mut sub, &[d], r_16, &all_no_g);
        sub.reverse(|s| extend_c_624(s, y, z, Some(d), &all_no_g));
        negate_mod_0clean(&mut sub, &[d], &va.cur, r_16, &all_no_g);
        extend_c_624(&mut sub, y, z, None, &all_no_g);
        for &q in z.iter().rev().chain(y.iter().rev()) {
            va.dbl(&mut sub, &[], r_16, Some(q), &all_no_g);
        }
        sub.reverse(|s| extend_c_624(s, y, z, None, &all_no_g));
        for j in 0..4usize {
            va.hlv(&mut sub, &[], r_16, Some(y[j]), &all_no_g);
        }
        va.finish(&mut sub, &[], &all_no_g);
        {
            let pool_m = disjoint_pool(&all_no_g, &[y_m]);
            mul_c_inplace_mod2m(&mut sub, y_m, &prime_secp_c_naf(), &pool_m);
            add_ylo_c4(&mut sub, y_m, false);
            adjust_even_0clean_ctrl(&mut sub, &[], r_16, &rem, Some(y_m), true, &all_no_g);
            xor_lo(&mut sub, y_m, &rem);
            add_ylo_c4(&mut sub, y_m, true);
            sub.reverse(|s| mul_c_inplace_mod2m(s, y_m, &prime_secp_c_naf(), &pool_m));
        }
    }
    // 2. S7a:
    {
        let pool_m = disjoint_pool(&all_no_g, &[y_m]);
        mul_c_inplace_mod2m(&mut sub, y_m, &prime_secp_c_naf(), &pool_m);
        add_ylo_c4(&mut sub, y_m, false);
        xor_lo(&mut sub, y_m, &rem);
        add_ylo_c4(&mut sub, y_m, true);
        sub.reverse(|s| mul_c_inplace_mod2m(s, y_m, &prime_secp_c_naf(), &pool_m));
    }
    asym_0fire_no_ov(&mut sub, &rem, y_hi2, 0, false, &all_no_g);
    negate_mod_0clean(&mut sub, &[], &rem, r_16, &all_no_g);
    {
        let mut va = VirtualAcc::new(&rem);
        for _ in 0..252 { va.hlv(&mut sub, &[], r_16, None, &all_no_g); }
        va.finish(&mut sub, &[], &all_no_g);
    }
    adjust_even_0clean_ctrl(&mut sub, &[], r_16, &rem, None, false, &all_no_g);
    {
        let mut va = VirtualAcc::new(&rem);
        for &q in y_hi2.iter().rev() { va.dbl(&mut sub, &[], r_16, Some(q), &all_no_g); }
        va.finish(&mut sub, &[], &all_no_g);
    }
    adjust_even_0clean_ctrl(&mut sub, &[], r_16, &rem, Some(y_m), true, &all_no_g);
    xor_lo(&mut sub, y_m, &rem);
    asym_0fire_no_ov(&mut sub, &rem, y_hi2, 0, true, &all_no_g);
    {
        let pool_r = disjoint_pool(&all_no_g, &[reg_lo]);
        mul_c_inplace_mod2m(&mut sub, reg_lo, &prime_secp_c_naf(), &pool_r);
        add_ylo_c4(&mut sub, reg_lo, false);
        xor_lo(&mut sub, reg_lo, y_m);
        add_ylo_c4(&mut sub, reg_lo, true);
        sub.reverse(|s| mul_c_inplace_mod2m(s, reg_lo, &prime_secp_c_naf(), &pool_r));
    }
    // 3. S7b:
    if big4_s7_comp_fuse_enabled() {
        asym_0fire_no_ov(&mut sub, &rem, y_hi2, 0, true, &all_no_g);
        asym_0fire_no_ov(&mut sub, &rem, y_hi2, 4, true, &all_no_g);
        asym_0fire_no_ov(&mut sub, &rem, y_hi2, 6, false, &all_no_g);
        asym_0fire_no_ov(&mut sub, &rem, y_hi2, 10, true, &all_no_g);
        asym_0fire_no_ov(&mut sub, &rem, y_hi2, 32, true, &all_no_g);
    } else {
        let c_u128 = 0x1_0000_03d1u128;
        for sh in 0..64usize {
            if (c_u128 >> sh) & 1 != 0 {
                asym_0fire_no_ov(&mut sub, &rem, y_hi2, sh, true, &all_no_g);
            }
        }
    }
    add_ylo_c4(&mut sub, y_hi2, true);
    let mut y_rot: Vec<u16> = Vec::with_capacity(256);
    y_rot.extend_from_slice(y_hi2);
    y_rot.extend_from_slice(&y[0..4]);
    let mut k_cur = rem.clone();
    divide_reduced_0clean(&mut sub, r_16, &mut y_rot, &mut k_cur);
    let mut cur = Vec::with_capacity(256 + rem.len());
    cur.extend_from_slice(&y_rot);
    cur.extend_from_slice(&k_cur);
    let mut tgt = Vec::with_capacity(256 + rem.len());
    tgt.extend_from_slice(y);
    tgt.extend_from_slice(&rem);
    emit_perm_swaps(&mut sub, &cur, &tgt);
    crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
    emit_controlled(b, g_band, d0_ctrl, &sub.rows);

    b.zero_test(&[], &r_w[0..4], g_band, &p_g);
}

pub fn emit_s7_620(
    b: &mut Builder,
    r_w: &[u16],
    y: &[u16],
    k_w: &[u16],
    d0_ctrl: u16,
    all_wires: &[u16],
) {
    // 17-band exact hierarchical partition of all 0 < r < 2^131 (11 odd + 3 t=1 + 1 t=2 + 1 t=3 + 1 t>=4):
    // t = 0 (odd r): r < 2^129 (1 band), 2^129 <= r < 2^130 (2 bands), 2^130 <= r < 2^131 (8 bands)
    emit_s7_620_odd_band(b, r_w, y, k_w, 0, 2, 0, 0, all_wires);
    for top_val in 2..4usize {
        emit_s7_620_odd_band(b, r_w, y, k_w, 0, 1, 2, top_val, all_wires);
    }
    for top_val in 8..16usize {
        emit_s7_620_odd_band(b, r_w, y, k_w, 0, 0, 4, top_val, all_wires);
    }
    // t = 1 (2 || r): r[130] == 0 (1 band), r[130] == 1 (2 bands)
    emit_s7_620_odd_band(b, r_w, y, k_w, 1, 1, 0, 0, all_wires);
    for top_val in 2..4usize {
        emit_s7_620_odd_band(b, r_w, y, k_w, 1, 0, 2, top_val, all_wires);
    }
    // t = 2 (4 || r): 1 single band!
    emit_s7_620_odd_band(b, r_w, y, k_w, 2, 0, 0, 0, all_wires);
    // t = 3 (8 || r): 1 single band!
    emit_s7_620_odd_band(b, r_w, y, k_w, 3, 0, 0, 0, all_wires);
    // t >= 4 (16 | r): 1 single band!
    emit_s7_620_div16_band(b, r_w, y, k_w, d0_ctrl, all_wires);
}

// =========================================================================
// 2. `divide_reduced_620_r256` (8 zero-gate shifts for C = n - 4, r >= 256)
// =========================================================================

pub(super) fn divide_reduced_620_r256(
    b: &mut Builder,
    div: &[u16],
    lo: &mut Vec<u16>,
    hi: &mut Vec<u16>,
) -> [u16; 4] {
    let n = div.len();
    let steps = lo.len();
    assert!(n >= 16 && hi.len() == n - 4 && steps >= n);
    let flags = hi.clone();
    let flag = |b: &mut Builder, j: usize| {
        let t = flags[n - j];
        b.cx(div[j], t);
        if j + 1 < n {
            let h = flags[n - 1 - j];
            b.cx(h, t);
            b.ccx(div[j], h, t);
        }
    };
    for j in (9..n).rev() {
        flag(b, j);
    }
    let f3 = hi.pop().unwrap();
    let f2 = hi.pop().unwrap();
    let f1 = hi.pop().unwrap();
    let mut clean = hi.pop().unwrap();
    assert_eq!(hi.len(), n - 8);
    for _ in 0..8 {
        hi.insert(0, lo.pop().unwrap());
    }
    assert_eq!(hi.len(), n);
    assert_eq!(lo.len(), steps - 8);

    for j in 9..=steps {
        let high = hi.pop().unwrap();
        hi.insert(0, lo.pop().unwrap());
        if j < n {
            let mut d = div[..j].to_vec();
            d.push(high);
            reduce_624(b, &d, &hi[..=j], clean);
            flag(b, j);
            b.x(clean);
        } else {
            reduce_624(b, div, hi, high);
            b.x(high);
            b.swap(high, clean);
        }
        lo.insert(0, clean);
        clean = high;
    }
    [clean, f1, f2, f3]
}

include!("div_p0b_620_ext.rs");
include!("div_p0b_620_full.rs");
include!("mul_p0b_620.rs");
include!("mul_p0b_620_step4.rs");
include!("mul_p0b_619_core.rs");

/// Exported Half-PP wrappers for Pillar A4.3 (`mul_621` `I2_620` & `div_621` `I12_620`).
pub(super) fn fast_echo_inv_halfpp_top1_pub(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    e_bits: usize,
    all_wires: &[u16],
) {
    fast_echo_inv_halfpp(b, cc, acc_t, r_t, HalfPpOddMode::Top1, e_bits, all_wires);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn solve_single_t_odd_halfpp_top1_pub(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    n_unk: usize,
    z_rec: &[u16],
    all_wires: &[u16],
) {
    solve_single_t_odd_halfpp_gen(b, cc, acc_t, r_t, HalfPpOddMode::Top1, n_unk, z_rec, all_wires);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn solve_single_t_odd_halfpp_constm_pub(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    m_cut: usize,
    n_unk: usize,
    z_rec: &[u16],
    all_wires: &[u16],
) {
    solve_single_t_odd_halfpp_gen(b, cc, acc_t, r_t, HalfPpOddMode::ConstM(m_cut), n_unk, z_rec, all_wires);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn s6b_odd_prep_constm_pub(
    b: &mut Builder,
    cc: &[u16],
    acc: &[u16],
    y_hi: &[u16],
    n_unk: usize,
    r_mid: &[u16],
    all_wires: &[u16],
) {
    assert_eq!(y_hi.len() + n_unk, 256);
    {
        let mut va = VirtualAccConst::new(acc);
        for _ in 0..n_unk { va.hlv(b, cc, r_mid, 0, 0, None, false, all_wires); }
        va.finish(b, cc, all_wires);
    }
    b.reverse(|b| horner_s7_const_r_odd_fast(b, cc, acc, y_hi, 0, r_mid, 0, 0, all_wires));
    {
        let mut va2 = VirtualAccConst::new(acc);
        for _ in 0..256 { va2.dbl(b, cc, r_mid, 0, 0, None, false, all_wires); }
        va2.finish(b, cc, all_wires);
    }
    negate_mod_const_r_odd(b, cc, acc, r_mid, 0, 0, all_wires);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run_shared_pingpong_halfpp_pub(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    r_in: &[u16],
    is_top1: bool,
    k_bits: usize,
    m_cut: usize,
    z_dst: &[u16],
    all_wires: &[u16],
) {
    run_shared_pingpong_halfpp_gen(b, ctrls, acc, r_in, is_top1, k_bits, m_cut, z_dst, all_wires);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn solve_small_cached_pr_pub(
    b: &mut Builder,
    cc: &[u16],
    acc_sm: &[u16],
    r_sm: &[u16],
    p_r: &[u16],
    z_dst: &[u16],
    c_ov: u16,
    k_bits: usize,
    all_wires: &[u16],
) {
    solve_small_cached_pr(b, cc, acc_sm, r_sm, p_r, z_dst, c_ov, k_bits, all_wires);
}
include!("mul_p0b_619_i2.rs");
include!("mul_p0b_619_i10.rs");
include!("div_p0b_619_i12.rs");

// =========================================================================
// 3. UNIT TESTS (STOCK SIMULATOR CERTIFICATION OF S7_620 & divide_reduced_620_r256)
// =========================================================================

#[cfg(test)]
mod tests_620 {
    use super::*;
    use crate::point_add::row_to_op;
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::{U256, U512};
    use sha3::{
        digest::{ExtendableOutput, Update},
        Shake256,
    };

    fn p_secp() -> U256 {
        U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap()
    }

    #[test]
    fn test_s7_620_n131_cert() {
        let n = 131usize;
        let c_w = n - 4; // 127
        let r_w: Vec<u16> = (0..n as u16).collect();
        let k_w: Vec<u16> = (n as u16..(n + c_w) as u16).collect();
        let y: Vec<u16> = ((n + c_w) as u16..(n + c_w + 256) as u16).collect();
        let pass: Vec<u16> = ((n + c_w + 256) as u16..620u16).collect();
        assert_eq!(r_w.len() + k_w.len() + y.len() + pass.len(), 620);
        let mut all_wires: Vec<u16> = Vec::with_capacity(620);
        all_wires.extend_from_slice(&r_w);
        all_wires.extend_from_slice(&k_w);
        all_wires.extend_from_slice(&y);
        all_wires.extend_from_slice(&pass);

        let mut b = Builder::new();
        b.opt627 = true;
        emit_s7_620(&mut b, &r_w, &y, &k_w, pass[0], &all_wires);
        let raw_ops = b.rows.len();
        let raw_ccx = count_ccx(&b.rows);
        let max_q = b.max_q;

        let mut hs = Shake256::default();
        hs.update(b"s7_620_n131_cert_64_fast");
        let mut xof_sim = hs.finalize_xof();
        let mut s = Simulator::new(620, 65536, &mut xof_sim);
        let mut r_vals = [U256::ZERO; 64];
        let mut yin_vals = [U256::ZERO; 64];
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let mut rng_s = 0x9E3779B97F4A7C15u64;
        let mut nxt = || -> u64 {
            rng_s ^= rng_s << 13;
            rng_s ^= rng_s >> 7;
            rng_s ^= rng_s << 17;
            rng_s
        };
        for lane in 0..64usize {
            let (r, yin, zk) = loop {
                let mut w0 = nxt();
                let mut w1 = nxt();
                let mut w2 = nxt() & 7;
                if lane < 16 {
                    w0 |= 1;
                    w1 &= !(1u64 << 63);
                    if (lane & 1) != 0 { w1 |= 1u64 << 63; }
                    w2 = ((lane >> 1) as u64) & 7;
                } else if lane < 24 {
                    let tv = lane - 16;
                    w0 = (w0 & !3) | 2;
                    w2 = (tv as u64) & 7;
                } else if lane < 28 {
                    let tv = lane - 24;
                    w0 = (w0 & !7) | 4;
                    w2 = (w2 & !6) | (((tv as u64) & 3) << 1);
                } else if lane < 30 {
                    let tv = lane - 28;
                    w0 = (w0 & !15) | 8;
                    w2 = (w2 & !4) | (((tv as u64) & 1) << 2);
                } else if lane < 40 {
                    w0 &= !15;
                    if lane % 2 == 0 { w0 |= 16; } else { w0 &= !16; w0 |= 32; }
                    w2 &= 7;
                } else {
                    w2 &= 7;
                }
                if w0 < 256 && w1 == 0 && w2 == 0 { w0 |= 256; }
                let r = U256::from_limbs([w0, w1, w2, 0]);
                let mut yin = U256::from_limbs([nxt(), nxt(), nxt(), nxt()]);
                if yin >= p { yin -= p; }
                let p512 = U512::from(p);
                let prod: U512 = yin.widening_mul(r);
                let k_q: U256 = U256::from_limbs((prod / p512).into_limbs()[0..4].try_into().unwrap());
                let y_out: U256 = U256::from_limbs((prod % p512).into_limbs()[0..4].try_into().unwrap());
                if y_out < r * c_secp || y_out >= p - U256::from(3u64) * r { continue; }
                let q_r = y_out / r;
                let qr_r = q_r * r;
                let (zk, ov) = qr_r.overflowing_add(k_q);
                if ov { continue; }
                break (r, yin, zk);
            };
            r_vals[lane] = r;
            yin_vals[lane] = yin;
            for i in 0..n {
                if r.bit(i) { s.qubits[r_w[i] as usize] |= 1u64 << lane; }
            }
            for i in 0..256 {
                if zk.bit(i) { s.qubits[y[i] as usize] |= 1u64 << lane; }
            }
            let dp = nxt();
            for (idx, &pq) in pass.iter().enumerate() {
                if ((dp.wrapping_add(idx as u64 * 17)) >> (idx % 32)) & 1 != 0 {
                    s.qubits[pq as usize] |= 1u64 << lane;
                }
            }
        }
        let pass_before: Vec<u64> = pass.iter().map(|&q| s.qubits[q as usize]).collect();
        let r_before: Vec<u64> = r_w.iter().map(|&q| s.qubits[q as usize]).collect();
        let ph_before = s.phase;

        let mut st = SimExecState::new();
        let mut op_buf = Vec::with_capacity(65536);
        for chunk in b.rows.chunks(65536) {
            op_buf.clear();
            for &row in chunk { op_buf.push(row_to_op(row)); }
            s.apply_chunk(&mut st, op_buf.iter());
        }

        let mut val_bad = 0usize;
        for lane in 0..64usize {
            let mut limbs = [0u64; 4];
            for i in 0..256 {
                if (s.qubits[y[i] as usize] >> lane) & 1 != 0 { limbs[i / 64] |= 1u64 << (i % 64); }
            }
            let got = U256::from_limbs(limbs);
            if got != yin_vals[lane] {
                if val_bad < 12 {
                    eprintln!("  [S7_620 FAIL] lane={lane} r={:#x} got={:#x} exp={:#x}", r_vals[lane], got, yin_vals[lane]);
                }
                val_bad += 1;
            }
        }
        let mut r_bad = 0usize;
        for (i, &q) in r_w.iter().enumerate() { if s.qubits[q as usize] != r_before[i] { r_bad += 1; } }
        let mut anc_bad = 0usize;
        for &q in &k_w { if s.qubits[q as usize] != 0 { anc_bad += 1; } }
        let mut pd_bad = 0usize;
        for (i, &q) in pass.iter().enumerate() { if s.qubits[q as usize] != pass_before[i] { pd_bad += 1; } }
        let ph_bad = (s.phase ^ ph_before).count_ones();
        eprintln!("[M] S7_620_FAST_N131_C127 64-SHOT CERT: max_q={max_q} raw_ops={raw_ops} raw_ccx={raw_ccx} val_bad={val_bad}/64 r_bad={r_bad} anc={anc_bad} pd={pd_bad} ph={ph_bad}");
        assert!(max_q <= 619, "max_q exceeded 619: {max_q}");
        assert_eq!(val_bad, 0);
        assert_eq!(r_bad, 0);
        assert_eq!(anc_bad, 0);
        assert_eq!(pd_bad, 0);
        assert_eq!(ph_bad, 0);
    }

    fn mul_mod_p(a: U256, b: U256) -> U256 {
        let p = p_secp();
        let prod: U512 = a.widening_mul(b);
        U256::from_limbs((prod % U512::from(p)).into_limbs()[0..4].try_into().unwrap())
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

    fn run_post620_stats(rows: &[Row]) -> (usize, usize, u16) {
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
            let mut tail = TailSchnSwpSink::new_default(|rs: &[Row]| fold.push_rows(rs));
            let mut alg = AlgebraSink::new(620, |rs: &[Row]| tail.push_slice(rs));
            let mut sp_cfg = StreamPostConfig::default();
            sp_cfg.max_width = 620;
            sp_cfg.log = false;
            let mut pp = StreamPostPass::new(sp_cfg, |rs: &[Row]| alg.push_slice(rs));
            pp.push_slice(&prefix);
            pp.push_row([15, 768, NONE, NONE]);
            pp.enter_body_scope();
            pp.push_slice(rows);
            pp.enter_finish_scope();
            pp.push_row([16, 768, NONE, NONE]);
            pp.finish();
            alg.finish();
            tail.finish();
            fold.finish();
        }
        set_pp_ops_clean(false);
        (post_ops.saturating_sub(514), post_ccx, post_max_q)
    }

    fn eval_big4_n125_batch(
        is_mul: bool,
        rows: &[Row],
        seed: &[u8],
        inject_corners: bool,
    ) -> (usize, usize, usize, usize, usize) {
        use sha3::digest::XofReader;
        let n = 125usize;
        let m = n - 1;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + m) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + m) as u16..620u16).collect();
        assert_eq!(r_w.len() + y_w.len() + clean_w.len() + pass_w.len(), 620);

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

        let mut sim = Simulator::new(620, 65536, &mut xof_sim);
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
            let (rv, yin, yout) = loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                let yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                if inject_corners {
                    match lane {
                        0..=15 => { rv &= top2 - U256::from(1u64); }
                        16..=31 => { rv = (rv & (top2 - U256::from(1u64))) | top2; }
                        32 => { rv = top_bit + U256::from(15u64); }
                        33 => { rv = top_bit + U256::from(16u64); }
                        34 => { rv = top_bit + U256::from(32u64); }
                        35 => { rv = top_bit + U256::from(18u64); }
                        36 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); }
                        37 => { rv = U256::from(3u64) * ((top_bit >> 1) - U256::from(5u64)); }
                        38 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); }
                        39 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(29u64)); }
                        40 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(31u64)); }
                        41 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(37u64)); }
                        _ => { rv |= top_bit; }
                    }
                }
                if rv < U256::from(64u64) { continue; }
                if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                if is_mul {
                    let y_out = mul_mod_p(yv, rv);
                    if y_out < rv * c_secp || y_out >= p - U256::from(3u64) * rv { continue; }
                    if (y_out % rv).is_zero() && y_out.bit(255) { continue; }
                    break (rv, yv, y_out);
                } else {
                    if yv < rv * c_secp || yv >= p - U256::from(3u64) * rv { continue; }
                    if (yv % rv).is_zero() && yv.bit(255) { continue; }
                    let y_out = mul_mod_p(yv, inv_mod_p(rv));
                    break (rv, yv, y_out);
                }
            };
            exp_r[lane] = rv;
            exp_out[lane] = yout;
            for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
            for j in 0..256 { if yin.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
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
                if vb < 8 { eprintln!("  [BIG4_N125 FAIL mul={is_mul}] lane={lane:2} r={:#x} r_ok={} ph={}", exp_r[lane], got_r == exp_r[lane], (sim.phase >> lane) & 1); }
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
    fn test_big4_n125_q620_cert() {
        use crate::point_add::cuts;
        let n = 125usize;
        let m = n - 1;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + m) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + m) as u16..620u16).collect();

        // 1. DIV(n = 125, Q = 620)
        {
            let (mut b, _sc) = super::super::div_621::emit_div_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let cs = cuts::piece_stats(&b.rows);
            let max_q = cs.max_q.expect("non-empty div_n125");
            assert!(max_q <= 619, "DIV n=125 max_q={max_q} > 619!");
            let (vb, rb, anc, pd, ph) = eval_big4_n125_batch(false, &b.rows, b"div620-n125-clean-v1", true);
            eprintln!("[M] DIV_620_N125 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={vb}/64 r_bad={rb} anc={anc} pd={pd} ph={ph}", cs.ops, cs.ccx, cs.hmr);
            assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "DIV n=125 64-shot FAILED!");
            b.x(y_w[0]);
            let (vvb, _, _, _, _) = eval_big4_n125_batch(false, &b.rows, b"div620-n125-valpoison", true);
            b.rows.pop();
            eprintln!("[M] DIV_620_N125 VALUE-POISON: val_bad={vvb}/64");
            assert_eq!(vvb, 64);
            let (post_ops, post_ccx, post_max_q) = run_post620_stats(&b.rows);
            eprintln!("[M] DIV_620_N125 POST620: post_ops={post_ops} post_ccx={post_ccx} post_max_q={post_max_q}");
            assert!(post_max_q <= 619);
            let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0, 0, 0, 0, 0);
            for batch in 0..64usize {
                let tag = format!("div620-n125-4096-b{batch:03}");
                let (vb, rb, anc, pd, ph) = eval_big4_n125_batch(false, &b.rows, tag.as_bytes(), false);
                tvb += vb; trb += rb; tanc += anc; tpd += pd; tph += ph;
            }
            eprintln!("[M] DIV_620_N125 4096-SHOT CERT: max_q={max_q} raw_ops={} post_ops={post_ops} val_bad={tvb}/4096 r_bad={trb} anc={tanc} pd={tpd} ph={tph}", cs.ops);
            assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0));
            drop(b);
            let (bp, _) = super::super::div_621::emit_div_621_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let (pvb, prb, panc, ppd, pph) = eval_big4_n125_batch(false, &bp.rows, b"div620-n125-phpoison", true);
            eprintln!("[M] DIV_620_N125 PHASE-POISON: val_bad={pvb} ph={pph}/64");
            assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
            assert!(pph > 0);
        }

        // 2. MUL(n = 125, Q = 620)
        {
            let (mut b, _sc) = super::super::mul_621::emit_mul_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let cs = cuts::piece_stats(&b.rows);
            let max_q = cs.max_q.expect("non-empty mul_n125");
            assert!(max_q <= 619, "MUL n=125 max_q={max_q} > 619!");
            let (vb, rb, anc, pd, ph) = eval_big4_n125_batch(true, &b.rows, b"mul620-n125-clean-v1", true);
            eprintln!("[M] MUL_620_N125 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={vb}/64 r_bad={rb} anc={anc} pd={pd} ph={ph}", cs.ops, cs.ccx, cs.hmr);
            assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "MUL n=125 64-shot FAILED!");
            b.x(y_w[0]);
            let (vvb, _, _, _, _) = eval_big4_n125_batch(true, &b.rows, b"mul620-n125-valpoison", true);
            b.rows.pop();
            eprintln!("[M] MUL_620_N125 VALUE-POISON: val_bad={vvb}/64");
            assert_eq!(vvb, 64);
            let (post_ops, post_ccx, post_max_q) = run_post620_stats(&b.rows);
            eprintln!("[M] MUL_620_N125 POST620: post_ops={post_ops} post_ccx={post_ccx} post_max_q={post_max_q}");
            assert!(post_max_q <= 619);
            let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0, 0, 0, 0, 0);
            for batch in 0..64usize {
                let tag = format!("mul620-n125-4096-b{batch:03}");
                let (vb, rb, anc, pd, ph) = eval_big4_n125_batch(true, &b.rows, tag.as_bytes(), false);
                tvb += vb; trb += rb; tanc += anc; tpd += pd; tph += ph;
            }
            eprintln!("[M] MUL_620_N125 4096-SHOT CERT: max_q={max_q} raw_ops={} post_ops={post_ops} val_bad={tvb}/4096 r_bad={trb} anc={tanc} pd={tpd} ph={tph}", cs.ops);
            assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0));
            drop(b);
            let (bp, _) = super::super::mul_621::emit_mul_621_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let (pvb, prb, panc, ppd, pph) = eval_big4_n125_batch(true, &bp.rows, b"mul620-n125-phpoison", true);
            eprintln!("[M] MUL_620_N125 PHASE-POISON: val_bad={pvb} ph={pph}/64");
            assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
            assert!(pph > 0);
        }
    }

    #[test]
    fn test_div620_prims_cert() {
        let p = p_secp();
        let _p512 = U512::from(p);
        let prime = PrimeSpec::secp256k1();
        let all_wires: Vec<u16> = (0..620u16).collect();
        let mut rng_s = 0xD1B54A32D192ED03u64;
        let mut nxt = || -> u64 {
            rng_s ^= rng_s << 13;
            rng_s ^= rng_s >> 7;
            rng_s ^= rng_s << 17;
            rng_s
        };

        // ---- 1. Test `horner_consume_1msb_const_r_odd` + `gt_const_r_half_odd` + `complement_minus1_const_r_odd` (w=131, top_bits=5, top_val=23) ----
        {
            let w = 131usize;
            let top_bits = 5usize;
            let top_val = 23usize; // bit 4 = 1 (MSB=1!), bits 0..4 = 7
            let m = w - 1 - top_bits; // 125
            let en_q = 0u16;
            let r_mid: Vec<u16> = (1..1 + m as u16).collect();
            let u_lo: Vec<u16> = (130..130 + (w - 2) as u16).collect();
            let rem: Vec<u16> = (260..260 + w as u16).collect();
            let tgt_gt = 400u16;
            let mut b = Builder::new();
            b.opt627 = true;
            horner_consume_1msb_const_r_odd(&mut b, &[en_q], &rem, &u_lo, &r_mid, top_bits, top_val, &all_wires);
            gt_const_r_half_odd(&mut b, &[en_q], &rem, &r_mid, top_bits, top_val, tgt_gt, &all_wires);
            let mut hs = Shake256::default();
            hs.update(b"div620-prim1");
            let mut xof = hs.finalize_xof();
            let mut s = Simulator::new(620, 65536, &mut xof);
            let mut exp_rem = [U256::ZERO; 64];
            let mut exp_gt = 0u64;
            for lane in 0..64usize {
                let active = (lane & 1) == 0;
                if active { s.qubits[en_q as usize] |= 1u64 << lane; }
                let mut r_val = U256::from(1u64);
                for i in 0..m {
                    if (nxt() & 1) != 0 {
                        s.qubits[r_mid[i] as usize] |= 1u64 << lane;
                        r_val.set_bit(1 + i, true);
                    }
                }
                for j in 0..top_bits {
                    if (top_val >> j) & 1 != 0 { r_val.set_bit(1 + m + j, true); }
                }
                let mut u_val = U256::ZERO;
                for i in 0..(w - 2) {
                    if (nxt() & 1) != 0 {
                        s.qubits[u_lo[i] as usize] |= 1u64 << lane;
                        u_val.set_bit(i, true);
                    }
                }
                let u_msb = (nxt() & 1) != 0;
                if u_msb {
                    s.qubits[rem[w - 1] as usize] |= 1u64 << lane;
                    u_val.set_bit(w - 2, true);
                }
                if active {
                    let prod: U512 = u_val.widening_mul(p);
                    let r512 = U512::from(r_val);
                    let rem_p = U256::from_limbs((prod % r512).into_limbs()[0..4].try_into().unwrap());
                    let neg_p = if rem_p.is_zero() { U256::ZERO } else { r_val - rem_p };
                    exp_rem[lane] = neg_p;
                    if neg_p > (r_val >> 1usize) { exp_gt |= 1u64 << lane; }
                } else if u_msb {
                    exp_rem[lane].set_bit(w - 1, true);
                }
            }
            let mut st = SimExecState::new();
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                s.apply_chunk(&mut st, op_buf.iter());
            }
            let mut bad = 0usize;
            for lane in 0..64usize {
                let mut got = U256::ZERO;
                for i in 0..w { if (s.qubits[rem[i] as usize] >> lane) & 1 != 0 { got.set_bit(i, true); } }
                if got != exp_rem[lane] { bad += 1; }
            }
            let gt_bad = (s.qubits[tgt_gt as usize] ^ exp_gt).count_ones();
            eprintln!("[M] PRIM1 horner_1msb+gt_half: ops={} bad={bad}/64 gt_bad={gt_bad} ph={}", b.rows.len(), s.phase.count_ones());
            assert_eq!((bad, gt_bad, s.phase.count_ones()), (0, 0, 0));
        }

        // ---- 2. Test `horner_even_quarter_top1_ctrl` + `xor_2x_plus_u1_ge_r4_top1` (k_fin = 131, w_q = 129) ----
        {
            let w_q = 129usize;
            let en_q = 0u16;
            let m_q: Vec<u16> = (1..1 + (w_q - 1) as u16).collect();
            let u_1 = 130u16;
            let u_hi2: Vec<u16> = (131..131 + (w_q - 1) as u16).collect();
            let acc_q: Vec<u16> = (260..260 + w_q as u16).collect();
            let tgt_ge = 400u16;
            let mut b = Builder::new();
            b.opt627 = true;
            horner_even_quarter_top1_ctrl(&mut b, &[en_q], &acc_q, &u_hi2, u_1, &m_q, &prime, &all_wires);
            xor_2x_plus_u1_ge_r4_top1(&mut b, &[en_q], &acc_q, u_1, &m_q, tgt_ge, &all_wires);
            let mut hs = Shake256::default();
            hs.update(b"div620-prim2");
            let mut xof = hs.finalize_xof();
            let mut s = Simulator::new(620, 65536, &mut xof);
            let mut exp_acc = [U256::ZERO; 64];
            let mut exp_ge = 0u64;
            for lane in 0..64usize {
                let active = (lane & 1) == 0;
                if active { s.qubits[en_q as usize] |= 1u64 << lane; }
                let mut r4 = U256::from(1u64) << (w_q - 1);
                for i in 0..(w_q - 1) {
                    let bit = if lane < 16 && i < (lane / 2) { false } else { (nxt() & 1) != 0 };
                    if bit {
                        s.qubits[m_q[i] as usize] |= 1u64 << lane;
                        r4.set_bit(i, true);
                    }
                }
                let r_full = r4 << 2usize;
                let u1_b = (nxt() & 1) != 0;
                if u1_b { s.qubits[u_1 as usize] |= 1u64 << lane; }
                let mut u_pos = U256::from(if u1_b { 3u64 } else { 1u64 });
                for i in 0..(w_q - 1) {
                    if (nxt() & 1) != 0 {
                        s.qubits[u_hi2[i] as usize] |= 1u64 << lane;
                        u_pos.set_bit(2 + i, true);
                    }
                }
                if active {
                    let prod: U512 = u_pos.widening_mul(p);
                    let rf512 = U512::from(r_full);
                    let rem_p = U256::from_limbs((prod % rf512).into_limbs()[0..4].try_into().unwrap());
                    let w1 = if rem_p.is_zero() { U256::ZERO } else { r_full - rem_p };
                    assert_eq!(w1.as_limbs()[0] & 3, u_pos.as_limbs()[0] & 3);
                    let r_q = w1 >> 2usize;
                    exp_acc[lane] = r_q;
                    if w1 > (r_full >> 1usize) { exp_ge |= 1u64 << lane; }
                }
            }
            let mut st = SimExecState::new();
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                s.apply_chunk(&mut st, op_buf.iter());
            }
            let mut bad = 0usize;
            for lane in 0..64usize {
                let mut got = U256::ZERO;
                for i in 0..w_q { if (s.qubits[acc_q[i] as usize] >> lane) & 1 != 0 { got.set_bit(i, true); } }
                if got != exp_acc[lane] { bad += 1; }
            }
            let ge_bad = (s.qubits[tgt_ge as usize] ^ exp_ge).count_ones();
            eprintln!("[M] PRIM2 horner_quarter+ge_r4: ops={} bad={bad}/64 ge_bad={ge_bad} ph={}", b.rows.len(), s.phase.count_ones());
            assert_eq!((bad, ge_bad, s.phase.count_ones()), (0, 0, 0));
        }

        // ---- 3. Test `emit_s6a_620` + `emit_s6b_restore_0to6` full 64-shot roundtrip + phase poison ----
        {
            let n = 131usize;
            let r_w: Vec<u16> = (0..n as u16).collect();
            let k_w: Vec<u16> = (n as u16..(n + 127) as u16).collect();
            let y: Vec<u16> = ((n + 127) as u16..(n + 127 + 256) as u16).collect();
            let pass: Vec<u16> = ((n + 127 + 256) as u16..620u16).collect();
            let run_s6_roundtrip = |omit_phase: bool| -> (usize, usize, usize, usize, usize, usize, usize, u16) {
                let mut b = Builder::new();
                b.opt627 = true;
                let mut nb = 60_000u16;
                let s6a_rec = emit_s6a_620(&mut b, &r_w, &y, &k_w, pass[0], || { let x = nb; nb += 1; x }, &all_wires);
                let ops_s6a = b.rows.len();
                emit_s6b_restore_0to6(&mut b, &r_w, &k_w, &y, &s6a_rec, pass[0], omit_phase, &prime, &all_wires);
                let ops_tot = b.rows.len();
                let mut hs = Shake256::default();
                hs.update(b"div620-s6a-s6b-rt");
                let mut xof = hs.finalize_xof();
                let mut s = Simulator::new(620, 65536, &mut xof);
                let mut r_init = [U256::ZERO; 64];
                let mut z_init = [U256::ZERO; 64];
                let mut rng2 = 0x123456789ABCDEF1u64;
                let mut nx = || -> u64 { rng2 ^= rng2 << 13; rng2 ^= rng2 >> 7; rng2 ^= rng2 << 17; rng2 };
                for lane in 0..64usize {
                    let w0 = nx();
                    let w1 = nx();
                    let w2 = nx() & 7;
                    let r = match lane {
                        0 => U256::from(741u64), // divides C!
                        1 => U256::from(256u64),
                        2 => U256::from(257u64),
                        3 => U256::from(44941u64), // divides C!
                        4..=19 => { // Case A: r < 2^127 with various t in 0..8
                            let t = lane % 8;
                            let mut rv = U256::from_limbs([w0, w1 & ((1u64 << 63) - 1), 0, 0]);
                            rv = (rv >> t) << t;
                            if t < 8 { rv.set_bit(t, true); }
                            if rv < U256::from(256u64) { rv |= U256::from(256u64); }
                            rv
                        }
                        20..=35 => { // Case B t=0 (all 16 top5 values 16..32!)
                            let tv = lane - 20;
                            let mut rv = U256::from_limbs([w0 | 1, w1, w2, 0]);
                            for j in 0..4 { rv.set_bit(126 + j, (tv >> j) & 1 != 0); }
                            rv.set_bit(130, true);
                            rv
                        }
                        36..=43 => { // Case B t=1 (various top bits)
                            let mut rv = U256::from_limbs([(w0 & !3) | 2, w1, w2, 0]);
                            rv.set_bit(127 + (lane % 4), true);
                            rv
                        }
                        44..=49 => { // Case B t=2
                            let mut rv = U256::from_limbs([(w0 & !7) | 4, w1, w2, 0]);
                            rv.set_bit(127 + (lane % 4), true);
                            rv
                        }
                        50..=55 => { // Case B t=3
                            let mut rv = U256::from_limbs([(w0 & !15) | 8, w1, w2, 0]);
                            rv.set_bit(127 + (lane % 4), true);
                            rv
                        }
                        _ => { // Case B t>=4 (16 | r, 32 | r, 64 | r, 128 | r)
                            let t = 4 + (lane % 5);
                            let mut rv = U256::from_limbs([w0, w1, w2, 0]);
                            rv = (rv >> t) << t;
                            rv.set_bit(t, true);
                            rv.set_bit(127 + (lane % 4), true);
                            rv
                        }
                    };
                    let zk = U256::from_limbs([nx(), nx(), nx(), nx() & ((1u64 << 63) - 1)]);
                    r_init[lane] = r;
                    z_init[lane] = zk;
                    for i in 0..n { if r.bit(i) { s.qubits[r_w[i] as usize] |= 1u64 << lane; } }
                    for i in 0..256 { if zk.bit(i) { s.qubits[y[i] as usize] |= 1u64 << lane; } }
                    for (idx, &pq) in pass.iter().enumerate() {
                        if ((w0.wrapping_add(idx as u64 * 13)) >> (idx % 32)) & 1 != 0 {
                            s.qubits[pq as usize] |= 1u64 << lane;
                        }
                    }
                }
                let pass_before: Vec<u64> = pass.iter().map(|&q| s.qubits[q as usize]).collect();
                let mut st = SimExecState::new();
                let mut op_buf = Vec::with_capacity(65536);
                for chunk in b.rows.chunks(65536) {
                    op_buf.clear();
                    for &row in chunk { op_buf.push(row_to_op(row)); }
                    s.apply_chunk(&mut st, op_buf.iter());
                }
                let (mut vb, mut rb) = (0usize, 0usize);
                for lane in 0..64usize {
                    let mut gr = U256::ZERO;
                    let mut gz = U256::ZERO;
                    for i in 0..n { if (s.qubits[r_w[i] as usize] >> lane) & 1 != 0 { gr.set_bit(i, true); } }
                    for i in 0..256 { if (s.qubits[y[i] as usize] >> lane) & 1 != 0 { gz.set_bit(i, true); } }
                    if gz != z_init[lane] || gr != r_init[lane] || ((s.phase >> lane) & 1 != 0 && !omit_phase) {
                        if vb < 24 { eprintln!("  [S6_RT] lane={lane:2} r={:#x} r_ok={} z_ok={} got={:#x} exp={:#x} ph={}", r_init[lane], gr == r_init[lane], gz == z_init[lane], gz.as_limbs()[0] & 0x7f, z_init[lane].as_limbs()[0] & 0x7f, (s.phase >> lane) & 1); }
                        if gz != z_init[lane] { vb += 1; }
                    }
                    if gr != r_init[lane] { rb += 1; }
                }
                let anc = k_w.iter().filter(|&&q| s.qubits[q as usize] != 0).count();
                let pd = pass.iter().enumerate().filter(|&(i, &q)| s.qubits[q as usize] != pass_before[i]).count();
                let ph = s.phase.count_ones() as usize;
                (ops_s6a, ops_tot - ops_s6a, vb, rb, anc, pd, ph, nb - 60_000)
            };
            let (ops_a, ops_b, vb, rb, anc, pd, ph, nbits) = run_s6_roundtrip(false);
            eprintln!("[M] PRIM3 S6a+S6b_restore 64-SHOT RT: ops_s6a={ops_a} ops_restore={ops_b} cl_bits={nbits} vb={vb}/64 rb={rb} anc={anc} pd={pd} ph={ph}");
            assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "S6a+S6b roundtrip FAILED!");
            let (_, _, pvb, prb, panc, ppd, pph, _) = run_s6_roundtrip(true);
            eprintln!("[M] PRIM3 S6a+S6b PHASE-POISON: vb={pvb} ph={pph}/64");
            assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
            assert!(pph > 0, "S6a phase poison MUST fire!");
        }
    }

    fn eval_div_620_n131_batch(
        rows: &[Row],
        seed: &[u8],
        inject_corners: bool,
    ) -> (usize, usize, usize, usize, usize) {
        use sha3::digest::XofReader;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << 130;
        let top_alo = U256::from(1u64) << 126;
        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();

        let mut sim = Simulator::new(620, 65536, &mut xof_sim);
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
                        0..=11 => { rv &= top_alo - U256::from(1u64); } // A-Lo
                        12..=15 => { rv = (rv & (top_alo - U256::from(1u64))) | top_alo; } // w_r=127 (B5a/B6a)
                        16..=19 => { rv = (rv & ((U256::from(1u64) << 127) - U256::from(1u64))) | (U256::from(1u64) << 127); } // w_r=128
                        20..=23 => { rv = (rv & ((U256::from(1u64) << 128) - U256::from(1u64))) | (U256::from(1u64) << 128); } // w_r=129
                        24..=27 => { rv = (rv & ((U256::from(1u64) << 129) - U256::from(1u64))) | (U256::from(1u64) << 129); } // w_r=130
                        28 => { rv = top_bit + U256::from(15u64); } // B1 t=0
                        29 => { rv = top_bit + U256::from(18u64); } // B1 t=1
                        30 => { rv = top_bit + U256::from(20u64); } // B1 t=2
                        31 => { rv = top_bit + U256::from(24u64); } // B1 t=3
                        32 => { rv = top_bit + U256::from(32u64); } // B1 t=5
                        33 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 g=2 t=0
                        34 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(12u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 g=2 t=2
                        35 => { rv = U256::from(3u64) * ((top_bit >> 1) - U256::from(5u64)); yv = (yv / U256::from(3u64)) * U256::from(3u64); } // B2/B3a g=3
                        36 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // B3a g=5
                        37 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(29u64)); yv = (yv / U256::from(9u64)) * U256::from(9u64); } // B4a g=9
                        38 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(31u64)); yv = (yv / U256::from(17u64)) * U256::from(17u64); } // B5a g=17
                        39 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(37u64)); yv = (yv / U256::from(33u64)) * U256::from(33u64); } // B6a g=33
                        40 => { rv = U256::from(65u64) * ((top_bit >> 6) + U256::from(41u64)); yv = (yv / U256::from(65u64)) * U256::from(65u64); } // B7a g=65
                        41 => { rv = U256::from(129u64) * ((top_bit >> 7) + U256::from(43u64)); yv = (yv / U256::from(129u64)) * U256::from(129u64); } // B8+ g=129
                        42 => { rv = top_bit + U256::from(12345u64); yv = ((yv >> 1usize) / rv) * rv; } // r'=1
                        43 => { rv = top_bit + U256::from(12346u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 1usize); } // r'=2
                        _ => { rv |= top_bit; }
                    }
                }
                if rv >= U256::from(256u64) && yv < p - U256::from(3u64) * rv && yv >= rv * c_secp {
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
            if got_y != exp_out[lane] || got_r != exp_r[lane] || ((sim.phase >> lane) & 1 != 0) {
                if vb < 16 { eprintln!("  [DIV620] lane={lane:2} r={:#x} r_ok={} y_ok={} ph={}", exp_r[lane], got_r == exp_r[lane], got_y == exp_out[lane], (sim.phase >> lane) & 1); }
                if got_y != exp_out[lane] { vb += 1; }
            }
            if got_r != exp_r[lane] { rb += 1; }
        }
        let anc = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
        let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
        let ph = sim.phase.count_ones() as usize;
        (vb, rb, anc, pd, ph)
    }

    #[test]
    fn test_div_620_n131_cert() {
        use crate::point_add::cuts;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();

        let (mut b, sc, n_cl) = emit_div_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty div_620");
        eprintln!("[M] DIV_620_N131 BUILD: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl}", cs.ops, cs.ccx, cs.hmr);
        for &(name, ops, ccx) in &sc {
            eprintln!("    stage {name:20}: ops={ops:10} ccx={ccx:9}");
        }
        assert!(max_q <= 619, "DIV_620 n=131 max_q={max_q} > 619!");
        let (vb, rb, anc, pd, ph) = eval_div_620_n131_batch(&b.rows, b"div620-n131-clean-v1", true);
        eprintln!("[M] DIV_620_N131 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={vb}/64 r_bad={rb} anc={anc} pd={pd} ph={ph}", cs.ops, cs.ccx, cs.hmr);
        assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "DIV_620 n=131 64-shot FAILED!");
        b.x(y_w[0]);
        let (vvb, _, _, _, _) = eval_div_620_n131_batch(&b.rows, b"div620-n131-valpoison", true);
        b.rows.pop();
        eprintln!("[M] DIV_620_N131 VALUE-POISON: val_bad={vvb}/64");
        assert_eq!(vvb, 64);
        let (post_ops, post_ccx, post_max_q) = run_post620_stats(&b.rows);
        eprintln!("[M] DIV_620_N131 POST620: post_ops={post_ops} post_ccx={post_ccx} post_max_q={post_max_q}");
        assert!(post_max_q <= 619);
        drop(b);

        let (bp, _, _) = emit_div_620_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let (pvb, prb, panc, ppd, pph) = eval_div_620_n131_batch(&bp.rows, b"div620-n131-ms1poison", true);
        eprintln!("[M] DIV_620_N131 PHASE-POISON(ms1): val_bad={pvb} ph={pph}/64");
        assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
        assert!(pph > 0);
    }

    #[test]
    fn test_div_620_n131_cert_4096() {
        use crate::point_add::cuts;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();

        let (b, _, n_cl) = emit_div_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty div_620");
        assert!(max_q <= 619);

        let rows_ref: &[Row] = &b.rows;
        let results: Vec<(usize, usize, usize, usize, usize)> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..8usize).map(|tid| {
                s.spawn(move || {
                    let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0usize, 0, 0, 0, 0);
                    for batch in (tid * 8)..((tid + 1) * 8) {
                        let seed = format!("div620-n131-4096-b{batch:02}");
                        let (vb, rb, anc, pd, ph) = eval_div_620_n131_batch(rows_ref, seed.as_bytes(), batch < 4);
                        tvb += vb; trb += rb; tanc += anc; tpd += pd; tph += ph;
                        if vb + rb + anc + pd + ph > 0 {
                            eprintln!("[FAIL] DIV_620_N131 4096 batch={batch}: vb={vb} rb={rb} anc={anc} pd={pd} ph={ph}");
                            break;
                        }
                    }
                    (tvb, trb, tanc, tpd, tph)
                })
            }).collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let (mut tot_vb, mut tot_rb, mut tot_anc, mut tot_pd, mut tot_ph) = (0usize, 0, 0, 0, 0);
        for (vb, rb, anc, pd, ph) in results {
            tot_vb += vb; tot_rb += rb; tot_anc += anc; tot_pd += pd; tot_ph += ph;
        }
        eprintln!(
            "[M] DIV_620_N131 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl} val_bad={tot_vb}/4096 r_bad={tot_rb} anc={tot_anc} pd={tot_pd} ph={tot_ph}",
            cs.ops, cs.ccx, cs.hmr
        );
        assert_eq!((tot_vb, tot_rb, tot_anc, tot_pd, tot_ph), (0, 0, 0, 0, 0));
    }

    #[test]
    fn test_div_620_stage_probe() {
        use sha3::digest::XofReader;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();

        // Reproduce exact wire maps from emit_div_620_impl:
        let mut dummy_b = Builder::new();
        let l_lo: Vec<u16> = r_w.clone();
        let mut y_tmp: Vec<u16> = y_w.clone();
        let mut r_lo_tmp: Vec<u16> = clean_w.clone();
        let [r_top, sign, l_top, hi] = divide_reduced_620_r256(&mut dummy_b, &l_lo, &mut y_tmp, &mut r_lo_tmp);
        let y_orig_248 = y_tmp;
        let mut r_reg = r_lo_tmp.clone();
        r_reg.push(r_top);
        let r_w_join = l_lo.clone();
        let mut y_join = y_orig_248.clone();
        y_join.push(l_top);
        y_join.push(r_reg[n]);
        y_join.push(sign);
        y_join.push(hi);
        y_join.push(r_reg[0]);
        y_join.push(r_reg[1]);
        y_join.push(r_reg[2]);
        y_join.push(r_reg[3]);
        let k_w_join: Vec<u16> = r_reg[4..n].to_vec();

        let (b, sc, _) = emit_div_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << 130;
        let top_alo = U256::from(1u64) << 126;
        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
        let mut h = Shake256::default();
        h.update(b"div620-stage-probe-v1");
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(b"div620-stage-probe-v1-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(620, 65536, &mut xof_sim);
        let mut st = SimExecState::new();
        let mut exp_r = [U256::ZERO; 64];
        let mut exp_y = [U256::ZERO; 64];
        let mut exp_zk = [U256::ZERO; 64];
        let mut exp_k = [U256::ZERO; 64];
        let mut exp_qr = [U256::ZERO; 64];
        let mut exp_rr = [U256::ZERO; 64];
        for i in 0..pass_w.len() {
            let mut b8 = [0u8; 8];
            xof.read(&mut b8);
            sim.qubits[pass_w[i] as usize] = u64::from_le_bytes(b8);
        }
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let (rv, yv) = loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                let mut yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                match lane {
                    0..=11 => { rv &= top_alo - U256::from(1u64); }
                    12..=15 => { rv = (rv & (top_alo - U256::from(1u64))) | top_alo; }
                    16..=19 => { rv = (rv & ((U256::from(1u64) << 127) - U256::from(1u64))) | (U256::from(1u64) << 127); }
                    20..=23 => { rv = (rv & ((U256::from(1u64) << 128) - U256::from(1u64))) | (U256::from(1u64) << 128); }
                    24..=27 => { rv = (rv & ((U256::from(1u64) << 129) - U256::from(1u64))) | (U256::from(1u64) << 129); }
                    28 => { rv = top_bit + U256::from(15u64); }
                    29 => { rv = top_bit + U256::from(18u64); }
                    30 => { rv = top_bit + U256::from(20u64); }
                    31 => { rv = top_bit + U256::from(24u64); }
                    32 => { rv = top_bit + U256::from(32u64); }
                    33 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); }
                    34 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(12u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); }
                    35 => { rv = U256::from(3u64) * ((top_bit >> 1) - U256::from(5u64)); yv = (yv / U256::from(3u64)) * U256::from(3u64); }
                    36 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); }
                    37 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(29u64)); yv = (yv / U256::from(9u64)) * U256::from(9u64); }
                    38 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(31u64)); yv = (yv / U256::from(17u64)) * U256::from(17u64); }
                    39 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(37u64)); yv = (yv / U256::from(33u64)) * U256::from(33u64); }
                    40 => { rv = U256::from(65u64) * ((top_bit >> 6) + U256::from(41u64)); yv = (yv / U256::from(65u64)) * U256::from(65u64); }
                    41 => { rv = U256::from(129u64) * ((top_bit >> 7) + U256::from(43u64)); yv = (yv / U256::from(129u64)) * U256::from(129u64); }
                    42 => { rv = top_bit + U256::from(12345u64); yv = ((yv >> 1usize) / rv) * rv; }
                    43 => { rv = top_bit + U256::from(12346u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 1usize); }
                    _ => { rv |= top_bit; }
                }
                if rv >= U256::from(256u64) && yv < p - U256::from(3u64) * rv && yv >= rv * c_secp {
                    if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                    if (yv % rv).is_zero() && yv.bit(255) { continue; }
                    break (rv, yv);
                }
            };
            exp_r[lane] = rv;
            exp_y[lane] = yv;
            exp_qr[lane] = yv / rv;
            exp_rr[lane] = yv % rv;
            let z = mul_mod_p(yv, inv_mod_p(rv));
            // Compute exact k = (-R_r * P^{-1}) mod r = (z * r - yv) / p:
            let z512 = U512::from(z);
            let r512 = U512::from(rv);
            let y512 = U512::from(yv);
            let p512 = U512::from(p);
            let k512 = (z512 * r512 - y512) / p512;
            exp_k[lane] = U256::from_le_slice(&k512.to_le_bytes::<64>()[0..32]);
            exp_zk[lane] = exp_qr[lane] * rv + exp_k[lane];
            for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
            for j in 0..256 { if yv.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
        }

        let read_u256 = |qubits: &[u64], wires: &[u16], lane: usize| -> U256 {
            let mut v = U256::ZERO;
            for (j, &q) in wires.iter().enumerate() {
                if (qubits[q as usize] >> lane) & 1 != 0 { v.set_bit(j, true); }
            }
            v
        };

        let mut offset = 0usize;
        let mut op_buf = Vec::with_capacity(65536);
        for &(name, ops, _) in &sc {
            let slice = &b.rows[offset..offset + ops];
            for chunk in slice.chunks(65536) {
                op_buf.clear();
                for &r in chunk { op_buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            offset += ops;
            if name == "S1_P0a_r256" {
                let mut bad = 0usize;
                for lane in 0..64 {
                    let qr = read_u256(&sim.qubits, &y_orig_248, lane);
                    let rr = read_u256(&sim.qubits, &r_reg[0..n], lane);
                    let r_got = read_u256(&sim.qubits, &l_lo, lane);
                    let c_ok = ((sim.qubits[r_top as usize] >> lane) & 1 == 0)
                        && ((sim.qubits[sign as usize] >> lane) & 1 == 0)
                        && ((sim.qubits[l_top as usize] >> lane) & 1 == 0)
                        && (((sim.qubits[hi as usize] >> lane) & 1 != 0) == (exp_r[lane] >= top_alo));
                    if qr != exp_qr[lane] || rr != exp_rr[lane] || r_got != exp_r[lane] || !c_ok {
                        bad += 1;
                        if bad <= 6 { eprintln!("  [S1 FAIL] lane={lane} qr_ok={} rr_ok={} r_ok={} c_ok={}", qr==exp_qr[lane], rr==exp_rr[lane], r_got==exp_r[lane], c_ok); }
                    }
                }
                eprintln!("[PROBE] After S1_P0a_r256: bad={bad}/64");
            }
            if name == "S4B_Walk2_S51_Hi" {
                let mut alo_r_ok = 0usize;
                let mut hi_ok = 0usize;
                for lane in 0..64 {
                    let rg = read_u256(&sim.qubits, &l_lo, lane);
                    if lane < 12 {
                        if rg == exp_r[lane] { alo_r_ok += 1; }
                    } else {
                        let kg = read_u256(&sim.qubits, &r_reg[0..n], lane);
                        let qr = read_u256(&sim.qubits, &y_orig_248, lane);
                        let s0 = (sim.qubits[sign as usize] >> lane) & 1 == 0;
                        let rtop0 = (sim.qubits[r_reg[n] as usize] >> lane) & 1 == 0;
                        let ltop0 = (sim.qubits[l_top as usize] >> lane) & 1 == 0;
                        let hi1 = (sim.qubits[hi as usize] >> lane) & 1 == 1;
                        if rg == exp_r[lane] && kg == exp_k[lane] && qr == exp_qr[lane] && s0 && rtop0 && ltop0 && hi1 {
                            hi_ok += 1;
                        } else {
                            eprintln!("  [S4B_Hi FAIL] lane={lane:2} r_ok={} k_ok={} qr_ok={} s0={} rt0={} lt0={} hi1={} r={:#x}",
                                rg==exp_r[lane], kg==exp_k[lane], qr==exp_qr[lane], s0, rtop0, ltop0, hi1, exp_r[lane]);
                        }
                    }
                }
                eprintln!("[PROBE] After S4B_Walk2_S51_Hi: alo_r_ok={alo_r_ok}/12 hi_ok={hi_ok}/52");
            }
            if name == "S5_PackAlign" || name == "S6b_restore_0to6" {
                let (mut alo_ok, mut hi_ok, mut ph_alo, mut ph_hi) = (0usize, 0usize, 0usize, 0usize);
                for lane in 0..64 {
                    let rg = read_u256(&sim.qubits, &r_w_join, lane);
                    let yg = read_u256(&sim.qubits, &y_join, lane);
                    let kg = read_u256(&sim.qubits, &k_w_join, lane);
                    let ph = (sim.phase >> lane) & 1;
                    let ok = rg == exp_r[lane] && yg == exp_zk[lane] && kg.is_zero();
                    if lane < 12 {
                        if ok { alo_ok += 1; }
                        if ph != 0 { ph_alo += 1; }
                        if !ok || (name == "S6b_restore_0to6" && ph != 0) {
                            eprintln!("  [{name} ALO] lane={lane:2} r_ok={} zk_ok={} k0={} ph={ph}", rg==exp_r[lane], yg==exp_zk[lane], kg.is_zero());
                        }
                    } else {
                        if ok { hi_ok += 1; }
                        if ph != 0 { ph_hi += 1; }
                        if !ok || (name == "S6b_restore_0to6" && ph != 0) {
                            eprintln!("  [{name} HI ] lane={lane:2} r_ok={} zk_ok={} k0={} ph={ph} r={:#x}", rg==exp_r[lane], yg==exp_zk[lane], kg.is_zero(), exp_r[lane]);
                        }
                    }
                }
                eprintln!("[PROBE] After {name}: alo_ok={alo_ok}/12 hi_ok={hi_ok}/52 ph_alo={ph_alo}/12 ph_hi={ph_hi}/52");
            }
        }
    }

    #[test]
    fn test_mul_620_part1_cert() {
        use crate::point_add::cuts;
        use sha3::digest::XofReader;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();
        let all_wires: Vec<u16> = (0..620u16).collect();
        let prime = PrimeSpec::secp256k1();
        let p = p_secp();

        // 1. Test `horner_consume_1lsb_const_r_odd` (w = 131, top_bits = 5):
        {
            let top_bits = 5usize;
            let top_val = 23usize; // MSB 1 -> r_eff in [2^130, 2^131)
            let w = 131usize;
            let m = w - 1 - top_bits; // 125
            let ctrl = 0u16;
            let r_mid: Vec<u16> = (1..=m as u16).collect();
            let u_hi: Vec<u16> = ((m + 1) as u16..(m + w - 1) as u16).collect();
            let rem: Vec<u16> = ((m + w - 1) as u16..(m + 2 * w - 1) as u16).collect();
            let all_w: Vec<u16> = (0..620u16).collect();
            let mut b = Builder::new();
            b.opt627 = true;
            horner_consume_1lsb_const_r_odd(&mut b, &[ctrl], &rem, &u_hi, &r_mid, top_bits, top_val, &all_w);
            let ops = b.rows.len();
            let mut h = Shake256::default();
            h.update(b"mul620-prim-1lsb-v1");
            let mut xof = h.finalize_xof();
            let mut hs = Shake256::default();
            hs.update(b"mul620-prim-1lsb-v1-sim");
            let mut xof_sim = hs.finalize_xof();
            let mut sim = Simulator::new(620, 65536, &mut xof_sim);
            let mut st = SimExecState::new();
            let mut exp_rem = [U256::ZERO; 64];
            let p512 = U512::from(p);
            for lane in 0..64usize {
                let mask = 1u64 << lane;
                let en_v = (lane & 1) == 1 || lane < 48;
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let rm = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & ((U256::from(1u64) << m) - U256::from(1u64));
                let r_eff = U256::from(1u64) + (rm << 1usize) + (U256::from(top_val as u64) << (1 + m));
                let u_full = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) & ((U256::from(1u64) << (w - 1)) - U256::from(1u64));
                let u_0 = u_full.bit(0);
                let u_h = u_full >> 1usize;
                if en_v { sim.qubits[ctrl as usize] |= mask; }
                for j in 0..m { if rm.bit(j) { sim.qubits[r_mid[j] as usize] |= mask; } }
                for j in 0..(w - 2) { if u_h.bit(j) { sim.qubits[u_hi[j] as usize] |= mask; } }
                if u_0 { sim.qubits[rem[w - 1] as usize] |= mask; }
                if en_v {
                    let r512 = U512::from(r_eff);
                    let prod = (p512 * U512::from(u_full)) % r512;
                    let neg = if prod.is_zero() { U512::ZERO } else { r512 - prod };
                    exp_rem[lane] = U256::from_le_slice(&neg.to_le_bytes::<64>()[0..32]);
                } else {
                    if u_0 { exp_rem[lane] = U256::from(1u64) << (w - 1); }
                }
            }
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                op_buf.clear();
                for &r in chunk { op_buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            let mut bad = 0usize;
            for lane in 0..64 {
                let mut got = U256::ZERO;
                for j in 0..w { if (sim.qubits[rem[j] as usize] >> lane) & 1 != 0 { got.set_bit(j, true); } }
                if got != exp_rem[lane] { bad += 1; }
            }
            let ph = sim.phase.count_ones() as usize;
            eprintln!("[M] MUL_620 PRIM_1LSB: ops={ops} bad={bad}/64 ph={ph}");
            assert_eq!((bad, ph), (0, 0), "horner_consume_1lsb_const_r_odd FAILED!");
        }

        // 2. Test `M1_620_Hi` + `A-Lo` (with exact classical phase verification on all 52 A-Hi U B lanes!):
        let mut b = Builder::new();
        b.opt627 = true;
        let mut next_bit = 60_000u16;
        let mut alloc_bit = || -> u16 { let bt = next_bit; next_bit += 1; bt };
        let m1_rec = emit_m1_620_hi(&mut b, &r_w, &y_w, &clean_w, pass_w[0], &mut alloc_bit, &all_wires);
        let ops_m1 = b.rows.len();
        emit_mul_620_alo(&mut b, &r_w, &y_w, &clean_w, &pass_w, &mut alloc_bit, false, false, false, &prime, &all_wires);
        let ops_alo = b.rows.len() - ops_m1;
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty mul_620 p1");
        eprintln!("[M] MUL_620 PART1 BUILD: max_q={max_q} ops_m1={ops_m1} ops_alo={ops_alo} total_ops={} hmr={} cl_bits={}", cs.ops, cs.hmr, next_bit - 60_000);
        assert!(max_q <= 619);

        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
        let top_alo = U256::from(1u64) << 125;
        let top_bit = U256::from(1u64) << 130;
        let mut h = Shake256::default();
        h.update(b"mul620-part1-v1");
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(b"mul620-part1-v1-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(620, 65536, &mut xof_sim);
        let mut st = SimExecState::new();
        let mut init_pass = vec![0u64; pass_w.len()];
        for i in 0..pass_w.len() {
            let mut b8 = [0u8; 8];
            xof.read(&mut b8);
            init_pass[i] = u64::from_le_bytes(b8);
            sim.qubits[pass_w[i] as usize] = init_pass[i];
        }
        let mut exp_r = [U256::ZERO; 64];
        let mut exp_out = [U256::ZERO; 64];
        let mut exp_k = [U256::ZERO; 64];
        let p512 = U512::from(p);
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let (rv, yv) = loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                let yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                match lane {
                    0..=11 => { rv &= top_alo - U256::from(1u64); } // A-Lo r < 2^125
                    12..=17 => { rv = (rv & (top_alo - U256::from(1u64))) | top_alo; } // 2^125..2^126
                    18..=21 => { rv = (rv & ((U256::from(1u64) << 128) - U256::from(1u64))) | (U256::from(1u64) << 128); }
                    22..=25 => { rv = (rv & ((U256::from(1u64) << 129) - U256::from(1u64))) | (U256::from(1u64) << 129); }
                    26..=33 => { rv |= top_bit; rv |= U256::from(1u64); } // odd r >= 2^130
                    34..=37 => { rv |= top_bit; rv = (rv & !U256::from(3u64)) | U256::from(2u64); } // 2 || r
                    38..=41 => { rv |= top_bit; rv = (rv & !U256::from(7u64)) | U256::from(4u64); } // 4 || r
                    42..=45 => { rv |= top_bit; rv = (rv & !U256::from(15u64)) | U256::from(8u64); } // 8 || r
                    46..=51 => { rv |= top_bit; rv &= !U256::from(15u64); } // 16 | r
                    _ => { rv |= top_alo; }
                }
                if rv >= U256::from(256u64) { break (rv, yv); }
            };
            exp_r[lane] = rv;
            let prod = U512::from(yv) * U512::from(rv);
            let k512 = prod / p512;
            let out512 = prod % p512;
            exp_k[lane] = U256::from_le_slice(&k512.to_le_bytes::<64>()[0..32]);
            exp_out[lane] = U256::from_le_slice(&out512.to_le_bytes::<64>()[0..32]);
            for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
            for j in 0..256 { if yv.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
        }
        let mut op_buf = Vec::with_capacity(65536);
        for chunk in b.rows.chunks(65536) {
            op_buf.clear();
            for &r in chunk { op_buf.push(row_to_op(r)); }
            sim.apply_chunk(&mut st, op_buf.iter());
        }
        let (mut vb, mut rb, mut ph_alo_bad, mut ph_hi_bad) = (0usize, 0usize, 0usize, 0usize);
        for lane in 0..64usize {
            let mut got_r = U256::ZERO;
            let mut got_y = U256::ZERO;
            for j in 0..n { if (sim.qubits[r_w[j] as usize] >> lane) & 1 != 0 { got_r.set_bit(j, true); } }
            for j in 0..256 { if (sim.qubits[y_w[j] as usize] >> lane) & 1 != 0 { got_y.set_bit(j, true); } }
            if got_r != exp_r[lane] { rb += 1; }
            if got_y != exp_out[lane] {
                vb += 1;
                if vb <= 8 { eprintln!("  [MUL_P1 VAL FAIL] lane={lane} r={:#x}", exp_r[lane]); }
            }
            let got_ph = ((sim.phase >> lane) & 1) as u8;
            if exp_r[lane] < top_alo {
                if got_ph != 0 { ph_alo_bad += 1; }
            } else {
                // Compute exact expected phase from classical measurement bits in sim.bits!
                let rv = exp_r[lane];
                let kv = exp_k[lane];
                let t_eff = (rv.as_limbs()[0].trailing_zeros() as usize).min(4);
                let mut exp_ph = 0u8;
                for j in 0..125usize {
                    if kv.bit(j + t_eff) && ((sim.bits[m1_rec.m_k_lo[j] as usize] >> lane) & 1 != 0) {
                        exp_ph ^= 1;
                    }
                }
                for &(spec, k_idx, mb) in &m1_rec.hi_bits {
                    // Check if rv matches spec:
                    let n_eff = n - spec.hi_zero_bits;
                    let top_start = n_eff - spec.top_bits;
                    let mut m = t_eff == spec.t_shift;
                    for j in n_eff..n { if rv.bit(j) { m = false; } }
                    for j in 0..spec.top_bits {
                        if rv.bit(top_start + j) != (((spec.top_val >> j) & 1) != 0) { m = false; }
                    }
                    if m && kv.bit(k_idx) && ((sim.bits[mb as usize] >> lane) & 1 != 0) {
                        exp_ph ^= 1;
                    }
                }
                if got_ph != exp_ph {
                    ph_hi_bad += 1;
                    if ph_hi_bad <= 8 { eprintln!("  [MUL_P1 PH FAIL] lane={lane} r={:#x} got={got_ph} exp={exp_ph}", rv); }
                }
            }
        }
        let anc = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
        let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
        eprintln!("[M] MUL_620 PART1 64-SHOT CERT: vb={vb}/64 rb={rb} anc={anc} pd={pd} ph_alo_bad={ph_alo_bad}/12 ph_hi_bad={ph_hi_bad}/52");
        assert_eq!((vb, rb, anc, pd, ph_alo_bad, ph_hi_bad), (0, 0, 0, 0, 0, 0), "MUL_620 PART1 FAILED!");
    }

    fn eval_mul_620_n131_batch(
        rows: &[Row],
        seed: &[u8],
        inject_corners: bool,
    ) -> (usize, usize, usize, usize, usize) {
        use sha3::digest::XofReader;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << 130;
        let top_alo = U256::from(1u64) << 125;
        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();

        let mut sim = Simulator::new(620, 65536, &mut xof_sim);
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
            let (rv, y_in, y_out) = loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                let mut yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                if inject_corners {
                    match lane {
                        0..=11 => { rv &= top_alo - U256::from(1u64); } // A-Lo r < 2^125
                        12..=15 => { rv = (rv & (top_alo - U256::from(1u64))) | top_alo; } // B6a w_r=126
                        16..=19 => { rv = (rv & ((U256::from(1u64) << 126) - U256::from(1u64))) | (U256::from(1u64) << 126); } // B5a
                        20..=23 => { rv = (rv & ((U256::from(1u64) << 127) - U256::from(1u64))) | (U256::from(1u64) << 127); } // B4a
                        24..=27 => { rv = (rv & ((U256::from(1u64) << 128) - U256::from(1u64))) | (U256::from(1u64) << 128); } // B3a
                        28..=31 => { rv = (rv & ((U256::from(1u64) << 129) - U256::from(1u64))) | (U256::from(1u64) << 129); } // B2
                        32 => { rv = top_bit + U256::from(15u64); } // B1 t=0
                        33 => { rv = top_bit + U256::from(18u64); } // B1 t=1
                        34 => { rv = top_bit + U256::from(20u64); } // B1 t=2
                        35 => { rv = top_bit + U256::from(24u64); } // B1 t=3
                        36 => { rv = top_bit + U256::from(32u64); } // B1 t=5
                        37 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 g=2 t=0
                        38 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(12u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 g=2 t=2
                        39 => { rv = U256::from(3u64) * ((top_bit >> 1) - U256::from(5u64)); yv = (yv / U256::from(3u64)) * U256::from(3u64); } // B2/B3a g=3
                        40 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // B3a g=5
                        41 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(29u64)); yv = (yv / U256::from(9u64)) * U256::from(9u64); } // B4a g=9
                        42 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(31u64)); yv = (yv / U256::from(17u64)) * U256::from(17u64); } // B5a g=17
                        43 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(37u64)); yv = (yv / U256::from(33u64)) * U256::from(33u64); } // B6a g=33
                        44 => { rv = U256::from(65u64) * ((top_bit >> 6) + U256::from(41u64)); yv = (yv / U256::from(65u64)) * U256::from(65u64); } // B7a g=65 (t=0)
                        45 => { rv = U256::from(64u64) * ((top_bit >> 6) + U256::from(40u64)); yv = (yv / U256::from(64u64)) * U256::from(64u64); } // B7a g=64 (t>=3)
                        46 => { rv = U256::from(129u64) * ((top_bit >> 7) + U256::from(43u64)); yv = (yv / U256::from(129u64)) * U256::from(129u64); } // B8+ g=129
                        47 => { rv = top_bit + U256::from(12345u64); yv = ((yv >> 1usize) / rv) * rv; } // r'=1
                        48 => { rv = top_bit + U256::from(12346u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 1usize); } // r'=2
                        49 => { rv = top_bit + U256::from(12348u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 2usize); } // r'=4
                        50 => { rv = U256::from(3u64) * ((top_bit / U256::from(3u64)) + U256::from(7u64)); yv = ((yv >> 1usize) / rv) * rv + (rv / U256::from(3u64)); } // r'=3
                        _ => { rv |= top_bit; }
                    }
                }
                // Treat yv as y_out (to ensure special gcd(y_out, r) corners hit directly!) and compute y_in = y_out * r^{-1} mod p:
                if rv >= U256::from(256u64) && yv < p - U256::from(3u64) * rv && yv >= rv * c_secp {
                    if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                    if (yv % rv).is_zero() && yv.bit(255) { continue; }
                    let y_in = mul_mod_p(yv, inv_mod_p(rv));
                    break (rv, y_in, yv);
                }
            };
            exp_r[lane] = rv;
            exp_out[lane] = y_out;
            for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
            for j in 0..256 { if y_in.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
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
            if got_y != exp_out[lane] || got_r != exp_r[lane] || ((sim.phase >> lane) & 1 != 0) {
                if vb < 24 { eprintln!("  [MUL620] lane={lane:2} r={:#x} r_ok={} y_ok={} ph={}", exp_r[lane], got_r == exp_r[lane], got_y == exp_out[lane], (sim.phase >> lane) & 1); }
                if got_y != exp_out[lane] { vb += 1; }
            }
            if got_r != exp_r[lane] { rb += 1; }
        }
        let anc = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
        let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
        let ph = sim.phase.count_ones() as usize;
        (vb, rb, anc, pd, ph)
    }

    #[test]
    fn test_mul_620_n131_cert() {
        use crate::point_add::cuts;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();

        let (mut b, sc, n_cl) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty mul_620");
        eprintln!("[M] MUL_620_N131 BUILD: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl}", cs.ops, cs.ccx, cs.hmr);
        for &(name, ops, ccx) in &sc {
            eprintln!("    stage {name:20}: ops={ops:10} ccx={ccx:9}");
        }
        assert!(max_q <= 619, "MUL_620 n=131 max_q={max_q} > 619!");
        let (vb, rb, anc, pd, ph) = eval_mul_620_n131_batch(&b.rows, b"mul620-n131-clean-v1", true);
        eprintln!("[M] MUL_620_N131 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={vb}/64 r_bad={rb} anc={anc} pd={pd} ph={ph}", cs.ops, cs.ccx, cs.hmr);
        assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "MUL_620 n=131 64-shot FAILED!");
        b.x(y_w[0]);
        let (vvb, _, _, _, _) = eval_mul_620_n131_batch(&b.rows, b"mul620-n131-valpoison", true);
        b.rows.pop();
        eprintln!("[M] MUL_620_N131 VALUE-POISON: val_bad={vvb}/64");
        assert_eq!(vvb, 64);
        let (post_ops, post_ccx, post_max_q) = run_post620_stats(&b.rows);
        eprintln!("[M] MUL_620_N131 POST620: post_ops={post_ops} post_ccx={post_ccx} post_max_q={post_max_q}");
        assert!(post_max_q <= 619);
        drop(b);

        let (bp, _, _) = emit_mul_620_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let (pvb, prb, panc, ppd, pph) = eval_mul_620_n131_batch(&bp.rows, b"mul620-n131-m1poison", true);
        eprintln!("[M] MUL_620_N131 PHASE-POISON(m1): val_bad={pvb} ph={pph}/64");
        assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
        assert!(pph > 0);
        drop(bp);

        let (bp4, _, _) = emit_mul_620_impl(&r_w, &y_w, &clean_w, &pass_w, 60_000, false, true);
        let (p4vb, p4rb, p4anc, p4pd, p4ph) = eval_mul_620_n131_batch(&bp4.rows, b"mul620-n131-m4poison", true);
        eprintln!("[M] MUL_620_N131 PHASE-POISON(m4): val_bad={p4vb} ph={p4ph}/64");
        assert_eq!((p4vb, p4rb, p4anc, p4pd), (0, 0, 0, 0));
        assert!(p4ph > 0);
    }

    fn eval_s6_620_small_r_corners(omit_phase: bool) -> (usize, usize, usize, usize, usize, usize) {
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let k_w: Vec<u16> = (n as u16..(n + 127) as u16).collect();
        let y: Vec<u16> = ((n + 127) as u16..(n + 127 + 256) as u16).collect();
        let pass: Vec<u16> = ((n + 127 + 256) as u16..620u16).collect();
        let all_wires: Vec<u16> = (0..620u16).collect();
        let prime = PrimeSpec::secp256k1();
        let mut b = Builder::new();
        b.opt627 = true;
        let mut nb = 60_000u16;
        let s6a_rec = emit_s6a_620(&mut b, &r_w, &y, &k_w, pass[0], || { let x = nb; nb += 1; x }, &all_wires);
        let ops_s6a = b.rows.len();
        emit_s6b_restore_0to6(&mut b, &r_w, &k_w, &y, &s6a_rec, pass[0], omit_phase, &prime, &all_wires);
        let ops_restore = b.rows.len() - ops_s6a;
        let mut hs = Shake256::default();
        hs.update(b"a4-s6-small-r-corners-v1");
        let mut xof = hs.finalize_xof();
        let mut s = Simulator::new(620, 65536, &mut xof);
        let mut r_init = [U256::ZERO; 64];
        let mut z_init = [U256::ZERO; 64];
        let mut rng2 = 0x517cc1b727220a95u64;
        let mut nx = || -> u64 { rng2 ^= rng2 << 13; rng2 ^= rng2 >> 7; rng2 ^= rng2 << 17; rng2 };
        let small_r: [u64; 20] = [
            257, 258, 260, 264, 272, 288, 320, 384, 768,
            (1u64 << 30) + 1, (1u64 << 30) + 2, (1u64 << 30) + 4, (1u64 << 30) + 8,
            (1u64 << 30) + 16, (1u64 << 30) + 32, (1u64 << 30) + 64,
            (1u64 << 61) + 13, (1u64 << 61) + 18, (1u64 << 61) + 48, (1u64 << 62) - 1,
        ];
        for lane in 0..64usize {
            let mut r = match lane {
                0..=19 => U256::from(small_r[lane]),
                20..=27 => (U256::from(1u64) << 62) + (U256::from(3u64) << (lane - 20)),
                28..=35 => {
                    // Explicit W6.1 boundary below 2^84 (`r in [2^63, 2^84)` -> Case A when w_cut=84, Case B when w_cut=62!)
                    let sh = 63 + (lane - 28) * 3;
                    let t = (lane - 28) % 6;
                    if lane == 35 { (U256::from(1u64) << 84) - U256::from(1u64) }
                    else { (U256::from(1u64) << sh) + (U256::from(5u64) << t) }
                }
                36..=43 => {
                    // Explicit W6.1 boundary AT 2^84 (`r in [2^84, 2^85)` -> Case B; catches W6_BREAK_1!)
                    let t = lane - 36;
                    (U256::from(1u64) << 84) + (U256::from(3u64) << (t % 6))
                }
                _ => {
                    let w0 = nx();
                    let w1 = nx();
                    let mut v = U256::from(w0) | (U256::from(w1) << 64) | (U256::from(1u64) << 130);
                    let t = (lane - 44) % 6;
                    v = (v & !((U256::from(1u64) << t) - U256::from(1u64))) | (U256::from(1u64) << t);
                    v
                }
            };
            if r < U256::from(256u64) { r = U256::from(257u64); }
            let z = (U256::from(nx()) | (U256::from(nx()) << 64) | (U256::from(nx()) << 128) | (U256::from(nx()) << 192)) % p_secp();
            r_init[lane] = r;
            z_init[lane] = z;
            for i in 0..n { if r.bit(i) { s.qubits[r_w[i] as usize] |= 1u64 << lane; } }
            for i in 0..256 { if z.bit(i) { s.qubits[y[i] as usize] |= 1u64 << lane; } }
        }
        let mut init_pass = vec![0u64; pass.len()];
        for (idx, &q) in pass.iter().enumerate() {
            init_pass[idx] = nx();
            s.qubits[q as usize] = init_pass[idx];
        }
        let mut st = SimExecState::new();
        let mut buf = Vec::with_capacity(65536);
        for chunk in b.rows.chunks(65536) {
            buf.clear();
            for &r in chunk { buf.push(crate::point_add::row_to_op(r)); }
            s.apply_chunk(&mut st, buf.iter());
        }
        let mut vb = 0usize;
        let mut rb = 0usize;
        for lane in 0..64usize {
            let mut gr = U256::ZERO;
            let mut gz = U256::ZERO;
            for i in 0..n { if (s.qubits[r_w[i] as usize] >> lane) & 1 != 0 { gr.set_bit(i, true); } }
            for i in 0..256 { if (s.qubits[y[i] as usize] >> lane) & 1 != 0 { gz.set_bit(i, true); } }
            if gr != r_init[lane] { rb += 1; }
            if gz != z_init[lane] { vb += 1; }
        }
        let anc = k_w.iter().filter(|&&q| s.qubits[q as usize] != 0).count();
        let pd = pass.iter().enumerate().filter(|&(i, &q)| s.qubits[q as usize] != init_pass[i]).count();
        let ph = s.phase.count_ones() as usize;
        (ops_restore, vb, rb, anc, pd, ph)
    }

    fn eval_mul_620_b8med_corners(rows: &[Row], seed: &[u8]) -> (usize, usize, usize, usize, usize) {
        use sha3::digest::XofReader;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << 130;
        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();

        let mut sim = Simulator::new(620, 65536, &mut xof_sim);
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
        // Forced B8-Med r' = y_out mod r in [128, 2^58) across t=0..7, plus B8-Big, B2..B7a, B1!
        let rprime_med: [u64; 16] = [
            129, 130, 132, 136, 144, 160, 192, 256,
            (1u64 << 30) + 1, (1u64 << 30) + 2, (1u64 << 30) + 4, (1u64 << 30) + 16,
            (1u64 << 57) + 13, (1u64 << 57) + 18, (1u64 << 57) + 48, (1u64 << 58) - 1,
        ];
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let (rv, y_in, y_out) = loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                let mut yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                match lane {
                    0..=15 => {
                        // Force `r = g * rp, y_out = g * k` with `gcd(rp, k) == 1`, `rp in [128, 2^58)`, `g >= 2^73` -> hits B8-Med!
                        let rp = U256::from(rprime_med[lane]);
                        let mut g_val = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) >> (256usize - (131 - rp.bit_len()));
                        g_val |= U256::from(1u64) << (130 - rp.bit_len());
                        rv = g_val * rp;
                        if rv >= (U256::from(1u64) << n) { continue; }
                        let mut kv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % (p / g_val);
                        if kv.is_zero() { kv = U256::from(1u64); }
                        let mut a_g = rp;
                        let mut b_g = kv % rp;
                        while !b_g.is_zero() { let t = a_g % b_g; a_g = b_g; b_g = t; }
                        if a_g != U256::from(1u64) { continue; }
                        yv = g_val * kv;
                    }
                    16..=19 => {
                        // Force `r'` in `[2^58, 2^80)` (`B8-Med` when w_med=80, `B8-Big` when w_med=58!)
                        let rp: U256 = match lane {
                            16 => (U256::from(1u64) << 58) + U256::from(3u64),
                            17 => (U256::from(1u64) << 68) + U256::from(6u64),
                            18 => (U256::from(1u64) << 79) + U256::from(12u64),
                            _  => (U256::from(1u64) << 80) - U256::from(1u64),
                        };
                        let mut g_val = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) >> (256usize - (131 - rp.bit_len()));
                        g_val |= U256::from(1u64) << (130 - rp.bit_len());
                        rv = g_val * rp;
                        if rv >= (U256::from(1u64) << n) { continue; }
                        let mut kv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % (p / g_val);
                        if kv.is_zero() { kv = U256::from(1u64); }
                        let mut a_g = rp;
                        let mut b_g = kv % rp;
                        while !b_g.is_zero() { let t = a_g % b_g; a_g = b_g; b_g = t; }
                        if a_g != U256::from(1u64) { continue; }
                        yv = g_val * kv;
                    }
                    20..=23 => {
                        // Force `r'` right AT `[2^80, 2^81)` (`B8-Big`! Catches W6_BREAK_2!)
                        let t = lane - 20;
                        let rp: U256 = (U256::from(1u64) << 80) + (U256::from(3u64) << t);
                        let mut g_val = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) >> (256usize - (131 - rp.bit_len()));
                        g_val |= U256::from(1u64) << (130 - rp.bit_len());
                        rv = g_val * rp;
                        if rv >= (U256::from(1u64) << n) { continue; }
                        let mut kv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % (p / g_val);
                        if kv.is_zero() { kv = U256::from(1u64); }
                        let mut a_g = rp;
                        let mut b_g = kv % rp;
                        while !b_g.is_zero() { let t = a_g % b_g; a_g = b_g; b_g = t; }
                        if a_g != U256::from(1u64) { continue; }
                        yv = g_val * kv;
                    }
                    24..=27 => {
                        // Force G3 (`B6a` m_fin = 6, MSB=125): 24..=25 -> t=2 (4||r'), 26 -> t=0 (odd r'), 27 -> t=1 (2||r')!
                        let sh = 125usize;
                        let want_t = match lane { 24 | 25 => 2usize, 26 => 0usize, _ => 1usize };
                        rv = ((rv & ((U256::from(1u64) << sh) - U256::from(1u64))) | (U256::from(1u64) << sh)) & !U256::from(7u64);
                        rv |= U256::from(1u64 << want_t);
                        let mut a_g = rv;
                        let mut b_g = yv % rv;
                        while !b_g.is_zero() { let t = a_g % b_g; a_g = b_g; b_g = t; }
                        if a_g != U256::from(1u64) { continue; }
                    }
                    28..=39 => {
                        let sh = 125 + (lane - 24) / 4;
                        rv = (rv & ((U256::from(1u64) << sh) - U256::from(1u64))) | (U256::from(1u64) << sh);
                    }
                    _ => { rv |= top_bit; }
                }
                if rv >= U256::from(256u64) && yv < p - U256::from(3u64) * rv && yv >= rv * c_secp {
                    if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                    if (yv % rv).is_zero() && yv.bit(255) { continue; }
                    let y_in = mul_mod_p(yv, inv_mod_p(rv));
                    break (rv, y_in, yv);
                }
            };
            exp_r[lane] = rv;
            exp_out[lane] = y_out;
            for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
            for j in 0..256 { if y_in.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
        }
        let mut op_buf = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            op_buf.clear();
            for &r in chunk { op_buf.push(crate::point_add::row_to_op(r)); }
            sim.apply_chunk(&mut st, op_buf.iter());
        }
        let mut vb = 0usize;
        let mut rb = 0usize;
        for lane in 0..64usize {
            let mut got_r = U256::ZERO;
            let mut got_y = U256::ZERO;
            for j in 0..n { if (sim.qubits[r_w[j] as usize] >> lane) & 1 != 0 { got_r.set_bit(j, true); } }
            for j in 0..256 { if (sim.qubits[y_w[j] as usize] >> lane) & 1 != 0 { got_y.set_bit(j, true); } }
            if got_y != exp_out[lane] || got_r != exp_r[lane] || ((sim.phase >> lane) & 1 != 0) {
                if vb < 16 { eprintln!("  [B8MED] lane={lane:2} r={:#x} r_ok={} y_ok={} ph={}", exp_r[lane], got_r == exp_r[lane], got_y == exp_out[lane], (sim.phase >> lane) & 1); }
                if got_y != exp_out[lane] { vb += 1; }
            }
            if got_r != exp_r[lane] { rb += 1; }
        }
        let anc = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
        let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
        let ph = sim.phase.count_ones() as usize;
        (vb, rb, anc, pd, ph)
    }

    #[test]
    fn test_w8_all_cert_and_breaks() {
        use crate::point_add::cuts;
        for k in [
            "DEV_BIG4_S6A_TOP1", "DEV_BIG4_S6A_TOP1_BREAK",
            "DEV_BIG4_S3B_S4FWD_TOP1", "DEV_BIG4_S3B_S4FWD_TOP1_BREAK",
            "DEV_BIG4_G2_UNIFIED", "DEV_BIG4_G2_UNIFIED_BREAK",
            "DEV_BIG4_S6B_T123_SHARED", "DEV_BIG4_S6B_T123_BREAK",
        ] { std::env::remove_var(k); }

        let r_w: Vec<u16> = (0..131u16).collect();
        let y: Vec<u16> = (131..387u16).collect();
        let k_w: Vec<u16> = (387..514u16).collect();
        let pass: Vec<u16> = (514..620u16).collect();

        // 1. ON 64-shot certs (I4_620 + I10_620):
        let (bi4_on, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let csi4 = cuts::piece_stats(&bi4_on.rows);
        assert!(csi4.max_q.unwrap() <= 619);
        let si4 = eval_div_620_n131_batch(&bi4_on.rows, b"div620-n131-w8-cert", true);
        eprintln!("[M] W8_I4_ON : raw={} hmr={} max_q={} sim={:?}", csi4.ops, csi4.hmr, csi4.max_q.unwrap(), si4);
        assert_eq!(si4, (0, 0, 0, 0, 0), "W8 I4_620 ON FAILED!");

        let (bi10_on, _, _) = emit_mul_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let csi10 = cuts::piece_stats(&bi10_on.rows);
        assert!(csi10.max_q.unwrap() <= 619);
        let si10 = eval_mul_620_n131_batch(&bi10_on.rows, b"mul620-n131-w8-cert", true);
        eprintln!("[M] W8_I10_ON: raw={} hmr={} max_q={} sim={:?}", csi10.ops, csi10.hmr, csi10.max_q.unwrap(), si10);
        assert_eq!(si10, (0, 0, 0, 0, 0), "W8 I10_620 ON FAILED!");

        // 2. Bit-exact OFF-switch equivalence to W7.2 parent (`I4=305,236,457`, `I10=431,606,152`):
        std::env::set_var("DEV_BIG4_S6A_TOP1", "0");
        std::env::set_var("DEV_BIG4_S3B_S4FWD_TOP1", "0");
        std::env::set_var("DEV_BIG4_G2_UNIFIED", "0");
        let (bi4_off, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let (bi10_off, _, _) = emit_mul_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        eprintln!("[M] W8_OFF_SWITCH: I4_raw={} (W7.2=305236457) I10_raw={} (W7.2=431606152)", bi4_off.rows.len(), bi10_off.rows.len());
        assert_eq!(bi4_off.rows.len(), 305_236_457, "W8 I4 OFF-switch drifted from W7.2!");
        assert_eq!(bi10_off.rows.len(), 431_606_152, "W8 I10 OFF-switch drifted from W7.2!");
        std::env::remove_var("DEV_BIG4_S6A_TOP1");
        std::env::remove_var("DEV_BIG4_S3B_S4FWD_TOP1");
        std::env::remove_var("DEV_BIG4_G2_UNIFIED");

        // 3. 5/5 non-vacuous break controls:
        std::env::set_var("DEV_BIG4_S6A_TOP1_BREAK", "1");
        let (b1, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let r1 = eval_div_620_n131_batch(&b1.rows, b"w8-brk-s6a", false);
        std::env::remove_var("DEV_BIG4_S6A_TOP1_BREAK");
        eprintln!("[M] W81_BREAK_1 (S6a skip rot_left): caught={} res={:?}", r1.0 + r1.1 + r1.2 + r1.3 + r1.4 > 0, r1);
        assert!(r1.0 + r1.1 + r1.2 + r1.3 + r1.4 > 0, "W81_BREAK_1 VACUOUS!");

        std::env::set_var("DEV_BIG4_S3B_S4FWD_TOP1_BREAK", "1");
        let (b2, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let r2 = eval_div_620_n131_batch(&b2.rows, b"w8-brk-s3b", false);
        eprintln!("[M] W82_BREAK_1 (S3B skip rot_left): caught={} res={:?}", r2.0 + r2.1 + r2.2 + r2.3 + r2.4 > 0, r2);
        assert!(r2.0 + r2.1 + r2.2 + r2.3 + r2.4 > 0, "W82_BREAK_1 VACUOUS!");

        std::env::set_var("DEV_BIG4_S3B_S4FWD_TOP1_BREAK", "2");
        let (b3, _, _) = emit_mul_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let r3 = eval_mul_620_n131_batch(&b3.rows, b"w8-brk-s4fwd", false);
        std::env::remove_var("DEV_BIG4_S3B_S4FWD_TOP1_BREAK");
        eprintln!("[M] W82_BREAK_2 (S4_Fwd skip rot_right): caught={} res={:?}", r3.0 + r3.1 + r3.2 + r3.3 + r3.4 > 0, r3);
        assert!(r3.0 + r3.1 + r3.2 + r3.3 + r3.4 > 0, "W82_BREAK_2 VACUOUS!");

        for brk in 1..=2u8 {
            std::env::set_var("DEV_BIG4_G2_UNIFIED_BREAK", brk.to_string());
            let (bg, _, _) = emit_mul_620_n131(&r_w, &y, &k_w, &pass, 60_000);
            let rg = eval_mul_620_n131_batch(&bg.rows, b"w8-brk-g2", false);
            eprintln!("[M] W83_BREAK_{brk} (G2 unified park): caught={} res={:?}", rg.0 + rg.1 + rg.2 + rg.3 + rg.4 > 0, rg);
            assert!(rg.0 + rg.1 + rg.2 + rg.3 + rg.4 > 0, "W83_BREAK_{brk} VACUOUS!");
        }
        std::env::remove_var("DEV_BIG4_G2_UNIFIED_BREAK");
        eprintln!("[M] W8_ALL_CERT: 100% PASS (ON 64-shot + exact W7.2 OFF-switch + 5/5 non-vacuous breaks!)");
    }


    #[test]
    #[ignore]
    fn test_w91_halfpp_v2_cert() {
        use crate::point_add::post_pass::{set_pp_ops_clean, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
        use crate::point_add::cuts_628_wire::AlgebraSink;
        use crate::point_add::row_a_post::almond_post::OpFoldSink;
        use crate::circuit::OperationType;

        set_pp_ops_clean(true);
        let run_post = |rows: &[Row], mw: usize| -> (usize, usize, u16) {
            let mut prefix: Vec<Row> = Vec::with_capacity(512);
            for i in 0..256u16 { prefix.push([2, 0, i, NONE]); }
            for i in 0..256u16 { prefix.push([2, 1, 256 + i, NONE]); }
            let (mut ops, mut ccx, mut mq) = (0usize, 0usize, 0u16);
            {
                let mut fold = OpFoldSink::new(|op: &crate::circuit::Op| {
                    ops += 1;
                    if matches!(op.kind, OperationType::CCX | OperationType::CCZ) { ccx += 1; }
                    if matches!(op.kind, OperationType::X|OperationType::Z|OperationType::CX|OperationType::CZ|OperationType::Hmr|OperationType::CCX|OperationType::CCZ) {
                        for &q in &[op.q_target, op.q_control1, op.q_control2] {
                            if q != crate::circuit::NO_QUBIT && (q.0 as u16) > mq { mq = q.0 as u16; }
                        }
                    }
                });
                let mut tail = TailSchnSwpSink::new_default(|rs: &[Row]| fold.push_rows(rs));
                let mut alg = AlgebraSink::new(mw, |rs: &[Row]| tail.push_slice(rs));
                let mut sp_cfg = StreamPostConfig::default();
                sp_cfg.max_width = mw;
                sp_cfg.log = false;
                let mut sp = StreamPostPass::new(sp_cfg, |rs: &[Row]| alg.push_slice(rs));
                sp.push_slice(&prefix);
                sp.push_slice(rows);
                sp.finish();
                alg.finish();
                tail.finish();
                fold.finish();
            }
            (ops - 512, ccx, mq)
        };

        std::env::remove_var("DEV_BIG4_HALFPP_XOR_STEP2");
        std::env::remove_var("DEV_BIG4_HALFPP_XOR_STEP2_BREAK");
        let r_w: Vec<u16> = (0..131u16).collect();
        let y: Vec<u16> = (131..387u16).collect();
        let k_w: Vec<u16> = (387..514u16).collect();
        let pass: Vec<u16> = (514..620u16).collect();

        let (bi4_on, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let (bi10_on, _, _) = emit_mul_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let r125: Vec<u16> = (0..125u16).collect();
        let y125: Vec<u16> = (125..381u16).collect();
        let c124: Vec<u16> = (381..505u16).collect();
        let p115: Vec<u16> = (505..620u16).collect();
        let (bi2_on, _) = super::mul_621::emit_mul_621_n(&r125, &y125, &c124, &p115, 60_000);
        let (bi12_on, _) = super::div_621::emit_div_621_n(&r125, &y125, &c124, &p115, 60_000);

        let si4 = eval_div_620_n131_batch(&bi4_on.rows, b"w91-i4-cert", true);
        let si10 = eval_mul_620_n131_batch(&bi10_on.rows, b"w91-i10-cert", true);
        eprintln!("[M] W91_SIM_620: I4={si4:?} I10={si10:?}");
        assert_eq!(si4, (0, 0, 0, 0, 0), "W91 I4_620 FAILED!");
        assert_eq!(si10, (0, 0, 0, 0, 0), "W91 I10_620 FAILED!");

        std::env::set_var("DEV_BIG4_HALFPP_XOR_STEP2", "0");
        let (bi4_off, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let (bi10_off, _, _) = emit_mul_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let (bi2_off, _) = super::mul_621::emit_mul_621_n(&r125, &y125, &c124, &p115, 60_000);
        let (bi12_off, _) = super::div_621::emit_div_621_n(&r125, &y125, &c124, &p115, 60_000);
        std::env::remove_var("DEV_BIG4_HALFPP_XOR_STEP2");

        // Break control: drop bit 10 of 2*C -> MUST fail!
        std::env::set_var("DEV_BIG4_HALFPP_XOR_STEP2_BREAK", "1");
        let (bi4_brk, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let sbrk = eval_div_620_n131_batch(&bi4_brk.rows, b"w91-brk", false);
        std::env::remove_var("DEV_BIG4_HALFPP_XOR_STEP2_BREAK");
        eprintln!("[M] W91_BREAK_1: caught={} res={sbrk:?}", sbrk.0 + sbrk.1 + sbrk.2 + sbrk.3 + sbrk.4 > 0);
        assert!(sbrk.0 + sbrk.1 + sbrk.2 + sbrk.3 + sbrk.4 > 0, "W91_BREAK_1 VACUOUS!");

        // Run all 8 POST620 in parallel via std::thread::scope!
        let jobs: Vec<(&str, &[Row])> = vec![
            ("I4_ON ", &bi4_on.rows), ("I4_OFF ", &bi4_off.rows),
            ("I10_ON", &bi10_on.rows), ("I10_OFF", &bi10_off.rows),
            ("I2_ON ", &bi2_on.rows), ("I2_OFF ", &bi2_off.rows),
            ("I12_ON", &bi12_on.rows), ("I12_OFF", &bi12_off.rows),
        ];
        let run_post_ref = &run_post;
        let res: Vec<(&str, usize, usize, usize, u16)> = std::thread::scope(|s| {
            let hs: Vec<_> = jobs.into_iter().map(|(nm, rs)| {
                std::thread::Builder::new().stack_size(32 * 1024 * 1024).spawn_scoped(s, move || {
                    let (p, c, m) = run_post_ref(rs, 620);
                    (nm, rs.len(), p, c, m)
                }).unwrap()
            }).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut tot_dr = 0isize;
        let mut tot_dp = 0isize;
        for chunk in res.chunks(2) {
            let (n_on, r_on, p_on, c_on, m_on) = chunk[0];
            let (_, r_off, p_off, c_off, _) = chunk[1];
            let dr = r_on as isize - r_off as isize;
            let dp = p_on as isize - p_off as isize;
            tot_dr += dr; tot_dp += dp;
            eprintln!("[M] W91 {n_on}: raw={r_on} ({dr:+}) POST620={p_on} ({dp:+}) CCX={c_on} ({:+}) mq={m_on}", c_on as isize - c_off as isize);
        }
        eprintln!("[M] W91_BIG4_620 TOTAL: dRAW={tot_dr:+} dPOST620={tot_dp:+}");
    }

    #[test]
    #[ignore]
    fn test_q618_p18_s7_fast_naf_cert() {
        use crate::point_add::post_pass::{set_pp_ops_clean, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
        use crate::point_add::cuts_628_wire::AlgebraSink;
        use crate::point_add::row_a_post::almond_post::OpFoldSink;
        use crate::circuit::OperationType;

        set_pp_ops_clean(true);
        let run_post = |rows: &[Row], mw: usize| -> (usize, usize, u16) {
            let mut prefix: Vec<Row> = Vec::with_capacity(512);
            for i in 0..256u16 { prefix.push([2, 0, i, NONE]); }
            for i in 0..256u16 { prefix.push([2, 1, 256 + i, NONE]); }
            let (mut ops, mut ccx, mut mq) = (0usize, 0usize, 0u16);
            {
                let mut fold = OpFoldSink::new(|op: &crate::circuit::Op| {
                    ops += 1;
                    if matches!(op.kind, OperationType::CCX | OperationType::CCZ) { ccx += 1; }
                    if matches!(op.kind, OperationType::X|OperationType::Z|OperationType::CX|OperationType::CZ|OperationType::Hmr|OperationType::CCX|OperationType::CCZ) {
                        for &q in &[op.q_target, op.q_control1, op.q_control2] {
                            if q != crate::circuit::NO_QUBIT && (q.0 as u16) > mq { mq = q.0 as u16; }
                        }
                    }
                });
                let mut tail = TailSchnSwpSink::new_default(|rs: &[Row]| fold.push_rows(rs));
                let mut alg = AlgebraSink::new(mw, |rs: &[Row]| tail.push_slice(rs));
                let mut sp_cfg = StreamPostConfig::default();
                sp_cfg.max_width = mw;
                sp_cfg.log = false;
                let mut sp = StreamPostPass::new(sp_cfg, |rs: &[Row]| alg.push_slice(rs));
                sp.push_slice(&prefix);
                sp.push_slice(rows);
                sp.finish();
                alg.finish();
                tail.finish();
                fold.finish();
            }
            (ops - 512, ccx, mq)
        };

        // Helper: 64-lane Simulator(618) cert for a single S7_618 odd band (32 active + 32 inactive lanes!)
        let eval_s7_618_band = |rows: &[Row], t_shift: usize, hi_zero: usize, top_bits: usize, top_val: usize, seed: &[u8]| -> (usize, usize, usize, usize, usize) {
            let n = 132usize;
            let c_w = 125usize;
            let r_w: Vec<u16> = (0..n as u16).collect();
            let k_w: Vec<u16> = (n as u16..(n + c_w) as u16).collect();
            let y: Vec<u16> = ((n + c_w) as u16..(n + c_w + 256) as u16).collect();
            let pass: Vec<u16> = ((n + c_w + 256) as u16..618u16).collect();
            let n_eff = n - hi_zero;
            let top_start = n_eff - top_bits;

            let mut hs = Shake256::default();
            hs.update(seed);
            let mut xof_sim = hs.finalize_xof();
            let mut s = Simulator::new(618, 65536, &mut xof_sim);
            let mut exp_y = [U256::ZERO; 64];
            let p = p_secp();
            let c_secp = U256::from(0x1_0000_03d1u64);
            let mut rng_s = 0x517CC1B727220A95u64 ^ (top_val as u64 * 0x9E3779B97F4A7C15u64) ^ ((t_shift as u64) << 40) ^ ((hi_zero as u64) << 48);
            let mut nxt = || -> u64 {
                rng_s ^= rng_s << 13;
                rng_s ^= rng_s >> 7;
                rng_s ^= rng_s << 17;
                rng_s
            };
            for lane in 0..64usize {
                let active = lane < 32;
                let (r, yin, zk) = loop {
                    let mut w0 = nxt();
                    let mut w1 = nxt();
                    let mut w2 = nxt() & 0xF;
                    if active {
                        // Force r[0..t_shift]==0, r[t_shift]==1, r[top_start..n_eff]==top_val, r[n_eff..n]==0
                        let mut limbs = [w0, w1, w2, 0u64];
                        let set_bit = |l: &mut [u64; 4], idx: usize, v: bool| {
                            if v { l[idx / 64] |= 1u64 << (idx % 64); } else { l[idx / 64] &= !(1u64 << (idx % 64)); }
                        };
                        for z in 0..t_shift { set_bit(&mut limbs, z, false); }
                        set_bit(&mut limbs, t_shift, true);
                        for j in 0..top_bits { set_bit(&mut limbs, top_start + j, ((top_val >> j) & 1) != 0); }
                        for j in n_eff..n { set_bit(&mut limbs, j, false); }
                        w0 = limbs[0]; w1 = limbs[1]; w2 = limbs[2];
                    } else {
                        // Ensure inactive: flip bit 0 or top bit
                        let mut limbs = [w0, w1, w2, 0u64];
                        let set_bit = |l: &mut [u64; 4], idx: usize, v: bool| {
                            if v { l[idx / 64] |= 1u64 << (idx % 64); } else { l[idx / 64] &= !(1u64 << (idx % 64)); }
                        };
                        if lane % 2 == 0 {
                            set_bit(&mut limbs, t_shift, false);
                        } else if top_bits > 0 {
                            set_bit(&mut limbs, top_start, (top_val & 1) == 0);
                        } else {
                            set_bit(&mut limbs, t_shift, false);
                        }
                        w0 = limbs[0]; w1 = limbs[1]; w2 = limbs[2];
                    }
                    if w0 < 256 && w1 == 0 && w2 == 0 { w0 |= 256; }
                    let r = U256::from_limbs([w0, w1, w2, 0]);
                    let mut yin = U256::from_limbs([nxt(), nxt(), nxt(), nxt()]);
                    if yin >= p { yin -= p; }
                    let p512 = U512::from(p);
                    let prod: U512 = yin.widening_mul(r);
                    let k_q: U256 = U256::from_limbs((prod / p512).into_limbs()[0..4].try_into().unwrap());
                    let y_out: U256 = U256::from_limbs((prod % p512).into_limbs()[0..4].try_into().unwrap());
                    if y_out < r * c_secp || y_out >= p - U256::from(3u64) * r { continue; }
                    let q_r = y_out / r;
                    let qr_r = q_r * r;
                    let (zk, ov) = qr_r.overflowing_add(k_q);
                    if ov { continue; }
                    break (r, yin, zk);
                };
                exp_y[lane] = if active { yin } else { zk };
                for i in 0..n { if r.bit(i) { s.qubits[r_w[i] as usize] |= 1u64 << lane; } }
                for i in 0..256 { if zk.bit(i) { s.qubits[y[i] as usize] |= 1u64 << lane; } }
                let dp = nxt();
                for (idx, &pq) in pass.iter().enumerate() {
                    if ((dp.wrapping_add(idx as u64 * 17)) >> (idx % 32)) & 1 != 0 {
                        s.qubits[pq as usize] |= 1u64 << lane;
                    }
                }
            }
            let r_before: Vec<u64> = r_w.iter().map(|&q| s.qubits[q as usize]).collect();
            let pass_before: Vec<u64> = pass.iter().map(|&q| s.qubits[q as usize]).collect();
            let ph_before = s.phase;
            let mut st = SimExecState::new();
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                s.apply_chunk(&mut st, op_buf.iter());
            }
            let mut val_bad = 0usize;
            for lane in 0..64usize {
                let mut limbs = [0u64; 4];
                for i in 0..256 {
                    if (s.qubits[y[i] as usize] >> lane) & 1 != 0 { limbs[i / 64] |= 1u64 << (i % 64); }
                }
                if U256::from_limbs(limbs) != exp_y[lane] { val_bad += 1; }
            }
            let r_bad = r_w.iter().enumerate().filter(|&(i, &q)| s.qubits[q as usize] != r_before[i]).count();
            let anc_bad = k_w.iter().filter(|&&q| s.qubits[q as usize] != 0).count();
            let pass_bad = pass.iter().enumerate().filter(|&(i, &q)| s.qubits[q as usize] != pass_before[i]).count();
            let ph_bad = (s.phase ^ ph_before).count_ones() as usize;
            (val_bad, r_bad, anc_bad, pass_bad, ph_bad)
        };

        let build_s7_618_band = |t_shift: usize, hi_zero: usize, top_bits: usize, top_val: usize| -> Vec<Row> {
            let n = 132usize;
            let c_w = 125usize;
            let r_w: Vec<u16> = (0..n as u16).collect();
            let k_w: Vec<u16> = (n as u16..(n + c_w) as u16).collect();
            let y: Vec<u16> = ((n + c_w) as u16..(n + c_w + 256) as u16).collect();
            let pass: Vec<u16> = ((n + c_w + 256) as u16..618u16).collect();
            let mut all_wires: Vec<u16> = Vec::with_capacity(618);
            all_wires.extend_from_slice(&r_w);
            all_wires.extend_from_slice(&k_w);
            all_wires.extend_from_slice(&y);
            all_wires.extend_from_slice(&pass);
            let mut b = Builder::new();
            b.opt627 = true;
            emit_s7_620_odd_band(&mut b, &r_w, &y, &k_w, t_shift, hi_zero, top_bits, top_val, &all_wires);
            b.rows
        };

        std::env::remove_var("DEV_BIG4_S7_FAST_NAF");
        std::env::remove_var("DEV_BIG4_S7_FAST_NAF_BREAK");

        // Part A: 64-lane SIM(618) exactness across 5 diverse S7_618 bands!
        for &(t, hi, tb, tv) in &[(0, 0, 7, 85), (0, 0, 7, 127), (0, 0, 7, 95), (1, 0, 5, 29), (0, 1, 5, 23)] {
            let rows = build_s7_618_band(t, hi, tb, tv);
            let res = eval_s7_618_band(&rows, t, hi, tb, tv, b"p18-s7-618-cert");
            eprintln!("[M] P18_S7_618_SIM t={t} hi={hi} tb={tb} tv={tv}: raw={} sim={res:?}", rows.len());
            assert_eq!(res, (0, 0, 0, 0, 0), "P18_S7_618_SIM FAILED at t={t} hi={hi} tb={tb} tv={tv}!");
        }

        // Part B: 4/4 non-vacuous break controls on (t=0, hi=0, tb=7, tv=127)!
        for brk in 1u8..=4u8 {
            std::env::set_var("DEV_BIG4_S7_FAST_NAF_BREAK", brk.to_string());
            let rows = build_s7_618_band(0, 0, 7, 127);
            std::env::remove_var("DEV_BIG4_S7_FAST_NAF_BREAK");
            let res = eval_s7_618_band(&rows, 0, 0, 7, 127, b"p18-s7-618-brk");
            let caught = res.0 + res.1 + res.2 + res.3 + res.4 > 0;
            eprintln!("[M] P18_BREAK_{brk}: caught={caught} sim={res:?}");
            assert!(caught, "P18_BREAK_{brk} VACUOUS!");
        }

        // Part C: Stratified ON vs OFF RAW + POST618 across 8 tb=7 bands + tb=5/3/1 bands (parallel POST618!)
        let strat_tb7: [usize; 8] = [64, 73, 85, 95, 106, 115, 123, 127];
        let mut jobs: Vec<(&str, usize, usize, usize, usize, Vec<Row>, Vec<Row>)> = Vec::new();
        for &tv in &strat_tb7 {
            std::env::remove_var("DEV_BIG4_S7_FAST_NAF");
            let on = build_s7_618_band(0, 0, 7, tv);
            std::env::set_var("DEV_BIG4_S7_FAST_NAF", "0");
            let off = build_s7_618_band(0, 0, 7, tv);
            std::env::remove_var("DEV_BIG4_S7_FAST_NAF");
            jobs.push(("tb7", 0, 0, 7, tv, on, off));
        }
        for &(tag, t, hi, tb, tv) in &[("tb5", 1, 0, 5, 23), ("tb3", 2, 0, 3, 6), ("tb1", 3, 0, 1, 1)] {
            std::env::remove_var("DEV_BIG4_S7_FAST_NAF");
            let on = build_s7_618_band(t, hi, tb, tv);
            std::env::set_var("DEV_BIG4_S7_FAST_NAF", "0");
            let off = build_s7_618_band(t, hi, tb, tv);
            std::env::remove_var("DEV_BIG4_S7_FAST_NAF");
            jobs.push((tag, t, hi, tb, tv, on, off));
        }

        let results: Vec<(&str, usize, usize, usize, (usize, usize, u16), (usize, usize, u16))> = std::thread::scope(|sc| {
            let handles: Vec<_> = jobs.iter().map(|(tag, _t, _hi, _tb, tv, on, off)| {
                let tag = *tag;
                let tv = *tv;
                sc.spawn(move || {
                    let p_on = run_post(on, 618);
                    let p_off = run_post(off, 618);
                    (tag, tv, on.len(), off.len(), p_on, p_off)
                })
            }).collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });

        let (mut tb7_raw_on, mut tb7_raw_off, mut tb7_post_on, mut tb7_post_off, mut tb7_ccx_on, mut tb7_ccx_off) = (0usize, 0, 0, 0, 0, 0);
        let (mut tb5_pair, mut tb3_pair, mut tb1_pair) = ((0usize, 0usize, 0usize, 0usize), (0, 0, 0, 0), (0, 0, 0, 0));
        for &(tag, tv, r_on, r_off, (p_on, c_on, mq_on), (p_off, c_off, _mq_off)) in &results {
            eprintln!(
                "[M] P18_BAND {tag} tv={tv:3}: RAW {r_off} -> {r_on} ({:+}) | POST618 {p_off} -> {p_on} ({:+}) | CCX {c_off} -> {c_on} ({:+}) mq={mq_on}",
                r_on as isize - r_off as isize, p_on as isize - p_off as isize, c_on as isize - c_off as isize
            );
            if tag == "tb7" {
                tb7_raw_on += r_on; tb7_raw_off += r_off;
                tb7_post_on += p_on; tb7_post_off += p_off;
                tb7_ccx_on += c_on; tb7_ccx_off += c_off;
            } else if tag == "tb5" {
                tb5_pair = (r_off, r_on, p_off, p_on);
            } else if tag == "tb3" {
                tb3_pair = (r_off, r_on, p_off, p_on);
            } else if tag == "tb1" {
                tb1_pair = (r_off, r_on, p_off, p_on);
            }
        }
        let avg7_r_off = tb7_raw_off / 8;
        let avg7_r_on = tb7_raw_on / 8;
        let avg7_p_off = tb7_post_off / 8;
        let avg7_p_on = tb7_post_on / 8;
        let avg7_c_off = tb7_ccx_off / 8;
        let avg7_c_on = tb7_ccx_on / 8;
        // 101 odd bands in I4_618 S7: 64(tb=7) + 32(tb=5) + 4(tb=3) + 1(tb=1) (conservative lower bound; actual has 12 tb=3 + 4 tb=1!)
        let proj101_r_off = 64 * avg7_r_off + 32 * tb5_pair.0 + 4 * tb3_pair.0 + tb1_pair.0;
        let proj101_r_on  = 64 * avg7_r_on  + 32 * tb5_pair.1 + 4 * tb3_pair.1 + tb1_pair.1;
        let proj101_p_off = 64 * avg7_p_off + 32 * tb5_pair.2 + 4 * tb3_pair.2 + tb1_pair.2;
        let proj101_p_on  = 64 * avg7_p_on  + 32 * tb5_pair.3 + 4 * tb3_pair.3 + tb1_pair.3;
        eprintln!(
            "[M] P18_TB7_AVG8: RAW {avg7_r_off} -> {avg7_r_on} ({:+}) | POST618 {avg7_p_off} -> {avg7_p_on} ({:+}) | CCX {avg7_c_off} -> {avg7_c_on} ({:+})",
            avg7_r_on as isize - avg7_r_off as isize, avg7_p_on as isize - avg7_p_off as isize, avg7_c_on as isize - avg7_c_off as isize
        );
        eprintln!(
            "[M] P18_S7_618_X101_PROJ: RAW {proj101_r_off} -> {proj101_r_on} ({:+}) | POST618 {proj101_p_off} -> {proj101_p_on} ({:+})",
            proj101_r_on as isize - proj101_r_off as isize, proj101_p_on as isize - proj101_p_off as isize
        );

        // Part D+E: Full Q=620 Big-4 (I4_620, I10_620, I2_620, I12_620) ON vs OFF + 64/64 Simulator(620) PASS!
        let r_w: Vec<u16> = (0..131u16).collect();
        let y: Vec<u16> = (131..387u16).collect();
        let k_w: Vec<u16> = (387..514u16).collect();
        let pass: Vec<u16> = (514..620u16).collect();
        let r125: Vec<u16> = (0..125u16).collect();
        let y125: Vec<u16> = (125..381u16).collect();
        let c124: Vec<u16> = (381..505u16).collect();
        let p115: Vec<u16> = (505..620u16).collect();

        std::env::remove_var("DEV_BIG4_S7_FAST_NAF");
        let (bi4_on, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let (bi10_on, _, _) = emit_mul_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let (bi2_on, _) = super::mul_621::emit_mul_621_n(&r125, &y125, &c124, &p115, 60_000);
        let (bi12_on, _) = super::div_621::emit_div_621_n(&r125, &y125, &c124, &p115, 60_000);

        let si4 = eval_div_620_n131_batch(&bi4_on.rows, b"p18-i4-620", true);
        let si10 = eval_mul_620_n131_batch(&bi10_on.rows, b"p18-i10-620", true);
        eprintln!("[M] P18_Q620_SIM: I4={si4:?} I10={si10:?}");
        assert_eq!(si4, (0, 0, 0, 0, 0), "P18 I4_620 FAILED!");
        assert_eq!(si10, (0, 0, 0, 0, 0), "P18 I10_620 FAILED!");

        std::env::set_var("DEV_BIG4_S7_FAST_NAF", "0");
        let (bi4_off, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let (bi10_off, _, _) = emit_mul_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let (bi2_off, _) = super::mul_621::emit_mul_621_n(&r125, &y125, &c124, &p115, 60_000);
        let (bi12_off, _) = super::div_621::emit_div_621_n(&r125, &y125, &c124, &p115, 60_000);
        std::env::remove_var("DEV_BIG4_S7_FAST_NAF");

        let big4_res: Vec<(&str, usize, usize, (usize, usize, u16), (usize, usize, u16))> = std::thread::scope(|sc| {
            let items: [(&str, &[Row], &[Row]); 4] = [
                ("I4_620", &bi4_on.rows, &bi4_off.rows),
                ("I10_620", &bi10_on.rows, &bi10_off.rows),
                ("I2_620", &bi2_on.rows, &bi2_off.rows),
                ("I12_620", &bi12_on.rows, &bi12_off.rows),
            ];
            let hs: Vec<_> = items.into_iter().map(|(nm, on, off)| {
                let same = on.len() == off.len() && on == off;
                let h_on = sc.spawn(move || if same { (0, 0, 0) } else { run_post(on, 620) });
                let h_off = sc.spawn(move || if same { (0, 0, 0) } else { run_post(off, 620) });
                (nm, on.len(), off.len(), h_on, h_off)
            }).collect();
            hs.into_iter().map(|(nm, ron, roff, h_on, h_off)| (nm, ron, roff, h_on.join().unwrap(), h_off.join().unwrap())).collect()
        });
        let (mut tot_dr, mut tot_dp, mut tot_dc) = (0isize, 0isize, 0isize);
        for &(nm, r_on, r_off, (p_on, c_on, mq), (p_off, c_off, _)) in &big4_res {
            let dr = r_on as isize - r_off as isize;
            let dp = p_on as isize - p_off as isize;
            let dc = c_on as isize - c_off as isize;
            tot_dr += dr; tot_dp += dp; tot_dc += dc;
            eprintln!("[M] P18_Q620 {nm}: RAW {r_off} -> {r_on} ({dr:+}) | POST620 {p_off} -> {p_on} ({dp:+}) | CCX {c_off} -> {c_on} ({dc:+}) mq={mq}");
        }
        eprintln!("[M] P18_Q620_TOTAL_DELTA: dRAW={tot_dr:+} dPOST620={tot_dp:+} dCCX={tot_dc:+}");
    }


    #[test]
    fn test_w72_s6b_t123_cert_and_breaks() {
        use crate::point_add::cuts;
        std::env::remove_var("DEV_BIG4_S6B_T123_SHARED");
        std::env::remove_var("DEV_BIG4_S6B_T123_BREAK");
        let c_on = eval_s6_620_small_r_corners(false);
        eprintln!("[M] W72_S6_CORNERS_ON: ops_restore={} sim=({},{},{},{},{})", c_on.0, c_on.1, c_on.2, c_on.3, c_on.4, c_on.5);
        assert_eq!((c_on.1, c_on.2, c_on.3, c_on.4, c_on.5), (0, 0, 0, 0, 0), "W7.2 S6 corners FAILED: {c_on:?}");

        let r_w: Vec<u16> = (0..131u16).collect();
        let y: Vec<u16> = (131..387u16).collect();
        let k_w: Vec<u16> = (387..514u16).collect();
        let pass: Vec<u16> = (514..620u16).collect();
        let (b_on, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let cs_on = cuts::piece_stats(&b_on.rows);
        assert!(cs_on.max_q.unwrap() <= 619);
        let sim_on = eval_div_620_n131_batch(&b_on.rows, b"div620-n131-clean-v1", true);
        assert_eq!(sim_on, (0, 0, 0, 0, 0), "W7.2 I4_620 64-shot FAILED: {sim_on:?}");
        eprintln!("[M] W72_I4_ON : raw={} max_q={}", cs_on.ops, cs_on.max_q.unwrap());

        // Exact off-switch equivalence to W6/W7.1 parent (`322,579,542` raw):
        std::env::set_var("DEV_BIG4_S6B_T123_SHARED", "0");
        let (b_off, _, _) = emit_div_620_n131(&r_w, &y, &k_w, &pass, 60_000);
        let raw_off = b_off.rows.len();
        eprintln!("[M] W72_I4_OFF: raw={raw_off} delta_raw={}", cs_on.ops as isize - raw_off as isize);
        assert_eq!(raw_off, 322_579_542, "W7.2 OFF-switch drifted from W6/W7.1 parent!");
        std::env::remove_var("DEV_BIG4_S6B_T123_SHARED");

        // Numbered breaks 1..=2 (1=skip z_1/z_2 park, 2=skip low-3 flip):
        for brk in 1..=2u8 {
            std::env::set_var("DEV_BIG4_S6B_T123_BREAK", brk.to_string());
            let cb = eval_s6_620_small_r_corners(false);
            eprintln!("[M] W72_BREAK_{brk}: ops_restore={} sim=({},{},{},{},{})", cb.0, cb.1, cb.2, cb.3, cb.4, cb.5);
            assert!(cb.1 + cb.2 + cb.3 + cb.4 + cb.5 > 0, "W72_BREAK_{brk} WAS VACUOUS!");
        }
        std::env::remove_var("DEV_BIG4_S6B_T123_BREAK");
        eprintln!("[M] W72_ALL_CERT: 100% PASS!");
    }

    #[test]
    fn test_w6_3w_cached_pr_cert_and_breaks() {
        use std::sync::atomic::Ordering;
        use crate::point_add::cuts;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();

        // 1. Exact OFF-SWITCH parent (Wave 5) reproduction (all W6.1 + W6.2 + W6.3 OFF)!
        BIG4_3W_CACHED_PR_OVERRIDE.store(1, Ordering::Relaxed);
        BIG4_ECHO_6MCX_OVERRIDE.store(1, Ordering::Relaxed);
        BIG4_S7_COMP_FUSE_OVERRIDE.store(1, Ordering::Relaxed);
        DEV_BIG4_3W_CACHED_PR_BREAK.store(0, Ordering::Relaxed);
        DEV_BIG4_ECHO_6MCX_BREAK.store(0, Ordering::Relaxed);
        DEV_BIG4_S7_COMP_FUSE_BREAK.store(0, Ordering::Relaxed);
        let (b_i4_off, _, _) = emit_div_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let (b_i10_off, _, _) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let i4_off = b_i4_off.rows.len();
        let i10_off = b_i10_off.rows.len();
        drop(b_i4_off); drop(b_i10_off);
        eprintln!("[M] W6_OFF_SWITCH: I4_raw={i4_off} (W5=335342108) I10_raw={i10_off} (W5=440659854)");
        assert_eq!(i4_off, 335_342_108, "W6 I4 off-switch did not match Wave 5!");
        assert_eq!(i10_off, 440_659_854, "W6 I10 off-switch did not match Wave 5!");

        // 2. ON clean boundary certification (W6.1 + W6.2 + W6.3 ALL ON!)
        BIG4_3W_CACHED_PR_OVERRIDE.store(2, Ordering::Relaxed);
        BIG4_ECHO_6MCX_OVERRIDE.store(2, Ordering::Relaxed);
        BIG4_S7_COMP_FUSE_OVERRIDE.store(2, Ordering::Relaxed);
        DEV_BIG4_3W_CACHED_PR_BREAK.store(0, Ordering::Relaxed);
        let (b_i4_on, _, _) = emit_div_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs4 = cuts::piece_stats(&b_i4_on.rows);
        drop(b_i4_on);
        let (ops_res, vb, rb, anc, pd, ph) = eval_s6_620_small_r_corners(false);
        eprintln!("[M] W6_I4_ON: raw={} delta={:+} ccx={} max_q={} S6b_restore={} corners=({vb},{rb},{anc},{pd},{ph})",
            cs4.ops, cs4.ops as i64 - i4_off as i64, cs4.ccx, cs4.max_q.unwrap(), ops_res);
        assert!(cs4.max_q.unwrap() <= 619);
        assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "W6 I4 boundary corners FAILED!");

        let (b_i10_on, _, _) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs10 = cuts::piece_stats(&b_i10_on.rows);
        let res10 = eval_mul_620_b8med_corners(&b_i10_on.rows, b"w6-i10-boundary-v1");
        drop(b_i10_on);
        eprintln!("[M] W6_I10_ON: raw={} delta={:+} ccx={} max_q={} corners={:?}",
            cs10.ops, cs10.ops as i64 - i10_off as i64, cs10.ccx, cs10.max_q.unwrap(), res10);
        assert!(cs10.max_q.unwrap() <= 619);
        assert_eq!(res10, (0, 0, 0, 0, 0), "W6 I10 boundary corners FAILED!");

        // 3. Non-vacuous numbered break controls (`W6_BREAK_1` on I4 `84->85`, `W6_BREAK_2` on I10 `80->81`!)
        DEV_BIG4_3W_CACHED_PR_BREAK.store(1, Ordering::Relaxed);
        let (_, vb, rb, anc, pd, ph) = eval_s6_620_small_r_corners(false);
        let e1 = vb + rb + anc + pd + ph;
        eprintln!("[M] W6_BREAK_1 (I4 CaseB 84->85): caught={} res=({vb},{rb},{anc},{pd},{ph})", e1 > 0);
        assert!(e1 > 0, "W6_BREAK_1 was NOT caught!");

        DEV_BIG4_3W_CACHED_PR_BREAK.store(2, Ordering::Relaxed);
        let (b_i10_b2, _, _) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let r2 = eval_mul_620_b8med_corners(&b_i10_b2.rows, b"w6-i10-brk2");
        let e2 = r2.0 + r2.1 + r2.2 + r2.3 + r2.4;
        eprintln!("[M] W6_BREAK_2 (I10 B8-Big 80->81): caught={} res={:?}", e2 > 0, r2);
        assert!(e2 > 0, "W6_BREAK_2 was NOT caught!");

        DEV_BIG4_3W_CACHED_PR_BREAK.store(0, Ordering::Relaxed);
        // W6.2 break (6-MCX bit 32 dropped) & W6.3 breaks (S7 -(C+1) bit 1 dropped; horner_s7 add1 dropped) on full I4_620!
        DEV_BIG4_ECHO_6MCX_BREAK.store(1, Ordering::Relaxed);
        {
            let (b_e, _, _) = emit_div_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let r_e = eval_div_620_n131_batch(&b_e.rows, b"w62-brk1", false);
            let ee = r_e.0 + r_e.1 + r_e.2 + r_e.3 + r_e.4;
            eprintln!("[M] W62_BREAK_1 (6-MCX drop bit32 on I4): caught={} res={:?}", ee > 0, r_e);
            assert!(ee > 0, "W62_BREAK_1 was NOT caught!");
        }
        DEV_BIG4_ECHO_6MCX_BREAK.store(0, Ordering::Relaxed);
        for sb in 1..=2u8 {
            DEV_BIG4_S7_COMP_FUSE_BREAK.store(sb, Ordering::Relaxed);
            let (b_s, _, _) = emit_div_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let r_s = eval_div_620_n131_batch(&b_s.rows, b"w63-brk", false);
            let es = r_s.0 + r_s.1 + r_s.2 + r_s.3 + r_s.4;
            eprintln!("[M] W63_BREAK_{sb} (S7/horner_s7 on I4): caught={} res={:?}", es > 0, r_s);
            assert!(es > 0, "W63_BREAK_{sb} was NOT caught!");
        }
        DEV_BIG4_S7_COMP_FUSE_BREAK.store(0, Ordering::Relaxed);
        BIG4_3W_CACHED_PR_OVERRIDE.store(0, Ordering::Relaxed);
        BIG4_ECHO_6MCX_OVERRIDE.store(0, Ordering::Relaxed);
        BIG4_S7_COMP_FUSE_OVERRIDE.store(0, Ordering::Relaxed);
        eprintln!("[M] W6_ALL_CERT: 100% PASS (W5 off-switch + W6.1/W6.2/W6.3 boundary corners + 5/5 non-vacuous breaks!)");
    }

    #[test]
    fn test_a4_big4_small_r_corners_and_breaks() {
        use std::sync::atomic::Ordering;
        use crate::point_add::cuts;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();

        // 1. Off-switch parent reproduction (`BIG4_HALFPP_620_OVERRIDE = 1` + W5/W6 switches OFF!)
        BIG4_HALFPP_620_OVERRIDE.store(1, Ordering::Relaxed);
        BIG4_HALFPP_CONST1_OVERRIDE.store(1, Ordering::Relaxed);
        BIG4_3W_CACHED_PR_OVERRIDE.store(1, Ordering::Relaxed);
        BIG4_ECHO_6MCX_OVERRIDE.store(1, Ordering::Relaxed);
        BIG4_S7_COMP_FUSE_OVERRIDE.store(1, Ordering::Relaxed);
        DEV_BIG4_HALFPP_620_BREAK.store(0, Ordering::Relaxed);
        let (b_i4_off, _, _) = emit_div_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let (b_i10_off, _, _) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let i4_off = b_i4_off.rows.len();
        let i10_off = b_i10_off.rows.len();
        drop(b_i4_off);
        drop(b_i10_off);
        eprintln!("[M] A4_OFF_SWITCH: I4_raw={i4_off} (parent=410542120) I10_raw={i10_off} (parent=564794968)");
        assert_eq!(i4_off, 410_542_120, "I4 off-switch did not reproduce parent!");
        assert_eq!(i10_off, 564_794_968, "I10 off-switch did not reproduce parent!");

        // 2. ON clean corner certification:
        //    (a) I4_620 S6a+S6b standalone (20 forced r < 2^62 Case A lanes + 44 Case B lanes!)
        //    (b) I10_620 full circuit (16 forced B8-Med r' in [128, 2^58) lanes + B8-Big + B1..B7a!)
        BIG4_HALFPP_620_OVERRIDE.store(2, Ordering::Relaxed);
        BIG4_HALFPP_CONST1_OVERRIDE.store(0, Ordering::Relaxed);
        BIG4_3W_CACHED_PR_OVERRIDE.store(0, Ordering::Relaxed);
        BIG4_ECHO_6MCX_OVERRIDE.store(0, Ordering::Relaxed);
        BIG4_S7_COMP_FUSE_OVERRIDE.store(0, Ordering::Relaxed);
        DEV_BIG4_HALFPP_620_BREAK.store(0, Ordering::Relaxed);
        {
            let (ops_res, vb, rb, anc, pd, ph) = eval_s6_620_small_r_corners(false);
            eprintln!("[M] A4_I4_S6_SMALL_R_CLEAN: ops_restore={ops_res} res=({vb},{rb},{anc},{pd},{ph})");
            assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "I4_620 S6 small-r corners FAILED!");
        }
        {
            let (b_i10, _, _) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let cs = cuts::piece_stats(&b_i10.rows);
            let res = eval_mul_620_b8med_corners(&b_i10.rows, b"a4-i10-b8med-v1");
            eprintln!("[M] A4_I10_B8MED_CLEAN: raw={} delta={:+} max_q={} res={:?}", cs.ops, cs.ops as i64 - i10_off as i64, cs.max_q.unwrap(), res);
            assert!(cs.max_q.unwrap() <= 619);
            assert_eq!(res, (0, 0, 0, 0, 0), "I10_620 B8-Med corners FAILED!");
        }

        // 3. ALL 5 non-vacuous numbered break controls (`BREAK=1..3` on I4 S6a+S6b, `BREAK=4..5` on I10!)
        for brk in 1..=3u8 {
            DEV_BIG4_HALFPP_620_BREAK.store(brk, Ordering::Relaxed);
            let (_, vb, rb, anc, pd, ph) = eval_s6_620_small_r_corners(false);
            let errs = vb + rb + anc + pd + ph;
            eprintln!("[M] A4_BREAK_{brk} (I4 S6): caught={} res=({vb},{rb},{anc},{pd},{ph})", errs > 0);
            assert!(errs > 0, "A4 break control {brk} was NOT caught!");
        }
        // A4_BREAK_4 tests A4.2's `solve_single_t_odd_halfpp` (superseded by A4.3 G3 when ON -> force G3 OFF!)
        BIG4_I10_G3_SHARED_OVERRIDE.store(1, Ordering::Relaxed);
        DEV_BIG4_HALFPP_620_BREAK.store(4, Ordering::Relaxed);
        {
            let (b, _, _) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let res = eval_mul_620_b8med_corners(&b.rows, b"a4-i10-brk4");
            let errs = res.0 + res.1 + res.2 + res.3 + res.4;
            eprintln!("[M] A4_BREAK_4 (I10 A4.2): caught={} res={:?}", errs > 0, res);
            assert!(errs > 0, "A4 break control 4 was NOT caught!");
        }
        BIG4_I10_G3_SHARED_OVERRIDE.store(0, Ordering::Relaxed);
        // A4_BREAK_5 tests B8-Med swap skip (active under BOTH A4.2 and A4.3!)
        DEV_BIG4_HALFPP_620_BREAK.store(5, Ordering::Relaxed);
        {
            let (b, _, _) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let res = eval_mul_620_b8med_corners(&b.rows, b"a4-i10-brk5");
            let errs = res.0 + res.1 + res.2 + res.3 + res.4;
            eprintln!("[M] A4_BREAK_5 (I10 B8-Med): caught={} res={:?}", errs > 0, res);
            assert!(errs > 0, "A4 break control 5 was NOT caught!");
        }
        DEV_BIG4_HALFPP_620_BREAK.store(0, Ordering::Relaxed);
        // A4.3 G3_BREAK=1..3 (active on current default-ON I10_620!)
        for gbrk in 1..=3u8 {
            DEV_BIG4_I10_G3_BREAK.store(gbrk, Ordering::Relaxed);
            let (b, _, _) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let res = eval_mul_620_b8med_corners(&b.rows, b"a43-i10-g3brk");
            let errs = res.0 + res.1 + res.2 + res.3 + res.4;
            eprintln!("[M] A43_G3_BREAK_{gbrk} (I10 G3): caught={} res={:?}", errs > 0, res);
            assert!(errs > 0, "A4.3 G3 break control {gbrk} was NOT caught!");
        }
        DEV_BIG4_I10_G3_BREAK.store(0, Ordering::Relaxed);
        BIG4_HALFPP_620_OVERRIDE.store(0, Ordering::Relaxed);
        eprintln!("[M] A4_BIG4_CORNERS_AND_BREAKS: 100% PASS (off-switch + S6 small-r + I10 B8-Med + 8/8 breaks caught!)");
    }

    #[test]
    fn test_mul_620_n131_cert_4096() {
        use crate::point_add::cuts;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();

        let (b, _, n_cl) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty mul_620");
        assert!(max_q <= 619);

        let rows_ref: &[Row] = &b.rows;
        let results: Vec<(usize, usize, usize, usize, usize)> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..8usize).map(|tid| {
                s.spawn(move || {
                    let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0usize, 0, 0, 0, 0);
                    for batch in (tid * 8)..((tid + 1) * 8) {
                        let seed = format!("mul620-n131-4096-b{batch:02}");
                        let (vb, rb, anc, pd, ph) = eval_mul_620_n131_batch(rows_ref, seed.as_bytes(), batch < 4);
                        tvb += vb; trb += rb; tanc += anc; tpd += pd; tph += ph;
                        if vb + rb + anc + pd + ph > 0 {
                            eprintln!("[FAIL] MUL_620_N131 4096 batch={batch}: vb={vb} rb={rb} anc={anc} pd={pd} ph={ph}");
                            break;
                        }
                    }
                    (tvb, trb, tanc, tpd, tph)
                })
            }).collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let (mut tot_vb, mut tot_rb, mut tot_anc, mut tot_pd, mut tot_ph) = (0usize, 0, 0, 0, 0);
        for (vb, rb, anc, pd, ph) in results {
            tot_vb += vb; tot_rb += rb; tot_anc += anc; tot_pd += pd; tot_ph += ph;
        }
        eprintln!(
            "[M] MUL_620_N131 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl} val_bad={tot_vb}/4096 r_bad={tot_rb} anc={tot_anc} pd={tot_pd} ph={tot_ph}",
            cs.ops, cs.ccx, cs.hmr
        );
        assert_eq!((tot_vb, tot_rb, tot_anc, tot_pd, tot_ph), (0, 0, 0, 0, 0));
    }

    #[test]
    fn test_mul_620_stage_probe() {
        use sha3::digest::XofReader;
        let n = 131usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 127) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 127) as u16..620u16).collect();

        // Reproduce wire maps after divide_reduced_620_r256:
        let mut dummy_b = Builder::new();
        let l_lo: Vec<u16> = r_w.clone();
        let mut y_tmp: Vec<u16> = y_w.clone();
        let mut r_lo_tmp: Vec<u16> = clean_w.clone();
        let [r_top, sign, l_top, hi] = divide_reduced_620_r256(&mut dummy_b, &l_lo, &mut y_tmp, &mut r_lo_tmp);
        let y_orig_248 = y_tmp;
        let mut r_reg = r_lo_tmp.clone();
        r_reg.push(r_top);

        let (b, sc, _) = emit_mul_620_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << 130;
        let top_alo = U256::from(1u64) << 125;
        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
        let mut h = Shake256::default();
        h.update(b"mul620-n131-clean-v1");
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(b"mul620-n131-clean-v1-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(620, 65536, &mut xof_sim);
        let mut st = SimExecState::new();
        for i in 0..pass_w.len() {
            let mut b8 = [0u8; 8];
            xof.read(&mut b8);
            sim.qubits[pass_w[i] as usize] = u64::from_le_bytes(b8);
        }
        let mut exp_r = [U256::ZERO; 64];
        let mut exp_out = [U256::ZERO; 64];
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let (rv, y_in, y_out) = loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                let mut yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                match lane {
                    0..=11 => { rv &= top_alo - U256::from(1u64); }
                    12..=15 => { rv = (rv & (top_alo - U256::from(1u64))) | top_alo; }
                    16..=19 => { rv = (rv & ((U256::from(1u64) << 126) - U256::from(1u64))) | (U256::from(1u64) << 126); }
                    20..=23 => { rv = (rv & ((U256::from(1u64) << 127) - U256::from(1u64))) | (U256::from(1u64) << 127); }
                    24..=27 => { rv = (rv & ((U256::from(1u64) << 128) - U256::from(1u64))) | (U256::from(1u64) << 128); }
                    28..=31 => { rv = (rv & ((U256::from(1u64) << 129) - U256::from(1u64))) | (U256::from(1u64) << 129); }
                    32 => { rv = top_bit + U256::from(15u64); }
                    33 => { rv = top_bit + U256::from(18u64); }
                    34 => { rv = top_bit + U256::from(20u64); }
                    35 => { rv = top_bit + U256::from(24u64); }
                    36 => { rv = top_bit + U256::from(32u64); }
                    37 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); }
                    38 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(12u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); }
                    39 => { rv = U256::from(3u64) * ((top_bit >> 1) - U256::from(5u64)); yv = (yv / U256::from(3u64)) * U256::from(3u64); }
                    40 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); }
                    41 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(29u64)); yv = (yv / U256::from(9u64)) * U256::from(9u64); }
                    42 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(31u64)); yv = (yv / U256::from(17u64)) * U256::from(17u64); }
                    43 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(37u64)); yv = (yv / U256::from(33u64)) * U256::from(33u64); }
                    44 => { rv = U256::from(65u64) * ((top_bit >> 6) + U256::from(41u64)); yv = (yv / U256::from(65u64)) * U256::from(65u64); }
                    45 => { rv = U256::from(64u64) * ((top_bit >> 6) + U256::from(40u64)); yv = (yv / U256::from(64u64)) * U256::from(64u64); }
                    46 => { rv = U256::from(129u64) * ((top_bit >> 7) + U256::from(43u64)); yv = (yv / U256::from(129u64)) * U256::from(129u64); }
                    47 => { rv = top_bit + U256::from(12345u64); yv = ((yv >> 1usize) / rv) * rv; }
                    48 => { rv = top_bit + U256::from(12346u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 1usize); }
                    49 => { rv = top_bit + U256::from(12348u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 2usize); }
                    50 => { rv = U256::from(3u64) * ((top_bit / U256::from(3u64)) + U256::from(7u64)); yv = ((yv >> 1usize) / rv) * rv + (rv / U256::from(3u64)); }
                    _ => { rv |= top_bit; }
                }
                if rv >= U256::from(256u64) && yv < p - U256::from(3u64) * rv && yv >= rv * c_secp {
                    if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                    if (yv % rv).is_zero() && yv.bit(255) { continue; }
                    let y_in = mul_mod_p(yv, inv_mod_p(rv));
                    break (rv, y_in, yv);
                }
            };
            exp_r[lane] = rv;
            exp_out[lane] = y_out;
            for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
            for j in 0..256 { if y_in.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
        }
        let read_u256 = |qubits: &[u64], wires: &[u16], lane: usize| -> U256 {
            let mut v = U256::ZERO;
            for (j, &q) in wires.iter().enumerate() {
                if (qubits[q as usize] >> lane) & 1 != 0 { v.set_bit(j, true); }
            }
            v
        };
        let mut snap_after_w1 = vec![0u64; 620];
        let mut snap_after_fwd = vec![0u64; 620];
        let mut offset = 0usize;
        let mut op_buf = Vec::with_capacity(65536);
        for &(name, ops, _) in &sc {
            let slice = &b.rows[offset..offset + ops];
            for chunk in slice.chunks(65536) {
                op_buf.clear();
                for &r in chunk { op_buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            offset += ops;
            if name == "S4_Walk1_Fwd" {
                snap_after_w1.copy_from_slice(&sim.qubits);
                let mut mfin_cnt = [0usize; 10];
                for lane in 0..64 {
                    let mut mf = 9usize;
                    for j in 1..=8 { if (sim.qubits[r_reg[j] as usize] >> lane) & 1 != 0 { mf = j; break; } }
                    mfin_cnt[mf] += 1;
                }
                eprintln!("[MPROBE] After S4_Walk1_Fwd: m_fin dist = {:?} (hi_mask={:#018x})", mfin_cnt, sim.qubits[hi as usize]);
            }
            if name == "S4_Fwd_B6a_B7a_B8" {
                snap_after_fwd.copy_from_slice(&sim.qubits);
                let mut alo_diff = 0u64;
                for q in 0..620 { alo_diff |= (sim.qubits[q] ^ snap_after_w1[q]) & 0xfffu64; }
                eprintln!("[MPROBE] After S4_Fwd_B6a_B7a_B8: alo_diff_mask={:#x} r_reg0_mask={:#018x}", alo_diff, sim.qubits[r_reg[0] as usize]);
                // Verify exact `W_2, sign_W2, sign_W1, y_save` on ALL `A-Hi U B` lanes (`12..64`) right after `S4_Fwd`!
                let mut fwd_bad = 0usize;
                for lane in 12..64usize {
                    let mut mf = 9usize;
                    for j in 1..=8 { if (snap_after_w1[r_reg[j] as usize] >> lane) & 1 != 0 { mf = j; break; } }
                    let mut r_p = U256::ZERO;
                    for i in 0..n { if (snap_after_w1[r_reg[n - i] as usize] >> lane) & 1 != 0 { r_p.set_bit(i, true); } }
                    let k_fin = if r_p.is_zero() { 0 } else { 256 - r_p.leading_zeros() };
                    let mut u_pos = U256::ZERO;
                    for i in 0..k_fin.saturating_sub(1) {
                        if (snap_after_w1[l_lo[n - 1 - i] as usize] >> lane) & 1 != 0 { u_pos.set_bit(i, true); }
                    }
                    let sg1 = ((snap_after_w1[sign as usize] >> lane) & 1) != 0;
                    let prod: U512 = u_pos.widening_mul(p);
                    let rp512 = U512::from(r_p);
                    let rem_p = U256::from_limbs((prod % rp512).into_limbs()[0..4].try_into().unwrap());
                    let mut w1 = if rem_p.is_zero() { U256::ZERO } else { r_p - rem_p };
                    if sg1 && !w1.is_zero() { w1 = r_p - w1; }
                    let sg2 = w1 > (r_p >> 1usize);
                    let w2 = if sg2 { r_p - w1 } else { w1 };
                    let mut got_w2 = U256::ZERO;
                    for i in 0..k_fin.saturating_sub(1) {
                        if (sim.qubits[l_lo[n - 1 - i] as usize] >> lane) & 1 != 0 { got_w2.set_bit(i, true); }
                    }
                    let got_sg2 = ((sim.qubits[sign as usize] >> lane) & 1) != 0;
                    let got_sg1 = ((sim.qubits[l_top as usize] >> lane) & 1) != 0;
                    let r_ok = (0..n + 1).all(|j| ((sim.qubits[r_reg[j] as usize] ^ snap_after_w1[r_reg[j] as usize]) >> lane) & 1 == 0);
                    let g_ok = (0..n - k_fin.saturating_sub(1)).all(|j| ((sim.qubits[l_lo[j] as usize] ^ snap_after_w1[l_lo[j] as usize]) >> lane) & 1 == 0);
                    let mut ysave_ok = true;
                    if mf >= 1 && mf <= 7 {
                        let mut ys_w: Vec<u16> = y_orig_248[131..248].to_vec();
                        if mf <= 6 { ys_w.push(hi); }
                        if mf <= 5 { ys_w.extend_from_slice(&y_orig_248[125 + mf..131]); }
                        for (idx, &q) in ys_w.iter().enumerate() {
                            if (((sim.qubits[q as usize] >> lane) & 1) != 0) != u_pos.bit(7 + idx) { ysave_ok = false; break; }
                        }
                    }
                    if got_w2 != w2 || got_sg2 != sg2 || got_sg1 != sg1 || !r_ok || !g_ok || !ysave_ok {
                        fwd_bad += 1;
                        let t = r_p.as_limbs()[0].trailing_zeros();
                        eprintln!("    FWD_BAD lane={:2} mf={} t={:2} w2_ok={} sg2_ok={} sg1_ok={} r_ok={} g_ok={} ysave_ok={}",
                            lane, mf, t, got_w2 == w2, got_sg2 == sg2, got_sg1 == sg1, r_ok, g_ok, ysave_ok);
                    }
                }
                eprintln!("[MPROBE] S4_Fwd exact check: fwd_bad={fwd_bad}/52");
            }
            if name == "S4_Walk2_Z_Rev" {
                let mut diff_mask = 0u64;
                for q in 0..620 { diff_mask |= sim.qubits[q] ^ snap_after_fwd[q]; }
                eprintln!("[MPROBE] After S4_Walk2_Z_Rev: diff_vs_fwd_mask={:#018x} alo_ph={:#x}", diff_mask, sim.phase & 0xfff);
            }
            if matches!(name, "S4_Rev_B8" | "S4_Rev_B5a6a7a" | "S4_Rev_B3a4a" | "S4_Rev_B2_B1") {
                let mut bad_lanes = Vec::new();
                let mut ok_mask = 0u64;
                for lane in 0..64usize {
                    let mut diff = false;
                    for q in 0..620 {
                        if ((sim.qubits[q] ^ snap_after_w1[q]) >> lane) & 1 != 0 { diff = true; break; }
                    }
                    if !diff { ok_mask |= 1u64 << lane; }
                    else if name == "S4_Rev_B2_B1" {
                        let mut mf = 9usize;
                        for j in 1..=8 { if (snap_after_w1[r_reg[j] as usize] >> lane) & 1 != 0 { mf = j; break; } }
                        let t = {
                            let mut rv = U256::ZERO;
                            for i in 0..n { if (snap_after_w1[r_reg[n - i] as usize] >> lane) & 1 != 0 { rv.set_bit(i, true); } }
                            rv.as_limbs()[0].trailing_zeros()
                        };
                        let r_same = (0..n + 1).all(|j| ((sim.qubits[r_reg[j] as usize] ^ snap_after_w1[r_reg[j] as usize]) >> lane) & 1 == 0);
                        let l_same = (0..n).all(|j| ((sim.qubits[l_lo[j] as usize] ^ snap_after_w1[l_lo[j] as usize]) >> lane) & 1 == 0);
                        let y_same = (0..248).all(|j| ((sim.qubits[y_orig_248[j] as usize] ^ snap_after_w1[y_orig_248[j] as usize]) >> lane) & 1 == 0);
                        let s_same = ((sim.qubits[sign as usize] ^ snap_after_w1[sign as usize]) >> lane) & 1 == 0;
                        let lt0 = (sim.qubits[l_top as usize] >> lane) & 1 == 0;
                        let hi_same = ((sim.qubits[hi as usize] ^ snap_after_w1[hi as usize]) >> lane) & 1 == 0;
                        let mut l_diff_lo = 0u64;
                        let mut l_diff_hi = 0u64;
                        for i in 0..7usize {
                            if ((sim.qubits[l_lo[n - 1 - i] as usize] ^ snap_after_w1[l_lo[n - 1 - i] as usize]) >> lane) & 1 != 0 {
                                l_diff_lo |= 1u64 << i;
                            }
                        }
                        for i in 0..8usize {
                            if ((sim.qubits[l_lo[i] as usize] ^ snap_after_w1[l_lo[i] as usize]) >> lane) & 1 != 0 {
                                l_diff_hi |= 1u64 << i;
                            }
                        }
                        bad_lanes.push((lane, mf, t, r_same, l_same, y_same, s_same, lt0, hi_same, (sim.phase >> lane) & 1, l_diff_lo, l_diff_hi));
                    }
                }
                eprintln!("[MPROBE] After {name:16}: exact_match_vs_w1={}/64 ok_mask={:#018x} ph_cnt={}", ok_mask.count_ones(), ok_mask, sim.phase.count_ones());
                if name != "S4_Rev_B2_B1" {
                    let mut fwd_drift = 0u64;
                    for q in 0..620 { fwd_drift |= sim.qubits[q] ^ snap_after_fwd[q]; }
                    // Print if lanes 28, 30, 52 (B2, B3a, B1) drifted from snap_after_fwd before their own stage!
                    eprintln!("    drift_vs_fwd: lane28(B2)={} lane30(B3a)={} lane52(B1)={}",
                        (fwd_drift >> 28) & 1, (fwd_drift >> 30) & 1, (fwd_drift >> 52) & 1);
                }
                for x in bad_lanes.iter().take(24) {
                    eprintln!("    BAD lane={:2} mf={} t={:2} r_ok={} l_ok={} y_ok={} sign_ok={} lt0={} hi_ok={} ph={} u7_xor={:#04x} g8_xor={:#04x}", x.0, x.1, x.2, x.3, x.4, x.5, x.6, x.7, x.8, x.9, x.10, x.11);
                }
            }
        }
        let _ = (exp_r, exp_out, read_u256);
    }

    #[test]
    fn test_mul_620_debug_s4rev() {
        let p = p_secp();
        let prime = PrimeSpec::secp256k1();
        let all_wires: Vec<u16> = (0..620u16).collect();
        let mut rng_s = 0x9E3779B97F4A7C15u64;
        let mut nxt = || -> u64 {
            rng_s ^= rng_s << 13;
            rng_s ^= rng_s >> 7;
            rng_s ^= rng_s << 17;
            rng_s
        };
        let inv2_mod = |x: U256, r: U256| -> U256 {
            if !x.bit(0) { x >> 1usize } else {
                let s = U512::from(x) + U512::from(r);
                U256::from_limbs((s >> 1usize).into_limbs()[0..4].try_into().unwrap())
            }
        };
        let pow2neg256_p_u = |u: U256, r: U256| -> U256 {
            let prod = u.widening_mul(p);
            let mut x = U256::from_limbs((prod % U512::from(r)).into_limbs()[0..4].try_into().unwrap());
            for _ in 0..256 { x = inv2_mod(x, r); }
            x
        };

        // 2. Test `solve_t012_shared_127` (with `echo_t012_shared`) for `(w, k_tmp, is_top1)` including `w = 127, 129, 130, 131`:
        for &(w, k_tmp, is_top1) in &[(127usize, 3usize, false), (129, 2, false), (130, 2, true), (131, 2, true)] {
            let en_q = 0u16;
            let r_w: Vec<u16> = (1..1 + w as u16).collect();
            let acc: Vec<u16> = (140..140 + w as u16).collect();
            let tmp: Vec<u16> = (280..280 + k_tmp as u16).collect();
            let r_in = if is_top1 { &r_w[..w - 1] } else { &r_w[..] };
            let mut b = Builder::new();
            b.opt627 = true;
            solve_t012_shared_127(&mut b, &[en_q], &acc, r_in, is_top1, &tmp, &all_wires);
            let mut hs = Shake256::default();
            hs.update(b"dbg-solve");
            let mut xof = hs.finalize_xof();
            let mut sim = Simulator::new(620, 65536, &mut xof);
            for q in 300..620usize { sim.qubits[q] = nxt(); }
            let init_dirty: Vec<u64> = sim.qubits[300..620].to_vec();
            let mut exp_acc = [U256::ZERO; 64];
            let mut exp_tmp = [0u64; 64];
            let mut lane_t = [0usize; 64];
            for lane in 0..64usize {
                let en_on = lane < 48; // lanes 48..64 test en==0 with DIRTY tmp & arbitrary acc!
                if en_on { sim.qubits[en_q as usize] |= 1u64 << lane; }
                let t = lane % 4;
                lane_t[lane] = t;
                let mut rv = if is_top1 { U256::from(1u64) << (w - 1) } else { U256::from(1u64) << (w - 1 - (lane % 3)) };
                rv.set_bit(t, true);
                for i in (t + 1)..(w - 1 - if is_top1 { 0 } else { lane % 3 }) {
                    if (nxt() & 1) != 0 { rv.set_bit(i, true); }
                }
                for i in 0..w { if rv.bit(i) { sim.qubits[r_w[i] as usize] |= 1u64 << lane; } }
                if !en_on {
                    let mut a_rand = U256::ZERO;
                    for i in 0..w { if (nxt() & 1) != 0 { a_rand.set_bit(i, true); sim.qubits[acc[i] as usize] |= 1u64 << lane; } }
                    exp_acc[lane] = a_rand;
                    let mut tm = 0u64;
                    for (idx, &tq) in tmp.iter().enumerate() {
                        if (nxt() & 1) != 0 || idx == 0 { // force dirty tmp[0]=1 on en==0!
                            sim.qubits[tq as usize] |= 1u64 << lane;
                            tm |= 1u64 << idx;
                        }
                    }
                    exp_tmp[lane] = tm;
                } else {
                    let u7 = (nxt() & 0x7f) | if t >= 1 { 1 } else { 0 };
                    exp_acc[lane] = U256::from(u7);
                    if t >= 3 {
                        for i in 0..7 { if (u7 >> i) & 1 != 0 { sim.qubits[acc[i] as usize] |= 1u64 << lane; } }
                    } else {
                        let r_odd = rv >> t;
                        let u_t = u7 >> t;
                        let mut a_t = pow2neg256_p_u(U256::from(u_t), r_odd);
                        if !a_t.is_zero() { a_t = r_odd - a_t; }
                        for i in 0..(w - t) { if a_t.bit(i) { sim.qubits[acc[t + i] as usize] |= 1u64 << lane; } }
                        if t == 2 && ((u7 >> 1) & 1) != 0 { sim.qubits[acc[1] as usize] |= 1u64 << lane; }
                    }
                }
            }
            let mut st = SimExecState::new();
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                op_buf.clear();
                for &r in chunk { op_buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            let mut bad = 0usize;
            for lane in 0..64usize {
                let mut got = U256::ZERO;
                for i in 0..w { if (sim.qubits[acc[i] as usize] >> lane) & 1 != 0 { got.set_bit(i, true); } }
                let mut got_tm = 0u64;
                for (idx, &tq) in tmp.iter().enumerate() {
                    if (sim.qubits[tq as usize] >> lane) & 1 != 0 { got_tm |= 1u64 << idx; }
                }
                let tmp_nz = got_tm != exp_tmp[lane];
                if got != exp_acc[lane] || tmp_nz {
                    bad += 1;
                    if bad <= 6 {
                        eprintln!("  SOLVE_BAD k_tmp={k_tmp} top1={is_top1} lane={lane} t={} exp={:#04x} got_lo={:#04x} hi_nz={} tmp_nz={}",
                            lane_t[lane], exp_acc[lane].as_limbs()[0] & 0x7f, got.as_limbs()[0] & 0x7f, !(got >> 7usize).is_zero(), tmp_nz);
                    }
                }
            }
            let dirty_bad = (0..320).filter(|&i| sim.qubits[300 + i] != init_dirty[i]).count();
            eprintln!("[DBG] solve_t012 w={w} k_tmp={k_tmp} top1={is_top1}: ops={} bad={bad}/64 dirty_bad={dirty_bad} ph={}", b.rows.len(), sim.phase.count_ones()); assert_eq!((bad, dirty_bad, sim.phase.count_ones()), (0, 0, 0));
        }
        // 3. Test `prep_t012_and_solve_t3_m1_to_7` for `k_fin in [128, 129, 130, 131]` (`B4a, B3a, B2, B1`):
        for &k_fin in &[128usize, 129, 130, 131] {
            let l_hi = k_fin - 8;
            let en_q = 0u16;
            let r_rev: Vec<u16> = (1..1 + k_fin as u16).collect();
            let acc: Vec<u16> = (140..140 + k_fin as u16).collect();
            let u_hi: Vec<u16> = (280..280 + l_hi as u16).collect();
            let base_c = [420u16, 421u16];
            let mut b = Builder::new();
            b.opt627 = true;
            let solve_here = k_fin >= 130;
            prep_t012_and_solve_t3_m1_to_7(&mut b, &[en_q], &acc, &u_hi, &r_rev, &base_c, solve_here, &prime, &all_wires);
            if !solve_here {
                solve_t3_merged(&mut b, &[en_q], &acc, &r_rev, &base_c, false, None, &all_wires);
            }
            let mut hs = Shake256::default();
            hs.update(b"dbg-prep");
            let mut xof = hs.finalize_xof();
            let mut sim = Simulator::new(620, 65536, &mut xof);
            for q in 430..620usize { sim.qubits[q] = nxt(); }
            let init_dirty: Vec<u64> = sim.qubits[430..620].to_vec();
            let mut exp_acc = [U256::ZERO; 64];
            let mut lane_t = [0usize; 64];
            for lane in 0..64usize {
                sim.qubits[en_q as usize] |= 1u64 << lane;
                let t = lane % 5;
                lane_t[lane] = t;
                let mut rv = (U256::from(1u64) << (k_fin - 1)) | (U256::from(1u64) << t);
                for i in (t + 1)..(k_fin - 1) { if (nxt() & 1) != 0 { rv.set_bit(i, true); } }
                for i in 0..k_fin { if rv.bit(i) { sim.qubits[r_rev[i] as usize] |= 1u64 << lane; } }
                let mut u_pos = U256::ZERO;
                for i in 0..(k_fin - 1) { if (nxt() & 1) != 0 { u_pos.set_bit(i, true); } }
                if t >= 1 { u_pos.set_bit(0, true); } // gcd(u_pos, r') == 1 -> u_pos odd when r' even!
                for i in 0..l_hi { if u_pos.bit(7 + i) { sim.qubits[u_hi[i] as usize] |= 1u64 << lane; } }
                let prod = u_pos.widening_mul(p);
                let rem_p = U256::from_limbs((prod % U512::from(rv)).into_limbs()[0..4].try_into().unwrap());
                let w1 = if rem_p.is_zero() { U256::ZERO } else { rv - rem_p };
                for i in 0..k_fin { if w1.bit(i) { sim.qubits[acc[i] as usize] |= 1u64 << lane; } }
                let u7 = u_pos.as_limbs()[0] & 0x7f;
                if t >= 3 {
                    exp_acc[lane] = U256::from(u7);
                } else {
                    let r_odd = rv >> t;
                    let u_t = u7 >> t;
                    let mut a_t = pow2neg256_p_u(U256::from(u_t), r_odd);
                    if !a_t.is_zero() { a_t = r_odd - a_t; }
                    let mut ea = a_t << t;
                    if t == 2 && ((u7 >> 1) & 1) != 0 { ea.set_bit(1, true); }
                    exp_acc[lane] = ea;
                }
            }
            let mut st = SimExecState::new();
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                op_buf.clear();
                for &r in chunk { op_buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            let mut bad = 0usize;
            for lane in 0..64usize {
                let mut got = U256::ZERO;
                for i in 0..k_fin { if (sim.qubits[acc[i] as usize] >> lane) & 1 != 0 { got.set_bit(i, true); } }
                let bc_nz = base_c.iter().any(|&q| (sim.qubits[q as usize] >> lane) & 1 != 0);
                if got != exp_acc[lane] || bc_nz {
                    bad += 1;
                    if bad <= 4 { eprintln!("  PREP_BAD k_fin={k_fin} lane={lane} t={} bc_nz={bc_nz}", lane_t[lane]); }
                }
            }
            let dirty_bad = (0..190).filter(|&i| sim.qubits[430 + i] != init_dirty[i]).count();
            eprintln!("[DBG] prep_t012 k_fin={k_fin}: ops={} bad={bad}/64 dirty_bad={dirty_bad} ph={}", b.rows.len(), sim.phase.count_ones());
        }
    }
}

