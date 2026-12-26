//! Exact `Q = 622` (`max_q <= 621`, `C = n`, `n in {127, 128, 129}`) modular multiplication core (`I2`/`I10`/`Sym`).
//!
//! Computes `|r[n], Y_in[256], 0^n, pass> -> |r[n], (Y_in * r) mod P, 0^n, pass>` with ZERO extra `h0` wire
//! using a Two-Regime `hi = r[n - 1]` split:
//! - **Step 1 (`M1`):** unconditional 0-clean `pack_reduced_0clean + asym_0fire_no_ov(add)` -> `(r, Y_out, k)`
//!   (`k = (-P^{-1} * Y_out) mod r`, domain `Y_out >= k * C`, failure prob `< 2^{-95}`).
//! - **Step 2 + 3 (Regime A, `hi == 0`):** `n_lo = n - 1` `ymask` repayment (`h0 := k[n - 1] === 0`),
//!   with all 3 `Relay2n1` runs (`relay_only`) 100% UNCONTROLLED via the `1^{-1} === 1 mod r_lo` fixed point
//!   (domain excludes `r in {2^{n-1}, 2^{n-1}+1}`, prob `2^{-127}`) and `residue_post` UNCONTROLLED via `emit_phase_gated`.
//! - **Step 4 (Regime B, `hi == 1`):** exact zero-`h0` repayment of `(-1)^{<k, m_bit0>}`.

use super::div_622::{
    adjust_even_0clean_ctrl, adjust_even_0clean_top1_ctrl, all_wires_without, asym_0fire_no_ov,
    divide_reduced_622_r16, double_mod_0clean_top1, double_mod_const_0clean_top1,
    double_mod_even_iron_safe_top1, double_mod_odd_only_0clean, double_mod_odd_only_0clean_top1,
    emit_controlled, emit_phase_gated, horner_masked_ge4_0clean_ctrl, negate_mod_0clean,
    negate_mod_0clean_top1, pack_reduced_0clean, short_naf_0clean_top1_core,
};
use super::*;

/// Emits a sub-circuit containing `{X, CX, CCX, Z(cl_bit)}` controlled on `en == 1` using 1 dirty loan `d_loan`:
/// splits into maximal pure `{X, CX, CCX}` spans (run through `emit_controlled`) and gates every `[7, q, m, NONE]`
/// via `cz_via_dirty(en, q, m, d_loan)`.
fn emit_controlled_with_z(b: &mut Builder, en: u16, d_loan: u16, sub_rows: &[Row]) {
    let mut span_start = 0usize;
    for (i, &row) in sub_rows.iter().enumerate() {
        if row[0] == 7 {
            if span_start < i {
                emit_controlled(b, en, d_loan, &sub_rows[span_start..i]);
            }
            let (q, m) = (row[1], row[2]);
            debug_assert!(q != en && d_loan != en && d_loan != q);
            b.cz_via_dirty(en, q, m, d_loan);
            span_start = i + 1;
        }
    }
    if span_start < sub_rows.len() {
        emit_controlled(b, en, d_loan, &sub_rows[span_start..]);
    }
}

/// Exact 0-clean `M1 = rev(p2_long_div_0clean)`:
/// `(r[n], y[256] = Y_in, k[n] = 0^n) -> (r[n], y_out[256] = (Y_in * r) mod P, k_out[n] = (-P^{-1} * Y_out) mod r)`.
/// Domain: `Y_out >= k * C` (`P(fail) < 2^{-95}`). Mutates `y` and `k` wire vectors to track `pack_reduced_0clean` rotation.
fn emit_m1_0clean(
    b: &mut Builder,
    r: &[u16],
    y: &mut Vec<u16>,
    k: &mut Vec<u16>,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let mut c_val: i128 = 0;
    for &(sh, is_neg) in &prime.c_naf {
        if is_neg {
            c_val -= 1i128 << sh;
        } else {
            c_val += 1i128 << sh;
        }
    }
    assert!(c_val > 0);
    let c_u128 = c_val as u128;
    let c_bits: Vec<usize> = (0..128).filter(|&i| (c_u128 >> i) & 1 != 0).collect();

    pack_reduced_0clean(b, r, y, k);
    for &sh in c_bits.iter().rev() {
        asym_0fire_no_ov(b, k, y, sh, false, all_wires);
    }
}

/// 5-echo unitary on `acc` (len `n`, implicit `r'[n-1] === 1`):
/// maps `2^t * 1 -> 2^t * (+2^{-256} * P) mod r'` and `0 -> 0`!
/// When `odd_only == true`, only uses `double_mod_odd_only_0clean_top1` (safe when `m_lo[0]` is in `ctrls`, and 2x smaller!).
fn echo_2neg256_p_top1(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_lo: &[u16],
    odd_only: bool,
    all_wires: &[u16],
) {
    let pool_d = disjoint_pool(all_wires, &[acc, m_lo, ctrls]);
    let d = pool_d[0];
    let p_z = &pool_d[1..];
    let mut cc_d = Vec::with_capacity(ctrls.len() + 1);
    cc_d.extend_from_slice(ctrls);
    cc_d.push(d);
    let doub = |b: &mut Builder, cc: &[u16], c1: bool| {
        if odd_only {
            double_mod_odd_only_0clean_top1(b, cc, acc, m_lo, None, c1, all_wires);
        } else if c1 {
            double_mod_const_0clean_top1(b, cc, acc, m_lo, true, all_wires);
        } else {
            double_mod_0clean_top1(b, cc, acc, m_lo, None, all_wires);
        }
    };
    let add_2t_top1 = |b: &mut Builder, cc: &[u16]| {
        b.reverse(|b| doub(b, cc, false));
        doub(b, cc, true);
    };
    let rev_doub = |b: &mut Builder, k: usize| {
        for _ in 0..k {
            b.reverse(|b| doub(b, ctrls, false));
        }
    };
    let echo_sub_from_1 = |b: &mut Builder| {
        let toggle_p = |b: &mut Builder| {
            b.mcx_dirty(ctrls, d, p_z);
            b.zero_test(ctrls, acc, d, p_z);
            b.reverse(|b| add_2t_top1(b, ctrls));
            b.zero_test(ctrls, acc, d, p_z);
            add_2t_top1(b, ctrls);
        };
        let inv_1 = |b: &mut Builder| {
            negate_mod_0clean_top1(b, &cc_d, acc, m_lo, all_wires);
            add_2t_top1(b, &cc_d);
        };
        toggle_p(b);
        inv_1(b);
        toggle_p(b);
        inv_1(b);
    };
    rev_doub(b, 4);
    negate_mod_0clean_top1(b, ctrls, acc, m_lo, all_wires);
    echo_sub_from_1(b);
    rev_doub(b, 2);
    echo_sub_from_1(b);
    rev_doub(b, 4);
    echo_sub_from_1(b);
    rev_doub(b, 22);
    negate_mod_0clean_top1(b, ctrls, acc, m_lo, all_wires);
    echo_sub_from_1(b);
    rev_doub(b, 224);
    echo_sub_from_1(b);
}

/// Even-`r'` low-bit fill/clear for `u_pos = 2 * u_hi + 1` (since `gcd(u_pos, r') = 1 => u_pos[0] === 1` when `2 | r'`!):
/// Uses `C * (2 * u_hi + 1) = 2 * (C * u_hi + 0x8000_01e8) + 1` where `0x8000_01e8 = 2^31 + 2^9 - 2^5 + 2^3`.
fn even_fill_lsb_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    u_hi: &[u16],
    m_lo: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = acc.len();
    assert_eq!(m_lo.len(), n - 1);
    assert_eq!(u_hi.len(), n - 2);
    let pool_u = disjoint_pool(all_wires, &[u_hi, acc, m_lo, ctrls]);
    mul_c_inplace_mod2m(b, u_hi, &prime.c_naf, &pool_u);
    // Add (C >> 1) = 0x8000_01e8 = 2^31 + 2^9 - 2^5 + 2^3 in-place mod 2^{n-2}:
    b.inc_dirty(&[], &u_hi[31..], None, &pool_u);
    b.inc_dirty(&[], &u_hi[9..], None, &pool_u);
    b.dec_dirty(&[], &u_hi[5..], None, &pool_u);
    b.inc_dirty(&[], &u_hi[3..], None, &pool_u);

    // adjust_even_0clean_top1_ctrl: j=0 uses m_lo[0] (which is flipped to 1 inside adjust_even when r'[0]==0!),
    // j=1..n-1 uses u_hi[j-1]!
    let mut bits_pad = Vec::with_capacity(n - 1);
    bits_pad.push(m_lo[0]);
    bits_pad.extend_from_slice(u_hi);
    adjust_even_0clean_top1_ctrl(b, ctrls, m_lo, acc, Some(&bits_pad), true, all_wires);

    // Copy low t = ctz(r') bits of C * (2 * u_hi + 1) into acc[0..t]:
    // bit 0 is ALWAYS 1 when r'[0] == 0; bits 1..t are u_hi[0..t-1]!
    {
        let pool_cp = disjoint_pool(all_wires, &[acc, m_lo, u_hi, ctrls]);
        // i = 0: acc[0] ^= all(ctrls) & !m_lo[0]
        b.x(m_lo[0]);
        let mut cc0 = Vec::with_capacity(ctrls.len() + 1);
        cc0.extend_from_slice(ctrls);
        cc0.push(m_lo[0]);
        b.mcx_dirty(&cc0, acc[0], &pool_cp);
        b.x(m_lo[0]);
        // i = 1..n-2: acc[i] ^= all(ctrls) & [i < t] & u_hi[i - 1]
        // Note: m_lo_orig[i + 1] ^ (m_lo - 1)[i + 1] == 1  <==>  i + 1 <= t  <==>  i < t!
        let copy_mask = |b: &mut Builder| {
            for i in 1..(n - 2) {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls);
                cc.push(m_lo[i + 1]);
                cc.push(u_hi[i - 1]);
                b.mcx_dirty(&cc, acc[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_lo, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_lo, None, &pool_cp);
    }

    // Undo +(C >> 1) and mul_c on u_hi:
    b.dec_dirty(&[], &u_hi[3..], None, &pool_u);
    b.inc_dirty(&[], &u_hi[5..], None, &pool_u);
    b.dec_dirty(&[], &u_hi[9..], None, &pool_u);
    b.dec_dirty(&[], &u_hi[31..], None, &pool_u);
    b.reverse(|b| mul_c_inplace_mod2m(b, u_hi, &prime.c_naf, &pool_u));
}

/// Native-controlled `horner_consume_lsb_top1_ctrl` (consumes `u_lsb = u_pos[0]` into `acc[n - 1]`!):
/// Computes `acc = (-P * (2 * u_hi + u_lsb)) mod r'` (`r' = m_lo + 2^{n-1}`, requires `gcd(2*u_hi + u_lsb, r') = 1`).
fn horner_consume_lsb_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    c: &[u16],
    u_hi: &[u16],
    u_lsb: u16,
    m_lo: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = c.len() + 1;
    let l = u_hi.len();
    assert!(n >= 36 && m_lo.len() == n - 1 && l == n - 2);
    let mut acc: Vec<u16> = Vec::with_capacity(n);
    acc.extend_from_slice(c);
    acc.push(u_lsb);

    // 1. Copy u_lsb into acc = 2^t * u_lsb and zero u_lsb (acc[n-1]):
    {
        let pool_fb = disjoint_pool(all_wires, &[m_lo, &acc, ctrls]);
        let mut cc_u = Vec::with_capacity(ctrls.len() + 1);
        cc_u.extend_from_slice(ctrls);
        cc_u.push(u_lsb);
        first_bit_624(b, m_lo, &acc[..n - 1], true, &cc_u, pool_fb[0], &pool_fb[1..]);
        first_bit_624(b, m_lo, &acc[..n - 1], false, ctrls, u_lsb, &pool_fb[1..]);
    }
    // 2. 5-echo -> acc = 2^t * u_lsb * (+2^{-256} * P) mod r'
    echo_2neg256_p_top1(b, ctrls, &acc, m_lo, false, all_wires);
    // 3. L + 1 inverse doublings -> acc = 2^t * u_lsb * (+2^{-(256 + L + 1)} * P) mod r'
    for _ in 0..(l + 1) {
        b.reverse(|b| double_mod_0clean_top1(b, ctrls, &acc, m_lo, None, all_wires));
    }
    // 4. short_naf -> acc = 2^t * (-2^{-1} * P * u_lsb - P * u_hi) mod r_odd
    short_naf_0clean_top1_core(b, ctrls, &acc, u_hi, m_lo, all_wires);
    // 5. 1 forward doubling -> acc = 2^t * (-P * (2 * u_hi + u_lsb)) mod r_odd
    double_mod_0clean_top1(b, ctrls, &acc, m_lo, None, all_wires);
    // 6. Fill low t = ctz(r') bits for even r' (u_pos[0] === 1 guaranteed!):
    even_fill_lsb_top1_ctrl(b, ctrls, &acc, u_hi, m_lo, prime, all_wires);
}

/// Exact inverse of `horner_consume_lsb_top1_ctrl` when `u_hi[0..k_hmr]` (`u_pos[1..1+k_hmr]`) were `Hmr`-erased to `0^{k_hmr}`!
/// Supports `k_hmr in 1..=3` (`k_bits = k_hmr + 1 in 2..=4`: `B3a = 2`, `B2 = 3`, `B1 = 4`).
/// Entry:  `acc = (-P * u_pos) mod r'`, `u_hi[0..k_hmr] = 0`, `u_hi[k_hmr..] = u_pos[k_bits..]`.
/// Exit:   `acc[0..n-1] = 0^{n-1}`, `acc[n-1] (= u_lsb) = u_pos[0]`, `u_hi[0..k_hmr] = u_pos[1..k_bits]`!
fn uncompute_lsb_odd_slices_top1(
    b: &mut Builder,
    ctrls: &[u16],
    c: &[u16],
    u_hi: &[u16],
    u_lsb: u16,
    m_lo: &[u16],
    k_hmr: usize,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    assert!((1..=3).contains(&k_hmr));
    let k_bits = k_hmr + 1; // 2, 3, or 4
    let n = c.len() + 1;
    let l = u_hi.len();
    assert!(n >= 36 && m_lo.len() == n - 1 && l == n - 2);
    let mut acc: Vec<u16> = Vec::with_capacity(n);
    acc.extend_from_slice(c);
    acc.push(u_lsb);

    // 1. Copy known u_pos[1..min(t, k_bits)] directly from W_1_u[1..min(t, k_bits)] (since C === 1 mod 16!):
    {
        let pool = disjoint_pool(all_wires, &[&acc, m_lo, u_hi, ctrls]);
        for b_idx in 1..k_bits {
            // Active when m_lo[0..=b_idx] == 0^{b_idx + 1} (t >= b_idx + 1):
            for z in 0..=b_idx { b.x(m_lo[z]); }
            let mut cc = Vec::with_capacity(ctrls.len() + b_idx + 2);
            cc.extend_from_slice(ctrls);
            for z in 0..=b_idx { cc.push(m_lo[z]); }
            cc.push(acc[b_idx]);
            b.mcx_dirty(&cc, u_hi[b_idx - 1], &pool);
            for z in 0..=b_idx { b.x(m_lo[z]); }
        }
    }

    // 2. Exact reverse of Steps 6, 5, 4, 3 of horner_consume_lsb_top1_ctrl:
    b.reverse(|b| even_fill_lsb_top1_ctrl(b, ctrls, &acc, u_hi, m_lo, prime, all_wires));
    b.reverse(|b| double_mod_0clean_top1(b, ctrls, &acc, m_lo, None, all_wires));
    b.reverse(|b| short_naf_0clean_top1_core(b, ctrls, &acc, u_hi, m_lo, all_wires));
    for _ in 0..(l + 1) {
        double_mod_0clean_top1(b, ctrls, &acc, m_lo, None, all_wires);
    }

    // Now acc = 2^t * ((2^{min(t, k_bits)} * u_top + [t >= 1]) * (+2^{-256} * P) mod r_odd) on t >= 1,
    // and acc = u_pos[0..k_bits] * (+2^{-256} * P) mod r' on t == 0.
    // Negate acc, run s = 1 (step_fwd_all -> cancels the +[t >= 1]*P automatically!), then divide t >= 1 by 2^{min(t, k_bits)}!
    let add_2t_top1 = |b: &mut Builder, cc: &[u16]| {
        b.reverse(|b| double_mod_0clean_top1(b, cc, &acc, m_lo, None, all_wires));
        double_mod_const_0clean_top1(b, cc, &acc, m_lo, true, all_wires);
    };
    let sub_2t_top1 = |b: &mut Builder, cc: &[u16]| {
        b.reverse(|b| add_2t_top1(b, cc));
    };
    let add_1_odd_top1 = |b: &mut Builder, cc: &[u16], a: &[u16], m: &[u16]| {
        b.reverse(|b| double_mod_odd_only_0clean_top1(b, cc, a, m, None, false, all_wires));
        double_mod_odd_only_0clean_top1(b, cc, a, m, None, true, all_wires);
    };
    let sub_1_odd_top1 = |b: &mut Builder, cc: &[u16], a: &[u16], m: &[u16]| {
        b.reverse(|b| add_1_odd_top1(b, cc, a, m));
    };
    let add_2t_even_only = |b: &mut Builder, cc: &[u16]| {
        b.reverse(|b| double_mod_even_iron_safe_top1(b, cc, &acc[1..n], &m_lo[1..n - 1], None, acc[0], all_wires));
        double_mod_even_iron_safe_top1(b, cc, &acc[1..n], &m_lo[1..n - 1], Some(m_lo[0]), acc[0], all_wires);
    };
    let sub_2t_even_only = |b: &mut Builder, cc: &[u16]| {
        b.reverse(|b| add_2t_even_only(b, cc));
    };

    negate_mod_0clean_top1(b, ctrls, &acc, m_lo, all_wires);

    let step_fwd_all = |b: &mut Builder| {
        add_2t_top1(b, ctrls);
        for j in (0..256usize).rev() {
            double_mod_0clean_top1(b, ctrls, &acc, m_lo, None, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { sub_2t_top1(b, ctrls); }
            else if j == 6 { add_2t_top1(b, ctrls); }
        }
    };
    let step_rev_all = |b: &mut Builder| {
        for j in 0..256usize {
            if matches!(j, 0 | 4 | 10 | 32) { sub_2t_top1(b, ctrls); }
            else if j == 6 { add_2t_top1(b, ctrls); }
            b.reverse(|b| double_mod_0clean_top1(b, ctrls, &acc, m_lo, None, all_wires));
        }
        add_2t_top1(b, ctrls);
    };
    let step_fwd_odd = |b: &mut Builder, extra: &[u16], a: &[u16], m: &[u16]| {
        let mut cc = Vec::with_capacity(ctrls.len() + extra.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(extra);
        add_1_odd_top1(b, &cc, a, m);
        for j in (0..256usize).rev() {
            double_mod_odd_only_0clean_top1(b, &cc, a, m, None, false, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { sub_1_odd_top1(b, &cc, a, m); }
            else if j == 6 { add_1_odd_top1(b, &cc, a, m); }
        }
    };
    let step_rev_odd = |b: &mut Builder, extra: &[u16], a: &[u16], m: &[u16]| {
        let mut cc = Vec::with_capacity(ctrls.len() + extra.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(extra);
        for j in 0..256usize {
            if matches!(j, 0 | 4 | 10 | 32) { sub_1_odd_top1(b, &cc, a, m); }
            else if j == 6 { add_1_odd_top1(b, &cc, a, m); }
            b.reverse(|b| double_mod_odd_only_0clean_top1(b, &cc, a, m, None, false, all_wires));
        }
        add_1_odd_top1(b, &cc, a, m);
    };

    // s = 1: cancels +1*P on t >= 1 automatically, then divide t >= 1 by 2^{min(t, k_bits)} (1..3 single doublings!):
    step_fwd_all(b);
    {
        b.x(m_lo[0]);
        let mut cc_ev = Vec::with_capacity(ctrls.len() + 1);
        cc_ev.extend_from_slice(ctrls);
        cc_ev.push(m_lo[0]);
        b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc_ev, &acc[1..n], &m_lo[1..n - 1], None, acc[0], all_wires));
        if k_bits >= 3 {
            b.x(m_lo[1]);
            let mut cc2 = cc_ev.clone();
            cc2.push(m_lo[1]);
            b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc2, &acc[2..n], &m_lo[2..n - 1], None, acc[1], all_wires));
            if k_bits >= 4 {
                b.x(m_lo[2]);
                let mut cc3 = cc2.clone();
                cc3.push(m_lo[2]);
                b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc3, &acc[3..n], &m_lo[3..n - 1], None, acc[2], all_wires));
                b.x(m_lo[2]);
            }
            b.x(m_lo[1]);
        }
        b.x(m_lo[0]);
    }

    let s_max = (1usize << k_bits) - 1; // 3 (B3a), 7 (B2), 15 (B1)
    let pool_z = disjoint_pool(all_wires, &[&acc, &m_lo[..k_bits], &u_hi[..k_hmr], ctrls]);
    for s in 2..=s_max {
        // Choose cheapest slice; every t stops on an ODD s so all t finish at scale P (with M_max_even = old + 1)!
        if k_bits == 4 {
            if s <= 5 {
                if (s & 1) == 1 { step_fwd_all(b); } else { step_rev_all(b); }
            } else if s <= 9 {
                if (s & 1) == 1 {
                    step_fwd_odd(b, &[], &acc, m_lo);
                    b.x(m_lo[0]);
                    step_fwd_odd(b, &[m_lo[0]], &acc[1..], &m_lo[1..]);
                    b.x(m_lo[0]);
                } else {
                    step_rev_odd(b, &[], &acc, m_lo);
                    b.x(m_lo[0]);
                    step_rev_odd(b, &[m_lo[0]], &acc[1..], &m_lo[1..]);
                    b.x(m_lo[0]);
                }
            } else if (s & 1) == 1 {
                step_fwd_odd(b, &[], &acc, m_lo);
            } else {
                step_rev_odd(b, &[], &acc, m_lo);
            }
        } else if k_bits == 3 {
            if s <= 3 {
                if (s & 1) == 1 { step_fwd_all(b); } else { step_rev_all(b); }
            } else if s <= 5 {
                if (s & 1) == 1 {
                    step_fwd_odd(b, &[], &acc, m_lo);
                    b.x(m_lo[0]);
                    step_fwd_odd(b, &[m_lo[0]], &acc[1..], &m_lo[1..]);
                    b.x(m_lo[0]);
                } else {
                    step_rev_odd(b, &[], &acc, m_lo);
                    b.x(m_lo[0]);
                    step_rev_odd(b, &[m_lo[0]], &acc[1..], &m_lo[1..]);
                    b.x(m_lo[0]);
                }
            } else if (s & 1) == 1 {
                step_fwd_odd(b, &[], &acc, m_lo);
            } else {
                step_rev_odd(b, &[], &acc, m_lo);
            }
        } else {
            // k_bits == 2 (s in 2..=3): both s=2,3 use step_all so t>=1 finishes on odd s=3 (M_max=2 = 1+1)!
            if (s & 1) == 1 { step_fwd_all(b); } else { step_rev_all(b); }
        }

        // Write u_pos[1..k_bits] into u_hi[0..k_hmr]:
        // t == 0 (m_lo[0] == 1): s = u_pos[0..k_bits], so u_pos[bit] is (s >> bit) & 1 for bit = 1..k_bits!
        {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(m_lo[0]);
            for bit in 1..k_bits {
                if (s >> bit) & 1 != 0 {
                    b.zero_test(&cc, &acc, u_hi[bit - 1], &pool_z);
                }
            }
        }
        // On t >= 1, s_even = s - 1!
        let s_ev = s - 1;
        // t == 1 (!m_lo[0] && m_lo[1]): s_ev = u_pos[1..k_bits] in 1..=(1<<k_hmr)-1
        if s_ev < (1usize << k_hmr) {
            b.x(m_lo[0]);
            let mut cc = Vec::with_capacity(ctrls.len() + 2);
            cc.extend_from_slice(ctrls);
            cc.push(m_lo[0]);
            cc.push(m_lo[1]);
            for bit in 0..k_hmr {
                if (s_ev >> bit) & 1 != 0 {
                    b.zero_test(&cc, &acc, u_hi[bit], &pool_z);
                }
            }
            b.x(m_lo[0]);
        }
        // t == 2 (!m_lo[0] && !m_lo[1] && m_lo[2]): s_ev = u_pos[2..k_bits]
        if k_bits >= 3 && s_ev < (1usize << (k_bits - 2)) {
            b.x(m_lo[0]);
            b.x(m_lo[1]);
            let mut cc = Vec::with_capacity(ctrls.len() + 3);
            cc.extend_from_slice(ctrls);
            cc.push(m_lo[0]);
            cc.push(m_lo[1]);
            cc.push(m_lo[2]);
            for bit in 0..(k_bits - 2) {
                if (s_ev >> bit) & 1 != 0 {
                    b.zero_test(&cc, &acc, u_hi[1 + bit], &pool_z);
                }
            }
            b.x(m_lo[1]);
            b.x(m_lo[0]);
        }
        // t == 3 (!m_lo[0..3] && m_lo[3]): s_ev = u_pos[3] == 1
        if k_bits == 4 && s_ev == 1 {
            b.x(m_lo[0]);
            b.x(m_lo[1]);
            b.x(m_lo[2]);
            let mut cc = Vec::with_capacity(ctrls.len() + 4);
            cc.extend_from_slice(ctrls);
            cc.push(m_lo[0]);
            cc.push(m_lo[1]);
            cc.push(m_lo[2]);
            cc.push(m_lo[3]);
            b.zero_test(&cc, &acc, u_hi[2], &pool_z);
            b.x(m_lo[2]);
            b.x(m_lo[1]);
            b.x(m_lo[0]);
        }
    }

    // Now acc = 2^t * P * (m_known - [t==0]*u_0) mod r' where:
    //   m_known = M_max(t) - s_known(t), with:
    //     k_bits=4: M_max = (15, 7, 3, 3, 3) for t=(0, 1, 2, 3, >=4);
    //               s_known = (2*u_hi[0..3], u_hi[0..3], u_hi[1..3], u_hi[2], 0).
    //     k_bits=3: M_max = (7, 3, 1, 1) for t=(0, 1, 2, >=3);
    //               s_known = (2*u_hi[0..2], u_hi[0..2], u_hi[1], 0).
    //     k_bits=2: M_max = (3, 1, 1) for t=(0, 1, >=2);
    //               s_known = (2*u_hi[0], u_hi[0], 0).
    // Notice every bit b_idx of m_known has a simple closed form!
    let apply_bit_m = |b: &mut Builder, b_idx: usize, is_add: bool| {
        let do_odd = |b: &mut Builder, extra: &[u16], a: &[u16], m: &[u16], add: bool| {
            let mut cc = Vec::with_capacity(ctrls.len() + extra.len());
            cc.extend_from_slice(ctrls);
            cc.extend_from_slice(extra);
            if add { add_1_odd_top1(b, &cc, a, m); } else { sub_1_odd_top1(b, &cc, a, m); }
        };
        if b_idx == 0 {
            // m_known bit 0:
            //   t == 0: 1 (since 15 - 2*s_hi is ALWAYS odd!)
            //   t == 1: !u_hi[0]
            //   t == 2 (k_bits>=3): !u_hi[1]; (k_bits==2): 1
            //   t == 3 (k_bits==4): !u_hi[2]; (k_bits<=3): 1
            //   t >= k_bits: 1
            // = 1 - [t==1]*u_hi[0] - [t==2 & k>=3]*u_hi[1] - [t==3 & k==4]*u_hi[2]!
            if is_add { add_2t_top1(b, ctrls); } else { sub_2t_top1(b, ctrls); }
            b.x(m_lo[0]);
            do_odd(b, &[m_lo[0], u_hi[0]], &acc[1..], &m_lo[1..], !is_add);
            if k_bits >= 3 {
                b.x(m_lo[1]);
                do_odd(b, &[m_lo[0], m_lo[1], u_hi[1]], &acc[2..], &m_lo[2..], !is_add);
                if k_bits == 4 {
                    b.x(m_lo[2]);
                    do_odd(b, &[m_lo[0], m_lo[1], m_lo[2], u_hi[2]], &acc[3..], &m_lo[3..], !is_add);
                    b.x(m_lo[2]);
                }
                b.x(m_lo[1]);
            }
            b.x(m_lo[0]);
            return;
        }
        if b_idx == 1 {
            // m_known bit 1:
            //   k_bits==2: t==0 -> !u_hi[0]; t>=1 -> 0
            //   k_bits==3: t==0 -> !u_hi[0]; t==1 -> !u_hi[1]; t>=2 -> 0
            //   k_bits==4: t==0 -> !u_hi[0]; t==1 -> !u_hi[1]; t==2 -> !u_hi[2]; t>=3 -> 1 (since M_max=3!)
            if k_bits == 4 {
                if is_add { add_2t_top1(b, ctrls); } else { sub_2t_top1(b, ctrls); }
                do_odd(b, &[u_hi[0]], &acc, m_lo, !is_add);
                b.x(m_lo[0]);
                do_odd(b, &[m_lo[0], u_hi[1]], &acc[1..], &m_lo[1..], !is_add);
                b.x(m_lo[1]);
                do_odd(b, &[m_lo[0], m_lo[1], u_hi[2]], &acc[2..], &m_lo[2..], !is_add);
                b.x(m_lo[1]);
                b.x(m_lo[0]);
            } else {
                b.x(u_hi[0]);
                do_odd(b, &[u_hi[0]], &acc, m_lo, is_add);
                b.x(u_hi[0]);
                if k_bits == 3 {
                    b.x(m_lo[0]);
                    b.x(u_hi[1]);
                    do_odd(b, &[m_lo[0], u_hi[1]], &acc[1..], &m_lo[1..], is_add);
                    b.x(u_hi[1]);
                    b.x(m_lo[0]);
                }
            }
            return;
        }
        if b_idx == 2 {
            // Only present when k_bits >= 3!
            //   k_bits==3: t==0 -> !u_hi[1]; t>=1 -> 0
            //   k_bits==4: t==0 -> !u_hi[1]; t==1 -> !u_hi[2]; t>=2 -> 0
            b.x(u_hi[1]);
            do_odd(b, &[u_hi[1]], &acc, m_lo, is_add);
            b.x(u_hi[1]);
            if k_bits == 4 {
                b.x(m_lo[0]);
                b.x(u_hi[2]);
                do_odd(b, &[m_lo[0], u_hi[2]], &acc[1..], &m_lo[1..], is_add);
                b.x(u_hi[2]);
                b.x(m_lo[0]);
            }
            return;
        }
        // b_idx == 3 (only when k_bits == 4): t==0 -> !u_hi[2]; t>=1 -> 0!
        b.x(u_hi[2]);
        do_odd(b, &[u_hi[2]], &acc, m_lo, is_add);
        b.x(u_hi[2]);
    };

    // Zero acc (leaving -u_0 * 2^{-top_shift} * P on t == 0, and 0 on t >= 1!):
    // Note: max bit index is k_bits - 1, so run 256 + (k_bits - 1) reverse doublings!
    let top_shift = 256 + k_bits - 1; // 257 (B3a), 258 (B2), 259 (B1)
    let mut cc_ev = Vec::with_capacity(ctrls.len() + 1);
    cc_ev.extend_from_slice(ctrls);
    cc_ev.push(m_lo[0]);
    for j in 0..=top_shift {
        for b_idx in 0..k_bits {
            if j == b_idx || j == 4 + b_idx || j == 10 + b_idx || j == 32 + b_idx {
                apply_bit_m(b, b_idx, true);
            } else if j == 6 + b_idx || j == 256 + b_idx {
                apply_bit_m(b, b_idx, false);
            }
        }
        if matches!(j, 0 | 4 | 10 | 32) {
            b.x(m_lo[0]);
            add_2t_even_only(b, &cc_ev);
            b.x(m_lo[0]);
        } else if matches!(j, 6 | 256) {
            b.x(m_lo[0]);
            sub_2t_even_only(b, &cc_ev);
            b.x(m_lo[0]);
        }
        if j < top_shift {
            b.reverse(|b| double_mod_0clean_top1(b, ctrls, &acc, m_lo, None, all_wires));
        }
    }

    // Now on t >= 1: acc === 0^n!
    // On t == 0 (m_lo[0] == 1): acc === -u_0 * (+2^{-top_shift} * P) mod r'!
    // Shift by 2^{k_bits - 1} + negate -> acc === u_0 * (+2^{-256} * P) mod r', then rev(5-echo) -> acc === u_0 * 1!
    {
        let mut cc_odd = Vec::with_capacity(ctrls.len() + 1);
        cc_odd.extend_from_slice(ctrls);
        cc_odd.push(m_lo[0]);
        for _ in 0..(k_bits - 1) {
            double_mod_odd_only_0clean_top1(b, &cc_odd, &acc, m_lo, None, false, all_wires);
        }
        negate_mod_0clean_top1(b, &cc_odd, &acc, m_lo, all_wires);
        b.reverse(|b| echo_2neg256_p_top1(b, &cc_odd, &acc, m_lo, true, all_wires));
        // Now on t == 0: acc[0] == u_0, acc[1..n] == 0! Move acc[0] -> u_lsb (acc[n - 1]):
        let pool = disjoint_pool(all_wires, &[&acc, m_lo, ctrls]);
        let mut cc_a0 = cc_odd.clone();
        cc_a0.push(acc[0]);
        b.mcx_dirty(&cc_a0, u_lsb, &pool);
        let mut cc_ul = cc_odd.clone();
        cc_ul.push(u_lsb);
        b.mcx_dirty(&cc_ul, acc[0], &pool);
        // On t >= 1 (!m_lo[0]): u_pos[0] === 1 -> set u_lsb = 1!
        b.x(m_lo[0]);
        let mut cc_ev = Vec::with_capacity(ctrls.len() + 1);
        cc_ev.extend_from_slice(ctrls);
        cc_ev.push(m_lo[0]);
        b.mcx_dirty(&cc_ev, u_lsb, &pool);
        b.x(m_lo[0]);
    }
}

/// Emits Steps 1 + 2 + 3 of `mul_p0b_622` for any `n in {127, 128, 129}` (`C = n`, `max_q = 621`):
/// - Regime A (`r[n - 1] == 0`): 100% DONE at `|r, Y_out, 0^n, pass>`, net phase = 0.
/// - Regime B (`r[n - 1] == 1`): `(-1)^{<k, m_bit0[0..n]>} |r, Y_out, 0^n, pass>`, all `m_bit1..m_sg2` cleared.
/// Uses `2*n + 2` private classical bits (`256 / 258 / 260` for `n = 127 / 128 / 129`).
fn emit_mul_622_step123(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    omit_sg1_mutant: bool,
    omit_sg2_mutant: bool,
    omit_bit2_mutant: bool,
) -> (Builder, StageCounts, Vec<u16>, Vec<u16>) {
    let n = r.len();
    assert!(matches!(n, 127 | 128 | 129), "emit_mul_622 expects n in 127..=129, got {n}");
    let n_lo = n - 1;
    assert_eq!(y_in.len(), 256);
    assert_eq!(clean.len(), n);
    assert_eq!(pass.len(), 622 - 256 - 2 * n);
    let width = 622usize;
    let mut lanes = clean
        .iter()
        .chain(pass)
        .chain(y_in)
        .chain(r)
        .copied()
        .collect::<Vec<_>>();
    lanes.sort_unstable();
    assert!(lanes.iter().copied().eq(0..width as u16));

    // Classical bits: 2*n + 2 total (`m_bit0[n]`, `m_bit1[n_lo]`, `m_bit2[1]`, `m_sg1[1]`, `m_sg2[1]`)!
    let m_bit0: u16 = bit0;
    let m_bit1: u16 = bit0 + n as u16;
    let m_bit2: u16 = m_bit1 + n_lo as u16;
    let m_sg1: u16 = m_bit2 + 1;
    let m_sg2: u16 = m_sg1 + 1;

    let mut all_wires: Vec<u16> = Vec::with_capacity(width);
    all_wires.extend_from_slice(pass);
    all_wires.extend_from_slice(r);
    all_wires.extend_from_slice(y_in);
    all_wires.extend_from_slice(clean);

    let prime = PrimeSpec::secp256k1();
    let mut b = Builder::new();
    b.spare = false;
    b.opt627 = true;
    let mut sc = StageCounts::default();
    let mut prev_len = 0usize;
    let mut mark = |name: &'static str, rows: &mut Vec<Row>, prev: &mut usize| {
        let slice = &rows[*prev..];
        sc.stages.push((name, slice.len(), count_ccx(slice)));
        *prev = rows.len();
    };

    // ---- STEP 1: Unconditional M1 (`pack_reduced_0clean + asym_0fire_no_ov(add)`) ----
    let mut y_cur: Vec<u16> = y_in.to_vec();
    let mut k_cur: Vec<u16> = clean.to_vec();
    emit_m1_0clean(&mut b, r, &mut y_cur, &mut k_cur, &prime, &all_wires);
    crate::point_add::ymask::relay::factor_limb(&mut b.rows, prev_len);
    mark("M1_PackAddC", &mut b.rows, &mut prev_len);

    let hi = r[n_lo];
    let d0_ctrl = pass[0];
    let r_lo = &r[0..n_lo];
    let k_lo = &k_cur[0..n_lo];
    let h0 = k_cur[n_lo]; // === 0 on Regime A (hi == 0)!
    let pass_sub = &pass[1..]; // 111 / 109 / 107 wires disjoint from hi and d0_ctrl!

    // Build pre-factored Regime A ymask chunks (virtual 0..620 strictly excluding hi and d0_ctrl!):
    let chunks = crate::point_add::ymask::build_ymask_reg_a_chunks_n(
        r_lo,
        &y_cur,
        k_lo,
        h0,
        pass_sub,
        m_bit0,
        m_bit2,
        m_sg2,
        omit_bit2_mutant,
        omit_sg2_mutant,
    );

    // ---- STEP 2: Convert k_full -> 2^t * k_mul1 on Regime A (!hi), then residue_pre + Hmr(k_cur -> m_bit0) ----
    b.x(hi);
    {
        let y_lo_m = &y_cur[0..n_lo - 1];
        let pool_y = disjoint_pool(&all_wires, &[y_lo_m, &[hi]]);
        b.reverse(|b| mul_c_inplace_mod2m(b, y_lo_m, &prime.c_naf, &pool_y));
        // Erase k_lo[0..t] using y_lo_m[0..t] (where t = ctz(r_lo), gated on hi == 1 i.e. !hi_orig):
        {
            let pool_cp = disjoint_pool(&all_wires, &[r_lo, k_lo, y_lo_m, &[hi]]);
            let copy_mask = |b: &mut Builder| {
                for i in 0..(n_lo - 1) {
                    b.mcx_dirty(&[hi, r_lo[i + 1], y_lo_m[i]], k_lo[i], &pool_cp);
                }
            };
            copy_mask(&mut b);
            b.dec_dirty(&[], r_lo, None, &pool_cp);
            copy_mask(&mut b);
            b.inc_dirty(&[], r_lo, None, &pool_cp);
        }
        // Turn k_lo = 2^t * k_hi -> 2^t * ((2^t * k_hi + y_lo_m[0..t]) mod r_odd) = 2^t * k_mul1!
        b.reverse(|b| adjust_even_0clean_ctrl(b, &[hi], r_lo, k_lo, Some(y_lo_m), true, &all_wires));
        mul_c_inplace_mod2m(&mut b, y_lo_m, &prime.c_naf, &pool_y);
    }
    emit_controlled(&mut b, hi, d0_ctrl, &chunks.residue_pre);
    b.x(hi);
    for j in 0..n {
        b.hmr(k_cur[j], m_bit0 + j as u16);
    }
    mark("S2_ResPre_Hmr", &mut b.rows, &mut prev_len);

    // ---- STEP 3: Regime A ymask repayment (3x UNCONTROLLED relay_only + UNCONTROLLED residue_post!) ----
    let run_relay_uncontrolled = |b: &mut Builder, reverse: bool| {
        b.cx(hi, k_lo[0]);
        if !reverse {
            b.rows.extend_from_slice(&chunks.relay_only);
        } else {
            b.rows.extend(chunks.relay_only.iter().rev().copied());
        }
        b.cx(hi, k_lo[0]);
    };

    // 3a. inv1
    b.x(hi);
    emit_controlled(&mut b, hi, d0_ctrl, &chunks.inv_prelude);
    b.x(hi);
    b.hmr(h0, m_sg1);
    mark("S3_Inv1_Pre", &mut b.rows, &mut prev_len);
    run_relay_uncontrolled(&mut b, false);
    mark("S3_Inv1_Relay", &mut b.rows, &mut prev_len);
    b.x(hi);
    emit_controlled(&mut b, hi, d0_ctrl, &chunks.signrec);
    b.x(hi);
    mark("S3_Inv1_Signrec", &mut b.rows, &mut prev_len);

    // 3b. mask1
    b.x(hi);
    emit_controlled(&mut b, hi, d0_ctrl, &chunks.mask1);
    b.x(hi);
    for j in 0..n_lo {
        b.hmr(k_lo[j], m_bit1 + j as u16);
    }
    mark("S3_Mask1_Hmr", &mut b.rows, &mut prev_len);

    // 3c. residue_post
    b.x(hi);
    emit_phase_gated(&mut b, hi, d0_ctrl, &chunks.residue_post, 65535, 65535);
    b.x(hi);
    b.hmr(h0, m_bit2);
    mark("S3_ResPost_Hmr", &mut b.rows, &mut prev_len);

    // 3d. inv2
    b.x(hi);
    emit_controlled(&mut b, hi, d0_ctrl, &chunks.inv_prelude);
    if !omit_sg1_mutant {
        b.cz_via_dirty(hi, h0, m_sg1, d0_ctrl);
    }
    b.x(hi);
    b.hmr(h0, m_sg2);
    mark("S3_Inv2_Pre", &mut b.rows, &mut prev_len);
    run_relay_uncontrolled(&mut b, false);
    mark("S3_Inv2_Relay", &mut b.rows, &mut prev_len);
    b.x(hi);
    emit_controlled(&mut b, hi, d0_ctrl, &chunks.signrec);
    b.x(hi);
    mark("S3_Inv2_Signrec", &mut b.rows, &mut prev_len);

    // 3e. Repay Z(!hi & k_lo, m_bit1) + ctrl(!hi) mask1_inv_phase
    b.x(hi);
    for j in 0..n_lo {
        b.cz_via_dirty(hi, k_lo[j], m_bit1 + j as u16, d0_ctrl);
    }
    emit_controlled_with_z(&mut b, hi, d0_ctrl, &chunks.mask1_inv_phase);
    b.x(hi);
    mark("S3_Mask1Inv", &mut b.rows, &mut prev_len);

    // 3f. inv3_rev
    b.x(hi);
    let rev_signrec: Vec<Row> = chunks.signrec.iter().rev().copied().collect();
    emit_controlled(&mut b, hi, d0_ctrl, &rev_signrec);
    b.x(hi);
    mark("S3_Inv3_Signrec", &mut b.rows, &mut prev_len);
    run_relay_uncontrolled(&mut b, true);
    mark("S3_Inv3_Relay", &mut b.rows, &mut prev_len);
    b.x(hi);
    emit_controlled_with_z(&mut b, hi, d0_ctrl, &chunks.inv3_prelude);
    b.x(hi);
    mark("S3_Inv3_Pre", &mut b.rows, &mut prev_len);

    (b, sc, y_cur, k_cur)
}

/// General `Q = 622` (`max_q <= 621`, `C = n`, `n in {127, 128, 129}`) modular multiplication core:
/// - `n = 127` (`I2`,  Route D2): `r[127]`, `y[256]`, `clean[127]`, `pass[112]` (`622` qubits, `256` cl bits)
/// - `n = 128` (`Sym`, Route C):  `r[128]`, `y[256]`, `clean[128]`, `pass[110]` (`622` qubits, `258` cl bits)
/// - `n = 129` (`I10`, Route D2): `r[129]`, `y[256]`, `clean[129]`, `pass[108]` (`622` qubits, `260` cl bits)
/// Domain: `r >= 32`, `r not in {2^{n-1}, 2^{n-1}+1}`, `Y_out >= k * C` (combined fail prob `< 2^{-95}`).
pub fn emit_mul_622_n(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, StageCounts) {
    emit_mul_622_impl(r, y_in, clean, pass, bit0, false, false, false, false, false)
}

/// Complete `Q = 622` (`max_q <= 621`, `C = 129`, `pass = 108`) `I10` (`n = 129`) modular multiplication core.
pub fn emit_mul_622_i10(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, StageCounts) {
    assert_eq!(r.len(), 129);
    emit_mul_622_impl(r, y_in, clean, pass, bit0, false, false, false, false, false)
}

/// Positive-control phase mutant (omits Regime B `m_bit0` repayment -> must trigger phase error on Regime B).
pub fn emit_mul_622_poison(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, StageCounts) {
    emit_mul_622_impl(r, y_in, clean, pass, bit0, false, false, false, true, false)
}

fn emit_mul_622_impl(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    omit_sg1_mutant: bool,
    omit_sg2_mutant: bool,
    omit_bit2_mutant: bool,
    omit_mbit0_mutant: bool,
    omit_mu_mutant: bool,
) -> (Builder, StageCounts) {
    let n = r.len();
    assert!(matches!(n, 127 | 128 | 129));
    let (mut b, mut sc, y_cur, k_cur) = emit_mul_622_step123(
        r,
        y_in,
        clean,
        pass,
        bit0,
        omit_sg1_mutant,
        omit_sg2_mutant,
        omit_bit2_mutant,
    );
    let mut prev_len = b.rows.len();
    let mut mark = |name: &'static str, rows: &mut Vec<Row>, prev: &mut usize| {
        if !name.contains("Walk") {
            crate::point_add::ymask::relay::factor_limb(rows, *prev);
        }
        let slice = &rows[*prev..];
        sc.stages.push((name, slice.len(), count_ccx(slice)));
        *prev = rows.len();
    };

    let width = 622usize;
    let mut all_wires: Vec<u16> = Vec::with_capacity(width);
    all_wires.extend_from_slice(pass);
    all_wires.extend_from_slice(r);
    all_wires.extend_from_slice(y_in);
    all_wires.extend_from_slice(clean);

    let prime = PrimeSpec::secp256k1();
    let d0_ctrl = pass[0];
    let m_bit0: u16 = bit0; // live n bits from Step 2!
    let m_bit1: u16 = bit0 + n as u16; // dead after Step 3 -> reuse 7 bits for Regime B u_pos Hmr!
    let m_u_b3b: u16 = m_bit1;
    let m_u_b3a: u16 = m_bit1 + 1;
    let m_u_b2: [u16; 2] = [m_bit1 + 2, m_bit1 + 3];
    let m_u_b1: [u16; 3] = [m_bit1 + 4, m_bit1 + 5, m_bit1 + 6];

    let mcswap = |b: &mut Builder, ctrls: &[u16], a: u16, bw: u16, all: &[u16]| {
        if ctrls.len() == 1 {
            b.cswap(ctrls[0], a, bw);
            return;
        }
        let pool = disjoint_pool(all, &[ctrls, &[a, bw]]);
        b.cx(bw, a);
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        cc.push(a);
        b.mcx_dirty(&cc, bw, &pool);
        b.cx(bw, a);
    };

    // ---- STEP 4: Exact Zero-h0 Regime B (`r[n - 1] == 1`) Repayment of `(-1)^{<k, m_bit0[0..n]>}` ----
    let l_lo: Vec<u16> = r.to_vec();
    let mut y_s1: Vec<u16> = y_cur.clone();
    let mut r_lo_s1: Vec<u16> = k_cur.clone();
    let [r_top, sign, l_top, hi_copy] = divide_reduced_622_r16(&mut b, &l_lo, &mut y_s1, &mut r_lo_s1);
    assert_eq!(y_s1.len(), 252);
    b.cx(l_lo[n - 1], hi_copy); // hi_copy = r[n - 1]: 0 on Reg A, 1 on Reg B!
    mark("S4_P0a_Fwd", &mut b.rows, &mut prev_len);

    let mut r_reg: Vec<u16> = Vec::with_capacity(n + 1);
    r_reg.extend_from_slice(&r_lo_s1);
    r_reg.push(r_top);

    // Unconditional Walk #1 (n-bit, 2-cache = [l_top, y_s1[251]] for r >= 32, fail prob < 2^{-123}!):
    let emit_walk1 = |b: &mut Builder, rev: bool| {
        let loan = disjoint_pool(&all_wires, &[&l_lo, &r_reg, &[sign, l_top, y_s1[251], hi_copy]]);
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
        let emit_fn = |b: &mut Builder| {
            crate::point_add::ymask::relay::emit_2n1_canonical(&cfg, &[l_top as i32, y_s1[251] as i32], |kind, a, bc, t| match kind {
                0 => b.x(t),
                1 => b.cx(bc, t),
                2 => b.ccx(a, bc, t),
                _ => unreachable!(),
            })
            .expect("S4 Walk1");
        };
        if rev { b.reverse(emit_fn); } else { emit_fn(b); }
    };
    emit_walk1(&mut b, false);
    mark("S4_Walk1_Fwd", &mut b.rows, &mut prev_len);

    let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect(); // [r'[0..k_fin], 0^{m_fin-1}], r_rev_hi[n-1]=r_reg[1]
    let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect(); // [u_pos (k_fin-1), rev(g)], l_rev_hi[n-1]=l_lo[0]
    let q_hi_bits = 257 - n; // 128 for n=129 (129 for n=128, 130 for n=127)
    let y_clean: &[u16] = &y_s1[q_hi_bits..252]; // n - 5 clean wires on Regime B (124 for n=129)!
    assert_eq!(y_clean.len(), n - 5);

    // Wire-ordered accumulators so every W_2 <-> u_pos swap lands directly in its final home!
    let mut c_b3b: Vec<u16> = Vec::with_capacity(n - 3);
    c_b3b.push(r_reg[0]);
    c_b3b.extend_from_slice(y_clean);
    c_b3b.push(l_top);

    let mut c_b3a: Vec<u16> = Vec::with_capacity(n - 3);
    c_b3a.push(l_top);
    c_b3a.push(r_reg[0]);
    c_b3a.extend_from_slice(y_clean);
    let mut acc_b3a: Vec<u16> = c_b3a.clone();
    acc_b3a.push(l_rev_hi[0]);

    let mut c_b2: Vec<u16> = Vec::with_capacity(n - 2);
    c_b2.push(l_top);
    c_b2.push(r_reg[0]);
    c_b2.push(l_lo[1]);
    c_b2.extend_from_slice(y_clean);
    let mut acc_b2: Vec<u16> = c_b2.clone();
    acc_b2.push(l_rev_hi[0]);

    let mut c_b1: Vec<u16> = Vec::with_capacity(n - 1);
    c_b1.push(l_top);
    c_b1.push(r_reg[0]);
    c_b1.push(hi_copy);
    c_b1.push(l_lo[0]);
    c_b1.extend_from_slice(y_clean);
    let mut acc_b1: Vec<u16> = c_b1.clone();
    acc_b1.push(l_rev_hi[0]);

    // Split B1 (`r_reg[1] == 1`, freeing `hi_copy = 0`) from B2/B3a/B3b (`hi_copy == 1`, `r_reg[1] == 0`):
    b.cx(r_reg[1], hi_copy);

    // ---- S4 Forward B3b -> B3a -> B2 -> B1 (ZERO Hmr(sign); parks sign_walk1 in l_top!) ----
    // 4.1 B3b (m_fin >= 4: hi_copy == 1 && !r_reg[2] && !r_reg[3]):
    {
        b.x(r_reg[2]);
        b.x(r_reg[3]);
        let en = [hi_copy, r_reg[2], r_reg[3]];
        horner_masked_ge4_0clean_ctrl(&mut b, &en, &c_b3b, r_reg[1], &l_rev_hi[0..n - 4], &r_rev_hi[0..n - 3], &prime, &all_wires);
        negate_mod_0clean(&mut b, &[hi_copy, r_reg[2], r_reg[3], sign], &c_b3b, &r_rev_hi[0..n - 3], &all_wires);
        // Compute sign_W2 into r_reg[1] (clean 0 on B3b):
        let pool = disjoint_pool(&all_wires, &[&c_b3b, &r_rev_hi[1..n - 3], &[hi_copy, r_reg[2], r_reg[3], r_reg[1]]]);
        b.mcx_dirty(&[hi_copy, r_reg[2], r_reg[3], c_b3b[n - 4]], r_reg[1], &pool);
        b.x(c_b3b[n - 4]);
        b.ttk_gt(&[hi_copy, r_reg[2], r_reg[3], c_b3b[n - 4]], &c_b3b[0..n - 4], &r_rev_hi[1..n - 3], r_reg[1], &pool);
        b.x(c_b3b[n - 4]);
        negate_mod_0clean(&mut b, &[hi_copy, r_reg[2], r_reg[3], r_reg[1]], &c_b3b, &r_rev_hi[0..n - 3], &all_wires);
        // Now c_b3b[n - 4] (= l_top) === 0 clean! Use l_top as mask_bit for masked swap c_b3b[0..n-4] <-> l_rev_hi[0..n-4]:
        for j in 0..(n - 4) {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..n - 3], &[hi_copy, r_reg[2], r_reg[3], l_top]]);
            b.mcx_dirty(&en, l_top, &p_z);
            b.zero_test(&en, &r_rev_hi[j + 1..n - 3], l_top, &p_z);
            mcswap(&mut b, &[hi_copy, l_top], c_b3b[j], l_rev_hi[j], &all_wires);
            b.zero_test(&en, &r_rev_hi[j + 1..n - 3], l_top, &p_z);
            b.mcx_dirty(&en, l_top, &p_z);
        }
        mcswap(&mut b, &en, sign, r_reg[1], &all_wires); // sign = sign_W2, r_reg[1] = sign_walk1
        mcswap(&mut b, &en, r_reg[1], l_top, &all_wires); // l_top = sign_walk1, r_reg[1] = 0!
        b.x(r_reg[3]);
        b.x(r_reg[2]);
        b.hmr(r_reg[0], m_u_b3b); // r_reg[0] === 0 on RegA + B1 + B2 + B3a, u_pos[0] (or 0 if r'==1) on B3b!
    }
    mark("S4_B3b_Fwd", &mut b.rows, &mut prev_len);

    // 4.2 B3a (m_fin == 3: hi_copy == 1 && !r_reg[2] && r_reg[3]; note g can be 3..7 so l_lo[2] is NOT constant!):
    {
        b.x(r_reg[2]);
        let en = [hi_copy, r_reg[2], r_reg[3]];
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b3a, &l_rev_hi[1..n - 3], l_rev_hi[0], &r_rev_hi[0..n - 3], &prime, &all_wires);
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], r_reg[3], sign], &acc_b3a, &r_rev_hi[0..n - 3], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b3a, &r_rev_hi[1..n - 3], &[hi_copy, r_reg[2], r_reg[3], r_reg[1]]]);
        b.mcx_dirty(&[hi_copy, r_reg[2], r_reg[3], acc_b3a[n - 3]], r_reg[1], &pool);
        b.x(acc_b3a[n - 3]);
        b.ttk_gt(&[hi_copy, r_reg[2], r_reg[3], acc_b3a[n - 3], acc_b3a[n - 4]], &acc_b3a[0..n - 4], &r_rev_hi[1..n - 3], r_reg[1], &pool);
        b.x(acc_b3a[n - 3]);
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], r_reg[3], r_reg[1]], &acc_b3a, &r_rev_hi[0..n - 3], &all_wires);
        for j in 0..(n - 3) {
            mcswap(&mut b, &en, c_b3a[j], l_rev_hi[j], &all_wires);
        }
        mcswap(&mut b, &en, sign, r_reg[1], &all_wires);
        mcswap(&mut b, &en, r_reg[1], l_top, &all_wires);
        b.x(r_reg[2]);
        b.hmr(r_reg[0], m_u_b3a);
    }
    mark("S4_B3a_Fwd", &mut b.rows, &mut prev_len);

    // 4.3 B2 (m_fin == 2: hi_copy == 1 && r_reg[2] == 1):
    {
        let en = [hi_copy, r_reg[2]];
        let p_l1 = disjoint_pool(&all_wires, &[&[hi_copy, r_reg[2], l_lo[1]]]);
        b.mcx_dirty(&en, l_lo[1], &p_l1); // l_lo[1]: 1 -> 0 clean!
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b2, &l_rev_hi[1..n - 2], l_rev_hi[0], &r_rev_hi[0..n - 2], &prime, &all_wires);
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], sign], &acc_b2, &r_rev_hi[0..n - 2], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b2, &r_rev_hi[1..n - 2], &[hi_copy, r_reg[2], r_reg[1]]]);
        b.mcx_dirty(&[hi_copy, r_reg[2], acc_b2[n - 2]], r_reg[1], &pool);
        b.x(acc_b2[n - 2]);
        b.ttk_gt(&[hi_copy, r_reg[2], acc_b2[n - 2], acc_b2[n - 3]], &acc_b2[0..n - 3], &r_rev_hi[1..n - 2], r_reg[1], &pool);
        b.x(acc_b2[n - 2]);
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], r_reg[1]], &acc_b2, &r_rev_hi[0..n - 2], &all_wires);
        for j in 0..(n - 2) {
            mcswap(&mut b, &en, c_b2[j], l_rev_hi[j], &all_wires);
        }
        mcswap(&mut b, &en, sign, r_reg[1], &all_wires);
        mcswap(&mut b, &en, r_reg[1], l_top, &all_wires);
        b.hmr(r_reg[0], m_u_b2[0]); // u_pos[1] on B2!
        mcswap(&mut b, &en, l_lo[1], r_reg[0], &all_wires); // move u_pos[2] -> r_reg[0], l_lo[1] -> 0
        b.mcx_dirty(&en, l_lo[1], &p_l1); // restore l_lo[1] = 1!
        b.hmr(r_reg[0], m_u_b2[1]); // u_pos[2] on B2!
    }
    mark("S4_B2_Fwd", &mut b.rows, &mut prev_len);

    // 4.4 B1 (m_fin == 1: r_reg[1] == 1; hi_copy === 0, r_reg[0] === 0 on ALL cases!):
    {
        let en = r_reg[1];
        b.cx(en, l_lo[0]); // l_lo[0]: 1 -> 0 clean!
        horner_consume_lsb_top1_ctrl(&mut b, &[en], &c_b1, &l_rev_hi[1..n - 1], l_rev_hi[0], &r_rev_hi[0..n - 1], &prime, &all_wires);
        negate_mod_0clean_top1(&mut b, &[en, sign], &acc_b1, &r_rev_hi[0..n - 1], &all_wires);
        // Free l_rev_hi[1] (= u_pos[1]) via r_reg[0] (clean 0 on RegA + B2 + B3a + B3b!):
        b.cswap(en, r_reg[0], l_rev_hi[1]);
        b.hmr(r_reg[0], m_u_b1[0]);
        b.cswap(en, r_reg[0], l_rev_hi[1]); // l_rev_hi[1] === 0 clean on B1!
        let pool = disjoint_pool(&all_wires, &[&acc_b1, &r_rev_hi[1..n - 1], &[en, l_rev_hi[1]]]);
        b.ccx(en, acc_b1[n - 1], l_rev_hi[1]);
        b.x(acc_b1[n - 1]);
        b.ttk_gt(&[en, acc_b1[n - 1], acc_b1[n - 2]], &acc_b1[0..n - 2], &r_rev_hi[1..n - 1], l_rev_hi[1], &pool);
        b.x(acc_b1[n - 1]);
        negate_mod_0clean_top1(&mut b, &[en, l_rev_hi[1]], &acc_b1, &r_rev_hi[0..n - 1], &all_wires);
        b.cswap(en, sign, l_rev_hi[1]); // sign = sign_W2, l_rev_hi[1] = sign_walk1
        for j in 0..(n - 1) {
            b.cswap(en, c_b1[j], l_rev_hi[j]);
        }
        b.cswap(en, r_reg[0], l_top); // l_top = sign_walk1, r_reg[0] = 0!
        b.cswap(en, hi_copy, r_reg[0]); // u_pos[2] -> r_reg[0], hi_copy = 0!
        b.hmr(r_reg[0], m_u_b1[1]);
        b.cswap(en, l_lo[0], r_reg[0]); // u_pos[3] -> r_reg[0], l_lo[0] = 0!
        b.cx(en, l_lo[0]); // restore l_lo[0] = 1!
        b.hmr(r_reg[0], m_u_b1[2]);
    }
    b.cx(r_reg[1], hi_copy); // restore hi_copy === r[n - 1] on ALL inputs!
    mark("S4_B1_Fwd", &mut b.rows, &mut prev_len);

    // ---- S4 Unconditional 0-cache Walk #2 -> ctrl(hi_copy) S5.1 + Z(k, m_bit0) + rev(S5.1) -> rev(Walk #2) ----
    let emit_walk2 = |b: &mut Builder, rev: bool| {
        let loan = disjoint_pool(&all_wires, &[&l_lo, &r_reg, &[sign, l_top, hi_copy]]);
        let cfg = crate::point_add::ymask::relay::Relay2n1Cfg {
            n,
            l: l_lo.iter().map(|&q| q as i32).collect(),
            r: r_reg.iter().map(|&q| q as i32).collect(),
            loan: loan.iter().map(|&q| q as i32).collect(),
            sign: Some(sign as i32),
            back: true,
            all_gcd: true,
            no_prelude: true,
        };
        let emit_fn = |b: &mut Builder| {
            crate::point_add::ymask::relay::emit_2n1_canonical(&cfg, &[], |kind, a, bc, t| match kind {
                0 => b.x(t),
                1 => b.cx(bc, t),
                2 => b.ccx(a, bc, t),
                _ => unreachable!(),
            })
            .expect("S4 Walk2");
        };
        if rev { b.reverse(emit_fn); } else { emit_fn(b); }
    };
    emit_walk2(&mut b, false);
    mark("S4_Walk2_Fwd", &mut b.rows, &mut prev_len);

    // S5.1 (k_pos -> k) + Z(hi_copy & k[0..n], m_bit0[0..n]) + rev(S5.1):
    {
        b.x(r_reg[n]); // r_reg[n] = aux0_hi === 0 clean on ALL inputs!
        let all_no_hi = all_wires_without(&all_wires, &[hi_copy, d0_ctrl]);
        let aux0_hi = r_reg[n];
        let k_n = &r_reg[0..n];
        let mut sub = Builder::new();
        sub.spare = false;
        sub.opt627 = true;
        let toggle_2x_eq_n = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[&l_lo, reg, &[tgt], en]);
            for i in 0..n - 1 { b.cx(l_lo[i + 1], reg[i]); }
            let mut z = Vec::with_capacity(n + 1);
            z.push(l_lo[0]);
            z.extend_from_slice(reg);
            b.zero_test(en, &z, tgt, &pool);
            for i in 0..n - 1 { b.cx(l_lo[i + 1], reg[i]); }
        };
        let pool = disjoint_pool(&all_no_hi, &[&l_lo, k_n, &[aux0_hi, sign]]);
        sub.cx(sign, aux0_hi);
        sub.zero_test(&[sign], k_n, aux0_hi, &pool);
        toggle_2x_eq_n(&mut sub, &[sign], k_n, aux0_hi);
        for &q in k_n { sub.cx(aux0_hi, q); }
        sub.ttk_ctrl_add(&[aux0_hi], &l_lo, k_n, None, &pool);
        sub.inc_dirty(&[aux0_hi], k_n, None, &pool);
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);

        emit_controlled(&mut b, hi_copy, d0_ctrl, &sub.rows);
        if !omit_mbit0_mutant {
            for j in 0..n {
                b.cz_via_dirty(hi_copy, k_n[j], m_bit0 + j as u16, d0_ctrl);
            }
        }
        let rev_sub: Vec<Row> = sub.rows.iter().rev().copied().collect();
        emit_controlled(&mut b, hi_copy, d0_ctrl, &rev_sub);
        b.x(r_reg[n]);
    }
    mark("S4_S51_Z", &mut b.rows, &mut prev_len);

    emit_walk2(&mut b, true);
    mark("S4_Walk2_Rev", &mut b.rows, &mut prev_len);

    // ---- S4 Reverse B1 -> B2 -> B3a -> B3b (uncompute W_1_u, recover Hmr'd u_pos bits, repay m_u!) ----
    b.cx(r_reg[1], hi_copy); // hi_copy = 0 on B1!

    // 4.4' rev(B1):
    {
        let en = r_reg[1];
        b.cx(en, l_lo[0]);
        b.cswap(en, r_reg[0], l_top);
        for j in 0..(n - 1) {
            b.cswap(en, c_b1[j], l_rev_hi[j]);
        }
        b.cswap(en, sign, l_rev_hi[1]);
        negate_mod_0clean_top1(&mut b, &[en, l_rev_hi[1]], &acc_b1, &r_rev_hi[0..n - 1], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b1, &r_rev_hi[1..n - 1], &[en, l_rev_hi[1]]]);
        b.x(acc_b1[n - 1]);
        b.ttk_gt(&[en, acc_b1[n - 1], acc_b1[n - 2]], &acc_b1[0..n - 2], &r_rev_hi[1..n - 1], l_rev_hi[1], &pool);
        b.x(acc_b1[n - 1]);
        b.ccx(en, acc_b1[n - 1], l_rev_hi[1]);
        negate_mod_0clean_top1(&mut b, &[en, sign], &acc_b1, &r_rev_hi[0..n - 1], &all_wires);
        uncompute_lsb_odd_slices_top1(&mut b, &[en], &c_b1, &l_rev_hi[1..n - 1], l_rev_hi[0], &r_rev_hi[0..n - 1], 3, &prime, &all_wires);
        if !omit_mu_mutant {
            b.cz_via_dirty(en, l_rev_hi[1], m_u_b1[0], d0_ctrl);
            b.cz_via_dirty(en, l_rev_hi[2], m_u_b1[1], d0_ctrl);
            b.cz_via_dirty(en, l_rev_hi[3], m_u_b1[2], d0_ctrl);
        }
        b.cx(en, l_lo[0]);
    }
    mark("S4_B1_Rev", &mut b.rows, &mut prev_len);

    // 4.3' rev(B2):
    {
        let en = [hi_copy, r_reg[2]];
        let p_l1 = disjoint_pool(&all_wires, &[&[hi_copy, r_reg[2], l_lo[1]]]);
        b.mcx_dirty(&en, l_lo[1], &p_l1);
        mcswap(&mut b, &en, r_reg[1], l_top, &all_wires);
        mcswap(&mut b, &en, sign, r_reg[1], &all_wires);
        for j in 0..(n - 2) {
            mcswap(&mut b, &en, c_b2[j], l_rev_hi[j], &all_wires);
        }
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], r_reg[1]], &acc_b2, &r_rev_hi[0..n - 2], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b2, &r_rev_hi[1..n - 2], &[hi_copy, r_reg[2], r_reg[1]]]);
        b.x(acc_b2[n - 2]);
        b.ttk_gt(&[hi_copy, r_reg[2], acc_b2[n - 2], acc_b2[n - 3]], &acc_b2[0..n - 3], &r_rev_hi[1..n - 2], r_reg[1], &pool);
        b.x(acc_b2[n - 2]);
        b.mcx_dirty(&[hi_copy, r_reg[2], acc_b2[n - 2]], r_reg[1], &pool);
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], sign], &acc_b2, &r_rev_hi[0..n - 2], &all_wires);
        uncompute_lsb_odd_slices_top1(&mut b, &en, &c_b2, &l_rev_hi[1..n - 2], l_rev_hi[0], &r_rev_hi[0..n - 2], 2, &prime, &all_wires);
        if !omit_mu_mutant {
            b.ccx(hi_copy, r_reg[2], r_reg[0]); // r_reg[0] is clean 0!
            b.cz_via_dirty(r_reg[0], l_rev_hi[1], m_u_b2[0], d0_ctrl);
            b.cz_via_dirty(r_reg[0], l_rev_hi[2], m_u_b2[1], d0_ctrl);
            b.ccx(hi_copy, r_reg[2], r_reg[0]);
        }
        b.mcx_dirty(&en, l_lo[1], &p_l1);
    }
    mark("S4_B2_Rev", &mut b.rows, &mut prev_len);

    // 4.2' rev(B3a):
    {
        b.x(r_reg[2]);
        let en = [hi_copy, r_reg[2], r_reg[3]];
        mcswap(&mut b, &en, r_reg[1], l_top, &all_wires);
        mcswap(&mut b, &en, sign, r_reg[1], &all_wires);
        for j in 0..(n - 3) {
            mcswap(&mut b, &en, c_b3a[j], l_rev_hi[j], &all_wires);
        }
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], r_reg[3], r_reg[1]], &acc_b3a, &r_rev_hi[0..n - 3], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b3a, &r_rev_hi[1..n - 3], &[hi_copy, r_reg[2], r_reg[3], r_reg[1]]]);
        b.x(acc_b3a[n - 3]);
        b.ttk_gt(&[hi_copy, r_reg[2], r_reg[3], acc_b3a[n - 3], acc_b3a[n - 4]], &acc_b3a[0..n - 4], &r_rev_hi[1..n - 3], r_reg[1], &pool);
        b.x(acc_b3a[n - 3]);
        b.mcx_dirty(&[hi_copy, r_reg[2], r_reg[3], acc_b3a[n - 3]], r_reg[1], &pool);
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], r_reg[3], sign], &acc_b3a, &r_rev_hi[0..n - 3], &all_wires);
        uncompute_lsb_odd_slices_top1(&mut b, &en, &c_b3a, &l_rev_hi[1..n - 3], l_rev_hi[0], &r_rev_hi[0..n - 3], 1, &prime, &all_wires);
        if !omit_mu_mutant {
            let p_r0 = disjoint_pool(&all_wires, &[&[hi_copy, r_reg[2], r_reg[3], r_reg[0]]]);
            b.mcx_dirty(&en, r_reg[0], &p_r0);
            b.cz_via_dirty(r_reg[0], l_rev_hi[1], m_u_b3a, d0_ctrl);
            b.mcx_dirty(&en, r_reg[0], &p_r0);
        }
        b.x(r_reg[2]);
    }
    mark("S4_B3a_Rev", &mut b.rows, &mut prev_len);

    // 4.1' rev(B3b):
    {
        b.x(r_reg[2]);
        b.x(r_reg[3]);
        let en = [hi_copy, r_reg[2], r_reg[3]];
        mcswap(&mut b, &en, r_reg[1], l_top, &all_wires);
        mcswap(&mut b, &en, sign, r_reg[1], &all_wires);
        for j in 0..(n - 4) {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..n - 3], &[hi_copy, r_reg[2], r_reg[3], l_top]]);
            b.mcx_dirty(&en, l_top, &p_z);
            b.zero_test(&en, &r_rev_hi[j + 1..n - 3], l_top, &p_z);
            mcswap(&mut b, &[hi_copy, l_top], c_b3b[j], l_rev_hi[j], &all_wires);
            b.zero_test(&en, &r_rev_hi[j + 1..n - 3], l_top, &p_z);
            b.mcx_dirty(&en, l_top, &p_z);
        }
        negate_mod_0clean(&mut b, &[hi_copy, r_reg[2], r_reg[3], r_reg[1]], &c_b3b, &r_rev_hi[0..n - 3], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&c_b3b, &r_rev_hi[1..n - 3], &[hi_copy, r_reg[2], r_reg[3], r_reg[1]]]);
        b.x(c_b3b[n - 4]);
        b.ttk_gt(&[hi_copy, r_reg[2], r_reg[3], c_b3b[n - 4]], &c_b3b[0..n - 4], &r_rev_hi[1..n - 3], r_reg[1], &pool);
        b.x(c_b3b[n - 4]);
        b.mcx_dirty(&[hi_copy, r_reg[2], r_reg[3], c_b3b[n - 4]], r_reg[1], &pool);
        negate_mod_0clean(&mut b, &[hi_copy, r_reg[2], r_reg[3], sign], &c_b3b, &r_rev_hi[0..n - 3], &all_wires);
        // On even r' (!r_rev_hi[0], guaranteed r' >= 2): gcd(u_pos, r') = 1 => u_pos[0] === 1!
        {
            let p_ev = disjoint_pool(&all_wires, &[&[hi_copy, r_reg[2], r_reg[3], r_rev_hi[0], l_rev_hi[0]]]);
            b.x(r_rev_hi[0]);
            b.mcx_dirty(&[hi_copy, r_reg[2], r_reg[3], r_rev_hi[0]], l_rev_hi[0], &p_ev);
            b.x(r_rev_hi[0]);
        }
        b.reverse(|b| {
            horner_masked_ge4_0clean_ctrl(b, &en, &c_b3b, r_reg[1], &l_rev_hi[0..n - 4], &r_rev_hi[0..n - 3], &prime, &all_wires);
        });
        // Set r_reg[1] ^= en & (r' >= 2): then (hi_copy & r_reg[1]) === [B3b && r' >= 2] (strictly 0 on B1 since hi_copy == 0!)
        let p_ge2 = disjoint_pool(&all_wires, &[&r_rev_hi[1..n - 3], &[hi_copy, r_reg[2], r_reg[3], r_reg[1]]]);
        b.mcx_dirty(&en, r_reg[1], &p_ge2);
        b.zero_test(&en, &r_rev_hi[1..n - 3], r_reg[1], &p_ge2);
        // On odd r' >= 3 (hi_copy == 1 && r_reg[1] == 1 && r_rev_hi[0] == 1):
        // rev(horner_masked_ge4) left c_b3b = 2^{-256} * (-P * u_pos[0]) mod r' = (-1 + 2^{-256} * C) * u_pos[0] mod r'!
        {
            let p_z = disjoint_pool(&all_wires, &[&c_b3b, &[hi_copy, r_reg[1], r_rev_hi[0], l_rev_hi[0]]]);
            b.mcx_dirty(&[hi_copy, r_reg[1], r_rev_hi[0]], l_rev_hi[0], &p_z);
            b.zero_test(&[hi_copy, r_reg[1], r_rev_hi[0]], &c_b3b, l_rev_hi[0], &p_z);
            // Zero c_b3b = -1 + 2^{-256}*C -> add 1 -> 2^{-256}*C -> 256 forward doublings subtracting C -> 0!
            let cc_odd = [hi_copy, r_reg[1], r_rev_hi[0], l_rev_hi[0]];
            let r_sub = &r_rev_hi[0..n - 3];
            let add_1_odd = |b: &mut Builder| {
                b.reverse(|b| double_mod_odd_only_0clean(b, &cc_odd, &c_b3b, r_sub, None, false, &all_wires));
                double_mod_odd_only_0clean(b, &cc_odd, &c_b3b, r_sub, None, true, &all_wires);
            };
            let sub_1_odd = |b: &mut Builder| {
                b.reverse(|b| add_1_odd(b));
            };
            add_1_odd(&mut b);
            for j in (0..256usize).rev() {
                double_mod_odd_only_0clean(&mut b, &cc_odd, &c_b3b, r_sub, None, false, &all_wires);
                if matches!(j, 32 | 10 | 4 | 0) {
                    sub_1_odd(&mut b);
                } else if j == 6 {
                    add_1_odd(&mut b);
                }
            }
        }
        if !omit_mu_mutant {
            // c_b3b[0] = r_reg[0] is now 0 clean on ALL inputs!
            b.ccx(hi_copy, r_reg[1], r_reg[0]);
            b.cz_via_dirty(r_reg[0], l_rev_hi[0], m_u_b3b, d0_ctrl);
            b.ccx(hi_copy, r_reg[1], r_reg[0]);
        }
        b.zero_test(&en, &r_rev_hi[1..n - 3], r_reg[1], &p_ge2);
        b.mcx_dirty(&en, r_reg[1], &p_ge2);
        b.x(r_reg[3]);
        b.x(r_reg[2]);
    }
    mark("S4_B3b_Rev", &mut b.rows, &mut prev_len);

    b.cx(r_reg[1], hi_copy);
    emit_walk1(&mut b, true);
    mark("S4_Walk1_Rev", &mut b.rows, &mut prev_len);

    b.cx(l_lo[n - 1], hi_copy);
    b.reverse(|b| {
        let mut y_tmp = y_cur.clone();
        let mut r_tmp = k_cur.clone();
        let _ = divide_reduced_622_r16(b, &l_lo, &mut y_tmp, &mut r_tmp);
    });
    // Align (y_cur, k_cur) back to (y_in, clean)!
    let mut cur_yk = Vec::with_capacity(256 + n);
    cur_yk.extend_from_slice(&y_cur);
    cur_yk.extend_from_slice(&k_cur);
    let mut tgt_yk = Vec::with_capacity(256 + n);
    tgt_yk.extend_from_slice(y_in);
    tgt_yk.extend_from_slice(clean);
    emit_perm_swaps(&mut b, &cur_yk, &tgt_yk);
    mark("S4_P0a_RevAlign", &mut b.rows, &mut prev_len);

    (b, sc)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{cuts, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn p_secp() -> U256 {
        U256::from_str_radix(
            "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
            16,
        )
        .unwrap()
    }

    fn mul_mod_p(a: U256, b: U256) -> U256 {
        let p = p_secp();
        let prod = a.widening_mul::<256, 4, 512, 8>(b);
        let p512 = alloy_primitives::Uint::<512, 8>::from_limbs([
            p.as_limbs()[0],
            p.as_limbs()[1],
            p.as_limbs()[2],
            p.as_limbs()[3],
            0,
            0,
            0,
            0,
        ]);
        let rem = prod % p512;
        U256::from_limbs([
            rem.as_limbs()[0],
            rem.as_limbs()[1],
            rem.as_limbs()[2],
            rem.as_limbs()[3],
        ])
    }

    fn inv_mod_p(a: U256) -> U256 {
        let exp = p_secp() - U256::from(2u64);
        let mut base = a % p_secp();
        let mut acc = U256::from(1u64);
        for bit in 0..256 {
            if exp.bit(bit) {
                acc = mul_mod_p(acc, base);
            }
            base = mul_mod_p(base, base);
        }
        acc
    }

    fn canonical_622_wires_n(n: usize) -> (Vec<u16>, Vec<u16>, Vec<u16>, Vec<u16>) {
        let pass_len = 622 - 256 - 2 * n;
        let r: Vec<u16> = (0..n as u16).collect();
        let clean: Vec<u16> = (n as u16..(2 * n) as u16).collect();
        let y: Vec<u16> = ((2 * n) as u16..(2 * n + 256) as u16).collect();
        let pass: Vec<u16> = ((2 * n + 256) as u16..622u16).collect();
        assert_eq!(pass.len(), pass_len);
        (r, y, clean, pass)
    }

    #[test]
    fn test_mul_622_unit_step123_rega() {
        let (r_w, y_w, clean_w, pass_w) = canonical_622_wires_n(129);
        let bit0 = 60_000u16;
        let (b, sc, y_cur, k_cur) = emit_mul_622_step123(&r_w, &y_w, &clean_w, &pass_w, bit0, false, false, false);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty");
        for (name, ops, ccx) in &sc.stages {
            eprintln!("[M] MUL622_STEP123 {name:18}: ops={ops:10} ccx={ccx:9}");
        }
        eprintln!(
            "[M] MUL622_STEP123 TOTAL: max_q={max_q} raw_ops={} raw_ccx={}",
            cs.ops, cs.ccx
        );
        assert!(max_q <= 621, "max_q={max_q} > 621!");

        // Simulate 64 lanes: 0..32 Regime A (r < 2^128), 32..64 Regime B (r >= 2^128, r_lo >= 2)!
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << 128;
        let r_mask = (U256::from(1u64) << 129) - U256::from(1u64);
        let mut h = Shake256::default();
        h.update(b"mul-622-step123-v1");
        let mut xof = h.finalize_xof();
        let mut h_sim = Shake256::default();
        h_sim.update(b"mul-622-step123-v1-sim");
        let mut xof_sim = h_sim.finalize_xof();

        let mut sim = Simulator::new(622, 65536, &mut xof_sim);
        let mut st = SimExecState::new();
        let mut exp_r = [U256::ZERO; 64];
        let mut exp_y = [U256::ZERO; 64];
        let mut exp_k = [U256::ZERO; 64];
        let mut init_pass = vec![0u64; pass_w.len()];

        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let (rv, yv, y_out, kv) = loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                if lane < 32 {
                    rv &= top_bit - U256::from(1u64);
                } else {
                    rv |= top_bit;
                }
                let yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                if lane == 32 { rv = top_bit + U256::from(2u64); } // r_lo = 2 even corner!
                if lane == 33 { rv = top_bit + U256::from(3u64); } // r_lo = 3 odd corner!
                if lane == 34 { rv = top_bit + U256::from(4u64); } // r_lo = 4 even corner!
                if lane == 35 { rv = r_mask; } // r_lo = 2^128 - 1!
                if lane == 36 { rv = r_mask - U256::from(1u64); } // r_lo = 2^128 - 2 even!
                if rv < U256::from(32u64) { continue; }
                if lane >= 32 && (rv - top_bit) < U256::from(2u64) { continue; }
                let y_out = mul_mod_p(yv, rv);
                // k = floor((Y_in * r) / P)
                let prod = yv.widening_mul::<256, 4, 512, 8>(rv);
                let p512 = alloy_primitives::Uint::<512, 8>::from_limbs([
                    p.as_limbs()[0], p.as_limbs()[1], p.as_limbs()[2], p.as_limbs()[3], 0, 0, 0, 0,
                ]);
                let q512 = prod / p512;
                let kv = U256::from_limbs([q512.as_limbs()[0], q512.as_limbs()[1], q512.as_limbs()[2], q512.as_limbs()[3]]);
                if y_out < kv * c_secp { continue; }
                break (rv, yv, y_out, kv);
            };
            exp_r[lane] = rv;
            exp_y[lane] = y_out;
            exp_k[lane] = kv;
            for j in 0..129 { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
            for j in 0..256 { if yv.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
        }
        for (i, &pw) in pass_w.iter().enumerate() {
            let mut b8 = [0u8; 8];
            xof.read(&mut b8);
            let m = u64::from_le_bytes(b8);
            init_pass[i] = m;
            sim.qubits[pw as usize] = m;
        }
        let mut op_buf = Vec::with_capacity(65536);
        let mut cursor = 0usize;
        for &(sname, slen, _) in &sc.stages {
            let slice = &b.rows[cursor..cursor + slen];
            cursor += slen;
            for chunk in slice.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            let mut r_bad_a = 0usize;
            let mut r_bad_b = 0usize;
            for lane in 0..64 {
                let mut got_r = U256::ZERO;
                for j in 0..129 { if (sim.qubits[r_w[j] as usize] >> lane) & 1 != 0 { got_r.set_bit(j, true); } }
                if got_r != exp_r[lane] {
                    if lane < 32 { r_bad_a += 1; } else { r_bad_b += 1; }
                }
            }
            if r_bad_a > 0 || r_bad_b > 0 {
                eprintln!("  [STAGE {sname:18}] r_bad_a={r_bad_a} r_bad_b={r_bad_b}");
            }
        }

        let (mut vb_a, mut vb_b, mut rb, mut ph_a, mut ph_b) = (0, 0, 0, 0, 0);
        for lane in 0..64 {
            let mut got_r = U256::ZERO;
            let mut got_y = U256::ZERO;
            for j in 0..129 { if (sim.qubits[r_w[j] as usize] >> lane) & 1 != 0 { got_r.set_bit(j, true); } }
            for j in 0..256 { if (sim.qubits[y_cur[j] as usize] >> lane) & 1 != 0 { got_y.set_bit(j, true); } }
            if got_r != exp_r[lane] { rb += 1; }
            if got_y != exp_y[lane] {
                if lane < 32 { vb_a += 1; } else { vb_b += 1; }
                eprintln!("  [VAL FAIL] lane={lane} r={:#x} r_ok={}", exp_r[lane], got_r == exp_r[lane]);
            }
            let got_ph = ((sim.phase >> lane) & 1) as u64;
            if lane < 32 {
                if got_ph != 0 { ph_a += 1; }
            } else {
                // Expected phase on Regime B = <k, m_bit0[0..129]> mod 2!
                let mut exp_ph = 0u64;
                for j in 0..129 {
                    if exp_k[lane].bit(j) {
                        exp_ph ^= (sim.bits[(bit0 + j as u16) as usize] >> lane) & 1;
                    }
                }
                if got_ph != exp_ph {
                    ph_b += 1;
                    eprintln!("  [REG_B PH FAIL] lane={lane} got={got_ph} exp={exp_ph}");
                }
            }
        }
        let anc = k_cur.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
        let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
        eprintln!(
            "[M] MUL622_STEP123 64/64: vb_a={vb_a}/32 vb_b={vb_b}/32 rb={rb} anc={anc} pass={pd} ph_a={ph_a}/32 ph_b_mismatch={ph_b}/32"
        );
        assert_eq!((vb_a, vb_b, rb, anc, pd, ph_a, ph_b), (0, 0, 0, 0, 0, 0, 0));
    }

    #[test]
    fn test_mul_622_unit_lsb_roundtrip() {
        let prime = PrimeSpec::secp256k1();
        let all_wires: Vec<u16> = (0..622u16).collect();
        for (k_hmr, n) in [(3usize, 129usize), (2usize, 128usize), (1usize, 127usize)] {
            let en = 0u16;
            let m_lo: Vec<u16> = (1..n as u16).collect(); // n - 1
            let u_lsb = n as u16;
            let u_hi: Vec<u16> = ((n + 1) as u16..(2 * n - 1) as u16).collect(); // n - 2
            let c: Vec<u16> = ((2 * n - 1) as u16..(3 * n - 2) as u16).collect(); // n - 1
            let m_u: Vec<u16> = (60_000..60_000 + k_hmr as u16).collect();
            let d0 = 621u16;

            let mut b = Builder::new();
            b.spare = false;
            b.opt627 = true;
            let s0 = b.rows.len();
            horner_consume_lsb_top1_ctrl(&mut b, &[en], &c, &u_hi, u_lsb, &m_lo, &prime, &all_wires);
            let fwd_end = b.rows.len();
            let fwd_ops = fwd_end - s0;
            for j in 0..k_hmr {
                let tmp = 610 + j as u16;
                b.cswap(en, u_hi[j], tmp);
                b.hmr(tmp, m_u[j]);
            }
            let s1 = b.rows.len();
            uncompute_lsb_odd_slices_top1(&mut b, &[en], &c, &u_hi, u_lsb, &m_lo, k_hmr, &prime, &all_wires);
            let rev_ops = b.rows.len() - s1;
            for j in 0..k_hmr {
                b.cz_via_dirty(en, u_hi[j], m_u[j], d0);
            }

            // Simulate 64 lanes: 0..8 en=0 (must be strict identity!), 8..64 en=1 with t=0,1,2,3,4,5 corners!
            let mut h = Shake256::default();
            h.update(format!("lsb-rt-k{k_hmr}-n{n}").as_bytes());
            let mut xof = h.finalize_xof();
            let mut h_sim = Shake256::default();
            h_sim.update(format!("lsb-rt-k{k_hmr}-n{n}-sim").as_bytes());
            let mut xof_sim = h_sim.finalize_xof();
            let mut sim = Simulator::new(622, 65536, &mut xof_sim);
            let mut st = SimExecState::new();
            let top_bit = U256::from(1u64) << (n - 1);
            let r_mask = (U256::from(1u64) << n) - U256::from(1u64);

            // Fill dirty spectator wires 3*n-2..610 and 615..622 randomly
            for q in ((3 * n - 2) as u16..610).chain(615..622u16) {
                let mut b8 = [0u8; 8];
                xof.read(&mut b8);
                sim.qubits[q as usize] = u64::from_le_bytes(b8);
            }
            let init_qubits = sim.qubits.clone();
            let mut exp_u = [U256::ZERO; 64];
            let mut exp_r = [U256::ZERO; 64];

            for lane in 0..64usize {
                let mask = 1u64 << lane;
                let en_v = lane >= 8;
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = (U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask) | top_bit;
                // Inject t = 0, 1, 2, 3, 4, 5 corners on lanes 8..38!
                if en_v && lane < 38 {
                    let t_want = (lane - 8) % 6;
                    let low_m = (U256::from(1u64) << t_want) - U256::from(1u64);
                    rv &= !low_m;
                    rv |= U256::from(1u64) << t_want;
                }
                let half = rv >> 1usize;
                let mut uv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % half;
                if !rv.bit(0) {
                    uv |= U256::from(1u64); // gcd(u, r') = 1 => u odd when r' even!
                }
                if uv.is_zero() { uv = U256::from(1u64); }
                exp_r[lane] = rv;
                exp_u[lane] = uv;
                if en_v { sim.qubits[en as usize] |= mask; }
                for j in 0..(n - 1) { if rv.bit(j) { sim.qubits[m_lo[j] as usize] |= mask; } }
                if uv.bit(0) { sim.qubits[u_lsb as usize] |= mask; }
                for j in 0..(n - 2) { if uv.bit(j + 1) { sim.qubits[u_hi[j] as usize] |= mask; } }
            }

            let mut op_buf = Vec::with_capacity(65536);
            for chunk in b.rows[..fwd_end].chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            // Check forward horner_consume_lsb_top1_ctrl output acc == (-P * u) mod r'!
            {
                let p = p_secp();
                let mut fwd_bad = 0usize;
                for lane in 8..64 {
                    let mut got_a = U256::ZERO;
                    for j in 0..(n - 1) { if (sim.qubits[c[j] as usize] >> lane) & 1 != 0 { got_a.set_bit(j, true); } }
                    if (sim.qubits[u_lsb as usize] >> lane) & 1 != 0 { got_a.set_bit(n - 1, true); }
                    let p_mod_r = p % exp_r[lane];
                    let neg_p = if p_mod_r.is_zero() { U256::ZERO } else { exp_r[lane] - p_mod_r };
                    let prod = neg_p.widening_mul::<256, 4, 512, 8>(exp_u[lane]);
                    let r512 = alloy_primitives::Uint::<512, 8>::from_limbs([
                        exp_r[lane].as_limbs()[0], exp_r[lane].as_limbs()[1], exp_r[lane].as_limbs()[2], exp_r[lane].as_limbs()[3], 0, 0, 0, 0
                    ]);
                    let rem = prod % r512;
                    let exp_a = U256::from_limbs([rem.as_limbs()[0], rem.as_limbs()[1], rem.as_limbs()[2], rem.as_limbs()[3]]);
                    if got_a != exp_a {
                        if fwd_bad < 6 {
                            eprintln!("  [FWD FAIL k={k_hmr}] lane={lane} t={} got_lo={:#x} exp_lo={:#x}", exp_r[lane].trailing_zeros(), got_a & U256::from(0xffu64), exp_a & U256::from(0xffu64));
                        }
                        fwd_bad += 1;
                    }
                }
                eprintln!("  [FWD CHK k={k_hmr}] fwd_bad={fwd_bad}/56");
            }
            for chunk in b.rows[fwd_end..].chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            let (mut ub, mut rb, mut cb, mut sb) = (0, 0, 0, 0);
            for lane in 0..64 {
                let mut got_r = top_bit;
                for j in 0..(n - 1) { if (sim.qubits[m_lo[j] as usize] >> lane) & 1 != 0 { got_r.set_bit(j, true); } }
                let mut got_u = U256::ZERO;
                if (sim.qubits[u_lsb as usize] >> lane) & 1 != 0 { got_u.set_bit(0, true); }
                for j in 0..(n - 2) { if (sim.qubits[u_hi[j] as usize] >> lane) & 1 != 0 { got_u.set_bit(j + 1, true); } }
                if got_r != exp_r[lane] { rb += 1; }
                if got_u != exp_u[lane] {
                    if ub < 8 { eprintln!("  [FAIL k_hmr={k_hmr}] lane={lane} t={} got_u={:#x} exp_u={:#x}", exp_r[lane].trailing_zeros(), got_u & U256::from(0xffu64), exp_u[lane] & U256::from(0xffu64)); }
                    ub += 1;
                }
                if c.iter().any(|&q| (sim.qubits[q as usize] >> lane) & 1 != 0) { cb += 1; }
            }
            for q in ((3 * n - 2) as u16..610).chain(615..622u16) {
                if sim.qubits[q as usize] != init_qubits[q as usize] { sb += 1; }
            }
            let ph = sim.phase.count_ones() as usize;
            eprintln!(
                "[M] LSB_ROUNDTRIP k_hmr={k_hmr} n={n}: fwd_ops={fwd_ops} rev_ops={rev_ops} u_bad={ub}/64 r_bad={rb} c_dirty={cb} spec_dirty={sb} ph_err={ph}"
            );
            assert_eq!((ub, rb, cb, sb, ph), (0, 0, 0, 0, 0), "LSB roundtrip FAILED for k_hmr={k_hmr}!");
        }
    }

    #[test]
    fn test_mul_622_all_n_cert() {
        for n in [127usize, 128usize, 129usize] {
        let (r_w, y_w, clean_w, pass_w) = canonical_622_wires_n(n);
        let bit0 = 60_000u16;
        let (b, sc) = emit_mul_622_n(&r_w, &y_w, &clean_w, &pass_w, bit0);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty");
        if n == 129 {
            for (name, ops, ccx) in &sc.stages {
                eprintln!("[M] MUL622_N{n} {name:18}: ops={ops:10} ccx={ccx:9}");
            }
        }
        eprintln!(
            "[M] MUL622_N{n} RAW TOTAL: max_q={max_q} raw_ops={} raw_ccx={}",
            cs.ops, cs.ccx
        );
        assert!(max_q <= 621, "n={n} max_q={max_q} > 621!");
        cuts::assert_no_cl0_clobber(
            cuts::PieceId::Patch(6),
            &b.rows,
            cuts::PROTECTED_CL0_CROSS_SCAN_RANGE,
        );

        let run_post622 = || {
        let mut post_ops_cnt = 0usize;
        let mut post_ccx_cnt = 0usize;
        let mut post_max_q = 0u16;
        {
            use crate::circuit::OperationType;
            use crate::point_add::cuts_628_wire::AlgebraSink;
            use crate::point_add::post_pass::{set_pp_ops_clean, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
            use crate::point_add::row_a_post::almond_post::OpFoldSink;
            set_pp_ops_clean(true);
            let mut prefix: Vec<Row> = Vec::with_capacity(512);
            for i in 0..256u16 { prefix.push([2, 0, i, NONE]); }
            for i in 0..256u16 { prefix.push([2, 1, 256 + i, NONE]); }
            {
                let mut fold = OpFoldSink::new(|op: &crate::circuit::Op| {
                    post_ops_cnt += 1;
                    if matches!(op.kind, OperationType::CCX | OperationType::CCZ) {
                        post_ccx_cnt += 1;
                    }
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
                let mut alg = AlgebraSink::new(622, |rows: &[Row]| tail.push_slice(rows));
                let mut sp_cfg = StreamPostConfig::default();
                sp_cfg.max_width = 622;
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
        }
        let final_post_ops = post_ops_cnt.saturating_sub(514);
        eprintln!(
            "[M] MUL622_N{n} POST622  : max_q={post_max_q} post_ops={final_post_ops} post_ccx={post_ccx_cnt}"
        );
        assert!(post_max_q <= 621, "n={n} post max_q={post_max_q} > 621!");
        };

        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << (n - 1);
        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
        let mut h = Shake256::default();
        h.update(format!("mul-622-n{n}-cert64-v1").as_bytes());
        let mut xof = h.finalize_xof();

        let mut vec_r = [U256::ZERO; 64];
        let mut vec_y_in = [U256::ZERO; 64];
        let mut vec_y_out = [U256::ZERO; 64];
        let mut init_pass = vec![0u64; pass_w.len()];
        for i in 0..pass_w.len() {
            let mut b8 = [0u8; 8];
            xof.read(&mut b8);
            init_pass[i] = u64::from_le_bytes(b8);
        }

        for lane in 0..64usize {
            let (rv, yv, y_out) = loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                if lane < 24 {
                    rv &= top_bit - U256::from(1u64);
                } else {
                    rv |= top_bit;
                }
                let mut yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                if lane >= 36 && lane < 48 {
                    let g_want: u64 = match lane {
                        36 => 2, 37 => 3, 38 => 2, 39 => 3,
                        40 => 4, 41 => 5, 42 => 6, 43 => 7,
                        44 => 8, 45 => 17, _ => 1,
                    };
                    if lane == 46 {
                        rv &= !U256::from(1u64);
                        let g = rv >> 1usize;
                        let q_mul: U256 = (U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) | U256::from(1u64)) & ((U256::from(1u64) << (n - 2)) - U256::from(1u64));
                        let y_out_want = g * q_mul;
                        if y_out_want >= p { continue; }
                        yv = mul_mod_p(y_out_want, inv_mod_p(rv));
                    } else if lane == 47 {
                        let q_mul: U256 = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) & ((U256::from(1u64) << (n - 3)) - U256::from(1u64));
                        if q_mul.is_zero() { continue; }
                        let y_out_want = rv * q_mul;
                        if y_out_want >= p { continue; }
                        yv = mul_mod_p(y_out_want, inv_mod_p(rv));
                    } else if g_want > 1 {
                        let g_u = U256::from(g_want);
                        rv = (rv / g_u) * g_u;
                        if rv < top_bit { rv += g_u; }
                        // Force t = 0, 1, 2 on B3a lanes 40..43 (g = 4, 5, 6, 7)!
                        if lane == 40 { rv |= g_u; } // ensure r' odd or even
                        let q_mul = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % (p / g_u);
                        let y_out_want = g_u * q_mul;
                        if y_out_want >= p { continue; }
                        yv = mul_mod_p(y_out_want, inv_mod_p(rv));
                    }
                }
                if rv < U256::from(32u64) { continue; }
                if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                let y_out = mul_mod_p(yv, rv);
                let prod = yv.widening_mul::<256, 4, 512, 8>(rv);
                let p512 = alloy_primitives::Uint::<512, 8>::from_limbs([
                    p.as_limbs()[0], p.as_limbs()[1], p.as_limbs()[2], p.as_limbs()[3], 0, 0, 0, 0,
                ]);
                let q512 = prod / p512;
                let kv = U256::from_limbs([q512.as_limbs()[0], q512.as_limbs()[1], q512.as_limbs()[2], q512.as_limbs()[3]]);
                if y_out < kv * c_secp { continue; }
                break (rv, yv, y_out);
            };
            vec_r[lane] = rv;
            vec_y_in[lane] = yv;
            vec_y_out[lane] = y_out;
        }

        let eval_rows = |tag: &str, rows: &[Row], seed: &[u8]| -> (usize, usize, usize, usize, usize) {
            let mut hs = Shake256::default();
            hs.update(seed);
            let mut xof_sim = hs.finalize_xof();
            let mut sim = Simulator::new(622, 65536, &mut xof_sim);
            let mut st = SimExecState::new();
            for lane in 0..64 {
                let mask = 1u64 << lane;
                for j in 0..n { if vec_r[lane].bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
                for j in 0..256 { if vec_y_in[lane].bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
            }
            for (i, &pw) in pass_w.iter().enumerate() { sim.qubits[pw as usize] = init_pass[i]; }
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            let (mut vb, mut rb) = (0, 0);
            for lane in 0..64 {
                let mut got_r = U256::ZERO;
                let mut got_y = U256::ZERO;
                for j in 0..n { if (sim.qubits[r_w[j] as usize] >> lane) & 1 != 0 { got_r.set_bit(j, true); } }
                for j in 0..256 { if (sim.qubits[y_w[j] as usize] >> lane) & 1 != 0 { got_y.set_bit(j, true); } }
                if got_r != vec_r[lane] { rb += 1; }
                let ph_bit = (sim.phase >> lane) & 1 != 0;
                if got_y != vec_y_out[lane] || got_r != vec_r[lane] || ph_bit {
                    if tag == "CLEAN_RAW" {
                        let mut a = vec_r[lane];
                        let mut bv = vec_y_out[lane] % a;
                        while !bv.is_zero() { let t = a % bv; a = bv; bv = t; }
                        let rp = vec_r[lane] / a;
                        let k_fin = 256 - rp.leading_zeros() as usize;
                        let m_fin = n + 1 - k_fin;
                        eprintln!(
                            "  [N{n} {tag} LANE={lane:2}] regB={} g={a} m_fin={m_fin} ctz_rp={} y_ok={} r_ok={} ph={}",
                            lane >= 24, rp.trailing_zeros(), got_y == vec_y_out[lane], got_r == vec_r[lane], ph_bit as u8
                        );
                    }
                    if got_y != vec_y_out[lane] { vb += 1; }
                }
            }
            let anc = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
            let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
            let ph = sim.phase.count_ones() as usize;
            eprintln!("[M] MUL622_N{n} {tag:14}: val_bad={vb}/64 r_bad={rb} anc={anc} pass={pd} ph_bad={ph}/64");
            (vb, rb, anc, pd, ph)
        };

        assert_eq!(eval_rows("CLEAN_RAW", &b.rows, format!("mul622-n{n}-raw").as_bytes()), (0, 0, 0, 0, 0));
        run_post622();

        let (bp_rega, _) = emit_mul_622_impl(&r_w, &y_w, &clean_w, &pass_w, bit0, true, false, false, false, false);
        let (_, _, _, _, ph_rega) = eval_rows("POISON_REGA", &bp_rega.rows, format!("mul622-n{n}-p-rega").as_bytes());
        assert!(ph_rega > 0, "n={n} RegA phase poison not caught!");

        let (bp_mb0, _) = emit_mul_622_impl(&r_w, &y_w, &clean_w, &pass_w, bit0, false, false, false, true, false);
        let (_, _, _, _, ph_mb0) = eval_rows("POISON_MBIT0", &bp_mb0.rows, format!("mul622-n{n}-p-mb0").as_bytes());
        assert!(ph_mb0 > 0, "n={n} RegB m_bit0 phase poison not caught!");

        let (bp_mu, _) = emit_mul_622_impl(&r_w, &y_w, &clean_w, &pass_w, bit0, false, false, false, false, true);
        let (_, _, _, _, ph_mu) = eval_rows("POISON_MU", &bp_mu.rows, format!("mul622-n{n}-p-mu").as_bytes());
        assert!(ph_mu > 0, "n={n} RegB m_u phase poison not caught!");

        let mut rows_valp = b.rows.clone();
        rows_valp.push([6, y_w[0], NONE, NONE]);
        let (vb_p, _, _, _, _) = eval_rows("POISON_VAL", &rows_valp, format!("mul622-n{n}-p-val").as_bytes());
        assert_eq!(vb_p, 64, "n={n} Value poison not caught!");
        }
    }

    #[test]
    fn test_mul_622_all_n_4096_shots() {
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        for n in [127usize, 128usize, 129usize] {
            let (r_w, y_w, clean_w, pass_w) = canonical_622_wires_n(n);
            let bit0 = 60_000u16;
            let (b, _) = emit_mul_622_n(&r_w, &y_w, &clean_w, &pass_w, bit0);
            let cs = cuts::piece_stats(&b.rows);
            let max_q = cs.max_q.expect("non-empty");
            assert!(max_q <= 621);
            let top_bit = U256::from(1u64) << (n - 1);
            let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
            let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0, 0, 0, 0, 0);
            let mut op_buf = Vec::with_capacity(65536);
            for batch in 0..64usize {
                let mut h = Shake256::default();
                h.update(format!("mul622-n{n}-4096-b{batch:03}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut hs = Shake256::default();
                hs.update(format!("mul622-n{n}-4096-sim-b{batch:03}").as_bytes());
                let mut xof_sim = hs.finalize_xof();
                let mut sim = Simulator::new(622, 65536, &mut xof_sim);
                let mut st = SimExecState::new();
                let mut vec_r = [U256::ZERO; 64];
                let mut vec_y_out = [U256::ZERO; 64];
                let mut init_pass = vec![0u64; pass_w.len()];
                for i in 0..pass_w.len() {
                    let mut b8 = [0u8; 8];
                    xof.read(&mut b8);
                    init_pass[i] = u64::from_le_bytes(b8);
                    sim.qubits[pass_w[i] as usize] = init_pass[i];
                }
                for lane in 0..64usize {
                    let mask = 1u64 << lane;
                    let (rv, yv, y_out) = loop {
                        let mut buf = [0u8; 64];
                        xof.read(&mut buf);
                        let rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                        let yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                        if rv < U256::from(32u64) { continue; }
                        if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                        let y_out = mul_mod_p(yv, rv);
                        let prod = yv.widening_mul::<256, 4, 512, 8>(rv);
                        let p512 = alloy_primitives::Uint::<512, 8>::from_limbs([
                            p.as_limbs()[0], p.as_limbs()[1], p.as_limbs()[2], p.as_limbs()[3], 0, 0, 0, 0,
                        ]);
                        let q512 = prod / p512;
                        let kv = U256::from_limbs([q512.as_limbs()[0], q512.as_limbs()[1], q512.as_limbs()[2], q512.as_limbs()[3]]);
                        if y_out < kv * c_secp { continue; }
                        break (rv, yv, y_out);
                    };
                    vec_r[lane] = rv;
                    vec_y_out[lane] = y_out;
                    for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
                    for j in 0..256 { if yv.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
                }
                for chunk in b.rows.chunks(65536) {
                    op_buf.clear();
                    for &row in chunk { op_buf.push(row_to_op(row)); }
                    sim.apply_chunk(&mut st, op_buf.iter());
                }
                for lane in 0..64 {
                    let mut got_r = U256::ZERO;
                    let mut got_y = U256::ZERO;
                    for j in 0..n { if (sim.qubits[r_w[j] as usize] >> lane) & 1 != 0 { got_r.set_bit(j, true); } }
                    for j in 0..256 { if (sim.qubits[y_w[j] as usize] >> lane) & 1 != 0 { got_y.set_bit(j, true); } }
                    if got_r != vec_r[lane] { trb += 1; }
                    if got_y != vec_y_out[lane] { tvb += 1; }
                }
                tanc += clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
                tpd += pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
                tph += sim.phase.count_ones() as usize;
            }
            eprintln!(
                "[M] MUL_P0B_622_N{n} 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} val_bad={tvb}/4096 r_bad={trb} anc_dirty={tanc} pass_dirty={tpd} ph_err={tph}",
                cs.ops, cs.ccx
            );
            assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0), "mul_622_n(n={n}) 4096-shot FAILED!");
        }
    }
}
