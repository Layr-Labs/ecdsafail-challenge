// =========================================================================
// `Q = 620` (`n = 131, C = 127`) Big-4 Core Primitives, S6a/S6b & Full DIV_620
// Included inside `div_p0b_620.rs` so it shares the private helper scope.
// =========================================================================

use super::div_622::{
    adjust_even_0clean_top1_ctrl, double_mod_even_iron_safe,
    emit_phase_gated, horner_0clean_top1_ctrl, horner_consume_msb_top1_ctrl,
    horner_masked_ge4_0clean_ctrl, negate_mod_0clean_top1, pack_reduced_0clean,
    pack_z_exact_dyn_ge11_254_n127, short_naf_0clean_core, short_naf_0clean_top1_core,
    stage3b_lo_n127_cases123, stage3c_lo_n127, three_step_swap_mod_r_1clean,
};
use super::mul_621::{complement_minus1_top1, mcswap};

// =========================================================================
// 4. CONSTANT-TOP ODD `r'` HELPERS (`1`-MSB CONSUME, `> r'/2`, `r' - 1 - x`)
// =========================================================================

/// Exact 5-echo unitary on `rem` (len `w`, odd `r_eff = 1 + 2*r_mid + top_val*2^{1+m}`):
/// maps `u in {0, 1}` (in `rem[0]`, `rem[1..w] == 0`) -> `u * (+2^{-256} * P) mod r_eff`.
fn echo_2neg256_p_1bit_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    let pool_d = disjoint_pool(all_wires, &[rem, r_mid, ctrls]);
    let d = pool_d[0];
    let p_z = &pool_d[1..];
    let mut cc_d = Vec::with_capacity(ctrls.len() + 1);
    cc_d.extend_from_slice(ctrls);
    cc_d.push(d);
    let mut va = VirtualAccConst::new(rem);
    let echo_sub_from_1 = |b: &mut Builder, va: &VirtualAccConst| {
        let toggle_p = |b: &mut Builder| {
            b.mcx_dirty(ctrls, d, p_z);
            b.zero_test(ctrls, &va.cur, d, p_z);
            va.sub1(b, ctrls, r_mid, top_bits, top_val, all_wires);
            b.zero_test(ctrls, &va.cur, d, p_z);
            va.add1(b, ctrls, r_mid, top_bits, top_val, all_wires);
        };
        let inv_1 = |b: &mut Builder| {
            negate_mod_const_r_odd(b, &cc_d, &va.cur, r_mid, top_bits, top_val, all_wires);
            va.add1(b, &cc_d, r_mid, top_bits, top_val, all_wires);
        };
        toggle_p(b);
        inv_1(b);
        toggle_p(b);
        inv_1(b);
    };
    if big4_echo_6mcx_enabled() && rem.len() >= 34 && top_bits >= 1 && top_val >= (1usize << (top_bits - 1)) {
        let mut cc_u = Vec::with_capacity(ctrls.len() + 1);
        cc_u.extend_from_slice(ctrls);
        cc_u.push(rem[0]);
        let bits_c: &[usize] = if big4_echo_6mcx_break() == 1 { &[4, 6, 7, 8, 9] } else { &[4, 6, 7, 8, 9, 32] };
        let mut excl: Vec<u16> = Vec::with_capacity(cc_u.len() + bits_c.len());
        excl.extend_from_slice(&cc_u);
        for &bit in bits_c { excl.push(rem[bit]); }
        let pool_u = disjoint_pool(all_wires, &[&excl]);
        for &bit in bits_c { b.mcx_dirty(&cc_u, rem[bit], &pool_u); }
        for _ in 0..256 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
    } else {
        for _ in 0..4 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
        negate_mod_const_r_odd(b, ctrls, &va.cur, r_mid, top_bits, top_val, all_wires);
        echo_sub_from_1(b, &va);
        for _ in 0..2 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
        echo_sub_from_1(b, &va);
        for _ in 0..4 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
        echo_sub_from_1(b, &va);
        for _ in 0..22 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
        negate_mod_const_r_odd(b, ctrls, &va.cur, r_mid, top_bits, top_val, all_wires);
        echo_sub_from_1(b, &va);
        for _ in 0..224 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
    }
    echo_sub_from_1(b, &va);
    va.finish(b, ctrls, all_wires);
}

/// 1-MSB-consuming Horner on odd `r_eff = 1 + 2*r_mid + top_val*2^{1+m}` (`r_eff >= 2^{125}`):
/// `rem` (len `w`) enters with `rem[0..w-1] == 0`, `rem[w-1] == u_msb`; `u_lo` has len `w - 2`.
/// Computes `rem <- (-P * (u_msb * 2^{w-2} + u_lo)) mod r_eff`!
/// Exact `L`-hlv echo on odd `r_eff > 2^{w-1}` mapping `u in {0,1}` (in `rem[0]`) -> `u * (+2^{-L} * P) mod r_eff`
/// where `L = 256 - (w - 2) = 258 - w` (`126` or `127` hlvs vs `256` old!).
fn echo_2neg_l_p_1bit_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    l_shift: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    debug_assert!(l_shift >= 33 && top_bits >= 1 && top_val >= (1usize << (top_bits - 1)));
    let pool_d = disjoint_pool(all_wires, &[rem, r_mid, ctrls]);
    let d = pool_d[0];
    let p_z = &pool_d[1..];
    let mut cc_d = Vec::with_capacity(ctrls.len() + 1);
    cc_d.extend_from_slice(ctrls);
    cc_d.push(d);
    let mut va = VirtualAccConst::new(rem);
    let echo_sub_from_1 = |b: &mut Builder, va: &VirtualAccConst| {
        let toggle_p = |b: &mut Builder| {
            b.mcx_dirty(ctrls, d, p_z);
            b.zero_test(ctrls, &va.cur, d, p_z);
            va.sub1(b, ctrls, r_mid, top_bits, top_val, all_wires);
            b.zero_test(ctrls, &va.cur, d, p_z);
            va.add1(b, ctrls, r_mid, top_bits, top_val, all_wires);
        };
        let inv_1 = |b: &mut Builder| {
            negate_mod_const_r_odd(b, &cc_d, &va.cur, r_mid, top_bits, top_val, all_wires);
            va.add1(b, &cc_d, r_mid, top_bits, top_val, all_wires);
        };
        toggle_p(b);
        inv_1(b);
        toggle_p(b);
        inv_1(b);
    };
    // 1. Compute u * (+C * 2^{-(l_shift - 1)}) mod r_eff in (l_shift - 1) hlvs:
    if big4_echo_6mcx_enabled() && rem.len() >= 34 {
        let mut cc_u = Vec::with_capacity(ctrls.len() + 1);
        cc_u.extend_from_slice(ctrls);
        cc_u.push(rem[0]);
        let bits_c: &[usize] = if big4_echo_6mcx_break() == 1 { &[4, 6, 7, 8, 9] } else { &[4, 6, 7, 8, 9, 32] };
        let mut excl: Vec<u16> = Vec::with_capacity(cc_u.len() + bits_c.len());
        excl.extend_from_slice(&cc_u);
        for &bit in bits_c { excl.push(rem[bit]); }
        let pool_u = disjoint_pool(all_wires, &[&excl]);
        for &bit in bits_c { b.mcx_dirty(&cc_u, rem[bit], &pool_u); }
        for _ in 0..(l_shift - 1) { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
    } else {
        for _ in 0..4 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
        negate_mod_const_r_odd(b, ctrls, &va.cur, r_mid, top_bits, top_val, all_wires);
        echo_sub_from_1(b, &va);
        for _ in 0..2 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
        echo_sub_from_1(b, &va);
        for _ in 0..4 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
        echo_sub_from_1(b, &va);
        for _ in 0..22 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
        negate_mod_const_r_odd(b, ctrls, &va.cur, r_mid, top_bits, top_val, all_wires);
        echo_sub_from_1(b, &va);
        for _ in 0..(l_shift - 33) { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
    }
    // 2. Self-inverse echo_sub_from_2pow_wm1 on &va.cur: rem -> u * (2^{w-1} - 2*C*2^{-l_shift}) mod r_eff!
    {
        let toggle_p2 = |b: &mut Builder| {
            b.mcx_dirty(ctrls, d, p_z);
            b.zero_test(ctrls, &va.cur, d, p_z);
            b.x(va.cur[w - 1]);
            b.zero_test(ctrls, &va.cur, d, p_z);
            b.x(va.cur[w - 1]);
        };
        let inv_2pow = |b: &mut Builder| {
            negate_mod_const_r_odd(b, &cc_d, &va.cur, r_mid, top_bits, top_val, all_wires);
            add_2pow_wm1_mod_const_r_odd_0clean(b, &cc_d, &va.cur, r_mid, top_bits, top_val, all_wires);
        };
        toggle_p2(b);
        inv_2pow(b);
        toggle_p2(b);
        inv_2pow(b);
    }
    // 3. Final hlv -> u * (2^{w-2} - C * 2^{-l_shift}) = u * (P * 2^{-l_shift}) mod r_eff!
    va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
    va.finish(b, ctrls, all_wires);
}

fn horner_consume_1msb_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    u_lo: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    assert_eq!(w, 1 + r_mid.len() + top_bits);
    assert_eq!(u_lo.len(), w - 2);
    mcswap(b, ctrls, rem[0], rem[w - 1], all_wires);
    if can_fast_horner_620(w, u_lo.len(), top_bits, top_val) && 256 >= u_lo.len() + 33 {
        let l_shift = 256 - u_lo.len();
        echo_2neg_l_p_1bit_const_r_odd(b, ctrls, rem, r_mid, top_bits, top_val, l_shift, all_wires);
        horner_s7_const_r_odd_fast_ex(b, ctrls, rem, u_lo, 0, r_mid, top_bits, top_val, all_wires, false, 0, None);
    } else {
        echo_2neg256_p_1bit_const_r_odd(b, ctrls, rem, r_mid, top_bits, top_val, all_wires);
        horner_s7_const_r_odd_fast_ex(b, ctrls, rem, u_lo, 0, r_mid, top_bits, top_val, all_wires, false, 0, None);
    }
}

/// Exact `tgt ^= all(ctrls) & [rem > (r_eff - 1) / 2]` for odd `r_eff = 1 + 2*r_mid + top_val*2^{1+m}`!
fn gt_const_r_half_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    tgt: u16,
    all_wires: &[u16],
) {
    let w = rem.len();
    let m = r_mid.len();
    assert_eq!(w, 1 + m + top_bits);
    let pool = disjoint_pool(all_wires, &[ctrls, rem, r_mid, &[tgt]]);
    // 1. rem[w - 1] == 1 => rem >= 2^{w-1} > (r_eff - 1)/2:
    let mut c_hi = Vec::with_capacity(ctrls.len() + 1);
    c_hi.extend_from_slice(ctrls);
    c_hi.push(rem[w - 1]);
    b.mcx_dirty(&c_hi, tgt, &pool);

    // 2. rem[w - 1] == 0: compare rem[0..w-1] > r_mid + (top_val << m):
    b.x(rem[w - 1]);
    let x_lo = &rem[0..m];
    if top_bits == 0 {
        b.ttk_gt(&c_hi, x_lo, r_mid, tgt, &pool);
    } else {
        let x_top = &rem[m..m + top_bits];
        if top_val + 1 < (1usize << top_bits) {
            b.mcx_dirty(&c_hi, tgt, &pool);
            b.lt_const(&c_hi, x_top, top_val + 1, tgt, &pool);
        }
        for j in 0..top_bits {
            if (top_val >> j) & 1 == 0 { b.x(x_top[j]); }
        }
        let mut c_eq = Vec::with_capacity(c_hi.len() + top_bits);
        c_eq.extend_from_slice(&c_hi);
        c_eq.extend_from_slice(x_top);
        let pool_eq = disjoint_pool(all_wires, &[&c_eq, x_lo, r_mid, &[tgt]]);
        b.ttk_gt(&c_eq, x_lo, r_mid, tgt, &pool_eq);
        for j in 0..top_bits {
            if (top_val >> j) & 1 == 0 { b.x(x_top[j]); }
        }
    }
    b.x(rem[w - 1]);
}

/// Exact `rem <- (r_eff - 1 - rem)` for `0 <= rem < r_eff`, odd `r_eff = 1 + 2*r_mid + top_val*2^{1+m}`!
fn complement_minus1_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    let pool = disjoint_pool(all_wires, &[ctrls, rem, r_mid]);
    if ctrls.len() == 1 {
        for &q in rem { b.cx(ctrls[0], q); }
    } else {
        let d = pool[0];
        let p_rest = &pool[1..];
        b.mcx_dirty(ctrls, d, p_rest);
        for &q in rem { b.cx(d, q); }
        b.mcx_dirty(ctrls, d, p_rest);
        for &q in rem { b.cx(d, q); }
    }
    ctrl_add_const_r_odd(b, ctrls, rem, r_mid, top_bits, top_val, None, all_wires);
}

/// Exact `t = 1` (`2 || r'`) odd-modulus `R_hi = (-P * u_hi - (P + 1)/2) mod r_odd` on `rem` (len `w_h`),
/// where `r_odd = 1 + 2*r_mid + top_val*2^{1+m}` (`u_pos = 2 * u_hi + 1`).
fn horner_t1_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    u_hi: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    let chunk_w = w - 1;
    if can_fast_horner_620(w, u_hi.len(), top_bits, top_val) && u_hi.len() <= chunk_w && (u_hi.len() + 33) >= chunk_w + 32 {
        horner_s7_const_r_odd_fast_ex(b, ctrls, rem, u_hi, 0, r_mid, top_bits, top_val, all_wires, true, 1, None);
        return;
    }
    horner_s7_const_r_odd_fast(b, ctrls, rem, u_hi, 0, r_mid, top_bits, top_val, all_wires);
    // Add -(P + 1)/2 = -2^{255} + 2^{31} + 2^9 - 2^5 + 2^3 mod r_odd:
    let mut va = VirtualAccConst::new(rem);
    for _ in 0..255 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
    va.sub1(b, ctrls, r_mid, top_bits, top_val, all_wires);
    for j in (0..255usize).rev() {
        va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
        if matches!(j, 31 | 9 | 3) { va.add1(b, ctrls, r_mid, top_bits, top_val, all_wires); }
        else if j == 5 { va.sub1(b, ctrls, r_mid, top_bits, top_val, all_wires); }
    }
    va.finish(b, ctrls, all_wires);
}

// =========================================================================
// 5. EXACT `t >= 2` (`4 | r'`) QUARTER-MODULUS HORNER (`r_4 = r' / 4`, TOP-1)
// =========================================================================

/// Even-`r_4` low-bit fill on `acc_q` (len `w_q`, `r_4 = m_q + 2^{w_q - 1}`, `u_pos = 4*u_hi2 + 2*u_1 + 1`):
/// fills `acc_q[0..t_q]` with `(C * u_hi2 + (C - 1)/4 + u_1 * (C - 1)/2) mod 2^{t_q}`.
fn even_fill_quarter_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    acc_q: &[u16],
    u_hi2: &[u16],
    u_1: u16,
    m_q: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w_q = acc_q.len();
    assert_eq!(m_q.len(), w_q - 1);
    assert_eq!(u_hi2.len(), w_q - 1);
    let pool_u = disjoint_pool(all_wires, &[u_hi2, &[u_1]]);
    mul_c_inplace_mod2m(b, u_hi2, &prime.c_naf, &pool_u);
    // +(C - 1)/4 = +2^30 + 2^8 - 2^4 + 2^2
    b.inc_dirty(&[], &u_hi2[30..], None, &pool_u);
    b.inc_dirty(&[], &u_hi2[8..], None, &pool_u);
    b.dec_dirty(&[], &u_hi2[4..], None, &pool_u);
    b.inc_dirty(&[], &u_hi2[2..], None, &pool_u);
    // +u_1 * (C - 1)/2 = u_1 * (+2^31 + 2^9 - 2^5 + 2^3)
    b.inc_dirty(&[u_1], &u_hi2[31..], None, &pool_u);
    b.inc_dirty(&[u_1], &u_hi2[9..], None, &pool_u);
    b.dec_dirty(&[u_1], &u_hi2[5..], None, &pool_u);
    b.inc_dirty(&[u_1], &u_hi2[3..], None, &pool_u);

    adjust_even_0clean_top1_ctrl(b, ctrls, m_q, acc_q, Some(u_hi2), true, all_wires);

    {
        let pool_cp = disjoint_pool(all_wires, &[acc_q, m_q, u_hi2, ctrls]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..(w_q - 2) {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls);
                cc.push(m_q[i + 1]);
                cc.push(u_hi2[i]);
                b.mcx_dirty(&cc, acc_q[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_q, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_q, None, &pool_cp);
    }

    b.dec_dirty(&[u_1], &u_hi2[3..], None, &pool_u);
    b.inc_dirty(&[u_1], &u_hi2[5..], None, &pool_u);
    b.dec_dirty(&[u_1], &u_hi2[9..], None, &pool_u);
    b.dec_dirty(&[u_1], &u_hi2[31..], None, &pool_u);
    b.dec_dirty(&[], &u_hi2[2..], None, &pool_u);
    b.inc_dirty(&[], &u_hi2[4..], None, &pool_u);
    b.dec_dirty(&[], &u_hi2[8..], None, &pool_u);
    b.dec_dirty(&[], &u_hi2[30..], None, &pool_u);
    b.reverse(|b| mul_c_inplace_mod2m(b, u_hi2, &prime.c_naf, &pool_u));
}

/// Native-controlled `4 | r'` quarter-modulus Horner (`acc_q` len `w_q = k_fin - 2`, `m_q = r'[2..k_fin-1]` len `w_q - 1`,
/// `u_hi2 = u_pos[2..k_fin-1]` len `w_q - 1`, `u_1 = u_pos[1]`, implicit `u_pos[0] === 1`):
/// Computes `acc_q = 2^{-2} * ((-P * u_pos) - (2*u_1 + 1)) mod r_4` (exact for BOTH odd and even `r_4`!).
fn horner_even_quarter_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    acc_q: &[u16],
    u_hi2: &[u16],
    u_1: u16,
    m_q: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w_q = acc_q.len();
    assert!(w_q >= 35 && m_q.len() == w_q - 1 && u_hi2.len() == w_q - 1);
    short_naf_0clean_top1_core(b, ctrls, acc_q, u_hi2, m_q, all_wires);
    let mut cc_u1 = Vec::with_capacity(ctrls.len() + 1);
    cc_u1.extend_from_slice(ctrls);
    cc_u1.push(u_1);
    {
        let mut va = VirtualAcc::new(acc_q);
        for _ in 0..255 { va.hlv_top1(b, ctrls, m_q, None, all_wires); }
        va.sub2t_top1(b, &cc_u1, m_q, all_wires); // -2^255 * u_1
        va.dbl_top1(b, ctrls, m_q, None, all_wires); // j = 254
        va.sub2t_top1(b, ctrls, m_q, all_wires); // -2^254 * 1
        for j in (0..254usize).rev() {
            va.dbl_top1(b, ctrls, m_q, None, all_wires);
            if matches!(j, 31 | 9 | 3) { va.add2t_top1(b, &cc_u1, m_q, all_wires); }
            else if j == 5 { va.sub2t_top1(b, &cc_u1, m_q, all_wires); }
            if matches!(j, 30 | 8 | 2) { va.add2t_top1(b, ctrls, m_q, all_wires); }
            else if j == 4 { va.sub2t_top1(b, ctrls, m_q, all_wires); }
        }
        va.finish(b, ctrls, all_wires);
    }
    even_fill_quarter_top1_ctrl(b, ctrls, acc_q, u_hi2, u_1, m_q, prime, all_wires);
}

/// Exact `tgt ^= all(ctrls) & [2 * acc_q + u_1 >= r_4]` for `r_4 = m_q + 2^{w_q - 1}`!
fn xor_2x_plus_u1_ge_r4_top1(
    b: &mut Builder,
    ctrls: &[u16],
    acc_q: &[u16],
    u_1: u16,
    m_q: &[u16],
    tgt: u16,
    all_wires: &[u16],
) {
    let w_q = acc_q.len();
    assert_eq!(m_q.len(), w_q - 1);
    let pool = disjoint_pool(all_wires, &[ctrls, acc_q, m_q, &[u_1, tgt]]);
    // 2 * acc_q + u_1 >= m_q + 2^{w_q - 1}:
    // - If acc_q[w_q - 1] == 1: 2*acc_q >= 2^{w_q} > r_4 ALWAYS!
    // - If acc_q[w_q - 1] == 0 and acc_q[w_q - 2] == 0: 2*acc_q + u_1 < 2^{w_q - 1} <= r_4 ALWAYS FALSE!
    // - If acc_q[w_q - 1] == 0 and acc_q[w_q - 2] == 1:
    //     2*acc_q + u_1 - 2^{w_q - 1} = [u_1, acc_q[0..w_q - 2]] (len w_q - 1) >= m_q (len w_q - 1)!
    let mut c_hi = Vec::with_capacity(ctrls.len() + 1);
    c_hi.extend_from_slice(ctrls);
    c_hi.push(acc_q[w_q - 1]);
    b.mcx_dirty(&c_hi, tgt, &pool);

    b.x(acc_q[w_q - 1]);
    let mut c_mid = Vec::with_capacity(ctrls.len() + 2);
    c_mid.extend_from_slice(ctrls);
    c_mid.push(acc_q[w_q - 1]);
    c_mid.push(acc_q[w_q - 2]);
    let mut lhs = Vec::with_capacity(w_q - 1);
    lhs.push(u_1);
    lhs.extend_from_slice(&acc_q[0..w_q - 2]);
    // [lhs >= m_q] = ![lhs < m_q]:
    b.mcx_dirty(&c_mid, tgt, &pool);
    b.ttk_lt(&c_mid, &lhs, m_q, tgt, &pool);
    b.x(acc_q[w_q - 1]);
}

// =========================================================================
// 6. STAGE 6a (`S6a_620`) & STAGE 6b RESTORE (`s6b_restore_0to6`)
// =========================================================================

#[derive(Clone, Copy)]
struct S6aBandSpec {
    t_shift: usize,
    hi_zero_bits: usize,
    top_bits: usize,
    top_val: usize,
}

struct S6aReceipt {
    band_bits: Vec<(S6aBandSpec, usize, u16)>, // (band, y_idx in 0..6, m_bit)
    div16_bits: Vec<(usize, u16)>,            // (y_idx in 4..6, m_bit)
    m_y6: u16,
}

fn s6a_band_specs() -> Vec<S6aBandSpec> {
    let mut v = Vec::with_capacity(16);
    let top1 = big4_s6a_top1_enabled();
    v.push(S6aBandSpec { t_shift: 0, hi_zero_bits: 2, top_bits: 0, top_val: 0 });
    if top1 {
        v.push(S6aBandSpec { t_shift: 0, hi_zero_bits: 1, top_bits: 1, top_val: 1 });
        v.push(S6aBandSpec { t_shift: 0, hi_zero_bits: 0, top_bits: 1, top_val: 1 });
    } else {
        for tv in 2..4 { v.push(S6aBandSpec { t_shift: 0, hi_zero_bits: 1, top_bits: 2, top_val: tv }); }
        for tv in 8..16 { v.push(S6aBandSpec { t_shift: 0, hi_zero_bits: 0, top_bits: 4, top_val: tv }); }
    }
    v.push(S6aBandSpec { t_shift: 1, hi_zero_bits: 1, top_bits: 0, top_val: 0 });
    if top1 {
        v.push(S6aBandSpec { t_shift: 1, hi_zero_bits: 0, top_bits: 1, top_val: 1 });
    } else {
        for tv in 2..4 { v.push(S6aBandSpec { t_shift: 1, hi_zero_bits: 0, top_bits: 2, top_val: tv }); }
    }
    v.push(S6aBandSpec { t_shift: 2, hi_zero_bits: 0, top_bits: 0, top_val: 0 });
    v.push(S6aBandSpec { t_shift: 3, hi_zero_bits: 0, top_bits: 0, top_val: 0 });
    v
}

fn toggle_s6a_band(b: &mut Builder, r_w: &[u16], spec: S6aBandSpec, tgt: u16, all_wires: &[u16]) {
    let n = r_w.len();
    let n_eff = n - spec.hi_zero_bits;
    let top_start = n_eff - spec.top_bits;
    for z in 0..spec.t_shift { b.x(r_w[z]); }
    for j in 0..spec.top_bits {
        if (spec.top_val >> j) & 1 == 0 { b.x(r_w[top_start + j]); }
    }
    for j in n_eff..n { b.x(r_w[j]); }
    let mut pred = Vec::with_capacity(spec.t_shift + 1 + spec.top_bits + spec.hi_zero_bits);
    for z in 0..=spec.t_shift { pred.push(r_w[z]); }
    for j in 0..spec.top_bits { pred.push(r_w[top_start + j]); }
    for j in n_eff..n { pred.push(r_w[j]); }
    let pool = disjoint_pool(all_wires, &[&pred, &[tgt]]);
    b.mcx_dirty(&pred, tgt, &pool);
    for j in n_eff..n { b.x(r_w[j]); }
    for j in 0..spec.top_bits {
        if (spec.top_val >> j) & 1 == 0 { b.x(r_w[top_start + j]); }
    }
    for z in 0..spec.t_shift { b.x(r_w[z]); }
}

/// Computes `r3_lo = [k_w[1..126], y[0..6]] <- R_r = (-P * Z_k) mod r` (`131` wires),
/// leaving `k_w[0] = 0`, `k_w[126] = 0`, `y[6] = 0`, `y[7..256] = Z_k[7..256]`, and returning `S6aReceipt`.
fn emit_s6a_620<F: FnMut() -> u16>(
    b: &mut Builder,
    r_w: &[u16],
    y: &[u16],
    k_w: &[u16],
    d0_ctrl: u16,
    mut alloc_bit: F,
    all_wires: &[u16],
) -> S6aReceipt {
    let n = r_w.len();
    assert_eq!(n, 131);
    assert_eq!(k_w.len(), 127);
    assert_eq!(y.len(), 256);
    let g_band = k_w[0];
    let tmp_hmr = k_w[126];
    let k_body = &k_w[1..126]; // 125 wires!
    let mut band_bits = Vec::new();

    for spec in s6a_band_specs() {
        let n_eff = n - spec.hi_zero_bits;
        let top_start = n_eff - spec.top_bits;
        let w_eff = n_eff - spec.t_shift;
        toggle_s6a_band(b, r_w, spec, g_band, all_wires);
        b.cx(g_band, r_w[spec.t_shift]);
        if spec.top_val > 0 {
            for j in 0..spec.top_bits {
                if (spec.top_val >> j) & 1 != 0 {
                    b.cx(g_band, r_w[top_start + j]);
                }
            }
        }
        let r_mid = &r_w[spec.t_shift + 1..top_start];
        let en = [g_band];
        if spec.top_bits == 1 && spec.top_val == 1 {
            // W8.1 Top-1 bands: (t=0,hi=0 -> k=3), (t=0,hi=1 -> k=1), (t=1,hi=0 -> k=1)!
            let k_need = if spec.t_shift == 0 && spec.hi_zero_bits == 0 { 3usize } else { 1usize };
            let mut b_w: Vec<u16> = Vec::with_capacity(4);
            b_w.push(r_w[spec.t_shift]);
            b_w.push(r_w[top_start]);
            for j in n_eff..n { b_w.push(r_w[j]); }
            for z in 0..spec.t_shift { b_w.push(r_w[z]); }
            let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
            rem.extend_from_slice(&y[spec.t_shift..spec.t_shift + k_need]);
            rem.extend_from_slice(&k_w[1..127]);
            rem.extend_from_slice(&b_w);
            assert_eq!(rem.len(), w_eff);
            let y_start = spec.t_shift + k_need;
            horner_consume_k_lsb_top1_odd_256(b, &en, &rem, &y[y_start..256], r_mid, k_need, all_wires);
            if spec.t_shift == 1 {
                let cy0 = [g_band, y[0]];
                let mut va = VirtualAccConst::new(&rem);
                for _ in 0..255 { va.hlv(b, &en, r_mid, 1, 1, None, false, all_wires); }
                va.sub1(b, &cy0, r_mid, 1, 1, all_wires);
                for j in (0..255usize).rev() {
                    va.dbl(b, &en, r_mid, 1, 1, None, false, all_wires);
                    if matches!(j, 31 | 9 | 3) { va.add1(b, &cy0, r_mid, 1, 1, all_wires); }
                    else if j == 5 { va.sub1(b, &cy0, r_mid, 1, 1, all_wires); }
                }
                va.finish(b, &en, all_wires);
            }
            b.cswap(g_band, tmp_hmr, y[y_start]);
            let mb0 = alloc_bit();
            b.hmr(tmp_hmr, mb0);
            band_bits.push((spec, y_start, mb0));
            for (idx, &bw) in b_w.iter().enumerate() {
                let y_idx = y_start + 1 + idx;
                b.cswap(g_band, bw, y[y_idx]);
                let mb = alloc_bit();
                b.cswap(g_band, tmp_hmr, bw);
                b.hmr(tmp_hmr, mb);
                band_bits.push((spec, y_idx, mb));
            }
            for y_idx in (y_start + 1 + b_w.len())..6 {
                let mb = alloc_bit();
                b.cswap(g_band, tmp_hmr, y[y_idx]);
                b.hmr(tmp_hmr, mb);
                band_bits.push((spec, y_idx, mb));
            }
            if big4_s6a_top1_break() != 1 {
                let mut rot_reg = Vec::with_capacity(125 + y_start);
                rot_reg.extend_from_slice(k_body);
                rot_reg.extend_from_slice(&y[0..y_start]);
                let p_rot = disjoint_pool(all_wires, &[&rot_reg, &en]);
                b.rot_left(&en, &rot_reg, y_start, &p_rot);
            }
        } else {
        let mut b_w: Vec<u16> = Vec::with_capacity(w_eff - 126);
        b_w.push(r_w[spec.t_shift]);
        for j in 0..spec.top_bits {
            if 126 + b_w.len() < w_eff { b_w.push(r_w[top_start + j]); }
        }
        for j in n_eff..n {
            if 126 + b_w.len() < w_eff { b_w.push(r_w[j]); }
        }
        for z in 0..spec.t_shift {
            if 126 + b_w.len() < w_eff { b_w.push(r_w[z]); }
        }
        assert_eq!(126 + b_w.len(), w_eff);
        assert!(spec.t_shift + 1 + b_w.len() <= 6);
        let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
        rem.extend_from_slice(&k_w[1..127]);
        rem.extend_from_slice(&b_w);
        let eff_top_bits = if spec.top_val > 0 { spec.top_bits } else { 0 };
        assert_eq!(rem.len(), 1 + r_mid.len() + eff_top_bits);

        horner_s7_const_r_odd_fast(b, &en, &rem, y, spec.t_shift, r_mid, eff_top_bits, spec.top_val, all_wires);

        b.cswap(g_band, tmp_hmr, y[spec.t_shift]);
        let mb0 = alloc_bit();
        b.hmr(tmp_hmr, mb0);
        band_bits.push((spec, spec.t_shift, mb0));
        for (idx, &bw) in b_w.iter().enumerate() {
            let y_idx = spec.t_shift + 1 + idx;
            b.cswap(g_band, bw, y[y_idx]);
            let mb = alloc_bit();
            b.cswap(g_band, tmp_hmr, bw);
            b.hmr(tmp_hmr, mb);
            band_bits.push((spec, y_idx, mb));
        }
        for y_idx in (spec.t_shift + 1 + b_w.len())..6 {
            let mb = alloc_bit();
            b.cswap(g_band, tmp_hmr, y[y_idx]);
            b.hmr(tmp_hmr, mb);
            band_bits.push((spec, y_idx, mb));
        }
        if spec.t_shift > 0 {
            let mut rot_reg = Vec::with_capacity(125 + spec.t_shift);
            rot_reg.extend_from_slice(k_body);
            rot_reg.extend_from_slice(&y[0..spec.t_shift]);
            let p_rot = disjoint_pool(all_wires, &[&rot_reg, &en]);
            b.rot_left(&en, &rot_reg, spec.t_shift, &p_rot);
        }
        }

        // Restore flipped r_w bits and untoggle g_band:
        if spec.top_val > 0 {
            for j in 0..spec.top_bits {
                if (spec.top_val >> j) & 1 != 0 {
                    b.cx(g_band, r_w[top_start + j]);
                }
            }
        }
        b.cx(g_band, r_w[spec.t_shift]);
        toggle_s6a_band(b, r_w, spec, g_band, all_wires);
    }

    // 16 | r (`r_w[0..4] == 0000`) band:
    let mut div16_bits = Vec::new();
    {
        let p_g = disjoint_pool(all_wires, &[&r_w[0..4], &[g_band]]);
        b.zero_test(&[], &r_w[0..4], g_band, &p_g);
        let r_16 = &r_w[4..n]; // 127 wires
        let mut rem: Vec<u16> = Vec::with_capacity(127);
        rem.extend_from_slice(k_body);
        rem.push(r_w[0]);
        rem.push(r_w[1]);
        let all_no_g = all_wires_without(all_wires, &[g_band, d0_ctrl]);
        let mut sub = Builder::new();
        sub.opt627 = true;
        let w_lo = r_16.len() - 1;
        let y_m = &y[4..4 + w_lo];
        let xor_lo = |s: &mut Builder, src: &[u16], dst: &[u16]| {
            let pool_cp = disjoint_pool(&all_no_g, &[r_16, src, dst]);
            let pass = |s: &mut Builder| {
                for i in 0..w_lo { s.ccx(r_16[i + 1], src[i], dst[i]); }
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
            for &q in z.iter().rev().chain(y.iter().rev()) { va.dbl(&mut sub, &[], r_16, Some(q), &all_no_g); }
            sub.reverse(|s| extend_c_624(s, y, z, None, &all_no_g));
            for j in 0..4usize { va.hlv(&mut sub, &[], r_16, None, &all_no_g); let _ = j; }
            va.finish(&mut sub, &[], &all_no_g);
        }
        // Subtract y[0..4] * 2^{-4} on odd part of r_16 (Wait: y[0..4] * ((C-1)>>4 + 2^0)?):
        // Actually `hlv(..., Some(y[j]))` for j in 0..4 does `(a - y[j])/2` ONLY on odd r_16!
        // For general r_16, `(-P * Z_k) mod 2^{4+tz16}` has low bits `(C * y_hi + y[0..4] * (C-1)/16) mod 2^{tz16}`,
        // and on odd part we subtract `y[0..4] * 2^{-4}` using `sub2t` inside the 4 halvings!
        // Re-check: `short_naf` gives `2^{tz16} * ((-P * Z_k) mod r_16_odd)` in `rem`, so dividing by `2^4` after subtracting `y[0..4] * 2^{tz16}`:
        // Replace the 4 plain halvings above with exact `y[j]` subtraction via `sub2t`:
        sub.rows.clear();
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
            for &q in z.iter().rev().chain(y.iter().rev()) { va.dbl(&mut sub, &[], r_16, Some(q), &all_no_g); }
            sub.reverse(|s| extend_c_624(s, y, z, None, &all_no_g));
            for j in 0..4usize {
                va.sub2t(&mut sub, &[y[j]], r_16, &all_no_g);
                va.hlv(&mut sub, &[], r_16, None, &all_no_g);
            }
            va.finish(&mut sub, &[], &all_no_g);
        }
        let pool_y = disjoint_pool(&all_no_g, &[y_m]);
        mul_c_inplace_mod2m(&mut sub, y_m, &prime_secp_c_naf(), &pool_y);
        add_ylo_c4(&mut sub, y_m, false);
        adjust_even_0clean_ctrl(&mut sub, &[], r_16, &rem, Some(y_m), true, &all_no_g);
        xor_lo(&mut sub, y_m, &rem);
        add_ylo_c4(&mut sub, y_m, true);
        sub.reverse(|s| mul_c_inplace_mod2m(s, y_m, &prime_secp_c_naf(), &pool_y));
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(b, g_band, d0_ctrl, &sub.rows);

        for (idx, &bw) in [r_w[0], r_w[1]].iter().enumerate() {
            let y_idx = 4 + idx;
            b.cswap(g_band, bw, y[y_idx]);
            let mb = alloc_bit();
            b.cswap(g_band, tmp_hmr, bw);
            b.hmr(tmp_hmr, mb);
            div16_bits.push((y_idx, mb));
        }
        let mut rot_reg = Vec::with_capacity(129);
        rot_reg.extend_from_slice(k_body);
        rot_reg.extend_from_slice(&y[0..4]);
        let p_rot = disjoint_pool(all_wires, &[&rot_reg, &[g_band]]);
        b.rot_left(&[g_band], &rot_reg, 4, &p_rot);
        b.zero_test(&[], &r_w[0..4], g_band, &p_g);
    }

    let m_y6 = alloc_bit();
    b.hmr(y[6], m_y6);

    S6aReceipt { band_bits, div16_bits, m_y6 }
}

/// Exact `k`-bit (`1 <= k <= 4`) odd-`r` echo `|v> -> |v * (+2^{-256} * P) mod r>` on `acc` (`r >= 2^{124}` odd, `r[0]` in `ctrls`!).
fn echo_2neg256_p_vk_odd_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    r: &[u16],
    k_bits: usize,
    all_wires: &[u16],
) {
    assert!((1..=4).contains(&k_bits));
    let n_vals = (1usize << k_bits) - 1; // 1, 3, 7, or 15
    let pool_d = disjoint_pool(all_wires, &[acc, r, ctrls]);
    assert!(pool_d.len() >= n_vals + 8);
    let dv_wires = &pool_d[..n_vals];
    let p_z = &pool_d[n_vals..];

    let add_1 = |b: &mut Builder, cc: &[u16], cur: &[u16]| {
        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, cc, cur, r, None, false, all_wires));
        super::div_622::double_mod_odd_only_0clean_norot(b, cc, cur, r, None, true, all_wires);
    };

    // Step 0: Record v in 1..=n_vals into dirty dv_wires[v - 1] while acc[k_bits..] == 0:
    for v in 1..=n_vals {
        for j in 0..k_bits {
            if (v >> j) & 1 == 0 { b.x(acc[j]); }
        }
        let mut cc = Vec::with_capacity(ctrls.len() + k_bits);
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(&acc[0..k_bits]);
        b.mcx_dirty(&cc, dv_wires[v - 1], p_z);
        for j in 0..k_bits {
            if (v >> j) & 1 == 0 { b.x(acc[j]); }
        }
    }

    // Step 1: Map v -> v * C = v * (2^32 + 977) in-place on acc[0..38] (since v <= 15, v*977 < 2^14 << 2^32!):
    {
        let p_c = disjoint_pool(all_wires, &[&acc[0..38], ctrls]);
        for j in 0..k_bits {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(acc[j]);
            b.mcx_dirty(&cc, acc[32 + j], &p_c);
        }
        // Now acc[32..32+k_bits] holds v, acc[0..k_bits] holds v! Add 976 * v = (16 + 64 + 128 + 256 + 512) * v into acc[0..16]:
        // Notice 977 = 1 + 16 + 64 + 128 + 256 + 512, and acc[0..k_bits] ALREADY has 1*v!
        for &sh in &[4usize, 6, 7, 8, 9] {
            ctrl_asym_add_0clean(b, ctrls, &acc[32..32 + k_bits], &acc[0..16], sh, None, all_wires);
        }
    }

    // Step 2: Divide by 2^256 -> acc = +2^{-256} * (v * C) mod r:
    let mut va = VirtualAcc::new(acc);
    for _ in 0..256 { va.hlv_odd(b, ctrls, r, None, false, all_wires); }

    // Step 3: For each v in 1..=n_vals, apply jv(dv) -> check_av -> jv(ctrls) -> check_av -> jv(ctrls) -> jv(dv):
    // Note: order v != 1 first (e.g. descending n_vals..=1) so v=1 runs last (exact bijection on disjoint A_v, B_v!).
    let c_const = 0x1_0000_03d1u64;
    for v in (1..=n_vals).rev() {
        let dv = dv_wires[v - 1];
        let mut cc_dv = Vec::with_capacity(ctrls.len() + 1);
        cc_dv.extend_from_slice(ctrls);
        cc_dv.push(dv);
        let vc = (v as u64) * c_const;
        let check_av = |b: &mut Builder, va: &mut VirtualAcc| {
            for _ in 0..256 { va.dbl_odd(b, ctrls, r, None, false, all_wires); }
            for j in 0..38usize { if (vc >> j) & 1 != 0 { b.x(va.cur[j]); } }
            b.zero_test(ctrls, &va.cur, dv, p_z);
            for j in 0..38usize { if (vc >> j) & 1 != 0 { b.x(va.cur[j]); } }
            for _ in 0..256 { va.hlv_odd(b, ctrls, r, None, false, all_wires); }
        };
        let jv = |b: &mut Builder, cc: &[u16], cur: &[u16]| {
            negate_mod_0clean(b, cc, cur, r, all_wires);
            for _ in 0..v { add_1(b, cc, cur); }
        };
        jv(b, &cc_dv, &va.cur);
        check_av(b, &mut va);
        jv(b, ctrls, &va.cur);
        check_av(b, &mut va);
        jv(b, ctrls, &va.cur);
        jv(b, &cc_dv, &va.cur);
    }
    va.finish(b, ctrls, all_wires);
}

/// Exact `horner_0clean` for general `r` (`acc` len `w`, `y` len `256`, `r` len `w`, `en = ctrls`):
/// computes `acc <- (-P * y) mod r` starting from `acc == 0`!
fn horner_0clean_general_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    y: &[u16],
    r: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w = acc.len();
    assert_eq!(r.len(), w);
    assert_eq!(y.len(), 256);
    short_naf_0clean_core(b, ctrls, acc, y, r, all_wires);
    let w_lo = w - 1;
    let y_lo = &y[..w_lo];
    let pool_y = disjoint_pool(all_wires, &[y_lo]);
    mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y);
    adjust_even_0clean_ctrl(b, ctrls, r, acc, Some(y_lo), true, all_wires);
    {
        let pool_cp = disjoint_pool(all_wires, &[acc, r, y_lo, ctrls]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..w_lo {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls);
                cc.push(r[i + 1]);
                cc.push(y_lo[i]);
                b.mcx_dirty(&cc, acc[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], r, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], r, None, &pool_cp);
    }
    b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y));
}

/// Exact `s6b_restore_0to6` for `Q = 620` (`n = 131, C = 127`):
/// Maps `(r_w[131], r3_lo=[k_w[1..126], y[0..6]] = R_r, k_w[0]=0, k_w[126]=0, y[6]=0, y[7..256]=Z_k[7..256])`
/// -> `(r_w[131], k_w[0..127]=0^{127}, y[0..256]=Z_k)` + repays ALL `S6a` phase bits (`s6a_rec`)!
fn emit_s6b_restore_0to6(
    b: &mut Builder,
    r_w: &[u16],
    k_w: &[u16],
    y: &[u16],
    s6a_rec: &S6aReceipt,
    d0_ctrl: u16,
    omit_s6a_phase_mutant: bool,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = r_w.len();
    assert_eq!(n, 131);
    assert_eq!(k_w.len(), 127);
    assert_eq!(y.len(), 256);
    let mut r3_lo: Vec<u16> = Vec::with_capacity(131);
    r3_lo.extend_from_slice(&k_w[1..126]);
    r3_lo.extend_from_slice(&y[0..6]);

    // Helper: shared multi-t `step_fwd` / `step_rev` on `acc` (len `w`) mod `r` (len `w`) for `s in 1..s_lim` (`t in 0..k_bits`)!
    let run_shared_pingpong = |b: &mut Builder,
                               ctrls: &[u16],
                               acc: &[u16],
                               r: &[u16],
                               k_bits: usize,
                               z_dst: &[u16], // len k_bits, receives bits of u_miss!
                               all: &[u16]| {
        let s_max = (1usize << k_bits) - 1;
        let s_shared_end = if k_bits >= 2 { (1usize << (k_bits - 1)) + 1 } else { 1 };
        let add_unit_slices = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_add: bool| {
            let max_t = k_bits.min(7);
            for t in 0..max_t {
                let lim = 1usize << (k_bits - t);
                if s_cur >= lim { continue; }
                for z in 0..t { b.x(r[z]); }
                let mut cc = Vec::with_capacity(ctrls.len() + t + 1);
                cc.extend_from_slice(ctrls);
                for z in 0..=t { cc.push(r[z]); }
                if is_add {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r[t..], None, false, all));
                    super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r[t..], None, true, all);
                } else {
                    b.reverse(|b| {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r[t..], None, false, all));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r[t..], None, true, all);
                    });
                }
                for z in 0..t { b.x(r[z]); }
            }
        };
        let step_fwd_shared = |b: &mut Builder, s_cur: usize| {
            let mut va = VirtualAcc::new(acc);
            add_unit_slices(b, &va.cur, s_cur, true);
            for j in (0..256usize).rev() {
                va.dbl(b, ctrls, r, None, all);
                if matches!(j, 32 | 10 | 4 | 0) { add_unit_slices(b, &va.cur, s_cur, false); }
                else if j == 6 { add_unit_slices(b, &va.cur, s_cur, true); }
            }
            va.finish(b, ctrls, all);
        };
        let step_rev_shared = |b: &mut Builder, s_cur: usize| {
            let mut va = VirtualAcc::new(acc);
            for j in 0..256usize {
                if matches!(j, 0 | 4 | 10 | 32) { add_unit_slices(b, &va.cur, s_cur, false); }
                else if j == 6 { add_unit_slices(b, &va.cur, s_cur, true); }
                va.hlv(b, ctrls, r, None, all);
            }
            add_unit_slices(b, &va.cur, s_cur, true);
            va.finish(b, ctrls, all);
        };
        let step_fwd_odd = |b: &mut Builder| {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(r[0]);
            let mut va = VirtualAcc::new(acc);
            va.add1_odd(b, &cc, r, all);
            for j in (0..256usize).rev() {
                va.dbl_odd(b, &cc, r, None, false, all);
                if matches!(j, 32 | 10 | 4 | 0) { va.sub1_odd(b, &cc, r, all); }
                else if j == 6 { va.add1_odd(b, &cc, r, all); }
            }
            va.finish(b, &cc, all);
        };
        let step_rev_odd = |b: &mut Builder| {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(r[0]);
            let mut va = VirtualAcc::new(acc);
            for j in 0..256usize {
                if matches!(j, 0 | 4 | 10 | 32) { va.sub1_odd(b, &cc, r, all); }
                else if j == 6 { va.add1_odd(b, &cc, r, all); }
                va.hlv_odd(b, &cc, r, None, false, all);
            }
            va.add1_odd(b, &cc, r, all);
            va.finish(b, &cc, all);
        };
        let pool_z = disjoint_pool(all, &[acc, &r[..k_bits], z_dst, ctrls]);
        for s in 1..=s_max {
            let odd_s = (s & 1) == 1;
            if s <= s_shared_end {
                if odd_s { step_fwd_shared(b, s); } else { step_rev_shared(b, s); }
            } else {
                if odd_s { step_fwd_odd(b); } else { step_rev_odd(b); }
            }
            for t in 0..k_bits {
                let n_unk = k_bits - t;
                let max_t = (1usize << n_unk) - 1;
                if s > max_t { continue; }
                for z in 0..t { b.x(r[z]); }
                let mut cc = Vec::with_capacity(ctrls.len() + t + 1);
                cc.extend_from_slice(ctrls);
                for z in 0..=t { cc.push(r[z]); }
                for bit in 0..n_unk {
                    if (s >> bit) & 1 != 0 {
                        b.zero_test(&cc, acc, z_dst[t + bit], &pool_z);
                    }
                }
                for z in 0..t { b.x(r[z]); }
            }
        }
        // Now acc holds ((s_max_t - u_miss) * P * 2^t) (Wait: for odd s_max, scale is P; for t >= 1, last shared s was s_shared_end which is ODD!):
        // Actually every t in 0..k_bits stopped at an ODD s (s_max = 2^k - 1 is ODD for t=0, and for t >= 1, lim - 1 = 2^{k-t} - 1 is ODD <= s_shared_end)!
        // Zero `acc` by subtracting `(s_end_t - u_miss) * P * 2^t` via 1 sweep of `256 + k_bits` halvings!
        let mut va_z = VirtualAcc::new(acc);
        let apply_bit_m = |b: &mut Builder, cur_a: &[u16], b_idx: usize, is_add: bool| {
            for t in 0..(k_bits - b_idx) {
                for z in 0..t { b.x(r[z]); }
                let zb = z_dst[t + b_idx];
                b.x(zb);
                let mut cc = Vec::with_capacity(ctrls.len() + t + 2);
                cc.extend_from_slice(ctrls);
                for z in 0..=t { cc.push(r[z]); }
                cc.push(zb);
                if is_add {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r[t..], None, false, all));
                    super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r[t..], None, true, all);
                } else {
                    b.reverse(|b| {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r[t..], None, false, all));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r[t..], None, true, all);
                    });
                }
                b.x(zb);
                for z in 0..t { b.x(r[z]); }
            }
        };
        for j in 0..(256 + k_bits) {
            if j < k_bits { apply_bit_m(b, &va_z.cur, j, true); }
            if j >= 4 && j < 4 + k_bits { apply_bit_m(b, &va_z.cur, j - 4, true); }
            if j >= 6 && j < 6 + k_bits { apply_bit_m(b, &va_z.cur, j - 6, false); }
            if j >= 10 && j < 10 + k_bits { apply_bit_m(b, &va_z.cur, j - 10, true); }
            if j >= 32 && j < 32 + k_bits { apply_bit_m(b, &va_z.cur, j - 32, true); }
            if j >= 256 { apply_bit_m(b, &va_z.cur, j - 256, false); }
            if j < 256 + k_bits - 1 {
                va_z.hlv(b, ctrls, r, None, all);
            }
        }
        for _ in 0..(k_bits - 1) {
            va_z.dbl(b, ctrls, r, None, all);
        }
        va_z.finish(b, ctrls, all);
    };

    // Helper: copy low `min(t, 7)` bits of `(C^{-1} * R_r) mod 128` into `z_dst[0..7]` (`C^{-1} mod 128 = 0x31 = 1 + 16 + 32`!):
    let copy_known_low7 = |b: &mut Builder, ctrls: &[u16], r3: &[u16], r: &[u16], z_dst: &[u16], all: &[u16]| {
        // Compute (0x31 * r3[0..7]) mod 128 in-place on r3[0..7] -> copy bits < t -> undo!
        let r3_7 = &r3[0..7];
        let p_m = disjoint_pool(all, &[r3_7]);
        // Multiply r3_7 by 0x31 = 1 + 16 + 32: add r3_7<<4 and r3_7<<5 (use temporary reverse-safe shifts!):
        // Wait: (1 + 16 + 32) mod 128: bits 0..4 unchanged!
        //   out[4] = in[4] ^ in[0]
        //   out[5] = in[5] ^ in[1] ^ in[0] ^ (in[4] & in[0]) ... just `add(in[0..3], out[4..7])` + `add(in[0..2], out[5..7])`!
        // Since bits 0..3 are NOT modified by adding to bits 4..7, `ttk_ctrl_add(&[], &r3_7[0..3], &r3_7[4..7])` and `ttk_ctrl_add(&[], &r3_7[0..2], &r3_7[5..7])` are 100% exact IN-PLACE!!
        b.ttk_ctrl_add(&[], &r3_7[0..3], &r3_7[4..7], None, &p_m);
        b.ttk_ctrl_add(&[], &r3_7[0..2], &r3_7[5..7], None, &p_m);
        {
            let pool = disjoint_pool(all, &[r3_7, &r[0..7], z_dst, ctrls]);
            for b_idx in 0..7usize {
                for z in 0..=b_idx { b.x(r[z]); }
                let mut cc = Vec::with_capacity(ctrls.len() + b_idx + 2);
                cc.extend_from_slice(ctrls);
                for z in 0..=b_idx { cc.push(r[z]); }
                cc.push(r3_7[b_idx]);
                b.mcx_dirty(&cc, z_dst[b_idx], &pool);
                for z in 0..=b_idx { b.x(r[z]); }
            }
        }
        b.ttk_ctrl_sub(&[], &r3_7[0..2], &r3_7[5..7], None, &p_m);
        b.ttk_ctrl_sub(&[], &r3_7[0..3], &r3_7[4..7], None, &p_m);
    };

    if big4_halfpp_620_enabled() {
        let brk = big4_halfpp_620_break();
        let w_cut: usize = if big4_3w_cached_pr_enabled() { 84 } else { 62 };
        let w_cut_b: usize = if big4_3w_cached_pr_break() == 1 { w_cut + 1 } else { w_cut };
        // ---- CASE A (`r < 2^{w_cut}`, `r_w[w_cut..131] == 0`): cached-Pr solver (borrows `r_w[w_cut..127]` when 84!) ----
        {
            let g_lo = k_w[0];
            let p_lo = disjoint_pool(all_wires, &[&r_w[w_cut..131], &[g_lo]]);
            b.zero_test(&[], &r_w[w_cut..131], g_lo, &p_lo);
            let en_a = [g_lo];
            let r_sm = &r_w[0..w_cut];
            let r3_sm = &r3_lo[0..w_cut];
            let mut p_r_v: Vec<u16> = Vec::with_capacity(w_cut);
            let c_ov = if w_cut == 62 {
                p_r_v.extend_from_slice(&r3_lo[62..124]);
                r3_lo[124]
            } else {
                // Works at BOTH `clean=127` (`k_w.len()=127`, `c_ov=k_w[126]`) AND `clean=125` (`c_ov=r_w[w_cut+rem_need]`)!
                let k_lim = k_w.len().min(126);
                p_r_v.extend_from_slice(&k_w[1 + w_cut..k_lim]);
                let rem_need = w_cut - p_r_v.len();
                p_r_v.extend_from_slice(&r_w[w_cut..w_cut + rem_need]);
                if k_w.len() > 126 { k_w[126] } else { r_w[w_cut + rem_need] }
            };
            assert_eq!(p_r_v.len(), w_cut);
            let z_rec = &y[0..7];
            if brk != 1 {
                copy_known_low7(b, &en_a, r3_sm, r_sm, z_rec, all_wires);
            }
            b.reverse(|b| horner_0clean_general_ctrl(b, &en_a, r3_sm, y, r_sm, prime, all_wires));
            {
                let mut va = VirtualAcc::new(r3_sm);
                for _ in 0..256 { va.dbl(b, &en_a, r_sm, None, all_wires); }
                va.finish(b, &en_a, all_wires);
            }
            for s_t in 0..7usize {
                for z in 0..=s_t { b.x(r_sm[z]); }
                let mut cc = Vec::with_capacity(s_t + 2);
                cc.push(g_lo);
                for z in 0..=s_t { cc.push(r_sm[z]); }
                b.reverse(|b| double_mod_even_iron_safe(b, &cc, &r3_sm[s_t + 1..], &r_sm[s_t + 1..], None, r3_sm[s_t], all_wires));
                for z in 0..=s_t { b.x(r_sm[z]); }
            }
            negate_mod_0clean(b, &en_a, r3_sm, r_sm, all_wires);
            solve_small_cached_pr(b, &en_a, r3_sm, r_sm, &p_r_v, z_rec, c_ov, 7, all_wires);
            b.zero_test(&[], &r_w[w_cut..131], g_lo, &p_lo);
        }

        // ---- CASE B (`r >= 2^{w_cut}`): Half-PP (`L = 256 - w_cut`) + `fast_echo_inv_halfpp`! ----
        let g_b = k_w[0];
        let toggle_hi_b_t = |b: &mut Builder, t_mode: usize| {
            for z in 0..t_mode.min(4) { b.x(r_w[z]); }
            let mut pred = Vec::with_capacity(6);
            for z in 0..t_mode.min(4) { pred.push(r_w[z]); }
            if t_mode < 4 { pred.push(r_w[t_mode]); }
            let pool = disjoint_pool(all_wires, &[&pred, &r_w[w_cut_b..131], &[g_b]]);
            b.mcx_dirty(&pred, g_b, &pool);
            b.zero_test(&pred, &r_w[w_cut_b..131], g_b, &pool);
            for z in 0..t_mode.min(4) { b.x(r_w[z]); }
        };

        // B-t0 (`t == 0`, `r >= 2^62` odd): `HalfPpOddMode::ConstM(w_cut)` -> `L = 194` + fast Half-PP echo!
        {
            toggle_hi_b_t(b, 0);
            let en = [g_b];
            b.cx(g_b, r_w[0]);
            let r_mid = &r_w[1..131];
            let tmp3 = [k_w[126], y[6], r_w[0]];
            {
                let mut va = VirtualAccConst::new(&r3_lo);
                for _ in 0..7 { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
                va.finish(b, &en, all_wires);
                b.reverse(|b| horner_s7_const_r_odd_fast(b, &en, &r3_lo, &y[7..256], 0, r_mid, 0, 0, all_wires));
                let mut va2 = VirtualAccConst::new(&r3_lo);
                for _ in 0..256 { va2.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
                va2.finish(b, &en, all_wires);
            }
            negate_mod_const_r_odd(b, &en, &r3_lo, r_mid, 0, 0, all_wires);
            solve_single_t_odd_halfpp_gen(b, &en, &r3_lo, r_mid, HalfPpOddMode::ConstM(w_cut), 7, &tmp3, all_wires);
            if brk != 2 {
                for i in 0..7usize { b.cswap(g_b, y[i], k_w[1 + i]); }
            }
            b.cx(g_b, r_w[0]);
            toggle_hi_b_t(b, 0);
        }

        // B-t1, B-t2, B-t3 (`t in 1..=3`, `r_odd >= 2^{w_cut - t}`):
        // W7.2 (`LEVER_BIG4_S6B_T123_SHARED`): unified `VirtualAccBoundedT(3)` across `t = 1, 2, 3`!
        if big4_s6b_t123_shared_enabled() {
            let brk_w72 = big4_s6b_t123_shared_break();
            for t in 1..=3usize { toggle_hi_b_t(b, t); }
            let en = [g_b];
            let r_1 = &r_w[1..131];     // len 130, v2(r_1) = t_1 = t - 1 in {0, 1, 2}
            let acc_1 = &r3_lo[1..131]; // len 130
            let z0_w = r3_lo[0];
            let z1_w = r_w[0];          // clean 0 on entry; parks z_1 on t in {2, 3}, free z_rec[2] on t == 1
            let z2_w = y[6];            // clean 0 on entry; parks z_2 on t == 3, free z_rec[1] on t in {1, 2}
            let c_tmp = k_w[126];       // clean 0 on entry; temporary CarryIn during horner, then z_rec[0] for all t=1..3!
            let z_rec_all = [k_w[126], y[6], r_w[0]];
            let m_sh = w_cut - 6;       // 78 when w_cut=84, 56 when w_cut=62 (8 * 2^{m_sh} = 2^{w_cut-3} <= r_odd!)
            let l0 = 256 - m_sh;

            // Step 0: Park z_1 -> r_w[0] (t >= 2) and z_2 -> y[6] (t == 3) so `acc_1[0..t_1] == 0`!
            if brk_w72 != 1 {
                b.x(r_1[0]);
                mcswap(b, &[g_b, r_1[0]], acc_1[0], z1_w, all_wires);
                b.x(r_1[1]);
                mcswap(b, &[g_b, r_1[0], r_1[1]], acc_1[1], z2_w, all_wires);
                b.x(r_1[1]);
                b.x(r_1[0]);
            }

            // Helper: add/sub `1 * 2^{t_1}` on `cur_a` for a specific `t_1 in 0..3` with optional extra control:
            let add_unit_t1 = |b: &mut Builder, cur_a: &[u16], t1: usize, extra_c: Option<u16>, is_add: bool| {
                for z in 0..t1 { b.x(r_1[z]); }
                let mut cc = Vec::with_capacity(3 + t1);
                cc.push(g_b);
                for z in 0..=t1 { cc.push(r_1[z]); }
                if let Some(ec) = extra_c { cc.push(ec); }
                if is_add {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t1..], &r_1[t1..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t1..], &r_1[t1..], None, true, all_wires);
                } else {
                    b.reverse(|b| {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t1..], &r_1[t1..], None, false, all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t1..], &r_1[t1..], None, true, all_wires);
                    });
                }
                for z in 0..t1 { b.x(r_1[z]); }
            };
            let add_unit_active = |b: &mut Builder, cur_a: &[u16], cc_base: &[u16], k_act: usize, is_add: bool| {
                for t1 in 0..k_act {
                    for z in 0..t1 { b.x(r_1[z]); }
                    let mut cc = Vec::with_capacity(cc_base.len() + t1 + 1);
                    cc.extend_from_slice(cc_base);
                    for z in 0..=t1 { cc.push(r_1[z]); }
                    if is_add {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t1..], &r_1[t1..], None, false, all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t1..], &r_1[t1..], None, true, all_wires);
                    } else {
                        b.reverse(|b| {
                            b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t1..], &r_1[t1..], None, false, all_wires));
                            super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t1..], &r_1[t1..], None, true, all_wires);
                        });
                    }
                    for z in 0..t1 { b.x(r_1[z]); }
                }
            };
            let add_2m_active = |b: &mut Builder, cur_a: &[u16], cc_base: &[u16], k_act: usize, is_sub: bool| {
                for t1 in 0..k_act {
                    for z in 0..t1 { b.x(r_1[z]); }
                    let mut cc = Vec::with_capacity(cc_base.len() + t1 + 1);
                    cc.extend_from_slice(cc_base);
                    for z in 0..=t1 { cc.push(r_1[z]); }
                    if is_sub {
                        b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t1..], &r_1[t1..], false, m_sh, all_wires));
                    } else {
                        add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t1..], &r_1[t1..], false, m_sh, all_wires);
                    }
                    for z in 0..t1 { b.x(r_1[z]); }
                }
            };

            // Step 1: Shared z_lo_t injection (256 hlv + 256 dbl + (7-t) hlv) in ONE VirtualAccBoundedT(3)!
            {
                let mut va = VirtualAccBoundedT::new(acc_1, 3);
                for _ in 0..256 { va.hlv(b, &en, r_1, all_wires); }
                for bit_pos in (0..256usize).rev() {
                    va.dbl(b, &en, r_1, all_wires);
                    // t = 1 (t1 = 0): z0_w at j=0
                    if bit_pos == 255 { add_unit_t1(b, &va.cur, 0, Some(z0_w), true); }
                    if matches!(bit_pos, 31 | 9 | 3) { add_unit_t1(b, &va.cur, 0, Some(z0_w), false); }
                    if bit_pos == 5 { add_unit_t1(b, &va.cur, 0, Some(z0_w), true); }
                    // t = 2 (t1 = 1): z0_w (j=0), z1_w (j=1)
                    for (j, zw) in [(0usize, z0_w), (1, z1_w)] {
                        if bit_pos == 254 + j { add_unit_t1(b, &va.cur, 1, Some(zw), true); }
                        if bit_pos == 30 + j || bit_pos == 8 + j || bit_pos == 2 + j {
                            add_unit_t1(b, &va.cur, 1, Some(zw), false);
                        }
                        if bit_pos == 4 + j { add_unit_t1(b, &va.cur, 1, Some(zw), true); }
                    }
                    // t = 3 (t1 = 2): z0_w (j=0), z1_w (j=1), z2_w (j=2)
                    for (j, zw) in [(0usize, z0_w), (1, z1_w), (2, z2_w)] {
                        if bit_pos == 253 + j { add_unit_t1(b, &va.cur, 2, Some(zw), true); }
                        if bit_pos == 29 + j || bit_pos == 7 + j || bit_pos == 1 + j {
                            add_unit_t1(b, &va.cur, 2, Some(zw), false);
                        }
                        if bit_pos == 3 + j { add_unit_t1(b, &va.cur, 2, Some(zw), true); }
                    }
                }
                for _ in 0..4 { va.hlv(b, &en, r_1, all_wires); }
                va.finish(b, &en, all_wires);
            }
            // Remaining halvings: t=1 needs +2 (`6` total), t=2 needs +1 (`5` total), t=3 needs +0 (`4` total)!
            {
                let cc_t1 = [g_b, r_1[0]];
                let mut va1 = VirtualAcc::new(acc_1);
                va1.hlv_odd(b, &cc_t1, r_1, None, false, all_wires);
                va1.hlv_odd(b, &cc_t1, r_1, None, false, all_wires);
                va1.finish(b, &cc_t1, all_wires);
                b.x(r_1[0]);
                let cc_t2 = [g_b, r_1[0], r_1[1]];
                let mut va2 = VirtualAcc::new(&acc_1[1..]);
                va2.hlv_odd(b, &cc_t2, &r_1[1..], None, false, all_wires);
                va2.finish(b, &cc_t2, all_wires);
                b.x(r_1[0]);
            }

            // Step 2: Shared `b.reverse(horner_249_bounded_t)` in ONE VirtualAccBoundedT(3) using clean `c_tmp = k_w[126]`!
            b.reverse(|b| {
                let x = &y[7..256];
                let l = x.len();
                let ext = disjoint_pool(all_wires, &[acc_1, x, r_1, &en, &[c_tmp]]);
                let z = &ext[..33];
                let d = ext[33];
                let c_d = [g_b, d];
                let mut va = VirtualAccBoundedT::new(acc_1, 3);
                for &q in x.iter().rev() { va.dbl_q(b, &en, r_1, q, c_tmp, all_wires); }
                fast_negate_bounded_t(b, &en, &va.cur, r_1, 3, all_wires);
                for _ in 0..(256 - l) { va.dbl(b, &en, r_1, all_wires); }
                for &q in z { va.hlv_q(b, &en, r_1, q, c_tmp, all_wires); }
                fast_negate_bounded_t(b, &c_d, &va.cur, r_1, 3, all_wires);
                add_unit_active(b, &va.cur, &c_d, 3, false);
                extend_c_624(b, x, z, Some(d), all_wires);
                add_unit_active(b, &va.cur, &c_d, 3, true);
                b.reverse(|b| extend_c_624(b, x, z, Some(d), all_wires));
                fast_negate_bounded_t(b, &c_d, &va.cur, r_1, 3, all_wires);
                extend_c_624(b, x, z, None, all_wires);
                for &q in z.iter().rev().chain(x.iter().rev()) { va.dbl_q(b, &en, r_1, q, c_tmp, all_wires); }
                b.reverse(|b| extend_c_624(b, x, z, None, all_wires));
                va.finish(b, &en, all_wires);
            });

            // Step 3: Shared `(256 - t)` doublings (253 shared + 2 on t=1 + 1 on t=2) + `fast_negate_bounded_t`!
            {
                let mut va = VirtualAccBoundedT::new(acc_1, 3);
                for _ in 0..253 { va.dbl(b, &en, r_1, all_wires); }
                va.finish(b, &en, all_wires);
                let cc_t1 = [g_b, r_1[0]];
                let mut va1 = VirtualAcc::new(acc_1);
                va1.dbl_odd(b, &cc_t1, r_1, None, false, all_wires);
                va1.dbl_odd(b, &cc_t1, r_1, None, false, all_wires);
                va1.finish(b, &cc_t1, all_wires);
                b.x(r_1[0]);
                let cc_t2 = [g_b, r_1[0], r_1[1]];
                let mut va2 = VirtualAcc::new(&acc_1[1..]);
                va2.dbl_odd(b, &cc_t2, &r_1[1..], None, false, all_wires);
                va2.finish(b, &cc_t2, all_wires);
                b.x(r_1[0]);
            }
            fast_negate_bounded_t(b, &en, acc_1, r_1, 3, all_wires);

            // Step 4: Shared `solve_s6b_t123_halfpp` (m_sh = w_cut - 6, e = 3, s_jump = 8, Comp + fast_negate + inject_v_xor)!
            // Entry state: `r3_odd = -u * 2^{-256} * P (mod r_odd)` (`u = Z_mid < 2^{7-t}`), `acc_1 = 2^{t_1} * r3_odd`!
            {
                // 4a. Entry rescale ONCE: `m_sh` shared doublings -> `-u * 2^{-l0} * P`!
                let mut va_e = VirtualAccBoundedT::new(acc_1, 3);
                for _ in 0..m_sh { va_e.dbl(b, &en, r_1, all_wires); }
                va_e.finish(b, &en, all_wires);

                let pool_z = disjoint_pool(all_wires, &[acc_1, &r_1[..3], &z_rec_all, &en]);

                // 4b. Fast `s = 0 -> 8` jump (2 shared Comp+fast_negate steps)!
                {
                    let mut va_j = VirtualAccBoundedT::new(acc_1, 3);
                    va_j.hlv(b, &en, r_1, all_wires);
                    va_j.hlv(b, &en, r_1, all_wires);
                    fast_negate_bounded_t(b, &en, &va_j.cur, r_1, 3, all_wires);
                    // odd step: `y -> Comp(2^{l0}*(y - 2^m) + (C - 1)) = -2^{l0}*y + P`
                    add_2m_active(b, &va_j.cur, &en, 3, true);
                    for j in (0..l0).rev() {
                        let c1k = if secp_c_even_bit(j, false) { 3 } else { 0 };
                        va_j.dbl_ex(b, &en, r_1, c1k, all_wires);
                    }
                    complement_minus2t_bounded_t(b, &en, &va_j.cur, r_1, 3, all_wires);
                    // even step: `w -> 2^{-l0}*(w - C) + 2^m = 2^{-l0}*(w + P)`
                    for j in 0..l0 {
                        let c1k = if secp_c_pos_bit(j, false) { 3 } else { 0 };
                        va_j.hlv_ex(b, &en, r_1, c1k, all_wires);
                    }
                    add_2m_active(b, &va_j.cur, &en, 3, false);
                    va_j.dbl(b, &en, r_1, all_wires);
                    va_j.dbl(b, &en, r_1, all_wires);
                    va_j.finish(b, &en, all_wires);
                    // Record `s = 8` (`bit 0` of `u_hi` -> `z_rec_all[0]` for ALL t=1,2,3!):
                    b.zero_test(&en, acc_1, z_rec_all[0], &pool_z);
                    fast_negate_bounded_t(b, &en, acc_1, r_1, 3, all_wires);
                }

                // 4c. `s = 9..=15` (`t in {1, 2, 3}`, `VirtualAccBoundedT(3)`):
                for s in 9..=15usize {
                    let odd_s = (s & 1) == 1;
                    let mut va = VirtualAccBoundedT::new(acc_1, 3);
                    if odd_s {
                        add_2m_active(b, &va.cur, &en, 3, true);
                        for j in (0..l0).rev() {
                            let c1k = if secp_c_even_bit(j, false) { 3 } else { 0 };
                            va.dbl_ex(b, &en, r_1, c1k, all_wires);
                        }
                        va.finish(b, &en, all_wires);
                        complement_minus2t_bounded_t(b, &en, acc_1, r_1, 3, all_wires);
                    } else {
                        for j in 0..l0 {
                            let c1k = if secp_c_pos_bit(j, false) { 3 } else { 0 };
                            va.hlv_ex(b, &en, r_1, c1k, all_wires);
                        }
                        add_2m_active(b, &va.cur, &en, 3, false);
                        va.finish(b, &en, all_wires);
                    }
                    b.zero_test(&en, acc_1, z_rec_all[0], &pool_z);
                    if !odd_s {
                        fast_negate_bounded_t(b, &en, acc_1, r_1, 3, all_wires);
                    }
                }
                // `t = 3` is now FROZEN at `-(u - 15) * P`! Temporarily park `z_1` into `acc_1[0]` (=== 0 on t=2,3!)
                // so `r_w[0] === 0` for `toggle_hi_b_t(b, 3)` -> drops `t = 3`, keeping `t = 3`'s `z_1` safely in `acc_1[0]`!
                b.x(r_1[0]);
                mcswap(b, &[g_b, r_1[0]], acc_1[0], z1_w, all_wires);
                b.x(r_1[0]);
                toggle_hi_b_t(b, 3);
                b.x(r_1[0]);
                mcswap(b, &[g_b, r_1[0]], acc_1[0], z1_w, all_wires);
                b.x(r_1[0]);

                // 4d. `s = 16..=31` (`t in {1, 2}`, `VirtualAccBoundedT(2)`):
                for s in 16..=31usize {
                    let odd_s = (s & 1) == 1;
                    let mut va = VirtualAccBoundedT::new(acc_1, 2);
                    if odd_s {
                        add_2m_active(b, &va.cur, &en, 2, true);
                        for j in (0..l0).rev() {
                            let c1k = if secp_c_even_bit(j, false) { 2 } else { 0 };
                            va.dbl_ex(b, &en, r_1, c1k, all_wires);
                        }
                        va.finish(b, &en, all_wires);
                        complement_minus2t_bounded_t(b, &en, acc_1, r_1, 2, all_wires);
                    } else {
                        for j in 0..l0 {
                            let c1k = if secp_c_pos_bit(j, false) { 2 } else { 0 };
                            va.hlv_ex(b, &en, r_1, c1k, all_wires);
                        }
                        add_2m_active(b, &va.cur, &en, 2, false);
                        va.finish(b, &en, all_wires);
                    }
                    for bit in 0..2usize {
                        if (s >> (bit + 3)) & 1 != 0 {
                            b.zero_test(&en, acc_1, z_rec_all[bit], &pool_z);
                        }
                    }
                    if !odd_s {
                        fast_negate_bounded_t(b, &en, acc_1, r_1, 2, all_wires);
                    }
                }
                // `t = 2` is now FROZEN at `-(u - 31) * P`! Park `t = 2`'s `z_1` into `acc_1[0]` (`r_w[0] === 0`!)
                // -> `toggle_hi_b_t(b, 2)` drops `t = 2` cleanly (`g_b = [t == 1]`, `r_w[0] === 0` on t=1,2,3)!
                b.x(r_1[0]);
                mcswap(b, &[g_b, r_1[0]], acc_1[0], z1_w, all_wires);
                b.x(r_1[0]);
                toggle_hi_b_t(b, 2);

                // 4e. `s = 32..=63` (`t == 1` ONLY, 1-ctrl `VirtualAccConst` odd on `acc_1` mod `&r_1[1..]`, `r_1[0] == 1`!):
                for s in 32..=63usize {
                    let odd_s = (s & 1) == 1;
                    let mut va = VirtualAccConst::new(acc_1);
                    if odd_s {
                        halfpp_sub_2m(b, &en, &va.cur, &r_1[1..], HalfPpOddMode::ConstM(m_sh), all_wires);
                        for j in (0..l0).rev() {
                            va.dbl(b, &en, &r_1[1..], 0, 0, None, secp_c_even_bit(j, false), all_wires);
                        }
                        va.finish(b, &en, all_wires);
                        complement_minus1_const_r_odd(b, &en, acc_1, &r_1[1..], 0, 0, all_wires);
                    } else {
                        for j in 0..l0 {
                            va.hlv(b, &en, &r_1[1..], 0, 0, None, secp_c_pos_bit(j, false), all_wires);
                        }
                        halfpp_add_2m(b, &en, &va.cur, &r_1[1..], HalfPpOddMode::ConstM(m_sh), all_wires);
                        va.finish(b, &en, all_wires);
                    }
                    for bit in 0..3usize {
                        if (s >> (bit + 3)) & 1 != 0 {
                            b.zero_test(&en, acc_1, z_rec_all[bit], &pool_z);
                        }
                    }
                    if !odd_s {
                        fast_negate_mod_const_r_odd(b, &en, acc_1, &r_1[1..], 0, 0, all_wires);
                    }
                }

                // Restore `g_b = [t in {1, 2, 3}]`: on `t = 2, 3`, `r_w[0] === 0` (`z_1` sits in `acc_1[0]`); on `t = 1`, `r_1[0] == 1`!
                // Then move `z_1` back from `acc_1[0]` -> `r_w[0]` on `t = 2, 3` (`acc_1[0] === 0` restored)!
                toggle_hi_b_t(b, 2);
                toggle_hi_b_t(b, 3);
                b.x(r_1[0]);
                mcswap(b, &[g_b, r_1[0]], acc_1[0], z1_w, all_wires);
                b.x(r_1[0]);

                // 4f. Shared Step 2: subtract `(s_max(t) - (u_hi << 3)) * P` in `l0 + 6` halvings -> `-u_lo * 2^{-l0} * P`!
                {
                    let apply_b_unit = |b: &mut Builder, cur_a: &[u16], b_idx: usize, is_add: bool| {
                        if b_idx < 3 {
                            add_unit_active(b, cur_a, &en, 3, is_add);
                        } else {
                            let zb = z_rec_all[b_idx - 3];
                            let k_act = 6 - b_idx; // b_idx=3 -> 3 (t=1,2,3); b_idx=4 -> 2 (t=1,2); b_idx=5 -> 1 (t=1)!
                            b.x(zb);
                            add_unit_active(b, cur_a, &[g_b, zb], k_act, is_add);
                            b.x(zb);
                        }
                    };
                    let apply_b_sub2m = |b: &mut Builder, cur_a: &[u16], b_idx: usize| {
                        if b_idx < 3 {
                            add_2m_active(b, cur_a, &en, 3, true);
                        } else {
                            let zb = z_rec_all[b_idx - 3];
                            let k_act = 6 - b_idx;
                            b.x(zb);
                            add_2m_active(b, cur_a, &[g_b, zb], k_act, true);
                            b.x(zb);
                        }
                    };
                    let mut va_s2 = VirtualAccBoundedT::new(acc_1, 3);
                    let tot_j = l0 + 6;
                    for j in 0..tot_j {
                        if j < 6 { apply_b_unit(b, &va_s2.cur, j, true); }
                        if j >= 4 && j < 10 { apply_b_unit(b, &va_s2.cur, j - 4, true); }
                        if j >= 6 && j < 12 { apply_b_unit(b, &va_s2.cur, j - 6, false); }
                        if j >= 10 && j < 16 { apply_b_unit(b, &va_s2.cur, j - 10, true); }
                        if j >= 32 && j < 38 { apply_b_unit(b, &va_s2.cur, j - 32, true); }
                        if j >= l0 && j < l0 + 6 { apply_b_sub2m(b, &va_s2.cur, j - l0); }
                        if j < tot_j - 1 {
                            va_s2.hlv(b, &en, r_1, all_wires);
                        }
                    }
                    for _ in 0..5 {
                        va_s2.dbl(b, &en, r_1, all_wires);
                    }
                    va_s2.finish(b, &en, all_wires);
                }

                // 4g. Shared `e = 3` (`u_lo in 0..8`) inverse echo across ALL `t = 1, 2, 3` (`Comp + fast_negate + inject_v_xor`)!
                {
                    let pool_d = disjoint_pool(all_wires, &[acc_1, r_1, &en]);
                    let d = pool_d[0];
                    let p_zd = &pool_d[1..];
                    let step_fwd_e = |b: &mut Builder, va: &mut VirtualAccBoundedT| {
                        // `x -> +(2^{l0}*x + P) = Comp(2^{l0}*(-x - 2^m) + (C - 1))`
                        fast_negate_bounded_t(b, &en, &va.cur, r_1, 3, all_wires);
                        add_2m_active(b, &va.cur, &en, 3, true);
                        for j in (0..l0).rev() {
                            let c1k = if secp_c_even_bit(j, false) { 3 } else { 0 };
                            va.dbl_ex(b, &en, r_1, c1k, all_wires);
                        }
                        complement_minus2t_bounded_t(b, &en, &va.cur, r_1, 3, all_wires);
                    };
                    let step_rev_e = |b: &mut Builder, va: &mut VirtualAccBoundedT| {
                        // `y -> 2^{-l0}*(y + P) = 2^{-l0}*(y - C) + 2^m`
                        for j in 0..l0 {
                            let c1k = if secp_c_pos_bit(j, false) { 3 } else { 0 };
                            va.hlv_ex(b, &en, r_1, c1k, all_wires);
                        }
                        add_2m_active(b, &va.cur, &en, 3, false);
                    };
                    // Exact bitwise-XOR transposition `0 <-> v * 2^{m_sh}` (`v < 8 => v * 2^{m_sh} < 2^{w_cut - 3} <= r_odd`!)
                    let inject_v_xor_123 = |b: &mut Builder, cur_a: &[u16], v: usize| {
                        let p_x = disjoint_pool(all_wires, &[&cur_a[m_sh..m_sh + 6], &r_1[..3], &[g_b, d]]);
                        for t1 in 0..3usize {
                            for z in 0..t1 { b.x(r_1[z]); }
                            let mut cc = Vec::with_capacity(2 + t1);
                            cc.push(g_b);
                            for z in 0..=t1 { cc.push(r_1[z]); }
                            let mut ccd = cc.clone();
                            ccd.push(d);
                            let xv = |b: &mut Builder, c_j: &[u16]| {
                                for bit in 0..3usize {
                                    if (v >> bit) & 1 != 0 {
                                        b.mcx_dirty(c_j, cur_a[t1 + m_sh + bit], &p_x);
                                    }
                                }
                            };
                            b.zero_test(&cc, cur_a, d, p_zd);
                            xv(b, &ccd);
                            b.zero_test(&cc, cur_a, d, p_zd);
                            xv(b, &cc);
                            b.zero_test(&cc, cur_a, d, p_zd);
                            xv(b, &cc);
                            xv(b, &ccd);
                            b.zero_test(&cc, cur_a, d, p_zd);
                            for z in 0..t1 { b.x(r_1[z]); }
                        }
                    };
                    let add_v_2m_123 = |b: &mut Builder, cur_a: &[u16], v: usize, is_sub: bool| {
                        let msb = 31 - (v as u32).leading_zeros() as usize;
                        let mut va_v = VirtualAccBoundedT::new(cur_a, 3);
                        for _ in 0..=msb { va_v.hlv(b, &en, r_1, all_wires); }
                        for bp in (0..=msb).rev() {
                            va_v.dbl(b, &en, r_1, all_wires);
                            if (v >> bp) & 1 != 0 { add_2m_active(b, &va_v.cur, &en, 3, is_sub); }
                        }
                        va_v.finish(b, &en, all_wires);
                    };

                    let mut va_e = VirtualAccBoundedT::new(acc_1, 3);
                    // PASS A: even u_lo = 2, 4, 6
                    for k in 1..4usize {
                        step_fwd_e(b, &mut va_e);
                        step_rev_e(b, &mut va_e);
                        inject_v_xor_123(b, &va_e.cur, 2 * k);
                    }
                    // SHIFT A -> B: subtract `5 * 2^{-l0} * P` (`5 = 0b101`, `n_b = 3`)!
                    {
                        let coeff = 5usize;
                        let n_b = 3usize;
                        add_v_2m_123(b, &va_e.cur, coeff, true);
                        for _ in 0..l0 { va_e.dbl(b, &en, r_1, all_wires); }
                        let tot_c = 33 + n_b;
                        for j in 0..tot_c {
                            if j < n_b && ((coeff >> j) & 1 != 0) { add_unit_active(b, &va_e.cur, &en, 3, true); }
                            if j >= 4 && j < 4 + n_b && ((coeff >> (j - 4)) & 1 != 0) { add_unit_active(b, &va_e.cur, &en, 3, true); }
                            if j >= 6 && j < 6 + n_b && ((coeff >> (j - 6)) & 1 != 0) { add_unit_active(b, &va_e.cur, &en, 3, false); }
                            if j >= 10 && j < 10 + n_b && ((coeff >> (j - 10)) & 1 != 0) { add_unit_active(b, &va_e.cur, &en, 3, true); }
                            if j >= 32 && j < 32 + n_b && ((coeff >> (j - 32)) & 1 != 0) { add_unit_active(b, &va_e.cur, &en, 3, true); }
                            if j < tot_c - 1 { va_e.hlv(b, &en, r_1, all_wires); }
                        }
                        for _ in 0..(tot_c - 1) { va_e.dbl(b, &en, r_1, all_wires); }
                        for _ in 0..l0 { va_e.hlv(b, &en, r_1, all_wires); }
                    }
                    // PASS B: odd u_lo = 1, 3, 5, 7
                    inject_v_xor_123(b, &va_e.cur, 1);
                    for k in 1..4usize {
                        step_fwd_e(b, &mut va_e);
                        step_rev_e(b, &mut va_e);
                        inject_v_xor_123(b, &va_e.cur, 2 * k + 1);
                    }
                    // FINAL UNSCALE: `acc = 7 * 2^{-l0} * P + u_lo * C * 2^{-l0}` -> `+(7 - u_lo) * C`:
                    add_v_2m_123(b, &va_e.cur, 7, true);
                    fast_negate_bounded_t(b, &en, &va_e.cur, r_1, 3, all_wires);
                    for _ in 0..l0 { va_e.dbl(b, &en, r_1, all_wires); }
                    va_e.finish(b, &en, all_wires);

                    // Exact un-mul of `C` (`v < 8 => v * 977 < 2^{13}`, `e_bits = 3`) for each `t1 in 0..3`:
                    for t1 in 0..3usize {
                        for z in 0..t1 { b.x(r_1[z]); }
                        let mut cc = Vec::with_capacity(2 + t1);
                        cc.push(g_b);
                        for z in 0..=t1 { cc.push(r_1[z]); }
                        for &sh in &[9usize, 8, 7, 6, 4] {
                            ctrl_asym_sub_0clean(b, &cc, &acc_1[t1 + 32..t1 + 35], &acc_1[t1..t1 + 14], sh, None, all_wires);
                        }
                        let p_c = disjoint_pool(all_wires, &[&acc_1[t1..t1 + 35], &cc]);
                        for j in 0..3usize {
                            let mut cj = cc.clone();
                            cj.push(acc_1[t1 + j]);
                            b.mcx_dirty(&cj, acc_1[t1 + 32 + j], &p_c);
                        }
                        if brk_w72 != 2 {
                            for j in 0..3usize { b.mcx_dirty(&cc, acc_1[t1 + j], &p_c); }
                        }
                        for z in 0..t1 { b.x(r_1[z]); }
                    }
                }
            }

            // Step 5: Swap `u_hi` (`z_rec_all`) into `r3_lo[t + 3..7]` & unpark `z_1, z_2` -> `r3_lo[0..7] === Z_k[0..7]`!
            // t = 1 (`r_1[0] == 1`): `r3_lo[1..4] = u_lo`, swap `z_rec_all[0..3]` -> `r3_lo[4..7]`!
            {
                let cc1 = [g_b, r_1[0]];
                for i in 0..3usize { mcswap(b, &cc1, z_rec_all[i], r3_lo[4 + i], all_wires); }
            }
            // t = 2 (`r_1[0] == 0, r_1[1] == 1`): `r3_lo[2..5] = u_lo`, swap `z_rec_all[0..2]` -> `r3_lo[5..7]`, unpark `z1_w` -> `r3_lo[1]`!
            // t = 3 (`r_1[0] == 0, r_1[1] == 0`): `r3_lo[3..6] = u_lo`, swap `z_rec_all[0]` -> `r3_lo[6]`, unpark `z1_w` -> `r3_lo[1]`, `z2_w` -> `r3_lo[2]`!
            b.x(r_1[0]);
            {
                let cc2 = [g_b, r_1[0], r_1[1]];
                mcswap(b, &cc2, z_rec_all[0], r3_lo[5], all_wires);
                mcswap(b, &cc2, z_rec_all[1], r3_lo[6], all_wires);
                b.x(r_1[1]);
                let cc3 = [g_b, r_1[0], r_1[1]];
                mcswap(b, &cc3, z_rec_all[0], r3_lo[6], all_wires);
                mcswap(b, &cc3, z2_w, r3_lo[2], all_wires);
                b.x(r_1[1]);
                mcswap(b, &[g_b, r_1[0]], z1_w, r3_lo[1], all_wires);
            }
            b.x(r_1[0]);

            for i in 0..7usize { b.cswap(g_b, y[i], k_w[1 + i]); }
            for t in 1..=3usize { toggle_hi_b_t(b, t); }
        } else {
            // B-t1, B-t2, B-t3 (`t in 1..=3`, `r_odd >= 2^{62 - t}`): `HalfPpOddMode::ConstM(w_cut - t)`!
            for t in 1..=3usize {
                toggle_hi_b_t(b, t);
                let en = [g_b];
                b.cx(g_b, r_w[t]);
                let r_mid = &r_w[t + 1..131];
                let r3_odd = &r3_lo[t..131];
                let z_lo_t = &r3_lo[0..t];
                let unk_bits = 7 - t;
                let n_rec = (3 + t).min(unk_bits);
                let mut tmp_v: Vec<u16> = Vec::with_capacity(n_rec);
                tmp_v.push(k_w[126]);
                tmp_v.push(y[6]);
                for j in 0..(n_rec - 2) { tmp_v.push(r_w[j]); }
                {
                    let mut va = VirtualAccConst::new(r3_odd);
                    for _ in 0..256 { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
                    for bit_pos in (0..256usize).rev() {
                        va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires);
                        for j in 0..t {
                            let sh_add = 256 - t + j;
                            if bit_pos == sh_add { va.add1(b, &[g_b, z_lo_t[j]], r_mid, 0, 0, all_wires); }
                            if bit_pos == 32 - t + j || bit_pos == 10 - t + j || bit_pos == 4 - t + j {
                                va.sub1(b, &[g_b, z_lo_t[j]], r_mid, 0, 0, all_wires);
                            }
                            if bit_pos == 6 - t + j { va.add1(b, &[g_b, z_lo_t[j]], r_mid, 0, 0, all_wires); }
                        }
                    }
                    for _ in 0..(7 - t) { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
                    va.finish(b, &en, all_wires);
                }
                b.reverse(|b| {
                    let x = &y[7..256];
                    let l = x.len();
                    let ext = disjoint_pool(all_wires, &[r3_odd, x, r_mid, &en]);
                    let z = &ext[..33];
                    let d = ext[33];
                    let c_d = [g_b, d];
                    let mut va = VirtualAccConst::new(r3_odd);
                    for &q in x.iter().rev() { va.dbl(b, &en, r_mid, 0, 0, Some(q), false, all_wires); }
                    negate_mod_const_r_odd(b, &en, &va.cur, r_mid, 0, 0, all_wires);
                    for _ in 0..(256 - l) { va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
                    for &q in z { va.hlv(b, &en, r_mid, 0, 0, Some(q), false, all_wires); }
                    negate_mod_const_r_odd(b, &c_d, &va.cur, r_mid, 0, 0, all_wires);
                    va.sub1(b, &c_d, r_mid, 0, 0, all_wires);
                    extend_c_624(b, x, z, Some(d), all_wires);
                    va.add1(b, &c_d, r_mid, 0, 0, all_wires);
                    b.reverse(|b| extend_c_624(b, x, z, Some(d), all_wires));
                    negate_mod_const_r_odd(b, &c_d, &va.cur, r_mid, 0, 0, all_wires);
                    extend_c_624(b, x, z, None, all_wires);
                    for &q in z.iter().rev().chain(x.iter().rev()) { va.dbl(b, &en, r_mid, 0, 0, Some(q), false, all_wires); }
                    b.reverse(|b| extend_c_624(b, x, z, None, all_wires));
                    va.finish(b, &en, all_wires);
                });
                {
                    let mut va = VirtualAccConst::new(r3_odd);
                    for _ in 0..(256 - t) { va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
                    va.finish(b, &en, all_wires);
                }
                negate_mod_const_r_odd(b, &en, r3_odd, r_mid, 0, 0, all_wires);
                solve_single_t_odd_halfpp_gen(b, &en, r3_odd, r_mid, HalfPpOddMode::ConstM(w_cut - t), unk_bits, &tmp_v, all_wires);
                for i in 0..7usize { b.cswap(g_b, y[i], k_w[1 + i]); }
                b.cx(g_b, r_w[t]);
                toggle_hi_b_t(b, t);
            }

        }

        // B-div16 (`t >= 4`, `r_16 >= 2^{58}`): `run_shared_pingpong_halfpp_gen(..., k_bits = 3, m_cut = 56)`!
        {
            toggle_hi_b_t(b, 4);
            let en = [g_b];
            let r_16 = &r_w[4..131];
            let r3_hi = &r3_lo[4..131];
            let z_lo4 = &r3_lo[0..4];
            let tmp3 = [k_w[126], y[6], r_w[0]];
            {
                let p_m = disjoint_pool(all_wires, &[&r3_hi[0..3], z_lo4]);
                b.ttk_ctrl_add(&[], &z_lo4[0..3], &r3_hi[0..3], None, &p_m);
                b.ttk_ctrl_add(&[], &z_lo4[0..2], &r3_hi[1..3], None, &p_m);
                let pool = disjoint_pool(all_wires, &[&r3_hi[0..3], &r_16[0..3], &tmp3, &en]);
                for b_idx in 0..3usize {
                    for z in 0..=b_idx { b.x(r_16[z]); }
                    let mut cc = Vec::with_capacity(b_idx + 3);
                    cc.push(g_b);
                    for z in 0..=b_idx { cc.push(r_16[z]); }
                    cc.push(r3_hi[b_idx]);
                    b.mcx_dirty(&cc, tmp3[b_idx], &pool);
                    for z in 0..=b_idx { b.x(r_16[z]); }
                }
                b.ttk_ctrl_sub(&[], &z_lo4[0..2], &r3_hi[1..3], None, &p_m);
                b.ttk_ctrl_sub(&[], &z_lo4[0..3], &r3_hi[0..3], None, &p_m);
            }
            let mut z_full = Vec::with_capacity(256);
            z_full.extend_from_slice(z_lo4);
            z_full.extend_from_slice(&tmp3);
            z_full.extend_from_slice(&y[7..256]);
            b.reverse(|b| {
                let y_m = &z_full[4..256];
                let xor_lo = |s: &mut Builder, reg: &[u16], dst: &[u16]| {
                    let pool_x = disjoint_pool(all_wires, &[&reg[0..7], &dst[0..7], &r_16[0..7], &en]);
                    for b_idx in 0..7usize {
                        for z in 0..=b_idx { s.x(r_16[z]); }
                        let mut cc = Vec::with_capacity(b_idx + 3);
                        cc.push(g_b);
                        for z in 0..=b_idx { cc.push(r_16[z]); }
                        cc.push(reg[b_idx]);
                        s.mcx_dirty(&cc, dst[b_idx], &pool_x);
                        for z in 0..=b_idx { s.x(r_16[z]); }
                    }
                };
                let add_ylo_c4 = |s: &mut Builder, reg: &[u16], is_sub: bool| {
                    let pool_y = disjoint_pool(all_wires, &[reg, z_lo4]);
                    for j in 0..4usize {
                        let q = z_lo4[j];
                        if !is_sub {
                            s.inc_dirty(&[q], &reg[j..], None, &pool_y);
                            s.dec_dirty(&[q], &reg[2 + j..], None, &pool_y);
                            s.inc_dirty(&[q], &reg[6 + j..], None, &pool_y);
                            s.inc_dirty(&[q], &reg[28 + j..], None, &pool_y);
                        } else {
                            s.dec_dirty(&[q], &reg[28 + j..], None, &pool_y);
                            s.dec_dirty(&[q], &reg[6 + j..], None, &pool_y);
                            s.inc_dirty(&[q], &reg[2 + j..], None, &pool_y);
                            s.dec_dirty(&[q], &reg[j..], None, &pool_y);
                        }
                    }
                };
                short_naf_0clean_core(b, &en, r3_hi, &z_full, r_16, all_wires);
                {
                    let mut va = VirtualAcc::new(r3_hi);
                    for j in 0..4usize {
                        va.sub2t(b, &[g_b, z_lo4[j]], r_16, all_wires);
                        va.hlv(b, &en, r_16, None, all_wires);
                    }
                    va.finish(b, &en, all_wires);
                }
                let pool_y = disjoint_pool(all_wires, &[y_m]);
                mul_c_inplace_mod2m(b, y_m, &prime.c_naf, &pool_y);
                add_ylo_c4(b, y_m, false);
                adjust_even_0clean_ctrl(b, &en, r_16, r3_hi, Some(y_m), true, all_wires);
                xor_lo(b, y_m, r3_hi);
                add_ylo_c4(b, y_m, true);
                b.reverse(|s| mul_c_inplace_mod2m(s, y_m, &prime.c_naf, &pool_y));
            });
            {
                let mut va = VirtualAcc::new(r3_hi);
                for _ in 0..252 { va.dbl(b, &en, r_16, None, all_wires); }
                va.finish(b, &en, all_wires);
            }
            for s_t in 0..3usize {
                for z in 0..=s_t { b.x(r_16[z]); }
                let mut cc = Vec::with_capacity(s_t + 2);
                cc.push(g_b);
                for z in 0..=s_t { cc.push(r_16[z]); }
                b.reverse(|b| double_mod_even_iron_safe(b, &cc, &r3_hi[s_t + 1..], &r_16[s_t + 1..], None, r3_hi[s_t], all_wires));
                for z in 0..=s_t { b.x(r_16[z]); }
            }
            negate_mod_0clean(b, &en, r3_hi, r_16, all_wires);
            if brk != 3 {
                run_shared_pingpong_halfpp_gen(b, &en, r3_hi, r_16, false, 3, w_cut - 6, &tmp3, all_wires);
            }
            b.cswap(g_b, y[5], y[6]);
            for i in 0..4 { b.cswap(g_b, y[i], z_lo4[i]); }
            b.cswap(g_b, y[4], k_w[126]);
            b.cswap(g_b, y[6], r_w[0]);
            toggle_hi_b_t(b, 4);
        }
    } else {
    // ---- CASE A (`r < 2^{42}`, `r_w[42..131] == 0^{89}`): 42-bit fast solver directly into `y[0..7]`! ----
    // Note: on `r < 2^{42}`, `r3_lo[42..131] == 0^{89}` (which covers ALL of `y[0..6]`), `y[6] == 0`, and `r3_42 = &k_w[1..43]`!
    // Using `g_lo = k_w[0]` (`1` control wire!) writes `Z_k[0..7]` DIRECTLY into `y[0..7]` with ZERO final swaps!
    {
        let g_lo = k_w[0];
        let p_lo = disjoint_pool(all_wires, &[&r_w[42..131], &[g_lo]]);
        b.zero_test(&[], &r_w[42..131], g_lo, &p_lo);
        let en_a = [g_lo];
        let r_42 = &r_w[0..42];
        let r3_42 = &r3_lo[0..42]; // k_w[1..43]
        let z_rec = &y[0..7];
        copy_known_low7(b, &en_a, r3_42, r_42, z_rec, all_wires);
        b.reverse(|b| horner_0clean_general_ctrl(b, &en_a, r3_42, y, r_42, prime, all_wires));
        {
            let mut va = VirtualAcc::new(r3_42);
            for _ in 0..256 { va.dbl(b, &en_a, r_42, None, all_wires); }
            va.finish(b, &en_a, all_wires);
        }
        for s_t in 0..7usize {
            for z in 0..=s_t { b.x(r_42[z]); }
            let mut cc = Vec::with_capacity(s_t + 2);
            cc.push(g_lo);
            for z in 0..=s_t { cc.push(r_42[z]); }
            b.reverse(|b| double_mod_even_iron_safe(b, &cc, &r3_42[s_t + 1..], &r_42[s_t + 1..], None, r3_42[s_t], all_wires));
            for z in 0..=s_t { b.x(r_42[z]); }
        }
        negate_mod_0clean(b, &en_a, r3_42, r_42, all_wires);
        run_shared_pingpong(b, &en_a, r3_42, r_42, 7, z_rec, all_wires);
        b.zero_test(&[], &r_w[42..131], g_lo, &p_lo);
    }

    // ---- CASE B (`r >= 2^{42}`, `r_w[42..131] != 0`): all `r_odd >= 2^{39} >> 30 * C`! ----
    let g_b = k_w[0];
    let toggle_hi_b_t = |b: &mut Builder, t_mode: usize| {
        // t_mode in 0..=3: r_w[0..t]==0, r_w[t]==1, r_w[42..131]!=0
        // t_mode == 4: r_w[0..4]==0, r_w[42..131]!=0
        for z in 0..t_mode.min(4) { b.x(r_w[z]); }
        let mut pred = Vec::with_capacity(6);
        for z in 0..t_mode.min(4) { pred.push(r_w[z]); }
        if t_mode < 4 { pred.push(r_w[t_mode]); }
        let pool = disjoint_pool(all_wires, &[&pred, &r_w[42..131], &[g_b]]);
        b.mcx_dirty(&pred, g_b, &pool);
        b.zero_test(&pred, &r_w[42..131], g_b, &pool);
        for z in 0..t_mode.min(4) { b.x(r_w[z]); }
    };

    // Subcase B-t0 (`t == 0`, `r >= 2^{127}`, `r` ODD): `tmp3 = [k_w[126], y[6], r_w[0]^1]` (`3` clean wires) + `4`-bit echo!
    // Wait: using `r_w[0]^1` as 3rd clean wire during `horner_odd_const` (`top_bits = 0`) + pingpong + echo:
    // Let's keep it EVEN SIMPLER: we can use `echo_2neg256_p_vk_odd_0clean` AFTER restoring `r_w[0]`?
    // No: during `echo_2neg256_p_vk_odd_0clean`, `tmp3[2] = r_w[0]^1` holds `Z_k[2]` (`!= 0`), so `r_w[0]` isn't `1` yet!
    // Solution: put `Z_k[2]` in `y[6]`, `Z_k[1]` in `k_w[126]`, and ONLY `Z_k[0]` in `r_w[0]^1` â€” NO, `echo` needs `r` intact!
    // Wait: during `B-t0`, `r_w[127..131] != 0` -> just use `echo_const_r_odd` (which uses `r_mid = r_w[1..131]`, NEVER reading `r_w[0]` at all!!)!
    {
        toggle_hi_b_t(b, 0);
        let en = [g_b];
        b.cx(g_b, r_w[0]); // r_w[0]: 1 -> 0 CLEAN!
        let r_mid = &r_w[1..131]; // 130 wires!
        let tmp3 = [k_w[126], y[6], r_w[0]];
        // Reverse `horner_s7_const_r_odd_fast` on `r3_lo` with `[0^7, y[7..256]]`?
        // Even cleaner: `r3_lo = (-P * Z_k) mod r`. Subtract `(-P * (2^7 * y[7..256])) mod r`:
        {
            // Reverse `horner_s7_const_r_odd_fast` with `y_zero7 = [tmp3[0], tmp3[1], tmp3[2], ...]`? No, we only have 3 zeros!
            // Instead: compute `(-P * (2^7 * y[7..256])) mod r` by reversing `short_naf` on `y[7..256]` + `7` doublings!
            // Wait: `short_naf_const_r_odd_fast` on `x = y[7..256]` (len 249) starting from `acc = 0` computes `(-P * x) mod r`.
            // Wait: if `acc` starts at `R_r` (NONZERO!), `b.reverse(short_naf)` computes:
            //   Check! Forward `short_naf(acc_0, x)`: `acc_1 = (-2^{256 + L} * acc_0) + (-P * x) mod r`!
            //   Therefore, `b.reverse(short_naf)` on `acc_1 = R_r = (-P * 2^7 * x) + (-P * z_lo)` produces:
            //     `acc_0 = -2^{-(256 + L)} * (acc_1 - (-P * x))` â€” ONLY matches if we divide `R_r` by `2^7` FIRST (`7` halvings!)!
            //   CHECK THAT!!
            //     1. `7` halvings on `r3_lo` -> `2^{-7} * R_r = (-P * x) + (-2^{-7} * P * z_lo)`!
            //     2. `b.reverse(horner_s7_const_r_odd_fast(..., x = y[7..256]))` ->
            //        `acc_0 = -2^{-(256 + 249)} * (-2^{-7} * P * z_lo) = +2^{-(256 + 256)} * P * z_lo`!!
            //     3. `256` doublings -> **`+2^{-256} * P * z_lo mod r`!!**
            //   OH!! THAT IS PURE ALGEBRAIC PERFECTION!! ZERO `0^7` NEEDED!!
            let mut va = VirtualAccConst::new(&r3_lo);
            for _ in 0..7 { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va.finish(b, &en, all_wires);
            b.reverse(|b| horner_s7_const_r_odd_fast(b, &en, &r3_lo, &y[7..256], 0, r_mid, 0, 0, all_wires));
            let mut va2 = VirtualAccConst::new(&r3_lo);
            for _ in 0..256 { va2.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va2.finish(b, &en, all_wires);
        }
        // Now `r3_lo = +z_lo * 2^{-256} * P mod r`! Negate -> `-z_lo * 2^{-256} * P mod r`:
        negate_mod_const_r_odd(b, &en, &r3_lo, r_mid, 0, 0, all_wires);
        // Jump `0 -> 16` in 2 P-steps (skips s = 1..15!) and recover HIGH 3 bits `z_lo[4..7]` into `tmp3[0..3]`:
        {
            let pool_z = disjoint_pool(all_wires, &[&r3_lo, &tmp3, &en]);
            let mut va = VirtualAccConst::new(&r3_lo);
            let step_fwd_b0 = |b: &mut Builder, va: &mut VirtualAccConst| {
                va.add1(b, &en, r_mid, 0, 0, all_wires);
                for j in (0..256usize).rev() {
                    va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) { va.sub1(b, &en, r_mid, 0, 0, all_wires); }
                    else if j == 6 { va.add1(b, &en, r_mid, 0, 0, all_wires); }
                }
            };
            let step_rev_b0 = |b: &mut Builder, va: &mut VirtualAccConst| {
                for j in 0..256usize {
                    if matches!(j, 0 | 4 | 10 | 32) { va.sub1(b, &en, r_mid, 0, 0, all_wires); }
                    else if j == 6 { va.add1(b, &en, r_mid, 0, 0, all_wires); }
                    va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires);
                }
                va.add1(b, &en, r_mid, 0, 0, all_wires);
            };
            for _ in 0..3 { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
            step_fwd_b0(b, &mut va);
            step_rev_b0(b, &mut va);
            for _ in 0..3 { va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
            b.zero_test(&en, &va.cur, tmp3[0], &pool_z);
            for s in 17..=127usize {
                if (s & 1) == 1 { step_fwd_b0(b, &mut va); } else { step_rev_b0(b, &mut va); }
                for bit in 0..3usize {
                    if (s >> (bit + 4)) & 1 != 0 {
                        b.zero_test(&en, &va.cur, tmp3[bit], &pool_z);
                    }
                }
            }
            // Now va.cur = (127 - z_lo) * P = ((127 - 16*z_hi3) - z_lo4) * P; subtract (127 - 16*z_hi3) * P:
            let apply_bit = |b: &mut Builder, va: &mut VirtualAccConst, b_idx: usize, is_add: bool| {
                let mut cc = Vec::with_capacity(2);
                cc.push(g_b);
                if b_idx >= 4 {
                    b.x(tmp3[b_idx - 4]);
                    cc.push(tmp3[b_idx - 4]);
                }
                if is_add { va.add1(b, &cc, r_mid, 0, 0, all_wires); }
                else { va.sub1(b, &cc, r_mid, 0, 0, all_wires); }
                if b_idx >= 4 { b.x(tmp3[b_idx - 4]); }
            };
            for j in 0..(256 + 7) {
                if j < 7 { apply_bit(b, &mut va, j, true); }
                if j >= 4 && j < 4 + 7 { apply_bit(b, &mut va, j - 4, true); }
                if j >= 6 && j < 6 + 7 { apply_bit(b, &mut va, j - 6, false); }
                if j >= 10 && j < 10 + 7 { apply_bit(b, &mut va, j - 10, true); }
                if j >= 32 && j < 32 + 7 { apply_bit(b, &mut va, j - 32, true); }
                if j >= 256 { apply_bit(b, &mut va, j - 256, false); }
                if j < 256 + 6 {
                    va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires);
                }
            }
            // Now va.cur = (-z_lo4) * 2^{-256 - 6} * P -> 6 doublings -> (-z_lo4) * 2^{-256} * P!
            for _ in 0..6 { va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va.finish(b, &en, all_wires);
        }
        // Negate -> +z_lo4 * 2^{-256} * P mod r, then reverse 4-bit echo -> r3_lo[0..4] = z_lo4 = Z_k[0..4]!
        negate_mod_const_r_odd(b, &en, &r3_lo, r_mid, 0, 0, all_wires);
        b.reverse(|b| echo_odd_single(b, &en, &r3_lo, r_mid, false, true, 4, all_wires));
        // Now on B-t0:
        //   r3_lo[0..4] = k_w[1..5] holds Z_k[0..4]
        //   tmp3 = [k_w[126], y[6], r_w[0]] holds Z_k[4..7]
        //   all other wires in r3_lo[4..131] = [k_w[5..126], y[0..6]] are 0!
        b.cswap(g_b, y[5], y[6]);     // y[5] = Z_k[5], y[6] = 0
        b.cswap(g_b, y[0], k_w[1]);   // y[0] = Z_k[0], k_w[1] = 0
        b.cswap(g_b, y[1], k_w[2]);   // y[1] = Z_k[1], k_w[2] = 0
        b.cswap(g_b, y[2], k_w[3]);   // y[2] = Z_k[2], k_w[3] = 0
        b.cswap(g_b, y[3], k_w[4]);   // y[3] = Z_k[3], k_w[4] = 0
        b.cswap(g_b, y[4], k_w[126]); // y[4] = Z_k[4], k_w[126] = 0
        b.cswap(g_b, y[6], r_w[0]);   // y[6] = Z_k[6], r_w[0] = 0!
        b.cx(g_b, r_w[0]);            // restore r_w[0] = 1!
        toggle_hi_b_t(b, 0);
    }

    // Subcases B-t1, B-t2, B-t3 (`t in 1..=3`, `r >= 2^{42}`, `2^t || r`):
    //   `r3_lo[0..t]` ALREADY holds `Z_k[0..t]`! PLUS `r_w[0..t]` are FREE clean zeros because `en = [g_b]`!
    //   - t = 1: `tmp = [k_w[126], y[6], r_w[0]]` (`3` bits -> `echo_bits = 3`, 7 values!)
    //   - t = 2: `tmp = [k_w[126], y[6], r_w[0], r_w[1]]` (`4` bits -> `echo_bits = 1`, 1 value!)
    //   - t = 3: `tmp = [k_w[126], y[6], r_w[0], r_w[1]]` (`4` bits -> `echo_bits = 0`, ZERO echo!)
    for t in 1..=3usize {
        toggle_hi_b_t(b, t);
        let en = [g_b];
        b.cx(g_b, r_w[t]); // flip LSB 1 -> 0 -> extra clean wire for VirtualAccConst(0, 0)!
        let r_mid = &r_w[t + 1..131]; // implicit LSB 1, len 130 - t!
        let r3_odd = &r3_lo[t..131]; // len 131 - t
        let z_lo_t = &r3_lo[0..t];   // ALREADY holds Z_k[0..t]!
        let unk_bits = 7 - t;        // 6, 5, 4
        let n_rec = (3 + t).min(unk_bits); // 4, 5, 4 -> echo_bits = 2, 0, 0!
        let echo_bits = unk_bits - n_rec;  // 2, 0, 0
        let mut tmp_v: Vec<u16> = Vec::with_capacity(n_rec);
        tmp_v.push(k_w[126]);
        tmp_v.push(y[6]);
        for j in 0..(n_rec - 2) { tmp_v.push(r_w[j]); }
        {
            let mut va = VirtualAccConst::new(r3_odd);
            for _ in 0..256 { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
            for bit_pos in (0..256usize).rev() {
                va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires);
                for j in 0..t {
                    let sh_add = 256 - t + j;
                    if bit_pos == sh_add {
                        va.add1(b, &[g_b, z_lo_t[j]], r_mid, 0, 0, all_wires);
                    }
                    if bit_pos == 32 - t + j || bit_pos == 10 - t + j || bit_pos == 4 - t + j {
                        va.sub1(b, &[g_b, z_lo_t[j]], r_mid, 0, 0, all_wires);
                    }
                    if bit_pos == 6 - t + j {
                        va.add1(b, &[g_b, z_lo_t[j]], r_mid, 0, 0, all_wires);
                    }
                }
            }
            for _ in 0..(7 - t) { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va.finish(b, &en, all_wires);
        }
        b.reverse(|b| {
            let x = &y[7..256];
            let l = x.len();
            let ext = disjoint_pool(all_wires, &[r3_odd, x, r_mid, &en]);
            let z = &ext[..33];
            let d = ext[33];
            let c_d = [g_b, d];
            let mut va = VirtualAccConst::new(r3_odd);
            for &q in x.iter().rev() { va.dbl(b, &en, r_mid, 0, 0, Some(q), false, all_wires); }
            negate_mod_const_r_odd(b, &en, &va.cur, r_mid, 0, 0, all_wires);
            for _ in 0..(256 - l) { va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
            for &q in z { va.hlv(b, &en, r_mid, 0, 0, Some(q), false, all_wires); }
            negate_mod_const_r_odd(b, &c_d, &va.cur, r_mid, 0, 0, all_wires);
            va.sub1(b, &c_d, r_mid, 0, 0, all_wires);
            extend_c_624(b, x, z, Some(d), all_wires);
            va.add1(b, &c_d, r_mid, 0, 0, all_wires);
            b.reverse(|b| extend_c_624(b, x, z, Some(d), all_wires));
            negate_mod_const_r_odd(b, &c_d, &va.cur, r_mid, 0, 0, all_wires);
            extend_c_624(b, x, z, None, all_wires);
            for &q in z.iter().rev().chain(x.iter().rev()) { va.dbl(b, &en, r_mid, 0, 0, Some(q), false, all_wires); }
            b.reverse(|b| extend_c_624(b, x, z, None, all_wires));
            va.finish(b, &en, all_wires);
        });
        {
            let mut va = VirtualAccConst::new(r3_odd);
            for _ in 0..(256 - t) { va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va.finish(b, &en, all_wires);
        }
        negate_mod_const_r_odd(b, &en, r3_odd, r_mid, 0, 0, all_wires);

        // 2. Ping-pong with exact `0 -> 2^{echo_bits}` jump to recover HIGH `n_rec` bits into `tmp_v[0..n_rec]`:
        {
            let s_max = (1usize << unk_bits) - 1;
            let pool_z = disjoint_pool(all_wires, &[r3_odd, &tmp_v, &en]);
            let mut va = VirtualAccConst::new(r3_odd);
            let step_fwd_bt = |b: &mut Builder, va: &mut VirtualAccConst| {
                va.add1(b, &en, r_mid, 0, 0, all_wires);
                for j in (0..256usize).rev() {
                    va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) { va.sub1(b, &en, r_mid, 0, 0, all_wires); }
                    else if j == 6 { va.add1(b, &en, r_mid, 0, 0, all_wires); }
                }
            };
            let step_rev_bt = |b: &mut Builder, va: &mut VirtualAccConst| {
                for j in 0..256usize {
                    if matches!(j, 0 | 4 | 10 | 32) { va.sub1(b, &en, r_mid, 0, 0, all_wires); }
                    else if j == 6 { va.add1(b, &en, r_mid, 0, 0, all_wires); }
                    va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires);
                }
                va.add1(b, &en, r_mid, 0, 0, all_wires);
            };
            let s_start = if echo_bits >= 1 {
                let s_jump = 1usize << echo_bits;
                let k_jump = echo_bits - 1;
                for _ in 0..k_jump { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
                step_fwd_bt(b, &mut va);
                step_rev_bt(b, &mut va);
                for _ in 0..k_jump { va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
                b.zero_test(&en, &va.cur, tmp_v[0], &pool_z);
                s_jump + 1
            } else {
                1usize
            };
            for s in s_start..=s_max {
                if (s & 1) == 1 { step_fwd_bt(b, &mut va); } else { step_rev_bt(b, &mut va); }
                for bit in 0..n_rec {
                    if (s >> (bit + echo_bits)) & 1 != 0 {
                        b.zero_test(&en, &va.cur, tmp_v[bit], &pool_z);
                    }
                }
            }
            let apply_bit = |b: &mut Builder, va: &mut VirtualAccConst, b_idx: usize, is_add: bool| {
                let mut cc = Vec::with_capacity(2);
                cc.push(g_b);
                if b_idx >= echo_bits {
                    b.x(tmp_v[b_idx - echo_bits]);
                    cc.push(tmp_v[b_idx - echo_bits]);
                }
                if is_add {
                    va.add1(b, &cc, r_mid, 0, 0, all_wires);
                } else {
                    va.sub1(b, &cc, r_mid, 0, 0, all_wires);
                }
                if b_idx >= echo_bits { b.x(tmp_v[b_idx - echo_bits]); }
            };
            for j in 0..(256 + unk_bits) {
                if j < unk_bits { apply_bit(b, &mut va, j, true); }
                if j >= 4 && j < 4 + unk_bits { apply_bit(b, &mut va, j - 4, true); }
                if j >= 6 && j < 6 + unk_bits { apply_bit(b, &mut va, j - 6, false); }
                if j >= 10 && j < 10 + unk_bits { apply_bit(b, &mut va, j - 10, true); }
                if j >= 32 && j < 32 + unk_bits { apply_bit(b, &mut va, j - 32, true); }
                if j >= 256 { apply_bit(b, &mut va, j - 256, false); }
                if j < 256 + unk_bits - 1 {
                    va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires);
                }
            }
            if echo_bits > 0 {
                for _ in 0..(unk_bits - 1) { va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
            }
            va.finish(b, &en, all_wires);
        }
        if echo_bits > 0 {
            negate_mod_const_r_odd(b, &en, r3_odd, r_mid, 0, 0, all_wires);
            b.reverse(|b| echo_odd_single(b, &en, r3_odd, r_mid, false, true, echo_bits, all_wires));
        }

        // Move Z_k[0..7] -> y[0..7] cleanly (and restore `r_w[0..n_rec-2]` -> `0` automatically!):
        let mut src7: Vec<u16> = Vec::with_capacity(7);
        src7.extend_from_slice(z_lo_t);
        src7.extend_from_slice(&r3_odd[0..echo_bits]);
        src7.extend_from_slice(&tmp_v);
        assert_eq!(src7.len(), 7);
        let y6_idx = t + echo_bits + 1;
        b.cswap(g_b, y[y6_idx], y[6]);
        for i in 0..7usize {
            if i == y6_idx { continue; }
            b.cswap(g_b, y[i], src7[i]);
        }
        b.cx(g_b, r_w[t]); // restore r_w[t]: 0 -> 1!
        toggle_hi_b_t(b, t);
    }

    // Subcase B-div16 (`t >= 4`, `r >= 2^{127}`, `16 | r`):
    //   `r3_lo[0..4]` (`k_w[1..5]`) ALREADY holds `Z_k[0..4]`! `tmp2 = [k_w[126], y[6]]` holds `Z_k[4..6]`, `1`-bit echo for `Z_k[6]`?
    //   Wait: `r_16 = r_w[4..131]` CAN BE EVEN (`t_16 >= 1`)!
    //   Check: if `r_16` is EVEN (`32 | r`): `r3_hi[0]` (`k_w[5]`) ALREADY holds `Z_k[4] ^ Z_k[0]` (`C^{-1} mod 32`)!
    //   Even cleaner: `r_16` has 127 bits, `r3_hi = r3_lo[4..131]` has 127 bits!
    //   Wait: we ONLY need `3` clean wires for `Z_k[4..7]`! If we put `g_b = k_w[0]`, we have `2` clean wires (`k_w[126], y[6]`)!
    //   Where is the 3rd clean wire on `16 | r && r >= 2^{127}`?
    //   On `16 | r`: `r_w[0..4]` are ALL `0`! Once `g_b == 1`, `r_w[0]` IS NOT READ by `r_16 = r_w[4..131]`, so **`r_w[0]` IS A FREE 3RD CLEAN ZERO WIRE (`tmp3 = [k_w[126], y[6], r_w[0]]`)**!!
    //   HOLD EVERYTHING!! CHECK THAT!!
    //   `r_w[0]` IS `0` WHENEVER `g_b == 1`, AND `r_16 = r_w[4..131]` NEVER TOUCHES `r_w[0]`!!
    //   SO WE HAVE ALL `3` CLEAN WIRES `[k_w[126], y[6], r_w[0]]` FOR `Z_k[4..7]` -> ZERO `echo` NEEDED!!
    {
        toggle_hi_b_t(b, 4);
        let en = [g_b];
        let r_16 = &r_w[4..131]; // 127 wires
        let r3_hi = &r3_lo[4..131]; // 127 wires (k_w[5..126] ++ y[0..6])
        let z_lo4 = &r3_lo[0..4];   // k_w[1..5] = Z_k[0..4]
        let tmp3 = [k_w[126], y[6], r_w[0]]; // ALL 3 CLEAN ZERO!
        // 1. Copy known low `min(t_16, 3)` bits of `Z_k[4..7]` from `(C^{-1} * (2^4*r3_hi + z_lo4)) >> 4`:
        //    Since `C^{-1} mod 128 = 0x31 = 1 + 16 + 32`:
        //      `(0x31 * (16*r3_hi + z_lo4)) mod 128 = 16*(r3_hi[0..3] + z_lo4[0..3] + 2*z_lo4[0..2]) + z_lo4`!
        //    So `Z_k[4..7] mod 2^{min(t_16, 3)} = (r3_hi[0..3] + z_lo4[0..3] + 2*z_lo4[0..2]) mod 2^{min(t_16, 3)}`!
        {
            let p_m = disjoint_pool(all_wires, &[&r3_hi[0..3], z_lo4]);
            b.ttk_ctrl_add(&[], &z_lo4[0..3], &r3_hi[0..3], None, &p_m);
            b.ttk_ctrl_add(&[], &z_lo4[0..2], &r3_hi[1..3], None, &p_m);
            let pool = disjoint_pool(all_wires, &[&r3_hi[0..3], &r_16[0..3], &tmp3, &en]);
            for b_idx in 0..3usize {
                for z in 0..=b_idx { b.x(r_16[z]); }
                let mut cc = Vec::with_capacity(b_idx + 3);
                cc.push(g_b);
                for z in 0..=b_idx { cc.push(r_16[z]); }
                cc.push(r3_hi[b_idx]);
                b.mcx_dirty(&cc, tmp3[b_idx], &pool);
                for z in 0..=b_idx { b.x(r_16[z]); }
            }
            b.ttk_ctrl_sub(&[], &z_lo4[0..2], &r3_hi[1..3], None, &p_m);
            b.ttk_ctrl_sub(&[], &z_lo4[0..3], &r3_hi[0..3], None, &p_m);
        }
        // 2. Reverse `horner_div16` on `r3_hi` with `z_full = [z_lo4[0..4], tmp3[0..3], y[7..256]]`:
        let mut z_full = Vec::with_capacity(256);
        z_full.extend_from_slice(z_lo4);
        z_full.extend_from_slice(&tmp3);
        z_full.extend_from_slice(&y[7..256]);
        b.reverse(|b| {
            let w_lo = r_16.len() - 1;
            let y_m = &z_full[4..4 + w_lo];
            let xor_lo = |s: &mut Builder, src: &[u16], dst: &[u16]| {
                let pool_cp = disjoint_pool(all_wires, &[r_16, src, dst, &en]);
                let pass = |s: &mut Builder| {
                    for i in 0..w_lo { s.mcx_dirty(&[g_b, r_16[i + 1], src[i]], dst[i], &pool_cp); }
                };
                pass(s);
                s.dec_dirty(&[], r_16, None, &pool_cp);
                pass(s);
                s.inc_dirty(&[], r_16, None, &pool_cp);
            };
            let add_ylo_c4 = |s: &mut Builder, reg: &[u16], is_sub: bool| {
                let pool_y = disjoint_pool(all_wires, &[reg, z_lo4]);
                for j in 0..4usize {
                    let q = z_lo4[j];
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
            short_naf_0clean_core(b, &en, r3_hi, &z_full, r_16, all_wires);
            {
                let mut va = VirtualAcc::new(r3_hi);
                for j in 0..4usize {
                    va.sub2t(b, &[g_b, z_lo4[j]], r_16, all_wires);
                    va.hlv(b, &en, r_16, None, all_wires);
                }
                va.finish(b, &en, all_wires);
            }
            let pool_y = disjoint_pool(all_wires, &[y_m]);
            mul_c_inplace_mod2m(b, y_m, &prime.c_naf, &pool_y);
            add_ylo_c4(b, y_m, false);
            adjust_even_0clean_ctrl(b, &en, r_16, r3_hi, Some(y_m), true, all_wires);
            xor_lo(b, y_m, r3_hi);
            add_ylo_c4(b, y_m, true);
            b.reverse(|s| mul_c_inplace_mod2m(s, y_m, &prime.c_naf, &pool_y));
        });
        // 3. `252` doublings (`z_true - z_full = 2^4 * delta`, `2^{-(256+256)} * 2^4 = 2^{-256-252}`!):
        {
            let mut va = VirtualAcc::new(r3_hi);
            for _ in 0..252 { va.dbl(b, &en, r_16, None, all_wires); }
            va.finish(b, &en, all_wires);
        }
        for s_t in 0..3usize {
            for z in 0..=s_t { b.x(r_16[z]); }
            let mut cc = Vec::with_capacity(s_t + 2);
            cc.push(g_b);
            for z in 0..=s_t { cc.push(r_16[z]); }
            b.reverse(|b| double_mod_even_iron_safe(b, &cc, &r3_hi[s_t + 1..], &r_16[s_t + 1..], None, r3_hi[s_t], all_wires));
            for z in 0..=s_t { b.x(r_16[z]); }
        }
        negate_mod_0clean(b, &en, r3_hi, r_16, all_wires);
        run_shared_pingpong(b, &en, r3_hi, r_16, 3, &tmp3, all_wires);
        // Move z_lo4 (`k_w[1..5]`) -> y[0..4] and tmp3 (`[k_w[126], y[6], r_w[0]]`) -> y[4..7]!
        b.cswap(g_b, y[5], y[6]); // y[5] = Z_k[5], y[6] = 0
        for i in 0..4 { b.cswap(g_b, y[i], z_lo4[i]); }
        b.cswap(g_b, y[4], k_w[126]);
        b.cswap(g_b, y[6], r_w[0]); // restores r_w[0] = 0!
        toggle_hi_b_t(b, 4);
    }
    } // end if big4_halfpp_620_enabled() else legacy

    // ---- REPAY ALL `S6a` PHASE BITS ON RESTORED `y[0..7]`! ----
    if !omit_s6a_phase_mutant {
        b.z_cond(y[6], s6a_rec.m_y6);
        let cache = k_w[0]; // clean 0 on ALL inputs!
        // Group band_bits by spec so toggle_s6a_band only runs once per band:
        let mut idx = 0usize;
        while idx < s6a_rec.band_bits.len() {
            let spec = s6a_rec.band_bits[idx].0;
            toggle_s6a_band(b, r_w, spec, cache, all_wires);
            while idx < s6a_rec.band_bits.len()
                && s6a_rec.band_bits[idx].0.t_shift == spec.t_shift
                && s6a_rec.band_bits[idx].0.hi_zero_bits == spec.hi_zero_bits
                && s6a_rec.band_bits[idx].0.top_bits == spec.top_bits
                && s6a_rec.band_bits[idx].0.top_val == spec.top_val
            {
                let (_, y_idx, mb) = s6a_rec.band_bits[idx];
                b.cz_via_dirty(cache, y[y_idx], mb, d0_ctrl);
                idx += 1;
            }
            toggle_s6a_band(b, r_w, spec, cache, all_wires);
        }
        // div16_bits:
        let p_g = disjoint_pool(all_wires, &[&r_w[0..4], &[cache]]);
        b.zero_test(&[], &r_w[0..4], cache, &p_g);
        for &(y_idx, mb) in &s6a_rec.div16_bits {
            b.cz_via_dirty(cache, y[y_idx], mb, d0_ctrl);
        }
        b.zero_test(&[], &r_w[0..4], cache, &p_g);
    }
}

