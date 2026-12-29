//! Exact `Q = 621` (`max_q <= 620`, `C = n - 1`, `n in {127, 128, 129}`) modular multiplication core (`I2`/`I10`/`Sym`).
//!
//! Computes `|r[n], Y_in[256], 0^{n-1}, pass> -> |r[n], (Y_in * r) mod P, 0^{n-1}, pass>` in `621` qubits:
//! - `n = 127` (`I2`):  `r[127]`, `y[256]`, `clean[126]`, `pass[112]` (`621` qubits, `255` cl bits)
//! - `n = 128` (`Sym`): `r[128]`, `y[256]`, `clean[127]`, `pass[110]` (`621` qubits, `257` cl bits)
//! - `n = 129` (`I10`): `r[129]`, `y[256]`, `clean[128]`, `pass[108]` (`621` qubits, `259` cl bits)
//!
//! Three-band architecture using `C = n - 1` clean wires:
//! - **Step 1 (`M1_621`):**
//!   - Regime B (`r[n-1] == 1`): 0-clean folded `pack_reduced_folded` (`256` steps, exact identity on Regime A)
//!     -> LSB separation (`P_st2_hi`) -> `+k[0]*C` -> `Hmr(k[0] -> m_b0)` -> clean unfold -> `+(2*k_hi)*C`.
//!   - Regime A (`r[n-1] == 0`): controlled `n-1`-bit `M1_0clean` (`k_lo` in `clean[0..n-1]`; on `A-Lo`, `clean[n-2] === 0`!).
//!   - Synchronized `Hmr(clean[0..n-1] -> m_shared[0..n-1])` (uses only `n` live bits across all 3 bands!).
//! - **Step 2 + 3 (`A-Lo`: `r < 2^{n-2}`):** `n_lo2 = n - 2` `ymask` repayment (`h0 = clean[n-2] === 0`),
//!   with 3x UNCONTROLLED `relay_only` and 2-control gated small chunks (`m_bit1` dead after Step 3).
//! - **Step 4 (`A-Hi U B`: `r >= 2^{n-2}`):** `divide_reduced_621_r32` -> unconditional 2-cache `Walk #1` ->
//!   6-case `S4` (`B5b/B5a/B4a/B3a/B2/B1`, splitting odd `r'` via 2-LSB echo vs even `r'` via `r_half`) ->
//!   unconditional `Walk #2` -> `S5.1 + Z(k, m_b0/m_shared) + rev(S5.1)` -> exact reverse!

use super::div_622::{
    adjust_even_0clean_ctrl, adjust_even_0clean_top1_ctrl, all_wires_without, asym_0fire_no_ov,
    double_mod_0clean_top1, double_mod_const_0clean_top1, double_mod_even_iron_safe_top1,
    double_mod_odd_only_0clean_top1, emit_controlled,
    horner_masked_ge4_0clean_ctrl, negate_mod_0clean, negate_mod_0clean_top1, pack_reduced_0clean,
    short_naf_0clean_top1_core, VirtualAcc,
};
use super::*;

// =========================================================================
// 1. SHARED Q=621 HELPERS (REUSED BY `div_p0b_621.rs`)
// =========================================================================

/// Exact `divide_reduced` for `empty = true`, `hi.len() == n - 1`, `div >= 32`:
/// performs 5 zero-gate shifts for `j = 1..=5` (since `Q_r < 2^{steps - 5}`), freeing 4 clean wires
/// `[c_step, f1, f2, f3]` and returning `lo` of length `steps - 5` (`251`) and `hi` of length `n` (`R_r`)!
pub(super) fn divide_reduced_621_r32(
    b: &mut Builder,
    div: &[u16],
    lo: &mut Vec<u16>,
    hi: &mut Vec<u16>,
) -> [u16; 4] {
    let n = div.len();
    let steps = lo.len();
    assert!(n >= 10 && hi.len() == n - 1 && steps >= n);
    let flags = hi.clone(); // len n - 1; indices 0..n-1
    let flag = |b: &mut Builder, j: usize| {
        // j in 6..n => n - j in 1..=n-6 (leaves flags[0] === 0 clean and flags[n-5..n-1] untouched!)
        let t = flags[n - j];
        b.cx(div[j], t);
        if j + 1 < n {
            let h = flags[n - 1 - j];
            b.cx(h, t);
            b.ccx(div[j], h, t);
        }
    };
    for j in (6..n).rev() {
        flag(b, j);
    }
    let f3 = hi.pop().unwrap();
    let f2 = hi.pop().unwrap();
    let f1 = hi.pop().unwrap();
    let mut clean = hi.pop().unwrap();
    assert_eq!(hi.len(), n - 5);
    for _ in 0..5 {
        hi.insert(0, lo.pop().unwrap());
    }
    assert_eq!(hi.len(), n);
    assert_eq!(lo.len(), steps - 5);

    for j in 6..=steps {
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

/// Multi-control CSWAP(ctrls, a, bw) via 2 CX + 1 mcx_dirty (0 clean wires).
pub(super) fn mcswap(b: &mut Builder, ctrls: &[u16], a: u16, bw: u16, all: &[u16]) {
    if a == bw {
        return;
    }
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
}

/// 2-control dirty-loan `CCZ(c1, c2, q, m)` using 2 dirty wires `(d0, d1)`.
pub(super) fn ccz_via_dirty2(b: &mut Builder, c1: u16, c2: u16, q: u16, m: u16, d0: u16, d1: u16) {
    debug_assert!(c1 != c2 && d0 != c1 && d0 != c2 && d0 != q && d1 != c1 && d1 != c2 && d1 != q && d0 != d1);
    b.ccx(c1, c2, d0);
    b.cz_via_dirty(d0, q, m, d1);
    b.ccx(c1, c2, d0);
    b.cz_via_dirty(d0, q, m, d1);
}

/// Emits a pure `{X, CX, CCX}` sub-circuit controlled on `c1 & c2 == 1` using 2 dirty loans `(d0, d1)`.
pub(super) fn emit_controlled2(b: &mut Builder, c1: u16, c2: u16, d0: u16, d1: u16, sub_rows: &[Row]) {
    let pool1 = [d0];
    let pool2 = [d0, d1];
    for &row in sub_rows {
        match row[0] {
            6 => b.ccx(c1, c2, row[1]),
            8 => b.mcx_dirty(&[c1, c2, row[1]], row[2], &pool1),
            13 => b.mcx_dirty(&[c1, c2, row[1], row[2]], row[3], &pool2),
            other => panic!("emit_controlled2 unexpected opcode {other}"),
        }
    }
}

/// Emits a marked stream where spans inside `[1, 0xE001, _, _] .. [1, 0xE002, _, _]` are emitted
/// controlled on `c1 & c2 == 1` via `emit_controlled2`, and unmarked spans are emitted UNCONTROLLED!
fn emit_marked_gated2(b: &mut Builder, c1: u16, c2: u16, d0: u16, d1: u16, marked_rows: &[Row]) {
    let mut gated = false;
    let mut gbuf: Vec<Row> = Vec::new();
    for &row in marked_rows {
        if row[0] == 1 && row[1] == 0xE001 {
            assert!(!gated, "emit_marked_gated2: nested 0xE001");
            gated = true;
            gbuf.clear();
        } else if row[0] == 1 && row[1] == 0xE002 {
            assert!(gated, "emit_marked_gated2: unmatched 0xE002");
            emit_controlled2(b, c1, c2, d0, d1, &gbuf);
            gbuf.clear();
            gated = false;
        } else if gated {
            gbuf.push(row);
        } else {
            b.rows.push(row);
        }
    }
    assert!(!gated, "emit_marked_gated2: unclosed 0xE001");
}

/// Emits a `{X, CX, CCX, Z(cl_bit)}` sub-circuit controlled on `c1 & c2 == 1` using 2 dirty loans `(d0, d1)`.
fn emit_controlled2_with_z(b: &mut Builder, c1: u16, c2: u16, d0: u16, d1: u16, sub_rows: &[Row]) {
    let mut span_start = 0usize;
    for (i, &row) in sub_rows.iter().enumerate() {
        if row[0] == 7 {
            if span_start < i {
                emit_controlled2(b, c1, c2, d0, d1, &sub_rows[span_start..i]);
            }
            ccz_via_dirty2(b, c1, c2, row[1], row[2], d0, d1);
            span_start = i + 1;
        }
    }
    if span_start < sub_rows.len() {
        emit_controlled2(b, c1, c2, d0, d1, &sub_rows[span_start..]);
    }
}

/// Replays a diagonal phase sub-circuit gating ONLY classical-Z rows `[7, q, m, NONE]` on `c1 & c2 == 1`.
fn emit_phase_gated2(b: &mut Builder, c1: u16, c2: u16, d0: u16, d1: u16, sub_rows: &[Row]) {
    for &row in sub_rows {
        assert_ne!(row[0], 9, "emit_phase_gated2 requires no ungated CZ rows");
        if row[0] == 7 {
            ccz_via_dirty2(b, c1, c2, row[1], row[2], d0, d1);
        } else {
            b.rows.push(row);
        }
    }
}

/// Exact 0-clean-wire 1-step folded restoring division on `2m + 2` wires `(a[m], bv[m], tag, l_bit)`:
/// - On Regime A (`tag == 0, bv == 0`): exact identity!
/// - On Regime B (`encode_regb(r, rem)`): maps `(encode_regb(r, rem), L_in) -> (encode_regb(r, (2*rem + L_in) mod r), q_out)`!
pub(super) fn step_div_folded(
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

    // Step 1a: if tag == 1: rot_left_1([l_bit, bv[0..m]])
    {
        let mut arr_b = Vec::with_capacity(m + 1);
        arr_b.push(l_bit);
        arr_b.extend_from_slice(bv);
        b.rot_left(&[tag], &arr_b, 1, &pool);
    }

    // Step 1b: if (!tag && bv != 0): rot_left_1([l_bit, a[0..m]]) via 2 dirty-controlled involutions!
    {
        let mut arr_a = Vec::with_capacity(m + 1);
        arr_a.push(l_bit);
        arr_a.extend_from_slice(a);
        let toggle_st2 = |b: &mut Builder| {
            b.x(tag);
            b.cx(tag, d);
            b.zero_test(&[tag], bv, d, p_rest);
            b.x(tag);
        };
        let rev_prefix = |b: &mut Builder| {
            for i in 0..(m / 2) {
                b.cswap(d, arr_a[i], arr_a[m - 1 - i]);
            }
        };
        let rev_all = |b: &mut Builder| {
            for i in 0..((m + 1) / 2) {
                b.cswap(d, arr_a[i], arr_a[m - i]);
            }
        };
        toggle_st2(b);
        rev_prefix(b);
        toggle_st2(b);
        rev_prefix(b);

        toggle_st2(b);
        rev_all(b);
        toggle_st2(b);
        rev_all(b);
    }

    // Step 2: if (!tag && bv != 0): if (a >= bv): l_bit ^= 1; a = (a - bv) mod 2^m
    {
        b.x(tag);
        let toggle_st2 = |b: &mut Builder| {
            b.cx(tag, d);
            b.zero_test(&[tag], bv, d, p_rest);
        };
        toggle_st2(b);
        b.cx(d, l_bit);
        b.ttk_gt(&[d], bv, a, l_bit, p_rest);
        toggle_st2(b);
        b.cx(d, l_bit);
        b.ttk_gt(&[d], bv, a, l_bit, p_rest);

        // a -= bv mod 2^m (exact identity when bv == 0!)
        b.ttk_ctrl_sub(&[tag], bv, a, None, &pool);
        b.x(tag);
    }

    // Step 3: if (tag == 1 && l_bit == 1): bv = (bv - a) mod 2^m
    b.ttk_ctrl_sub(&[tag, l_bit], a, bv, None, &pool);

    // Step 4: Mirror involution: if (tag == l_bit) && (a + bv >= 2^m): swap(a, bv); tag ^= 1; l_bit ^= 1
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

    // Step 5: if (!tag && !l_bit && bv != 0): a = (a + bv) mod 2^m (exact identity when bv == 0!)
    b.x(tag);
    b.x(l_bit);
    b.ttk_ctrl_add(&[tag, l_bit], bv, a, None, &pool);
    b.x(l_bit);
    b.x(tag);
}

/// Exact inverse of `step_div_folded` (`pack_reduced_folded` 1-step).
pub(super) fn step_pack_folded(
    b: &mut Builder,
    a: &[u16],
    bv: &[u16],
    tag: u16,
    q_bit: u16,
    all_wires: &[u16],
) {
    b.reverse(|b| step_div_folded(b, a, bv, tag, q_bit, all_wires));
}

/// Helper: exact `0`-clean `M1` on `(r_sub, y, k_sub)` with permutation restore back into `(y, k_sub)`.
pub(super) fn emit_m1_0clean_inplace(
    b: &mut Builder,
    r_sub: &[u16],
    y: &[u16],
    k_sub: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let mut c_val: i128 = 0;
    for &(sh, is_neg) in &prime.c_naf {
        if is_neg { c_val -= 1i128 << sh; } else { c_val += 1i128 << sh; }
    }
    let c_u128 = c_val as u128;
    let c_bits: Vec<usize> = (0..128).filter(|&i| (c_u128 >> i) & 1 != 0).collect();

    let mut y_cur: Vec<u16> = y.to_vec();
    let mut k_cur: Vec<u16> = k_sub.to_vec();
    pack_reduced_0clean(b, r_sub, &mut y_cur, &mut k_cur);
    for &sh in c_bits.iter().rev() {
        asym_0fire_no_ov(b, &k_cur, &y_cur, sh, false, all_wires);
    }
    let mut cur = Vec::with_capacity(y.len() + k_sub.len());
    cur.extend_from_slice(&y_cur);
    cur.extend_from_slice(&k_cur);
    let mut tgt = Vec::with_capacity(y.len() + k_sub.len());
    tgt.extend_from_slice(y);
    tgt.extend_from_slice(k_sub);
    emit_perm_swaps(b, &cur, &tgt);
}

// =========================================================================
// 2. STEP 4 PRIMITIVES: 1-LSB (B4a/B5a), 2-LSB ODD (B1/B2/B3a), EVEN HALF (B1/B2/B3a)
// =========================================================================

/// Pillar A4.3 compile-time default-on switch: Half-PP `uncompute_2lsb_odd_top1` in `I2_620` (`mul_p0b_621`).
pub const LEVER_BIG4_N125_HALFPP: bool = true;
/// Runtime override (`0` = env/default, `1` = force OFF reproducing parent, `2` = force ON).
pub static BIG4_N125_HALFPP_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
/// Fault-injection break control: `0` = exact, `1` = skip `uncompute_2lsb` Half-PP in `mul_p0b_621`.
pub static DEV_BIG4_N125_HALFPP_BREAK: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[inline]
pub fn big4_n125_halfpp_enabled() -> bool {
    match BIG4_N125_HALFPP_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    match std::env::var("DEV_BIG4_N125_HALFPP").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => LEVER_BIG4_N125_HALFPP,
    }
}

#[inline]
pub fn big4_n125_halfpp_break() -> u8 {
    let r = DEV_BIG4_N125_HALFPP_BREAK.load(std::sync::atomic::Ordering::Relaxed);
    if r != 0 { return r; }
    std::env::var("DEV_BIG4_N125_HALFPP_BREAK").ok().and_then(|s| s.trim().parse().ok()).unwrap_or(0)
}

/// 5-echo unitary on `acc` (len `w`, implicit `r'[w-1] === 1`):
/// maps `2^t * 1 -> 2^t * (+2^{-256} * P) mod r'` and `0 -> 0`.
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
    let mut va = VirtualAcc::new(acc);
    let add_u = |b: &mut Builder, va: &VirtualAcc, cc: &[u16]| {
        if odd_only { va.add1_odd_top1(b, cc, m_lo, all_wires); }
        else { va.add2t_top1(b, cc, m_lo, all_wires); }
    };
    let sub_u = |b: &mut Builder, va: &VirtualAcc, cc: &[u16]| {
        if odd_only { va.sub1_odd_top1(b, cc, m_lo, all_wires); }
        else { va.sub2t_top1(b, cc, m_lo, all_wires); }
    };
    let rev_doub = |b: &mut Builder, va: &mut VirtualAcc, k: usize| {
        for _ in 0..k {
            if odd_only { va.hlv_odd_top1(b, ctrls, m_lo, None, false, all_wires); }
            else { va.hlv_top1(b, ctrls, m_lo, None, all_wires); }
        }
    };
    let echo_sub_from_1 = |b: &mut Builder, va: &VirtualAcc| {
        let toggle_p = |b: &mut Builder| {
            b.mcx_dirty(ctrls, d, p_z);
            b.zero_test(ctrls, &va.cur, d, p_z);
            sub_u(b, va, ctrls);
            b.zero_test(ctrls, &va.cur, d, p_z);
            add_u(b, va, ctrls);
        };
        let inv_1 = |b: &mut Builder| {
            negate_mod_0clean_top1(b, &cc_d, &va.cur, m_lo, all_wires);
            add_u(b, va, &cc_d);
        };
        toggle_p(b);
        inv_1(b);
        toggle_p(b);
        inv_1(b);
    };
    if super::div_620::big4_echo_6mcx_enabled() && odd_only && acc.len() >= 34 {
        let mut cc_u = Vec::with_capacity(ctrls.len() + 1);
        cc_u.extend_from_slice(ctrls);
        cc_u.push(acc[0]);
        let bits_c: &[usize] = if super::div_620::big4_echo_6mcx_break() == 1 { &[4, 6, 7, 8, 9] } else { &[4, 6, 7, 8, 9, 32] };
        let mut excl: Vec<u16> = Vec::with_capacity(cc_u.len() + bits_c.len());
        excl.extend_from_slice(&cc_u);
        for &bit in bits_c { excl.push(acc[bit]); }
        let pool_u = disjoint_pool(all_wires, &[&excl]);
        for &bit in bits_c { b.mcx_dirty(&cc_u, acc[bit], &pool_u); }
        rev_doub(b, &mut va, 256);
    } else {
        rev_doub(b, &mut va, 4);
        negate_mod_0clean_top1(b, ctrls, &va.cur, m_lo, all_wires);
        echo_sub_from_1(b, &va);
        rev_doub(b, &mut va, 2);
        echo_sub_from_1(b, &va);
        rev_doub(b, &mut va, 4);
        echo_sub_from_1(b, &va);
        rev_doub(b, &mut va, 22);
        negate_mod_0clean_top1(b, ctrls, &va.cur, m_lo, all_wires);
        echo_sub_from_1(b, &va);
        rev_doub(b, &mut va, 224);
    }
    echo_sub_from_1(b, &va);
    va.finish(b, ctrls, all_wires);
}

/// Even-`r'` low-bit fill for `u_pos = 2 * u_hi + 1` on `acc` (len `w`, `r' = m_lo + 2^{w-1}`).
fn even_fill_lsb_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    u_hi: &[u16],
    m_lo: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w = acc.len();
    assert_eq!(m_lo.len(), w - 1);
    assert_eq!(u_hi.len(), w - 2);
    let pool_u = disjoint_pool(all_wires, &[u_hi]);
    mul_c_inplace_mod2m(b, u_hi, &prime.c_naf, &pool_u);
    b.inc_dirty(&[], &u_hi[31..], None, &pool_u);
    b.inc_dirty(&[], &u_hi[9..], None, &pool_u);
    b.dec_dirty(&[], &u_hi[5..], None, &pool_u);
    b.inc_dirty(&[], &u_hi[3..], None, &pool_u);

    let mut bits_pad = Vec::with_capacity(w - 1);
    bits_pad.push(m_lo[0]);
    bits_pad.extend_from_slice(u_hi);
    adjust_even_0clean_top1_ctrl(b, ctrls, m_lo, acc, Some(&bits_pad), true, all_wires);

    {
        let pool_cp = disjoint_pool(all_wires, &[acc, m_lo, u_hi, ctrls]);
        b.x(m_lo[0]);
        let mut cc0 = Vec::with_capacity(ctrls.len() + 1);
        cc0.extend_from_slice(ctrls);
        cc0.push(m_lo[0]);
        b.mcx_dirty(&cc0, acc[0], &pool_cp);
        b.x(m_lo[0]);
        let copy_mask = |b: &mut Builder| {
            for i in 1..(w - 2) {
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

    b.dec_dirty(&[], &u_hi[3..], None, &pool_u);
    b.inc_dirty(&[], &u_hi[5..], None, &pool_u);
    b.dec_dirty(&[], &u_hi[9..], None, &pool_u);
    b.dec_dirty(&[], &u_hi[31..], None, &pool_u);
    b.reverse(|b| mul_c_inplace_mod2m(b, u_hi, &prime.c_naf, &pool_u));
}

/// Native-controlled 1-LSB Horner (`B5a` & `B4a`): consumes `u_lsb` into `acc[w-1]`.
pub(super) fn horner_consume_lsb_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    c: &[u16],
    u_hi: &[u16],
    u_lsb: u16,
    m_lo: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w = c.len() + 1;
    let l = u_hi.len();
    assert!(w >= 36 && m_lo.len() == w - 1 && l == w - 2);
    let mut acc: Vec<u16> = Vec::with_capacity(w);
    acc.extend_from_slice(c);
    acc.push(u_lsb);

    {
        let pool_fb = disjoint_pool(all_wires, &[m_lo, &acc, ctrls]);
        let mut cc_u = Vec::with_capacity(ctrls.len() + 1);
        cc_u.extend_from_slice(ctrls);
        cc_u.push(u_lsb);
        first_bit_624(b, m_lo, &acc[..w - 1], true, &cc_u, pool_fb[0], &pool_fb[1..]);
        first_bit_624(b, m_lo, &acc[..w - 1], false, ctrls, u_lsb, &pool_fb[1..]);
    }
    echo_2neg256_p_top1(b, ctrls, &acc, m_lo, false, all_wires);
    {
        let mut va = VirtualAcc::new(&acc);
        for _ in 0..(l + 1) { va.hlv_top1(b, ctrls, m_lo, None, all_wires); }
        va.finish(b, ctrls, all_wires);
    }
    short_naf_0clean_top1_core(b, ctrls, &acc, u_hi, m_lo, all_wires);
    double_mod_0clean_top1(b, ctrls, &acc, m_lo, None, all_wires);
    even_fill_lsb_top1_ctrl(b, ctrls, &acc, u_hi, m_lo, prime, all_wires);
}

/// Exact inverse of `horner_consume_lsb_top1_ctrl` for `k_hmr in {1, 2}` (`B5a = 1`, `B4a = 2`).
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
    let k_bits = k_hmr + 1; // 2 (B5a), 3 (B4a), or 4 (B2/B3a)
    let w = c.len() + 1;
    let l = u_hi.len();
    assert!(w >= 36 && m_lo.len() == w - 1 && l == w - 2);
    let mut acc: Vec<u16> = Vec::with_capacity(w);
    acc.extend_from_slice(c);
    acc.push(u_lsb);

    // 1. Copy known u_pos[1..min(t, k_bits)] directly from W_1[1..min(t, k_bits)] (C === 1 mod 16!):
    {
        let pool = disjoint_pool(all_wires, &[&acc, m_lo, u_hi, ctrls]);
        for b_idx in 1..k_bits {
            for z in 0..=b_idx { b.x(m_lo[z]); }
            let mut cc = Vec::with_capacity(ctrls.len() + b_idx + 2);
            cc.extend_from_slice(ctrls);
            for z in 0..=b_idx { cc.push(m_lo[z]); }
            cc.push(acc[b_idx]);
            b.mcx_dirty(&cc, u_hi[b_idx - 1], &pool);
            for z in 0..=b_idx { b.x(m_lo[z]); }
        }
    }

    // 2. Exact reverse of Steps 6, 5, 4, 3:
    b.reverse(|b| even_fill_lsb_top1_ctrl(b, ctrls, &acc, u_hi, m_lo, prime, all_wires));
    b.reverse(|b| double_mod_0clean_top1(b, ctrls, &acc, m_lo, None, all_wires));
    b.reverse(|b| short_naf_0clean_top1_core(b, ctrls, &acc, u_hi, m_lo, all_wires));
    {
        let mut va_l = VirtualAcc::new(&acc);
        for _ in 0..(l + 1) {
            va_l.dbl_top1(b, ctrls, m_lo, None, all_wires);
        }
        va_l.finish(b, ctrls, all_wires);
    }

    let add_2t_top1 = |b: &mut Builder, cc: &[u16]| {
        b.reverse(|b| double_mod_0clean_top1(b, cc, &acc, m_lo, None, all_wires));
        double_mod_const_0clean_top1(b, cc, &acc, m_lo, true, all_wires);
    };
    let _sub_2t_top1 = |b: &mut Builder, cc: &[u16]| {
        b.reverse(|b| add_2t_top1(b, cc));
    };
    let add_1_odd_top1 = |b: &mut Builder, cc: &[u16], a: &[u16], m: &[u16]| {
        b.reverse(|b| double_mod_odd_only_0clean_top1(b, cc, a, m, None, false, all_wires));
        double_mod_odd_only_0clean_top1(b, cc, a, m, None, true, all_wires);
    };
    let sub_1_odd_top1 = |b: &mut Builder, cc: &[u16], a: &[u16], m: &[u16]| {
        b.reverse(|b| add_1_odd_top1(b, cc, a, m));
    };

    negate_mod_0clean_top1(b, ctrls, &acc, m_lo, all_wires);

    if w >= 39 && k_hmr >= 2 && big4_n125_halfpp_enabled() {
        let brk = big4_n125_halfpp_break();
        // A5.3 (t == 0, odd r'): Half-PP Top1 (`n_unk = k_bits, n_rec = k_hmr, e_bits = 1`)!
        {
            let mut cc_odd = Vec::with_capacity(ctrls.len() + 1);
            cc_odd.extend_from_slice(ctrls);
            cc_odd.push(m_lo[0]);
            if brk != 3 {
                super::div_620::solve_single_t_odd_halfpp_top1_pub(
                    b, &cc_odd, &acc, &m_lo[1..], k_bits, &u_hi[..k_hmr], all_wires,
                );
            }
            mcswap(b, &cc_odd, acc[0], u_lsb, all_wires);
            for i in 0..k_hmr {
                mcswap(b, &cc_odd, acc[1 + i], u_hi[i], all_wires);
            }
        }
        // A5.3 (t >= 1, even r'): acc[0]==0, so operate on &acc[1..w] mod m_half=&m_lo[1..w-1] (disjoint from flipped m_lo[0]!)
        // + 257 hlv_top1 (cancels 2^{-256} and 1 factor of 2), then t-1 even halvings -> acc[t..w] = -u_tail * 2^{-256} * P mod r_odd!
        {
            b.x(m_lo[0]);
            let mut cc_ev = Vec::with_capacity(ctrls.len() + 1);
            cc_ev.extend_from_slice(ctrls);
            cc_ev.push(m_lo[0]);
            let m_half_ev = &m_lo[1..w - 1];
            {
                let mut va = VirtualAcc::new(&acc[1..w]);
                va.add2t_top1(b, &cc_ev, m_half_ev, all_wires);
                for j in (0..256usize).rev() {
                    va.dbl_top1(b, &cc_ev, m_half_ev, None, all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) { va.sub2t_top1(b, &cc_ev, m_half_ev, all_wires); }
                    else if j == 6 { va.add2t_top1(b, &cc_ev, m_half_ev, all_wires); }
                }
                for _ in 0..257usize {
                    va.hlv_top1(b, &cc_ev, m_half_ev, None, all_wires);
                }
                va.finish(b, &cc_ev, all_wires);
            }
            if k_bits >= 3 {
                b.x(m_lo[1]);
                let mut cc2 = cc_ev.clone();
                cc2.push(m_lo[1]);
                b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc2, &acc[2..w], &m_lo[2..w - 1], None, acc[1], all_wires));
                if k_bits >= 4 {
                    b.x(m_lo[2]);
                    let mut cc3 = cc2.clone();
                    cc3.push(m_lo[2]);
                    b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc3, &acc[3..w], &m_lo[3..w - 1], None, acc[2], all_wires));
                    b.x(m_lo[2]);
                }
                b.x(m_lo[1]);
            }
            b.x(m_lo[0]);
            // Now for each t in 1..k_bits: acc[t..w] = -u_tail * 2^{-256} * P mod r_odd_t!
            for t in 1..k_bits {
                let n_unk = k_bits - t;
                for z in 0..t { b.x(m_lo[z]); }
                let mut cc_t = Vec::with_capacity(ctrls.len() + t + 1);
                cc_t.extend_from_slice(ctrls);
                for z in 0..=t { cc_t.push(m_lo[z]); }
                if brk != 4 {
                    super::div_620::solve_single_t_odd_halfpp_top1_pub(
                        b, &cc_t, &acc[t..], &m_lo[t + 1..], n_unk, &u_hi[t - 1..k_hmr], all_wires,
                    );
                }
                for i in 0..n_unk {
                    mcswap(b, &cc_t, acc[t + i], u_hi[t - 1 + i], all_wires);
                }
                for z in 0..t { b.x(m_lo[z]); }
            }
            b.x(m_lo[0]);
            let pool_ev = disjoint_pool(all_wires, &[&cc_ev, &[u_lsb]]);
            b.mcx_dirty(&cc_ev, u_lsb, &pool_ev);
            b.x(m_lo[0]);
        }
        return;
    }

    let step_fwd_all = |b: &mut Builder| {
        let mut va = VirtualAcc::new(&acc);
        va.add2t_top1(b, ctrls, m_lo, all_wires);
        for j in (0..256usize).rev() {
            va.dbl_top1(b, ctrls, m_lo, None, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { va.sub2t_top1(b, ctrls, m_lo, all_wires); }
            else if j == 6 { va.add2t_top1(b, ctrls, m_lo, all_wires); }
        }
        va.finish(b, ctrls, all_wires);
    };
    let step_fwd_odd = |b: &mut Builder, extra: &[u16], a: &[u16], m: &[u16]| {
        let mut cc = Vec::with_capacity(ctrls.len() + extra.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(extra);
        let mut va = VirtualAcc::new(a);
        va.add1_odd_top1(b, &cc, m, all_wires);
        for j in (0..256usize).rev() {
            va.dbl_odd_top1(b, &cc, m, None, false, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { va.sub1_odd_top1(b, &cc, m, all_wires); }
            else if j == 6 { va.add1_odd_top1(b, &cc, m, all_wires); }
        }
        va.finish(b, &cc, all_wires);
    };
    let step_rev_odd = |b: &mut Builder, extra: &[u16], a: &[u16], m: &[u16]| {
        let mut cc = Vec::with_capacity(ctrls.len() + extra.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(extra);
        let mut va = VirtualAcc::new(a);
        for j in 0..256usize {
            if matches!(j, 0 | 4 | 10 | 32) { va.sub1_odd_top1(b, &cc, m, all_wires); }
            else if j == 6 { va.add1_odd_top1(b, &cc, m, all_wires); }
            va.hlv_odd_top1(b, &cc, m, None, false, all_wires);
        }
        va.add1_odd_top1(b, &cc, m, all_wires);
        va.finish(b, &cc, all_wires);
    };

    step_fwd_all(b);
    {
        b.x(m_lo[0]);
        let mut cc_ev = Vec::with_capacity(ctrls.len() + 1);
        cc_ev.extend_from_slice(ctrls);
        cc_ev.push(m_lo[0]);
        b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc_ev, &acc[1..w], &m_lo[1..w - 1], None, acc[0], all_wires));
        if k_bits >= 3 {
            b.x(m_lo[1]);
            let mut cc2 = cc_ev.clone();
            cc2.push(m_lo[1]);
            b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc2, &acc[2..w], &m_lo[2..w - 1], None, acc[1], all_wires));
            if k_bits >= 4 {
                b.x(m_lo[2]);
                let mut cc3 = cc2.clone();
                cc3.push(m_lo[2]);
                b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc3, &acc[3..w], &m_lo[3..w - 1], None, acc[2], all_wires));
                b.x(m_lo[2]);
            }
            b.x(m_lo[1]);
        }
        b.x(m_lo[0]);
    }

    let add_unit_slices_lsb = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_add: bool| {
        let s_ev = s_cur - 1;
        for t in 0..k_bits {
            if t > 0 && s_ev > (1usize << (k_bits - t)) - 1 { continue; }
            for z in 0..t { b.x(m_lo[z]); }
            let mut cc = Vec::with_capacity(ctrls.len() + t + 1);
            cc.extend_from_slice(ctrls);
            for z in 0..=t { cc.push(m_lo[z]); }
            if is_add {
                b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &m_lo[t..], None, false, all_wires));
                super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &m_lo[t..], None, true, all_wires);
            } else {
                b.reverse(|b| {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &m_lo[t..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &m_lo[t..], None, true, all_wires);
                });
            }
            for z in 0..t { b.x(m_lo[z]); }
        }
    };
    let step_fwd_shared_lsb = |b: &mut Builder, s_cur: usize| {
        let mut va = VirtualAcc::new(&acc);
        add_unit_slices_lsb(b, &va.cur, s_cur, true);
        for j in (0..256usize).rev() {
            va.dbl_top1(b, ctrls, m_lo, None, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { add_unit_slices_lsb(b, &va.cur, s_cur, false); }
            else if j == 6 { add_unit_slices_lsb(b, &va.cur, s_cur, true); }
        }
        va.finish(b, ctrls, all_wires);
    };
    let step_rev_shared_lsb = |b: &mut Builder, s_cur: usize| {
        let mut va = VirtualAcc::new(&acc);
        for j in 0..256usize {
            if matches!(j, 0 | 4 | 10 | 32) { add_unit_slices_lsb(b, &va.cur, s_cur, false); }
            else if j == 6 { add_unit_slices_lsb(b, &va.cur, s_cur, true); }
            va.hlv_top1(b, ctrls, m_lo, None, all_wires);
        }
        add_unit_slices_lsb(b, &va.cur, s_cur, true);
        va.finish(b, ctrls, all_wires);
    };

    let s_max = (1usize << k_bits) - 1; // 3, 7, or 15
    let use_shared = k_bits >= 3;
    let s_shared_end = (1usize << (k_bits - 1)) + 1; // 5 or 9 (odd -> brings ALL t in 1..k_bits to `* P`!)
    let pool_z = disjoint_pool(all_wires, &[&acc, &m_lo[..k_bits], &u_hi[..k_hmr], ctrls]);
    for s in 2..=s_max {
        let odd_s = (s & 1) == 1;
        let s_ev = s - 1;
        if use_shared {
            if s <= s_shared_end {
                if odd_s { step_fwd_shared_lsb(b, s); } else { step_rev_shared_lsb(b, s); }
            } else {
                if odd_s { step_fwd_odd(b, &[m_lo[0]], &acc, m_lo); }
                else { step_rev_odd(b, &[m_lo[0]], &acc, m_lo); }
            }
        } else {
            if odd_s { step_fwd_odd(b, &[m_lo[0]], &acc, m_lo); }
            else { step_rev_odd(b, &[m_lo[0]], &acc, m_lo); }
            for t in 1..k_bits {
                let max_ev = (1usize << (k_bits - t)) - 1;
                if s_ev > max_ev { continue; }
                for z in 0..t { b.x(m_lo[z]); }
                let mut extra = Vec::with_capacity(t + 1);
                for z in 0..=t { extra.push(m_lo[z]); }
                if odd_s { step_fwd_odd(b, &extra, &acc[t..], &m_lo[t..]); }
                else { step_rev_odd(b, &extra, &acc[t..], &m_lo[t..]); }
                for z in 0..t { b.x(m_lo[z]); }
            }
        }

        // t == 0 zero-tests:
        {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(m_lo[0]);
            for bit in 0..k_hmr {
                if (s >> (bit + 1)) & 1 != 0 {
                    b.zero_test(&cc, &acc, u_hi[bit], &pool_z);
                }
            }
        }
        // t in 1..k_bits zero-tests:
        for t in 1..k_bits {
            let n_unk = k_bits - t;
            let max_ev = (1usize << n_unk) - 1;
            if s_ev > max_ev { continue; }
            for z in 0..t { b.x(m_lo[z]); }
            let mut cc = Vec::with_capacity(ctrls.len() + t + 1);
            cc.extend_from_slice(ctrls);
            for z in 0..=t { cc.push(m_lo[z]); }
            for bit in 0..n_unk {
                if (s_ev >> bit) & 1 != 0 {
                    b.zero_test(&cc, &acc, u_hi[(t - 1) + bit], &pool_z);
                }
            }
            for z in 0..t { b.x(m_lo[z]); }
        }
    }
    if !use_shared {
        for t in 1..k_bits {
            for z in 0..t { b.x(m_lo[z]); }
            let mut cct = Vec::with_capacity(ctrls.len() + t + 1);
            cct.extend_from_slice(ctrls);
            for z in 0..=t { cct.push(m_lo[z]); }
            {
                let mut va = VirtualAcc::new(&acc[t..]);
                for _ in 0..256 { va.dbl_odd_top1(b, &cct, &m_lo[t..], None, false, all_wires); }
                va.finish(b, &cct, all_wires);
            }
            for z in 0..t { b.x(m_lo[z]); }
        }
    }

    // Zeroing: unified across t in 0..k_bits (t + b_idx < k_bits):
    //   (t==0, b_idx==0) -> unconditional 1; else -> !u_hi[t + b_idx - 1]!
    let mut va_z = VirtualAcc::new(&acc);
    let apply_bit_m = |b: &mut Builder, cur_a: &[u16], b_idx: usize, is_add: bool| {
        let do_odd = |b: &mut Builder, extra: &[u16], a: &[u16], m: &[u16], add: bool| {
            let mut cc = Vec::with_capacity(ctrls.len() + extra.len());
            cc.extend_from_slice(ctrls);
            cc.extend_from_slice(extra);
            if add {
                b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, a, m, None, false, all_wires));
                super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, a, m, None, true, all_wires);
            } else {
                b.reverse(|b| {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, a, m, None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, a, m, None, true, all_wires);
                });
            }
        };
        for t in 0..(k_bits - b_idx) {
            for z in 0..t { b.x(m_lo[z]); }
            if t == 0 && b_idx == 0 {
                do_odd(b, &[m_lo[0]], cur_a, m_lo, is_add);
            } else {
                let ub = u_hi[t + b_idx - 1];
                b.x(ub);
                let mut extra = Vec::with_capacity(t + 2);
                for z in 0..=t { extra.push(m_lo[z]); }
                extra.push(ub);
                do_odd(b, &extra, &cur_a[t..], &m_lo[t..], is_add);
                b.x(ub);
            }
            for z in 0..t { b.x(m_lo[z]); }
        }
    };
    let _ = (add_2t_top1, _sub_2t_top1, add_1_odd_top1, sub_1_odd_top1);
    for j in 0..(256 + k_bits) {
        if j < k_bits { apply_bit_m(b, &va_z.cur, j, true); }
        if j >= 4 && j < 4 + k_bits { apply_bit_m(b, &va_z.cur, j - 4, true); }
        if j >= 6 && j < 6 + k_bits { apply_bit_m(b, &va_z.cur, j - 6, false); }
        if j >= 10 && j < 10 + k_bits { apply_bit_m(b, &va_z.cur, j - 10, true); }
        if j >= 32 && j < 32 + k_bits { apply_bit_m(b, &va_z.cur, j - 32, true); }
        if j >= 256 { apply_bit_m(b, &va_z.cur, j - 256, false); }
        if j < 256 + k_bits - 1 {
            va_z.hlv_top1(b, ctrls, m_lo, None, all_wires);
        }
    }
    for _ in 0..(k_bits - 1) {
        va_z.dbl_top1(b, ctrls, m_lo, None, all_wires);
    }
    va_z.finish(b, ctrls, all_wires);

    // Undo Step 2 & Step 1: on t == 0, acc = -u_0 * (2^{-256} * P); on t >= 1, acc = 0!
    // Map -u_0 * (2^{-256} * P) -> u_0 on t == 0, and set u_lsb = 1 on t >= 1!
    negate_mod_0clean_top1(b, ctrls, &acc, m_lo, all_wires);
    {
        let mut cc_odd = Vec::with_capacity(ctrls.len() + 1);
        cc_odd.extend_from_slice(ctrls);
        cc_odd.push(m_lo[0]);
        b.reverse(|b| echo_2neg256_p_top1(b, &cc_odd, &acc, m_lo, true, all_wires));
        // Now on t == 0, acc = u_0 (bit 0 = u_0, rest 0)! Move acc[0] -> u_lsb (= acc[w-1]):
        mcswap(b, &cc_odd, acc[0], u_lsb, all_wires);
        // On t >= 1 (!m_lo[0]): u_pos[0] === 1!
        b.x(m_lo[0]);
        let pool_ev = disjoint_pool(all_wires, &[&cc_odd, &[u_lsb]]);
        b.mcx_dirty(&cc_odd, u_lsb, &pool_ev);
        b.x(m_lo[0]);
    }
}

/// Exact 0-clean-wire 2-bit echo on ODD `r' = m_lo + 2^{w-1}` (`m_lo[0]` MUST be in `ctrls`!):
/// maps `v -> v * (+2^{-256} * P) mod r'` for ALL `v in {0, 1, 2, 3}` (where `v = acc[0] + 2 * acc[1]`).
pub(super) fn echo_2neg256_p_v0123_odd_top1(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_lo: &[u16],
    all_wires: &[u16],
) {
    let w = acc.len();
    assert!(w >= 36 && m_lo.len() == w - 1);
    let pool_d = disjoint_pool(all_wires, &[acc, m_lo, ctrls]);
    let d1 = pool_d[0];
    let d2 = pool_d[1];
    let d3 = pool_d[2];
    let p_z = &pool_d[3..];

    let add_1 = |b: &mut Builder, cc: &[u16], cur: &[u16]| {
        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, cc, cur, m_lo, None, false, all_wires));
        super::div_622::double_mod_odd_only_0clean_top1_norot(b, cc, cur, m_lo, None, true, all_wires);
    };

    // Step 0 (0 doublings, 3 gates!): record v in {1, 2, 3} into dirty (d1, d2, d3) while acc[2..w] === 0!
    {
        let mut cc = Vec::with_capacity(ctrls.len() + 2);
        cc.extend_from_slice(ctrls);
        cc.push(acc[0]);
        cc.push(acc[1]);
        b.x(acc[1]);
        b.mcx_dirty(&cc, d1, p_z);
        b.x(acc[1]);
        b.x(acc[0]);
        b.mcx_dirty(&cc, d2, p_z);
        b.x(acc[0]);
        b.mcx_dirty(&cc, d3, p_z);
    }

    // Step 1: Map {0, 1, 2, 3} -> {0, C, 2C, 3C} in-place on acc[0..34] (25 gates, 0 doublings!)
    {
        let mut c_b0 = Vec::with_capacity(ctrls.len() + 1);
        c_b0.extend_from_slice(ctrls);
        c_b0.push(acc[0]);
        let mut c_b1 = Vec::with_capacity(ctrls.len() + 1);
        c_b1.extend_from_slice(ctrls);
        c_b1.push(acc[1]);
        let p_c = disjoint_pool(all_wires, &[&acc[0..34], ctrls]);
        b.mcx_dirty(&c_b0, acc[32], &p_c);
        b.mcx_dirty(&c_b1, acc[33], &p_c);
        let v1 = 0x3d1u32;
        let v2 = 0x7a2u32;
        let v3 = 0xb73u32;
        let mut c32 = Vec::with_capacity(ctrls.len() + 1);
        c32.extend_from_slice(ctrls);
        c32.push(acc[32]);
        let mut c33 = Vec::with_capacity(ctrls.len() + 1);
        c33.extend_from_slice(ctrls);
        c33.push(acc[33]);
        let mut c3233 = Vec::with_capacity(ctrls.len() + 2);
        c3233.extend_from_slice(ctrls);
        c3233.push(acc[32]);
        c3233.push(acc[33]);
        for j in 2..12usize {
            let f1 = (v1 >> j) & 1;
            let f2 = (v2 >> j) & 1;
            let f3 = (v3 >> j) & 1;
            let c_and = f1 ^ f2 ^ f3;
            if f1 != 0 { b.mcx_dirty(&c32, acc[j], &p_c); }
            if f2 != 0 { b.mcx_dirty(&c33, acc[j], &p_c); }
            if c_and != 0 { b.mcx_dirty(&c3233, acc[j], &p_c); }
        }
    }

    // Step 2: Divide by 2^256: acc = +2^{-256} * (v * C) mod r' (0 rot_left gates!)
    let mut va = VirtualAcc::new(acc);
    for _ in 0..256 { va.hlv_odd_top1(b, ctrls, m_lo, None, false, all_wires); }

    // Step 3: For (v, dv) in [(2, d2), (3, d3), (1, d1)], apply jv(dv) -> tog_v(dv) -> jv(dv) in virtual frame!
    let c_const = 0x1_0000_03d1u64;
    for (v, dv) in [(2u64, d2), (3u64, d3), (1u64, d1)] {
        let mut cc_dv = Vec::with_capacity(ctrls.len() + 1);
        cc_dv.extend_from_slice(ctrls);
        cc_dv.push(dv);
        let vc = v * c_const;
        let check_av = |b: &mut Builder, va: &mut VirtualAcc| {
            for _ in 0..256 { va.dbl_odd_top1(b, ctrls, m_lo, None, false, all_wires); }
            for j in 0..35usize { if (vc >> j) & 1 != 0 { b.x(va.cur[j]); } }
            b.zero_test(ctrls, &va.cur, dv, p_z);
            for j in 0..35usize { if (vc >> j) & 1 != 0 { b.x(va.cur[j]); } }
            for _ in 0..256 { va.hlv_odd_top1(b, ctrls, m_lo, None, false, all_wires); }
        };
        let jv = |b: &mut Builder, cc: &[u16], cur: &[u16]| {
            negate_mod_0clean_top1(b, cc, cur, m_lo, all_wires);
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

/// Odd-only `short_naf_odd_only_top1_core` (`m_lo[0]` may be in `ctrls`; 2x smaller than mixed-parity!).
pub(super) fn short_naf_odd_only_top1_core(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    x: &[u16],
    m_lo: &[u16],
    all_wires: &[u16],
) {
    let l = x.len();
    assert!(l <= 256 && l >= 33);
    let ext = disjoint_pool(all_wires, &[acc, x, m_lo, ctrls]);
    assert!(ext.len() >= 34);
    let z = &ext[..33];
    let d = ext[33];
    let mut c_d = Vec::with_capacity(ctrls.len() + 1);
    c_d.extend_from_slice(ctrls);
    c_d.push(d);

    let mut va = VirtualAcc::new(acc);
    for &q in x.iter().rev() { va.dbl_odd_top1(b, ctrls, m_lo, Some(q), false, all_wires); }
    negate_mod_0clean_top1(b, ctrls, &va.cur, m_lo, all_wires);
    for _ in 0..(256 - l) { va.dbl_odd_top1(b, ctrls, m_lo, None, false, all_wires); }
    for &q in z { va.hlv_odd_top1(b, ctrls, m_lo, Some(q), false, all_wires); }
    negate_mod_0clean_top1(b, &c_d, &va.cur, m_lo, all_wires);
    va.sub1_odd_top1(b, &c_d, m_lo, all_wires);
    extend_c_624(b, x, z, Some(d), all_wires);
    va.add1_odd_top1(b, &c_d, m_lo, all_wires);
    b.reverse(|b| extend_c_624(b, x, z, Some(d), all_wires));
    negate_mod_0clean_top1(b, &c_d, &va.cur, m_lo, all_wires);

    extend_c_624(b, x, z, None, all_wires);
    for &q in z.iter().rev().chain(x.iter().rev()) {
        va.dbl_odd_top1(b, ctrls, m_lo, Some(q), false, all_wires);
    }
    b.reverse(|b| extend_c_624(b, x, z, None, all_wires));
    va.finish(b, ctrls, all_wires);
}

/// Native-controlled 2-LSB Horner for ODD `r' = m_lo + 2^{w-1}` (`m_lo[0]` MUST be in `ctrls`!):
/// consumes `(u_0, u_1)` into `acc[w-2..w]`, computing `acc = (-P * u_pos) mod r'`.
pub(super) fn horner_consume_2lsb_odd_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    c: &[u16],
    u_hi: &[u16],
    u_0: u16,
    u_1: u16,
    m_lo: &[u16],
    all_wires: &[u16],
) {
    let w = c.len() + 2;
    let l = u_hi.len();
    assert!(w >= 36 && m_lo.len() == w - 1 && l == w - 3);
    let mut acc: Vec<u16> = Vec::with_capacity(w);
    acc.extend_from_slice(c);
    acc.push(u_0);
    acc.push(u_1);

    // 1. Move (u_0, u_1) -> (acc[0], acc[1]), zeroing u_0, u_1:
    mcswap(b, ctrls, acc[0], u_0, all_wires);
    mcswap(b, ctrls, acc[1], u_1, all_wires);

    // 2. Echo v -> v * (+2^{-256} * P) mod r' (odd r' only):
    echo_2neg256_p_v0123_odd_top1(b, ctrls, &acc, m_lo, all_wires);

    // 3. L + 2 inverse doublings (virtual):
    {
        let mut va = VirtualAcc::new(&acc);
        for _ in 0..(l + 2) { va.hlv_odd_top1(b, ctrls, m_lo, None, false, all_wires); }
        va.finish(b, ctrls, all_wires);
    }

    // 4. short_naf on u_hi (odd r' only!):
    short_naf_odd_only_top1_core(b, ctrls, &acc, u_hi, m_lo, all_wires);

    // 5. 2 forward doublings:
    double_mod_odd_only_0clean_top1(b, ctrls, &acc, m_lo, None, false, all_wires);
    double_mod_odd_only_0clean_top1(b, ctrls, &acc, m_lo, None, false, all_wires);
}

/// Exact inverse of `horner_consume_2lsb_odd_top1_ctrl` when `u_hi[0..k_hmr]` were Hmr-erased (`k_hmr in {2, 3}`, ODD `r'`!).
fn uncompute_2lsb_odd_top1(
    b: &mut Builder,
    ctrls: &[u16],
    c: &[u16],
    u_hi: &[u16],
    u_0: u16,
    u_1: u16,
    m_lo: &[u16],
    k_hmr: usize,
    all_wires: &[u16],
) {
    assert!((2..=3).contains(&k_hmr));
    let k_bits = k_hmr + 2; // 4 (B3a) or 5 (B1/B2)
    let w = c.len() + 2;
    let l = u_hi.len();
    assert!(w >= 36 && m_lo.len() == w - 1 && l == w - 3);
    let mut acc: Vec<u16> = Vec::with_capacity(w);
    acc.extend_from_slice(c);
    acc.push(u_0);
    acc.push(u_1);

    // 1. Reverse steps 5, 4, 3:
    b.reverse(|b| {
        double_mod_odd_only_0clean_top1(b, ctrls, &acc, m_lo, None, false, all_wires);
        double_mod_odd_only_0clean_top1(b, ctrls, &acc, m_lo, None, false, all_wires);
    });
    b.reverse(|b| short_naf_odd_only_top1_core(b, ctrls, &acc, u_hi, m_lo, all_wires));
    let mut va = VirtualAcc::new(&acc);
    for _ in 0..(l + 2) { va.dbl_odd_top1(b, ctrls, m_lo, None, false, all_wires); }

    negate_mod_0clean_top1(b, ctrls, &va.cur, m_lo, all_wires);
    if w >= 39 && big4_n125_halfpp_enabled() {
        va.finish(b, ctrls, all_wires);
        if big4_n125_halfpp_break() != 1 {
            super::div_620::solve_single_t_odd_halfpp_top1_pub(
                b, ctrls, &acc, &m_lo[1..], k_bits, &u_hi[..k_hmr], all_wires,
            );
        }
        mcswap(b, ctrls, acc[1], u_1, all_wires);
        mcswap(b, ctrls, acc[0], u_0, all_wires);
        for i in 0..k_hmr {
            mcswap(b, ctrls, acc[2 + i], u_hi[i], all_wires);
        }
        return;
    }

    let s_max = (1usize << k_bits) - 1; // 15 or 31
    let pool_z = disjoint_pool(all_wires, &[&acc, &u_hi[..k_hmr], ctrls]);
    // Exact 0 -> 2 -> 4 jump in 2 P-steps (skips s = 1, 2, 3 which have zero `u_hi` zero_tests!):
    //   hlv: (-u/2)*(2^{-256} P) -> step_fwd: (1 - u/2)*P -> step_rev: (2 - u/2)*(2^{-256} P) -> dbl: (4 - u)*(2^{-256} P)!
    {
        va.hlv_odd_top1(b, ctrls, m_lo, None, false, all_wires);
        va.add1_odd_top1(b, ctrls, m_lo, all_wires);
        for j in (0..256usize).rev() {
            va.dbl_odd_top1(b, ctrls, m_lo, None, false, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { va.sub1_odd_top1(b, ctrls, m_lo, all_wires); }
            else if j == 6 { va.add1_odd_top1(b, ctrls, m_lo, all_wires); }
        }
        for j in 0..256usize {
            if matches!(j, 0 | 4 | 10 | 32) { va.sub1_odd_top1(b, ctrls, m_lo, all_wires); }
            else if j == 6 { va.add1_odd_top1(b, ctrls, m_lo, all_wires); }
            va.hlv_odd_top1(b, ctrls, m_lo, None, false, all_wires);
        }
        va.add1_odd_top1(b, ctrls, m_lo, all_wires);
        va.dbl_odd_top1(b, ctrls, m_lo, None, false, all_wires);
        // s == 4 zero_test (`(4 >> 2) == 1 -> bit 0`!):
        b.zero_test(ctrls, &va.cur, u_hi[0], &pool_z);
    }
    for s in 5..=s_max {
        if (s & 1) == 1 {
            va.add1_odd_top1(b, ctrls, m_lo, all_wires);
            for j in (0..256usize).rev() {
                va.dbl_odd_top1(b, ctrls, m_lo, None, false, all_wires);
                if matches!(j, 32 | 10 | 4 | 0) { va.sub1_odd_top1(b, ctrls, m_lo, all_wires); }
                else if j == 6 { va.add1_odd_top1(b, ctrls, m_lo, all_wires); }
            }
        } else {
            for j in 0..256usize {
                if matches!(j, 0 | 4 | 10 | 32) { va.sub1_odd_top1(b, ctrls, m_lo, all_wires); }
                else if j == 6 { va.add1_odd_top1(b, ctrls, m_lo, all_wires); }
                va.hlv_odd_top1(b, ctrls, m_lo, None, false, all_wires);
            }
            va.add1_odd_top1(b, ctrls, m_lo, all_wires);
        }
        for bit in 0..k_hmr {
            if (s >> (bit + 2)) & 1 != 0 {
                b.zero_test(ctrls, &va.cur, u_hi[bit], &pool_z);
            }
        }
    }

    let apply_bit_m = |b: &mut Builder, va: &VirtualAcc, b_idx: usize, is_add: bool| {
        if b_idx < 2 {
            if is_add { va.add1_odd_top1(b, ctrls, m_lo, all_wires); } else { va.sub1_odd_top1(b, ctrls, m_lo, all_wires); }
        } else {
            let ub = u_hi[b_idx - 2];
            b.x(ub);
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(ub);
            if is_add { va.add1_odd_top1(b, &cc, m_lo, all_wires); } else { va.sub1_odd_top1(b, &cc, m_lo, all_wires); }
            b.x(ub);
        }
    };
    for j in 0..(256 + k_bits) {
        if j < k_bits { apply_bit_m(b, &va, j, true); }
        if j >= 4 && j < 4 + k_bits { apply_bit_m(b, &va, j - 4, true); }
        if j >= 6 && j < 6 + k_bits { apply_bit_m(b, &va, j - 6, false); }
        if j >= 10 && j < 10 + k_bits { apply_bit_m(b, &va, j - 10, true); }
        if j >= 32 && j < 32 + k_bits { apply_bit_m(b, &va, j - 32, true); }
        if j >= 256 { apply_bit_m(b, &va, j - 256, false); }
        if j < 256 + k_bits - 1 {
            va.hlv_odd_top1(b, ctrls, m_lo, None, false, all_wires);
        }
    }
    for _ in 0..(k_bits - 1) {
        va.dbl_odd_top1(b, ctrls, m_lo, None, false, all_wires);
    }
    va.finish(b, ctrls, all_wires);

    // Now acc = -(u_0 + 2*u_1) * (2^{-256} * P) mod r' -> negate -> rev(echo_v0123) -> swap back (u_0, u_1)!
    negate_mod_0clean_top1(b, ctrls, &acc, m_lo, all_wires);
    b.reverse(|b| echo_2neg256_p_v0123_odd_top1(b, ctrls, &acc, m_lo, all_wires));
    mcswap(b, ctrls, acc[1], u_1, all_wires);
    mcswap(b, ctrls, acc[0], u_0, all_wires);
}

/// Even-`r'` half-modulus low-bit fill on `acc_h` (len `w_h`, `r_half = m_half + 2^{w_h-1}`):
/// fills `acc_h[0..t_h]` with `(C * u_hi + (C - 1)/2) mod 2^{t_h}` (with `adjust_even` on `acc_h`).
fn even_fill_half_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    acc_h: &[u16],
    u_hi: &[u16],
    m_half: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w_h = acc_h.len();
    assert_eq!(m_half.len(), w_h - 1);
    assert_eq!(u_hi.len(), w_h - 1);
    let pool_u = disjoint_pool(all_wires, &[u_hi]);
    // Compute u_hi <- (C * u_hi + (C - 1)/2) mod 2^{w_h - 1}, where (C - 1)/2 = 2^31 + 2^9 - 2^5 + 2^3!
    mul_c_inplace_mod2m(b, u_hi, &prime.c_naf, &pool_u);
    b.inc_dirty(&[], &u_hi[31..], None, &pool_u);
    b.inc_dirty(&[], &u_hi[9..], None, &pool_u);
    b.dec_dirty(&[], &u_hi[5..], None, &pool_u);
    b.inc_dirty(&[], &u_hi[3..], None, &pool_u);

    adjust_even_0clean_top1_ctrl(b, ctrls, m_half, acc_h, Some(u_hi), true, all_wires);

    {
        let pool_cp = disjoint_pool(all_wires, &[acc_h, m_half, u_hi, ctrls]);
        // Copy low t_h = ctz(r_half) bits of u_hi into acc_h[0..t_h]:
        // i = 0..w_h - 2: [i < t_h] <=> m_half_orig[i] ^ (m_half - 1)[i] == 1!
        // Note: wait! m_half = r_half[0..w_h - 1]. For r_half divisible by 2^{t_h}:
        //   m_half[0..t_h] == 0, m_half[t_h] == 1 (or t_h = w_h - 1 when m_half == 0).
        //   m_half_orig[i + 1] ^ (m_half - 1)[i + 1] == 1 <=> i + 1 <= t_h <=> i < t_h!
        //   WAIT: what about i = w_h - 2 (t_h = w_h - 1, r_half = 2^{w_h-1}, m_half == 0)?
        //   Excluded since r != 2^{n-1} (B1) and on B2/B3a g=2, r'=2^{n-2} => r=2^{n-1} excluded!
        //   Still, check i = 0 separately (`!m_half[0]`) and i = 1..w_h-2 via `m_half[i + 1]`?
        //   Actually `m_half_orig[i + 1] ^ (m_half - 1)[i + 1]` works for ALL i = 0..w_h-2 (since i + 1 <= w_h - 2 => i <= w_h - 3)!
        //   Check i = 0: m_half[0]=0, m_half[1]=1 (t_h=1): m_half-1 has bit 1 flipped (1->0) => xor=1!
        //   Check i = 0: m_half[0]=1 (t_h=0): m_half-1 does NOT flip bit 1 => xor=0!
        //   Check i = 0: m_half[0]=0, m_half[1]=0 (t_h>=2): m_half-1 flips bit 1 (0->1) => xor=1!
        //   So i = 0..w_h - 2 (i + 1 < w_h - 1 => i < w_h - 2) works uniformly for ALL i = 0..w_h - 2!
        let copy_mask = |b: &mut Builder| {
            for i in 0..(w_h - 2) {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls);
                cc.push(m_half[i + 1]);
                cc.push(u_hi[i]);
                b.mcx_dirty(&cc, acc_h[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_half, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_half, None, &pool_cp);
    }

    b.dec_dirty(&[], &u_hi[3..], None, &pool_u);
    b.inc_dirty(&[], &u_hi[5..], None, &pool_u);
    b.dec_dirty(&[], &u_hi[9..], None, &pool_u);
    b.dec_dirty(&[], &u_hi[31..], None, &pool_u);
    b.reverse(|b| mul_c_inplace_mod2m(b, u_hi, &prime.c_naf, &pool_u));
}

/// Exact `-(P + 1)/2 = -2^{255} + (C - 1)/2` adder on `acc_h` (mod `r_odd` of `r_half = m_half + 2^{w_h-1}`).
fn add_neg_p_plus_1_half_top1(
    b: &mut Builder,
    ctrls: &[u16],
    acc_h: &[u16],
    m_half: &[u16],
    all_wires: &[u16],
) {
    let mut va = VirtualAcc::new(acc_h);
    for _ in 0..255 { va.hlv_top1(b, ctrls, m_half, None, all_wires); }
    va.sub2t_top1(b, ctrls, m_half, all_wires);
    for j in (0..255usize).rev() {
        va.dbl_top1(b, ctrls, m_half, None, all_wires);
        if matches!(j, 31 | 9 | 3) { va.add2t_top1(b, ctrls, m_half, all_wires); }
        else if j == 5 { va.sub2t_top1(b, ctrls, m_half, all_wires); }
    }
    va.finish(b, ctrls, all_wires);
}

/// Native-controlled EVEN-`r'` half-modulus Horner (`B1`, `B2`, `B3a`):
/// `acc_h` (len `w_h = w - 1`) starts clean `0`, `u_hi = u_pos[1..w-1]` (len `w_h - 1`, UNCONSUMED!),
/// `m_half = r'[1..w-1]` (len `w_h - 1`, implicit top bit `1` so `r_half = r' / 2`).
/// Computes `acc_h = (-P * u_hi - (P + 1)/2) mod r_half = (W_1 - 1) / 2`!
pub(super) fn horner_even_half_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    acc_h: &[u16],
    u_hi: &[u16],
    m_half: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w_h = acc_h.len();
    assert!(w_h >= 35 && m_half.len() == w_h - 1 && u_hi.len() == w_h - 1);
    short_naf_0clean_top1_core(b, ctrls, acc_h, u_hi, m_half, all_wires);
    add_neg_p_plus_1_half_top1(b, ctrls, acc_h, m_half, all_wires);
    even_fill_half_top1_ctrl(b, ctrls, acc_h, u_hi, m_half, prime, all_wires);
}

/// Exact inverse of `horner_even_half_top1_ctrl` when `u_hi[0..k_hmr]` (`u_pos[1..1+k_hmr]`) were Hmr-erased
/// (`k_hmr in {3, 4}`: `B3a = 3`, `B1/B2 = 4`)! Recovers `u_hi[0..k_hmr]` and zeroes `acc_h`!
fn uncompute_even_half_top1(
    b: &mut Builder,
    ctrls: &[u16],
    acc_h: &[u16],
    u_hi: &[u16],
    m_half: &[u16],
    k_hmr: usize,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    assert!((3..=4).contains(&k_hmr));
    let w_h = acc_h.len();
    let l = u_hi.len();
    assert!(w_h >= 35 && m_half.len() == w_h - 1 && l == w_h - 1);

    // 1. Copy known u_hi[0..min(t_h, k_hmr)] directly from acc_h[0..min(t_h, k_hmr)]
    //    (C === 1 mod 16, (C - 1)/2 === 8 mod 16 => bit 3 is flipped when t_h >= 4!).
    {
        let pool = disjoint_pool(all_wires, &[acc_h, m_half, u_hi, ctrls]);
        for b_idx in 0..k_hmr {
            for z in 0..=b_idx { b.x(m_half[z]); }
            let mut cc = Vec::with_capacity(ctrls.len() + b_idx + 2);
            cc.extend_from_slice(ctrls);
            for z in 0..=b_idx { cc.push(m_half[z]); }
            if b_idx == 3 {
                // bit 3: u_hi[3] = acc_h[3] ^ 1!
                b.mcx_dirty(&cc, u_hi[3], &pool);
            }
            cc.push(acc_h[b_idx]);
            b.mcx_dirty(&cc, u_hi[b_idx], &pool);
            for z in 0..=b_idx { b.x(m_half[z]); }
        }
    }

    // 2. Exact reverse of horner_even_half_top1_ctrl:
    b.reverse(|b| even_fill_half_top1_ctrl(b, ctrls, acc_h, u_hi, m_half, prime, all_wires));
    b.reverse(|b| add_neg_p_plus_1_half_top1(b, ctrls, acc_h, m_half, all_wires));
    b.reverse(|b| short_naf_0clean_top1_core(b, ctrls, acc_h, u_hi, m_half, all_wires));
    {
        let mut va = VirtualAcc::new(acc_h);
        for _ in 0..l { va.dbl_top1(b, ctrls, m_half, None, all_wires); }
        va.finish(b, ctrls, all_wires);
    }

    // Now acc_h = 2^{t_h} * (2^{min(t_h, k_hmr)} * u_miss * (+2^{-256} * P) mod r_odd).
    // Divide acc_h by 2^{min(t_h, k_hmr)} on t_h >= 1, then negate -> -u_miss * 2^{-256} * P * 2^{t_h}!
    {
        b.x(m_half[0]);
        let mut cc1 = Vec::with_capacity(ctrls.len() + 1);
        cc1.extend_from_slice(ctrls);
        cc1.push(m_half[0]);
        b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc1, &acc_h[1..w_h], &m_half[1..w_h - 1], None, acc_h[0], all_wires));
        b.x(m_half[1]);
        let mut cc2 = cc1.clone();
        cc2.push(m_half[1]);
        b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc2, &acc_h[2..w_h], &m_half[2..w_h - 1], None, acc_h[1], all_wires));
        b.x(m_half[2]);
        let mut cc3 = cc2.clone();
        cc3.push(m_half[2]);
        b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc3, &acc_h[3..w_h], &m_half[3..w_h - 1], None, acc_h[2], all_wires));
        if k_hmr == 4 {
            b.x(m_half[3]);
            let mut cc4 = cc3.clone();
            cc4.push(m_half[3]);
            b.reverse(|b| double_mod_even_iron_safe_top1(b, &cc4, &acc_h[4..w_h], &m_half[4..w_h - 1], None, acc_h[3], all_wires));
            b.x(m_half[3]);
        }
        b.x(m_half[2]);
        b.x(m_half[1]);
        b.x(m_half[0]);
    }
    negate_mod_0clean_top1(b, ctrls, acc_h, m_half, all_wires);

    let add_2t = |b: &mut Builder, cc: &[u16]| {
        b.reverse(|b| double_mod_0clean_top1(b, cc, acc_h, m_half, None, all_wires));
        double_mod_const_0clean_top1(b, cc, acc_h, m_half, true, all_wires);
    };
    let sub_2t = |b: &mut Builder, cc: &[u16]| {
        b.reverse(|b| add_2t(b, cc));
    };
    let add_1_odd = |b: &mut Builder, cc: &[u16], a: &[u16], m: &[u16]| {
        b.reverse(|b| double_mod_odd_only_0clean_top1(b, cc, a, m, None, false, all_wires));
        double_mod_odd_only_0clean_top1(b, cc, a, m, None, true, all_wires);
    };
    let sub_1_odd = |b: &mut Builder, cc: &[u16], a: &[u16], m: &[u16]| {
        b.reverse(|b| add_1_odd(b, cc, a, m));
    };
    let step_fwd_odd = |b: &mut Builder, extra: &[u16], a: &[u16], m: &[u16]| {
        let mut cc = Vec::with_capacity(ctrls.len() + extra.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(extra);
        let mut va = VirtualAcc::new(a);
        va.add1_odd_top1(b, &cc, m, all_wires);
        for j in (0..256usize).rev() {
            va.dbl_odd_top1(b, &cc, m, None, false, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { va.sub1_odd_top1(b, &cc, m, all_wires); }
            else if j == 6 { va.add1_odd_top1(b, &cc, m, all_wires); }
        }
        va.finish(b, &cc, all_wires);
    };
    let step_rev_odd = |b: &mut Builder, extra: &[u16], a: &[u16], m: &[u16]| {
        let mut cc = Vec::with_capacity(ctrls.len() + extra.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(extra);
        let mut va = VirtualAcc::new(a);
        for j in 0..256usize {
            if matches!(j, 0 | 4 | 10 | 32) { va.sub1_odd_top1(b, &cc, m, all_wires); }
            else if j == 6 { va.add1_odd_top1(b, &cc, m, all_wires); }
            va.hlv_odd_top1(b, &cc, m, None, false, all_wires);
        }
        va.add1_odd_top1(b, &cc, m, all_wires);
        va.finish(b, &cc, all_wires);
    };

    if w_h >= 39 && big4_n125_halfpp_enabled() {
        let brk = big4_n125_halfpp_break();
        for t_h in 0..k_hmr {
            let n_unk = k_hmr - t_h;
            for z in 0..t_h { b.x(m_half[z]); }
            let mut cc = Vec::with_capacity(ctrls.len() + t_h + 1);
            cc.extend_from_slice(ctrls);
            for z in 0..=t_h { cc.push(m_half[z]); }
            if brk != 2 {
                super::div_620::solve_single_t_odd_halfpp_top1_pub(
                    b, &cc, &acc_h[t_h..], &m_half[t_h + 1..], n_unk, &u_hi[t_h..k_hmr], all_wires,
                );
            }
            for i in 0..n_unk {
                mcswap(b, &cc, acc_h[t_h + i], u_hi[t_h + i], all_wires);
            }
            for z in 0..t_h { b.x(m_half[z]); }
        }
        return;
    }

    // For t_h >= k_hmr, u_miss === 0 and acc_h === 0 ALREADY! So ONLY run odd slices for t_h = 0..k_hmr!
    // Each slice t_h runs s = 1 ..= M_max(t_h) = (1 << (k_hmr - t_h)) - 1:
    //   k_hmr = 4: t_h=0 -> 1..15; t_h=1 -> 1..7; t_h=2 -> 1..3; t_h=3 -> 1..1.
    //   k_hmr = 3: t_h=0 -> 1..7;  t_h=1 -> 1..3; t_h=2 -> 1..1.
    let s_max = (1usize << k_hmr) - 1;
    let pool_z = disjoint_pool(all_wires, &[acc_h, &m_half[..k_hmr], &u_hi[..k_hmr], ctrls]);

    for s in 1..=s_max {
        if (s & 1) == 1 { step_fwd_odd(b, &[m_half[0]], acc_h, m_half); }
        else { step_rev_odd(b, &[m_half[0]], acc_h, m_half); }
        if s <= (1usize << (k_hmr - 1)) - 1 {
            b.x(m_half[0]);
            if (s & 1) == 1 { step_fwd_odd(b, &[m_half[0], m_half[1]], &acc_h[1..], &m_half[1..]); }
            else { step_rev_odd(b, &[m_half[0], m_half[1]], &acc_h[1..], &m_half[1..]); }
            b.x(m_half[0]);
        }
        if s <= (1usize << (k_hmr - 2)) - 1 {
            b.x(m_half[0]); b.x(m_half[1]);
            if (s & 1) == 1 { step_fwd_odd(b, &[m_half[0], m_half[1], m_half[2]], &acc_h[2..], &m_half[2..]); }
            else { step_rev_odd(b, &[m_half[0], m_half[1], m_half[2]], &acc_h[2..], &m_half[2..]); }
            b.x(m_half[1]); b.x(m_half[0]);
        }
        if k_hmr == 4 && s == 1 {
            b.x(m_half[0]); b.x(m_half[1]); b.x(m_half[2]);
            step_fwd_odd(b, &[m_half[0], m_half[1], m_half[2], m_half[3]], &acc_h[3..], &m_half[3..]);
            b.x(m_half[2]); b.x(m_half[1]); b.x(m_half[0]);
        }

        // Zero-tests to write s into u_hi[t_h..k_hmr]:
        for t_h in 0..k_hmr {
            let max_t = (1usize << (k_hmr - t_h)) - 1;
            if s > max_t { continue; }
            for z in 0..t_h { b.x(m_half[z]); }
            let mut cc = Vec::with_capacity(ctrls.len() + t_h + 1);
            cc.extend_from_slice(ctrls);
            for z in 0..t_h { cc.push(m_half[z]); }
            cc.push(m_half[t_h]);
            for bit in 0..(k_hmr - t_h) {
                if (s >> bit) & 1 != 0 {
                    b.zero_test(&cc, acc_h, u_hi[t_h + bit], &pool_z);
                }
            }
            for z in 0..t_h { b.x(m_half[z]); }
        }
    }

    // Zeroing: for each t_h in 0..k_hmr, acc_h = 2^{t_h} * (m_known * P) where
    //   m_known = M_max(t_h) - u_miss(t_h), i.e. bit `b_idx` (0 <= b_idx < k_hmr - t_h) is `!u_hi[t_h + b_idx]`!
    //   For t_h >= k_hmr, m_known === 0 (acc_h is ALREADY 0)!
    let mut va_ez = VirtualAcc::new(acc_h);
    let apply_bit_m = |b: &mut Builder, cur_h: &[u16], b_idx: usize, is_add: bool| {
        for t_h in 0..(k_hmr - b_idx) {
            for z in 0..t_h { b.x(m_half[z]); }
            let ub = u_hi[t_h + b_idx];
            b.x(ub);
            let mut cc = Vec::with_capacity(ctrls.len() + t_h + 2);
            cc.extend_from_slice(ctrls);
            for z in 0..t_h { cc.push(m_half[z]); }
            cc.push(m_half[t_h]);
            cc.push(ub);
            if is_add {
                b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_h[t_h..], &m_half[t_h..], None, false, all_wires));
                super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_h[t_h..], &m_half[t_h..], None, true, all_wires);
            } else {
                b.reverse(|b| {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_h[t_h..], &m_half[t_h..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_h[t_h..], &m_half[t_h..], None, true, all_wires);
                });
            }
            b.x(ub);
            for z in 0..t_h { b.x(m_half[z]); }
        }
    };
    let _ = (add_2t, sub_2t, add_1_odd, sub_1_odd);
    for j in 0..(256 + k_hmr) {
        if j < k_hmr { apply_bit_m(b, &va_ez.cur, j, true); }
        if j >= 4 && j < 4 + k_hmr { apply_bit_m(b, &va_ez.cur, j - 4, true); }
        if j >= 6 && j < 6 + k_hmr { apply_bit_m(b, &va_ez.cur, j - 6, false); }
        if j >= 10 && j < 10 + k_hmr { apply_bit_m(b, &va_ez.cur, j - 10, true); }
        if j >= 32 && j < 32 + k_hmr { apply_bit_m(b, &va_ez.cur, j - 32, true); }
        if j >= 256 { apply_bit_m(b, &va_ez.cur, j - 256, false); }
        if j < 256 + k_hmr - 1 {
            va_ez.hlv_top1(b, ctrls, m_half, None, all_wires);
        }
    }
    for _ in 0..(k_hmr - 1) {
        va_ez.dbl_top1(b, ctrls, m_half, None, all_wires);
    }
    va_ez.finish(b, ctrls, all_wires);
}

/// Exact `x -> r_half - 1 - x` involution on `acc_h` (len `w_h`, `r_half = m_half + 2^{w_h-1}`),
/// valid for ALL `0 <= x < r_half` (both odd & even `r_half`, ZERO modular wrap check!).
pub(super) fn complement_minus1_top1(
    b: &mut Builder,
    ctrls: &[u16],
    acc_h: &[u16],
    m_half: &[u16],
    all_wires: &[u16],
) {
    let w_h = acc_h.len();
    assert_eq!(m_half.len(), w_h - 1);
    let pool = disjoint_pool(all_wires, &[acc_h, m_half, ctrls]);
    for &q in acc_h {
        b.mcx_dirty(ctrls, q, &pool);
    }
    b.ttk_ctrl_add(ctrls, m_half, &acc_h[0..w_h - 1], Some(acc_h[w_h - 1]), &pool);
    b.mcx_dirty(ctrls, acc_h[w_h - 1], &pool);
}

/// Exact `tgt ^= [2 * acc_h >= r_half]` for `r_half = m_half + 2^{w_h-1}` (both odd & even `r_half`!).
pub(super) fn xor_2x_ge_rhalf_top1(
    b: &mut Builder,
    ctrls: &[u16],
    acc_h: &[u16],
    m_half: &[u16],
    tgt: u16,
    all_wires: &[u16],
) {
    let w_h = acc_h.len();
    assert_eq!(m_half.len(), w_h - 1);
    let pool = disjoint_pool(all_wires, &[acc_h, m_half, ctrls, &[tgt]]);
    // 1. acc_h[w_h - 1] == 1 => 2 * acc_h >= 2^{w_h} > r_half
    {
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        cc.push(acc_h[w_h - 1]);
        b.mcx_dirty(&cc, tgt, &pool);
    }
    // 2. acc_h[w_h - 1] == 0 && acc_h[w_h - 2] == 1:
    //    2 * acc_lo >= m_half  <==>  (acc_lo > m_half >> 1) || (!m_half[0] && acc_lo == m_half >> 1)
    b.x(acc_h[w_h - 1]);
    {
        let mut cc = Vec::with_capacity(ctrls.len() + 2);
        cc.extend_from_slice(ctrls);
        cc.push(acc_h[w_h - 1]);
        cc.push(acc_h[w_h - 2]);
        b.ttk_gt(&cc, &acc_h[0..w_h - 2], &m_half[1..w_h - 1], tgt, &pool);
        // Equality case when m_half[0] == 0:
        b.x(m_half[0]);
        cc.push(m_half[0]);
        for i in 0..(w_h - 2) {
            b.cx(m_half[1 + i], acc_h[i]);
        }
        b.zero_test(&cc, &acc_h[0..w_h - 2], tgt, &pool);
        for i in 0..(w_h - 2) {
            b.cx(m_half[1 + i], acc_h[i]);
        }
        b.x(m_half[0]);
    }
    b.x(acc_h[w_h - 1]);
}

/// Unified Forward block for `B1`, `B2`, `B3a` (`c.len() == w - 2`, `c[0] == r_reg[0]`, `c[scratch_cnt-1] == l_top`):
/// - `scratch_cnt = 4` (`B1`/`B2`): `m_u_odd` len 3, `m_u_ev` len 4.
/// - `scratch_cnt = 3` (`B3a`): `m_u_odd` len 2, `m_u_ev` len 3.
#[allow(clippy::too_many_arguments)]
fn s4_2lsb_fwd(
    b: &mut Builder,
    en: &[u16],
    c: &[u16],
    hi_park_b2: Option<(u16, u16)>, // Some((hi_copy, r_reg2)) for B2: parks 4th u_pos bit in hi_copy (`k_hmr = 2/3`!)
    l_rev: &[u16],
    m_lo: &[u16],
    sign: u16,
    m_u_odd: &[u16],
    m_u_ev: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w = c.len() + 2;
    assert_eq!(l_rev.len(), w - 1);
    assert_eq!(m_lo.len(), w - 1);
    assert_eq!(m_u_odd.len(), 2);
    assert_eq!(m_u_ev.len(), 3);
    let r_reg0 = c[0];

    // ---- A. ODD r' (m_lo[0] == 1) ----
    {
        let mut en_odd = Vec::with_capacity(en.len() + 1);
        en_odd.extend_from_slice(en);
        en_odd.push(m_lo[0]);
        let mut acc = Vec::with_capacity(w);
        acc.extend_from_slice(c);
        acc.push(l_rev[0]);
        acc.push(l_rev[1]);

        horner_consume_2lsb_odd_top1_ctrl(b, &en_odd, c, &l_rev[2..w - 1], l_rev[0], l_rev[1], m_lo, all_wires);
        let mut en_odd_s = en_odd.clone();
        en_odd_s.push(sign);
        negate_mod_0clean_top1(b, &en_odd_s, &acc, m_lo, all_wires);

        // Free l_rev[2] (u_pos[2]) via r_reg[0] -> m_u_odd[0] to hold sign_W2!
        mcswap(b, &en_odd, r_reg0, l_rev[2], all_wires);
        b.hmr(r_reg0, m_u_odd[0]);
        mcswap(b, &en_odd, r_reg0, l_rev[2], all_wires);

        let pool = disjoint_pool(all_wires, &[&acc, &m_lo[1..w - 1], &en_odd, &[l_rev[2]]]);
        {
            let mut cc = en_odd.clone();
            cc.push(acc[w - 1]);
            b.mcx_dirty(&cc, l_rev[2], &pool);
        }
        b.x(acc[w - 1]);
        {
            let mut cc = en_odd.clone();
            cc.push(acc[w - 1]);
            cc.push(acc[w - 2]);
            b.ttk_gt(&cc, &acc[0..w - 2], &m_lo[1..w - 1], l_rev[2], &pool);
        }
        b.x(acc[w - 1]);
        let mut en_odd_w2 = en_odd.clone();
        en_odd_w2.push(l_rev[2]);
        negate_mod_0clean_top1(b, &en_odd_w2, &acc, m_lo, all_wires);

        mcswap(b, &en_odd, sign, l_rev[2], all_wires);
        for j in 0..(w - 2) {
            mcswap(b, &en_odd, c[j], l_rev[j], all_wires);
        }
        mcswap(b, &en_odd, c[0], l_rev[w - 2], all_wires);
        if let Some((hi_copy, r_reg2)) = hi_park_b2 {
            // B2 ODD: c[0]=r_reg[0]=u_pos[w-2], c[1]=r_reg[1]=0, c[2]=l_lo[0]=sign_W1, c[3]=l_top=u_pos[3]!
            mcswap(b, &en_odd, c[2], c[3], all_wires); // l_top = sign_W1, l_lo[0] = u_pos[3]
            mcswap(b, &en_odd, c[0], c[2], all_wires); // r_reg[0] = u_pos[3], l_lo[0] = u_pos[w-2]
            b.hmr(r_reg0, m_u_odd[1]);                 // u_pos[3] -> m_u_odd[1], r_reg[0] = 0!
            // Clear hi_copy -> 0 using unique B2 ODD predicate `!r_reg[1] & r_reg[2] & r_rev_hi[0]`, park u_pos[w-2] in hi_copy!
            let r_reg1 = c[1];
            let p_h = disjoint_pool(all_wires, &[&[r_reg1, r_reg2, m_lo[0], hi_copy]]);
            b.x(r_reg1);
            b.mcx_dirty(&[r_reg1, r_reg2, m_lo[0]], hi_copy, &p_h);
            mcswap(b, &[r_reg1, r_reg2, m_lo[0]], c[2], hi_copy, all_wires);
            b.x(r_reg1);
        } else {
            // B1 & B3a ODD: c[0]=r_reg[0]=u_pos[w-2], c[1]=0, c[2]=l_top=sign_W1, c[3]=hi_copy/y_clean[0]=u_pos[3]!
            mcswap(b, &en_odd, c[0], c[3], all_wires);
            b.hmr(r_reg0, m_u_odd[1]);
        }
    }

    // ---- B. EVEN r' (m_lo[0] == 0) ----
    {
        b.x(m_lo[0]);
        let mut en_ev = Vec::with_capacity(en.len() + 1);
        en_ev.extend_from_slice(en);
        en_ev.push(m_lo[0]);
        let pool_l0 = disjoint_pool(all_wires, &[&en_ev, &[l_rev[0]]]);
        b.mcx_dirty(&en_ev, l_rev[0], &pool_l0); // u_pos[0]: 1 -> 0 clean!

        let mut acc_h = Vec::with_capacity(w - 1);
        acc_h.extend_from_slice(c);
        acc_h.push(l_rev[0]);
        let m_half = &m_lo[1..w - 1];
        let u_hi = &l_rev[1..w - 1];

        horner_even_half_top1_ctrl(b, &en_ev, &acc_h, u_hi, m_half, prime, all_wires);
        let mut en_ev_s = en_ev.clone();
        en_ev_s.push(sign);
        complement_minus1_top1(b, &en_ev_s, &acc_h, m_half, all_wires);

        // Free l_rev[1] (u_pos[1]) via r_reg[0] -> m_u_ev[0] to hold sign_W2!
        mcswap(b, &en_ev, r_reg0, l_rev[1], all_wires);
        b.hmr(r_reg0, m_u_ev[0]);
        mcswap(b, &en_ev, r_reg0, l_rev[1], all_wires);

        xor_2x_ge_rhalf_top1(b, &en_ev, &acc_h, m_half, l_rev[1], all_wires);
        let mut en_ev_w2 = en_ev.clone();
        en_ev_w2.push(l_rev[1]);
        complement_minus1_top1(b, &en_ev_w2, &acc_h, m_half, all_wires);

        // Restore l_rev[0] = 1 (= W_2[0])!
        b.mcx_dirty(&en_ev, l_rev[0], &pool_l0);
        mcswap(b, &en_ev, sign, l_rev[1], all_wires);
        for j in 0..(w - 2) {
            mcswap(b, &en_ev, c[j], l_rev[j + 1], all_wires);
        }
        if let Some((hi_copy, r_reg2)) = hi_park_b2 {
            // B2 EVEN: c[0]=r_reg[0]=sign_W1, c[1]=r_reg[1]=u_pos[2], c[2]=l_lo[0]=u_pos[3], c[3]=l_top=u_pos[4]!
            mcswap(b, &en_ev, c[0], c[3], all_wires); // l_top = sign_W1, r_reg[0] = u_pos[4]
            mcswap(b, &en_ev, c[0], c[1], all_wires); // r_reg[1] = u_pos[4], r_reg[0] = u_pos[2]
            b.hmr(r_reg0, m_u_ev[1]);                 // u_pos[2] -> m_u_ev[1], r_reg[0] = 0!
            mcswap(b, &en_ev, c[0], c[2], all_wires); // l_lo[0] = 0, r_reg[0] = u_pos[3]
            b.hmr(r_reg0, m_u_ev[2]);                 // u_pos[3] -> m_u_ev[2], r_reg[0] = 0!
            mcswap(b, &en_ev, c[0], c[1], all_wires); // r_reg[1] = 0, r_reg[0] = u_pos[4]!
            // Clear hi_copy -> 0 using unique B2 EVEN predicate `!r_reg[1] & r_reg[2] & !m_lo[0]`, park u_pos[4] in hi_copy!
            let r_reg1 = c[1];
            let p_h = disjoint_pool(all_wires, &[&[r_reg1, r_reg2, m_lo[0], hi_copy]]);
            b.x(r_reg1);
            b.mcx_dirty(&[r_reg1, r_reg2, m_lo[0]], hi_copy, &p_h);
            mcswap(b, &[r_reg1, r_reg2, m_lo[0]], r_reg0, hi_copy, all_wires);
            b.x(r_reg1);
        } else {
            // B1 & B3a EVEN: c[0]=r_reg[0]=sign_W1, c[1]=u_pos[2], c[2]=l_top=u_pos[3], c[3]=hi_copy/y_clean[0]=u_pos[4]!
            mcswap(b, &en_ev, c[0], c[2], all_wires); // l_top = sign_W1, r_reg[0] = u_pos[3]
            b.hmr(r_reg0, m_u_ev[2]);
            mcswap(b, &en_ev, c[0], c[1], all_wires); // c[1] = 0, r_reg[0] = u_pos[2]
            b.hmr(r_reg0, m_u_ev[1]);
        }
        b.x(m_lo[0]);
    }
}

/// Unified Reverse block for `B1`, `B2`, `B3a` (exact reverse of `s4_2lsb_fwd`, recovering Hmr'd `u_pos` & repaying `m_u`!).
#[allow(clippy::too_many_arguments)]
fn s4_2lsb_rev(
    b: &mut Builder,
    en: &[u16],
    c: &[u16],
    hi_park_b2: Option<(u16, u16)>,
    l_rev: &[u16],
    m_lo: &[u16],
    sign: u16,
    m_u_odd: &[u16],
    m_u_ev: &[u16],
    omit_mu_mutant: bool,
    d0_ctrl: u16,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w = c.len() + 2;
    assert_eq!(m_u_odd.len(), 2);
    assert_eq!(m_u_ev.len(), 3);
    let r_reg0 = c[0];

    // ---- B'. Reverse EVEN r' (m_lo[0] == 0) ----
    {
        b.x(m_lo[0]);
        let mut en_ev = Vec::with_capacity(en.len() + 1);
        en_ev.extend_from_slice(en);
        en_ev.push(m_lo[0]);
        let pool_l0 = disjoint_pool(all_wires, &[&en_ev, &[l_rev[0]]]);

        if let Some((hi_copy, r_reg2)) = hi_park_b2 {
            // Unpark u_pos[4] from hi_copy -> r_reg[0], restore hi_copy = 1 on B2 EVEN!
            let r_reg1 = c[1];
            let p_h = disjoint_pool(all_wires, &[&[r_reg1, r_reg2, m_lo[0], hi_copy]]);
            b.x(r_reg1);
            mcswap(b, &[r_reg1, r_reg2, m_lo[0]], r_reg0, hi_copy, all_wires);
            b.mcx_dirty(&[r_reg1, r_reg2, m_lo[0]], hi_copy, &p_h);
            b.x(r_reg1);
            mcswap(b, &en_ev, c[0], c[3], all_wires); // c[0] = sign_W1, l_top = u_pos[4]!
        } else {
            mcswap(b, &en_ev, c[0], c[2], all_wires); // c[0] = sign_W1, l_top = 0
        }
        for j in 0..(w - 2) {
            mcswap(b, &en_ev, c[j], l_rev[j + 1], all_wires);
        }
        mcswap(b, &en_ev, sign, l_rev[1], all_wires);
        b.mcx_dirty(&en_ev, l_rev[0], &pool_l0); // l_rev[0]: 1 -> 0

        let mut acc_h = Vec::with_capacity(w - 1);
        acc_h.extend_from_slice(c);
        acc_h.push(l_rev[0]);
        let m_half = &m_lo[1..w - 1];
        let u_hi = &l_rev[1..w - 1];

        let mut en_ev_w2 = en_ev.clone();
        en_ev_w2.push(l_rev[1]);
        complement_minus1_top1(b, &en_ev_w2, &acc_h, m_half, all_wires);
        xor_2x_ge_rhalf_top1(b, &en_ev, &acc_h, m_half, l_rev[1], all_wires);
        let mut en_ev_s = en_ev.clone();
        en_ev_s.push(sign);
        complement_minus1_top1(b, &en_ev_s, &acc_h, m_half, all_wires);

        uncompute_even_half_top1(b, &en_ev, &acc_h, u_hi, m_half, 3, prime, all_wires);
        b.mcx_dirty(&en_ev, l_rev[0], &pool_l0); // restore l_rev[0] = 1 = u_pos[0]!

        if !omit_mu_mutant {
            let p_f = disjoint_pool(all_wires, &[&en_ev, &[r_reg0]]);
            b.mcx_dirty(&en_ev, r_reg0, &p_f);
            for k in 0..3 {
                b.cz_via_dirty(r_reg0, l_rev[1 + k], m_u_ev[k], d0_ctrl);
            }
            b.mcx_dirty(&en_ev, r_reg0, &p_f);
        }
        b.x(m_lo[0]);
    }

    // ---- A'. Reverse ODD r' (m_lo[0] == 1) ----
    {
        let mut en_odd = Vec::with_capacity(en.len() + 1);
        en_odd.extend_from_slice(en);
        en_odd.push(m_lo[0]);
        let mut acc = Vec::with_capacity(w);
        acc.extend_from_slice(c);
        acc.push(l_rev[0]);
        acc.push(l_rev[1]);

        if let Some((hi_copy, r_reg2)) = hi_park_b2 {
            // Unpark u_pos[w-2] from hi_copy -> c[2] (l_lo[0]), restore hi_copy = 1 on B2 ODD!
            let r_reg1 = c[1];
            let p_h = disjoint_pool(all_wires, &[&[r_reg1, r_reg2, m_lo[0], hi_copy]]);
            b.x(r_reg1);
            mcswap(b, &[r_reg1, r_reg2, m_lo[0]], c[2], hi_copy, all_wires);
            b.mcx_dirty(&[r_reg1, r_reg2, m_lo[0]], hi_copy, &p_h);
            b.x(r_reg1);
            mcswap(b, &en_odd, c[0], c[2], all_wires); // c[0] = u_pos[w-2], c[2] = 0
            mcswap(b, &en_odd, c[2], c[3], all_wires); // c[2] = sign_W1, c[3] = 0
        } else {
            mcswap(b, &en_odd, c[0], c[3], all_wires); // c[0] = u_pos[w-2], c[3] = 0
        }
        mcswap(b, &en_odd, c[0], l_rev[w - 2], all_wires);
        for j in 0..(w - 2) {
            mcswap(b, &en_odd, c[j], l_rev[j], all_wires);
        }
        mcswap(b, &en_odd, sign, l_rev[2], all_wires);

        let mut en_odd_w2 = en_odd.clone();
        en_odd_w2.push(l_rev[2]);
        negate_mod_0clean_top1(b, &en_odd_w2, &acc, m_lo, all_wires);
        let pool = disjoint_pool(all_wires, &[&acc, &m_lo[1..w - 1], &en_odd, &[l_rev[2]]]);
        b.x(acc[w - 1]);
        {
            let mut cc = en_odd.clone();
            cc.push(acc[w - 1]);
            cc.push(acc[w - 2]);
            b.ttk_gt(&cc, &acc[0..w - 2], &m_lo[1..w - 1], l_rev[2], &pool);
        }
        b.x(acc[w - 1]);
        {
            let mut cc = en_odd.clone();
            cc.push(acc[w - 1]);
            b.mcx_dirty(&cc, l_rev[2], &pool);
        }
        let mut en_odd_s = en_odd.clone();
        en_odd_s.push(sign);
        negate_mod_0clean_top1(b, &en_odd_s, &acc, m_lo, all_wires);

        uncompute_2lsb_odd_top1(b, &en_odd, c, &l_rev[2..w - 1], l_rev[0], l_rev[1], m_lo, 2, all_wires);

        if !omit_mu_mutant {
            let p_f = disjoint_pool(all_wires, &[&en_odd, &[r_reg0]]);
            b.mcx_dirty(&en_odd, r_reg0, &p_f);
            for k in 0..2 {
                b.cz_via_dirty(r_reg0, l_rev[2 + k], m_u_odd[k], d0_ctrl);
            }
            b.mcx_dirty(&en_odd, r_reg0, &p_f);
        }
    }
}

// =========================================================================
// 3. COMPLETE `Q = 621` `MUL_621` EMITTER (`n in {127, 128, 129}`, `C = n - 1`)
// =========================================================================

/// General `Q = 621` (`max_q <= 620`, `C = n - 1`, `n in {127, 128, 129}`) modular multiplication core:
/// - `n = 127` (`I2`):  `r[127]`, `y[256]`, `clean[126]`, `pass[112]` (`621` qubits, `255` cl bits)
/// - `n = 128` (`Sym`): `r[128]`, `y[256]`, `clean[127]`, `pass[110]` (`621` qubits, `257` cl bits)
/// - `n = 129` (`I10`): `r[129]`, `y[256]`, `clean[128]`, `pass[108]` (`621` qubits, `259` cl bits)
/// Domain: `r >= 64`, `r not in {2^{n-1}, 2^{n-1}+1}`, `Y_out >= k * C` (combined fail prob `< 2^{-95}`).
pub fn emit_mul_621_n(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, StageCounts) {
    emit_mul_621_impl(r, y_in, clean, pass, bit0, false, false, false, false, false)
}

/// Positive-control phase mutant (omits `A-Hi U B` `m_shared`/`m_b0` repayment -> must trigger phase error).
pub fn emit_mul_621_poison(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, StageCounts) {
    emit_mul_621_impl(r, y_in, clean, pass, bit0, false, false, false, true, false)
}

#[allow(clippy::too_many_arguments)]
fn emit_mul_621_impl(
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
    assert!(matches!(n, 125 | 127 | 128 | 129), "emit_mul_621 expects n in 125|127..=129, got {n}");
    let m = n - 1;
    let n_lo2 = n - 2; // 125 / 126 / 127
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
        assert!(lanes.iter().copied().eq(0..width as u16), "emit_mul_621 requires exact bijection on 0..621");
    }

    // Classical bits: 2*n + 1 total inside bit0..bit0+2*n+1 (255 / 257 / 259):
    //   m_b0      = bit0                   (1 bit: k[0] on RegB, 0 on A-Lo/A-Hi)
    //   m_shared  = bit0 + 1               (m = n - 1 bits: RegB [k[m], k[1..m]]; A-Hi k[0..m]; A-Lo [masked_k_lo2, 0])
    //   m_bit1    = bit0 + n               (n - 2 bits: Step 3 A-Lo ymask -> dead after Step 3 -> reused for S4 m_u!)
    //   m_bit2    = m_bit1 + (n - 2)       (1 bit)
    //   m_sg1     = m_bit2 + 1             (1 bit)
    //   m_sg2     = m_sg1 + 1              (1 bit)
    let m_b0: u16 = bit0;
    let m_shared: u16 = bit0 + 1;
    let m_bit1: u16 = bit0 + n as u16;
    let m_bit2: u16 = m_bit1 + n_lo2 as u16;
    let m_sg1: u16 = m_bit2 + 1;
    let m_sg2: u16 = m_sg1 + 1;

    // Reused S4 m_u bits (25 bits inside m_bit1[0..25], all strictly dead after Step 3!):
    let m_u_b5b: u16 = m_bit1;
    let m_u_b5a: u16 = m_bit1 + 1;
    let m_u_b4a: [u16; 2] = [m_bit1 + 2, m_bit1 + 3];
    let _m_u_b3a_odd: [u16; 2] = [m_bit1 + 4, m_bit1 + 5];
    let m_u_b3a_ev: [u16; 3] = [m_bit1 + 6, m_bit1 + 7, m_bit1 + 8];
    let _m_u_b2_odd: [u16; 2] = [m_bit1 + 9, m_bit1 + 10];
    let m_u_b2_ev: [u16; 3] = [m_bit1 + 11, m_bit1 + 12, m_bit1 + 13];
    let m_u_b1_odd: [u16; 2] = [m_bit1 + 14, m_bit1 + 15];
    let m_u_b1_ev: [u16; 3] = [m_bit1 + 16, m_bit1 + 17, m_bit1 + 18];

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
        if !name.contains("Walk") && !name.contains("Relay") {
            crate::point_add::ymask::relay::factor_limb(rows, *prev);
        }
        let slice = &rows[*prev..];
        sc.stages.push((name, slice.len(), count_ccx(slice)));
        *prev = rows.len();
    };

    let d0_ctrl = pass[0];
    let d1_ctrl = pass[1];
    let hi1 = r[m];     // r[n - 1]
    let hi2 = r[n_lo2]; // r[n - 2]

    // ---- STEP 1B: Folded M1 on Regime B (r[n-1] == 1), exact identity on Regime A! ----
    {
        let a_reg = &r[0..m];
        let b_reg = &clean[0..m];
        for j in 0..256usize {
            step_pack_folded(&mut b, a_reg, b_reg, hi1, y_in[j], &all_wires);
        }
        // Swap (a_reg[0], b_reg[0]) controlled on P_st2_hi = (!hi1) & (b_reg[1..m] != 0):
        {
            let p_sw = disjoint_pool(&all_wires, &[&b_reg[1..m], &[hi1, a_reg[0], b_reg[0]]]);
            b.x(hi1);
            b.cx(b_reg[0], a_reg[0]);
            b.mcx_dirty(&[hi1, a_reg[0]], b_reg[0], &p_sw);
            b.zero_test(&[hi1, a_reg[0]], &b_reg[1..m], b_reg[0], &p_sw);
            b.cx(b_reg[0], a_reg[0]);
            b.x(hi1);
        }
        // Add b_reg[0] * C into y_in[0..256] (exact no-op on RegA since b_reg[0] === 0!):
        {
            let c_u128 = 0x1_0000_03d1u128;
            let c_bits: Vec<usize> = (0..64).filter(|&i| (c_u128 >> i) & 1 != 0).collect();
            let p_inc = disjoint_pool(&all_wires, &[y_in, &[b_reg[0]]]);
            for &sh in c_bits.iter().rev() {
                b.inc_dirty(&[b_reg[0]], &y_in[sh..], None, &p_inc);
            }
        }
        // Erase b_reg[0] (= k[0] on RegB, 0 on RegA) -> m_b0:
        b.hmr(b_reg[0], m_b0);
        // Clean unfold using b_reg[0] === 0:
        {
            let p_uf = disjoint_pool(&all_wires, &[&b_reg[1..m], &[hi1, b_reg[0]]]);
            b.x(hi1);
            b.cx(hi1, b_reg[0]);
            b.zero_test(&[hi1], &b_reg[1..m], b_reg[0], &p_uf);
            b.x(hi1);
            for i in 1..m {
                b.cswap(b_reg[0], a_reg[i], b_reg[i]);
            }
            b.cx(b_reg[0], hi1);
        }
        // Add (2 * k_hi) * C where k_hi = [b_reg[1..m], b_reg[0]] (= 0^m on RegA!):
        {
            let mut k_hi = Vec::with_capacity(m);
            k_hi.extend_from_slice(&b_reg[1..m]);
            k_hi.push(b_reg[0]);
            let c_u128 = 0x1_0000_03d1u128;
            let c_bits: Vec<usize> = (0..64).filter(|&i| (c_u128 >> i) & 1 != 0).collect();
            for &sh in c_bits.iter().rev() {
                asym_0fire_no_ov(&mut b, &k_hi, y_in, sh + 1, false, &all_wires);
            }
        }
    }
    mark("M1B_FoldedRegB", &mut b.rows, &mut prev_len);

    // ---- STEP 1A: Controlled M1 on Regime A (r[n-1] == 0) ----
    {
        let all_no_hi1 = all_wires_without(&all_wires, &[hi1, d0_ctrl]);
        let mut sub = Builder::new();
        sub.spare = false;
        sub.opt627 = true;
        emit_m1_0clean_inplace(&mut sub, &r[0..m], y_in, clean, &prime, &all_no_hi1);
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        b.x(hi1);
        emit_controlled(&mut b, hi1, d0_ctrl, &sub.rows);
        b.x(hi1);
    }
    mark("M1A_CtrlRegA", &mut b.rows, &mut prev_len);

    // ---- STEP 2 + 3: A-Lo (`!r[n-1] & !r[n-2]`) `ymask` on `n_lo2 = n - 2` (`h0 = clean[n - 2]`) ----
    let r_lo2 = &r[0..n_lo2];
    let k_lo2 = &clean[0..n_lo2];
    let h0 = clean[n_lo2]; // === 0 on A-Lo!
    let pass_sub = &pass[2..]; // excludes d0_ctrl, d1_ctrl (and hi1, hi2 are excluded!)
    let chunks = crate::point_add::ymask::build_ymask_reg_a_chunks_q621(
        r_lo2,
        y_in,
        k_lo2,
        h0,
        pass_sub,
        m_shared,
        m_bit2,
        m_sg2,
        false,
        omit_sg2_mutant,
    );

    // Step 2: Convert k_lo2 -> 2^t * k_mul1 + residue_pre on A-Lo (!hi1 & !hi2), then synchronized Hmr(clean -> m_shared)!
    b.x(hi1);
    b.x(hi2);
    {
        let y_lo_m = &y_in[0..n_lo2 - 1];
        let pool_y = disjoint_pool(&all_wires, &[y_lo_m, &[hi1, hi2]]);
        b.reverse(|b| mul_c_inplace_mod2m(b, y_lo_m, &prime.c_naf, &pool_y));
        {
            let pool_cp = disjoint_pool(&all_wires, &[r_lo2, k_lo2, y_lo_m, &[hi1, hi2]]);
            let copy_mask = |b: &mut Builder| {
                for i in 0..(n_lo2 - 1) {
                    b.mcx_dirty(&[hi1, hi2, r_lo2[i + 1], y_lo_m[i]], k_lo2[i], &pool_cp);
                }
            };
            copy_mask(&mut b);
            b.dec_dirty(&[], r_lo2, None, &pool_cp);
            copy_mask(&mut b);
            b.inc_dirty(&[], r_lo2, None, &pool_cp);
        }
        b.reverse(|b| adjust_even_0clean_ctrl(b, &[hi1, hi2], r_lo2, k_lo2, Some(y_lo_m), true, &all_wires));
        mul_c_inplace_mod2m(&mut b, y_lo_m, &prime.c_naf, &pool_y);
    }
    emit_controlled2(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.respre_shift);
    b.rows.extend_from_slice(&chunks.respre_outer);
    emit_controlled2(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.respre_mid);
    b.rows.extend(chunks.respre_outer.iter().rev().copied());
    b.x(hi2);
    b.x(hi1);
    for j in 0..m {
        b.hmr(clean[j], m_shared + j as u16);
    }
    mark("S2_ResPre_SyncHmr", &mut b.rows, &mut prev_len);

    // Step 3: 3x UNCONTROLLED relay_only on A-Lo (flip k_lo2[0] when !(A-Lo), i.e., x(k_lo2[0]) then ccx(!hi1, !hi2, k_lo2[0])!)
    let run_relay_uncontrolled = |b: &mut Builder, reverse: bool| {
        b.x(hi1);
        b.x(hi2);
        b.x(k_lo2[0]);
        b.ccx(hi1, hi2, k_lo2[0]); // k_lo2[0] ^= !(A-Lo) -> 1 on A-Hi U B, untouched on A-Lo!
        b.x(hi2);
        b.x(hi1);
        if !reverse {
            b.rows.extend_from_slice(&chunks.relay_only);
        } else {
            b.rows.extend(chunks.relay_only.iter().rev().copied());
        }
        b.x(hi1);
        b.x(hi2);
        b.ccx(hi1, hi2, k_lo2[0]);
        b.x(k_lo2[0]);
        b.x(hi2);
        b.x(hi1);
    };

    // Pre-build marker-gated signrec (`!hi1 & !hi2` -> only Branch0, correction, tap::read, step4_uncomp controlled!):
    let signrec_gated_rows: Vec<Row> = {
        let mut sg_b = Builder::new();
        sg_b.spare = false;
        sg_b.opt627 = true;
        emit_marked_gated2(&mut sg_b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.signrec_marked);
        sg_b.rows
    };

    // 3a. inv1
    b.x(hi1); b.x(hi2);
    emit_controlled2(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.inv_prelude);
    b.x(hi2); b.x(hi1);
    b.hmr(h0, m_sg1);
    mark("S3_Inv1_Pre", &mut b.rows, &mut prev_len);
    run_relay_uncontrolled(&mut b, false);
    mark("S3_Inv1_Relay", &mut b.rows, &mut prev_len);
    b.x(hi1); b.x(hi2);
    b.rows.extend_from_slice(&signrec_gated_rows);
    b.x(hi2); b.x(hi1);
    mark("S3_Inv1_Signrec", &mut b.rows, &mut prev_len);

    // 3b. mask1
    b.x(hi1); b.x(hi2);
    emit_controlled2(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.mask1);
    b.x(hi2); b.x(hi1);
    for j in 0..n_lo2 {
        b.hmr(k_lo2[j], m_bit1 + j as u16);
    }
    mark("S3_Mask1_Hmr", &mut b.rows, &mut prev_len);

    // 3c. residue_post
    b.x(hi1); b.x(hi2);
    emit_phase_gated2(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.residue_post);
    b.x(hi2); b.x(hi1);
    b.hmr(h0, m_bit2);
    mark("S3_ResPost_Hmr", &mut b.rows, &mut prev_len);

    // 3d. inv2
    b.x(hi1); b.x(hi2);
    emit_controlled2(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.inv_prelude);
    if !omit_sg1_mutant {
        ccz_via_dirty2(&mut b, hi1, hi2, h0, m_sg1, d0_ctrl, d1_ctrl);
    }
    b.x(hi2); b.x(hi1);
    b.hmr(h0, m_sg2);
    mark("S3_Inv2_Pre", &mut b.rows, &mut prev_len);
    run_relay_uncontrolled(&mut b, false);
    mark("S3_Inv2_Relay", &mut b.rows, &mut prev_len);
    b.x(hi1); b.x(hi2);
    b.rows.extend_from_slice(&signrec_gated_rows);
    b.x(hi2); b.x(hi1);
    mark("S3_Inv2_Signrec", &mut b.rows, &mut prev_len);

    // 3e. Repay Z(A-Lo & k_lo2, m_bit1) + ctrl2(A-Lo) mask1_inv_phase
    b.x(hi1); b.x(hi2);
    if !omit_bit2_mutant {
        for j in 0..n_lo2 {
            ccz_via_dirty2(&mut b, hi1, hi2, k_lo2[j], m_bit1 + j as u16, d0_ctrl, d1_ctrl);
        }
    }
    emit_controlled2_with_z(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.mask1_inv_phase);
    b.x(hi2); b.x(hi1);
    mark("S3_Mask1Inv", &mut b.rows, &mut prev_len);

    // 3f. inv3_rev
    b.x(hi1); b.x(hi2);
    b.rows.extend(signrec_gated_rows.iter().rev().copied());
    b.x(hi2); b.x(hi1);
    mark("S3_Inv3_Signrec", &mut b.rows, &mut prev_len);
    run_relay_uncontrolled(&mut b, true);
    mark("S3_Inv3_Relay", &mut b.rows, &mut prev_len);
    b.x(hi1); b.x(hi2);
    {
        let d0_p = pass_sub[0];
        if !omit_sg2_mutant {
            ccz_via_dirty2(&mut b, hi1, hi2, d0_p, m_sg2, d0_ctrl, d1_ctrl);
        }
        emit_controlled2(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.inv3_pre_toggle);
        // Uncontrolled compute-phase-uncompute sandwich: rev(pmod) -> gated(x(d0), zero, Z(m_sg2)) -> pmod!
        b.rows.extend(chunks.inv3_pmod.iter().rev().copied());
        emit_controlled2(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.inv3_zero_d0);
        if !omit_sg2_mutant {
            ccz_via_dirty2(&mut b, hi1, hi2, d0_p, m_sg2, d0_ctrl, d1_ctrl);
        }
        b.rows.extend_from_slice(&chunks.inv3_pmod);
        emit_controlled2(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &chunks.inv3_pre_toggle);
        let rev_pmod: Vec<Row> = chunks.inv3_pmod.iter().rev().copied().collect();
        emit_controlled2(&mut b, hi1, hi2, d0_ctrl, d1_ctrl, &rev_pmod);
    }
    b.x(hi2); b.x(hi1);
    mark("S3_Inv3_Pre", &mut b.rows, &mut prev_len);

    // ---- STEP 4: Unified Zero-h0 Repayment on `A-Hi U B` (`r[n-1] | r[n-2] == 1`) ----
    let l_lo: Vec<u16> = r.to_vec();
    let mut y_s1: Vec<u16> = y_in.to_vec();
    let mut r_lo_s1: Vec<u16> = clean.to_vec();
    let [r_top, sign, l_top, hi_copy] = divide_reduced_621_r32(&mut b, &l_lo, &mut y_s1, &mut r_lo_s1);
    assert_eq!(y_s1.len(), 251);
    assert_eq!(r_lo_s1.len(), n);
    // hi_copy = r[n-1] | r[n-2] (0 on A-Lo, 1 on A-Hi U B!)
    b.x(l_lo[n - 1]);
    b.x(l_lo[n - 2]);
    b.x(hi_copy);
    b.ccx(l_lo[n - 1], l_lo[n - 2], hi_copy);
    b.x(l_lo[n - 2]);
    b.x(l_lo[n - 1]);
    mark("S4_P0a_Fwd", &mut b.rows, &mut prev_len);

    let mut r_reg: Vec<u16> = Vec::with_capacity(n + 1);
    r_reg.extend_from_slice(&r_lo_s1);
    r_reg.push(r_top);

    // Unconditional Walk #1 (n-bit, 2-cache [l_top, y_s1[250]] for r >= 64!):
    let emit_walk1 = |b: &mut Builder, rev: bool| {
        let loan = disjoint_pool(&all_wires, &[&l_lo, &r_reg, &[sign, l_top, y_s1[250], hi_copy]]);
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
            crate::point_add::ymask::relay::emit_2n1_canonical(&cfg, &[l_top as i32, y_s1[250] as i32], |kind, a, bc, t| match kind {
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

    let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect();
    let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect();
    let q_ahi_bits = 258 - n; // 131 / 130 / 129
    let y_clean: &[u16] = &y_s1[q_ahi_bits..251]; // n - 7 clean wires on A-Hi U B!
    let y_b_extra: u16 = y_s1[257 - n];           // clean 0 on Regime B (r[n-1] == 1)!
    assert_eq!(y_clean.len(), n - 7);

    // Wire-ordered accumulators for all 6 m_fin cases:
    let mut c_b5b: Vec<u16> = Vec::with_capacity(n - 5);
    c_b5b.push(r_reg[0]);
    c_b5b.extend_from_slice(y_clean);
    c_b5b.push(l_top);

    let mut c_b5a: Vec<u16> = Vec::with_capacity(n - 5);
    c_b5a.push(l_top);
    c_b5a.push(r_reg[0]);
    c_b5a.extend_from_slice(y_clean);
    let mut acc_b5a: Vec<u16> = c_b5a.clone();
    acc_b5a.push(l_rev_hi[0]);

    let mut c_b4a: Vec<u16> = Vec::with_capacity(n - 4);
    c_b4a.push(l_top);
    c_b4a.push(r_reg[0]);
    c_b4a.push(r_reg[1]);
    c_b4a.extend_from_slice(y_clean);
    let mut acc_b4a: Vec<u16> = c_b4a.clone();
    acc_b4a.push(l_rev_hi[0]);

    let mut c_b3a: Vec<u16> = Vec::with_capacity(n - 3);
    c_b3a.push(l_top);
    c_b3a.push(r_reg[0]);
    c_b3a.push(r_reg[1]);
    c_b3a.push(l_lo[0]);
    c_b3a.extend_from_slice(y_clean);
    let mut acc_b3a: Vec<u16> = c_b3a.clone();
    acc_b3a.push(l_rev_hi[0]);

    let mut c_b2: Vec<u16> = Vec::with_capacity(n - 2);
    c_b2.push(l_top);
    c_b2.push(r_reg[0]);
    c_b2.push(r_reg[1]);
    c_b2.push(l_lo[0]);
    c_b2.push(hi_copy);
    c_b2.extend_from_slice(y_clean);
    let mut acc_b2: Vec<u16> = c_b2.clone();
    acc_b2.push(l_rev_hi[0]);

    let mut c_b1: Vec<u16> = Vec::with_capacity(n - 2);
    c_b1.push(r_reg[0]);
    c_b1.push(l_lo[0]);
    c_b1.push(l_top);
    c_b1.push(hi_copy);
    c_b1.push(y_b_extra);
    c_b1.extend_from_slice(y_clean);

    // Split B1 (`r_reg[1] == 1`, freeing `hi_copy === 0`) from m_fin >= 2 (`hi_copy == 1, r_reg[1] == 0`):
    b.cx(r_reg[1], hi_copy);

    // Single-control flag = r_reg[0] (guaranteed 0 on ALL inputs at entry/exit of every band!):
    let flag: u16 = r_reg[0];
    let mut c_b5b_1c: Vec<u16> = Vec::with_capacity(n - 5);
    c_b5b_1c.push(r_reg[1]);
    c_b5b_1c.extend_from_slice(y_clean);
    c_b5b_1c.push(l_top);

    let mut c_b5a_1c: Vec<u16> = Vec::with_capacity(n - 5);
    c_b5a_1c.push(l_top);
    c_b5a_1c.push(r_reg[1]);
    c_b5a_1c.extend_from_slice(y_clean);
    let mut acc_b5a_1c: Vec<u16> = c_b5a_1c.clone();
    acc_b5a_1c.push(l_rev_hi[0]);

    let mut c_b4a_rev: Vec<u16> = Vec::with_capacity(n - 4);
    c_b4a_rev.push(l_top);
    c_b4a_rev.push(r_reg[2]);
    c_b4a_rev.push(r_reg[1]);
    c_b4a_rev.extend_from_slice(y_clean);
    let mut acc_b4a_rev: Vec<u16> = c_b4a_rev.clone();
    acc_b4a_rev.push(l_rev_hi[0]);

    let mut c_b3a_rev: Vec<u16> = Vec::with_capacity(n - 3);
    c_b3a_rev.push(l_top);
    c_b3a_rev.push(r_reg[2]);
    c_b3a_rev.push(r_reg[1]);
    c_b3a_rev.push(l_lo[0]);
    c_b3a_rev.extend_from_slice(y_clean);
    let mut acc_b3a_rev: Vec<u16> = c_b3a_rev.clone();
    acc_b3a_rev.push(l_rev_hi[0]);
    let _ = (&c_b5b, &c_b5a, &acc_b5a);

    // 4.1 B5b (m_fin >= 6: single-control `[flag = r_reg[0]]`, `tmp = r_reg[2]`):
    {
        let en5 = [hi_copy, r_reg[2], r_reg[3], r_reg[4], r_reg[5]];
        let p_fl = disjoint_pool(&all_wires, &[&en5, &[flag]]);
        let toggle_fl = |b: &mut Builder| {
            for k in 2..6 { b.x(r_reg[k]); }
            b.mcx_dirty(&en5, flag, &p_fl);
            for k in 2..6 { b.x(r_reg[k]); }
        };
        toggle_fl(&mut b);
        let en = [flag];
        let tmp = r_reg[2]; // === 0 clean on B5b!
        horner_masked_ge4_0clean_ctrl(&mut b, &en, &c_b5b_1c, tmp, &l_rev_hi[0..n - 6], &r_rev_hi[0..n - 5], &prime, &all_wires);
        negate_mod_0clean(&mut b, &[flag, sign], &c_b5b_1c, &r_rev_hi[0..n - 5], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&c_b5b_1c, &r_rev_hi[1..n - 5], &[flag, tmp]]);
        b.ccx(flag, c_b5b_1c[n - 6], tmp);
        b.x(c_b5b_1c[n - 6]);
        b.ttk_gt(&[flag, c_b5b_1c[n - 6]], &c_b5b_1c[0..n - 6], &r_rev_hi[1..n - 5], tmp, &pool);
        b.x(c_b5b_1c[n - 6]);
        negate_mod_0clean(&mut b, &[flag, tmp], &c_b5b_1c, &r_rev_hi[0..n - 5], &all_wires);
        for j in 0..(n - 6) {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..n - 5], &[flag, l_top]]);
            b.cx(flag, l_top);
            b.zero_test(&en, &r_rev_hi[j + 1..n - 5], l_top, &p_z);
            mcswap(&mut b, &[flag, l_top], c_b5b_1c[j], l_rev_hi[j], &all_wires);
            b.zero_test(&en, &r_rev_hi[j + 1..n - 5], l_top, &p_z);
            b.cx(flag, l_top);
        }
        b.cswap(flag, sign, tmp);
        b.cswap(flag, tmp, l_top); // tmp = r_reg[2] === 0 restored!
        toggle_fl(&mut b);         // flag = r_reg[0] === 0 restored on ALL inputs!
        for k in 2..6 { b.x(r_reg[k]); }
        mcswap(&mut b, &en5, r_reg[1], r_reg[0], &all_wires); // move u_pos[0] -> r_reg[0], restore r_reg[1] = 0!
        for k in 2..6 { b.x(r_reg[k]); }
        b.hmr(r_reg[0], m_u_b5b);  // r_reg[0] === 0 on ALL inputs!
    }
    mark("S4_B5b_Fwd", &mut b.rows, &mut prev_len);

    // 4.2 B5a (m_fin == 5: single-control `[flag = r_reg[0]]`, `tmp = r_reg[2]`):
    {
        let en5 = [hi_copy, r_reg[2], r_reg[3], r_reg[4], r_reg[5]];
        let p_fl = disjoint_pool(&all_wires, &[&en5, &[flag]]);
        let toggle_fl = |b: &mut Builder| {
            for k in 2..5 { b.x(r_reg[k]); }
            b.mcx_dirty(&en5, flag, &p_fl);
            for k in 2..5 { b.x(r_reg[k]); }
        };
        toggle_fl(&mut b);
        let en = [flag];
        let tmp = r_reg[2]; // === 0 clean on B5a!
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b5a_1c, &l_rev_hi[1..n - 5], l_rev_hi[0], &r_rev_hi[0..n - 5], &prime, &all_wires);
        negate_mod_0clean_top1(&mut b, &[flag, sign], &acc_b5a_1c, &r_rev_hi[0..n - 5], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b5a_1c, &r_rev_hi[1..n - 5], &[flag, tmp]]);
        b.ccx(flag, acc_b5a_1c[n - 5], tmp);
        b.x(acc_b5a_1c[n - 5]);
        b.ttk_gt(&[flag, acc_b5a_1c[n - 5], acc_b5a_1c[n - 6]], &acc_b5a_1c[0..n - 6], &r_rev_hi[1..n - 5], tmp, &pool);
        b.x(acc_b5a_1c[n - 5]);
        negate_mod_0clean_top1(&mut b, &[flag, tmp], &acc_b5a_1c, &r_rev_hi[0..n - 5], &all_wires);
        for j in 0..(n - 5) {
            b.cswap(flag, c_b5a_1c[j], l_rev_hi[j]);
        }
        b.cswap(flag, sign, tmp);
        b.cswap(flag, tmp, l_top); // tmp = r_reg[2] === 0 restored!
        toggle_fl(&mut b);         // flag = r_reg[0] === 0 restored!
        for k in 2..5 { b.x(r_reg[k]); }
        mcswap(&mut b, &en5, r_reg[1], r_reg[0], &all_wires); // move u_pos[1] -> r_reg[0], restore r_reg[1] = 0!
        for k in 2..5 { b.x(r_reg[k]); }
        b.hmr(r_reg[0], m_u_b5a);  // r_reg[0] === 0 on ALL inputs!
    }
    mark("S4_B5a_Fwd", &mut b.rows, &mut prev_len);

    // 4.3 B4a (m_fin == 4: hi_copy && !r_reg[2..4] && r_reg[4]):
    {
        b.x(r_reg[2]);
        b.x(r_reg[3]);
        let en = [hi_copy, r_reg[2], r_reg[3], r_reg[4]];
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b4a, &l_rev_hi[1..n - 4], l_rev_hi[0], &r_rev_hi[0..n - 4], &prime, &all_wires);
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], r_reg[3], r_reg[4], sign], &acc_b4a, &r_rev_hi[0..n - 4], &all_wires);
        // Free l_rev_hi[1] (u_pos[1]) via r_reg[0] -> m_u_b4a[0] for sign_W2!
        mcswap(&mut b, &en, r_reg[0], l_rev_hi[1], &all_wires);
        b.hmr(r_reg[0], m_u_b4a[0]);
        mcswap(&mut b, &en, r_reg[0], l_rev_hi[1], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b4a, &r_rev_hi[1..n - 4], &en, &[l_rev_hi[1]]]);
        b.mcx_dirty(&[hi_copy, r_reg[2], r_reg[3], r_reg[4], acc_b4a[n - 4]], l_rev_hi[1], &pool);
        b.x(acc_b4a[n - 4]);
        b.ttk_gt(&[hi_copy, r_reg[2], r_reg[3], r_reg[4], acc_b4a[n - 4], acc_b4a[n - 5]], &acc_b4a[0..n - 5], &r_rev_hi[1..n - 4], l_rev_hi[1], &pool);
        b.x(acc_b4a[n - 4]);
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], r_reg[3], r_reg[4], l_rev_hi[1]], &acc_b4a, &r_rev_hi[0..n - 4], &all_wires);
        mcswap(&mut b, &en, sign, l_rev_hi[1], &all_wires); // sign = sign_W2, l_rev_hi[1] = sign_W1
        for j in 0..(n - 4) {
            mcswap(&mut b, &en, c_b4a[j], l_rev_hi[j], &all_wires);
        }
        // Now c_b4a[0]=l_top=0, c_b4a[1]=r_reg[0]=sign_W1, c_b4a[2]=r_reg[1]=u_pos[2], c_b4a[3..]=u_pos[3..n-4]!
        mcswap(&mut b, &en, r_reg[0], l_top, &all_wires);   // l_top = sign_W1, r_reg[0] = 0
        mcswap(&mut b, &en, r_reg[1], r_reg[0], &all_wires); // r_reg[0] = u_pos[2], r_reg[1] = 0!
        b.x(r_reg[3]);
        b.x(r_reg[2]);
        b.hmr(r_reg[0], m_u_b4a[1]);
    }
    mark("S4_B4a_Fwd", &mut b.rows, &mut prev_len);

    // 4.4 B3a (m_fin == 3: hi_copy && !r_reg[2] && r_reg[3], 1-LSB consume with freed l_lo[0]!):
    {
        b.x(r_reg[2]);
        let en = [hi_copy, r_reg[2], r_reg[3]];
        // Free l_lo[0]: on B3a_AHi (!l_lo[2] -> l_lo[1]===1), clear l_lo[1] & swap; on B3a_B (l_lo[2] -> y_b_extra===0), swap!
        {
            let p_l1 = disjoint_pool(&all_wires, &[&en, &[l_lo[2], l_lo[1]]]);
            b.x(l_lo[2]);
            b.mcx_dirty(&[hi_copy, r_reg[2], r_reg[3], l_lo[2]], l_lo[1], &p_l1);
            mcswap(&mut b, &[hi_copy, r_reg[2], r_reg[3], l_lo[2]], l_lo[0], l_lo[1], &all_wires);
            b.x(l_lo[2]);
            mcswap(&mut b, &[hi_copy, r_reg[2], r_reg[3], l_lo[2]], l_lo[0], y_b_extra, &all_wires);
        }
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b3a, &l_rev_hi[1..n - 3], l_rev_hi[0], &r_rev_hi[0..n - 3], &prime, &all_wires);
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], r_reg[3], sign], &acc_b3a, &r_rev_hi[0..n - 3], &all_wires);
        mcswap(&mut b, &en, r_reg[0], l_rev_hi[1], &all_wires);
        b.hmr(r_reg[0], m_u_b3a_ev[0]);
        mcswap(&mut b, &en, r_reg[0], l_rev_hi[1], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b3a, &r_rev_hi[1..n - 3], &en, &[l_rev_hi[1]]]);
        b.mcx_dirty(&[hi_copy, r_reg[2], r_reg[3], acc_b3a[n - 3]], l_rev_hi[1], &pool);
        b.x(acc_b3a[n - 3]);
        b.ttk_gt(&[hi_copy, r_reg[2], r_reg[3], acc_b3a[n - 3], acc_b3a[n - 4]], &acc_b3a[0..n - 4], &r_rev_hi[1..n - 3], l_rev_hi[1], &pool);
        b.x(acc_b3a[n - 3]);
        negate_mod_0clean_top1(&mut b, &[hi_copy, r_reg[2], r_reg[3], l_rev_hi[1]], &acc_b3a, &r_rev_hi[0..n - 3], &all_wires);
        mcswap(&mut b, &en, sign, l_rev_hi[1], &all_wires);
        for j in 0..(n - 3) {
            mcswap(&mut b, &en, c_b3a[j], l_rev_hi[j], &all_wires);
        }
        // Now c_b3a: l_top=0, r_reg[0]=sign_W1, r_reg[1]=u_pos[2], l_lo[0]=u_pos[3], y_clean=u_pos[4..n-3]!
        mcswap(&mut b, &en, r_reg[0], l_top, &all_wires);
        mcswap(&mut b, &en, r_reg[1], r_reg[0], &all_wires);
        b.hmr(r_reg[0], m_u_b3a_ev[1]);
        mcswap(&mut b, &en, l_lo[0], r_reg[0], &all_wires);
        b.hmr(r_reg[0], m_u_b3a_ev[2]);
        // Restore l_lo[0] & l_lo[1] / y_b_extra!
        {
            let p_l1 = disjoint_pool(&all_wires, &[&en, &[l_lo[2], l_lo[1]]]);
            mcswap(&mut b, &[hi_copy, r_reg[2], r_reg[3], l_lo[2]], l_lo[0], y_b_extra, &all_wires);
            b.x(l_lo[2]);
            mcswap(&mut b, &[hi_copy, r_reg[2], r_reg[3], l_lo[2]], l_lo[0], l_lo[1], &all_wires);
            b.mcx_dirty(&[hi_copy, r_reg[2], r_reg[3], l_lo[2]], l_lo[1], &p_l1);
            b.x(l_lo[2]);
        }
        b.x(r_reg[2]);
    }
    mark("S4_B3a_Fwd", &mut b.rows, &mut prev_len);

    // 4.5 B2 (m_fin == 2: single-control en=[r_reg[2]] via cswap(r_reg[1], r_reg[2], hi_copy), 1-LSB consume!):
    {
        b.cswap(r_reg[1], r_reg[2], hi_copy); // B1 parks r_reg[2] in hi_copy => r_reg[2]===1 UNIQUELY on B2!
        b.cx(r_reg[2], hi_copy);              // hi_copy: 1 -> 0 CLEAN on B2!
        let en = [r_reg[2]];
        {
            b.x(l_lo[1]);
            b.ccx(r_reg[2], l_lo[1], l_lo[0]);
            b.x(l_lo[1]);
            mcswap(&mut b, &[r_reg[2], l_lo[1]], l_lo[0], y_b_extra, &all_wires);
        }
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b2, &l_rev_hi[1..n - 2], l_rev_hi[0], &r_rev_hi[0..n - 2], &prime, &all_wires);
        negate_mod_0clean_top1(&mut b, &[r_reg[2], sign], &acc_b2, &r_rev_hi[0..n - 2], &all_wires);
        b.cswap(r_reg[2], r_reg[0], l_rev_hi[1]);
        b.hmr(r_reg[0], m_u_b2_ev[0]);
        b.cswap(r_reg[2], r_reg[0], l_rev_hi[1]);
        let pool = disjoint_pool(&all_wires, &[&acc_b2, &r_rev_hi[1..n - 2], &en, &[l_rev_hi[1]]]);
        b.ccx(r_reg[2], acc_b2[n - 2], l_rev_hi[1]);
        b.x(acc_b2[n - 2]);
        b.ttk_gt(&[r_reg[2], acc_b2[n - 2], acc_b2[n - 3]], &acc_b2[0..n - 3], &r_rev_hi[1..n - 2], l_rev_hi[1], &pool);
        b.x(acc_b2[n - 2]);
        negate_mod_0clean_top1(&mut b, &[r_reg[2], l_rev_hi[1]], &acc_b2, &r_rev_hi[0..n - 2], &all_wires);
        b.cswap(r_reg[2], sign, l_rev_hi[1]);
        for j in 0..(n - 2) {
            b.cswap(r_reg[2], c_b2[j], l_rev_hi[j]);
        }
        // Now c_b2: l_top=0, r_reg[0]=sign_W1, r_reg[1]=u_pos[2], l_lo[0]=u_pos[3], hi_copy=u_pos[4] (parked!), y_clean=u_pos[5..n-2]!
        b.cswap(r_reg[2], r_reg[0], l_top);
        b.cswap(r_reg[2], r_reg[1], r_reg[0]);
        b.hmr(r_reg[0], m_u_b2_ev[1]);
        b.cswap(r_reg[2], l_lo[0], r_reg[0]);
        b.hmr(r_reg[0], m_u_b2_ev[2]);
        {
            mcswap(&mut b, &[r_reg[2], l_lo[1]], l_lo[0], y_b_extra, &all_wires);
            b.x(l_lo[1]);
            b.ccx(r_reg[2], l_lo[1], l_lo[0]);
            b.x(l_lo[1]);
        }
        b.cswap(r_reg[1], r_reg[2], hi_copy); // restores B1 (r_reg[1]==1), leaves B2 (r_reg[1]==0, hi_copy=u_pos[4]) untouched!
    }
    mark("S4_B2_Fwd", &mut b.rows, &mut prev_len);

    // 4.6 B1 (m_fin == 1: r_reg[1] == 1; hi_copy === 0 holds parked u_pos across Walk #2 -> k_hmr = 2/3!):
    {
        let en = [r_reg[1]];
        b.cx(r_reg[1], l_lo[0]); // l_lo[0]: 1 -> 0 clean!
        s4_2lsb_fwd(&mut b, &en, &c_b1, None, &l_rev_hi[0..n - 1], &r_rev_hi[0..n - 1], sign, &m_u_b1_odd, &m_u_b1_ev, &prime, &all_wires);
        b.cx(r_reg[1], l_lo[0]); // restore l_lo[0] = 1!
    }
    mark("S4_B1_Fwd", &mut b.rows, &mut prev_len);

    // ---- S4 Unconditional 0-cache Walk #2 -> Uncontrolled S5.1 + Z(k, m_b0/m_shared) + rev(S5.1) -> rev(Walk #2) ----
    // Note: `hi_copy` is excluded from Walk #2 loan AND never read in S4_S51_Z, preserving parked `u_pos` on B1 & B2!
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

    // Uncontrolled S5.1 (`sign === 0` on A-Lo => exact identity!) + Z repayment on B (`l_lo[m]`) & A-Hi (`!l_lo[m] & l_lo[m-1]`):
    {
        b.x(r_reg[n]); // r_reg[n] = aux0_hi === 0 clean on ALL inputs!
        let all_no_hi = all_wires_without(&all_wires, &[hi_copy]);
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

        b.rows.extend_from_slice(&sub.rows);
        if !omit_mbit0_mutant {
            // Regime B (`l_lo[m] == 1`): k[1..m] -> m_shared[1..m], k[0] -> m_b0, k[m] -> m_shared[0]!
            for j in 1..m {
                b.cz_via_dirty(l_lo[m], k_n[j], m_shared + j as u16, d0_ctrl);
            }
            b.cz_via_dirty(l_lo[m], k_n[0], m_b0, d0_ctrl);
            b.cz_via_dirty(l_lo[m], k_n[m], m_shared, d0_ctrl);
            // Regime A-Hi (`!l_lo[m] && l_lo[m - 1] == 1`): k[0..m] -> m_shared[0..m]!
            b.x(l_lo[m]);
            for j in 0..m {
                ccz_via_dirty2(&mut b, l_lo[m], l_lo[m - 1], k_n[j], m_shared + j as u16, d0_ctrl, d1_ctrl);
            }
            b.x(l_lo[m]);
        }
        b.rows.extend(sub.rows.iter().rev().copied());
        b.x(r_reg[n]);
    }
    mark("S4_S51_Z", &mut b.rows, &mut prev_len);

    emit_walk2(&mut b, true);
    mark("S4_Walk2_Rev", &mut b.rows, &mut prev_len);

    // ---- S4 Reverse B1 -> B2 -> B3a -> B4a -> B5a -> B5b ----
    // 4.6' rev(B1):
    {
        let en = [r_reg[1]];
        b.cx(r_reg[1], l_lo[0]);
        s4_2lsb_rev(&mut b, &en, &c_b1, None, &l_rev_hi[0..n - 1], &r_rev_hi[0..n - 1], sign, &m_u_b1_odd, &m_u_b1_ev, omit_mu_mutant, d0_ctrl, &prime, &all_wires);
        b.cx(r_reg[1], l_lo[0]);
    }
    mark("S4_B1_Rev", &mut b.rows, &mut prev_len);

    // 4.5' rev(B2): single-control en=[r_reg[2]] 1-LSB reverse!
    {
        b.cswap(r_reg[1], r_reg[2], hi_copy); // B1 parks r_reg[2] in hi_copy => r_reg[2]===1 UNIQUELY on B2!
        let en = [r_reg[2]];
        {
            b.x(l_lo[1]);
            b.ccx(r_reg[2], l_lo[1], l_lo[0]);
            b.x(l_lo[1]);
            mcswap(&mut b, &[r_reg[2], l_lo[1]], l_lo[0], y_b_extra, &all_wires);
        }
        b.cswap(r_reg[2], r_reg[0], l_top);
        for j in 0..(n - 2) {
            b.cswap(r_reg[2], c_b2[j], l_rev_hi[j]);
        }
        b.cswap(r_reg[2], sign, l_rev_hi[1]);
        negate_mod_0clean_top1(&mut b, &[r_reg[2], l_rev_hi[1]], &acc_b2, &r_rev_hi[0..n - 2], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b2, &r_rev_hi[1..n - 2], &en, &[l_rev_hi[1]]]);
        b.x(acc_b2[n - 2]);
        b.ttk_gt(&[r_reg[2], acc_b2[n - 2], acc_b2[n - 3]], &acc_b2[0..n - 3], &r_rev_hi[1..n - 2], l_rev_hi[1], &pool);
        b.x(acc_b2[n - 2]);
        b.ccx(r_reg[2], acc_b2[n - 2], l_rev_hi[1]);
        negate_mod_0clean_top1(&mut b, &[r_reg[2], sign], &acc_b2, &r_rev_hi[0..n - 2], &all_wires);
        uncompute_lsb_odd_slices_top1(&mut b, &en, &c_b2, &l_rev_hi[1..n - 2], l_rev_hi[0], &r_rev_hi[0..n - 2], 3, &prime, &all_wires);
        if !omit_mu_mutant {
            b.cz_via_dirty(r_reg[2], l_rev_hi[1], m_u_b2_ev[0], d0_ctrl);
            b.cz_via_dirty(r_reg[2], l_rev_hi[2], m_u_b2_ev[1], d0_ctrl);
            b.cz_via_dirty(r_reg[2], l_rev_hi[3], m_u_b2_ev[2], d0_ctrl);
        }
        {
            mcswap(&mut b, &[r_reg[2], l_lo[1]], l_lo[0], y_b_extra, &all_wires);
            b.x(l_lo[1]);
            b.ccx(r_reg[2], l_lo[1], l_lo[0]);
            b.x(l_lo[1]);
        }
        b.cx(r_reg[2], hi_copy); // restore hi_copy === 1 on B2!
        b.cswap(r_reg[1], r_reg[2], hi_copy);
    }
    mark("S4_B2_Rev", &mut b.rows, &mut prev_len);

    // 4.4' rev(B3a): single-control `[flag = r_reg[0]]` 1-LSB reverse!
    {
        let en3 = [hi_copy, r_reg[2], r_reg[3]];
        let p_fl = disjoint_pool(&all_wires, &[&en3, &[flag]]);
        let toggle_fl = |b: &mut Builder| {
            b.x(r_reg[2]);
            b.mcx_dirty(&en3, flag, &p_fl);
            b.x(r_reg[2]);
        };
        toggle_fl(&mut b);
        let en = [flag];
        {
            b.x(l_lo[2]);
            b.ccx(flag, l_lo[2], l_lo[1]);
            mcswap(&mut b, &[flag, l_lo[2]], l_lo[0], l_lo[1], &all_wires);
            b.x(l_lo[2]);
            mcswap(&mut b, &[flag, l_lo[2]], l_lo[0], y_b_extra, &all_wires);
        }
        b.cswap(flag, r_reg[2], l_top);
        for j in 0..(n - 3) {
            b.cswap(flag, c_b3a_rev[j], l_rev_hi[j]);
        }
        b.cswap(flag, sign, l_rev_hi[1]);
        negate_mod_0clean_top1(&mut b, &[flag, l_rev_hi[1]], &acc_b3a_rev, &r_rev_hi[0..n - 3], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b3a_rev, &r_rev_hi[1..n - 3], &[flag, l_rev_hi[1]]]);
        b.x(acc_b3a_rev[n - 3]);
        b.ttk_gt(&[flag, acc_b3a_rev[n - 3], acc_b3a_rev[n - 4]], &acc_b3a_rev[0..n - 4], &r_rev_hi[1..n - 3], l_rev_hi[1], &pool);
        b.x(acc_b3a_rev[n - 3]);
        b.ccx(flag, acc_b3a_rev[n - 3], l_rev_hi[1]);
        negate_mod_0clean_top1(&mut b, &[flag, sign], &acc_b3a_rev, &r_rev_hi[0..n - 3], &all_wires);
        uncompute_lsb_odd_slices_top1(&mut b, &en, &c_b3a_rev, &l_rev_hi[1..n - 3], l_rev_hi[0], &r_rev_hi[0..n - 3], 3, &prime, &all_wires);
        if !omit_mu_mutant {
            b.cz_via_dirty(flag, l_rev_hi[1], m_u_b3a_ev[0], d0_ctrl);
            b.cz_via_dirty(flag, l_rev_hi[2], m_u_b3a_ev[1], d0_ctrl);
            b.cz_via_dirty(flag, l_rev_hi[3], m_u_b3a_ev[2], d0_ctrl);
        }
        {
            mcswap(&mut b, &[flag, l_lo[2]], l_lo[0], y_b_extra, &all_wires);
            b.x(l_lo[2]);
            mcswap(&mut b, &[flag, l_lo[2]], l_lo[0], l_lo[1], &all_wires);
            b.ccx(flag, l_lo[2], l_lo[1]);
            b.x(l_lo[2]);
        }
        toggle_fl(&mut b); // r_reg[2] === 0 restored -> flag = r_reg[0] === 0 on ALL inputs!
    }
    mark("S4_B3a_Rev", &mut b.rows, &mut prev_len);

    // 4.3' rev(B4a): single-control `[flag = r_reg[0]]`!
    {
        let en4 = [hi_copy, r_reg[2], r_reg[3], r_reg[4]];
        let p_fl = disjoint_pool(&all_wires, &[&en4, &[flag]]);
        let toggle_fl = |b: &mut Builder| {
            b.x(r_reg[2]); b.x(r_reg[3]);
            b.mcx_dirty(&en4, flag, &p_fl);
            b.x(r_reg[3]); b.x(r_reg[2]);
        };
        toggle_fl(&mut b);
        let en = [flag];
        b.cswap(flag, r_reg[2], l_top);
        for j in 0..(n - 4) {
            b.cswap(flag, c_b4a_rev[j], l_rev_hi[j]);
        }
        b.cswap(flag, sign, l_rev_hi[1]);
        negate_mod_0clean_top1(&mut b, &[flag, l_rev_hi[1]], &acc_b4a_rev, &r_rev_hi[0..n - 4], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b4a_rev, &r_rev_hi[1..n - 4], &[flag, l_rev_hi[1]]]);
        b.x(acc_b4a_rev[n - 4]);
        b.ttk_gt(&[flag, acc_b4a_rev[n - 4], acc_b4a_rev[n - 5]], &acc_b4a_rev[0..n - 5], &r_rev_hi[1..n - 4], l_rev_hi[1], &pool);
        b.x(acc_b4a_rev[n - 4]);
        b.ccx(flag, acc_b4a_rev[n - 4], l_rev_hi[1]);
        negate_mod_0clean_top1(&mut b, &[flag, sign], &acc_b4a_rev, &r_rev_hi[0..n - 4], &all_wires);
        uncompute_lsb_odd_slices_top1(&mut b, &en, &c_b4a_rev, &l_rev_hi[1..n - 4], l_rev_hi[0], &r_rev_hi[0..n - 4], 2, &prime, &all_wires);
        if !omit_mu_mutant {
            b.cz_via_dirty(flag, l_rev_hi[1], m_u_b4a[0], d0_ctrl);
            b.cz_via_dirty(flag, l_rev_hi[2], m_u_b4a[1], d0_ctrl);
        }
        toggle_fl(&mut b);
    }
    mark("S4_B4a_Rev", &mut b.rows, &mut prev_len);

    // 4.2' rev(B5a): single-control `[flag = r_reg[0]]`, `tmp = r_reg[2]`!
    {
        let en5 = [hi_copy, r_reg[2], r_reg[3], r_reg[4], r_reg[5]];
        let p_fl = disjoint_pool(&all_wires, &[&en5, &[flag]]);
        let toggle_fl = |b: &mut Builder| {
            for k in 2..5 { b.x(r_reg[k]); }
            b.mcx_dirty(&en5, flag, &p_fl);
            for k in 2..5 { b.x(r_reg[k]); }
        };
        toggle_fl(&mut b);
        let en = [flag];
        let tmp = r_reg[2];
        b.cswap(flag, tmp, l_top);
        b.cswap(flag, sign, tmp);
        for j in 0..(n - 5) {
            b.cswap(flag, c_b5a_1c[j], l_rev_hi[j]);
        }
        negate_mod_0clean_top1(&mut b, &[flag, tmp], &acc_b5a_1c, &r_rev_hi[0..n - 5], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc_b5a_1c, &r_rev_hi[1..n - 5], &[flag, tmp]]);
        b.x(acc_b5a_1c[n - 5]);
        b.ttk_gt(&[flag, acc_b5a_1c[n - 5], acc_b5a_1c[n - 6]], &acc_b5a_1c[0..n - 6], &r_rev_hi[1..n - 5], tmp, &pool);
        b.x(acc_b5a_1c[n - 5]);
        b.ccx(flag, acc_b5a_1c[n - 5], tmp);
        negate_mod_0clean_top1(&mut b, &[flag, sign], &acc_b5a_1c, &r_rev_hi[0..n - 5], &all_wires);
        uncompute_lsb_odd_slices_top1(&mut b, &en, &c_b5a_1c, &l_rev_hi[1..n - 5], l_rev_hi[0], &r_rev_hi[0..n - 5], 1, &prime, &all_wires);
        if !omit_mu_mutant {
            b.cz_via_dirty(flag, l_rev_hi[1], m_u_b5a, d0_ctrl);
        }
        toggle_fl(&mut b);
    }
    mark("S4_B5a_Rev", &mut b.rows, &mut prev_len);

    // 4.1' rev(B5b): single-control `[flag = r_reg[0]]`, `tmp = r_reg[2]`!
    {
        let en5 = [hi_copy, r_reg[2], r_reg[3], r_reg[4], r_reg[5]];
        let p_fl = disjoint_pool(&all_wires, &[&en5, &[flag]]);
        let toggle_fl = |b: &mut Builder| {
            for k in 2..6 { b.x(r_reg[k]); }
            b.mcx_dirty(&en5, flag, &p_fl);
            for k in 2..6 { b.x(r_reg[k]); }
        };
        toggle_fl(&mut b);
        let en = [flag];
        let tmp = r_reg[2];
        b.cswap(flag, tmp, l_top);
        b.cswap(flag, sign, tmp);
        for j in 0..(n - 6) {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..n - 5], &[flag, l_top]]);
            b.cx(flag, l_top);
            b.zero_test(&en, &r_rev_hi[j + 1..n - 5], l_top, &p_z);
            mcswap(&mut b, &[flag, l_top], c_b5b_1c[j], l_rev_hi[j], &all_wires);
            b.zero_test(&en, &r_rev_hi[j + 1..n - 5], l_top, &p_z);
            b.cx(flag, l_top);
        }
        negate_mod_0clean(&mut b, &[flag, tmp], &c_b5b_1c, &r_rev_hi[0..n - 5], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&c_b5b_1c, &r_rev_hi[1..n - 5], &[flag, tmp]]);
        b.x(c_b5b_1c[n - 6]);
        b.ttk_gt(&[flag, c_b5b_1c[n - 6]], &c_b5b_1c[0..n - 6], &r_rev_hi[1..n - 5], tmp, &pool);
        b.x(c_b5b_1c[n - 6]);
        b.ccx(flag, c_b5b_1c[n - 6], tmp);
        negate_mod_0clean(&mut b, &[flag, sign], &c_b5b_1c, &r_rev_hi[0..n - 5], &all_wires);
        {
            b.x(r_rev_hi[0]);
            b.ccx(flag, r_rev_hi[0], l_rev_hi[0]);
            b.x(r_rev_hi[0]);
        }
        b.reverse(|b| {
            horner_masked_ge4_0clean_ctrl(b, &en, &c_b5b_1c, tmp, &l_rev_hi[0..n - 6], &r_rev_hi[0..n - 5], &prime, &all_wires);
        });
        let p_ge2 = disjoint_pool(&all_wires, &[&r_rev_hi[1..n - 5], &[flag, tmp]]);
        b.cx(flag, tmp);
        b.zero_test(&en, &r_rev_hi[1..n - 5], tmp, &p_ge2);
        {
            let p_z = disjoint_pool(&all_wires, &[&c_b5b_1c, &[flag, tmp, r_rev_hi[0], l_rev_hi[0]]]);
            b.mcx_dirty(&[flag, tmp, r_rev_hi[0]], l_rev_hi[0], &p_z);
            b.zero_test(&[flag, tmp, r_rev_hi[0]], &c_b5b_1c, l_rev_hi[0], &p_z);
            let cc_odd = [flag, tmp, r_rev_hi[0], l_rev_hi[0]];
            let r_sub = &r_rev_hi[0..n - 5];
            let mut va = VirtualAcc::new(&c_b5b_1c);
            va.add1_odd(&mut b, &cc_odd, r_sub, &all_wires);
            for j in (0..256usize).rev() {
                va.dbl_odd(&mut b, &cc_odd, r_sub, None, false, &all_wires);
                if matches!(j, 32 | 10 | 4 | 0) { va.sub1_odd(&mut b, &cc_odd, r_sub, &all_wires); }
                else if j == 6 { va.add1_odd(&mut b, &cc_odd, r_sub, &all_wires); }
            }
            va.finish(&mut b, &cc_odd, &all_wires);
        }
        if !omit_mu_mutant {
            b.ccx(flag, tmp, l_top);
            b.cz_via_dirty(l_top, l_rev_hi[0], m_u_b5b, d0_ctrl);
            b.ccx(flag, tmp, l_top);
        }
        b.zero_test(&en, &r_rev_hi[1..n - 5], tmp, &p_ge2);
        b.cx(flag, tmp);
        toggle_fl(&mut b);
    }
    mark("S4_B5b_Rev", &mut b.rows, &mut prev_len);

    b.cx(r_reg[1], hi_copy);
    emit_walk1(&mut b, true);
    mark("S4_Walk1_Rev", &mut b.rows, &mut prev_len);

    // Uncompute hi_copy = r[n-1] | r[n-2] and reverse divide_reduced_621_r32!
    b.x(l_lo[n - 1]);
    b.x(l_lo[n - 2]);
    b.ccx(l_lo[n - 1], l_lo[n - 2], hi_copy);
    b.x(hi_copy);
    b.x(l_lo[n - 2]);
    b.x(l_lo[n - 1]);
    b.reverse(|b| {
        let mut y_tmp = y_in.to_vec();
        let mut r_tmp = clean.to_vec();
        let _ = divide_reduced_621_r32(b, &l_lo, &mut y_tmp, &mut r_tmp);
    });
    // Clear all 2n + 1 private classical bits!
    for off in 0..(2 * n + 1) as u16 {
        b.rows.push([4, bit0 + off, NONE, NONE]);
    }
    mark("S4_P0a_Rev", &mut b.rows, &mut prev_len);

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
        let mut exp = p_secp() - U256::from(2u64);
        let mut base = x % p_secp();
        let mut res = U256::from(1u64);
        while !exp.is_zero() {
            if exp.bit(0) { res = mul_mod_p(res, base); }
            base = mul_mod_p(base, base);
            exp >>= 1;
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

    fn eval_mul_621_batch(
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
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                let yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                if inject_corners {
                    match lane {
                        // A-Lo (r < 2^{n-2}):
                        0..=15 => { rv &= top2 - U256::from(1u64); }
                        // A-Hi (2^{n-2} <= r < 2^{n-1}):
                        16..=31 => { rv = (rv & (top2 - U256::from(1u64))) | top2; }
                        // B (r >= 2^{n-1}) corners:
                        32 => { rv = top_bit + U256::from(15u64); } // B1 odd
                        33 => { rv = top_bit + U256::from(16u64); } // B1 even t=4
                        34 => { rv = top_bit + U256::from(18u64); } // B1 even t=1
                        35 => { rv = top_bit + U256::from(20u64); } // B1 even t=2
                        36 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); } // B2 g=2
                        37 => { rv = U256::from(3u64) * ((top_bit >> 1) - U256::from(5u64)); }  // B2/B3a g=3
                        38 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); } // B3a g=5
                        39 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(29u64)); } // B4a g=9
                        40 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(31u64)); } // B5a g=17
                        41 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(37u64)); } // B5b g=33
                        _ => { rv |= top_bit; }
                    }
                }
                if rv < U256::from(64u64) { continue; }
                if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                let y_out = mul_mod_p(yv, rv);
                let prod = yv.widening_mul::<256, 4, 512, 8>(rv);
                let p512 = alloy_primitives::Uint::<512, 8>::from_limbs([
                    p.as_limbs()[0], p.as_limbs()[1], p.as_limbs()[2], p.as_limbs()[3], 0, 0, 0, 0,
                ]);
                let k_val = U256::from_limbs_slice(&(prod / p512).as_limbs()[0..4]);
                if y_out < k_val * c_secp { continue; }
                break (rv, yv, y_out);
            };
            vec_r[lane] = rv;
            vec_y_out[lane] = y_out;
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
            if got_y != vec_y_out[lane] {
                if vb < 8 { eprintln!("  [MUL621 FAIL n={n}] lane={lane:2} r={:#x} r_ok={} ph={}", vec_r[lane], got_r == vec_r[lane], (sim.phase >> lane) & 1); }
                vb += 1;
            }
            if got_r != vec_r[lane] { rb += 1; }
        }
        let anc = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
        let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
        let ph = sim.phase.count_ones() as usize;
        (vb, rb, anc, pd, ph)
    }

    #[test]
    fn test_mul_621_step1_and_prim_cert() {
        // 1. Unit cert of step_div_folded + step_pack_folded on n = 127 (64 shots RegA + RegB State 1/2)
        let n = 127usize;
        let m = n - 1;
        let (r_w, y_w, clean_w, pass_w) = canonical_621_wires_n(n);
        let all_wires: Vec<u16> = (0..621u16).collect();
        let mut b = Builder::new();
        b.opt627 = true;
        for j in 0..256usize {
            step_pack_folded(&mut b, &r_w[0..m], &clean_w[0..m], r_w[m], y_w[j], &all_wires);
        }
        for j in (0..256usize).rev() {
            step_div_folded(&mut b, &r_w[0..m], &clean_w[0..m], r_w[m], y_w[j], &all_wires);
        }
        let mut h = Shake256::default();
        h.update(b"step-folded-unit-621");
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(b"step-folded-unit-621-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(621, 65536, &mut xof_sim);
        let mut st = SimExecState::new();
        let mut init_q = vec![0u64; 621];
        for i in 0..621usize {
            if clean_w.contains(&(i as u16)) { continue; }
            let mut b8 = [0u8; 8];
            xof.read(&mut b8);
            init_q[i] = u64::from_le_bytes(b8);
            sim.qubits[i] = init_q[i];
        }
        let mut op_buf = Vec::with_capacity(65536);
        for chunk in b.rows.chunks(65536) {
            op_buf.clear();
            for &r in chunk { op_buf.push(row_to_op(r)); }
            sim.apply_chunk(&mut st, op_buf.iter());
        }
        let bad = (0..621usize).filter(|&i| sim.qubits[i] != init_q[i]).count();
        assert_eq!(bad, 0, "step_pack_folded + step_div_folded roundtrip FAILED!");
        eprintln!("[M] MUL_621 step_pack_folded+step_div_folded 256-step roundtrip: 0/64 errors, ops={}", b.rows.len());
        let _ = pass_w;
    }

    #[test]
    fn test_i2_620_halfpp_breaks_and_offswitch() {
        use std::sync::atomic::Ordering;
        let n = 125usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + 124) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + 124) as u16..620u16).collect();

        BIG4_N125_HALFPP_OVERRIDE.store(1, Ordering::Relaxed);
        DEV_BIG4_N125_HALFPP_BREAK.store(0, Ordering::Relaxed);
        let (b_off, sc_off) = emit_mul_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let raw_off = b_off.rows.len();
        eprintln!("[M] I2_620 OFF-SWITCH: raw_ops={raw_off}");
        for &(name, ops, ccx) in &sc_off.stages {
            if name.ends_with("_Rev") { eprintln!("    OFF {name:20}: ops={ops:10} ccx={ccx:9}"); }
        }
        drop(b_off);

        BIG4_N125_HALFPP_OVERRIDE.store(2, Ordering::Relaxed);
        let (b_on, sc_on) = emit_mul_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b_on.rows);
        eprintln!("[M] I2_620 ON: raw_ops={} delta={:+} ccx={} hmr={} max_q={}", cs.ops, cs.ops as i64 - raw_off as i64, cs.ccx, cs.hmr, cs.max_q.unwrap());
        for &(name, ops, ccx) in &sc_on.stages {
            if name.ends_with("_Rev") { eprintln!("    ON  {name:20}: ops={ops:10} ccx={ccx:9}"); }
        }
        assert!(cs.max_q.unwrap() <= 619);

        let eval_i2 = |rows: &[Row], seed: &[u8]| -> (usize, usize, usize, usize, usize) {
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
            // Force ALL B1..B5a odd & even (t=0,1,2,3,4) corners!
            for lane in 0..64usize {
                let mask = 1u64 << lane;
                let (rv, y_in, y_out) = loop {
                    let mut buf = [0u8; 64]; xof.read(&mut buf);
                    let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                    let mut yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                    match lane {
                        0..=7 => { let g = U256::from(1u64); let mut rp = (rv | top_bit) & !U256::from(0xffu64); rp |= U256::from(1u64) << (lane % 5); rv = g * rp; }
                        8..=15 => { let g = U256::from(2u64); let mut rp = ((rv >> 1) | (top_bit >> 1)) & !U256::from(0xffu64); rp |= U256::from(1u64) << (lane % 5); rv = g * rp; yv = ((yv / g) | U256::from(1u64)) * g; }
                        16..=23 => { let g = U256::from(5u64); let mut rp = ((rv >> 2) | (top_bit >> 2)) & !U256::from(0xffu64); rp |= U256::from(1u64) << (lane % 5); rv = g * rp; yv = ((yv / g) | U256::from(1u64)) * g; }
                        24..=31 => { let g = U256::from(9u64); let mut rp = ((rv >> 3) | (top_bit >> 3)) & !U256::from(0xffu64); rp |= U256::from(1u64) << (lane % 5); rv = g * rp; yv = ((yv / g) | U256::from(1u64)) * g; }
                        32..=39 => { let g = U256::from(17u64); let mut rp = ((rv >> 4) | (top_bit >> 4)) & !U256::from(0xffu64); rp |= U256::from(1u64) << (lane % 5); rv = g * rp; yv = ((yv / g) | U256::from(1u64)) * g; }
                        _ => {}
                    }
                    let c_secp = U256::from(0x1_0000_03d1u64);
                    if rv < U256::from(64u64) || rv >= (U256::from(1u64) << n) || yv < rv * c_secp || yv >= p - U256::from(3u64) * rv { continue; }
                    if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                    if (yv % rv).is_zero() && yv.bit(255) { continue; }
                    let yi = mul_mod_p(yv, inv_mod_p(rv));
                    break (rv, yi, yv);
                };
                exp_r[lane] = rv;
                exp_out[lane] = y_out;
                for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
                for j in 0..256 { if y_in.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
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
                    if vb < 12 { eprintln!("  [I2_620 FAIL] lane={lane:2} r={:#x} r_ok={} ph={}", exp_r[lane], gr==exp_r[lane], (sim.phase>>lane)&1); }
                    vb += 1;
                }
            }
            let anc = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
            let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
            let ph = sim.phase.count_ones() as usize;
            (vb, rb, anc, pd, ph)
        };

        let res_clean = eval_i2(&b_on.rows, b"i2-halfpp-corners");
        eprintln!("[M] I2_620 ON CORNERS: res={:?}", res_clean);
        assert_eq!(res_clean, (0, 0, 0, 0, 0), "I2_620 ON corners FAILED!");
        drop(b_on);

        for brk in 1..=4u8 {
            DEV_BIG4_N125_HALFPP_BREAK.store(brk, Ordering::Relaxed);
            let (bb, _) = emit_mul_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let res = eval_i2(&bb.rows, b"i2-halfpp-brk");
            let errs = res.0 + res.1 + res.2 + res.3 + res.4;
            eprintln!("[M] I2_HALFPP_BREAK_{brk}: caught={} res={:?}", errs > 0, res);
            assert!(errs > 0, "I2 Half-PP break control {brk} was NOT caught!");
        }
        DEV_BIG4_N125_HALFPP_BREAK.store(0, Ordering::Relaxed);
        BIG4_N125_HALFPP_OVERRIDE.store(0, Ordering::Relaxed);
        eprintln!("[M] I2_620_HALFPP_CERT: 100% PASS (off-switch + 64 corners + 4/4 breaks caught!)");
    }

    #[test]
    fn test_mul_621_all_n_cert() {
        for n in [127usize, 128usize, 129usize] {
            let (r_w, y_w, clean_w, pass_w) = canonical_621_wires_n(n);
            let (mut b, sc) = emit_mul_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let cs = cuts::piece_stats(&b.rows);
            let max_q = cs.max_q.expect("non-empty mul_621");
            assert!(max_q <= 620, "MUL_621 n={n} max_q={max_q} > 620!");
            let (vb, rb, anc, pd, ph) = eval_mul_621_batch(n, &b.rows, format!("mul621-n{n}-clean-v1").as_bytes(), true);
            eprintln!(
                "[M] MUL_P0B_621_N{n} 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={vb}/64 r_bad={rb} anc={anc} pd={pd} ph={ph}",
                cs.ops, cs.ccx, cs.hmr
            );
            for (name, ops, ccx) in &sc.stages {
                eprintln!("    stage {name:20}: ops={ops:10} ccx={ccx:10}");
            }
            assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "MUL_621 n={n} clean FAILED!");

            // Firing value poison control (append 1 X on y[0], pop right after — zero clone!):
            b.rows.push([6, y_w[0], NONE, NONE]);
            let (vvb, _, _, _, _) = eval_mul_621_batch(n, &b.rows, format!("mul621-n{n}-valpoison-v1").as_bytes(), true);
            b.rows.pop();
            eprintln!("[M] MUL_P0B_621_N{n} VALUE-POISON: val_bad={vvb}/64");
            assert_eq!(vvb, 64, "MUL_621 n={n} value poison MUST fire!");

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
                eprintln!("[M] MUL_P0B_621_N{n} POST621: post_ops={body_ops} post_ccx={post_ccx} post_max_q={post_max_q}");
                assert!(post_max_q <= 620, "MUL_621 n={n} POST621 max_q={post_max_q} > 620!");
            }
            drop(b);

            // Firing phase poison controls (each dropped immediately after eval -> peak 1x RAM!):
            {
                let (bp, _) = emit_mul_621_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
                let (pvb, prb, panc, ppd, pph) = eval_mul_621_batch(n, &bp.rows, format!("mul621-n{n}-poison-v1").as_bytes(), true);
                eprintln!("[M] MUL_P0B_621_N{n} PHASE-POISON(m_bit0): val_bad={pvb} ph={pph}/64");
                assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
                assert!(pph > 0, "MUL_621 n={n} m_bit0 poison MUST fire!");
            }
            {
                let (bmu, _) = emit_mul_621_impl(&r_w, &y_w, &clean_w, &pass_w, 60_000, false, false, false, false, true);
                let (_, _, _, _, mph) = eval_mul_621_batch(n, &bmu.rows, format!("mul621-n{n}-mupoison-v1").as_bytes(), true);
                eprintln!("[M] MUL_P0B_621_N{n} PHASE-POISON(m_u): ph={mph}/64");
                assert!(mph > 0, "MUL_621 n={n} m_u poison MUST fire!");
            }
            {
                let (bsg1, _) = emit_mul_621_impl(&r_w, &y_w, &clean_w, &pass_w, 60_000, false, false, true, false, false);
                let (_, _, _, _, sph) = eval_mul_621_batch(n, &bsg1.rows, format!("mul621-n{n}-mbit1poison-v1").as_bytes(), true);
                eprintln!("[M] MUL_P0B_621_N{n} PHASE-POISON(A-Lo m_bit1): ph={sph}/64");
                assert!(sph > 0, "MUL_621 n={n} A-Lo m_bit1 poison MUST fire!");
            }
        }
    }

    #[test]
    fn test_mul_621_all_n_4096_shots() {
        for n in [127usize, 128usize, 129usize] {
            let (r_w, y_w, clean_w, pass_w) = canonical_621_wires_n(n);
            let (b, _) = emit_mul_621_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let cs = cuts::piece_stats(&b.rows);
            let max_q = cs.max_q.expect("non-empty mul_621");
            assert!(max_q <= 620);
            let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0, 0, 0, 0, 0);
            for batch in 0..64usize {
                let tag = format!("mul621-n{n}-4096-b{batch:03}");
                let (vb, rb, anc, pd, ph) = eval_mul_621_batch(n, &b.rows, tag.as_bytes(), false);
                tvb += vb;
                trb += rb;
                tanc += anc;
                tpd += pd;
                tph += ph;
            }
            eprintln!(
                "[M] MUL_P0B_621_N{n} 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={tvb}/4096 r_bad={trb} anc={tanc} pd={tpd} ph={tph}",
                cs.ops, cs.ccx, cs.hmr
            );
            assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0), "MUL_621 n={n} 4096-shot FAILED!");
        }
    }
}
