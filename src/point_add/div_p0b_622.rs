//! Exact `Q = 622` (`max_q <= 621`, `C = 128`, `pass = 110`) `Sym-(128, 128)` modular division core (`I4`/`I12`).
//!
//! Narrows `emit_div_624` (`C = 129`, `pass = 110`, `peak = 623`) by 1 clean qubit to `C = 128`, `peak = 622`
//! via a Two-Regime `r[127]` split inside `S3..S5` that preserves the exact 132-bit classical scratch block:
//! - **S1 (`divide_reduced_622_r16`):** under `r >= 16` (`Q_r < 2^252`), 4 zero-gate shifts for `j = 1..4`
//!   free 4 clean wires (`r_top`, `sign`, `l_top`, `hi = r[127]`) from `clean[0..128]`.
//! - **S2 (`Walk #1`):** unconditional `n = 128` `emit_2n1_canonical` with 1 clean cache (`l_top`).
//! - **S3..S5 Two-Regime Split (`hi = r[127]`):**
//!   - **Regime A (`r < 2^127`, `hi == 0`):** `n = 127` decompressed stage using `merged (3..=116)` +
//!     `virtual_high (117..=126)` + `short_naf_0clean_top1_core (127)`, 3-pass nested-conjugation
//!     `emit_controlled` over `S3c`, `Walk #2 (n=127)`, `three_step_swap_mod_r_1clean`, and `pack_reduced_0clean`.
//!   - **Regime B (`r >= 2^127`, `hi == 1`):** `Q_r < 2^129` frees `125` clean wires (`c_base[0..125]`);
//!     direct `horner_consume_msb_top1_ctrl` (`m_fin = 1, 2, 3`, 5-echo `+2^{-256}*P`) + `horner_masked_ge4_0clean_ctrl`
//!     (`m_fin >= 4`) + `Walk #2 (n=128, 2 caches)` + `pack_zk_hi_top1`.
//!   - **Synchronized `Hmr`:** unconditional `Hmr(sign -> m_s1)` and 2-batch `Hmr(m_gu[0..126])` across both regimes.
//! - **S6a (`horner_0clean`):** 1-sweep `short_naf_0clean_core` + 0-clean `adjust_even_0clean`.
//! - **S6b (`Walk #3/#4` + `repair_quad_odd_slices_0clean`):** `Hmr(y[0..4])` frees 4 clean wires
//!   (`sign_s6, aux_s6, cache_s6, hi_s6 = r[127]`) for `Walk #3`, dual Regime A/B phase repayment, `Walk #4`,
//!   and hybrid odd-slice 4-bit recovery of `y[0..4]` with exact 4-bit phase repayment.
//! - **S7a/S7b (`three_step_swap_s7a_0clean` + `p2_long_div_0clean`):** exact 0-clean fused swap and long division
//!   (domain `r >= 16`, `Y < P - 3*r`, `Y >= r*C`, `(r|Y => Y < 2^255)`, failure probability `< 2^{-95}`).

use super::*;

// =========================================================================
// 1. 0-CLEAN / 1-CLEAN ARITHMETIC PRIMITIVES
// =========================================================================

/// Exact `divide_reduced` for `empty = true` with `r >= 16` (`div >= 16`):
/// performs 4 zero-gate shifts for `j = 1..4` (since `Q_r < 2^{steps - 4}`), freeing 4 clean wires
/// `[c_step, f1, f2, f3]` from `hi[0..n]` (`n = 128`) and returning `lo` of length `steps - 4`!
pub(super) fn divide_reduced_622_r16(
    b: &mut Builder,
    div: &[u16],
    lo: &mut Vec<u16>,
    hi: &mut Vec<u16>,
) -> [u16; 4] {
    let n = div.len();
    let steps = lo.len();
    assert!(n >= 8 && hi.len() == n && steps >= n);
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
    // Only compute flags for j = 5..n (flags 1..4 are identically 1 since div >= 16).
    for j in (5..n).rev() {
        flag(b, j);
    }
    // Pop 4 untouched clean wires hi[n-4..n] -> free4!
    let f3 = hi.pop().unwrap();
    let f2 = hi.pop().unwrap();
    let f1 = hi.pop().unwrap();
    let mut clean = hi.pop().unwrap();
    // 4 zero-gate shifts of lo[steps-1 .. steps-4] into hi[0..4] (q_1..q_4 === 0 since div >= 16).
    for _ in 0..4 {
        hi.insert(0, lo.pop().unwrap());
    }
    assert_eq!(hi.len(), n);
    assert_eq!(lo.len(), steps - 4);

    // Remaining steps j = 5..=steps:
    for j in 5..=steps {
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

/// Exact 0-clean restoring division (`empty == false`):
/// `(div[0..n], lo[0..steps], hi[0..n]) -> (div, Q[0..steps], R[0..n])` with ZERO extra clean wires!
pub(super) fn divide_reduced_0clean(
    b: &mut Builder,
    div: &[u16],
    lo: &mut Vec<u16>,
    hi: &mut Vec<u16>,
) {
    let n = div.len();
    let steps = lo.len();
    assert!(n >= 2 && hi.len() == n);
    for _ in 0..steps {
        let high = hi.pop().unwrap();
        hi.insert(0, lo.pop().unwrap());
        reduce_624(b, div, hi, high);
        b.x(high);
        lo.insert(0, high);
    }
}

/// Exact 0-clean unitary inverse of `divide_reduced_0clean`:
/// `(div[0..n], lo[0..steps]=Q, hi[0..n]=R) -> (div, Q*div + R [steps bits], 0^n)` with ZERO extra clean wires!
pub(super) fn pack_reduced_0clean(
    b: &mut Builder,
    div: &[u16],
    lo: &mut Vec<u16>,
    hi: &mut Vec<u16>,
) {
    let n = div.len();
    let steps = lo.len();
    assert!(n >= 2 && hi.len() == n);
    for _ in 0..steps {
        let q_j = lo.remove(0);
        let hi_cur = hi.clone();
        b.reverse(|b| {
            reduce_624(b, div, &hi_cur, q_j);
            b.x(q_j);
        });
        let old_lo_top = hi.remove(0);
        lo.push(old_lo_top);
        hi.push(q_j);
    }
}

/// Exact 0-clean `(y_s[sh..B]) +/-= k_s` using dirty padding from `all_wires` (no carry-out).
pub(super) fn asym_0fire_no_ov(
    b: &mut Builder,
    k_s: &[u16],
    y_s: &[u16],
    sh: usize,
    is_sub: bool,
    all_wires: &[u16],
) {
    let n = k_s.len();
    let b_bits = y_s.len();
    let w = b_bits - sh;
    let pad_len = w - n;
    let d_pool = disjoint_pool(all_wires, &[y_s, k_s]);
    assert!(d_pool.len() >= pad_len);
    let d_pad = &d_pool[..pad_len];
    let mut a_ext = Vec::with_capacity(w);
    a_ext.extend_from_slice(k_s);
    a_ext.extend_from_slice(d_pad);
    let y_hi = &y_s[sh..b_bits];
    let y_top = &y_s[sh + n..b_bits];
    if is_sub {
        b.ttk_sub(&a_ext, y_hi, None);
        b.ttk_add(d_pad, y_top, None);
    } else {
        b.ttk_add(&a_ext, y_hi, None);
        b.ttk_sub(d_pad, y_top, None);
    }
}

/// Exact 0-clean modular negation `a <- (r - a) mod r` for `0 <= a < r < 2^n`, controlled on `ctrls`.
/// Uses 2-pass dirty echo on 1 dirty wire `d` from `all_wires`; invariant predicate `P = all(ctrls) & [a != 0] & [a != r]`.
pub(super) fn negate_mod_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    r: &[u16],
    all_wires: &[u16],
) {
    let n = a.len();
    assert_eq!(r.len(), n);
    let pool = disjoint_pool(all_wires, &[a, r, ctrls]);
    let d = pool[0];
    let pool_d = &pool[1..];
    let toggle_p = |b: &mut Builder| {
        // d ^= all(ctrls) & [a != 0] & [a != r] = all(ctrls) ^ (all(ctrls) & [a == 0]) ^ (all(ctrls) & [a == r])
        b.mcx_dirty(ctrls, d, pool_d);
        b.zero_test(ctrls, a, d, pool_d);
        for i in 0..n {
            b.cx(r[i], a[i]);
        }
        b.zero_test(ctrls, a, d, pool_d);
        for i in 0..n {
            b.cx(r[i], a[i]);
        }
    };
    let pass_inv = |b: &mut Builder| {
        for &q in a {
            b.cx(d, q);
        }
        b.ttk_ctrl_add(&[d], r, a, None, pool_d);
        b.inc_dirty(&[d], a, None, pool_d);
    };
    toggle_p(b);
    pass_inv(b);
    toggle_p(b);
    pass_inv(b);
}

#[derive(Copy, Clone)]
enum CarryIn {
    Zero,
    One,
    Wire(u16),
}

/// 1-sweep Iron-Law-safe `TTK` compare-and-subtract with 1-bit carry-in `cin`:
/// `f_new = f_old ^ (all(ctrls) & [x < a + cin])`, and if `all(ctrls) && !f_new`: `x <- (x - a - cin) mod 2^n`!
/// Exact when `f_old == 1` guarantees `x < a + cin` (as in modular doubling).
fn gated_reduce_many_622_cin(
    b: &mut Builder,
    a: &[u16],
    x: &[u16],
    f: u16,
    ctrls: &[u16],
    cin: CarryIn,
    pool: &[u16],
) {
    let k = a.len() - 1;
    assert!(k > 0 && a.len() == x.len() && !ctrls.is_empty());
    let d = pool[0];
    let p_d = &pool[1..];
    let mut c_ak = Vec::with_capacity(ctrls.len() + 2);
    c_ak.extend_from_slice(ctrls);
    c_ak.push(a[k]);
    let mut c_xak = c_ak.clone();
    c_xak.push(x[k]);
    let mut c_f = Vec::with_capacity(ctrls.len() + 1);
    c_f.extend_from_slice(ctrls);
    c_f.push(f);

    b.xs(x);
    for i in 0..=k {
        b.cx(a[i], x[i]);
    }
    b.mcx_dirty(&c_ak, f, p_d);
    for i in (1..k).rev() {
        b.cx(a[i], a[i + 1]);
    }
    b.cx(a[0], a[1]);
    match cin {
        CarryIn::Zero => {}
        CarryIn::One => b.x(a[0]),
        CarryIn::Wire(cw) => b.cx(cw, a[0]),
    }
    for i in 0..k {
        b.ccx(x[i], a[i], a[i + 1]);
    }
    b.mcx_dirty(&c_xak, f, p_d);
    b.x(f);
    for i in 0..=k {
        b.ccx(d, a[i], x[i]);
        b.cx(d, x[i]);
    }
    b.mcx_dirty(&c_f, d, p_d);
    b.ccx(d, a[k], x[k]);
    for i in (0..k).rev() {
        b.ccx(x[i], a[i], a[i + 1]);
        b.ccx(d, a[i], x[i]);
    }
    b.mcx_dirty(&c_f, d, p_d);
    for &v in x {
        b.cx(d, v);
    }
    b.x(f);
    match cin {
        CarryIn::Zero => {}
        CarryIn::One => b.x(a[0]),
        CarryIn::Wire(cw) => b.cx(cw, a[0]),
    }
    b.cx(a[0], a[1]);
    for i in 1..k {
        b.cx(a[i], a[i + 1]);
    }
    for i in 0..=k {
        b.cx(a[i], x[i]);
    }
    b.xs(x);
}

/// 1-sweep top-bit-constant-1 `TTK` compare-and-subtract with 1-bit carry-in `cin`:
/// `r_hi = r_lo[0..m] + 2^m`, `x_hi = x_lo[0..m] + 2^m * x_top` (`m >= 2`).
fn gated_reduce_many_622_cin_top1(
    b: &mut Builder,
    r_lo: &[u16],
    x_lo: &[u16],
    x_top: u16,
    f: u16,
    ctrls: &[u16],
    cin: CarryIn,
    pool: &[u16],
) {
    let k = r_lo.len() - 1;
    assert!(k > 0 && r_lo.len() == x_lo.len() && !ctrls.is_empty());
    let d = pool[0];
    let p_d = &pool[1..];
    let mut c_t_rk = Vec::with_capacity(ctrls.len() + 3);
    c_t_rk.extend_from_slice(ctrls);
    c_t_rk.push(x_top);
    c_t_rk.push(r_lo[k]);
    let mut c_t_xrk = c_t_rk.clone();
    c_t_xrk.push(x_lo[k]);
    let mut c_t = Vec::with_capacity(ctrls.len() + 1);
    c_t.extend_from_slice(ctrls);
    c_t.push(x_top);
    let mut c_f = Vec::with_capacity(ctrls.len() + 1);
    c_f.extend_from_slice(ctrls);
    c_f.push(f);
    let mut c_f_xrk = Vec::with_capacity(ctrls.len() + 3);
    c_f_xrk.extend_from_slice(ctrls);
    c_f_xrk.push(f);
    c_f_xrk.push(x_lo[k]);
    c_f_xrk.push(r_lo[k]);
    let mut c_f_rk = Vec::with_capacity(ctrls.len() + 2);
    c_f_rk.extend_from_slice(ctrls);
    c_f_rk.push(f);
    c_f_rk.push(r_lo[k]);

    b.xs(x_lo);
    for i in 0..=k {
        b.cx(r_lo[i], x_lo[i]);
    }
    // Step 1a: f ^= ctrls & x_top & r_lo_orig[k]
    b.mcx_dirty(&c_t_rk, f, p_d);
    for i in (1..k).rev() {
        b.cx(r_lo[i], r_lo[i + 1]);
    }
    b.cx(r_lo[0], r_lo[1]);
    match cin {
        CarryIn::Zero => {}
        CarryIn::One => b.x(r_lo[0]),
        CarryIn::Wire(cw) => b.cx(cw, r_lo[0]),
    }
    for i in 0..k {
        b.ccx(x_lo[i], r_lo[i], r_lo[i + 1]);
    }
    // Step 1b: f ^= (ctrls & x_top & x_lo[k] & r_lo[k]) ^ (ctrls & !x_top) => f_new = !sub!
    b.mcx_dirty(&c_t_xrk, f, p_d);
    b.x(x_top);
    b.mcx_dirty(&c_t, f, p_d);
    b.x(x_top);

    // Step 2a: x_top ^= sub ^ (sub & x_lo[k] & r_lo[k]) (sub = ctrls & !f_new)
    b.x(f);
    b.mcx_dirty(&c_f, x_top, p_d);
    b.mcx_dirty(&c_f_xrk, x_top, p_d);

    // Step 3: d-controlled subtraction on x_lo[0..=k]
    for i in 0..=k {
        b.ccx(d, r_lo[i], x_lo[i]);
        b.cx(d, x_lo[i]);
    }
    b.mcx_dirty(&c_f, d, p_d);
    b.ccx(d, r_lo[k], x_lo[k]);
    for i in (0..k).rev() {
        b.ccx(x_lo[i], r_lo[i], r_lo[i + 1]);
        b.ccx(d, r_lo[i], x_lo[i]);
    }
    b.mcx_dirty(&c_f, d, p_d);
    for &v in x_lo {
        b.cx(d, v);
    }
    b.x(f);

    match cin {
        CarryIn::Zero => {}
        CarryIn::One => b.x(r_lo[0]),
        CarryIn::Wire(cw) => b.cx(cw, r_lo[0]),
    }
    b.cx(r_lo[0], r_lo[1]);
    for i in 1..k {
        b.cx(r_lo[i], r_lo[i + 1]);
    }
    // Step 2b: now r_lo[k] == r_lo_orig[k] -> x_top ^= sub & r_lo_orig[k] => net x_top ^= sub & !borrow!
    b.x(f);
    b.mcx_dirty(&c_f_rk, x_top, p_d);
    b.x(f);

    for i in 0..=k {
        b.cx(r_lo[i], x_lo[i]);
    }
    b.xs(x_lo);
}

/// Odd-`r` (`r[0] == 1`) 0-clean modular doubling controlled on `ctrls` (plus `r[0]`):
/// `if all(ctrls) && r[0] == 1: a <- (2 * a + bit_in) mod r`.
/// Note: `ctrls` may include `r[0]` (deduplicated), and must be disjoint from `a` and `r[1..n]`.
pub(super) fn double_mod_odd_only_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    r: &[u16],
    bit_in: Option<u16>,
    const_one: bool,
    all_wires: &[u16],
) {
    let n = a.len();
    assert_eq!(r.len(), n);
    assert!(n >= 3);
    let mut en_odd = Vec::with_capacity(ctrls.len() + 1);
    en_odd.extend_from_slice(ctrls);
    if !en_odd.contains(&r[0]) {
        en_odd.push(r[0]);
    }
    let mut ex_bit = en_odd.clone();
    if let Some(bq) = bit_in {
        if !ex_bit.contains(&bq) {
            ex_bit.push(bq);
        }
    }
    let pool = disjoint_pool(all_wires, &[a, r, &ex_bit]);
    b.rot_left(&en_odd, a, 1, &pool);
    if const_one {
        gated_reduce_many_622_cin(b, &r[1..n], &a[1..n], a[0], &en_odd, CarryIn::Zero, &pool);
    } else if let Some(bq) = bit_in {
        b.x(bq);
        gated_reduce_many_622_cin(b, &r[1..n], &a[1..n], a[0], &en_odd, CarryIn::Wire(bq), &pool);
        let mut xor_c = en_odd.clone();
        if !xor_c.contains(&bq) {
            xor_c.push(bq);
        }
        b.mcx_dirty(&xor_c, a[0], &pool);
        b.x(bq);
    } else {
        gated_reduce_many_622_cin(b, &r[1..n], &a[1..n], a[0], &en_odd, CarryIn::One, &pool);
        b.mcx_dirty(&en_odd, a[0], &pool);
    }
}

/// Iron-Law-safe 1-sweep modular reduce (`gated_reduce_624` generalized to arbitrary `ctrls`):
/// When `all(ctrls) == 0`, `f` is NEVER read unconditionally (even if `f` is dirty!), leaving `(x, f)` untouched!
/// When `all(ctrls) == 1`, `f` is updated by `f ^= [x < a]` and `x -= a` iff the new `f == 0`!
fn gated_reduce_many_622(
    b: &mut Builder,
    a: &[u16],
    x: &[u16],
    f: u16,
    ctrls: &[u16],
    pool: &[u16],
) {
    let k = a.len() - 1;
    assert!(k > 0 && a.len() == x.len() && !ctrls.is_empty());
    let d = pool[0];
    let p_d = &pool[1..];
    let mut c_ak = Vec::with_capacity(ctrls.len() + 2);
    c_ak.extend_from_slice(ctrls);
    c_ak.push(a[k]);
    let mut c_xak = c_ak.clone();
    c_xak.push(x[k]);
    let mut c_f = Vec::with_capacity(ctrls.len() + 1);
    c_f.extend_from_slice(ctrls);
    c_f.push(f);

    b.xs(x);
    for i in 1..=k {
        b.cx(a[i], x[i]);
    }
    b.mcx_dirty(&c_ak, f, p_d);
    for i in (1..k).rev() {
        b.cx(a[i], a[i + 1]);
    }
    for i in 0..k {
        b.ccx(x[i], a[i], a[i + 1]);
    }
    b.mcx_dirty(&c_xak, f, p_d);
    b.x(f);
    for i in 0..=k {
        b.ccx(d, a[i], x[i]);
        b.cx(d, x[i]);
    }
    b.mcx_dirty(&c_f, d, p_d);
    b.ccx(d, a[k], x[k]);
    for i in (0..k).rev() {
        b.ccx(x[i], a[i], a[i + 1]);
        b.ccx(d, a[i], x[i]);
    }
    b.mcx_dirty(&c_f, d, p_d);
    for &v in x {
        b.cx(d, v);
    }
    b.x(f);
    for i in 1..k {
        b.cx(a[i], a[i + 1]);
    }
    for i in 1..=k {
        b.cx(a[i], x[i]);
    }
    b.xs(x);
}

/// Iron-Law-safe `double_mod_even_m`: when `all(ctrls) == 0`, `fire` may be ARBITRARY DIRTY and is never
/// corrupted or used to corrupt `acc`! When `all(ctrls) == 1`, `fire` MUST be `|0>` clean (returns `|0>`).
pub(super) fn double_mod_even_iron_safe(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_reg: &[u16],
    bit_in: Option<u16>,
    fire: u16,
    all_wires: &[u16],
) {
    let m_len = m_reg.len();
    assert_eq!(acc.len(), m_len);
    assert!(!ctrls.is_empty());
    let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
    cc_b.extend_from_slice(ctrls);
    if let Some(bi) = bit_in {
        if !cc_b.contains(&bi) {
            cc_b.push(bi);
        }
    }
    let pool_m = disjoint_pool(all_wires, &[acc, m_reg, &[fire], &cc_b]);
    assert!(pool_m.len() >= m_len + ctrls.len() + 1);

    // 1. Shift (acc, fire) left by 1 controlled on ctrls (0 ops when ctrls == 0!)
    if ctrls.len() >= 2 {
        let mut word = acc.to_vec();
        word.push(fire);
        b.rot_left(ctrls, &word, 1, &pool_m);
    } else {
        for &v in acc {
            b.cswap(ctrls[0], fire, v);
        }
    }
    // 2. Inject bit_in at 2^t controlled on cc_b
    if bit_in.is_some() {
        first_bit_624(b, m_reg, acc, true, &cc_b, fire, &pool_m);
    }
    // 3. Iron-Law-safe 1-sweep gated modular reduction (safe on dirty fire when ctrls == 0!)
    assert!(
        !m_reg.iter().any(|q| ctrls.contains(q)),
        "double_mod_even_iron_safe: ctrls aliases m_reg"
    );
    gated_reduce_many_622(b, m_reg, acc, fire, ctrls, &pool_m);
    // 4. Reset fire (gated strictly on ctrls)
    b.mcx_dirty(ctrls, fire, &pool_m);
    if bit_in.is_some() {
        b.mcx_dirty(&cc_b, fire, &pool_m);
    }
    first_bit_624(b, m_reg, acc, false, ctrls, fire, &pool_m);
}

/// Exact 0-clean modular doubling:
/// `if all(ctrls): a <- (2 * a + (bit_in ? 2^t : 0)) mod r` where `t = ctz(r)`, `0 <= a < r < 2^n`, `2^t | a`!
pub(super) fn double_mod_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    r: &[u16],
    bit_in: Option<u16>,
    all_wires: &[u16],
) {
    let n = a.len();
    double_mod_odd_only_0clean(b, ctrls, a, r, bit_in, false, all_wires);
    let mut en_even = Vec::with_capacity(ctrls.len() + 1);
    en_even.extend_from_slice(ctrls);
    en_even.push(r[0]);
    b.x(r[0]);
    double_mod_even_iron_safe(b, &en_even, &a[1..n], &r[1..n], bit_in, a[0], all_wires);
    b.x(r[0]);
}

/// Exact 0-clean `double_mod_0clean` injecting a compile-time constant bit `cbit: bool`!
pub(super) fn double_mod_const_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    r: &[u16],
    cbit: bool,
    all_wires: &[u16],
) {
    if !cbit {
        double_mod_0clean(b, ctrls, a, r, None, all_wires);
        return;
    }
    let n = a.len();
    double_mod_odd_only_0clean(b, ctrls, a, r, None, true, all_wires);
    let mut en_even = Vec::with_capacity(ctrls.len() + 1);
    en_even.extend_from_slice(ctrls);
    en_even.push(r[0]);
    b.x(r[0]);
    double_mod_even_iron_safe(b, &en_even, &a[1..n], &r[1..n], Some(r[0]), a[0], all_wires);
    b.x(r[0]);
}

/// Emits a pure X/CX/CCX sub-circuit controlled on `en == 1` using 1 dirty loan wire `d_loan`:
/// 1. 3-pass exact `O(N)` nested-conjugation stripping (`G; U; G` -> `G; ctrl(en, U); G` for `G^2 = I`,
///    pairing `CCX`, then `CX`, then `X` inside balanced frames so paired gates stay 100% uncontrolled!).
/// 2. Consecutive unpaired `CCX` shared-control factoring (`4*k -> 2*k + 2` CCXs).
pub(super) fn emit_controlled(b: &mut Builder, en: u16, d_loan: u16, sub_rows: &[Row]) {
    let len = sub_rows.len();
    let canon = |r: Row| -> Row {
        if r[0] == 13 && r[1] > r[2] { [13, r[2], r[1], r[3]] } else { r }
    };
    let mut bracket = vec![0i8; len];
    const MAX_SPAN: usize = 16384;
    for target_op in [13u16, 8u16, 6u16] {
        let mut frames: Vec<(std::collections::HashMap<Row, usize>, Vec<(Row, usize)>)> =
            vec![(std::collections::HashMap::new(), Vec::new())];
        for i in 0..len {
            match bracket[i] {
                1 => {
                    frames.push((std::collections::HashMap::new(), Vec::new()));
                    continue;
                }
                -1 => {
                    frames.pop();
                    continue;
                }
                _ => {}
            }
            if sub_rows[i][0] != target_op {
                continue;
            }
            let key = canon(sub_rows[i]);
            let (map, order) = frames.last_mut().unwrap();
            if let Some(&prev) = map.get(&key) {
                if i - prev <= MAX_SPAN {
                    bracket[prev] = 1;
                    bracket[i] = -1;
                    while let Some(&(k, idx)) = order.last() {
                        if idx < prev {
                            break;
                        }
                        order.pop();
                        if map.get(&k) == Some(&idx) {
                            map.remove(&k);
                        }
                    }
                    continue;
                }
            }
            map.insert(key, i);
            order.push((key, i));
        }
    }

    let mut idx = 0usize;
    while idx < len {
        if bracket[idx] != 0 {
            let row = sub_rows[idx];
            debug_assert!(
                match row[0] {
                    6 => row[1] != en,
                    8 => row[1] != en && row[2] != en,
                    13 => row[1] != en && row[2] != en && row[3] != en,
                    _ => false,
                }
            );
            b.rows.push(row);
            idx += 1;
            continue;
        }
        let row = sub_rows[idx];
        match row[0] {
            6 => {
                let t = row[1];
                debug_assert!(t != en && t != d_loan);
                b.cx(en, t);
                idx += 1;
            }
            8 => {
                let (a, t) = (row[1], row[2]);
                debug_assert!(a != en && t != en && a != d_loan && t != d_loan);
                b.ccx(en, a, t);
                idx += 1;
            }
            13 => {
                let find_run = |shared: u16| -> Vec<(u16, u16)> {
                    let mut run: Vec<(u16, u16)> = Vec::new();
                    let mut b_wires: Vec<u16> = Vec::new();
                    let mut t_wires: Vec<u16> = Vec::new();
                    let mut k = idx;
                    while k < len && bracket[k] == 0 && sub_rows[k][0] == 13 {
                        let (c1, c2, t) = (sub_rows[k][1], sub_rows[k][2], sub_rows[k][3]);
                        let other = if c1 == shared {
                            c2
                        } else if c2 == shared {
                            c1
                        } else {
                            break;
                        };
                        if t == shared || t == en || t == d_loan || b_wires.contains(&t) || t_wires.contains(&other) {
                            break;
                        }
                        run.push((other, t));
                        b_wires.push(other);
                        t_wires.push(t);
                        k += 1;
                    }
                    run
                };
                let r1 = find_run(row[1]);
                let r2 = if row[2] != row[1] { find_run(row[2]) } else { Vec::new() };
                let (shared, run) = if r2.len() > r1.len() { (row[2], r2) } else { (row[1], r1) };
                debug_assert!(shared != en && shared != d_loan);
                if run.len() >= 2 {
                    b.ccx(en, shared, d_loan);
                    for &(bw, t) in &run {
                        debug_assert!(bw != en && bw != d_loan && t != en && t != d_loan);
                        b.ccx(d_loan, bw, t);
                    }
                    b.ccx(en, shared, d_loan);
                    for &(bw, t) in &run {
                        b.ccx(d_loan, bw, t);
                    }
                    idx += run.len();
                } else {
                    let (a, bw, t) = (row[1], row[2], row[3]);
                    debug_assert!(
                        a != en && bw != en && t != en && a != d_loan && bw != d_loan && t != d_loan
                    );
                    b.ccx(en, a, d_loan);
                    b.ccx(d_loan, bw, t);
                    b.ccx(en, a, d_loan);
                    b.ccx(d_loan, bw, t);
                    idx += 1;
                }
            }
            op => panic!("emit_controlled: unsupported op {op}"),
        }
    }
}

/// Top-bit-constant-1 (`r = m_lo[0..n-1] + 2^{n-1}`) 0-clean modular negation `a <- (r - a) mod r`:
/// NEVER touches the implicit top bit wire `r[n-1]`, so `r[n-1]` can safely act as an outer control!
pub(super) fn negate_mod_0clean_top1(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    m_lo: &[u16],
    all_wires: &[u16],
) {
    let n = a.len();
    assert_eq!(m_lo.len(), n - 1);
    let pool = disjoint_pool(all_wires, &[a, m_lo, ctrls]);
    let d = pool[0];
    let pool_d = &pool[1..];
    let toggle_p = |b: &mut Builder| {
        b.mcx_dirty(ctrls, d, pool_d);
        b.zero_test(ctrls, a, d, pool_d);
        for i in 0..n - 1 {
            b.cx(m_lo[i], a[i]);
        }
        b.x(a[n - 1]);
        b.zero_test(ctrls, a, d, pool_d);
        b.x(a[n - 1]);
        for i in 0..n - 1 {
            b.cx(m_lo[i], a[i]);
        }
    };
    let pass_inv = |b: &mut Builder| {
        for &q in a {
            b.cx(d, q);
        }
        b.ttk_ctrl_add(&[d], m_lo, &a[..n - 1], Some(a[n - 1]), pool_d);
        b.cx(d, a[n - 1]);
        b.inc_dirty(&[d], a, None, pool_d);
    };
    toggle_p(b);
    pass_inv(b);
    toggle_p(b);
    pass_inv(b);
}

/// Top-bit-constant-1 odd-`r` 0-clean modular doubling (`r = m_lo[0..n-1] + 2^{n-1}`, `r[0] == 1`).
pub(super) fn double_mod_odd_only_0clean_top1(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    m_lo: &[u16],
    bit_in: Option<u16>,
    const_one: bool,
    all_wires: &[u16],
) {
    let n = a.len();
    assert_eq!(m_lo.len(), n - 1);
    assert!(n >= 4);
    let mut en_odd = Vec::with_capacity(ctrls.len() + 1);
    en_odd.extend_from_slice(ctrls);
    if !en_odd.contains(&m_lo[0]) {
        en_odd.push(m_lo[0]);
    }
    let mut ex_bit = en_odd.clone();
    if let Some(bq) = bit_in {
        if !ex_bit.contains(&bq) {
            ex_bit.push(bq);
        }
    }
    let pool = disjoint_pool(all_wires, &[a, m_lo, &ex_bit]);
    b.rot_left(&en_odd, a, 1, &pool);
    if const_one {
        gated_reduce_many_622_cin_top1(b, &m_lo[1..n - 1], &a[1..n - 1], a[n - 1], a[0], &en_odd, CarryIn::Zero, &pool);
    } else if let Some(bq) = bit_in {
        b.x(bq);
        gated_reduce_many_622_cin_top1(b, &m_lo[1..n - 1], &a[1..n - 1], a[n - 1], a[0], &en_odd, CarryIn::Wire(bq), &pool);
        let mut xor_c = en_odd.clone();
        if !xor_c.contains(&bq) {
            xor_c.push(bq);
        }
        b.mcx_dirty(&xor_c, a[0], &pool);
        b.x(bq);
    } else {
        gated_reduce_many_622_cin_top1(b, &m_lo[1..n - 1], &a[1..n - 1], a[n - 1], a[0], &en_odd, CarryIn::One, &pool);
        b.mcx_dirty(&en_odd, a[0], &pool);
    }
}

/// Top-bit-constant-1 Iron-Law-safe `double_mod_even` (`m = m_lo[0..k] + 2^k`, `acc.len() == k + 1`, `m_lo != 0`).
pub(super) fn double_mod_even_iron_safe_top1(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_lo: &[u16],
    bit_in: Option<u16>,
    fire: u16,
    all_wires: &[u16],
) {
    let k = m_lo.len();
    assert_eq!(acc.len(), k + 1);
    assert!(!ctrls.is_empty() && k >= 2);
    let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
    cc_b.extend_from_slice(ctrls);
    if let Some(bi) = bit_in {
        if !cc_b.contains(&bi) {
            cc_b.push(bi);
        }
    }
    let pool_m = disjoint_pool(all_wires, &[acc, m_lo, &[fire], &cc_b]);
    let d_top = pool_m[0];
    let p_d = &pool_m[1..];
    let mut m_pad: Vec<u16> = Vec::with_capacity(k + 1);
    m_pad.extend_from_slice(m_lo);
    m_pad.push(d_top);

    // 1. Shift (acc, fire) left by 1 controlled on ctrls
    if ctrls.len() >= 2 {
        let mut word = acc.to_vec();
        word.push(fire);
        b.rot_left(ctrls, &word, 1, p_d);
    } else {
        for &v in acc {
            b.cswap(ctrls[0], fire, v);
        }
    }
    // 2. Inject bit_in at 2^t (m_pad[k] = d_top is NEVER read by first_bit_624!)
    if bit_in.is_some() {
        first_bit_624(b, &m_pad, acc, true, &cc_b, fire, p_d);
    }
    // 3. Iron-Law-safe 1-sweep top-bit-1 modular reduction (3x smaller than sub+add!)
    gated_reduce_many_622_cin_top1(b, m_lo, &acc[..k], acc[k], fire, ctrls, CarryIn::Zero, p_d);
    // 4. Reset fire (m_pad[k] NEVER read by first_bit_624!)
    b.mcx_dirty(ctrls, fire, p_d);
    if bit_in.is_some() {
        b.mcx_dirty(&cc_b, fire, p_d);
    }
    first_bit_624(b, &m_pad, acc, false, ctrls, fire, p_d);
}

pub(super) fn double_mod_0clean_top1(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    m_lo: &[u16],
    bit_in: Option<u16>,
    all_wires: &[u16],
) {
    let n = a.len();
    double_mod_odd_only_0clean_top1(b, ctrls, a, m_lo, bit_in, false, all_wires);
    let mut en_even = Vec::with_capacity(ctrls.len() + 1);
    en_even.extend_from_slice(ctrls);
    en_even.push(m_lo[0]);
    b.x(m_lo[0]);
    double_mod_even_iron_safe_top1(b, &en_even, &a[1..n], &m_lo[1..n - 1], bit_in, a[0], all_wires);
    b.x(m_lo[0]);
}


/// Zero-gate virtual rotation wrapper for `0`-clean modular doubling/halving loops (`0.000 lambda`).
/// Eliminates all internal controlled `rot_left` calls across `K`-step loops (emitting at most 1 at `finish`,
/// and 0 whenever `net_sh % w == 0`).
pub(super) struct VirtualAcc<'a> {
    pub(super) orig: &'a [u16],
    pub(super) cur: Vec<u16>,
    pub(super) net_sh: isize,
}

impl<'a> VirtualAcc<'a> {
    pub(super) fn new(a: &'a [u16]) -> Self {
        Self { orig: a, cur: a.to_vec(), net_sh: 0 }
    }
    pub(super) fn dbl_odd_top1(
        &mut self, b: &mut Builder, ctrls: &[u16], m_lo: &[u16],
        bit_in: Option<u16>, const_one: bool, all: &[u16],
    ) {
        self.cur.rotate_right(1);
        self.net_sh += 1;
        double_mod_odd_only_0clean_top1_norot(b, ctrls, &self.cur, m_lo, bit_in, const_one, all);
    }
    pub(super) fn hlv_odd_top1(
        &mut self, b: &mut Builder, ctrls: &[u16], m_lo: &[u16],
        bit_in: Option<u16>, const_one: bool, all: &[u16],
    ) {
        b.reverse(|b| double_mod_odd_only_0clean_top1_norot(b, ctrls, &self.cur, m_lo, bit_in, const_one, all));
        self.cur.rotate_left(1);
        self.net_sh -= 1;
    }
    pub(super) fn add1_odd_top1(&self, b: &mut Builder, cc: &[u16], m_lo: &[u16], all: &[u16]) {
        b.reverse(|b| double_mod_odd_only_0clean_top1_norot(b, cc, &self.cur, m_lo, None, false, all));
        double_mod_odd_only_0clean_top1_norot(b, cc, &self.cur, m_lo, None, true, all);
    }
    pub(super) fn sub1_odd_top1(&self, b: &mut Builder, cc: &[u16], m_lo: &[u16], all: &[u16]) {
        b.reverse(|b| self.add1_odd_top1(b, cc, m_lo, all));
    }
    pub(super) fn dbl_odd(
        &mut self, b: &mut Builder, ctrls: &[u16], r: &[u16],
        bit_in: Option<u16>, const_one: bool, all: &[u16],
    ) {
        self.cur.rotate_right(1);
        self.net_sh += 1;
        double_mod_odd_only_0clean_norot(b, ctrls, &self.cur, r, bit_in, const_one, all);
    }
    pub(super) fn hlv_odd(
        &mut self, b: &mut Builder, ctrls: &[u16], r: &[u16],
        bit_in: Option<u16>, const_one: bool, all: &[u16],
    ) {
        b.reverse(|b| double_mod_odd_only_0clean_norot(b, ctrls, &self.cur, r, bit_in, const_one, all));
        self.cur.rotate_left(1);
        self.net_sh -= 1;
    }
    pub(super) fn add1_odd(&self, b: &mut Builder, cc: &[u16], r: &[u16], all: &[u16]) {
        b.reverse(|b| double_mod_odd_only_0clean_norot(b, cc, &self.cur, r, None, false, all));
        double_mod_odd_only_0clean_norot(b, cc, &self.cur, r, None, true, all);
    }
    pub(super) fn sub1_odd(&self, b: &mut Builder, cc: &[u16], r: &[u16], all: &[u16]) {
        b.reverse(|b| self.add1_odd(b, cc, r, all));
    }
    pub(super) fn dbl_top1(
        &mut self, b: &mut Builder, ctrls: &[u16], m_lo: &[u16],
        bit_in: Option<u16>, all: &[u16],
    ) {
        self.cur.rotate_right(1);
        self.net_sh += 1;
        double_mod_0clean_top1_norot(b, ctrls, &self.cur, m_lo, bit_in, all);
    }
    pub(super) fn hlv_top1(
        &mut self, b: &mut Builder, ctrls: &[u16], m_lo: &[u16],
        bit_in: Option<u16>, all: &[u16],
    ) {
        b.reverse(|b| double_mod_0clean_top1_norot(b, ctrls, &self.cur, m_lo, bit_in, all));
        self.cur.rotate_left(1);
        self.net_sh -= 1;
    }
    pub(super) fn add2t_top1(&self, b: &mut Builder, cc: &[u16], m_lo: &[u16], all: &[u16]) {
        b.reverse(|b| double_mod_0clean_top1_norot(b, cc, &self.cur, m_lo, None, all));
        double_mod_const_0clean_top1_norot(b, cc, &self.cur, m_lo, true, all);
    }
    pub(super) fn sub2t_top1(&self, b: &mut Builder, cc: &[u16], m_lo: &[u16], all: &[u16]) {
        b.reverse(|b| self.add2t_top1(b, cc, m_lo, all));
    }
    pub(super) fn dbl(
        &mut self, b: &mut Builder, ctrls: &[u16], r: &[u16],
        bit_in: Option<u16>, all: &[u16],
    ) {
        self.cur.rotate_right(1);
        self.net_sh += 1;
        double_mod_0clean_norot(b, ctrls, &self.cur, r, bit_in, all);
    }
    pub(super) fn hlv(
        &mut self, b: &mut Builder, ctrls: &[u16], r: &[u16],
        bit_in: Option<u16>, all: &[u16],
    ) {
        b.reverse(|b| double_mod_0clean_norot(b, ctrls, &self.cur, r, bit_in, all));
        self.cur.rotate_left(1);
        self.net_sh -= 1;
    }
    pub(super) fn add2t(&self, b: &mut Builder, cc: &[u16], r: &[u16], all: &[u16]) {
        b.reverse(|b| double_mod_0clean_norot(b, cc, &self.cur, r, None, all));
        double_mod_const_0clean_norot(b, cc, &self.cur, r, true, all);
    }
    pub(super) fn sub2t(&self, b: &mut Builder, cc: &[u16], r: &[u16], all: &[u16]) {
        b.reverse(|b| self.add2t(b, cc, r, all));
    }
    pub(super) fn finish(self, b: &mut Builder, guard: &[u16], all: &[u16]) {
        let w = self.orig.len();
        let r = self.net_sh.rem_euclid(w as isize) as usize;
        if r != 0 {
            let pool = disjoint_pool(all, &[self.orig, guard]);
            b.rot_left(guard, self.orig, r, &pool);
        }
    }
}

pub(super) fn double_mod_odd_only_0clean_norot(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    r: &[u16],
    bit_in: Option<u16>,
    const_one: bool,
    all_wires: &[u16],
) {
    let n = a.len();
    assert_eq!(r.len(), n);
    assert!(n >= 3);
    let mut en_odd = Vec::with_capacity(ctrls.len() + 1);
    en_odd.extend_from_slice(ctrls);
    if !en_odd.contains(&r[0]) { en_odd.push(r[0]); }
    let mut ex_bit = en_odd.clone();
    if let Some(bq) = bit_in { if !ex_bit.contains(&bq) { ex_bit.push(bq); } }
    let pool = disjoint_pool(all_wires, &[a, r, &ex_bit]);
    if const_one {
        gated_reduce_many_622_cin(b, &r[1..n], &a[1..n], a[0], &en_odd, CarryIn::Zero, &pool);
    } else if let Some(bq) = bit_in {
        b.x(bq);
        gated_reduce_many_622_cin(b, &r[1..n], &a[1..n], a[0], &en_odd, CarryIn::Wire(bq), &pool);
        let mut xor_c = en_odd.clone();
        if !xor_c.contains(&bq) { xor_c.push(bq); }
        b.mcx_dirty(&xor_c, a[0], &pool);
        b.x(bq);
    } else {
        gated_reduce_many_622_cin(b, &r[1..n], &a[1..n], a[0], &en_odd, CarryIn::One, &pool);
        b.mcx_dirty(&en_odd, a[0], &pool);
    }
}

pub(super) fn double_mod_even_iron_safe_norot(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_reg: &[u16],
    bit_in: Option<u16>,
    fire: u16,
    all_wires: &[u16],
) {
    let m_len = m_reg.len();
    assert_eq!(acc.len(), m_len);
    assert!(!ctrls.is_empty());
    let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
    cc_b.extend_from_slice(ctrls);
    if let Some(bi) = bit_in { if !cc_b.contains(&bi) { cc_b.push(bi); } }
    let pool_m = disjoint_pool(all_wires, &[acc, m_reg, &[fire], &cc_b]);
    if bit_in.is_some() {
        first_bit_624(b, m_reg, acc, true, &cc_b, fire, &pool_m);
    }
    gated_reduce_many_622(b, m_reg, acc, fire, ctrls, &pool_m);
    b.mcx_dirty(ctrls, fire, &pool_m);
    if bit_in.is_some() { b.mcx_dirty(&cc_b, fire, &pool_m); }
    first_bit_624(b, m_reg, acc, false, ctrls, fire, &pool_m);
}

pub(super) fn double_mod_0clean_norot(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    r: &[u16],
    bit_in: Option<u16>,
    all_wires: &[u16],
) {
    let n = a.len();
    double_mod_odd_only_0clean_norot(b, ctrls, a, r, bit_in, false, all_wires);
    let mut en_even = Vec::with_capacity(ctrls.len() + 1);
    en_even.extend_from_slice(ctrls);
    en_even.push(r[0]);
    b.x(r[0]);
    double_mod_even_iron_safe_norot(b, &en_even, &a[1..n], &r[1..n], bit_in, a[0], all_wires);
    b.x(r[0]);
}

pub(super) fn double_mod_const_0clean_norot(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    r: &[u16],
    cbit: bool,
    all_wires: &[u16],
) {
    if !cbit {
        double_mod_0clean_norot(b, ctrls, a, r, None, all_wires);
        return;
    }
    let n = a.len();
    double_mod_odd_only_0clean_norot(b, ctrls, a, r, None, true, all_wires);
    let mut en_even = Vec::with_capacity(ctrls.len() + 1);
    en_even.extend_from_slice(ctrls);
    en_even.push(r[0]);
    b.x(r[0]);
    double_mod_even_iron_safe_norot(b, &en_even, &a[1..n], &r[1..n], Some(r[0]), a[0], all_wires);
    b.x(r[0]);
}

pub(super) fn double_mod_odd_only_0clean_top1_norot(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    m_lo: &[u16],
    bit_in: Option<u16>,
    const_one: bool,
    all_wires: &[u16],
) {
    let n = a.len();
    assert_eq!(m_lo.len(), n - 1);
    assert!(n >= 4);
    let mut en_odd = Vec::with_capacity(ctrls.len() + 1);
    en_odd.extend_from_slice(ctrls);
    if !en_odd.contains(&m_lo[0]) { en_odd.push(m_lo[0]); }
    let mut ex_bit = en_odd.clone();
    if let Some(bq) = bit_in { if !ex_bit.contains(&bq) { ex_bit.push(bq); } }
    let pool = disjoint_pool(all_wires, &[a, m_lo, &ex_bit]);
    if const_one {
        gated_reduce_many_622_cin_top1(b, &m_lo[1..n - 1], &a[1..n - 1], a[n - 1], a[0], &en_odd, CarryIn::Zero, &pool);
    } else if let Some(bq) = bit_in {
        b.x(bq);
        gated_reduce_many_622_cin_top1(b, &m_lo[1..n - 1], &a[1..n - 1], a[n - 1], a[0], &en_odd, CarryIn::Wire(bq), &pool);
        let mut xor_c = en_odd.clone();
        if !xor_c.contains(&bq) { xor_c.push(bq); }
        b.mcx_dirty(&xor_c, a[0], &pool);
        b.x(bq);
    } else {
        gated_reduce_many_622_cin_top1(b, &m_lo[1..n - 1], &a[1..n - 1], a[n - 1], a[0], &en_odd, CarryIn::One, &pool);
        b.mcx_dirty(&en_odd, a[0], &pool);
    }
}

pub(super) fn double_mod_even_iron_safe_top1_norot(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_lo: &[u16],
    bit_in: Option<u16>,
    fire: u16,
    all_wires: &[u16],
) {
    let k = m_lo.len();
    assert_eq!(acc.len(), k + 1);
    assert!(!ctrls.is_empty() && k >= 2);
    let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
    cc_b.extend_from_slice(ctrls);
    if let Some(bi) = bit_in { if !cc_b.contains(&bi) { cc_b.push(bi); } }
    let pool_m = disjoint_pool(all_wires, &[acc, m_lo, &[fire], &cc_b]);
    let d_top = pool_m[0];
    let p_d = &pool_m[1..];
    let mut m_pad: Vec<u16> = Vec::with_capacity(k + 1);
    m_pad.extend_from_slice(m_lo);
    m_pad.push(d_top);
    if bit_in.is_some() {
        first_bit_624(b, &m_pad, acc, true, &cc_b, fire, p_d);
    }
    gated_reduce_many_622_cin_top1(b, m_lo, &acc[..k], acc[k], fire, ctrls, CarryIn::Zero, p_d);
    b.mcx_dirty(ctrls, fire, p_d);
    if bit_in.is_some() { b.mcx_dirty(&cc_b, fire, p_d); }
    first_bit_624(b, &m_pad, acc, false, ctrls, fire, p_d);
}

pub(super) fn double_mod_0clean_top1_norot(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    m_lo: &[u16],
    bit_in: Option<u16>,
    all_wires: &[u16],
) {
    let n = a.len();
    double_mod_odd_only_0clean_top1_norot(b, ctrls, a, m_lo, bit_in, false, all_wires);
    let mut en_even = Vec::with_capacity(ctrls.len() + 1);
    en_even.extend_from_slice(ctrls);
    en_even.push(m_lo[0]);
    b.x(m_lo[0]);
    double_mod_even_iron_safe_top1_norot(b, &en_even, &a[1..n], &m_lo[1..n - 1], bit_in, a[0], all_wires);
    b.x(m_lo[0]);
}

pub(super) fn double_mod_const_0clean_top1_norot(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    m_lo: &[u16],
    cbit: bool,
    all_wires: &[u16],
) {
    if !cbit {
        double_mod_0clean_top1_norot(b, ctrls, a, m_lo, None, all_wires);
        return;
    }
    let n = a.len();
    double_mod_odd_only_0clean_top1_norot(b, ctrls, a, m_lo, None, true, all_wires);
    let mut en_even = Vec::with_capacity(ctrls.len() + 1);
    en_even.extend_from_slice(ctrls);
    en_even.push(m_lo[0]);
    b.x(m_lo[0]);
    double_mod_even_iron_safe_top1_norot(b, &en_even, &a[1..n], &m_lo[1..n - 1], Some(m_lo[0]), a[0], all_wires);
    b.x(m_lo[0]);
}

pub(super) fn double_mod_const_0clean_top1(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    m_lo: &[u16],
    cbit: bool,
    all_wires: &[u16],
) {
    if !cbit {
        double_mod_0clean_top1(b, ctrls, a, m_lo, None, all_wires);
        return;
    }
    let n = a.len();
    double_mod_odd_only_0clean_top1(b, ctrls, a, m_lo, None, true, all_wires);
    let mut en_even = Vec::with_capacity(ctrls.len() + 1);
    en_even.extend_from_slice(ctrls);
    en_even.push(m_lo[0]);
    b.x(m_lo[0]);
    double_mod_even_iron_safe_top1(b, &en_even, &a[1..n], &m_lo[1..n - 1], Some(m_lo[0]), a[0], all_wires);
    b.x(m_lo[0]);
}

fn add_2t_c_mod_r_0clean_top1(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    m_lo: &[u16],
    all_wires: &[u16],
) {
    const C_SECP: u64 = (1u64 << 32) + 977;
    for _ in 0..33 {
        b.reverse(|b| double_mod_0clean_top1(b, ctrls, a, m_lo, None, all_wires));
    }
    for j in (0..33).rev() {
        double_mod_const_0clean_top1(b, ctrls, a, m_lo, ((C_SECP >> j) & 1) != 0, all_wires);
    }
}

fn adjust_even_0clean_top1(
    b: &mut Builder,
    m_lo: &[u16], // len n - 1 (implicit top bit === 1, m_lo != 0!)
    reg: &[u16],  // len n
    bits_opt: Option<&[u16]>,
    inverse: bool,
    all_wires: &[u16],
) {
    let n = reg.len();
    let w_lo = n - 1;
    assert_eq!(m_lo.len(), w_lo);
    assert!(n >= 10);
    let pool_z = disjoint_pool(all_wires, &[m_lo, &[reg[0]]]);
    let run_step = |b: &mut Builder, ctrls: &[u16], start_k: usize, bit_in: Option<u16>, fire: u16| {
        let f = |b: &mut Builder| {
            double_mod_even_iron_safe_top1(b, ctrls, &reg[start_k..n], &m_lo[start_k..w_lo], bit_in, fire, all_wires);
        };
        if inverse {
            b.reverse(f);
        } else {
            f(b);
        }
    };
    b.x(m_lo[0]);
    run_step(b, &[m_lo[0]], 1, bits_opt.map(|xs| xs[0]), reg[0]);
    b.x(m_lo[1]);
    b.ccx(m_lo[0], m_lo[1], reg[0]);
    b.x(m_lo[1]);
    for j in 1..w_lo {
        if j > 1 {
            b.zero_test(&[m_lo[0], m_lo[j]], &m_lo[1..j], reg[0], &pool_z);
        }
        let skip = (j + 1).min(n - 8);
        run_step(b, &[m_lo[0], reg[0]], skip, bits_opt.map(|xs| xs[j]), reg[1]);
    }
    b.zero_test(&[m_lo[0]], &m_lo[1..w_lo], reg[0], &pool_z);
    b.x(m_lo[0]);
}

/// Top-bit-constant-1 `horner_0clean` (`r = m_lo[0..n-1] + 2^{n-1}`, `m_lo != 0`, `x_reg.len() >= n - 1`):
/// NEVER touches `r[n-1]`! Used for `m_fin == 2` (`n = 127`, `r'[126] === 1`).
fn horner_0clean_top1(
    b: &mut Builder,
    acc: &[u16],
    x_reg: &[u16],
    m_lo: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    horner_0clean_top1_ctrl(b, &[], acc, x_reg, m_lo, prime, all_wires);
}

/// Top-bit-constant-1 `horner_consume_msb_0clean` (`m_fin == 1`, `r' = m_lo[0..127] + 2^127`, `m_lo != 0`):
/// NEVER touches `r'[127]` (`r_reg[1]`), so it can be wrapped directly in `emit_controlled(r_reg[1], pass[0], ...)`!
fn horner_consume_msb_top1(
    b: &mut Builder,
    c: &[u16],     // 127 clean |0> wires
    u_lo: &[u16],  // 126 wires: u_pos[0..126]
    u_msb: u16,    // 1 wire: u_pos[126] (consumed into acc[127]!)
    m_lo: &[u16],  // 127 wires: r'[0..127] (implicit r'[127] === 1, m_lo != 0!)
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    assert_eq!(c.len(), 127);
    assert_eq!(u_lo.len(), 126);
    assert_eq!(m_lo.len(), 127);
    let mut acc: Vec<u16> = Vec::with_capacity(128);
    acc.extend_from_slice(c);
    acc.push(u_msb);

    {
        let pool_fb = disjoint_pool(all_wires, &[m_lo, &acc]);
        first_bit_624(b, m_lo, &acc[..127], true, &[u_msb], pool_fb[0], &pool_fb[1..]);
        first_bit_624(b, m_lo, &acc[..127], false, &[], u_msb, &pool_fb[1..]);
    }
    for _ in 0..256 {
        double_mod_0clean_top1(b, &[], &acc, m_lo, None, all_wires);
    }
    {
        let pool_d = disjoint_pool(all_wires, &[&acc, m_lo]);
        let d = pool_d[0];
        let p_z = &pool_d[1..];
        let toggle_p = |b: &mut Builder| {
            b.x(d);
            b.zero_test(&[], &acc, d, p_z);
            b.reverse(|b| add_2t_c_mod_r_0clean_top1(b, &[], &acc, m_lo, all_wires));
            b.zero_test(&[], &acc, d, p_z);
            add_2t_c_mod_r_0clean_top1(b, &[], &acc, m_lo, all_wires);
        };
        let inv_c = |b: &mut Builder| {
            negate_mod_0clean_top1(b, &[d], &acc, m_lo, all_wires);
            add_2t_c_mod_r_0clean_top1(b, &[d], &acc, m_lo, all_wires);
        };
        toggle_p(b);
        inv_c(b);
        toggle_p(b);
        inv_c(b);
    }
    for _ in 0..130 {
        b.reverse(|b| double_mod_0clean_top1(b, &[], &acc, m_lo, None, all_wires));
    }
    eval_neg_p_alt(
        b,
        u_lo,
        prime,
        |b, bi, is_inv| {
            if is_inv {
                b.reverse(|b| double_mod_0clean_top1(b, &[], &acc, m_lo, bi, all_wires));
            } else {
                double_mod_0clean_top1(b, &[], &acc, m_lo, bi, all_wires);
            }
        },
        |b| negate_mod_0clean_top1(b, &[], &acc, m_lo, all_wires),
    );
    let pool_u = disjoint_pool(all_wires, &[u_lo, &acc, m_lo]);
    mul_c_inplace_mod2m(b, u_lo, &prime.c_naf, &pool_u);
    let mut u_lo_127: Vec<u16> = Vec::with_capacity(127);
    u_lo_127.extend_from_slice(u_lo);
    u_lo_127.push(pool_u[0]);
    adjust_even_0clean_top1(b, m_lo, &acc, Some(&u_lo_127), true, all_wires);
    {
        let pool_cp = disjoint_pool(all_wires, &[&acc, m_lo, u_lo]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..126 {
                b.ccx(m_lo[i + 1], u_lo[i], acc[i]);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_lo, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_lo, None, &pool_cp);
    }
    b.reverse(|b| mul_c_inplace_mod2m(b, u_lo, &prime.c_naf, &pool_u));
}
/// Masked `m_fin >= 3` (`r' < 2^126`, `r_126` = LSB-first `r'`, `l_rev_125` = `[u_pos (k_fin-1) | g_hi]`):
/// computes `W_raw = (-P * u_pos) mod r'` into `acc[0..126]` using 1 clean wire `mask_bit` (`0 -> 0`)!
fn horner_masked_ge3_0clean(
    b: &mut Builder,
    acc: &[u16],       // 126 clean wires
    mask_bit: u16,     // 1 clean wire (0 -> 0)
    l_rev_125: &[u16], // 125 wires: l_lo[127], l_lo[126], ..., l_lo[3]
    r_126: &[u16],     // 126 wires: r_reg[128], r_reg[127], ..., r_reg[3]
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    assert_eq!(acc.len(), 126);
    assert_eq!(l_rev_125.len(), 125);
    assert_eq!(r_126.len(), 126);

    // Step 1: eval_neg_p_alt with each bit j masked by [r_126[j+1..126] != 0] into clean `mask_bit`!
    let mut terms: Vec<(usize, i8)> = Vec::with_capacity(prime.c_naf.len() + 1);
    terms.push((prime.b_bits, 1));
    for &(sh, is_neg) in &prime.c_naf {
        terms.push((sh, if is_neg { 1 } else { -1 }));
    }
    terms.sort_by(|a, b| b.0.cmp(&a.0));
    let all_no_m = all_wires_without(all_wires, &[mask_bit]);
    let run_step_j = |b: &mut Builder, j: usize, is_inv: bool| {
        let lj = l_rev_125[j];
        let p_z = disjoint_pool(&all_no_m, &[&r_126[j + 1..126], &[lj]]);
        b.cx(lj, mask_bit);
        b.zero_test(&[lj], &r_126[j + 1..126], mask_bit, &p_z);
        if is_inv {
            b.reverse(|b| double_mod_0clean(b, &[], acc, r_126, Some(mask_bit), &all_no_m));
        } else {
            double_mod_0clean(b, &[], acc, r_126, Some(mask_bit), &all_no_m);
        }
        b.zero_test(&[lj], &r_126[j + 1..126], mask_bit, &p_z);
        b.cx(lj, mask_bit);
    };
    let run_a = |b: &mut Builder, fwd: bool| {
        if fwd {
            for j in (0..125).rev() {
                run_step_j(b, j, false);
            }
        } else {
            for j in 0..125 {
                run_step_j(b, j, true);
            }
        }
    };
    let mut want_fwd = (terms.len() % 2) == 1;
    let s0 = terms[0].1;
    run_a(b, want_fwd);
    let mut cur_sign: i8 = if want_fwd { s0 } else { -s0 };
    let mut prev_e = terms[0].0;
    want_fwd = !want_fwd;
    for &(e, s) in &terms[1..] {
        for _ in 0..(prev_e - e) {
            double_mod_0clean(b, &[], acc, r_126, None, &all_no_m);
        }
        let need_sign: i8 = if want_fwd { s } else { -s };
        if cur_sign != need_sign {
            negate_mod_0clean(b, &[], acc, r_126, &all_no_m);
            cur_sign = -cur_sign;
        }
        run_a(b, want_fwd);
        prev_e = e;
        want_fwd = !want_fwd;
    }
    if cur_sign != -1 {
        negate_mod_0clean(b, &[], acc, r_126, &all_no_m);
    }

    // Step 2-5: Even-r' adjustment on l_rev_125 (Note: t = ctz(r') <= k_fin - 1 <= 125, so l_rev_125[0..t] is PURE u_pos[0..t]!)
    let pool_x = disjoint_pool(&all_no_m, &[l_rev_125]);
    mul_c_inplace_mod2m(b, l_rev_125, &prime.c_naf, &pool_x);
    adjust_even_0clean(b, r_126, acc, Some(l_rev_125), true, &all_no_m);
    {
        let pool_cp = disjoint_pool(&all_no_m, &[acc, r_126, l_rev_125]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..125 {
                b.ccx(r_126[i + 1], l_rev_125[i], acc[i]);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], r_126, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], r_126, None, &pool_cp);
    }
    b.reverse(|b| mul_c_inplace_mod2m(b, l_rev_125, &prime.c_naf, &pool_x));
}

/// Exact 0-clean `a <- (a + 2^t * C_secp) mod r` (`C = 2^32 + 977`, `t = ctz(r)`, `2^t | a`),
/// controlled on `ctrls` (66 doublings total!).
fn add_2t_c_mod_r_0clean(
    b: &mut Builder,
    ctrls: &[u16],
    a: &[u16],
    r: &[u16],
    all_wires: &[u16],
) {
    const C_SECP: u64 = (1u64 << 32) + 977;
    for _ in 0..33 {
        b.reverse(|b| double_mod_0clean(b, ctrls, a, r, None, all_wires));
    }
    for j in (0..33).rev() {
        double_mod_const_0clean(b, ctrls, a, r, ((C_SECP >> j) & 1) != 0, all_wires);
    }
}

/// Exact 0-clean `W_raw = (-P * u_pos) mod r'` for `m_fin == 1` (`r' >= 2^127`, `r' != 2^127`):
/// consumes `u_msb = u_pos[126]` into `acc[127]` (`acc = c[0..127] ++ [u_msb]`, 128 wires total!)
/// using ONLY `127` clean wires `c[0..127]` and leaving `u_lo = u_pos[0..126]` intact!
fn horner_consume_msb_0clean(
    b: &mut Builder,
    c: &[u16],      // 127 clean |0> wires
    u_lo: &[u16],   // 126 wires: u_pos[0..126]
    u_msb: u16,     // 1 wire: u_pos[126] (consumed into acc[127]!)
    m_reg: &[u16],  // 128 wires: r'[0..128] (r' >= 2^127, r' != 2^127)
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    assert_eq!(c.len(), 127);
    assert_eq!(u_lo.len(), 126);
    assert_eq!(m_reg.len(), 128);
    let mut acc: Vec<u16> = Vec::with_capacity(128);
    acc.extend_from_slice(c);
    acc.push(u_msb);

    // Step 1: Move u_msb -> acc[t] (`acc = 2^t * u_pos[126]`, `u_msb -> 0`), using only acc[0..127] (disjoint from u_msb)!
    {
        let pool_fb = disjoint_pool(all_wires, &[m_reg, &acc]);
        first_bit_624(b, &m_reg[..127], &acc[..127], true, &[u_msb], pool_fb[0], &pool_fb[1..]);
        first_bit_624(b, &m_reg[..127], &acc[..127], false, &[], u_msb, &pool_fb[1..]);
    }
    // Step 2: acc = 2^t * (u_pos[126] * 2^256 mod r'_odd)
    for _ in 0..256 {
        double_mod_0clean(b, &[], &acc, m_reg, None, all_wires);
    }
    // Step 3: 2-pass dirty echo on involution I(acc) = (2^t * C - acc) mod r', invariant P = [acc != 0]
    //         -> acc = 2^t * (u_pos[126] * (-P) mod r'_odd)!
    {
        let pool_d = disjoint_pool(all_wires, &[&acc, m_reg]);
        let d = pool_d[0];
        let p_z = &pool_d[1..];
        let toggle_p = |b: &mut Builder| {
            b.x(d);
            b.zero_test(&[], &acc, d, p_z);
            b.reverse(|b| add_2t_c_mod_r_0clean(b, &[], &acc, m_reg, all_wires));
            b.zero_test(&[], &acc, d, p_z);
            add_2t_c_mod_r_0clean(b, &[], &acc, m_reg, all_wires);
        };
        let inv_c = |b: &mut Builder| {
            negate_mod_0clean(b, &[d], &acc, m_reg, all_wires);
            add_2t_c_mod_r_0clean(b, &[d], &acc, m_reg, all_wires);
        };
        toggle_p(b);
        inv_c(b);
        toggle_p(b);
        inv_c(b);
    }
    // Step 4: 130 inverse doublings -> acc = 2^t * (u_pos[126] * (-P * 2^{-130}) mod r'_odd)
    for _ in 0..130 {
        b.reverse(|b| double_mod_0clean(b, &[], &acc, m_reg, None, all_wires));
    }
    // Step 5: eval_neg_p_alt on 126-bit u_lo -> acc = 2^t * (-P * u_pos mod r'_odd)!
    eval_neg_p_alt(
        b,
        u_lo,
        prime,
        |b, bi, is_inv| {
            if is_inv {
                b.reverse(|b| double_mod_0clean(b, &[], &acc, m_reg, bi, all_wires));
            } else {
                double_mod_0clean(b, &[], &acc, m_reg, bi, all_wires);
            }
        },
        |b| negate_mod_0clean(b, &[], &acc, m_reg, all_wires),
    );
    // Step 6: Even-r' adjustment on u_lo (126 bits, covers all t <= 126!)
    let pool_u = disjoint_pool(all_wires, &[u_lo, &acc, m_reg]);
    mul_c_inplace_mod2m(b, u_lo, &prime.c_naf, &pool_u);
    let mut u_lo_127: Vec<u16> = Vec::with_capacity(127);
    u_lo_127.extend_from_slice(u_lo);
    u_lo_127.push(pool_u[0]); // j = 126 never fires since r' != 2^127
    adjust_even_0clean(b, m_reg, &acc, Some(&u_lo_127), true, all_wires);
    {
        let pool_cp = disjoint_pool(all_wires, &[&acc, m_reg, u_lo]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..126 {
                b.ccx(m_reg[i + 1], u_lo[i], acc[i]);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_reg, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_reg, None, &pool_cp);
    }
    b.reverse(|b| mul_c_inplace_mod2m(b, u_lo, &prime.c_naf, &pool_u));
}

/// Native-controlled `adjust_even_0clean` (`ctrls` of any length, 0 clean wires, Iron-Law-safe when `ctrls == 0`!).
pub(super) fn adjust_even_0clean_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    r: &[u16],
    reg: &[u16],
    bits_opt: Option<&[u16]>,
    inverse: bool,
    all_wires: &[u16],
) {
    let n = r.len();
    let w_lo = n - 1;
    assert_eq!(reg.len(), n);
    assert!(n >= 10);
    let pool_z = disjoint_pool(all_wires, &[r, &[reg[0]], ctrls]);
    let run_step = |b: &mut Builder, extra: &[u16], start_k: usize, bit_in: Option<u16>, fire: u16| {
        let mut cc = Vec::with_capacity(ctrls.len() + extra.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(extra);
        let f = |b: &mut Builder| {
            double_mod_even_iron_safe(b, &cc, &reg[start_k..n], &r[start_k..n], bit_in, fire, all_wires);
        };
        if inverse { b.reverse(f); } else { f(b); }
    };
    b.x(r[0]);
    run_step(b, &[r[0]], 1, bits_opt.map(|xs| xs[0]), reg[0]);
    b.x(r[1]);
    b.ccx(r[0], r[1], reg[0]);
    b.x(r[1]);
    for j in 1..w_lo {
        if j > 1 {
            b.zero_test(&[r[0], r[j]], &r[1..j], reg[0], &pool_z);
        }
        let skip = (j + 1).min(n - 8);
        run_step(b, &[r[0], reg[0]], skip, bits_opt.map(|xs| xs[j]), reg[1]);
    }
    b.zero_test(&[r[0]], &r[1..w_lo], reg[0], &pool_z);
    b.x(r[0]);
}

/// Native-controlled `adjust_even_0clean_top1` (`ctrls` of any length, implicit `r[n-1] === 1`).
pub(super) fn adjust_even_0clean_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    m_lo: &[u16],
    reg: &[u16],
    bits_opt: Option<&[u16]>,
    inverse: bool,
    all_wires: &[u16],
) {
    let n = reg.len();
    let w_lo = n - 1;
    assert_eq!(m_lo.len(), w_lo);
    assert!(n >= 10);
    let pool_z = disjoint_pool(all_wires, &[m_lo, &[reg[0]], ctrls]);
    let run_step = |b: &mut Builder, extra: &[u16], start_k: usize, bit_in: Option<u16>, fire: u16| {
        let mut cc = Vec::with_capacity(ctrls.len() + extra.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(extra);
        let f = |b: &mut Builder| {
            double_mod_even_iron_safe_top1(b, &cc, &reg[start_k..n], &m_lo[start_k..w_lo], bit_in, fire, all_wires);
        };
        if inverse { b.reverse(f); } else { f(b); }
    };
    b.x(m_lo[0]);
    run_step(b, &[m_lo[0]], 1, bits_opt.map(|xs| xs[0]), reg[0]);
    b.x(m_lo[1]);
    b.ccx(m_lo[0], m_lo[1], reg[0]);
    b.x(m_lo[1]);
    for j in 1..w_lo {
        if j > 1 {
            b.zero_test(&[m_lo[0], m_lo[j]], &m_lo[1..j], reg[0], &pool_z);
        }
        let skip = (j + 1).min(n - 8);
        run_step(b, &[m_lo[0], reg[0]], skip, bits_opt.map(|xs| xs[j]), reg[1]);
    }
    b.zero_test(&[m_lo[0]], &m_lo[1..w_lo], reg[0], &pool_z);
    b.x(m_lo[0]);
}

/// 1-sweep `short_naf_0clean_core` (`(-P * X) mod r_odd`, 0 clean wires, arbitrary `ctrls` and `L = x.len() <= 256`):
/// `acc_out = -2^{256 + L} * acc_in + 2^t * (-P * X) mod r_odd` (`~3.1x` fewer doublings than `eval_neg_p_alt`!).
pub(super) fn short_naf_0clean_core(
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
    for &q in x.iter().rev() {
        va.dbl(b, ctrls, r, Some(q), all_wires);
    }
    negate_mod_0clean(b, ctrls, &va.cur, r, all_wires);
    for _ in 0..(256 - l) {
        va.dbl(b, ctrls, r, None, all_wires);
    }
    for &q in z {
        va.hlv(b, ctrls, r, Some(q), all_wires);
    }
    negate_mod_0clean(b, &c_d, &va.cur, r, all_wires);
    va.sub2t(b, &c_d, r, all_wires);
    extend_c_624(b, x, z, Some(d), all_wires);
    va.add2t(b, &c_d, r, all_wires);
    b.reverse(|b| extend_c_624(b, x, z, Some(d), all_wires));
    negate_mod_0clean(b, &c_d, &va.cur, r, all_wires);

    extend_c_624(b, x, z, None, all_wires);
    for &q in z.iter().rev().chain(x.iter().rev()) {
        va.dbl(b, ctrls, r, Some(q), all_wires);
    }
    b.reverse(|b| extend_c_624(b, x, z, None, all_wires));
    va.finish(b, ctrls, all_wires);
}

/// 1-sweep top-bit-constant-1 `short_naf_0clean_top1_core` (`r = m_lo + 2^{n-1}`, 0 clean wires, arbitrary `ctrls`):
/// `acc_out = -2^{256 + L} * acc_in + 2^t * (-P * X) mod r_odd` (`~3.1x` fewer doublings than `eval_neg_p_alt`!).
pub(super) fn short_naf_0clean_top1_core(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    x: &[u16],
    m_lo: &[u16],
    all_wires: &[u16],
) {
    short_naf_0clean_top1_core_ex(b, ctrls, acc, x, m_lo, &[], all_wires);
}

/// Fused 1-sweep top-bit-constant-1 `short_naf_0clean_top1_core_ex`:
/// - `extra_u = &[]`: `acc_out = -2^{256 + L} * acc_in + 2^t * (-P * X) mod r_odd`.
/// - `extra_u = &[u_1]`: adds `2^t * ((-P - 1)/4) * (1 + 2*u_1)` with ZERO extra doublings/halvings!
/// - `extra_u = &[u_1, u_2]`: adds `2^t * ((-P - 1)/8) * (1 + 2*u_1 + 4*u_2)` with ZERO extra doublings/halvings!
pub(super) fn short_naf_0clean_top1_core_ex(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    x: &[u16],
    m_lo: &[u16],
    extra_u: &[u16],
    all_wires: &[u16],
) {
    let l = x.len();
    assert!(l <= 256 && l >= 33 && extra_u.len() <= 2);
    if !extra_u.is_empty() { assert!(l <= 253); }
    let ext = disjoint_pool(all_wires, &[acc, x, m_lo, ctrls, extra_u]);
    assert!(ext.len() >= 34);
    let z = &ext[..33];
    let d = ext[33];
    let mut c_d = Vec::with_capacity(ctrls.len() + 1);
    c_d.extend_from_slice(ctrls);
    c_d.push(d);
    let mut cc_u1 = Vec::with_capacity(ctrls.len() + 1);
    let mut cc_u2 = Vec::with_capacity(ctrls.len() + 1);
    if !extra_u.is_empty() {
        cc_u1.extend_from_slice(ctrls);
        cc_u1.push(extra_u[0]);
    }
    if extra_u.len() == 2 {
        cc_u2.extend_from_slice(ctrls);
        cc_u2.push(extra_u[1]);
    }

    let mut va = VirtualAcc::new(acc);
    for &q in x.iter().rev() {
        va.dbl_top1(b, ctrls, m_lo, Some(q), all_wires);
    }
    negate_mod_0clean_top1(b, ctrls, &va.cur, m_lo, all_wires);
    for rem_k in (0..(256 - l)).rev() {
        va.dbl_top1(b, ctrls, m_lo, None, all_wires);
        let p_exp = l + rem_k;
        if extra_u.len() == 1 {
            if p_exp == 255 { va.sub2t_top1(b, &cc_u1, m_lo, all_wires); }
            else if p_exp == 254 { va.sub2t_top1(b, ctrls, m_lo, all_wires); }
        } else if extra_u.len() == 2 {
            if p_exp == 255 { va.sub2t_top1(b, &cc_u2, m_lo, all_wires); }
            else if p_exp == 254 { va.sub2t_top1(b, &cc_u1, m_lo, all_wires); }
            else if p_exp == 253 { va.sub2t_top1(b, ctrls, m_lo, all_wires); }
        }
    }
    for &q in z {
        va.hlv_top1(b, ctrls, m_lo, Some(q), all_wires);
    }
    negate_mod_0clean_top1(b, &c_d, &va.cur, m_lo, all_wires);
    va.sub2t_top1(b, &c_d, m_lo, all_wires);
    extend_c_624(b, x, z, Some(d), all_wires);
    va.add2t_top1(b, &c_d, m_lo, all_wires);
    b.reverse(|b| extend_c_624(b, x, z, Some(d), all_wires));
    negate_mod_0clean_top1(b, &c_d, &va.cur, m_lo, all_wires);

    extend_c_624(b, x, z, None, all_wires);
    let tot7 = 33 + l;
    for (idx, &q) in z.iter().rev().chain(x.iter().rev()).enumerate() {
        va.dbl_top1(b, ctrls, m_lo, Some(q), all_wires);
        let j = tot7 - 1 - idx;
        if extra_u.len() == 1 {
            if matches!(j, 31 | 9 | 3) { va.add2t_top1(b, &cc_u1, m_lo, all_wires); }
            else if j == 5 { va.sub2t_top1(b, &cc_u1, m_lo, all_wires); }
            if matches!(j, 30 | 8 | 2) { va.add2t_top1(b, ctrls, m_lo, all_wires); }
            else if j == 4 { va.sub2t_top1(b, ctrls, m_lo, all_wires); }
        } else if extra_u.len() == 2 {
            if matches!(j, 31 | 9 | 3) { va.add2t_top1(b, &cc_u2, m_lo, all_wires); }
            else if j == 5 { va.sub2t_top1(b, &cc_u2, m_lo, all_wires); }
            if matches!(j, 30 | 8 | 2) { va.add2t_top1(b, &cc_u1, m_lo, all_wires); }
            else if j == 4 { va.sub2t_top1(b, &cc_u1, m_lo, all_wires); }
            if matches!(j, 29 | 7 | 1) { va.add2t_top1(b, ctrls, m_lo, all_wires); }
            else if j == 3 { va.sub2t_top1(b, ctrls, m_lo, all_wires); }
        }
    }
    b.reverse(|b| extend_c_624(b, x, z, None, all_wires));
    va.finish(b, ctrls, all_wires);
}

/// Native-controlled `horner_0clean_top1` (`ctrls` of any length, 1-sweep `short_naf_0clean_top1_core`!).
pub(super) fn horner_0clean_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    x_reg: &[u16],
    m_lo: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = acc.len();
    let w_lo = n - 1;
    assert_eq!(m_lo.len(), w_lo);
    assert!(n >= 10 && x_reg.len() >= w_lo);
    short_naf_0clean_top1_core(b, ctrls, acc, x_reg, m_lo, all_wires);
    let x_lo = &x_reg[..w_lo];
    let pool_x = disjoint_pool(all_wires, &[x_lo, ctrls]);
    mul_c_inplace_mod2m(b, x_lo, &prime.c_naf, &pool_x);
    adjust_even_0clean_top1_ctrl(b, ctrls, m_lo, acc, Some(x_lo), true, all_wires);
    let pool_cp = disjoint_pool(all_wires, &[acc, m_lo, x_lo, ctrls]);
    let copy_mask = |b: &mut Builder| {
        for i in 0..w_lo - 1 {
            let mut cc = Vec::with_capacity(ctrls.len() + 2);
            cc.extend_from_slice(ctrls);
            cc.push(m_lo[i + 1]);
            cc.push(x_lo[i]);
            b.mcx_dirty(&cc, acc[i], &pool_cp);
        }
    };
    copy_mask(b);
    b.dec_dirty(&[], m_lo, None, &pool_cp);
    copy_mask(b);
    b.inc_dirty(&[], m_lo, None, &pool_cp);
    b.reverse(|b| mul_c_inplace_mod2m(b, x_lo, &prime.c_naf, &pool_x));
}

/// Native-controlled `horner_consume_msb_top1` for any `n >= 10` (`n = 128, 127, 126` -> `m_fin = 1, 2, 3`):
/// consumes `u_msb = u_pos[n - 2]` into `acc[n - 1]` using only `n - 1` clean wires `c[0..n-1]`, NEVER touching `r'[n-1]`!
pub(super) fn horner_consume_msb_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    c: &[u16],
    u_lo: &[u16],
    u_msb: u16,
    m_lo: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = c.len() + 1;
    assert!(n >= 10 && m_lo.len() == n - 1 && u_lo.len() == n - 2);
    let mut acc: Vec<u16> = Vec::with_capacity(n);
    acc.extend_from_slice(c);
    acc.push(u_msb);

    {
        let pool_fb = disjoint_pool(all_wires, &[m_lo, &acc, ctrls]);
        let mut cc_u = Vec::with_capacity(ctrls.len() + 1);
        cc_u.extend_from_slice(ctrls);
        cc_u.push(u_msb);
        first_bit_624(b, m_lo, &acc[..n - 1], true, &cc_u, pool_fb[0], &pool_fb[1..]);
        first_bit_624(b, m_lo, &acc[..n - 1], false, ctrls, u_msb, &pool_fb[1..]);
    }
    // Compute acc = 2^t * (+2^{-256} * P * u_msb) = 2^t * (1 - 2^{-256} * C) * u_msb
    // in ONLY 256 rev doublings + 5 tiny 1-unit dirty echoes (316 doublings vs 908!!):
    // Since P is prime and r' >= 2^125, every intermediate value is strictly != 0 and != 1 mod r'.
    {
        let pool_d = disjoint_pool(all_wires, &[&acc, m_lo, ctrls]);
        let d = pool_d[0];
        let p_z = &pool_d[1..];
        let mut cc_d = Vec::with_capacity(ctrls.len() + 1);
        cc_d.extend_from_slice(ctrls);
        cc_d.push(d);
        let mut va = VirtualAcc::new(&acc);
        let rev_doub = |b: &mut Builder, va: &mut VirtualAcc, k: usize| {
            for _ in 0..k {
                va.hlv_top1(b, ctrls, m_lo, None, all_wires);
            }
        };
        let echo_sub_from_1 = |b: &mut Builder, va: &mut VirtualAcc| {
            let toggle_p = |b: &mut Builder, va: &mut VirtualAcc| {
                b.mcx_dirty(ctrls, d, p_z);
                b.zero_test(ctrls, &va.cur, d, p_z);
                va.sub2t_top1(b, ctrls, m_lo, all_wires);
                b.zero_test(ctrls, &va.cur, d, p_z);
                va.add2t_top1(b, ctrls, m_lo, all_wires);
            };
            let inv_1 = |b: &mut Builder, va: &mut VirtualAcc| {
                negate_mod_0clean_top1(b, &cc_d, &va.cur, m_lo, all_wires);
                va.add2t_top1(b, &cc_d, m_lo, all_wires);
            };
            toggle_p(b, va);
            inv_1(b, va);
            toggle_p(b, va);
            inv_1(b, va);
        };
        // C = 2^32 + 2^10 - 2^6 + 2^4 + 1 => 2^{-32}*C = 1 + 2^{-22} - 2^{-26} + 2^{-28} + 2^{-32}:
        rev_doub(b, &mut va, 4);
        negate_mod_0clean_top1(b, ctrls, &va.cur, m_lo, all_wires);
        echo_sub_from_1(b, &mut va); // 1 + 2^{-4}
        rev_doub(b, &mut va, 2);
        echo_sub_from_1(b, &mut va); // 1 - 2^{-2} - 2^{-6}
        rev_doub(b, &mut va, 4);
        echo_sub_from_1(b, &mut va); // 1 - 2^{-4} + 2^{-6} + 2^{-10}
        rev_doub(b, &mut va, 22);
        negate_mod_0clean_top1(b, ctrls, &va.cur, m_lo, all_wires);
        echo_sub_from_1(b, &mut va); // 1 + 2^{-22} - 2^{-26} + 2^{-28} + 2^{-32} = 2^{-32} * C
        rev_doub(b, &mut va, 224);
        echo_sub_from_1(b, &mut va); // 1 - 2^{-256} * C = +2^{-256} * P
        va.finish(b, ctrls, all_wires);
    }
    short_naf_0clean_top1_core(b, ctrls, &acc, u_lo, m_lo, all_wires);
    let pool_u = disjoint_pool(all_wires, &[u_lo, &acc, m_lo, ctrls]);
    mul_c_inplace_mod2m(b, u_lo, &prime.c_naf, &pool_u);
    let mut u_lo_pad: Vec<u16> = Vec::with_capacity(n - 1);
    u_lo_pad.extend_from_slice(u_lo);
    u_lo_pad.push(pool_u[0]);
    adjust_even_0clean_top1_ctrl(b, ctrls, m_lo, &acc, Some(&u_lo_pad), true, all_wires);
    {
        let pool_cp = disjoint_pool(all_wires, &[&acc, m_lo, u_lo, ctrls]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..(n - 2) {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls);
                cc.push(m_lo[i + 1]);
                cc.push(u_lo[i]);
                b.mcx_dirty(&cc, acc[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_lo, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_lo, None, &pool_cp);
    }
    b.reverse(|b| mul_c_inplace_mod2m(b, u_lo, &prime.c_naf, &pool_u));
}

/// Native-controlled masked `m_fin >= 4` (`r' < 2^125`, `acc: 125`, `mask_bit: 1`, `l_rev_124: 124`, `r_125: 125`):
/// computes `W_raw = (-P * u_pos) mod r'` into `acc[0..125]` gated on `ctrls` (exact identity when `ctrls == 0`!).
pub(super) fn horner_masked_ge4_0clean_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],      // w = n - 3 wires (124 / 125 / 126)
    mask_bit: u16,    // 1 wire (clean 0 when ctrls == 1; restored verbatim when ctrls == 0!)
    l_rev_lo: &[u16], // w - 1 wires: l_lo[n - 1], ..., l_lo[4]
    r_sub: &[u16],    // w wires: r_reg[n], ..., r_reg[4]
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w = acc.len();
    assert!(w >= 16);
    assert_eq!(l_rev_lo.len(), w - 1);
    assert_eq!(r_sub.len(), w);
    let mut terms: Vec<(usize, i8)> = Vec::with_capacity(prime.c_naf.len() + 1);
    terms.push((prime.b_bits, 1));
    for &(sh, is_neg) in &prime.c_naf {
        terms.push((sh, if is_neg { 1 } else { -1 }));
    }
    terms.sort_by(|a, b| b.0.cmp(&a.0));
    let all_no_m = all_wires_without(all_wires, &[mask_bit]);
    let run_step_j = |b: &mut Builder, j: usize, is_inv: bool| {
        let lj = l_rev_lo[j];
        let p_z = disjoint_pool(&all_no_m, &[&r_sub[j + 1..w], &[lj], ctrls]);
        b.cx(lj, mask_bit);
        b.zero_test(&[lj], &r_sub[j + 1..w], mask_bit, &p_z);
        if is_inv {
            b.reverse(|b| double_mod_0clean(b, ctrls, acc, r_sub, Some(mask_bit), &all_no_m));
        } else {
            double_mod_0clean(b, ctrls, acc, r_sub, Some(mask_bit), &all_no_m);
        }
        b.zero_test(&[lj], &r_sub[j + 1..w], mask_bit, &p_z);
        b.cx(lj, mask_bit);
    };
    let run_a = |b: &mut Builder, fwd: bool| {
        if fwd {
            for j in (0..(w - 1)).rev() { run_step_j(b, j, false); }
        } else {
            for j in 0..(w - 1) { run_step_j(b, j, true); }
        }
    };
    let mut want_fwd = (terms.len() % 2) == 1;
    let s0 = terms[0].1;
    run_a(b, want_fwd);
    let mut cur_sign: i8 = if want_fwd { s0 } else { -s0 };
    let mut prev_e = terms[0].0;
    want_fwd = !want_fwd;
    for &(e, s) in &terms[1..] {
        for _ in 0..(prev_e - e) {
            double_mod_0clean(b, ctrls, acc, r_sub, None, &all_no_m);
        }
        let need_sign: i8 = if want_fwd { s } else { -s };
        if cur_sign != need_sign {
            negate_mod_0clean(b, ctrls, acc, r_sub, &all_no_m);
            cur_sign = -cur_sign;
        }
        run_a(b, want_fwd);
        prev_e = e;
        want_fwd = !want_fwd;
    }
    if cur_sign != -1 {
        negate_mod_0clean(b, ctrls, acc, r_sub, &all_no_m);
    }

    let pool_x = disjoint_pool(&all_no_m, &[l_rev_lo, ctrls]);
    mul_c_inplace_mod2m(b, l_rev_lo, &prime.c_naf, &pool_x);
    adjust_even_0clean_ctrl(b, ctrls, r_sub, acc, Some(l_rev_lo), true, &all_no_m);
    {
        let pool_cp = disjoint_pool(&all_no_m, &[acc, r_sub, l_rev_lo, ctrls]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..(w - 1) {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls);
                cc.push(r_sub[i + 1]);
                cc.push(l_rev_lo[i]);
                b.mcx_dirty(&cc, acc[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], r_sub, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], r_sub, None, &pool_cp);
    }
    b.reverse(|b| mul_c_inplace_mod2m(b, l_rev_lo, &prime.c_naf, &pool_x));
}

/// Regime B (`r[n - 1] === 1`, controlled on `en = r[n - 1]`) exact `(257 - n)`-step packer:
/// `(y_b[0..q_bits] = Q_r, y_b[q_bits..256] = 0^{n-1}, k_b[0..n] = k) -> (y_b[0..256] = Q_r * r + k, k_b = 0^n)`!
/// NEVER touches `en` (`r[n - 1]`), using implicit top bit `r = r_lo[0..n-1] + 2^{n-1}`!
pub(super) fn pack_zk_hi_top1(
    b: &mut Builder,
    en: u16,
    r_lo: &[u16],  // n - 1 wires: r[0..n-1] (implicit r[n-1] === 1 when en == 1!)
    y_b: &[u16],   // 256 wires
    k_b: &[u16],   // n wires
    all_wires: &[u16],
) {
    let n = k_b.len();
    assert!(matches!(n, 124 | 125 | 126 | 127 | 128 | 129));
    assert_eq!(r_lo.len(), n - 1);
    assert_eq!(y_b.len(), 256);
    let q_bits = 257 - n; // 130 (n=127), 129 (n=128), 128 (n=129)
    // Forward restoring division of Z_k (256 bits in y_b) by r = r_lo + 2^{n-1} into k_b (n bits),
    // assuming Q_r < 2^{q_bits} (so y_b[q_bits..256] < 2^{n-1} < r swaps into k_b[0..n-1], freeing y_b[q_bits..256] = 0^{n-1}!).
    // Then reverse!
    b.reverse(|b| {
        for i in 0..(n - 1) {
            b.cswap(en, y_b[q_bits + i], k_b[i]);
        }
        let r_top_tmp = y_b[254];
        let hi_bit = y_b[255];
        b.cx(en, r_top_tmp);
        let mut r_pad: Vec<u16> = Vec::with_capacity(n);
        r_pad.extend_from_slice(r_lo);
        r_pad.push(r_top_tmp);
        for j in (0..q_bits).rev() {
            let yj = y_b[j];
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

pub(super) fn pack_zk_hi_top1_mc(
    b: &mut Builder,
    en: &[u16],
    r_lo: &[u16],
    y_b: &[u16],
    k_b: &[u16],
    all_wires: &[u16],
) {
    let n = k_b.len();
    assert!(matches!(n, 124 | 125 | 126 | 127 | 128 | 129));
    assert_eq!(r_lo.len(), n - 1);
    assert_eq!(y_b.len(), 256);
    let q_bits = 257 - n;
    b.reverse(|b| {
        for i in 0..(n - 1) {
            super::mul_621::mcswap(b, en, y_b[q_bits + i], k_b[i], all_wires);
        }
        let r_top_tmp = y_b[254];
        let hi_bit = y_b[255];
        let p_rt = disjoint_pool(all_wires, &[en, &[r_top_tmp]]);
        b.mcx_dirty(en, r_top_tmp, &p_rt);
        let mut r_pad: Vec<u16> = Vec::with_capacity(n);
        r_pad.extend_from_slice(r_lo);
        r_pad.push(r_top_tmp);
        let mut en_hi = Vec::with_capacity(en.len() + 1);
        en_hi.extend_from_slice(en);
        en_hi.push(hi_bit);
        let mut en_yj = Vec::with_capacity(en.len() + 1);
        en_yj.extend_from_slice(en);
        en_yj.push(0);
        for j in (0..q_bits).rev() {
            let yj = y_b[j];
            en_yj[en.len()] = yj;
            let pool = disjoint_pool(all_wires, &[&r_pad, k_b, en, &[hi_bit, yj]]);
            super::mul_621::mcswap(b, en, hi_bit, yj, all_wires);
            for i in 0..n {
                super::mul_621::mcswap(b, en, hi_bit, k_b[i], all_wires);
            }
            b.ttk_ctrl_sub(en, &r_pad, k_b, Some(hi_bit), &pool);
            b.mcx_dirty(&en_hi, yj, &pool);
            b.ttk_ctrl_add(&en_yj, &r_pad, k_b, Some(hi_bit), &pool);
            b.mcx_dirty(en, yj, &pool);
        }
        b.mcx_dirty(en, r_top_tmp, &p_rt);
    });
}

/// Exact 0-clean hybrid ping-pong `S6b` 4-bit recovery (`y[0..4]`) uniformly for ALL `r >= 16`:
/// - `s = 1..=3`: shared `double_mod_0clean` (covers `t = 0, 1, 2, 3` in one pass!)
/// - `s = 4..=7`: two odd-only slices (`t = 0`, `t = 1`)
/// - `s = 8..=15`: one odd-only slice (`t = 0`)
/// - Final zeroing: 259 reverse `double_mod_0clean` doublings (`m * (2^256 - C) + m*C - m*2^256 === 0`).
/// Entry: `y[0..min(t,4)]` restored, `y[min(t,4)..4] === 0`, `k_w = 2^{-256} * (-2^t * P * u) mod r`.
/// Exit:  `y[0..4]` completely restored to `Z_k[0..4]`, `k_w === 0^{128}`!
fn repair_quad_odd_slices_0clean(
    b: &mut Builder,
    k_w: &[u16],
    r_w: &[u16],
    y: &[u16],
    all_wires: &[u16],
) {
    let add_2t = |b: &mut Builder, ctrls: &[u16]| {
        b.reverse(|b| double_mod_0clean(b, ctrls, k_w, r_w, None, all_wires));
        double_mod_const_0clean(b, ctrls, k_w, r_w, true, all_wires);
    };
    let sub_2t = |b: &mut Builder, ctrls: &[u16]| {
        b.reverse(|b| add_2t(b, ctrls));
    };
    let add_1_odd = |b: &mut Builder, ctrls: &[u16], a: &[u16], r: &[u16]| {
        b.reverse(|b| double_mod_odd_only_0clean(b, ctrls, a, r, None, false, all_wires));
        double_mod_odd_only_0clean(b, ctrls, a, r, None, true, all_wires);
    };
    let sub_1_odd = |b: &mut Builder, ctrls: &[u16], a: &[u16], r: &[u16]| {
        b.reverse(|b| add_1_odd(b, ctrls, a, r));
    };

    let step_fwd_all = |b: &mut Builder| {
        add_2t(b, &[]);
        for j in (0..256usize).rev() {
            double_mod_0clean(b, &[], k_w, r_w, None, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) {
                sub_2t(b, &[]);
            } else if j == 6 {
                add_2t(b, &[]);
            }
        }
    };
    let step_rev_all = |b: &mut Builder| {
        for j in 0..256usize {
            if matches!(j, 0 | 4 | 10 | 32) {
                sub_2t(b, &[]);
            } else if j == 6 {
                add_2t(b, &[]);
            }
            b.reverse(|b| double_mod_0clean(b, &[], k_w, r_w, None, all_wires));
        }
        add_2t(b, &[]);
    };
    let step_fwd_odd = |b: &mut Builder, ctrls: &[u16], a: &[u16], r: &[u16]| {
        add_1_odd(b, ctrls, a, r);
        for j in (0..256usize).rev() {
            double_mod_odd_only_0clean(b, ctrls, a, r, None, false, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) {
                sub_1_odd(b, ctrls, a, r);
            } else if j == 6 {
                add_1_odd(b, ctrls, a, r);
            }
        }
    };
    let step_rev_odd = |b: &mut Builder, ctrls: &[u16], a: &[u16], r: &[u16]| {
        for j in 0..256usize {
            if matches!(j, 0 | 4 | 10 | 32) {
                sub_1_odd(b, ctrls, a, r);
            } else if j == 6 {
                add_1_odd(b, ctrls, a, r);
            }
            b.reverse(|b| double_mod_odd_only_0clean(b, ctrls, a, r, None, false, all_wires));
        }
        add_1_odd(b, ctrls, a, r);
    };

    let pool_z = disjoint_pool(all_wires, &[k_w, &r_w[..4], &y[..4]]);
    for s in 1..=15usize {
        if s <= 3 {
            if (s & 1) == 1 { step_fwd_all(b); } else { step_rev_all(b); }
        } else if s <= 7 {
            if (s & 1) == 1 {
                step_fwd_odd(b, &[], k_w, r_w);
                b.x(r_w[0]);
                step_fwd_odd(b, &[r_w[0]], &k_w[1..], &r_w[1..]);
                b.x(r_w[0]);
            } else {
                step_rev_odd(b, &[], k_w, r_w);
                b.x(r_w[0]);
                step_rev_odd(b, &[r_w[0]], &k_w[1..], &r_w[1..]);
                b.x(r_w[0]);
            }
        } else if (s & 1) == 1 {
            step_fwd_odd(b, &[], k_w, r_w);
        } else {
            step_rev_odd(b, &[], k_w, r_w);
        }
        // t == 0: s in 1..=15 -> y[0..4]
        for bit in 0..4 {
            if (s >> bit) & 1 != 0 {
                b.zero_test(&[r_w[0]], k_w, y[bit], &pool_z);
            }
        }
        // t == 1: s in 1..=7 -> y[1..4]
        if s <= 7 {
            b.x(r_w[0]);
            for bit in 0..3 {
                if (s >> bit) & 1 != 0 {
                    b.zero_test(&[r_w[0], r_w[1]], k_w, y[1 + bit], &pool_z);
                }
            }
            b.x(r_w[0]);
        }
        // t == 2: s in 1..=3 -> y[2..4]
        if s <= 3 {
            b.x(r_w[0]);
            b.x(r_w[1]);
            for bit in 0..2 {
                if (s >> bit) & 1 != 0 {
                    b.zero_test(&[r_w[0], r_w[1], r_w[2]], k_w, y[2 + bit], &pool_z);
                }
            }
            b.x(r_w[1]);
            b.x(r_w[0]);
        }
        // t == 3: s == 1 -> y[3]
        if s == 1 {
            b.x(r_w[0]);
            b.x(r_w[1]);
            b.x(r_w[2]);
            b.zero_test(&[r_w[0], r_w[1], r_w[2], r_w[3]], k_w, y[3], &pool_z);
            b.x(r_w[2]);
            b.x(r_w[1]);
            b.x(r_w[0]);
        }
    }

    // Now k_w = 2^t * P * m mod r where:
    //   m_0 = 1 - y[t] (t<=3) else 1
    //   m_1 = 1 - y[t+1] (t<=2) else 1
    //   m_2 = !y[2] (t==0), !y[3] (t==1), 0 (t>=2)
    //   m_3 = !y[3] (t==0), 0 (t>=1)
    let apply_bit_m = |b: &mut Builder, b_idx: usize, is_add: bool| {
        if b_idx == 3 {
            b.x(y[3]);
            if is_add { add_1_odd(b, &[y[3]], k_w, r_w); } else { sub_1_odd(b, &[y[3]], k_w, r_w); }
            b.x(y[3]);
            return;
        }
        if b_idx == 2 {
            b.x(y[2]);
            if is_add { add_1_odd(b, &[y[2]], k_w, r_w); } else { sub_1_odd(b, &[y[2]], k_w, r_w); }
            b.x(y[2]);
            b.x(r_w[0]);
            b.x(y[3]);
            if is_add { add_1_odd(b, &[r_w[0], y[3]], &k_w[1..], &r_w[1..]); }
            else { sub_1_odd(b, &[r_w[0], y[3]], &k_w[1..], &r_w[1..]); }
            b.x(y[3]);
            b.x(r_w[0]);
            return;
        }
        // b_idx in {0, 1}: unconditional +1 (or -1), minus y[t + b_idx] on odd slice!
        if is_add { add_2t(b, &[]); } else { sub_2t(b, &[]); }
        if is_add { sub_1_odd(b, &[y[b_idx]], k_w, r_w); } else { add_1_odd(b, &[y[b_idx]], k_w, r_w); }
        b.x(r_w[0]);
        if is_add { sub_1_odd(b, &[r_w[0], y[1 + b_idx]], &k_w[1..], &r_w[1..]); }
        else { add_1_odd(b, &[r_w[0], y[1 + b_idx]], &k_w[1..], &r_w[1..]); }
        b.x(r_w[1]);
        if is_add { sub_1_odd(b, &[r_w[0], r_w[1], y[2 + b_idx]], &k_w[2..], &r_w[2..]); }
        else { add_1_odd(b, &[r_w[0], r_w[1], y[2 + b_idx]], &k_w[2..], &r_w[2..]); }
        if b_idx == 0 {
            b.x(r_w[2]);
            if is_add { sub_1_odd(b, &[r_w[0], r_w[1], r_w[2], y[3]], &k_w[3..], &r_w[3..]); }
            else { add_1_odd(b, &[r_w[0], r_w[1], r_w[2], y[3]], &k_w[3..], &r_w[3..]); }
            b.x(r_w[2]);
        }
        b.x(r_w[1]);
        b.x(r_w[0]);
    };
    // Zero k_w via 259 reverse doublings: 2^{-259} * (m*(2^256 - C) + m*C - m*2^256) === 0!
    for j in 0..260usize {
        for b_idx in 0..4usize {
            if j == b_idx || j == 4 + b_idx || j == 10 + b_idx || j == 32 + b_idx {
                apply_bit_m(b, b_idx, true);  // +m * C_pos
            } else if j == 6 + b_idx || j == 256 + b_idx {
                apply_bit_m(b, b_idx, false); // -m * 2^6, -m * 2^256
            }
        }
        if j < 259 {
            b.reverse(|b| double_mod_0clean(b, &[], k_w, r_w, None, all_wires));
        }
    }
}

/// Replays a diagonal phase sub-circuit (all X/CX/CCX cancel to identity on every basis state)
/// gating ONLY the classical-Z rows `[2, q, m, NONE]` on `ctl == 1` (and dropping classical bits `>= drop_from`)!
pub(super) fn emit_phase_gated(b: &mut Builder, ctl: u16, tmp: u16, sub_rows: &[Row], drop_from: u16, drop_to: u16) {
    for &row in sub_rows {
        assert_ne!(row[0], 9, "emit_phase_gated requires opt627=false so no ungated CZ rows leak!");
        if row[0] == 7 {
            let (q, m) = (row[1], row[2]);
            if m >= drop_from && m < drop_to {
                continue;
            }
            debug_assert!(q != ctl && tmp != ctl && tmp != q);
            b.cz_via_dirty(ctl, q, m, tmp);
        } else {
            b.rows.push(row);
        }
    }
}

/// Exact 0-clean Stage 3 / S7a even-`r` shift adjustment (`j = 0..w_lo` gated on `[r[0..=j] == 0]`):
/// - `j = 0`: `r[0] == 0` -> `reg[0] === 0` acts directly as `fire` on `(&reg[1..n], &r[1..n])`!
/// - `j >= 1`: `reg[0]` holds running `[r[0..=j] == 0]`, and `reg[1]` (`=== 0` whenever `reg[0] == 1`) acts as `fire`
///   on `(&reg[1+skip..n], &r[1+skip..n])` (`skip = j.min(n - 9) >= 1`, disjoint from `reg[0], reg[1]`)!
pub(super) fn adjust_even_0clean(
    b: &mut Builder,
    r: &[u16],
    reg: &[u16],
    bits_opt: Option<&[u16]>,
    inverse: bool,
    all_wires: &[u16],
) {
    let n = r.len();
    let w_lo = n - 1;
    assert_eq!(reg.len(), n);
    assert!(n >= 10);
    let pool_z = disjoint_pool(all_wires, &[r, &[reg[0]]]);

    let run_step = |b: &mut Builder, ctrls: &[u16], start_k: usize, bit_in: Option<u16>, fire: u16| {
        let f = |b: &mut Builder| {
            double_mod_even_iron_safe(b, ctrls, &reg[start_k..n], &r[start_k..n], bit_in, fire, all_wires);
        };
        if inverse {
            b.reverse(f);
        } else {
            f(b);
        }
    };

    // j = 0: control = !r[0], fire = reg[0] (clean |0> when r[0] == 0!)
    b.x(r[0]);
    run_step(b, &[r[0]], 1, bits_opt.map(|xs| xs[0]), reg[0]);

    // j = 1..w_lo: maintain reg[0] = (!r[0]) & [r[1..=j] == 0], fire = reg[1] (clean |0> when reg[0] == 1!)
    // Initialize reg[0] = !r[0] & !r[1]
    b.x(r[1]);
    b.ccx(r[0], r[1], reg[0]);
    b.x(r[1]);
    for j in 1..w_lo {
        if j > 1 {
            b.zero_test(&[r[0], r[j]], &r[1..j], reg[0], &pool_z);
        }
        let skip = (j + 1).min(n - 8); // >= 2 for all j >= 1!
        assert!(skip >= 2);
        run_step(b, &[r[0], reg[0]], skip, bits_opt.map(|xs| xs[j]), reg[1]);
    }
    // Uncompute reg[0] = (!r[0]) & [r[1..w_lo] == 0] -> 0
    b.zero_test(&[r[0]], &r[1..w_lo], reg[0], &pool_z);
    b.x(r[0]);
}

/// Exact 0-clean `Horner` (`acc <- (acc + (-P * x_reg)) mod m_reg`, `acc` starts at `0^n` or arbitrary `acc` mod `m_reg`!):
/// Wait: `eval_neg_p_alt` expects `acc` to start at `0^n` (for non-zero `acc`, call forward/reverse symmetrically!).
/// Here we support `acc` starting at `0^n` (S6a and S6b Step 5) AND its exact inverse `b.reverse(...)` (S6b Step 4)!
pub(super) fn horner_0clean(
    b: &mut Builder,
    acc: &[u16],
    x_reg: &[u16],
    m_reg: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let m_len = m_reg.len();
    let x_len = x_reg.len();
    assert_eq!(acc.len(), m_len);
    assert!(m_len >= 10 && x_len >= m_len - 1);

    // 1. 1-sweep short_naf_0clean_core -> acc = 2^t * ((-P * X) mod M_odd) (acc_in factor = -2^{256 + x_len}!)
    short_naf_0clean_core(b, &[], acc, x_reg, m_reg, all_wires);

    // 2. W_lo = (-P * X) mod 2^{m_len - 1} = (C * X) mod 2^{m_len - 1} in-place on X[0..m_len - 1]
    let w_lo = m_len - 1;
    let x_lo = &x_reg[..w_lo];
    let pool_x = disjoint_pool(all_wires, &[x_lo]);
    mul_c_inplace_mod2m(b, x_lo, &prime.c_naf, &pool_x);

    // 3. Divide out 2^t & subtract W_lo for j = 0..w_lo (0 extra clean wires!)
    adjust_even_0clean(b, m_reg, acc, Some(x_lo), true, all_wires);

    // 4. Copy W_lo[0..t] into acc[0..t] (which is 0^t!)
    let pool_cp = disjoint_pool(all_wires, &[acc, m_reg, x_lo]);
    let copy_mask = |b: &mut Builder| {
        for i in 0..w_lo {
            b.ccx(m_reg[i + 1], x_lo[i], acc[i]);
        }
    };
    copy_mask(b);
    b.dec_dirty(&[], m_reg, None, &pool_cp);
    copy_mask(b);
    b.inc_dirty(&[], m_reg, None, &pool_cp);

    // 5. Restore X[0..w_lo]
    b.reverse(|b| mul_c_inplace_mod2m(b, x_lo, &prime.c_naf, &pool_x));
}

/// Exact 0-clean `rotate_right(word, ctz(r))` using 2-pass dirty echo on 1 dirty wire `d` (0 clean wires!).
/// Uses involution factorization of `rot_right(word, k) = I2(I1(word))` where `I1` reverses `[0..L]` and `I2` reverses `[0..k]` & `[k..L]`.
fn rotate_right_ctz_0clean(
    b: &mut Builder,
    word: &[u16],
    r: &[u16],
    all_wires: &[u16],
) {
    let wlen = word.len();
    let rn = r.len();
    let w_pool = disjoint_pool(all_wires, &[word, r]);
    let sel = w_pool[0];
    let w = &w_pool[1..];
    assert!(w.len() >= rn && rn <= 129);
    let build = |b: &mut Builder| {
        for i in 1..rn {
            b.ccx(w[i - 1], r[i - 1], w[i]);
        }
    };
    let toggle_bit_j = |b: &mut Builder, j: usize| {
        let bit_mask = 1usize << j;
        let tap = |b: &mut Builder| {
            for i in 1usize..rn {
                if ((i ^ (i - 1)) & bit_mask) != 0 {
                    b.cx(w[i], sel);
                }
            }
        };
        tap(b);
        b.reverse(build);
        b.x(w[0]);
        build(b);
        tap(b);
    };
    let c_rev_slice = |b: &mut Builder, ctl: u16, sl: &[u16]| {
        let m = sl.len();
        for i in 0..m / 2 {
            b.cswap(ctl, sl[i], sl[m - 1 - i]);
        }
    };

    b.xs(&r[..rn - 1]);
    build(b);
    let j_lim = if rn > 128 { 8usize } else { 7usize };
    for j in 0..j_lim {
        let k = (1usize << j) % wlen;
        if k == 0 {
            continue;
        }
        // `rot_right(word, k)`: reverse `[0..k]` & `[k..wlen]` FIRST, then reverse `[0..wlen]`!
        // Each involution calls `toggle_bit_j` twice so `w[0]` returns cleanly to its original value.
        // I1: reverse `word[..k]` and `word[k..]`
        toggle_bit_j(b, j);
        c_rev_slice(b, sel, &word[..k]);
        c_rev_slice(b, sel, &word[k..]);
        toggle_bit_j(b, j);
        c_rev_slice(b, sel, &word[..k]);
        c_rev_slice(b, sel, &word[k..]);
        // I2: reverse whole `word`
        toggle_bit_j(b, j);
        c_rev_slice(b, sel, word);
        toggle_bit_j(b, j);
        c_rev_slice(b, sel, word);
    }
    b.reverse(build);
    b.xs(&r[..rn - 1]);
}

/// Exact 1-clean-wire (`aux0` ONLY!) Stage 5.2 `three_step_swap_mod_r` for `n = 128`, `y_ext.len() >= 128`:
/// `(r, reg = B, y_ext = Q*r + A, aux0 = 0) -> (r, reg = A, y_ext = Q*r + B, aux0 = 0)`!
pub(super) fn three_step_swap_mod_r_1clean(
    b: &mut Builder,
    r: &[u16],
    reg: &[u16],
    y_ext: &[u16],
    aux0: u16,
    all_wires: &[u16],
) {
    let n = r.len();
    assert!(n >= 16 && n <= 128);
    assert_eq!(reg.len(), n);
    assert!(y_ext.len() >= n);
    let a = &y_ext[..n];
    let pool = disjoint_pool(all_wires, &[r, reg, a, &[aux0]]);

    // Step 1: y_ext += reg (0 clean wires via asym_0fire_no_ov!)
    asym_0fire_no_ov(b, reg, y_ext, 0, false, all_wires);

    // Step 2a: reg <- (-B) mod r (1 clean wire aux0)
    {
        b.x(aux0);
        b.zero_test(&[], reg, aux0, &pool);
        for &q in reg {
            b.cx(aux0, q);
        }
        b.ttk_ctrl_add(&[aux0], r, reg, None, &pool);
        b.inc_dirty(&[aux0], reg, None, &pool);
        b.zero_test(&[], reg, aux0, &pool);
        b.x(aux0);
    }

    // Step 2b: reg <- (reg + y_ext) mod r using ONLY aux0!
    // 2b.1: Add y[0..t] into reg[0..t] (using ONLY aux0, no second fire!)
    let a = &y_ext[..n];
    for i in 1..n {
        b.cx(a[i], reg[i]);
    }
    for i in (1..n - 1).rev() {
        b.cx(a[i], a[i + 1]);
    }
    for i in 0..n - 1 {
        b.ccx(reg[i], a[i], a[i + 1]);
    }
    for i in (0..n - 1).rev() {
        b.ccx(reg[i], a[i], a[i + 1]);
        b.zero_test(&[r[i + 1]], &r[..=i], aux0, &pool);
        b.ccx(aux0, a[i], reg[i]);
    }
    b.x(r[0]);
    b.cx(r[0], aux0);
    b.x(r[0]);
    for i in 1..n - 1 {
        b.cx(a[i], a[i + 1]);
    }
    for i in 1..n {
        b.cx(a[i], reg[i]);
    }

    // 2b.2: Add carry * 2^t into reg mod r!
    let carry = |b: &mut Builder| {
        let sweep = |b: &mut Builder| {
            b.xs(reg);
            for i in 1..n {
                b.cx(a[i], reg[i]);
            }
            for i in (1..n - 1).rev() {
                b.cx(a[i], a[i + 1]);
            }
            for i in 0..n - 1 {
                b.ccx(reg[i], a[i], a[i + 1]);
            }
        };
        first_bit_624(b, r, a, false, &[], aux0, &pool);
        sweep(b);
        first_bit_624(b, r, a, false, &[], aux0, &pool);
        b.reverse(sweep);
    };
    // Compute carry into aux0 -> rotate reg by t (0-clean!) -> reg += aux0 -> un-rotate reg -> uncompute aux0!
    // Note: reg_lo = reg[0..t] is UNCHANGED by reg += aux0 * 2^t, so carry(b) is 100% invariant!
    carry(b);
    rotate_right_ctz_0clean(b, reg, r, &all_wires_without(all_wires, &[aux0]));
    b.inc_dirty(&[aux0], reg, None, &pool);
    b.reverse(|b| rotate_right_ctz_0clean(b, reg, r, &all_wires_without(all_wires, &[aux0])));
    carry(b);
    // Now aux0 === 0! Reduce reg mod r (handles wrap reg_hi == r_odd -> 0) using aux0 as borrow wire!
    reduce_624(b, r, reg, aux0);
    b.x(aux0);
    // Uncompute aux0 = [did_wrap] = [reg[t..n] == 0] & [carry == 1] using 2-pass dirty echo on d = pool[0]!
    {
        let d = pool[0];
        let p_scan = &pool[1..];
        let w = &p_scan[..n];
        let p_fb = &p_scan[n..];
        let toggle_hi_zero = |b: &mut Builder| {
            b.xs(reg);
            for root in [false, true] {
                let scan = |b: &mut Builder| {
                    if root {
                        b.cx(reg[n - 1], w[n - 1]);
                    }
                    for i in (0..n - 1).rev() {
                        b.ccx(reg[i], w[i + 1], w[i]);
                    }
                };
                scan(b);
                first_bit_624(b, r, w, false, &[], d, p_fb);
                b.reverse(scan);
            }
            b.xs(reg);
        };
        let carry_ctrl = |b: &mut Builder| {
            let sweep = |b: &mut Builder| {
                b.xs(reg);
                for i in 1..n {
                    b.cx(a[i], reg[i]);
                }
                for i in (1..n - 1).rev() {
                    b.cx(a[i], a[i + 1]);
                }
                for i in 0..n - 1 {
                    b.ccx(reg[i], a[i], a[i + 1]);
                }
            };
            first_bit_624(b, r, a, false, &[d], aux0, p_scan);
            sweep(b);
            first_bit_624(b, r, a, false, &[d], aux0, p_scan);
            b.reverse(sweep);
        };
        toggle_hi_zero(b);
        carry_ctrl(b);
        toggle_hi_zero(b);
        carry_ctrl(b);
    }

    // 2b.3: Rotate y_ext right by t (using 0-clean rotate or aux0 -> aux0 returns 0!), run digit loop using aux0 as `fire`!
    rotate_right_ctz_0clean(b, y_ext, r, &all_wires_without(all_wires, &[aux0]));
    let pivot = |b: &mut Builder| {
        for i in (1..n - 1).rev() {
            b.x(r[i]);
            b.cswap(r[i], reg[i], reg[i + 1]);
            b.x(r[i]);
        }
    };
    let digit = |b: &mut Builder, bit: Option<(u16, usize)>| {
        let tap = |b: &mut Builder| {
            if let Some((q, j)) = bit {
                b.cx(q, aux0);
                if j < n - 1 {
                    // Mask out wrapped low t bits: aux0 ^= q & [r[0..=j] == 0] -> net q & [j >= t]!
                    let p_t = disjoint_pool(all_wires, &[&r[0..=j], &[q, aux0]]);
                    b.zero_test(&[q], &r[0..=j], aux0, &p_t);
                }
            }
        };
        tap(b);
        for &q in reg {
            b.swap(aux0, q);
        }
        pivot(b);
        b.x(r[0]);
        b.cswap(r[0], reg[0], reg[1]);
        b.x(r[0]);
        b.reverse(pivot);
        reduce_624(b, r, reg, aux0);
        b.x(aux0);
        tap(b);
        first_bit_624(b, r, reg, false, &[], aux0, &pool);
    };
    for _ in y_ext {
        b.reverse(|b| digit(b, None));
    }
    for (j, &q) in y_ext.iter().rev().enumerate() {
        digit(b, Some((q, j)));
    }
    b.reverse(|b| rotate_right_ctz_0clean(b, y_ext, r, &all_wires_without(all_wires, &[aux0])));

    // Step 3: y_ext -= reg (0 clean wires via asym_0fire_no_ov!)
    asym_0fire_no_ov(b, reg, y_ext, 0, true, all_wires);
}

pub(super) fn all_wires_without(all_wires: &[u16], excl: &[u16]) -> Vec<u16> {
    all_wires.iter().copied().filter(|w| !excl.contains(w)).collect()
}

/// Exact 0-clean Stage 7a fused 3-step swap (`r[128], reg[128] (R_r -> k), y_ext[256] (Z_k -> Y_orig)`):
/// uses ZERO extra clean wires!
pub(super) fn three_step_swap_s7a_0clean(
    b: &mut Builder,
    r: &[u16],
    reg: &[u16],
    y_ext: &[u16],
    all_wires: &[u16],
) {
    let n = r.len();
    let ylen = y_ext.len();
    let w_lo = n - 1;
    assert!(ylen >= w_lo && n >= 10);
    let xor_lo = |b: &mut Builder, src: &[u16], dst: &[u16]| {
        let pool_cp = disjoint_pool(all_wires, &[r, src, dst]);
        let pass = |b: &mut Builder| {
            for i in 0..w_lo {
                b.ccx(r[i + 1], src[i], dst[i]);
            }
        };
        pass(b);
        b.dec_dirty(&[], r, None, &pool_cp);
        pass(b);
        b.inc_dirty(&[], r, None, &pool_cp);
    };

    // 1. Zero reg[0..t] using R_r mod 2^t === (C * Z_k) mod 2^t
    let y_lo = &y_ext[..w_lo];
    let pool_y = disjoint_pool(all_wires, &[y_lo]);
    mul_c_inplace_mod2m(b, y_lo, &prime_secp_c_naf(), &pool_y);
    xor_lo(b, y_lo, reg);
    b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime_secp_c_naf(), &pool_y));

    // 2. y_ext += reg (0 clean!), negate reg mod r (0 clean!)
    asym_0fire_no_ov(b, reg, y_ext, 0, false, all_wires);
    negate_mod_0clean(b, &[], reg, r, all_wires);

    // 3. 256 inverse doublings -> adjust_even(fwd) -> 256 forward doublings injecting y_ext -> adjust_even(inv)
    for _ in 0..ylen {
        b.reverse(|b| double_mod_0clean(b, &[], reg, r, None, all_wires));
    }
    adjust_even_0clean(b, r, reg, None, false, all_wires);
    for &q in y_ext.iter().rev() {
        double_mod_0clean(b, &[], reg, r, Some(q), all_wires);
    }
    adjust_even_0clean(b, r, reg, Some(y_lo), true, all_wires);

    // 4. Restore reg[0..t], y_ext -= k, copy (C * k)[0..t] into y_ext[0..t]
    xor_lo(b, y_lo, reg);
    asym_0fire_no_ov(b, reg, y_ext, 0, true, all_wires);
    let reg_lo = &reg[..w_lo];
    let pool_r = disjoint_pool(all_wires, &[reg_lo]);
    mul_c_inplace_mod2m(b, reg_lo, &prime_secp_c_naf(), &pool_r);
    xor_lo(b, reg_lo, y_lo);
    b.reverse(|b| mul_c_inplace_mod2m(b, reg_lo, &prime_secp_c_naf(), &pool_r));
}

/// Exact 0-clean Stage 7b P2 long division (`domain: Y_orig >= k * C`, `P(fail) < 2^{-95}`):
/// `y <- y - k * C`, then `divide_reduced_0clean(r, y, k)` -> `y = Z_out = Y / r mod P`, `k = 0^{128}`!
pub(super) fn p2_long_div_0clean(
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

    for &sh in &c_bits {
        asym_0fire_no_ov(b, k, y, sh, true, all_wires);
    }
    divide_reduced_0clean(b, r, y, k);
}

/// `n = 127` (`r < 2^127`, Regime A) dynamic `pack_z_exact` for `k_fin >= 11` (`r_rev.len() == 128`, `y.len() == 254`).
pub(super) fn pack_z_exact_dyn_ge11_254_n127(
    b: &mut Builder,
    en: u16,
    r_rev: &[u16], // len 128 (r_rev[127] == en!)
    l_rev: &[u16], // len 128 ([u_mix | rev(g)])
    y: &[u16],     // len 254 (q_h in y[0..245], 0 in y[245..254] when en == 1)
    all_wires: &[u16],
) {
    let n = r_rev.len() - 1;
    assert!(matches!(n, 121 | 123 | 124 | 125 | 126 | 127 | 128));
    assert_eq!(y.len(), 254);
    let k_lo = 11usize;
    let max_sh = n - k_lo; // 116
    let k_lo_step = 245usize;
    let scratch_c = y[245];
    let top_clean = y[246];
    let sh_reg = &y[247..254]; // 7 bits, clean 0 when en == 1!

    let toggle_sh_reg = |b: &mut Builder| {
        let word: Vec<_> = r_rev[k_lo - 1..n].iter().rev().copied().collect();
        address_624(b, all_wires, en, top_clean, sh_reg, true, &word, |i| i);
    };
    toggle_sh_reg(b);

    let r_rot = &r_rev[0..n];
    let l_rot = &l_rev[0..n];
    {
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], r_rot, sh_reg, &pool_r);
        let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], l_rot, sh_reg, &pool_l);
    }

    for j in 0..k_lo_step {
        let yj = y[j];
        let pool = disjoint_pool(all_wires, &[r_rot, l_rot, &[en, top_clean, yj]]);
        b.ttk_ctrl_add(&[en, yj], r_rot, l_rot, Some(top_clean), &pool);
        b.cx(en, yj);
        b.ccx(en, top_clean, yj);
        b.ttk_lt(&[en], l_rot, r_rot, yj, &pool);
        let loans = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en, top_clean, yj, scratch_c]]);
        split_out_624(b, l_rot, sh_reg, max_sh, en, top_clean, yj, scratch_c, &loans);
    }
    let loans = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en, scratch_c]]);
    unsplit_624(b, l_rot, sh_reg, max_sh, en, scratch_c, k_lo_step, &loans);

    {
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], r_rot, sh_reg, &pool_r);
        let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], l_rot, sh_reg, &pool_l);
    }
    toggle_sh_reg(b);
    for i in 0..9 {
        b.cswap(en, l_rev[i], y[k_lo_step + i]);
    }
    b.ccx(en, l_rev[9], l_rev[0]);
    b.ccx(en, l_rev[0], l_rev[9]);
}

/// `n = 127` (`r < 2^127`, Regime A) Stage 3b Cases 1..4 (`117..=126`, `r' == 3`, `3..=116`).
pub(super) fn stage3b_lo_n127_cases123(
    b: &mut Builder,
    r_rev: &[u16], // len 128 (r_rev[127] == 0!)
    l_rev: &[u16], // len 128 ([0^{k_fin} | rev(g_enc)])
    y: &[u16],     // len 254 (Z_exact[0..254])
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = r_rev.len() - 1;
    assert!(matches!(n, 121 | 123 | 124 | 125 | 126 | 127 | 128) && y.len() == 254 && is_secp_c_naf(prime));
    let en_clean = r_rev[n];

    // Case 3+4 (virtual_high (n-10)..=(n-1)) MUST run FIRST while l_rev[0] === 0 on all off-band lanes!
    horner_neg_p_preserving_g_dyn_opt627_impl(
        b,
        n - 10,
        n - 1,
        r_rev,
        l_rev,
        y,
        prime,
        r_rev[n - 1],
        all_wires,
        true,
        None,
    );

    // Case 1: r' == 3
    {
        let pool_e = disjoint_pool(all_wires, &[&r_rev[0..n], &[en_clean]]);
        b.zero_test(&[r_rev[0], r_rev[1]], &r_rev[2..n], en_clean, &pool_e);
        let a0 = l_rev[0];
        let a1 = l_rev[1];
        let inc_mod3 = |b: &mut Builder, yj: u16| {
            let pool = disjoint_pool(all_wires, &[&[en_clean, yj, a0, a1]]);
            b.cx(a0, a1);
            b.mcx_dirty(&[en_clean, yj, a1], a0, &pool);
            b.cx(a0, a1);
            b.x(a1);
            b.mcx_dirty(&[en_clean, yj, a1], a0, &pool);
            b.x(a1);
        };
        for (j, &yj) in y.iter().enumerate() {
            if j & 1 == 1 {
                inc_mod3(b, yj);
            } else {
                b.reverse(|b| inc_mod3(b, yj));
            }
        }
        b.zero_test(&[r_rev[0], r_rev[1]], &r_rev[2..n], en_clean, &pool_e);
    }

    // Case 2 (merged 3..=(n-11)): single 1-sweep `merged` band (`fire = r_rev[n-9]`, `z254 = r_rev[n-8]`, `sh_reg = (n-7)..n`)!
    horner_neg_p_preserving_g_rotated_impl(
        b,
        3,
        n - 11,
        r_rev,
        l_rev,
        y,
        prime,
        r_rev[n - 9],
        all_wires,
        true,
        Some(r_rev[n - 8]),
    );
}

/// `n_lo in {126, 127, 128}` (`r < 2^{n_lo}`, Regime A) Stage 3c (`Detail A`): `y[0..255] <- g * y[0..255]`.
pub(super) fn stage3c_lo_n127(
    b: &mut Builder,
    l: &[u16],     // len n_lo ([g (0..m_lo) | rev(W_2) (m_lo..n_lo)])
    r_reg: &[u16], // len n_lo + 1 ([0^{m_lo} | rev(r')], r_reg[0] === 0!)
    y: &[u16],     // len 255
    all_wires: &[u16],
) {
    let n = l.len();
    assert!(matches!(n, 121 | 123 | 124 | 125 | 126 | 127 | 128));
    assert_eq!(r_reg.len(), n + 1);
    assert_eq!(y.len(), 255);
    let en = r_reg[0];
    const K_HI_SMALL: usize = 21;

    // 1a. g == 2
    {
        let toggle_g2 = |b: &mut Builder| {
            joint_match_624(b, all_wires, r_reg, l, 2, 2, &[l[1]], &[l[0]], en);
        };
        toggle_g2(b);
        let pool_y = disjoint_pool(all_wires, &[y, &[en]]);
        b.rot_left(&[en], y, 1, &pool_y);
        toggle_g2(b);
    }

    // 1b. g == 3
    {
        let toggle_g3 = |b: &mut Builder| {
            joint_match_624(b, all_wires, r_reg, l, 2, 2, &l[..2], &[], en);
        };
        toggle_g3(b);
        let c0 = r_reg[1];
        let c1 = y[254];
        for j in 0..254usize {
            let yj = y[j];
            let pool = disjoint_pool(all_wires, &[&[en, c0, c1, yj]]);
            b.ccx(en, c0, yj);
            b.x(yj);
            b.cx(c0, c1);
            b.mcx_dirty(&[en, yj, c1], c0, &pool);
            b.cx(c0, c1);
            b.x(yj);
            b.x(c1);
            b.mcx_dirty(&[en, yj, c1], c0, &pool);
            b.x(c1);
        }
        b.cswap(en, c0, c1);
        toggle_g3(b);
    }

    // 2a. m_lo >= 22 && 3 <= bl(g) <= 21
    {
        let toggle_a = |b: &mut Builder| {
            for from in [K_HI_SMALL, 2] {
                joint_match_624(b, all_wires, r_reg, l, K_HI_SMALL + 1, from, &[], &[], en);
            }
        };
        toggle_a(b);
        mul_y_by_g_ctrl(b, en, &l[0..K_HI_SMALL], &r_reg[1..=K_HI_SMALL], y[254], y, 3, all_wires);
        toggle_a(b);
    }

    // 2b. m_lo == mv in 3..=21 && 3 <= bl(g) <= mv
    for mv in 3..=K_HI_SMALL {
        let toggle_b = |b: &mut Builder| {
            let p1 = disjoint_pool(all_wires, &[&r_reg[1..=mv], &[en]]);
            b.zero_test(&[r_reg[mv]], &r_reg[1..mv], en, &p1);
            let mut z2 = Vec::with_capacity((mv - 1) + (mv - 2));
            z2.extend_from_slice(&r_reg[1..mv]);
            z2.extend_from_slice(&l[2..mv]);
            let p2 = disjoint_pool(all_wires, &[&z2, &[r_reg[mv], en]]);
            b.zero_test(&[r_reg[mv]], &z2, en, &p2);
        };
        let mut carry = Vec::with_capacity(mv);
        carry.extend_from_slice(&r_reg[1..mv]);
        carry.push(y[253]);
        toggle_b(b);
        mul_y_by_g_ctrl(b, en, &l[0..mv], &carry, y[254], y, 3, all_wires);
        toggle_b(b);
    }

    // 3. Dynamic 22 <= bl(g) <= m_lo <= 127
    {
        const K_SPLIT: usize = 22;
        const TOP_ZERO: usize = K_SPLIT - 1; // 21
        let max_sh = n - K_SPLIT; // 105
        let n_steps = 255 - TOP_ZERO; // 234
        let mut r_rot: Vec<u16> = Vec::with_capacity(n);
        r_rot.push(y[234]);
        r_rot.extend_from_slice(&r_reg[1..n]);
        let c_out = y[239];
        let aux_s = y[240];
        let tree_anc = &y[241..248];
        let sh_reg = &y[248..255];

        let toggle_en = |b: &mut Builder| {
            let p0 = disjoint_pool(all_wires, &[&r_reg[1..K_SPLIT], &[en]]);
            b.zero_test(&[], &r_reg[1..K_SPLIT], en, &p0);
            joint_match_624(b, all_wires, r_reg, l, K_SPLIT, K_SPLIT - 1, &[], &[], en);
        };
        toggle_en(b);
        let toggle_sh_reg = |b: &mut Builder| {
            address_624(b, all_wires, en, aux_s, sh_reg, true, &r_reg[TOP_ZERO..n], |i| {
                if i == 0 { 0 } else { n - TOP_ZERO - i }
            });
        };
        toggle_sh_reg(b);

        let a = [&y[235..237], l].concat();
        let x = [&y[237..239], &r_rot].concat();
        b.cx(en, x[1]);
        {
            let pool_l = disjoint_pool(all_wires, &[&a, sh_reg, &[en]]);
            b.barrel_rot_left(&[en], &a, sh_reg, &pool_l);
            let pool_r = disjoint_pool(all_wires, &[&x, sh_reg, &[en]]);
            b.barrel_rot_left(&[en], &x, sh_reg, &pool_r);
        }
        for j in 0..n_steps {
            let yj = y[j];
            let loans = disjoint_pool(all_wires, &[&a, &x, tree_anc, sh_reg, &[en, yj, c_out, aux_s]]);
            let k = a.len() - 1;
            for i in 1..=k { b.cx(a[i], x[i]); }
            b.mcx_dirty(&[en, yj, a[k]], c_out, &loans);
            for i in (1..k).rev() { b.cx(a[i], a[i + 1]); }
            for i in 0..k { b.ccx(x[i], a[i], a[i + 1]); }
            b.mcx_dirty(&[en, yj, x[k], a[k]], c_out, &loans);
            for i in 2..=k {
                b.ccx(aux_s, a[i], x[i]);
                b.cx(aux_s, x[i]);
            }
            b.ccx(en, yj, aux_s);
            sel_prefix_taps_624(
                b,
                yj,
                sh_reg,
                tree_anc,
                aux_s,
                n,
                &mut |b, jj| {
                    let i = jj + 2;
                    if i < k { b.ccx(x[i], a[i], a[i + 1]); }
                    b.ccx(aux_s, a[i], x[i]);
                },
                en,
                false,
            );
            for i in 2..=k { b.cx(aux_s, x[i]); }
            for i in (0..2).rev() { b.ccx(x[i], a[i], a[i + 1]); }
            for i in 1..k { b.cx(a[i], a[i + 1]); }
            for i in 1..=k { b.cx(a[i], x[i]); }
            b.cx(en, yj);
            b.ccx(en, c_out, yj);
            b.ttk_lt(&[en], &x, &a, yj, &loans);
            for i in (max_sh + 1..n).rev() { b.cswap(en, c_out, x[i + 2]); }
            b.cx(en, aux_s);
            let mut leaf_sw = |b: &mut Builder, i: usize| { b.cswap(aux_s, c_out, x[i + 2]); };
            sel_prefix_cond_clean_rev(b, en, sh_reg, tree_anc, aux_s, max_sh + 1, &mut leaf_sw);
            b.cswap(en, c_out, yj);
        }
        let mut cycle = x[2..=max_sh + 2].to_vec();
        cycle.push(c_out);
        b.rot_left(&[aux_s], &cycle, n_steps, &[]);
        {
            let pool_l = disjoint_pool(all_wires, &[&a, sh_reg, &[en]]);
            b.barrel_rot_right(&[en], &a, sh_reg, &pool_l);
            let pool_r = disjoint_pool(all_wires, &[&x, sh_reg, &[en]]);
            b.barrel_rot_right(&[en], &x, sh_reg, &pool_r);
        }
        b.cx(en, x[1]);
        toggle_sh_reg(b);
        for i in 1..TOP_ZERO { b.cswap(en, r_reg[i], y[n_steps + i]); }
        toggle_en(b);
    }
}

// =========================================================================
// 2. PUBLIC `Q = 622` (`C = 128`, `pass = 110`, `max_q <= 621`) DIV CORE
// =========================================================================

/// Clean-room `Q = 622` (`max_q <= 621`) `Sym-(128, 128)` DIV core:
/// `r`: 128 qubits, `y`: 256 qubits, `clean`: 128 clean `|0>` qubits (`C = 128`),
/// `pass`: 110 (or 111) dirty passengers (`v_lo[109]` + `sigma[1]`), total `622` qubits (`max_q = 621`)!
/// Uses the exact same `132` private classical bits (`bit0..bit0+132`).
/// Analytical domain: `r >= 16`, `Y >= k * C`, `!(2*k == r - 1 && 2*Y >= P + r*C)`, `(r | Y => Y < 2^255)`
/// (combined failure probability on secp256k1 point additions `< 2^{-95}`).
pub fn emit_div_622(
    r: &[u16],
    y: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, StageCounts) {
    assert_eq!(r.len(), 128);
    emit_div_622_impl(r, y, clean, pass, bit0, false, false)
}

/// General `Q = 622` (`max_q <= 621`, `C = n`, `n in {127, 128, 129}`) DIV core:
/// - `n = 127` (`I12`, Route D2): `r[127]`, `y[256]`, `clean[127]`, `pass[112]` (`622` qubits, `131` cl bits)
/// - `n = 128` (`Sym`, Route C):  `r[128]`, `y[256]`, `clean[128]`, `pass[110]` (`622` qubits, `132` cl bits)
/// - `n = 129` (`I4`,  Route D2): `r[129]`, `y[256]`, `clean[129]`, `pass[108]` (`622` qubits, `133` cl bits)
pub fn emit_div_622_n(
    r: &[u16],
    y: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, StageCounts) {
    emit_div_622_impl(r, y, clean, pass, bit0, false, false)
}

/// Positive-control 1-bit phase mutant (omits `m_s1` repayment in S5.3a -> must trigger phase error).
pub fn emit_div_622_poison(
    r: &[u16],
    y: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, StageCounts) {
    emit_div_622_impl(r, y, clean, pass, bit0, true, false)
}

fn emit_div_622_impl(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    omit_ms1_mutant: bool,
    omit_s6b_phase_mutant: bool,
) -> (Builder, StageCounts) {
    let n = r.len();
    let b_bits = 256usize;
    assert!(matches!(n, 127 | 128 | 129), "emit_div_622_impl expects n in 127..=129, got {n}");
    assert_eq!(y_in.len(), b_bits);
    assert_eq!(clean.len(), n); // C = n!
    let width = b_bits + 2 * n + pass.len();
    assert!(width >= 622 && width <= 624, "emit_div_622_impl unexpected width={width}");
    let mut lanes = clean
        .iter()
        .chain(pass)
        .chain(y_in)
        .chain(r)
        .copied()
        .collect::<Vec<_>>();
    lanes.sort_unstable();
    assert!(
        lanes.iter().copied().eq(0..(width as u16)),
        "emit_div_622 requires an exact wire bijection on 0..{width}"
    );

    let prime = PrimeSpec::secp256k1();
    let mut b = Builder::new();
    b.spare = false;
    b.opt627 = true;
    let mut sc = StageCounts::default();
    let mut mark_stage = |name: &'static str, rows: &mut Vec<Row>, prev: &mut usize| {
        if !name.contains("Walk") {
            crate::point_add::ymask::relay::factor_limb(rows, *prev);
        }
        let slice = &rows[*prev..];
        sc.stages.push((name, slice.len(), count_ccx(slice)));
        *prev = rows.len();
    };
    let mut prev_len = 0usize;

    let mut all_wires: Vec<u16> = Vec::with_capacity(width);
    all_wires.extend_from_slice(pass);
    all_wires.extend_from_slice(r);
    all_wires.extend_from_slice(y_in);
    all_wires.extend_from_slice(clean);

    // n + 3 private classical bits inside bit0..bit0+n+4 (131/132/133 bits for n=127/128/129):
    //   m_s1 = bit0, m_gu[0..n-2] = bit0+1..bit0+n-1, m_s6b_sp3 = m_gu[n-2],
    //   m_ov = bit0+1+n, m_s6b_sp = m_ov+1, m_s6b_sp2 = m_ov+2.
    let m_s1: u16 = bit0;
    let m_gu: Vec<u16> = (0..n).map(|j| bit0 + 1 + j as u16).collect();
    let m_s6b_sp3: u16 = m_gu[n - 2];
    let m_ov: u16 = bit0 + 1 + n as u16;
    let m_s6b_sp: u16 = m_ov + 1;
    let m_s6b_sp2: u16 = m_s6b_sp + 1;

    let mut y: Vec<u16> = y_in.to_vec();
    let l_lo: Vec<u16> = r.to_vec();
    let mut r_lo: Vec<u16> = clean[0..n].to_vec();

    // ---- STAGE 1 (P0a, r >= 16): Y -> (Q_r[0..252], R_r[0..n]) + 4 clean wires! ----
    let [r_top, sign, l_top, hi] = divide_reduced_622_r16(&mut b, &l_lo, &mut y, &mut r_lo);
    assert_eq!(y.len(), 252);
    let y_orig_252: Vec<u16> = y.clone();
    b.cx(l_lo[n - 1], hi); // hi = r[n-1]: 0 = Regime A (r < 2^{n-1}), 1 = Regime B (r >= 2^{n-1})!
    mark_stage("S1_P0a_r16", &mut b.rows, &mut prev_len);

    let mut r_reg: Vec<u16> = Vec::with_capacity(n + 1);
    r_reg.extend_from_slice(&r_lo);
    r_reg.push(r_top);

    // ---- STAGE 2 (Walk #1, n-bit, unconditional): cache = [l_top] ----
    {
        let loan = disjoint_pool(&all_wires, &[&l_lo, &r_reg, &[sign, l_top, hi]]);
        let cfg_2n1 = crate::point_add::ymask::relay::Relay2n1Cfg {
            n,
            l: l_lo.iter().map(|&q| q as i32).collect(),
            r: r_reg.iter().map(|&q| q as i32).collect(),
            loan: loan.iter().map(|&q| q as i32).collect(),
            sign: Some(sign as i32),
            back: false,
            all_gcd: true,
            no_prelude: false,
        };
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_2n1, &[l_top as i32], |kind, a, b_ctl, t| match kind {
            0 => b.x(t),
            1 => b.cx(b_ctl, t),
            2 => b.ccx(a, b_ctl, t),
            _ => unreachable!(),
        })
        .expect("S2_Walk1 emit_2n1_canonical");
    }
    mark_stage("S2_Walk1", &mut b.rows, &mut prev_len);

    // Helper: multi-control CSWAP(ctrls, a, bw) via 2 CX + 1 mcx_dirty (0 clean wires!)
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

    // Regime A wire views (n_lo = n - 1 in {126, 127, 128}):
    let n_lo = n - 1;
    let l_127: Vec<u16> = l_lo.clone(); // len n, already n_lo decompressed when r < 2^{n-1}!
    let r_127: Vec<u16> = r_reg[1..=n].to_vec(); // len n, r_127[0] == 0 when r < 2^{n-1}!
    let r_rev_lo: Vec<u16> = (0..=n_lo).map(|i| r_127[n_lo - i]).collect();
    let l_rev_lo: Vec<u16> = (0..=n_lo).map(|i| l_127[n_lo - i]).collect();
    let mut y_lo_254: Vec<u16> = y_orig_252.clone();
    y_lo_254.push(l_top);
    y_lo_254.push(r_reg[0]);
    let fire_s3a = y_lo_254[252]; // l_top = 0!
    let d0_ctrl = pass[0];
    let all_no_hi = all_wires_without(&all_wires, &[hi, d0_ctrl]);
    let q_hi_bits = 257 - n; // 130 (n=127), 129 (n=128), 128 (n=129)
    let cb_len = n - 3;      // 124 (n=127), 125 (n=128), 126 (n=129)
    let mut c_base: Vec<u16> = Vec::with_capacity(cb_len);
    c_base.extend_from_slice(&y_orig_252[q_hi_bits..252]); // n - 5 clean wires when hi == 1
    c_base.push(l_top);                                    // n - 4
    c_base.push(r_reg[0]);                                 // n - 3
    assert_eq!(c_base.len(), cb_len);

    // ---- STAGE 3A_LO (Regime A, controlled on !hi): S3a_lo + S3b_lo part 1 -> sign_eff in `sign`! ----
    {
        let mut sub = Builder::new();
        sub.spare = false;
        sub.opt627 = true;
        let toggle_rp_eq1 = |b: &mut Builder, tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo], &[tgt]]);
            b.zero_test(&[r_rev_lo[0]], &r_rev_lo[1..n_lo], tgt, &pool);
        };
        let toggle_rp_eq2 = |b: &mut Builder, tgt: u16| {
            let mut z = Vec::with_capacity(n_lo - 1);
            z.push(r_rev_lo[0]);
            z.extend_from_slice(&r_rev_lo[2..n_lo]);
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo], &[tgt]]);
            b.zero_test(&[r_rev_lo[1]], &z, tgt, &pool);
        };
        let toggle_rp_ge3 = |b: &mut Builder, tgt: u16| {
            b.x(tgt);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[..n_lo], &[tgt]]);
            b.zero_test(&[r_rev_lo[0]], &r_rev_lo[2..n_lo], tgt, &pool);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
        };
        let negate_lrev = |b: &mut Builder, en: u16| {
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo], &l_rev_lo, &[en]]);
            b.reverse(|b| add_leading_inner_624(b, &[en], &r_rev_lo[1..n_lo], &l_rev_lo[2..=n_lo], &pool, false));
            for &v in &l_rev_lo[..n_lo] { b.cx(en, v); }
            toggle_kfin_suffix(b, &[en], &r_rev_lo, 0, n_lo, &l_rev_lo[..n_lo], &pool);
            let pool_a = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo], &l_rev_lo, &[en]]);
            b.ttk_ctrl_add(&[en], &r_rev_lo[0..n_lo], &l_rev_lo[0..n_lo], Some(l_rev_lo[n_lo]), &pool_a);
            b.inc_dirty(&[en], &l_rev_lo, None, &pool_a);
        };
        let xor_gt_half = |b: &mut Builder, en: u16, tgt: u16| {
            let xor_k = |b: &mut Builder| {
                let a: Vec<_> = r_rev_lo[1..n_lo].iter().rev().copied().collect();
                let x: Vec<_> = l_rev_lo[2..=n_lo].iter().rev().copied().collect();
                let pool = disjoint_pool(&all_no_hi, &[&a, &x, &[tgt, en]]);
                first_bit_624(b, &a, &x, false, &[en], tgt, &pool);
            };
            b.cx(en, tgt);
            xor_k(b);
            let pool_sub = disjoint_pool(&all_no_hi, &[&r_rev_lo[1..n_lo], &l_rev_lo, &[en, tgt]]);
            let d_pad = pool_sub[0];
            let pool_s2 = &pool_sub[1..];
            let mut half_r_pad = Vec::with_capacity(n_lo);
            half_r_pad.extend_from_slice(&r_rev_lo[1..n_lo]);
            half_r_pad.push(d_pad);
            b.ttk_ctrl_sub(&[en], &half_r_pad, &l_rev_lo[0..n_lo], Some(l_rev_lo[n_lo]), pool_s2);
            b.inc_dirty(&[en, d_pad], &l_rev_lo[n_lo - 1..=n_lo], None, pool_s2);
            b.dec_dirty(&[en], &l_rev_lo, None, pool_s2);
            xor_k(b);
            b.inc_dirty(&[en], &l_rev_lo, None, pool_s2);
            b.dec_dirty(&[en, d_pad], &l_rev_lo[n_lo - 1..=n_lo], None, pool_s2);
            b.ttk_ctrl_add(&[en], &half_r_pad, &l_rev_lo[0..n_lo], Some(l_rev_lo[n_lo]), pool_s2);
        };

        // S3a_lo
        {
            toggle_rp_ge3(&mut sub, fire_s3a);
            sub.ccx(fire_s3a, y_lo_254[0], sign);
            let en_neg = r_rev_lo[n_lo];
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
            let pool_y = disjoint_pool(&all_no_hi, &[&y_lo_254[0..252], &[fire_s3a]]);
            sub.rot_right(&[fire_s3a], &y_lo_254[0..252], 1, &pool_y);
            toggle_rp_eq1(&mut sub, fire_s3a);
            sub.x(fire_s3a);
        }
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        b.x(hi);
        mark_stage("S3A_pre", &mut b.rows, &mut prev_len);

        // S3a_lo ge11 UNCONTROLLED: on Regime B (hi == 1), swap r_rev_lo[10..=n_lo] (n - 10 wires) with clean c_base
        // so r_rev_lo[10..n_lo] === 0^{n_lo - 10} and en === 0 -> 100% strict no-op on Regime B!
        {
            let en = r_rev_lo[n_lo];
            let ge11_sw = n - 10;
            for i in 0..ge11_sw {
                b.cswap(hi, r_rev_lo[10 + i], c_base[i]);
            }
            let pool_e = disjoint_pool(&all_wires, &[&r_rev_lo[10..n_lo], &[en]]);
            b.x(en);
            b.zero_test(&[], &r_rev_lo[10..n_lo], en, &pool_e);
            pack_z_exact_dyn_ge11_254_n127(&mut b, en, &r_rev_lo, &l_rev_lo, &y_lo_254, &all_wires);
            b.zero_test(&[], &r_rev_lo[10..n_lo], en, &pool_e);
            b.x(en);
            for i in (0..ge11_sw).rev() {
                b.cswap(hi, r_rev_lo[10 + i], c_base[i]);
            }
        }
        mark_stage("S3A_ge11", &mut b.rows, &mut prev_len);

        // S3a_lo kv = 1..=10 UNCONTROLLED (8 gates!): on Regime B (hi == 1), set r_rev_lo[n_lo]=0 (en), r_rev_lo[n_lo-1]=0 (fire),
        // r_rev_lo[n_lo-2]=1 so every kv in 1..=10 sees en === 0 -> 100% strict no-op on Regime B!
        {
            let en = r_rev_lo[n_lo];
            b.cswap(hi, r_rev_lo[n_lo], c_base[0]);
            b.cswap(hi, r_rev_lo[n_lo - 1], c_base[1]);
            b.cswap(hi, r_rev_lo[n_lo - 2], c_base[2]);
            b.cx(hi, r_rev_lo[n_lo - 2]);
            for kv in 1..=10usize {
                let pool_e = disjoint_pool(&all_wires, &[&r_rev_lo[kv - 1..n_lo], &[en]]);
                b.zero_test(&[r_rev_lo[kv - 1]], &r_rev_lo[kv..n_lo], en, &pool_e);
                pack_z_exact_fixed_k(&mut b, en, &r_rev_lo, &l_rev_lo, &y_lo_254, kv, r_rev_lo[n_lo - 1], &all_wires);
                b.zero_test(&[r_rev_lo[kv - 1]], &r_rev_lo[kv..n_lo], en, &pool_e);
            }
            b.cx(hi, r_rev_lo[n_lo - 2]);
            b.cswap(hi, r_rev_lo[n_lo - 2], c_base[2]);
            b.cswap(hi, r_rev_lo[n_lo - 1], c_base[1]);
            b.cswap(hi, r_rev_lo[n_lo], c_base[0]);
        }
        mark_stage("S3A_kv1_10", &mut b.rows, &mut prev_len);
        // Finish S3a_lo g0 encoding (tiny, controlled on !hi):
        {
            let mut sub_g0 = Builder::new();
            sub_g0.spare = false;
            sub_g0.opt627 = true;
            sub_g0.cx(l_rev_lo[0], l_rev_lo[n_lo]);
            let pool_g0 = disjoint_pool(&all_no_hi, &[&l_rev_lo]);
            sub_g0.zero_test(&[], &l_rev_lo[1..=n_lo], l_rev_lo[0], &pool_g0);
            b.x(hi);
            emit_controlled(&mut b, hi, d0_ctrl, &sub_g0.rows);
            b.x(hi);
        }

        // S3b_lo part 1 Cases 1..4 UNCONTROLLED (9 gates!): on Regime B (hi == 1), set r_rev_lo[n_lo]=0,
        // r_rev_lo[n_lo-1]=1, and l_rev_lo[0]=0 via clean c_base[0..3], making Cases 1..4 see en === 0
        // (and virtual_high's borrow swap see clean l_ext[0] === 0) -> 100% strict no-op on Regime B!
        b.cswap(hi, r_rev_lo[n_lo], c_base[0]);
        b.cswap(hi, r_rev_lo[n_lo - 1], c_base[1]);
        b.cswap(hi, l_rev_lo[0], c_base[2]);
        b.cx(hi, r_rev_lo[n_lo - 1]);
        stage3b_lo_n127_cases123(&mut b, &r_rev_lo, &l_rev_lo, &y_lo_254, &prime, &all_wires);
        mark_stage("S3A_cases1234", &mut b.rows, &mut prev_len);
        b.cx(hi, r_rev_lo[n_lo - 1]);
        b.cswap(hi, l_rev_lo[0], c_base[2]);
        b.cswap(hi, r_rev_lo[n_lo - 1], c_base[1]);
        b.cswap(hi, r_rev_lo[n_lo], c_base[0]);

        b.x(hi);
        // S3b_lo part 1 Case 5 (k_fin == 127) NATIVE-CONTROLLED (short_naf_0clean_top1_core!):
        {
            let mut y_255 = Vec::with_capacity(255);
            y_255.extend_from_slice(&y_lo_254);
            y_255.push(l_rev_lo[n_lo]);
            b.x(l_rev_lo[n_lo]);
            horner_0clean_top1_ctrl(&mut b, &[hi, r_rev_lo[n_lo - 1]], &l_rev_lo[..n_lo], &y_255, &r_rev_lo[..n_lo - 1], &prime, &all_wires);
            b.x(l_rev_lo[n_lo]);
        }
        mark_stage("S3A_case5", &mut b.rows, &mut prev_len);

        // Post-Horner: r' == 2 flip + negate by sign_eff (tiny, controlled on !hi!)
        let mut sub_post = Builder::new();
        sub_post.spare = false;
        sub_post.opt627 = true;
        {
            let mut z2 = Vec::with_capacity(n_lo - 1);
            z2.push(r_rev_lo[0]);
            z2.extend_from_slice(&r_rev_lo[2..n_lo]);
            let pool_eq2 = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo], &[l_rev_lo[0]]]);
            sub_post.zero_test(&[r_rev_lo[1]], &z2, l_rev_lo[0], &pool_eq2);
        }
        {
            let en_neg = r_rev_lo[n_lo];
            let toggle_en_neg = |b: &mut Builder| {
                b.cx(sign, en_neg);
                let pool1 = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo], &[sign, en_neg]]);
                b.cx(r_rev_lo[1], r_rev_lo[0]);
                b.zero_test(&[sign, r_rev_lo[0]], &r_rev_lo[2..n_lo], en_neg, &pool1);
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

    // ---- STAGE 3B_HI Part 1 (Regime B, r >= 2^127): compute W_1 = (-1)^walk_parity * (-P * u_pos) mod r' ----
    let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect(); // [r'[0..k_fin] | 0^{m_fin-1}], r_rev_hi[127] = r_reg[1]
    let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect(); // [u_pos (k_fin-1) | rev(g)]

    // Split m_fin == 1 (r_reg[1] == 1 -> hi becomes 0 clean!) from m_fin >= 2 (hi == 1, r_reg[1] == 0):
    b.cx(r_reg[1], hi);

    // Order in Part 1: B3b -> B1 -> B2 -> B3a!
    //   - B3b runs FIRST while hi == 0 on m_fin == 1 (and leaves r_reg[1] === 0 clean!).
    //   - B1 runs SECOND (gated on r_reg[1] == 1; writes W_1[126] into hi, leaving r_reg[1] === 1!).
    //   - B2 & B3a consume u_pos[125] / u_pos[124] so they NEVER touch r_reg[1] (gated on !r_reg[1] & hi)!
    // Case B3b (m_fin >= 4, unique predicate: hi == 1 && r_reg[2] == 0 && r_reg[3] == 0):
    {
        b.x(r_reg[2]);
        b.x(r_reg[3]);
        horner_masked_ge4_0clean_ctrl(&mut b, &[hi, r_reg[2], r_reg[3]], &c_base, r_reg[1], &l_rev_hi[0..n - 4], &r_rev_hi[0..n - 3], &prime, &all_wires);
        negate_mod_0clean(&mut b, &[hi, r_reg[2], r_reg[3], sign], &c_base, &r_rev_hi[0..n - 3], &all_wires);
        b.x(r_reg[3]);
        b.x(r_reg[2]);
    }
    mark_stage("S3B_B3b", &mut b.rows, &mut prev_len);
    // Case B1 (m_fin == 1, unique predicate: r_reg[1] == 1):
    {
        b.cx(r_reg[1], l_lo[0]); // l_lo[0]: 1 -> 0 clean on m_fin == 1!
        let mut c_n1: Vec<u16> = c_base.clone();
        c_n1.push(l_lo[0]);
        c_n1.push(hi);
        horner_consume_msb_top1_ctrl(&mut b, &[r_reg[1]], &c_n1, &l_rev_hi[0..n - 2], l_rev_hi[n - 2], &r_rev_hi[0..n - 1], &prime, &all_wires);
        let mut acc_n = c_n1;
        acc_n.push(l_rev_hi[n - 2]);
        negate_mod_0clean_top1(&mut b, &[r_reg[1], sign], &acc_n, &r_rev_hi[0..n - 1], &all_wires);
    }
    mark_stage("S3B_B1", &mut b.rows, &mut prev_len);
    // Case B2 (m_fin == 2, unique predicate: !r_reg[1] && hi == 1 && r_reg[2] == 1; consumes l_rev_hi[n-3], NEVER touches r_reg[1]!):
    {
        b.x(r_reg[1]);
        {
            let p_l1 = disjoint_pool(&all_wires, &[&[r_reg[1], hi, r_reg[2], l_lo[1]]]);
            b.mcx_dirty(&[r_reg[1], hi, r_reg[2]], l_lo[1], &p_l1); // l_lo[1]: 1 -> 0 clean on m_fin == 2!
        }
        let mut c_n2: Vec<u16> = c_base.clone();
        c_n2.push(l_lo[1]);
        horner_consume_msb_top1_ctrl(&mut b, &[r_reg[1], hi, r_reg[2]], &c_n2, &l_rev_hi[0..n - 3], l_rev_hi[n - 3], &r_rev_hi[0..n - 2], &prime, &all_wires);
        let mut acc_n1 = c_n2;
        acc_n1.push(l_rev_hi[n - 3]);
        negate_mod_0clean_top1(&mut b, &[r_reg[1], hi, r_reg[2], sign], &acc_n1, &r_rev_hi[0..n - 2], &all_wires);
        b.x(r_reg[1]);
    }
    mark_stage("S3B_B2", &mut b.rows, &mut prev_len);
    // Case B3a (m_fin == 3, unique predicate: !r_reg[1] && hi == 1 && !r_reg[2] && r_reg[3]; consumes l_rev_hi[n-4], NEVER touches r_reg[1]!):
    {
        b.x(r_reg[1]);
        b.x(r_reg[2]);
        horner_consume_msb_top1_ctrl(&mut b, &[r_reg[1], hi, r_reg[2], r_reg[3]], &c_base, &l_rev_hi[0..n - 4], l_rev_hi[n - 4], &r_rev_hi[0..n - 3], &prime, &all_wires);
        let mut acc_n2 = c_base.clone();
        acc_n2.push(l_rev_hi[n - 4]);
        negate_mod_0clean_top1(&mut b, &[r_reg[1], hi, r_reg[2], r_reg[3], sign], &acc_n2, &r_rev_hi[0..n - 3], &all_wires);
        b.x(r_reg[2]);
        b.x(r_reg[1]);
    }
    mark_stage("S3B_B3a", &mut b.rows, &mut prev_len);

    // ---- SYNCHRONIZED UNCONDITIONAL `Hmr(sign -> m_s1)`: frees `sign === 0` on BOTH regimes! ----
    b.hmr(sign, m_s1);

    // ---- STAGE 3B_HI Part 2 (Regime B, exact reverse order: B3a -> B2 -> B1 -> B3b!): ----
    // Case B3a (m_fin == 3, !r_reg[1] && hi && !r_reg[2] && r_reg[3]):
    {
        b.x(r_reg[1]);
        b.x(r_reg[2]);
        let mut acc_n2: Vec<u16> = c_base.clone();
        acc_n2.push(l_rev_hi[n - 4]); // acc_n2[n - 3]
        let pool = disjoint_pool(&all_wires, &[&acc_n2, &r_rev_hi[1..n - 3], &[r_reg[1], hi, r_reg[2], r_reg[3], sign]]);
        b.mcx_dirty(&[r_reg[1], hi, r_reg[2], r_reg[3], acc_n2[n - 3]], sign, &pool);
        b.x(acc_n2[n - 3]);
        b.ttk_gt(&[r_reg[1], hi, r_reg[2], r_reg[3], acc_n2[n - 3], acc_n2[n - 4]], &acc_n2[0..n - 4], &r_rev_hi[1..n - 3], sign, &pool);
        b.x(acc_n2[n - 3]);
        negate_mod_0clean_top1(&mut b, &[r_reg[1], hi, r_reg[2], r_reg[3], sign], &acc_n2, &r_rev_hi[0..n - 3], &all_wires);
        for j in 0..(n - 4) {
            mcswap(&mut b, &[r_reg[1], hi, r_reg[2], r_reg[3]], acc_n2[j], l_rev_hi[j], &all_wires);
        }
        mcswap(&mut b, &[r_reg[1], hi, r_reg[2], r_reg[3]], c_base[n - 4], l_rev_hi[n - 4], &all_wires);
        b.x(r_reg[2]);
        b.x(r_reg[1]);
    }
    // Case B2 (m_fin == 2, !r_reg[1] && hi && r_reg[2]):
    {
        b.x(r_reg[1]);
        let mut acc_n1: Vec<u16> = c_base.clone();
        acc_n1.push(l_lo[1]);        // acc_n1[n - 3]
        acc_n1.push(l_rev_hi[n - 3]); // acc_n1[n - 2]
        let pool = disjoint_pool(&all_wires, &[&acc_n1, &r_rev_hi[1..n - 2], &[r_reg[1], hi, r_reg[2], sign]]);
        b.mcx_dirty(&[r_reg[1], hi, r_reg[2], acc_n1[n - 2]], sign, &pool);
        b.x(acc_n1[n - 2]);
        b.ttk_gt(&[r_reg[1], hi, r_reg[2], acc_n1[n - 2], acc_n1[n - 3]], &acc_n1[0..n - 3], &r_rev_hi[1..n - 2], sign, &pool);
        b.x(acc_n1[n - 2]);
        negate_mod_0clean_top1(&mut b, &[r_reg[1], hi, r_reg[2], sign], &acc_n1, &r_rev_hi[0..n - 2], &all_wires);
        for j in 0..(n - 3) {
            mcswap(&mut b, &[r_reg[1], hi, r_reg[2]], acc_n1[j], l_rev_hi[j], &all_wires);
        }
        mcswap(&mut b, &[r_reg[1], hi, r_reg[2]], l_lo[1], l_rev_hi[n - 3], &all_wires);
        {
            let p_l1 = disjoint_pool(&all_wires, &[&[r_reg[1], hi, r_reg[2], l_lo[1]]]);
            b.mcx_dirty(&[r_reg[1], hi, r_reg[2]], l_lo[1], &p_l1);
        }
        b.x(r_reg[1]);
    }
    // Case B1 (m_fin == 1, r_reg[1] == 1): clears hi -> 0!
    {
        let mut acc_n: Vec<u16> = c_base.clone();
        acc_n.push(l_lo[0]);
        acc_n.push(hi);
        acc_n.push(l_rev_hi[n - 2]); // l_lo[1]
        let pool = disjoint_pool(&all_wires, &[&acc_n, &r_rev_hi[1..n - 1], &[r_reg[1], sign]]);
        b.ccx(r_reg[1], acc_n[n - 1], sign);
        b.x(acc_n[n - 1]);
        b.ttk_gt(&[r_reg[1], acc_n[n - 1], acc_n[n - 2]], &acc_n[0..n - 2], &r_rev_hi[1..n - 1], sign, &pool);
        b.x(acc_n[n - 1]);
        negate_mod_0clean_top1(&mut b, &[r_reg[1], sign], &acc_n, &r_rev_hi[0..n - 1], &all_wires);
        for j in 0..(n - 2) {
            b.cswap(r_reg[1], acc_n[j], l_rev_hi[j]);
        }
        b.cswap(r_reg[1], hi, l_rev_hi[n - 2]);
    }
    // Case B3b (m_fin >= 4, hi == 1 && !r_reg[2] && !r_reg[3]; hi is now 0 on ALL m_fin == 1!):
    {
        b.x(r_reg[2]);
        b.x(r_reg[3]);
        let pool = disjoint_pool(&all_wires, &[&c_base, &r_rev_hi[1..n - 3], &[hi, r_reg[2], r_reg[3], sign]]);
        b.mcx_dirty(&[hi, r_reg[2], r_reg[3], c_base[n - 4]], sign, &pool);
        b.x(c_base[n - 4]);
        b.ttk_gt(&[hi, r_reg[2], r_reg[3], c_base[n - 4]], &c_base[0..n - 4], &r_rev_hi[1..n - 3], sign, &pool);
        b.x(c_base[n - 4]);
        negate_mod_0clean(&mut b, &[hi, r_reg[2], r_reg[3], sign], &c_base, &r_rev_hi[0..n - 3], &all_wires);
        let mask_bit = r_reg[1];
        for j in 0..(n - 4) {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..n - 3], &[hi, r_reg[2], r_reg[3], mask_bit]]);
            b.mcx_dirty(&[hi, r_reg[2], r_reg[3]], mask_bit, &p_z);
            b.zero_test(&[hi, r_reg[2], r_reg[3]], &r_rev_hi[j + 1..n - 3], mask_bit, &p_z);
            mcswap(&mut b, &[hi, mask_bit], c_base[j], l_rev_hi[j], &all_wires);
            b.zero_test(&[hi, r_reg[2], r_reg[3]], &r_rev_hi[j + 1..n - 3], mask_bit, &p_z);
            b.mcx_dirty(&[hi, r_reg[2], r_reg[3]], mask_bit, &p_z);
        }
        b.x(r_reg[3]);
        b.x(r_reg[2]);
    }
    // Restore hi === r[n-1] on ALL inputs (`r_reg[1] == 1` ONLY on m_fin == 1, `0` on Regime A AND all m_fin >= 2!):
    b.cx(r_reg[1], hi);
    mark_stage("S3B_Hi_Part2", &mut b.rows, &mut prev_len);

    // ---- STAGE 3A_LO Part 2 + S3c_lo + S4A (n=127) + S5.1..S5.3b (Regime A, controlled on !hi!) ----
    let aux0_lo = r_127[n_lo]; // r_reg[128]
    let k_127 = &r_127[0..n_lo]; // r_reg[1..128]
    let r_127_w = &l_127[0..n_lo]; // l_lo[0..127]
    let y_lo_255: Vec<u16> = {
        let mut v = y_lo_254.clone();
        v.push(l_127[n_lo]); // y254 = l_lo[127]
        v
    };
    let mut r_w_a: Vec<u16> = l_127[0..n_lo].to_vec();
    r_w_a.push(hi); // r[127] == 0 on Regime A!
    let mut k_w_a: Vec<u16> = r_127[0..n_lo].to_vec();
    k_w_a.push(sign); // sign == 0 after S5.1!

    // Part 2a: S3b_lo part 2 .. S5.3a (up to setting aux0_lo = q_0!)
    {
        let mut sub = Builder::new();
        sub.spare = false;
        sub.opt627 = true;
        let toggle_rp_ge3 = |b: &mut Builder, tgt: u16| {
            b.x(tgt);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[..n_lo], &[tgt]]);
            b.zero_test(&[r_rev_lo[0]], &r_rev_lo[2..n_lo], tgt, &pool);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
        };
        let negate_lrev = |b: &mut Builder, en: u16| {
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo], &l_rev_lo, &[en]]);
            b.reverse(|b| add_leading_inner_624(b, &[en], &r_rev_lo[1..n_lo], &l_rev_lo[2..=n_lo], &pool, false));
            for &v in &l_rev_lo[..n_lo] { b.cx(en, v); }
            toggle_kfin_suffix(b, &[en], &r_rev_lo, 0, n_lo, &l_rev_lo[..n_lo], &pool);
            let pool_a = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo], &l_rev_lo, &[en]]);
            b.ttk_ctrl_add(&[en], &r_rev_lo[0..n_lo], &l_rev_lo[0..n_lo], Some(l_rev_lo[n_lo]), &pool_a);
            b.inc_dirty(&[en], &l_rev_lo, None, &pool_a);
        };
        let xor_gt_half = |b: &mut Builder, en: u16, tgt: u16| {
            let xor_k = |b: &mut Builder| {
                let a: Vec<_> = r_rev_lo[1..n_lo].iter().rev().copied().collect();
                let x: Vec<_> = l_rev_lo[2..=n_lo].iter().rev().copied().collect();
                let pool = disjoint_pool(&all_no_hi, &[&a, &x, &[tgt, en]]);
                first_bit_624(b, &a, &x, false, &[en], tgt, &pool);
            };
            b.cx(en, tgt);
            xor_k(b);
            let pool_sub = disjoint_pool(&all_no_hi, &[&r_rev_lo[1..n_lo], &l_rev_lo, &[en, tgt]]);
            let d_pad = pool_sub[0];
            let pool_s2 = &pool_sub[1..];
            let mut half_r_pad = Vec::with_capacity(n_lo);
            half_r_pad.extend_from_slice(&r_rev_lo[1..n_lo]);
            half_r_pad.push(d_pad);
            b.ttk_ctrl_sub(&[en], &half_r_pad, &l_rev_lo[0..n_lo], Some(l_rev_lo[n_lo]), pool_s2);
            b.inc_dirty(&[en, d_pad], &l_rev_lo[n_lo - 1..=n_lo], None, pool_s2);
            b.dec_dirty(&[en], &l_rev_lo, None, pool_s2);
            xor_k(b);
            b.inc_dirty(&[en], &l_rev_lo, None, pool_s2);
            b.dec_dirty(&[en, d_pad], &l_rev_lo[n_lo - 1..=n_lo], None, pool_s2);
            b.ttk_ctrl_add(&[en], &half_r_pad, &l_rev_lo[0..n_lo], Some(l_rev_lo[n_lo]), pool_s2);
        };

        {
            let en_ge3 = r_rev_lo[n_lo];
            toggle_rp_ge3(&mut sub, en_ge3);
            xor_gt_half(&mut sub, en_ge3, sign);
            toggle_rp_ge3(&mut sub, en_ge3);
            negate_lrev(&mut sub, sign);
        }
        // Compress l_127[m_lo] === 0 -> l_127[127] = y254
        {
            let flag = r_127[0];
            for i in 1..n_lo {
                if i == 1 {
                    sub.cx(r_127[1], flag);
                } else {
                    let pool_f = disjoint_pool(&all_no_hi, &[&r_127[1..=i], &[flag]]);
                    sub.zero_test(&[r_127[i]], &r_127[1..i], flag, &pool_f);
                }
                sub.cswap(flag, l_127[i], l_127[i + 1]);
            }
            let pool_end = disjoint_pool(&all_no_hi, &[&r_127[1..n_lo], &[flag]]);
            sub.x(flag);
            sub.zero_test(&[], &r_127[1..n_lo], flag, &pool_end);
        }
        let y254 = l_127[n_lo];
        joint_match_624(&mut sub, &all_no_hi, &r_127, &l_127, 1, 0, &[], &[], y254);
        sub.cx(y254, l_127[0]);

        // S3c_lo
        stage3c_lo_n127(&mut sub, &l_127[0..n_lo], &r_127, &y_lo_255, &all_no_hi);
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        mark_stage("S4A_S3c", &mut b.rows, &mut prev_len);

        // S4A: Walk #2 (n = 127, sign = Some(sign))
        let mut sub_w2 = Builder::new();
        sub_w2.spare = false;
        sub_w2.opt627 = true;
        {
            let loan = disjoint_pool(&all_no_hi, &[&l_127[0..n_lo], &r_127, &[sign]]);
            let cfg_w2 = crate::point_add::ymask::relay::Relay2n1Cfg {
                n: n_lo,
                l: l_127[0..n_lo].iter().map(|&q| q as i32).collect(),
                r: r_127.iter().map(|&q| q as i32).collect(),
                loan: loan.iter().map(|&q| q as i32).collect(),
                sign: Some(sign as i32),
                back: true,
                all_gcd: true,
                no_prelude: true,
            };
            crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_w2, &[], |kind, a, bc, t| match kind {
                0 => sub_w2.x(t), 1 => sub_w2.cx(bc, t), 2 => sub_w2.ccx(a, bc, t), _ => unreachable!(),
            }).unwrap();
            sub_w2.x(aux0_lo);
        }
        emit_controlled(&mut b, hi, d0_ctrl, &sub_w2.rows);
        mark_stage("S4A_Walk2", &mut b.rows, &mut prev_len);

        let mut sub = Builder::new();
        sub.spare = false;
        sub.opt627 = true;

        // S5.1: norm k_pos -> k, uncompute sign -> 0!
        let toggle_2x_eq_127 = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[r_127_w, reg, &[tgt], en]);
            for i in 0..n_lo - 1 { b.cx(r_127_w[i + 1], reg[i]); }
            let mut z = Vec::with_capacity(n_lo + 1);
            z.push(r_127_w[0]);
            z.extend_from_slice(reg);
            b.zero_test(en, &z, tgt, &pool);
            for i in 0..n_lo - 1 { b.cx(r_127_w[i + 1], reg[i]); }
        };
        let toggle_2x_gt_127 = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[r_127_w, reg, &[tgt], en]);
            let mut cc = Vec::with_capacity(en.len() + 1);
            cc.extend_from_slice(en);
            cc.push(reg[n_lo - 1]);
            b.mcx_dirty(&cc, tgt, &pool);
            b.x(reg[n_lo - 1]);
            b.ttk_gt(&cc, &reg[0..n_lo - 1], &r_127_w[1..n_lo], tgt, &pool);
            b.x(reg[n_lo - 1]);
        };
        {
            let pool = disjoint_pool(&all_no_hi, &[r_127_w, k_127, &[aux0_lo, sign]]);
            sub.cx(sign, aux0_lo);
            sub.zero_test(&[sign], k_127, aux0_lo, &pool);
            toggle_2x_eq_127(&mut sub, &[sign], k_127, aux0_lo);
            for &q in k_127 { sub.cx(aux0_lo, q); }
            sub.ttk_ctrl_add(&[aux0_lo], r_127_w, k_127, None, &pool);
            sub.inc_dirty(&[aux0_lo], k_127, None, &pool);
            toggle_2x_eq_127(&mut sub, &[sign], k_127, aux0_lo);
            sub.zero_test(&[sign], k_127, aux0_lo, &pool);
            sub.cx(sign, aux0_lo);
            toggle_2x_gt_127(&mut sub, &[], k_127, sign);
            sub.zero_test(&[], k_127, sign, &pool);
        }
        // S5.2: three_step_swap_mod_r_1clean on (r_w_a, k_w_a, y_lo_255, aux0_lo)
        // Note: r_w_a[127] == hi (=== 0 when !hi)! Pass a 127-bit + clean-zero? Wait: r_w_a[127] is `hi`, NEVER modified by three_step_swap?
        // Careful: `dec_dirty(&[], r_w_a)` inside `three_step_swap_mod_r_1clean` DOES touch `r_w_a[127]`, so we MUST NOT pass `hi` inside `emit_controlled(!hi)`!
        // Instead, use `r_127_w` (127 wires) + `k_w_a[127] = sign`? Wait: `three_step_swap_mod_r_1clean` takes `r` len 128!
        // Since `r_w_a[127] === 0` on Regime A AND `k_w_a[127] === 0` (`sign`), emit S5.2 AFTER leaving emit_controlled? NO, on Regime B `r_127_w` is `l_lo[0..127]`!
        // Clean fix: we ALREADY have `r_127_w` (127b) + `sign` (0!) -> wait: `k_w_a[127]` is `sign`, so we need 1 zero wire for `r[127]`!
        // Wait: on Regime A `k_w_a[127]` is `0`, `r_w_a[127]` is `0` -> `r < 2^127` so `k_127 < r < 2^127`!
        // `three_step_swap_mod_r_1clean` works on ANY `n` (`n = 127`, `k_127`, `r_127_w`, `y_lo_255`, `aux0_lo`)!!
        three_step_swap_mod_r_1clean(&mut sub, r_127_w, k_127, &y_lo_255, aux0_lo, &all_no_hi);

        // S5.3a part 1: compute aux0_lo = [r' >= 3] & q_0!
        {
            let pool_s = disjoint_pool(&all_no_hi, &[k_127, &[sign]]);
            sub.x(sign);
            sub.zero_test(&[], k_127, sign, &pool_s);
            toggle_2x_eq_127(&mut sub, &[], k_127, sign);
            toggle_2x_gt_127(&mut sub, &[sign], k_127, aux0_lo);
        }
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        // Repay Z(!hi & aux0_lo, m_s1) via cz_via_dirty (hi is currently flipped to !hi!):
        if !omit_ms1_mutant {
            b.cz_via_dirty(hi, aux0_lo, m_s1, d0_ctrl);
        }
        // S5.3a part 2 + S5.3b (still with hi flipped to !hi!):
        let mut sub2 = Builder::new();
        sub2.spare = false;
        sub2.opt627 = true;
        {
            let pool_s = disjoint_pool(&all_no_hi, &[k_127, &[sign]]);
            let pool_neg = disjoint_pool(&all_no_hi, &[r_127_w, k_127, &[aux0_lo]]);
            for &q in k_127 { sub2.cx(aux0_lo, q); }
            sub2.ttk_ctrl_add(&[aux0_lo], r_127_w, k_127, None, &pool_neg);
            sub2.inc_dirty(&[aux0_lo], k_127, None, &pool_neg);
            toggle_2x_eq_127(&mut sub2, &[], k_127, sign);
            sub2.zero_test(&[], k_127, sign, &pool_s);
            sub2.x(sign);
        }
        {
            toggle_2x_eq_127(&mut sub2, &[], k_127, aux0_lo);
            let pool_k = disjoint_pool(&all_no_hi, &[k_127, &[sign]]);
            sub2.zero_test(&[], k_127, sign, &pool_k);
            let toggle_rp2_q0_0 = |b: &mut Builder| {
                let pool_r = disjoint_pool(&all_no_hi, &[r_127_w, &y_lo_255[..n_lo - 1], &[sign, aux0_lo]]);
                let pass = |b: &mut Builder| {
                    for t in 1..n_lo { b.mcx_dirty(&[sign, r_127_w[t], y_lo_255[t - 1]], aux0_lo, &pool_r); }
                };
                pass(b);
                b.dec_dirty(&[], r_127_w, None, &pool_r);
                pass(b);
                b.inc_dirty(&[], r_127_w, None, &pool_r);
            };
            toggle_rp2_q0_0(&mut sub2);
            for i in 0..n_lo - 1 {
                let pool_m = disjoint_pool(&all_no_hi, &[&[sign, aux0_lo, r_127_w[i + 1], k_127[i]]]);
                sub2.mcx_dirty(&[sign, aux0_lo, r_127_w[i + 1]], k_127[i], &pool_m);
            }
            toggle_rp2_q0_0(&mut sub2);
            sub2.zero_test(&[], k_127, sign, &pool_k);
            sub2.x(aux0_lo);
            toggle_2x_eq_127(&mut sub2, &[aux0_lo], k_127, sign);
            sub2.x(aux0_lo);
        }
        emit_controlled(&mut b, hi, d0_ctrl, &sub2.rows);
        b.x(hi);
    }
    mark_stage("S4A_S5_Lo_PreHmr", &mut b.rows, &mut prev_len);

    // ---- SYNCHRONIZED 2-BATCH UNCONDITIONAL `Hmr(m_gu[0..n-2])` ----
    // Regime A (hi == 0): `(g * u_pos)[0..n-2]` in `r_reg[1..n-1]`, `r_reg[n-1] === 0`, `sign === 0`.
    // Regime B (hi == 1): `u_pos[0..n-3]` in `c_base[0..n-3]`; `u_pos[n-3]` in `l_lo[0]` (m_fin==1) or `0` (m_fin>=2).
    // Batch 1 (j = 1..65 -> r_reg[2..66], 64 wires, disjoint from r_reg[1] and hi!):
    for k in 0..64 {
        b.cswap(hi, c_base[1 + k], r_reg[2 + k]);
    }
    for k in 0..64 {
        b.hmr(r_reg[2 + k], m_gu[1 + k]);
    }
    for k in 0..64 {
        b.cswap(hi, c_base[1 + k], r_reg[2 + k]);
    }
    // Now c_base[1..65] === 0^64 on ALL of Regime B! Move u_pos[n-3] (m_fin == 1 ONLY) into c_base[1] and restore l_lo[0] = 1:
    mcswap(&mut b, &[hi, r_reg[1]], l_lo[0], c_base[1], &all_wires);
    b.ccx(hi, r_reg[1], l_lo[0]);
    // Batch 2 (j = 0, 65..cb_len, cb_len -> r_reg[1], r_reg[66..cb_len+1], r_reg[n-2]):
    b.cswap(hi, c_base[0], r_reg[1]);
    for j in 65..cb_len {
        b.cswap(hi, c_base[j], r_reg[1 + j]);
    }
    b.cswap(hi, c_base[1], r_reg[n - 2]);
    b.hmr(r_reg[1], m_gu[0]);
    for j in 65..cb_len {
        b.hmr(r_reg[1 + j], m_gu[j]);
    }
    b.hmr(r_reg[n - 2], m_gu[n - 3]);
    b.cswap(hi, c_base[1], r_reg[n - 2]);
    for j in 65..cb_len {
        b.cswap(hi, c_base[j], r_reg[1 + j]);
    }
    b.cswap(hi, c_base[0], r_reg[1]);
    mark_stage("S5_SyncHmr", &mut b.rows, &mut prev_len);

    // Target unified wire partition right before S6a:
    //   r_w_join = l_lo[0..n]
    //   y_join   = y_orig_252[0..252] ++ [l_top, r_reg[n], sign, r_reg[0]]
    //   k_w_join = r_reg[1..n] ++ [hi]
    let r_w_join: Vec<u16> = l_lo[0..n].to_vec();
    let mut y_join: Vec<u16> = y_orig_252.clone();
    y_join.push(l_top);
    y_join.push(r_reg[n]);
    y_join.push(sign);
    y_join.push(r_reg[0]);
    let mut k_w_join: Vec<u16> = r_reg[1..n].to_vec();
    k_w_join.push(hi);

    // ---- STAGE 5_LO Post-Hmr (Regime A, controlled on !hi): S5.3d..f + align to (r_w_join, y_join, k_w_join)! ----
    {
        let mut sub = Builder::new();
        sub.spare = false;
        sub.opt627 = true;
        let mut y_a = y_lo_255.clone();
        let mut k_127_mut: Vec<u16> = k_127.to_vec();
        let [s_mut, yp1, yp2, yp3] = divide_reduced_622_r16(&mut sub, r_127_w, &mut y_a, &mut k_127_mut);
        y_a.push(yp1);
        y_a.push(yp2);
        y_a.push(yp3);
        {
            let pool_s = disjoint_pool(&all_no_hi, &[&k_127_mut, &[s_mut]]);
            sub.zero_test(&[], &k_127_mut, s_mut, &pool_s);
            sub.x(s_mut);
            let pool_y = disjoint_pool(&all_no_hi, &[&y_a, &[s_mut]]);
            sub.rot_left(&[s_mut], &y_a, 1, &pool_y);
            sub.ccx(s_mut, aux0_lo, y_a[0]);
            sub.ccx(s_mut, y_a[0], aux0_lo);
            sub.x(s_mut);
            sub.zero_test(&[], &k_127_mut, s_mut, &pool_s);
        }
        y_a.push(s_mut);
        y_a.push(aux0_lo);
        assert_eq!(y_a.len(), 256);
        pack_reduced_0clean(&mut sub, r_127_w, &mut y_a, &mut k_127_mut);
        let mut cur_all = Vec::with_capacity(256 + n);
        cur_all.extend_from_slice(&y_a);
        cur_all.extend_from_slice(&k_127_mut);
        cur_all.push(sign);
        let mut tgt_all = Vec::with_capacity(256 + n);
        tgt_all.extend_from_slice(&y_join);
        tgt_all.extend_from_slice(&r_reg[1..n]);
        tgt_all.push(l_lo[n - 1]);
        emit_perm_swaps(&mut sub, &cur_all, &tgt_all);

        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        b.x(hi);
    }
    mark_stage("S5_Lo_PackAlign", &mut b.rows, &mut prev_len);

    // ---- STAGE 4B + 5_HI (Regime B, controlled on hi): Walk #2 (n-bit) + S5.1 norm -> clear hi -> pack_zk_hi_top1! ----
    {
        let mut sub = Builder::new();
        sub.spare = false;
        sub.opt627 = true;
        {
            let loan = disjoint_pool(&all_no_hi, &[&l_lo, &r_reg, &[sign, c_base[0], c_base[1]]]);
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
            crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_w2, &[c_base[0] as i32, c_base[1] as i32], |kind, a, bc, t| match kind {
                0 => sub.x(t), 1 => sub.cx(bc, t), 2 => sub.ccx(a, bc, t), _ => unreachable!(),
            }).unwrap();
            sub.x(r_reg[n]);
        }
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
    // Clear hi -> 0 on BOTH regimes (`l_lo[n-1] == r[n-1] == hi` on BOTH regimes!)
    b.cx(l_lo[n - 1], hi);
    // Pack Z_k = Q_r * r + k on Regime B (`l_lo[n-1] == 1`) into y_b, clearing r_reg[0..n] -> 0^n!
    {
        let mut y_b: Vec<u16> = y_orig_252.clone();
        y_b.push(l_top);
        y_b.push(r_reg[n]);
        y_b.push(sign);
        y_b.push(hi);
        pack_zk_hi_top1(&mut b, l_lo[n - 1], &l_lo[0..n - 1], &y_b, &r_reg[0..n], &all_wires);
        // Align y_b[255] (= hi) with y_join[255] (= r_reg[0]) on Regime B:
        b.cswap(l_lo[n - 1], hi, r_reg[0]);
    }
    mark_stage("S4B_S5_Hi_Pack", &mut b.rows, &mut prev_len);

    // ---- UNIFIED REJOIN: `r_w = r_w_join`, `y = y_join` (= Z_k[256]), `k_w = k_w_join` (= 0^n)! ----
    let r_w = r_w_join;
    let mut y = y_join;
    let mut k_w = k_w_join;

    // ---- STAGE 6a: Compute R_r = (-P * Z_k) mod r into k_w (0 extra clean wires!) ----
    horner_0clean(&mut b, &k_w, &y, &r_w, &prime, &all_wires);
    mark_stage("S6a_Rr_0clean", &mut b.rows, &mut prev_len);

    // ---- STAGE 6b: Hmr(y[0..4]) -> 4 clean wires (`sign_s6, aux_s6, cache_s6, hi_s6`), Walk #3, dual phase repay, Walk #4, repair_quad_622! ----
    {
        let sign_s6 = y[0];
        let aux_s6 = y[1];
        let cache_s6 = y[2];
        let hi_s6 = y[3];
        b.hmr(sign_s6, m_ov);
        b.hmr(aux_s6, m_s6b_sp);
        b.hmr(cache_s6, m_s6b_sp2);
        b.hmr(hi_s6, m_s6b_sp3);
        b.cx(r_w[n - 1], hi_s6); // hi_s6 = r[n-1] preserved across Walk #3 and Walk #4!

        let mut r3 = Vec::with_capacity(n + 1);
        r3.extend_from_slice(&k_w);
        r3.push(aux_s6);
        let loan = disjoint_pool(&all_wires, &[&r_w, &r3, &[sign_s6, cache_s6, hi_s6]]);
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
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_fwd, &[cache_s6 as i32], |kind, a, b_ctl, t| match kind {
            0 => b.x(t),
            1 => b.cx(b_ctl, t),
            2 => b.ccx(a, b_ctl, t),
            _ => unreachable!(),
        })
        .expect("S6b_Walk3 emit_2n1_canonical");
        mark_stage("S6b_Walk3", &mut b.rows, &mut prev_len);

        if !omit_ms1_mutant {
            b.z_cond(sign_s6, m_s1);
        }
        // Regime A (hi_s6 == 0): repay (-1)^{<g * u_pos, m_gu[0..n-2]>} via diagonal phase_product_624!
        {
            let tmp_g = pass[0];
            let all_ph = all_wires_without(&all_wires, &[hi_s6, tmp_g]);
            let mut sub_ph = Builder::new();
            sub_ph.spare = false;
            sub_ph.opt627 = false;
            phase_product_624(&mut sub_ph, &r_w, &r3, &m_gu, &all_ph, cache_s6);
            b.x(hi_s6);
            emit_phase_gated(&mut b, hi_s6, tmp_g, &sub_ph.rows, m_gu[n - 2], m_gu[n - 1] + 1);
            b.x(hi_s6);
        }
        // Regime B (hi_s6 == 1): repay (-1)^{<u_pos_meas[0..n-2], m_gu[0..n-2]>} directly from r_w[n - 1 - j]!
        // Note: u_pos[n-2] (m=1), u_pos[n-3] (m=2), u_pos[n-4] (m=3) were reversibly uncomputed -> skip them!
        {
            let tmp_b = pass[0];
            for j in 0..(n - 2) {
                let hi_end = if j == n - 3 { 1 } else if j == n - 4 { 2 } else { n - 1 - j };
                let p_z = disjoint_pool(&all_wires, &[&r3[1..=hi_end], &[hi_s6, cache_s6, r_w[n - 1 - j], tmp_b]]);
                b.cx(hi_s6, cache_s6);
                b.zero_test(&[hi_s6], &r3[1..=hi_end], cache_s6, &p_z);
                b.cz_via_dirty(cache_s6, r_w[n - 1 - j], m_gu[j], tmp_b);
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
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_back, &[cache_s6 as i32], |kind, a, b_ctl, t| match kind {
            0 => b.x(t),
            1 => b.cx(b_ctl, t),
            2 => b.ccx(a, b_ctl, t),
            _ => unreachable!(),
        })
        .expect("S6b_Walk4 emit_2n1_canonical");
        b.cx(r_w[n - 1], hi_s6); // uncompute hi_s6 -> 0 clean!
        mark_stage("S6b_Walk4", &mut b.rows, &mut prev_len);

        // Recover y[0..min(t, 4)] directly from k_w[0..min(t, 4)] (since -P === 977 === 1 mod 16!)
        let pool_rec = disjoint_pool(&all_wires, &[&k_w[..4], &r_w[..4], &y[..4]]);
        b.x(r_w[0]);
        b.ccx(r_w[0], k_w[0], y[0]);
        b.x(r_w[1]);
        b.mcx_dirty(&[r_w[0], r_w[1], k_w[1]], y[1], &pool_rec);
        b.x(r_w[2]);
        b.mcx_dirty(&[r_w[0], r_w[1], r_w[2], k_w[2]], y[2], &pool_rec);
        b.x(r_w[3]);
        b.mcx_dirty(&[r_w[0], r_w[1], r_w[2], r_w[3], k_w[3]], y[3], &pool_rec);
        b.x(r_w[3]);
        b.x(r_w[2]);
        b.x(r_w[1]);
        b.x(r_w[0]);

        // Subtract (-P * y_partial) -> rescale -2^256 / 2^t -> odd-slice ping-pong recover y[min(t,4)..4] & zero k_w!
        b.reverse(|b| horner_0clean(b, &k_w, &y, &r_w, &prime, &all_wires));
        for _ in 0..256 {
            double_mod_0clean(&mut b, &[], &k_w, &r_w, None, &all_wires);
        }
        negate_mod_0clean(&mut b, &[], &k_w, &r_w, &all_wires);
        adjust_even_0clean(&mut b, &r_w, &k_w, None, true, &all_wires);
        repair_quad_odd_slices_0clean(&mut b, &k_w, &r_w, &y, &all_wires);

        // Restore k_w = R_r from k_w === 0, repay all 4 phase bits, clear all n+3 private classical bits!
        horner_0clean(&mut b, &k_w, &y, &r_w, &prime, &all_wires);
        if !omit_s6b_phase_mutant {
            b.z_cond(y[0], m_ov);
        }
        b.z_cond(y[1], m_s6b_sp);
        b.z_cond(y[2], m_s6b_sp2);
        b.z_cond(y[3], m_s6b_sp3);
        b.rows.push([4, m_s1, NONE, NONE]);
        for j in 0..(n - 2) {
            b.rows.push([4, m_gu[j], NONE, NONE]);
        }
        b.rows.push([4, m_s6b_sp3, NONE, NONE]);
        b.rows.push([4, m_ov, NONE, NONE]);
        b.rows.push([4, m_s6b_sp, NONE, NONE]);
        b.rows.push([4, m_s6b_sp2, NONE, NONE]);
        mark_stage("S6b_restore_0123", &mut b.rows, &mut prev_len);
    }

    // ---- STAGE 7: 0-clean fused 3-step swap -> 0-clean P2 long-div -> Restore physical lanes (0..622) ----
    {
        three_step_swap_s7a_0clean(&mut b, &r_w, &k_w, &y, &all_wires);
        mark_stage("S7a_Swap_0clean", &mut b.rows, &mut prev_len);

        p2_long_div_0clean(&mut b, &r_w, &mut y, &mut k_w, &prime, &all_wires);
        mark_stage("S7b_P2_0clean", &mut b.rows, &mut prev_len);

        let mut cur_phys = Vec::with_capacity(b_bits + 2 * n);
        cur_phys.extend_from_slice(&r_w);
        cur_phys.extend_from_slice(&y);
        cur_phys.extend_from_slice(&k_w);

        let mut tgt_phys = Vec::with_capacity(b_bits + 2 * n);
        tgt_phys.extend_from_slice(r);
        tgt_phys.extend_from_slice(y_in);
        tgt_phys.extend_from_slice(clean);

        emit_perm_swaps(&mut b, &cur_phys, &tgt_phys);
        mark_stage("S7c_PermRestore", &mut b.rows, &mut prev_len);
    }
    (b, sc)
}

#[cfg(test)]
mod tests_622 {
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

    fn inv_mod_p(x: U256) -> U256 {
        let p = p_secp();
        let exp = p - U256::from(2u64);
        let mut base = x % p;
        let mut res = U256::from(1u64);
        for i in 0..256 {
            if exp.bit(i) {
                res = mul_mod_p(res, base);
            }
            base = mul_mod_p(base, base);
        }
        res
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

    fn canonical_622_wires() -> (Vec<u16>, Vec<u16>, Vec<u16>, Vec<u16>) {
        // r = 0..128, clean = 128..256 (128!), y = 256..512, pass = 512..622 (110!) -> total 622, max_q = 621!
        let r: Vec<u16> = (0..128).collect();
        let clean: Vec<u16> = (128..256).collect();
        let y: Vec<u16> = (256..512).collect();
        let pass: Vec<u16> = (512..622).collect();
        (r, y, clean, pass)
    }

    fn run_div_622_batch(rows: &[Row], seed: &[u8]) -> (usize, usize, usize, usize, usize) {
        let (r_w, y_w, clean_w, pass_w) = canonical_622_wires();
        let p = p_secp();
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();

        let mut sim = Simulator::new(622, 65_535, &mut xof_sim);
        let mut st = SimExecState::new();

        let mut exp_r = [U256::ZERO; 64];
        let mut exp_out = [U256::ZERO; 64];
        let mut init_pass = [0u64; 110];
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let mut buf = [0u8; 48];
            let (rv, yv) = loop {
                xof.read(&mut buf);
                let mut rv = U256::from_le_slice(&buf[0..16]);
                // Force diverse Regime A & Regime B corners (m_fin = 1, 2 [g=2,3], 3 [g=3,4,5,7], 4, >=5, r'=1,2) in batch 0
                let mut yv = U256::from_le_slice(&buf[16..48]);
                if seed.ends_with(b"-clean-v1") && lane < 24 {
                    let b127 = U256::from(1u64) << 127usize;
                    let b126 = U256::from(1u64) << 126usize;
                    let b125 = U256::from(1u64) << 125usize;
                    match lane {
                        0 => rv = U256::from(16u64),
                        1 => rv = U256::from(17u64),
                        2 => rv = U256::from(18u64),
                        3 => rv = U256::from(20u64),
                        4 => rv = U256::from(24u64),
                        5 => rv = U256::from(32u64),
                        6 => rv = (rv & !U256::from(1u64)) | U256::from(2u64),
                        7 => rv = (rv & !U256::from(3u64)) | U256::from(4u64),
                        8 => rv = (rv & !U256::from(7u64)) | U256::from(8u64),
                        9 => rv = (rv & !U256::from(255u64)) | U256::from(256u64),
                        10 => rv = b127 - U256::from(1u64), // Regime A max
                        11 => rv = b127 + U256::from(1u64), // Regime B m_fin=1 odd
                        12 => rv = b127 + U256::from(2u64), // Regime B m_fin=1 even
                        13 => rv = (U256::from(1u64) << 128usize) - U256::from(1u64), // Regime B max
                        14 => { // Regime B m_fin=2, g=2
                            rv = U256::from(2u64) * (b126 + U256::from(17u64));
                            yv = (yv / U256::from(2u64)) * U256::from(2u64);
                        }
                        15 => { // Regime B m_fin=2, g=3
                            rv = U256::from(3u64) * (b126 + U256::from(19u64));
                            yv = (yv / U256::from(3u64)) * U256::from(3u64);
                        }
                        16 => { // Regime B m_fin=3, g=3 (r' < 2^126!)
                            rv = U256::from(3u64) * (b126 - U256::from(5u64));
                            yv = (yv / U256::from(3u64)) * U256::from(3u64);
                        }
                        17 => { // Regime B m_fin=3, g=5
                            rv = U256::from(5u64) * (b125 + U256::from(23u64));
                            yv = (yv / U256::from(5u64)) * U256::from(5u64);
                        }
                        18 => { // Regime B m_fin=4, g=9
                            rv = U256::from(9u64) * ((U256::from(1u64) << 124usize) + U256::from(29u64));
                            yv = (yv / U256::from(9u64)) * U256::from(9u64);
                        }
                        19 => { // Regime B m_fin=6, g=37
                            rv = U256::from(37u64) * ((U256::from(1u64) << 122usize) + U256::from(31u64));
                            yv = (yv / U256::from(37u64)) * U256::from(37u64);
                        }
                        20 => { // Regime B r'=1 (R_r = 0, Y < 2^255!)
                            rv = b127 + U256::from(12345u64);
                            yv = ((yv >> 1usize) / rv) * rv;
                        }
                        21 => { // Regime B r'=2 (R_r = r/2)
                            rv = b127 + U256::from(12346u64);
                            yv = ((yv >> 1usize) / rv) * rv + (rv >> 1usize);
                        }
                        22 => { // Regime B Q_r >= 2^128 (Y >= 2^255!)
                            rv = b127 + U256::from(777u64);
                            yv = (p - U256::from(3u64) * rv) - (yv % U256::from(100000u64));
                        }
                        23 => { // Regime B m_fin=1 even t=16
                            rv = b127 + (U256::from(1u64) << 16usize);
                        }
                        _ => {}
                    }
                }
                if rv >= U256::from(16u64) && yv < p - U256::from(3u64) * rv {
                    // Check exact domain
                    let c_secp = U256::from(0x1_0000_03d1u64);
                    if yv >= (rv * c_secp) {
                        if (yv % rv).is_zero() && yv.bit(255) {
                            continue;
                        }
                        break (rv, yv);
                    }
                }
            };
            let out = mul_mod_p(yv, inv_mod_p(rv));
            exp_r[lane] = rv;
            exp_out[lane] = out;
            for j in 0..128 {
                if rv.bit(j) {
                    sim.qubits[r_w[j] as usize] |= mask;
                }
            }
            for j in 0..256 {
                if yv.bit(j) {
                    sim.qubits[y_w[j] as usize] |= mask;
                }
            }
        }
        // Seed random dirty values on all 110 passengers
        for (i, &pw) in pass_w.iter().enumerate() {
            let mut b8 = [0u8; 8];
            xof.read(&mut b8);
            let m = u64::from_le_bytes(b8);
            init_pass[i] = m;
            sim.qubits[pw as usize] = m;
        }

        let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            op_buf.clear();
            for &r in chunk {
                op_buf.push(row_to_op(r));
            }
            sim.apply_chunk(&mut st, op_buf.iter());
        }

        let mut val_bad = 0usize;
        let mut r_bad = 0usize;
        for lane in 0..64usize {
            let mut got_r = U256::ZERO;
            let mut got_y = U256::ZERO;
            for j in 0..128 {
                if (sim.qubits[r_w[j] as usize] >> lane) & 1 != 0 {
                    got_r.set_bit(j, true);
                }
            }
            for j in 0..256 {
                if (sim.qubits[y_w[j] as usize] >> lane) & 1 != 0 {
                    got_y.set_bit(j, true);
                }
            }
            if got_y != exp_out[lane] {
                if seed.ends_with(b"-clean-v1") && val_bad < 25 {
                    let rv = exp_r[lane];
                    let hi_b = rv.bit(127);
                    eprintln!("  [FAIL] lane={lane:2} hi={hi_b} r={rv:#x} r_ok={} ph={}", got_r == rv, (sim.phase >> lane) & 1);
                }
                val_bad += 1;
            }
            if got_r != exp_r[lane] {
                r_bad += 1;
            }
        }
        let anc_dirty = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
        let pass_dirty = pass_w
            .iter()
            .enumerate()
            .filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i])
            .count();
        let ph_err = sim.phase.count_ones() as usize;
        (val_bad, r_bad, anc_dirty, pass_dirty, ph_err)
    }

    #[test]
    fn test_div_622_unit_prims() {
        let (r_w, y_w, clean_w, pass_w) = canonical_622_wires();
        let all: Vec<u16> = (0..622).collect();
        let p = p_secp();
        let prime = PrimeSpec::secp256k1();

        let run_sim = |rows: &[Row], seed: &[u8], init: &dyn Fn(&mut [u64], usize, U256, U256)| -> (Vec<u64>, Vec<(U256, U256)>) {
            let mut h = Shake256::default();
            h.update(seed);
            let mut xof = h.finalize_xof();
            let mut hs = Shake256::default();
            hs.update(seed);
            hs.update(b"-s");
            let mut xof_sim = hs.finalize_xof();
            let mut sim = Simulator::new(622, 65_535, &mut xof_sim);
            let mut st = SimExecState::new();
            let mut cases = Vec::with_capacity(64);
            for lane in 0..64 {
                let mut buf = [0u8; 48];
                let (rv, yv) = loop {
                    xof.read(&mut buf);
                    let mut rv = U256::from_le_slice(&buf[0..16]);
                    if lane < 6 {
                        rv = U256::from([16u64, 17, 18, 20, 24, 32][lane]);
                    }
                    let yv = U256::from_le_slice(&buf[16..48]);
                    if rv >= U256::from(16u64) && yv < p && yv >= rv * U256::from(0x1_0000_03d1u64) {
                        if (yv % rv).is_zero() && yv.bit(255) { continue; }
                        break (rv, yv);
                    }
                };
                init(&mut sim.qubits, lane, rv, yv);
                cases.push((rv, yv));
            }
            for &pw in &pass_w {
                let mut b8 = [0u8; 8];
                xof.read(&mut b8);
                sim.qubits[pw as usize] = u64::from_le_bytes(b8);
            }
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            (sim.qubits, cases)
        };
        let read_u256 = |qs: &[u64], ws: &[u16], lane: usize| -> U256 {
            let mut v = U256::ZERO;
            for (j, &q) in ws.iter().enumerate() {
                if (qs[q as usize] >> lane) & 1 != 0 { v.set_bit(j, true); }
            }
            v
        };

        // Test 1: S1 divide_reduced_622_r16
        {
            let mut b = Builder::new();
            b.opt627 = true;
            let mut y = y_w.clone();
            let mut hi = clean_w.clone();
            let free4 = divide_reduced_622_r16(&mut b, &r_w, &mut y, &mut hi);
            let (qs, cases) = run_sim(&b.rows, b"u1-s1", &|qs, lane, rv, yv| {
                let m = 1u64 << lane;
                for j in 0..128 { if rv.bit(j) { qs[r_w[j] as usize] |= m; } }
                for j in 0..256 { if yv.bit(j) { qs[y_w[j] as usize] |= m; } }
            });
            let mut bad = 0;
            for (lane, &(rv, yv)) in cases.iter().enumerate() {
                let q = read_u256(&qs, &y, lane);
                let rem = read_u256(&qs, &hi, lane);
                if q != yv / rv || rem != yv % rv { bad += 1; }
            }
            let f_dirty = free4.iter().filter(|&&w| qs[w as usize] != 0).count();
            eprintln!("[U1] divide_reduced_622_r16: bad={bad}/64 free4_dirty={f_dirty}");
        }

        // Test 2: pack_reduced_0clean + divide_reduced_0clean roundtrip
        {
            let mut b = Builder::new();
            b.opt627 = true;
            let mut y = y_w.clone();
            let mut hi = clean_w.clone();
            divide_reduced_0clean(&mut b, &r_w, &mut y, &mut hi);
            let y_mid = y.clone();
            let hi_mid = hi.clone();
            let (qs, cases) = run_sim(&b.rows, b"u2-div0", &|qs, lane, rv, yv| {
                let m = 1u64 << lane;
                for j in 0..128 { if rv.bit(j) { qs[r_w[j] as usize] |= m; } }
                for j in 0..256 { if yv.bit(j) { qs[y_w[j] as usize] |= m; } }
            });
            let mut bad = 0;
            for (lane, &(rv, yv)) in cases.iter().enumerate() {
                if read_u256(&qs, &y_mid, lane) != yv / rv || read_u256(&qs, &hi_mid, lane) != yv % rv { bad += 1; }
            }
            pack_reduced_0clean(&mut b, &r_w, &mut y, &mut hi);
            let (qs2, cases2) = run_sim(&b.rows, b"u2-div0", &|qs, lane, rv, yv| {
                let m = 1u64 << lane;
                for j in 0..128 { if rv.bit(j) { qs[r_w[j] as usize] |= m; } }
                for j in 0..256 { if yv.bit(j) { qs[y_w[j] as usize] |= m; } }
            });
            let mut bad2 = 0;
            for (lane, &(_, yv)) in cases2.iter().enumerate() {
                if read_u256(&qs2, &y, lane) != yv || read_u256(&qs2, &hi, lane) != U256::ZERO { bad2 += 1; }
            }
            eprintln!("[U2] divide_0clean={bad}/64 pack_0clean_rt={bad2}/64");
        }

        // Test 3: horner_0clean
        {
            let mut b = Builder::new();
            b.opt627 = true;
            horner_0clean(&mut b, &clean_w, &y_w, &r_w, &prime, &all);
            let (qs, cases) = run_sim(&b.rows, b"u3-horner0", &|qs, lane, rv, yv| {
                let m = 1u64 << lane;
                for j in 0..128 { if rv.bit(j) { qs[r_w[j] as usize] |= m; } }
                for j in 0..256 { if yv.bit(j) { qs[y_w[j] as usize] |= m; } }
            });
            let mut bad = 0;
            for (lane, &(rv, yv)) in cases.iter().enumerate() {
                let got = read_u256(&qs, &clean_w, lane);
                let pr = p % rv;
                let neg_p = if pr.is_zero() { U256::ZERO } else { rv - pr };
                let exp = (neg_p * (yv % rv)) % rv;
                if got != exp { bad += 1; }
            }
            eprintln!("[U3] horner_0clean: bad={bad}/64");
        }

        // Test 4: three_step_swap_mod_r_1clean (using aux0 = pass_w[0] clean)
        {
            let mut b = Builder::new();
            b.opt627 = true;
            let aux0 = pass_w[0];
            three_step_swap_mod_r_1clean(&mut b, &r_w, &clean_w, &y_w[..255], aux0, &all);
            let mut hs = Shake256::default();
            hs.update(b"u4-s");
            let mut xs = hs.finalize_xof();
            let mut sim = Simulator::new(622, 65_535, &mut xs);
            let mut st = SimExecState::new();
            let mut h = Shake256::default();
            h.update(b"u4-pts");
            let mut xof = h.finalize_xof();
            let mut exp = Vec::new();
            for lane in 0..64 {
                let m = 1u64 << lane;
                let mut buf = [0u8; 48];
                let (rv, y255) = loop {
                    xof.read(&mut buf);
                    let mut rv = U256::from_le_slice(&buf[0..16]);
                    if lane < 6 { rv = U256::from([16u64, 17, 18, 20, 24, 32][lane]); }
                    let y255: U256 = U256::from_le_slice(&buf[16..48]) >> 2usize;
                    if rv >= U256::from(16u64) { break (rv, y255); }
                };
                let q = y255 / rv;
                let a_val = y255 % rv;
                let b_val = (y255.wrapping_mul(U256::from(7u64)) + U256::from(3u64)) % rv;
                for j in 0..128 {
                    if rv.bit(j) { sim.qubits[r_w[j] as usize] |= m; }
                    if b_val.bit(j) { sim.qubits[clean_w[j] as usize] |= m; }
                }
                for j in 0..255 { if y255.bit(j) { sim.qubits[y_w[j] as usize] |= m; } }
                exp.push((a_val, q * rv + b_val));
            }
            for &pw in &pass_w[1..] {
                let mut b8 = [0u8; 8];
                xof.read(&mut b8);
                sim.qubits[pw as usize] = u64::from_le_bytes(b8);
            }
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            let mut bad = 0;
            for (lane, &(ea, ey)) in exp.iter().enumerate() {
                if read_u256(&sim.qubits, &clean_w, lane) != ea || read_u256(&sim.qubits, &y_w[..255], lane) != ey { bad += 1; }
            }
            eprintln!("[U4] three_step_swap_mod_r_1clean: bad={bad}/64 aux0_dirty={}", sim.qubits[aux0 as usize] != 0);
        }

        // Test 5: three_step_swap_s7a_0clean + p2_long_div_0clean
        {
            let mut b = Builder::new();
            b.opt627 = true;
            three_step_swap_s7a_0clean(&mut b, &r_w, &clean_w, &y_w, &all);
            let mut y = y_w.clone();
            let mut k = clean_w.clone();
            p2_long_div_0clean(&mut b, &r_w, &mut y, &mut k, &prime, &all);
            let (qs, cases) = run_sim(&b.rows, b"u5-s7", &|qs, lane, rv, yv| {
                let m = 1u64 << lane;
                // Entry to S7a: y = Z_k = floor(Y/r)*r + k, reg = R_r = Y % r = (-P * Z_k) % r
                let z_out = mul_mod_p(yv, inv_mod_p(rv));
                let pr = p % rv;
                let inv_pr = {
                    let (mut a, mut b_e) = (pr, rv);
                    let (mut x0, mut x1) = (U256::from(1u64), U256::ZERO);
                    let mut neg0 = false;
                    let mut neg1 = false;
                    while !b_e.is_zero() {
                        let q = a / b_e;
                        let r_n = a % b_e;
                        a = b_e; b_e = r_n;
                        let prod = q * x1;
                        let (nx, nneg) = if neg0 == neg1 {
                            if x0 >= prod { (x0 - prod, neg0) } else { (prod - x0, !neg0) }
                        } else {
                            (x0 + prod, neg0)
                        };
                        x0 = x1; neg0 = neg1;
                        x1 = nx; neg1 = nneg;
                    }
                    if neg0 && !x0.is_zero() { rv - (x0 % rv) } else { x0 % rv }
                };
                let r_r = yv % rv;
                let neg_rr = if r_r.is_zero() { U256::ZERO } else { rv - r_r };
                let kv = (neg_rr * inv_pr) % rv;
                let z_k = (yv / rv) * rv + kv;
                let _ = z_out;
                for j in 0..128 {
                    if rv.bit(j) { qs[r_w[j] as usize] |= m; }
                    if r_r.bit(j) { qs[clean_w[j] as usize] |= m; }
                }
                for j in 0..256 { if z_k.bit(j) { qs[y_w[j] as usize] |= m; } }
            });
            let mut bad = 0;
            for (lane, &(rv, yv)) in cases.iter().enumerate() {
                let z_out = mul_mod_p(yv, inv_mod_p(rv));
                if read_u256(&qs, &y, lane) != z_out || read_u256(&qs, &k, lane) != U256::ZERO { bad += 1; }
            }
            eprintln!("[U5] S7a_0clean + S7b_0clean: bad={bad}/64");
        }

        // Test 6: horner_consume_msb_0clean (m_fin == 1, r' >= 2^127, r' != 2^127, consumes u_pos[126] into acc[127]!)
        {
            let mut b = Builder::new();
            b.opt627 = true;
            let c_127 = &y_w[0..127];
            let u_lo = &clean_w[0..126];
            let u_msb = clean_w[126];
            horner_consume_msb_0clean(&mut b, c_127, u_lo, u_msb, &r_w, &prime, &all);
            let mut acc_w: Vec<u16> = c_127.to_vec();
            acc_w.push(u_msb);
            let mut hs = Shake256::default();
            hs.update(b"u6-s");
            let mut xs = hs.finalize_xof();
            let mut sim = Simulator::new(622, 65_535, &mut xs);
            let mut st = SimExecState::new();
            let mut h = Shake256::default();
            h.update(b"u6-pts");
            let mut xof = h.finalize_xof();
            let mut exp = Vec::new();
            let hi_bit = U256::from(1u64) << 127usize;
            for lane in 0..64 {
                let m = 1u64 << lane;
                let mut buf = [0u8; 32];
                let (rv, uv) = loop {
                    xof.read(&mut buf);
                    let mut rv = U256::from_le_slice(&buf[0..16]) | hi_bit;
                    if lane == 0 { rv = hi_bit + U256::from(1u64); }
                    if lane == 1 { rv = hi_bit + U256::from(2u64); }
                    if lane == 2 { rv = hi_bit + U256::from(4u64); }
                    if lane == 3 { rv = hi_bit + U256::from(16u64); }
                    if lane == 4 { rv = (U256::from(1u64) << 128usize) - U256::from(1u64); }
                    if lane == 5 { rv = (U256::from(1u64) << 128usize) - U256::from(2u64); }
                    if rv == hi_bit { continue; }
                    let uv = U256::from_le_slice(&buf[16..32]) % (rv >> 1usize);
                    // Force u_msb == 1 on half the lanes!
                    let uv = if lane % 2 == 1 {
                        let cand = uv | (U256::from(1u64) << 126usize);
                        if cand <= (rv >> 1usize) { cand } else { uv }
                    } else {
                        uv & ((U256::from(1u64) << 126usize) - U256::from(1u64))
                    };
                    break (rv, uv);
                };
                for j in 0..128 { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= m; } }
                for j in 0..126 { if uv.bit(j) { sim.qubits[u_lo[j] as usize] |= m; } }
                if uv.bit(126) { sim.qubits[u_msb as usize] |= m; }
                let pr = p % rv;
                let neg_p = if pr.is_zero() { U256::ZERO } else { rv - pr };
                let w_raw = (neg_p * uv) % rv;
                let u_lo_exp = uv & ((U256::from(1u64) << 126usize) - U256::from(1u64));
                exp.push((w_raw, u_lo_exp));
            }
            for &pw in &pass_w {
                let mut b8 = [0u8; 8];
                xof.read(&mut b8);
                sim.qubits[pw as usize] = u64::from_le_bytes(b8);
            }
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            let mut bad = 0;
            for (lane, &(ew, eulo)) in exp.iter().enumerate() {
                if read_u256(&sim.qubits, &acc_w, lane) != ew || read_u256(&sim.qubits, u_lo, lane) != eulo {
                    bad += 1;
                }
            }
            eprintln!("[U6] horner_consume_msb_0clean: bad={bad}/64 ops={}", b.rows.len());
        }

        // Test 7: horner_consume_msb_top1 (controlled on r_w[127]!) + horner_0clean_top1 (n=127) + horner_masked_ge3_0clean!
        {
            // U7a: horner_consume_msb_top1 wrapped in emit_controlled(r_w[127], pass_w[0])!
            let mut sub = Builder::new();
            sub.opt627 = true;
            let c_127 = &y_w[0..127];
            let u_lo = &clean_w[0..126];
            let u_msb = clean_w[126];
            let all_no_ctrl = all_wires_without(&all, &[r_w[127], pass_w[0]]);
            horner_consume_msb_top1(&mut sub, c_127, u_lo, u_msb, &r_w[..127], &prime, &all_no_ctrl);
            let mut b = Builder::new();
            emit_controlled(&mut b, r_w[127], pass_w[0], &sub.rows);
            let mut acc_w: Vec<u16> = c_127.to_vec();
            acc_w.push(u_msb);

            let mut hs = Shake256::default();
            hs.update(b"u7a-s");
            let mut xs = hs.finalize_xof();
            let mut sim = Simulator::new(622, 65_535, &mut xs);
            let mut st = SimExecState::new();
            let mut h = Shake256::default();
            h.update(b"u7a-pts");
            let mut xof = h.finalize_xof();
            let mut exp = Vec::new();
            let hi_bit = U256::from(1u64) << 127usize;
            for lane in 0..64 {
                let m = 1u64 << lane;
                let mut buf = [0u8; 32];
                xof.read(&mut buf);
                let active = lane >= 32; // half inactive (r[127]=0 -> must be exact identity!), half active!
                let mut rv = U256::from_le_slice(&buf[0..16]);
                if active {
                    rv |= hi_bit;
                    if rv == hi_bit { rv += U256::from(1u64); }
                } else {
                    rv &= hi_bit - U256::from(1u64);
                    if rv < U256::from(16u64) { rv += U256::from(16u64); }
                }
                let uv = U256::from_le_slice(&buf[16..32]) % (rv >> 1usize);
                for j in 0..128 { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= m; } }
                for j in 0..126 { if uv.bit(j) { sim.qubits[u_lo[j] as usize] |= m; } }
                if uv.bit(126) { sim.qubits[u_msb as usize] |= m; }
                if active {
                    let pr = p % rv;
                    let neg_p = if pr.is_zero() { U256::ZERO } else { rv - pr };
                    exp.push((true, (neg_p * uv) % rv, uv & ((U256::from(1u64) << 126usize) - U256::from(1u64))));
                } else {
                    exp.push((false, if uv.bit(126) { U256::from(1u64) << 127usize } else { U256::ZERO }, uv & ((U256::from(1u64) << 126usize) - U256::from(1u64))));
                }
            }
            for &pw in &pass_w {
                let mut b8 = [0u8; 8];
                xof.read(&mut b8);
                sim.qubits[pw as usize] = u64::from_le_bytes(b8);
            }
            let init_pass0 = sim.qubits[pass_w[0] as usize];
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim.apply_chunk(&mut st, op_buf.iter());
            }
            let mut bad = 0;
            for (lane, &(_act, ew, eulo)) in exp.iter().enumerate() {
                if read_u256(&sim.qubits, &acc_w, lane) != ew || read_u256(&sim.qubits, u_lo, lane) != eulo {
                    bad += 1;
                }
            }
            eprintln!("[U7a] ctrl(r[127], horner_consume_msb_top1): bad={bad}/64 pass0_dirty={}", sim.qubits[pass_w[0] as usize] != init_pass0);

            // U7b: horner_0clean_top1 (n=127, m_fin==2) + horner_masked_ge3_0clean (m_fin>=3)!
            let mut b2 = Builder::new();
            b2.opt627 = true;
            horner_0clean_top1(&mut b2, &y_w[0..127], &clean_w[0..126], &r_w[0..126], &prime, &all_wires_without(&all, &[r_w[126]]));
            let mut sim2 = Simulator::new(622, 65_535, &mut xs);
            let mut st2 = SimExecState::new();
            let mut exp2 = Vec::new();
            let b126 = U256::from(1u64) << 126usize;
            for lane in 0..64 {
                let m = 1u64 << lane;
                let mut buf = [0u8; 32];
                xof.read(&mut buf);
                let mut rv = (U256::from_le_slice(&buf[0..16]) & (b126 - U256::from(1u64))) | b126;
                if lane == 0 { rv = b126 + U256::from(1u64); }
                if lane == 1 { rv = b126 + U256::from(2u64); }
                if lane == 2 { rv = b126 + U256::from(8u64); }
                if rv == b126 { rv += U256::from(1u64); }
                let uv = U256::from_le_slice(&buf[16..32]) % (rv >> 1usize);
                for j in 0..126 {
                    if rv.bit(j) { sim2.qubits[r_w[j] as usize] |= m; }
                    if uv.bit(j) { sim2.qubits[clean_w[j] as usize] |= m; }
                }
                let pr = p % rv;
                let neg_p = if pr.is_zero() { U256::ZERO } else { rv - pr };
                exp2.push((neg_p * uv) % rv);
            }
            for chunk in b2.rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim2.apply_chunk(&mut st2, op_buf.iter());
            }
            let mut bad2 = 0;
            for (lane, &ew) in exp2.iter().enumerate() {
                if read_u256(&sim2.qubits, &y_w[0..127], lane) != ew { bad2 += 1; }
            }
            eprintln!("[U7b] horner_0clean_top1 (n=127): bad={bad2}/64");

            // U8: horner_masked_ge3_0clean (m_fin >= 3, incl. r'=1, 2, 3, 4, random k_fin <= 126 with dirty g in top bits!)
            let mut b3 = Builder::new();
            b3.opt627 = true;
            horner_masked_ge3_0clean(&mut b3, &y_w[0..126], y_w[126], &clean_w[0..125], &r_w[0..126], &prime, &all);
            let mut sim3 = Simulator::new(622, 65_535, &mut xs);
            let mut st3 = SimExecState::new();
            let mut exp3 = Vec::new();
            for lane in 0..64 {
                let m = 1u64 << lane;
                let mut buf = [0u8; 48];
                xof.read(&mut buf);
                let kf = match lane {
                    0 => 1usize, // r' = 1
                    1 => 2,      // r' = 2
                    2 => 2,      // r' = 3
                    3 => 3,      // r' = 4
                    4 => 3,      // r' = 6
                    5 => 126,    // max k_fin = 126
                    _ => 2 + (buf[47] as usize % 125),
                };
                let rv = match lane {
                    0 => U256::from(1u64),
                    1 => U256::from(2u64),
                    2 => U256::from(3u64),
                    3 => U256::from(4u64),
                    4 => U256::from(6u64),
                    _ => {
                        let mask = (U256::from(1u64) << (kf - 1)) - U256::from(1u64);
                        (U256::from_le_slice(&buf[0..16]) & mask) | (U256::from(1u64) << (kf - 1))
                    }
                };
                let uv = if rv == U256::from(1u64) {
                    U256::ZERO
                } else if rv == U256::from(2u64) {
                    U256::from(1u64)
                } else {
                    U256::from_le_slice(&buf[16..32]) % (rv >> 1usize)
                };
                // Fill top bits [kf-1..125] of clean_w with dirty g bits to verify masking!
                let g_dirty = U256::from_le_slice(&buf[32..48]);
                for j in 0..126 { if rv.bit(j) { sim3.qubits[r_w[j] as usize] |= m; } }
                for j in 0..125 {
                    let bit = if j < kf - 1 { uv.bit(j) } else { g_dirty.bit(j) };
                    if bit { sim3.qubits[clean_w[j] as usize] |= m; }
                }
                let pr = p % rv;
                let neg_p = if pr.is_zero() { U256::ZERO } else { rv - pr };
                exp3.push((neg_p * uv) % rv);
            }
            for chunk in b3.rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim3.apply_chunk(&mut st3, op_buf.iter());
            }
            let mut bad3 = 0;
            for (lane, &ew) in exp3.iter().enumerate() {
                if read_u256(&sim3.qubits, &y_w[0..126], lane) != ew { bad3 += 1; }
            }
            eprintln!("[U8] horner_masked_ge3_0clean: bad={bad3}/64 mask_dirty={}", sim3.qubits[y_w[126] as usize] != 0);
        }

        // Test 9: pack_zk_hi_top1 (Regime B, r >= 2^127, Q_r < 2^129, k < r -> y_b = Q_r * r + k, k_b = 0)
        {
            let mut b9 = Builder::new();
            b9.opt627 = true;
            pack_zk_hi_top1(&mut b9, r_w[127], &r_w[0..127], &y_w, &clean_w, &all);
            let mut hs = Shake256::default();
            hs.update(b"u9-s");
            let mut xs = hs.finalize_xof();
            let mut sim9 = Simulator::new(622, 65_535, &mut xs);
            let mut st9 = SimExecState::new();
            let mut h = Shake256::default();
            h.update(b"u9-pts");
            let mut xof = h.finalize_xof();
            let mut exp9 = Vec::new();
            let b127 = U256::from(1u64) << 127usize;
            for lane in 0..64 {
                let m = 1u64 << lane;
                let mut buf = [0u8; 48];
                let (rv, yv) = loop {
                    xof.read(&mut buf);
                    let mut rv = U256::from_le_slice(&buf[0..16]);
                    if lane % 2 == 0 { rv |= b127; } else { rv &= b127 - U256::from(1u64); }
                    if lane == 0 { rv = b127 + U256::from(12345u64); }
                    if lane == 2 { rv = b127 + U256::from(777u64); }
                    let mut yv = U256::from_le_slice(&buf[16..48]) % p;
                    if lane == 0 { yv = ((yv >> 1usize) / rv) * rv; }
                    if lane == 2 { yv = p - U256::from(1000u64); }
                    if rv >= U256::from(16u64) { break (rv, yv); }
                };
                let qr = yv / rv;
                let kv = yv % rv;
                for j in 0..128 {
                    if rv.bit(j) { sim9.qubits[r_w[j] as usize] |= m; }
                    if kv.bit(j) { sim9.qubits[clean_w[j] as usize] |= m; }
                }
                if rv.bit(127) {
                    for j in 0..129 { if qr.bit(j) { sim9.qubits[y_w[j] as usize] |= m; } }
                    exp9.push((yv, U256::ZERO));
                } else {
                    for j in 0..256 { if yv.bit(j) { sim9.qubits[y_w[j] as usize] |= m; } }
                    exp9.push((yv, kv));
                }
            }
            let mut op_buf = Vec::with_capacity(65536);
            for chunk in b9.rows.chunks(65536) {
                op_buf.clear();
                for &row in chunk { op_buf.push(row_to_op(row)); }
                sim9.apply_chunk(&mut st9, op_buf.iter());
            }
            let mut bad9 = 0;
            for (lane, &(ey, ek)) in exp9.iter().enumerate() {
                if read_u256(&sim9.qubits, &y_w, lane) != ey || read_u256(&sim9.qubits, &clean_w, lane) != ek {
                    if bad9 < 4 { eprintln!("  [U9 fail] lane={lane} ey_ok={} ek_ok={}", read_u256(&sim9.qubits, &y_w, lane) == ey, read_u256(&sim9.qubits, &clean_w, lane) == ek); }
                    bad9 += 1;
                }
            }
            eprintln!("[U9] pack_zk_hi_top1: bad={bad9}/64");
        }

        // Test 10: Regime B S1 -> S2 -> S3B_Hi_Part1 -> Hmr(sign) -> S3B_Hi_Part2 -> S5_SyncHmr -> S4B -> S5.1 -> pack_zk_hi_top1!
        {
            let mut b10 = Builder::new();
            b10.opt627 = true;
            let n = 128usize;
            let mut y = y_w.clone();
            let l_lo = r_w.clone();
            let mut r_lo = clean_w.clone();
            let [r_top, sign, l_top, hi] = divide_reduced_622_r16(&mut b10, &l_lo, &mut y, &mut r_lo);
            let y_orig_252 = y.clone();
            b10.cx(l_lo[127], hi);
            let mut r_reg = r_lo.clone();
            r_reg.push(r_top);
            let loan = disjoint_pool(&all, &[&l_lo, &r_reg, &[sign, l_top, hi]]);
            let cfg1 = crate::point_add::ymask::relay::Relay2n1Cfg {
                n, l: l_lo.iter().map(|&q| q as i32).collect(), r: r_reg.iter().map(|&q| q as i32).collect(),
                loan: loan.iter().map(|&q| q as i32).collect(), sign: Some(sign as i32),
                back: false, all_gcd: true, no_prelude: false,
            };
            crate::point_add::ymask::relay::emit_2n1_canonical(&cfg1, &[l_top as i32], |kind, a, bc, t| match kind {
                0 => b10.x(t), 1 => b10.cx(bc, t), 2 => b10.ccx(a, bc, t), _ => unreachable!(),
            }).unwrap();
            let idx_s2 = b10.rows.len();

            let mut c_base: Vec<u16> = y_orig_252[129..252].to_vec();
            c_base.push(l_top);
            c_base.push(r_reg[0]);
            let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect();
            let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect();
            b10.cx(r_reg[1], hi);
            // B3b -> B1 -> B2 -> B3a (exact match to emit_div_622_impl!)
            {
                b10.x(r_reg[2]); b10.x(r_reg[3]);
                horner_masked_ge4_0clean_ctrl(&mut b10, &[hi, r_reg[2], r_reg[3]], &c_base, r_reg[1], &l_rev_hi[0..124], &r_rev_hi[0..125], &prime, &all);
                negate_mod_0clean(&mut b10, &[hi, r_reg[2], r_reg[3], sign], &c_base, &r_rev_hi[0..125], &all);
                b10.x(r_reg[3]); b10.x(r_reg[2]);
            }
            {
                b10.cx(r_reg[1], l_lo[0]);
                let mut c_127 = c_base.clone();
                c_127.push(l_lo[0]); c_127.push(hi);
                horner_consume_msb_top1_ctrl(&mut b10, &[r_reg[1]], &c_127, &l_rev_hi[0..126], l_rev_hi[126], &r_rev_hi[0..127], &prime, &all);
                let mut acc_128 = c_127; acc_128.push(l_rev_hi[126]);
                negate_mod_0clean_top1(&mut b10, &[r_reg[1], sign], &acc_128, &r_rev_hi[0..127], &all);
            }
            {
                b10.x(r_reg[1]);
                let p_l1 = disjoint_pool(&all, &[&[r_reg[1], hi, r_reg[2], l_lo[1]]]);
                b10.mcx_dirty(&[r_reg[1], hi, r_reg[2]], l_lo[1], &p_l1);
                let mut c_126 = c_base.clone(); c_126.push(l_lo[1]);
                horner_consume_msb_top1_ctrl(&mut b10, &[r_reg[1], hi, r_reg[2]], &c_126, &l_rev_hi[0..125], l_rev_hi[125], &r_rev_hi[0..126], &prime, &all);
                let mut acc_127 = c_126; acc_127.push(l_rev_hi[125]);
                negate_mod_0clean_top1(&mut b10, &[r_reg[1], hi, r_reg[2], sign], &acc_127, &r_rev_hi[0..126], &all);
                b10.x(r_reg[1]);
            }
            {
                b10.x(r_reg[1]); b10.x(r_reg[2]);
                horner_consume_msb_top1_ctrl(&mut b10, &[r_reg[1], hi, r_reg[2], r_reg[3]], &c_base, &l_rev_hi[0..124], l_rev_hi[124], &r_rev_hi[0..125], &prime, &all);
                let mut acc_126 = c_base.clone(); acc_126.push(l_rev_hi[124]);
                negate_mod_0clean_top1(&mut b10, &[r_reg[1], hi, r_reg[2], r_reg[3], sign], &acc_126, &r_rev_hi[0..125], &all);
                b10.x(r_reg[2]); b10.x(r_reg[1]);
            }
            let idx_p1 = b10.rows.len();
            // Also run Hmr(sign) + S3B_Hi_Part2 inside U10!
            b10.hmr(sign, 60_000);
            let mcswap_10 = |b: &mut Builder, ctrls: &[u16], a: u16, bw: u16, all: &[u16]| {
                if ctrls.len() == 1 { b.cswap(ctrls[0], a, bw); return; }
                let pool = disjoint_pool(all, &[ctrls, &[a, bw]]);
                b.cx(bw, a);
                let mut cc = ctrls.to_vec(); cc.push(a);
                b.mcx_dirty(&cc, bw, &pool);
                b.cx(bw, a);
            };
            // B3a
            {
                b10.x(r_reg[1]); b10.x(r_reg[2]);
                let mut acc_126 = c_base.clone(); acc_126.push(l_rev_hi[124]);
                let pool = disjoint_pool(&all, &[&acc_126, &r_rev_hi[1..125], &[r_reg[1], hi, r_reg[2], r_reg[3], sign]]);
                b10.mcx_dirty(&[r_reg[1], hi, r_reg[2], r_reg[3], acc_126[125]], sign, &pool);
                b10.x(acc_126[125]);
                b10.ttk_gt(&[r_reg[1], hi, r_reg[2], r_reg[3], acc_126[125], acc_126[124]], &acc_126[0..124], &r_rev_hi[1..125], sign, &pool);
                b10.x(acc_126[125]);
                negate_mod_0clean_top1(&mut b10, &[r_reg[1], hi, r_reg[2], r_reg[3], sign], &acc_126, &r_rev_hi[0..125], &all);
                for j in 0..124 { mcswap_10(&mut b10, &[r_reg[1], hi, r_reg[2], r_reg[3]], acc_126[j], l_rev_hi[j], &all); }
                mcswap_10(&mut b10, &[r_reg[1], hi, r_reg[2], r_reg[3]], c_base[124], l_rev_hi[124], &all);
                b10.x(r_reg[2]); b10.x(r_reg[1]);
            }
            // B2
            {
                b10.x(r_reg[1]);
                let mut acc_127 = c_base.clone(); acc_127.push(l_lo[1]); acc_127.push(l_rev_hi[125]);
                let pool = disjoint_pool(&all, &[&acc_127, &r_rev_hi[1..126], &[r_reg[1], hi, r_reg[2], sign]]);
                b10.mcx_dirty(&[r_reg[1], hi, r_reg[2], acc_127[126]], sign, &pool);
                b10.x(acc_127[126]);
                b10.ttk_gt(&[r_reg[1], hi, r_reg[2], acc_127[126], acc_127[125]], &acc_127[0..125], &r_rev_hi[1..126], sign, &pool);
                b10.x(acc_127[126]);
                negate_mod_0clean_top1(&mut b10, &[r_reg[1], hi, r_reg[2], sign], &acc_127, &r_rev_hi[0..126], &all);
                for j in 0..125 { mcswap_10(&mut b10, &[r_reg[1], hi, r_reg[2]], acc_127[j], l_rev_hi[j], &all); }
                mcswap_10(&mut b10, &[r_reg[1], hi, r_reg[2]], l_lo[1], l_rev_hi[125], &all);
                let p_l1 = disjoint_pool(&all, &[&[r_reg[1], hi, r_reg[2], l_lo[1]]]);
                b10.mcx_dirty(&[r_reg[1], hi, r_reg[2]], l_lo[1], &p_l1);
                b10.x(r_reg[1]);
            }
            // B1
            {
                let mut acc_128 = c_base.clone(); acc_128.push(l_lo[0]); acc_128.push(hi); acc_128.push(l_rev_hi[126]);
                let pool = disjoint_pool(&all, &[&acc_128, &r_rev_hi[1..127], &[r_reg[1], sign]]);
                b10.ccx(r_reg[1], acc_128[127], sign);
                b10.x(acc_128[127]);
                b10.ttk_gt(&[r_reg[1], acc_128[127], acc_128[126]], &acc_128[0..126], &r_rev_hi[1..127], sign, &pool);
                b10.x(acc_128[127]);
                negate_mod_0clean_top1(&mut b10, &[r_reg[1], sign], &acc_128, &r_rev_hi[0..127], &all);
                for j in 0..126 { b10.cswap(r_reg[1], acc_128[j], l_rev_hi[j]); }
                b10.cswap(r_reg[1], hi, l_rev_hi[126]);
            }
            // B3b
            {
                b10.x(r_reg[2]); b10.x(r_reg[3]);
                let pool = disjoint_pool(&all, &[&c_base, &r_rev_hi[1..125], &[hi, r_reg[2], r_reg[3], sign]]);
                b10.mcx_dirty(&[hi, r_reg[2], r_reg[3], c_base[124]], sign, &pool);
                b10.x(c_base[124]);
                b10.ttk_gt(&[hi, r_reg[2], r_reg[3], c_base[124]], &c_base[0..124], &r_rev_hi[1..125], sign, &pool);
                b10.x(c_base[124]);
                negate_mod_0clean(&mut b10, &[hi, r_reg[2], r_reg[3], sign], &c_base, &r_rev_hi[0..125], &all);
                let mask_bit = r_reg[1];
                for j in 0..124 {
                    let p_z = disjoint_pool(&all, &[&r_rev_hi[j + 1..125], &[hi, r_reg[2], r_reg[3], mask_bit]]);
                    b10.mcx_dirty(&[hi, r_reg[2], r_reg[3]], mask_bit, &p_z);
                    b10.zero_test(&[hi, r_reg[2], r_reg[3]], &r_rev_hi[j + 1..125], mask_bit, &p_z);
                    mcswap_10(&mut b10, &[hi, mask_bit], c_base[j], l_rev_hi[j], &all);
                    b10.zero_test(&[hi, r_reg[2], r_reg[3]], &r_rev_hi[j + 1..125], mask_bit, &p_z);
                    b10.mcx_dirty(&[hi, r_reg[2], r_reg[3]], mask_bit, &p_z);
                }
                b10.x(r_reg[3]); b10.x(r_reg[2]);
            }
            b10.cx(r_reg[1], hi);
            let idx_p2 = b10.rows.len();

            // Simulate 64 Regime B inputs (incl. exact failing corners!)
            let mut hs = Shake256::default(); hs.update(b"u10-s");
            let mut xs = hs.finalize_xof();
            let mut sim10 = Simulator::new(622, 65_535, &mut xs);
            let mut st10 = SimExecState::new();
            let mut h = Shake256::default(); h.update(b"u10-pts");
            let mut xof = h.finalize_xof();
            let b127 = U256::from(1u64) << 127usize;
            let b126 = U256::from(1u64) << 126usize;
            let b125 = U256::from(1u64) << 125usize;
            let mut cases10 = Vec::new();
            for lane in 0..64 {
                let m = 1u64 << lane;
                let mut buf = [0u8; 48];
                xof.read(&mut buf);
                let mut rv = U256::from_le_slice(&buf[0..16]) | b127;
                let mut yv = U256::from_le_slice(&buf[16..48]) % p;
                match lane {
                    0 => rv = b127 + U256::from(1u64),
                    1 => rv = (U256::from(1u64) << 128usize) - U256::from(1u64),
                    2 => { rv = U256::from(3u64) * (b126 + U256::from(19u64)); yv = (yv / U256::from(3u64)) * U256::from(3u64); }
                    3 => { rv = U256::from(3u64) * (b126 - U256::from(5u64)); yv = (yv / U256::from(3u64)) * U256::from(3u64); }
                    4 => { rv = b127 + U256::from(12345u64); yv = ((yv >> 1usize) / rv) * rv; }
                    5 => { rv = U256::from(5u64) * (b125 + U256::from(23u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); }
                    _ => {}
                }
                cases10.push((rv, yv));
                for j in 0..128 { if rv.bit(j) { sim10.qubits[r_w[j] as usize] |= m; } }
                for j in 0..256 { if yv.bit(j) { sim10.qubits[y_w[j] as usize] |= m; } }
            }
            // Seed random dirty pass_w[0..110] too!
            for &pw in &pass_w {
                let mut b8 = [0u8; 8];
                xof.read(&mut b8);
                sim10.qubits[pw as usize] = u64::from_le_bytes(b8);
            }
            let mut op_buf = Vec::with_capacity(65536);
            let run_r = |sim: &mut Simulator<'_, _>, st: &mut SimExecState, rows: &[Row], op_buf: &mut Vec<crate::circuit::Op>| {
                for chunk in rows.chunks(65536) {
                    op_buf.clear();
                    for &row in chunk { op_buf.push(row_to_op(row)); }
                    sim.apply_chunk(st, op_buf.iter());
                }
            };
            run_r(&mut sim10, &mut st10, &b10.rows[..idx_s2], &mut op_buf);
            // Save (rp, u_pos, walk_parity, m_fin) right after S2!
            let mut s2_info = Vec::new();
            for lane in 0..64 {
                let rp = read_u256(&sim10.qubits, &r_rev_hi, lane);
                let kf = 256 - rp.leading_zeros();
                let mf = 129 - kf;
                let up = if kf > 1 { read_u256(&sim10.qubits, &l_rev_hi[0..kf - 1], lane) } else { U256::ZERO };
                let wp = ((sim10.qubits[sign as usize] >> lane) & 1) != 0;
                s2_info.push((rp, mf, up, wp));
            }
            run_r(&mut sim10, &mut st10, &b10.rows[idx_s2..idx_p1], &mut op_buf);
            let mut bad10 = 0;
            for (lane, &(rp, mf, up, wp)) in s2_info.iter().enumerate() {
                let pr = p % rp;
                let neg_p = if pr.is_zero() { U256::ZERO } else { rp - pr };
                let w_raw = (neg_p * up) % rp;
                let exp_w1 = if wp && !w_raw.is_zero() { rp - w_raw } else { w_raw };
                let got_w1 = if mf == 1 {
                    let mut v = c_base.clone(); v.push(l_lo[0]); v.push(hi); v.push(l_rev_hi[126]);
                    read_u256(&sim10.qubits, &v, lane)
                } else if mf == 2 {
                    let mut v = c_base.clone(); v.push(l_lo[1]); v.push(l_rev_hi[125]);
                    read_u256(&sim10.qubits, &v, lane)
                } else if mf == 3 {
                    let mut v = c_base.clone(); v.push(l_rev_hi[124]);
                    read_u256(&sim10.qubits, &v, lane)
                } else {
                    read_u256(&sim10.qubits, &c_base, lane)
                };
                if got_w1 != exp_w1 {
                    if bad10 < 8 {
                        let p0 = (sim10.qubits[pass_w[0] as usize] >> lane) & 1;
                        eprintln!("  [U10 fail] lane={lane} mf={mf} wp={wp} p0={p0} up_msb={} xor={:#x} got={got_w1:#x} exp={exp_w1:#x}", up.bit(126), got_w1 ^ exp_w1);
                    }
                    bad10 += 1;
                }
            }
            eprintln!("[U10] S3B_Hi_Part1 (W_1): bad={bad10}/64");
            run_r(&mut sim10, &mut st10, &b10.rows[idx_p1..idx_p2], &mut op_buf);
            let mut bad10_p2 = 0;
            for (lane, &(rp, mf, up, wp)) in s2_info.iter().enumerate() {
                let pr = p % rp;
                let neg_p = if pr.is_zero() { U256::ZERO } else { rp - pr };
                let w_raw = (neg_p * up) % rp;
                let w1 = if wp && !w_raw.is_zero() { rp - w_raw } else { w_raw };
                let exp_w2 = if w1 > (rp >> 1usize) { rp - w1 } else { w1 };
                let kf = 129 - mf;
                let got_w2 = read_u256(&sim10.qubits, &l_rev_hi[0..kf - 1], lane);
                let got_hi = ((sim10.qubits[hi as usize] >> lane) & 1) != 0;
                let got_sign = ((sim10.qubits[sign as usize] >> lane) & 1) != 0;
                let exp_sign = w1 > (rp >> 1usize);
                if got_w2 != exp_w2 || !got_hi || got_sign != exp_sign {
                    if bad10_p2 < 8 {
                        eprintln!("  [U10 P2 fail] lane={lane} mf={mf} wp={wp} got_hi={got_hi} sign={got_sign}(exp {exp_sign}) xor={:#x} w1={w1:#x} got={got_w2:#x} exp={exp_w2:#x}", got_w2 ^ exp_w2);
                    }
                    bad10_p2 += 1;
                }
            }
            eprintln!("[U10] S3B_Hi_Part2 (W_2): bad={bad10_p2}/64");
        }
    }

    #[test]
    fn test_div_622_cert_and_poison() {
        let (r_w, y_w, clean_w, pass_w) = canonical_622_wires();
        let (b, sc) = emit_div_622(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty div_622");
        assert!(max_q <= 621, "div_622 max_q={max_q} > 621!");
        cuts::assert_no_cl0_clobber(
            cuts::PieceId::Patch(5),
            &b.rows,
            cuts::PROTECTED_CL0_CROSS_SCAN_RANGE,
        );
        for (name, ops, ccx) in &sc.stages {
            eprintln!("[M] DIV622_STAGE {name:20}: ops={ops:10} ccx={ccx:9}");
        }
        let (vb, rb, anc, pd, ph) = run_div_622_batch(&b.rows, b"div-622-clean-v1");
        eprintln!(
            "[M] DIV_P0B_622 CLEAN 64/64: max_q={max_q} raw_ops={} raw_ccx={} val_bad={vb} r_bad={rb} anc_dirty={anc} pass_dirty={pd} ph_err={ph}",
            cs.ops, cs.ccx
        );
        assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "div_622 clean 64/64 FAILED!");

        // Positive-control 1-bit phase poison
        let (bp, _) = emit_div_622_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let (p_vb, p_rb, p_anc, p_pd, p_ph) = run_div_622_batch(&bp.rows, b"div-622-poison-v1");
        eprintln!(
            "[M] DIV_P0B_622 PHASE-POISON 64/64: val_bad={p_vb} r_bad={p_rb} anc_dirty={p_anc} pass_dirty={p_pd} ph_err={p_ph}/64 (must be >0)"
        );
        assert_eq!((p_vb, p_rb, p_anc, p_pd), (0, 0, 0, 0));
        assert!(p_ph > 0, "phase poison MUST trigger!");

        // Positive-control 1-bit value poison
        let mut v_rows = b.rows.clone();
        v_rows.push([6, y_w[0], NONE, NONE]);
        let (v_vb, _, _, _, _) = run_div_622_batch(&v_rows, b"div-622-valpoison-v1");
        eprintln!("[M] DIV_P0B_622 VALUE-POISON 64/64: val_bad={v_vb}/64 (must be 64)");
        assert_eq!(v_vb, 64, "value poison MUST trigger on all 64 lanes!");

        // Exact Q622 StreamPostPass(622) -> AlgebraSink(622) -> TailSchnSwpSink -> OpFoldSink measurement
        // (Note: RowAChainSink currently asserts max_width in 623..=628; widening it to 622..=628 at E2E integration will reduce further.)
        {
            use crate::circuit::OperationType;
            use crate::point_add::cuts_628_wire::AlgebraSink;
            use crate::point_add::post_pass::{set_pp_ops_clean, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
            use crate::point_add::row_a_post::almond_post::OpFoldSink;
            set_pp_ops_clean(true);
            let mut prefix: Vec<Row> = Vec::with_capacity(512);
            for i in 0..256u16 { prefix.push([2, 0, i, NONE]); }
            for i in 0..256u16 { prefix.push([2, 1, 256 + i, NONE]); }
            let mut post_ops_cnt = 0usize;
            let mut post_ccx_cnt = 0usize;
            let mut post_max_q = 0u16;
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
                let mut tail = TailSchnSwpSink::new_default(|rows: &[Row]| {
                    fold.push_rows(rows);
                });
                let mut alg = AlgebraSink::new(622, |rows: &[Row]| {
                    tail.push_slice(rows);
                });
                let mut sp_cfg = StreamPostConfig::default();
                sp_cfg.max_width = 622;
                sp_cfg.log = false;
                let mut pp = StreamPostPass::new(sp_cfg, |rows: &[Row]| {
                    alg.push_slice(rows);
                });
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
            let final_body_ops = post_ops_cnt.saturating_sub(514);
            eprintln!(
                "[M] DIV_P0B_622 POST622_NO_ROWA: post_ops={final_body_ops} post_ccx={post_ccx_cnt} post_max_q={post_max_q}"
            );
            assert!(post_max_q <= 621, "POST622 max_q={post_max_q} > 621!");
        }
    }

    #[test]
    fn test_div_622_4096_shots() {
        let (r_w, y_w, clean_w, pass_w) = canonical_622_wires();
        let (b, _) = emit_div_622(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty div_622");
        assert!(max_q <= 621);
        let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0, 0, 0, 0, 0);
        for batch in 0..64usize {
            let tag = format!("div-622-4096-b{batch:03}");
            let (vb, rb, anc, pd, ph) = run_div_622_batch(&b.rows, tag.as_bytes());
            tvb += vb;
            trb += rb;
            tanc += anc;
            tpd += pd;
            tph += ph;
        }
        eprintln!(
            "[M] DIV_P0B_622 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} val_bad={tvb}/4096 r_bad={trb} anc_dirty={tanc} pass_dirty={tpd} ph_err={tph}",
            cs.ops, cs.ccx
        );
        assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0), "div_622 4096-shot FAILED!");
    }

    #[test]
    fn test_div_622_rowa_bench() {
        use crate::circuit::OperationType;
        use crate::point_add::cuts_628_wire::AlgebraSink;
        use crate::point_add::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink, WholeCleanupSink};
        use crate::point_add::row_a_post;
        use std::sync::{atomic::Ordering, mpsc};

        let (r_w, y_w, clean_w, pass_w) = canonical_622_wires();
        let (b, _) = emit_div_622(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let raw_cs = cuts::piece_stats(&b.rows);

        let mut decl_rows: Vec<Row> = Vec::with_capacity(514);
        decl_rows.push([1, 0, NONE, NONE]);
        decl_rows.push([1, 1, NONE, NONE]);
        let mut decl_q: Vec<u16> = Vec::with_capacity(512);
        decl_q.extend_from_slice(&r_w);
        decl_q.extend_from_slice(&y_w);
        decl_q.extend_from_slice(&pass_w);
        decl_q.extend_from_slice(&clean_w[..18]);
        assert_eq!(decl_q.len(), 512);
        for (idx, &q) in decl_q.iter().enumerate() {
            decl_rows.push([2, (idx / 256) as u16, q, NONE]);
        }

        post_pass::set_pp_ops_flags(true, true, true, true, true, true, false);
        row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);
        row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
        row_a_post::ROW_A_LOAN_CAP.store(0, Ordering::Relaxed);
        row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(true, Ordering::Relaxed);

        let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);

        let raw_cap = b.rows.len();
        let (ops, fold_stats) = std::thread::scope(|sc| {
            let h_alg = sc.spawn(move || {
                let mut alg = AlgebraSink::new(622, |rows: &[Row]| {
                    if !rows.is_empty() { tx_rowa.send(rows.to_vec()).expect("tx_rowa"); }
                });
                while let Ok(chunk) = rx_alg.recv() { alg.push_slice(&chunk); }
                let _ = alg.finish();
                drop(tx_rowa);
            });
            let h_rowa = sc.spawn(move || {
                let st = row_a_post::run_pipelined(rx_rowa, 622, |rows: &[Row]| {
                    if !rows.is_empty() { tx_tail.send(rows.to_vec()).expect("tx_tail"); }
                });
                eprintln!("[M] DIV_P0B_622 ROWA_STATS: in={} s1={} s2={} out={} max_q={}", st.in_rows, st.stage1_rows, st.stage2_rows, st.out_rows, st.max_q);
                drop(tx_tail);
            });
            let h_fold = sc.spawn(move || {
                let mut out_ops: Vec<crate::circuit::Op> = Vec::with_capacity(raw_cap);
                let f_st = {
                    let mut fold = row_a_post::almond_post::OpFoldSink::new_q624_prod(|op: &crate::circuit::Op| {
                        out_ops.push(*op);
                    });
                    let mut wc = WholeCleanupSink::new(
                        622,
                        post_pass::WHOLE_CLEANUP_SCRATCH,
                        0,
                        |rows: &[Row]| fold.push_rows(rows),
                    );
                    let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| wc.push_slice(rows));
                    while let Ok(chunk) = rx_tail.recv() { tail_sink.push_slice(&chunk); }
                    let _ = tail_sink.finish();
                    let _ = wc.finish();
                    fold.finish()
                };
                (out_ops, f_st)
            });
            let cfg = StreamPostConfig {
                max_width: 622,
                cut_lo: 10_000_000,
                cut_hi: 12_000_000,
                threads: 4,
                run_pre_peephole: true,
                tight_chunk_width: true,
                log: false,
                ..StreamPostConfig::default()
            };
            let mut sp = StreamPostPass::new(cfg, |chunk: &[Row]| {
                if !chunk.is_empty() { tx_alg.send(chunk.to_vec()).expect("tx_alg"); }
            });
            sp.set_piece_width_cap(622);
            sp.push_slice(&decl_rows);
            sp.push_slice(&b.rows);
            let _ = sp.finish();
            drop(tx_alg);
            h_alg.join().unwrap();
            h_rowa.join().unwrap();
            h_fold.join().unwrap()
        });

        let body_ops = ops.len().saturating_sub(514);
        let body_ccx = ops.iter().filter(|o| matches!(o.kind, OperationType::CCX | OperationType::CCZ)).count();
        eprintln!(
            "[M] DIV_P0B_622 5STAGE_POST622_ROWA: raw_ops={} raw_ccx={} -> post_ops={} post_ccx={} max_q={} out_hmr={}",
            raw_cs.ops, raw_cs.ccx, body_ops, body_ccx, fold_stats.max_q, fold_stats.out_hmr
        );
        assert!(fold_stats.max_q <= 621, "max_q={} > 621!", fold_stats.max_q);

        // Verify 64/64 exact functional + phase equivalence on the post-RowA Vec<Op>!
        let body_slice = &ops[514..];
        let p = p_secp();
        let mut xof = {
            let mut h = Shake256::default();
            h.update(b"div-622-rowa-post-64-v1");
            h.finalize_xof()
        };
        let mut rs = [U256::ZERO; 64];
        let mut ys = [U256::ZERO; 64];
        let mut ps = [U256::ZERO; 64];
        for lane in 0..64 {
            loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let r_lo_u = u64::from_le_bytes(buf[0..8].try_into().unwrap());
                let mut r_hi_u = u64::from_le_bytes(buf[8..16].try_into().unwrap());
                if lane < 32 { r_hi_u &= (1u64 << 63) - 1; } else { r_hi_u |= 1u64 << 63; }
                let rv = U256::from_limbs([r_lo_u, r_hi_u, 0, 0]);
                if rv < U256::from(16u64) { continue; }
                let yv = U256::from_le_bytes::<32>(buf[16..48].try_into().unwrap()) % p;
                let pv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap());
                let c_secp = U256::from(0x1000003d1u64);
                let y_out = mul_mod_p(yv, inv_mod_p(rv));
                let k_val = (y_out * rv - yv) / p;
                if yv < k_val * c_secp { continue; }
                if rv % U256::from(2u64) == U256::ZERO && (yv % rv) == U256::ZERO && yv >= (U256::from(1u64) << 255) { continue; }
                rs[lane] = rv;
                ys[lane] = yv;
                ps[lane] = pv;
                break;
            }
        }
        let mut sim = Simulator::new(622, 65536, &mut xof);
        let mut st = SimExecState::new();
        for lane in 0..64 {
            let bit = 1u64 << lane;
            for j in 0..128 { if rs[lane].bit(j) { sim.qubits[r_w[j] as usize] |= bit; } }
            for j in 0..256 { if ys[lane].bit(j) { sim.qubits[y_w[j] as usize] |= bit; } }
            for j in 0..110 { if ps[lane].bit(j) { sim.qubits[pass_w[j] as usize] |= bit; } }
        }
        sim.apply_chunk(&mut st, body_slice.iter());
        let (mut vb, mut rb, mut anc, mut pd) = (0, 0, 0, 0);
        for lane in 0..64 {
            let bit = 1u64 << lane;
            let mut y_got = U256::ZERO;
            for j in 0..256 { if (sim.qubits[y_w[j] as usize] & bit) != 0 { y_got.set_bit(j, true); } }
            let y_exp = mul_mod_p(ys[lane], inv_mod_p(rs[lane]));
            if y_got != y_exp { vb += 1; }
            let mut r_got = U256::ZERO;
            for j in 0..128 { if (sim.qubits[r_w[j] as usize] & bit) != 0 { r_got.set_bit(j, true); } }
            if r_got != rs[lane] { rb += 1; }
            if clean_w.iter().any(|&q| (sim.qubits[q as usize] & bit) != 0) { anc += 1; }
            let mut p_got = U256::ZERO;
            for j in 0..110 { if (sim.qubits[pass_w[j] as usize] & bit) != 0 { p_got.set_bit(j, true); } }
            let p_exp = ps[lane] & ((U256::from(1u64) << 110) - U256::from(1u64));
            if p_got != p_exp { pd += 1; }
        }
        let ph = sim.phase.count_ones() as usize;
        eprintln!("[M] DIV_P0B_622 5STAGE_ROWA 64/64 SIM: val_bad={vb} r_bad={rb} anc={anc} pass={pd} ph_err={ph}");
        assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "post-RowA 64/64 sim FAILED!");
    }

    fn canonical_622_wires_n(n: usize) -> (Vec<u16>, Vec<u16>, Vec<u16>, Vec<u16>) {
        assert!(matches!(n, 127 | 128 | 129));
        let pass_len = 622 - 256 - 2 * n; // 112 / 110 / 108
        let r: Vec<u16> = (0..n as u16).collect();
        let clean: Vec<u16> = (n as u16..(2 * n) as u16).collect();
        let y: Vec<u16> = ((2 * n) as u16..(2 * n + 256) as u16).collect();
        let pass: Vec<u16> = ((2 * n + 256) as u16..622u16).collect();
        assert_eq!(pass.len(), pass_len);
        (r, y, clean, pass)
    }

    fn run_div_622_batch_n(n: usize, rows: &[Row], seed: &[u8]) -> (usize, usize, usize, usize, usize) {
        let (r_w, y_w, clean_w, pass_w) = canonical_622_wires_n(n);
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << (n - 1);
        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);

        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut h_sim = Shake256::default();
        h_sim.update(seed);
        h_sim.update(b"-sim");
        let mut xof_sim = h_sim.finalize_xof();

        let mut sim = Simulator::new(622, 65536, &mut xof_sim);
        let mut st = SimExecState::new();
        let mut exp_r = [U256::ZERO; 64];
        let mut exp_out = [U256::ZERO; 64];
        let mut init_pass = vec![0u64; pass_w.len()];

        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let (rv, yv) = loop {
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let mut rv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                if lane < 32 {
                    rv &= top_bit - U256::from(1u64); // Regime A: r < 2^{n-1}
                } else {
                    rv |= top_bit; // Regime B: r >= 2^{n-1}
                }
                let mut yv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % p;
                // Deterministic corner injections for Regime B m_fin = 1, 2, 3, 4, 6, r'=1, r'=2, Q_r top, even!
                if seed.ends_with(b"-clean-v1") {
                    match lane {
                        0 => { rv = U256::from(17u64); }
                        1 => { rv = U256::from(32u64); }
                        2 => { rv = (top_bit >> 1) + U256::from(19u64); }
                        3 => { rv = U256::from(3u64) * ((top_bit >> 2) + U256::from(7u64)); yv = (yv / U256::from(3u64)) * U256::from(3u64); }
                        32 => { rv = top_bit + U256::from(15u64); } // m=1 odd
                        33 => { rv = top_bit + U256::from(16u64); } // m=1 even t=4
                        34 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // m=2 g=2
                        35 => { rv = U256::from(3u64) * ((top_bit >> 1) - U256::from(5u64)); yv = (yv / U256::from(3u64)) * U256::from(3u64); } // m=3 g=3!
                        36 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // m=3 g=5
                        37 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(29u64)); yv = (yv / U256::from(9u64)) * U256::from(9u64); } // m=4 g=9
                        38 => { rv = top_bit + U256::from(12345u64); yv = ((yv >> 1usize) / rv) * rv; } // r'=1
                        39 => { rv = top_bit + U256::from(12346u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 1usize); } // r'=2
                        _ => {}
                    }
                }
                if rv >= U256::from(16u64) && yv < p - U256::from(3u64) * rv && yv >= rv * c_secp {
                    if (yv % rv).is_zero() && yv.bit(255) { continue; }
                    break (rv, yv);
                }
            };
            let out = mul_mod_p(yv, inv_mod_p(rv));
            exp_r[lane] = rv;
            exp_out[lane] = out;
            for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
            for j in 0..256 { if yv.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
        }
        for (i, &pw) in pass_w.iter().enumerate() {
            let mut b8 = [0u8; 8];
            xof.read(&mut b8);
            let m = u64::from_le_bytes(b8);
            init_pass[i] = m;
            sim.qubits[pw as usize] = m;
        }
        let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            op_buf.clear();
            for &r in chunk { op_buf.push(row_to_op(r)); }
            sim.apply_chunk(&mut st, op_buf.iter());
        }
        let (mut vb, mut rb) = (0, 0);
        for lane in 0..64 {
            let mut got_r = U256::ZERO;
            let mut got_y = U256::ZERO;
            for j in 0..n { if (sim.qubits[r_w[j] as usize] >> lane) & 1 != 0 { got_r.set_bit(j, true); } }
            for j in 0..256 { if (sim.qubits[y_w[j] as usize] >> lane) & 1 != 0 { got_y.set_bit(j, true); } }
            if got_y != exp_out[lane] {
                if vb < 12 { eprintln!("  [FAIL n={n}] lane={lane:2} r={:#x} r_ok={} ph={}", exp_r[lane], got_r == exp_r[lane], (sim.phase >> lane) & 1); }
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
    fn test_div_622_n127_n129_cert() {
        for n in [127usize, 129usize] {
            let (r_w, y_w, clean_w, pass_w) = canonical_622_wires_n(n);
            let (b, sc) = emit_div_622_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let cs = cuts::piece_stats(&b.rows);
            let max_q = cs.max_q.expect("non-empty div_622_n");
            assert!(max_q <= 621, "div_622_n(n={n}) max_q={max_q} > 621!");
            cuts::assert_no_cl0_clobber(cuts::PieceId::Patch(5), &b.rows, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
            for (name, ops, ccx) in &sc.stages {
                eprintln!("[M] DIV622_N{n}_STAGE {name:20}: ops={ops:10} ccx={ccx:9}");
            }
            let (vb, rb, anc, pd, ph) = run_div_622_batch_n(n, &b.rows, b"div-622-n-clean-v1");
            eprintln!(
                "[M] DIV_P0B_622_N{n} CLEAN 64/64: max_q={max_q} raw_ops={} raw_ccx={} val_bad={vb} r_bad={rb} anc={anc} pass={pd} ph_err={ph}",
                cs.ops, cs.ccx
            );
            assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "div_622_n(n={n}) clean 64/64 FAILED!");

            // Phase poison
            let (bp, _) = emit_div_622_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let (p_vb, p_rb, p_anc, p_pd, p_ph) = run_div_622_batch_n(n, &bp.rows, b"div-622-n-poison-v1");
            eprintln!("[M] DIV_P0B_622_N{n} PHASE-POISON: val_bad={p_vb} anc={p_anc} ph_err={p_ph}/64");
            assert_eq!((p_vb, p_rb, p_anc, p_pd), (0, 0, 0, 0));
            assert!(p_ph > 0, "n={n} phase poison MUST trigger!");

            // Value poison
            let mut v_rows = b.rows.clone();
            v_rows.push([6, y_w[0], NONE, NONE]);
            let (v_vb, _, _, _, _) = run_div_622_batch_n(n, &v_rows, b"div-622-n-valpoison-v1");
            eprintln!("[M] DIV_P0B_622_N{n} VALUE-POISON: val_bad={v_vb}/64");
            assert_eq!(v_vb, 64, "n={n} value poison MUST trigger!");

            // POST622 (StreamPostPass -> AlgebraSink -> TailSchnSwp -> OpFoldSink::new)
            {
                use crate::circuit::OperationType;
                use crate::point_add::cuts_628_wire::AlgebraSink;
                use crate::point_add::post_pass::{set_pp_ops_clean, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
                use crate::point_add::row_a_post::almond_post::OpFoldSink;
                set_pp_ops_clean(true);
                let mut prefix: Vec<Row> = Vec::with_capacity(512);
                for i in 0..256u16 { prefix.push([2, 0, i, NONE]); }
                for i in 0..256u16 { prefix.push([2, 1, 256 + i, NONE]); }
                let mut post_ops_cnt = 0usize;
                let mut post_ccx_cnt = 0usize;
                let mut post_max_q = 0u16;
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
                let final_body_ops = post_ops_cnt.saturating_sub(514);
                eprintln!(
                    "[M] DIV_P0B_622_N{n} POST622_NO_ROWA: post_ops={final_body_ops} post_ccx={post_ccx_cnt} post_max_q={post_max_q}"
                );
                assert!(post_max_q <= 621, "n={n} POST622 max_q={post_max_q} > 621!");
            }
        }
    }

    #[test]
    fn test_div_622_n127_n129_4096_shots() {
        for n in [127usize, 129usize] {
            let (r_w, y_w, clean_w, pass_w) = canonical_622_wires_n(n);
            let (b, _) = emit_div_622_n(&r_w, &y_w, &clean_w, &pass_w, 60_000);
            let cs = cuts::piece_stats(&b.rows);
            let max_q = cs.max_q.expect("non-empty div_622_n");
            assert!(max_q <= 621);
            let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0, 0, 0, 0, 0);
            for batch in 0..64usize {
                let tag = format!("div-622-n{n}-4096-b{batch:03}");
                let (vb, rb, anc, pd, ph) = run_div_622_batch_n(n, &b.rows, tag.as_bytes());
                tvb += vb;
                trb += rb;
                tanc += anc;
                tpd += pd;
                tph += ph;
            }
            eprintln!(
                "[M] DIV_P0B_622_N{n} 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} val_bad={tvb}/4096 r_bad={trb} anc_dirty={tanc} pass_dirty={tpd} ph_err={tph}",
                cs.ops, cs.ccx
            );
            assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0), "div_622_n(n={n}) 4096-shot FAILED!");
        }
    }
}
