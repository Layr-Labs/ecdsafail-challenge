//! Certified 0-clean-ancilla, dirty-borrowed-ancilla ripple-carry comparators
//! (`a < const`, `a < b`) and constant/register adders (`a += const`, `a += b mod 2^n`,
//! `a += const mod r_odd`) for `n = 115..=256`.
//!
//! Every primitive uses **`clean_anc = 0`** and restores EVERY borrowed dirty qubit
//! bit-exact and phase-exact (`phase = 0`) for arbitrary non-zero dirty initial state.

use crate::point_add::dirty_lib::dirty_mcx::{mcx_dirty, zero_test_dirty};
use crate::point_add::dirty_lib::{disjoint_pool, DirtyBuilder, U256};

// =========================================================================
// 1. 0-CLEAN TTK REGISTER ADDERS & COMPARATORS (`a + b`, `a - b`, `a < b`)
// =========================================================================

/// Uncontrolled TTK ripple adder: `b <- (b + a) mod 2^n`, optional `cout ^= [b_old + a >= 2^n]`.
/// `clean_anc = 0`, `dirty_anc = 0`, `2n - 1` CCX (`2n` with `cout`).
pub fn ttk_add(b: &mut DirtyBuilder, a: &[u16], dst: &[u16], cout: Option<u16>) {
    let n = a.len();
    assert_eq!(n, dst.len());
    if n == 0 {
        return;
    }
    if n == 1 {
        if let Some(co) = cout {
            b.ccx(a[0], dst[0], co);
        }
        b.cx(a[0], dst[0]);
        return;
    }
    for i in 1..n {
        b.cx(a[i], dst[i]);
    }
    if let Some(co) = cout {
        b.cx(a[n - 1], co);
    }
    for i in (1..=n - 2).rev() {
        b.cx(a[i], a[i + 1]);
    }
    for i in 0..n - 1 {
        b.ccx(dst[i], a[i], a[i + 1]);
    }
    if let Some(co) = cout {
        b.ccx(dst[n - 1], a[n - 1], co);
    }
    b.cx(a[n - 1], dst[n - 1]);
    for i in (0..=n - 2).rev() {
        b.ccx(dst[i], a[i], a[i + 1]);
        b.cx(a[i], dst[i]);
    }
    for i in 1..n - 1 {
        b.cx(a[i], a[i + 1]);
    }
    for i in 1..n {
        b.cx(a[i], dst[i]);
    }
}

/// Uncontrolled TTK ripple subtractor: `dst <- (dst - a) mod 2^n`, optional `bout ^= [dst_old < a]`.
/// `clean_anc = 0`, `dirty_anc = 0`.
pub fn ttk_sub(b: &mut DirtyBuilder, a: &[u16], dst: &[u16], bout: Option<u16>) {
    b.xs(dst);
    ttk_add(b, a, dst, bout);
    b.xs(dst);
}

/// Controlled TTK ripple adder: `if all(ctrls): dst <- (dst + a) mod 2^n`, optional `cout ^= all(ctrls) & [dst_old + a >= 2^n]`.
/// `clean_anc = 0`:
/// - `ctrls.len() == 0`: `2n` CCX, `0` dirty
/// - `ctrls.len() == 1`: `3n` CCX, `0` dirty (or `1` dirty for `cout`)
/// - `ctrls.len() >= 2`: single-toggle-per-word `d & !a[i]` echo (`4n + O(k)` CCX, `1` dirty wire `d`!).
pub fn add_reg_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    dst: &[u16],
    cout: Option<u16>,
    dirty_pool: &[u16],
) {
    if ctrls.is_empty() {
        ttk_add(b, a, dst, cout);
        return;
    }
    let n = a.len();
    assert_eq!(n, dst.len());
    if n == 0 {
        return;
    }
    let ex_co: Vec<u16> = cout.into_iter().collect();
    let pool = disjoint_pool(dirty_pool, &[ctrls, a, dst, &ex_co]);

    if n == 1 {
        if let Some(co) = cout {
            let mut cc = Vec::with_capacity(ctrls.len() + 2);
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            cc.push(dst[0]);
            mcx_dirty(b, &cc, co, &pool);
        }
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        cc.push(a[0]);
        mcx_dirty(b, &cc, dst[0], &pool);
        return;
    }

    if ctrls.len() == 1 {
        let c = ctrls[0];
        for i in 1..n {
            b.cx(a[i], dst[i]);
        }
        if let Some(co) = cout {
            b.ccx(c, a[n - 1], co);
        }
        for i in (1..=n - 2).rev() {
            b.cx(a[i], a[i + 1]);
        }
        for i in 0..n - 1 {
            b.ccx(dst[i], a[i], a[i + 1]);
        }
        if let Some(co) = cout {
            let mut cc = [c, dst[n - 1], a[n - 1]];
            let _ = &mut cc;
            // Borrow a[0] (guaranteed disjoint from c, dst[n-1], a[n-1], co since n >= 2) if pool is empty!
            let d_co = if !pool.is_empty() { pool[0] } else { a[0] };
            mcx_dirty(b, &[c, dst[n - 1], a[n - 1]], co, &[d_co]);
        }
        b.ccx(c, a[n - 1], dst[n - 1]);
        for i in (0..=n - 2).rev() {
            b.ccx(dst[i], a[i], a[i + 1]);
            b.ccx(c, a[i], dst[i]);
        }
        for i in 1..n - 1 {
            b.cx(a[i], a[i + 1]);
        }
        for i in 1..n {
            b.cx(a[i], dst[i]);
        }
        return;
    }

    // ctrls.len() >= 2: 1-toggle-per-word dirty echo (`d & !a[i]` pre-mask leaves `dst[i] & a[i]` invariant!).
    assert!(!pool.is_empty(), "add_reg_dirty(k>=2) needs >= 1 disjoint dirty wire");
    let d = pool[0];
    let sp = &pool[1..];
    let k = n - 1;
    for i in 1..n {
        b.cx(a[i], dst[i]);
    }
    if let Some(co) = cout {
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        cc.push(a[k]);
        let mut p2 = sp.to_vec();
        p2.push(d);
        p2.extend_from_slice(&a[..k]);
        mcx_dirty(b, &cc, co, &p2);
    }
    for i in (1..k).rev() {
        b.cx(a[i], a[i + 1]);
    }
    for i in 0..k {
        b.ccx(dst[i], a[i], a[i + 1]);
    }
    if let Some(co) = cout {
        let mut cc = Vec::with_capacity(ctrls.len() + 2);
        cc.extend_from_slice(ctrls);
        cc.push(a[k]);
        cc.push(dst[k]);
        let mut p2 = sp.to_vec();
        p2.push(d);
        p2.extend_from_slice(&a[..k]);
        mcx_dirty(b, &cc, co, &p2);
    }
    for i in 0..n {
        b.ccx(d, a[i], dst[i]);
        b.cx(d, dst[i]);
    }
    // Borrow `a` + `dst` + `sp` if needed for mcx_dirty(ctrls -> d)
    let mut p_mcx = Vec::with_capacity(sp.len() + 2 * n);
    p_mcx.extend_from_slice(sp);
    p_mcx.extend_from_slice(a);
    p_mcx.extend_from_slice(dst);
    mcx_dirty(b, ctrls, d, &p_mcx);
    b.ccx(d, a[k], dst[k]);
    for i in (0..k).rev() {
        b.ccx(dst[i], a[i], a[i + 1]);
        b.ccx(d, a[i], dst[i]);
    }
    mcx_dirty(b, ctrls, d, &p_mcx);
    for i in 1..k {
        b.cx(a[i], a[i + 1]);
    }
    for &v in dst {
        b.cx(d, v);
    }
    for i in 1..n {
        b.cx(a[i], dst[i]);
    }
}

/// Controlled TTK ripple subtractor: `if all(ctrls): dst <- (dst - a) mod 2^n`, optional `bout ^= all(ctrls) & [dst_old < a]`.
pub fn sub_reg_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    dst: &[u16],
    bout: Option<u16>,
    dirty_pool: &[u16],
) {
    b.xs(dst);
    add_reg_dirty(b, ctrls, a, dst, bout, dirty_pool);
    b.xs(dst);
}

/// Register comparator: `tgt ^= all(ctrls) & [a < b_reg]` (`0` clean wires, `2n + O(k)` CCX).
pub fn cmp_lt_reg_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    b_reg: &[u16],
    tgt: u16,
    dirty_pool: &[u16],
) {
    let n = a.len();
    assert_eq!(n, b_reg.len());
    if n == 0 {
        return;
    }
    // [a < b_reg] == [b_reg > a] == carry_out((~a) + b_reg)
    let mut pool = disjoint_pool(dirty_pool, &[ctrls, a, b_reg, &[tgt]]);
    b.xs(a);
    if n == 1 {
        let mut cc = Vec::with_capacity(ctrls.len() + 2);
        cc.extend_from_slice(ctrls);
        cc.push(b_reg[0]);
        cc.push(a[0]);
        mcx_dirty(b, &cc, tgt, &pool);
        b.x(a[0]);
        return;
    }
    for i in 1..n {
        b.cx(b_reg[i], a[i]);
    }
    // We can safely borrow b_reg[..n-1] and a[..n-1] as extra dirty wires for the apex MCX!
    pool.extend_from_slice(&b_reg[..n - 1]);
    pool.extend_from_slice(&a[..n - 1]);
    {
        let mut c1 = Vec::with_capacity(ctrls.len() + 1);
        c1.extend_from_slice(ctrls);
        c1.push(b_reg[n - 1]);
        mcx_dirty(b, &c1, tgt, &pool);
    }
    for i in (1..=n - 2).rev() {
        b.cx(b_reg[i], b_reg[i + 1]);
    }
    for i in 0..n - 1 {
        b.ccx(a[i], b_reg[i], b_reg[i + 1]);
    }
    {
        let mut c2 = Vec::with_capacity(ctrls.len() + 2);
        c2.extend_from_slice(ctrls);
        c2.push(a[n - 1]);
        c2.push(b_reg[n - 1]);
        mcx_dirty(b, &c2, tgt, &pool);
    }
    for i in (0..=n - 2).rev() {
        b.ccx(a[i], b_reg[i], b_reg[i + 1]);
    }
    for i in 1..n - 1 {
        b.cx(b_reg[i], b_reg[i + 1]);
    }
    for i in 1..n {
        b.cx(b_reg[i], a[i]);
    }
    b.xs(a);
}

// =========================================================================
// 2. 0-CLEAN DIRTY-ANCILLA CONSTANT COMPARATOR (`a + C >= 2^n`, `a < C`)
// =========================================================================

/// Forward half of the affine dirty carry ladder for `carry(a + c_add >= 2^n)`:
/// Given `c_add` (with `c_add[0] == 1` after trimming trailing zero bits!), `a[0..m]` (`m >= 2`),
/// and `m - 1` dirty wires `g[0..m-1]`:
/// Maps `(g[k], tgt) -> (g[k] ^ c_{k+1}, tgt ^ all(ctrls) & c_m)` in `2m - 2` CCX (`0` clean wires!).
/// Calling `b.reverse(...)` on this exact function BOTH uncomputes `g` back to `g_0` AND toggles `tgt` a second time!
fn carry_const_half_ladder(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    c_add: &U256,
    bit_off: usize,
    tgt: u16,
    g: &[u16],
    extra_pool: &[u16],
) {
    let m = a.len();
    debug_assert!(m >= 2 && g.len() >= m - 1);
    debug_assert!(c_add.bit(bit_off), "caller must trim trailing zero bits of c_add");
    let g = &g[..m - 1];

    // Toggle P_i: when C_i = 0, P_i = a[i]; when C_i = 1, P_i = !a[i] and G_i = a[i].
    // Flip a[i] for all i >= 1 where C_i == 1 so P_i is uniformly active-high on a[i] during CCX!
    // (Note: at i = 0, C_0 == 1 => c_1 = a[0], so g[0] ^= a[0].)
    let mut apex_pool = Vec::with_capacity(extra_pool.len() + m);
    apex_pool.extend_from_slice(extra_pool);
    apex_pool.extend_from_slice(&a[..m - 1]);
    apex_pool.extend_from_slice(&g[..m - 2]);

    let toggle_apex = |b: &mut DirtyBuilder| {
        if c_add.bit(bit_off + m - 1) {
            b.x(a[m - 1]);
        }
        let mut cc = Vec::with_capacity(ctrls.len() + 2);
        cc.extend_from_slice(ctrls);
        cc.push(a[m - 1]);
        cc.push(g[m - 2]);
        mcx_dirty(b, &cc, tgt, &apex_pool);
        if c_add.bit(bit_off + m - 1) {
            b.x(a[m - 1]);
        }
    };

    // Step A: top-down sweep on tgt and g[m-2..1]
    toggle_apex(b);
    for i in 1..m - 1 {
        if c_add.bit(bit_off + i) {
            b.x(a[i]);
        }
    }
    for i in (1..m - 1).rev() {
        b.ccx(a[i], g[i - 1], g[i]);
    }
    for i in 1..m - 1 {
        if c_add.bit(bit_off + i) {
            b.x(a[i]);
        }
    }

    // Step B: inject G_i = a[i] for all i in 0..m-1 with C_i == 1
    b.cx(a[0], g[0]); // C_0 == 1 guaranteed
    for i in 1..m - 1 {
        if c_add.bit(bit_off + i) {
            b.cx(a[i], g[i]);
        }
    }

    // Step C: bottom-up sweep on g[1..m-1] + tgt apex + G_{m-1}
    for i in 1..m - 1 {
        if c_add.bit(bit_off + i) {
            b.x(a[i]);
        }
    }
    for i in 1..m - 1 {
        b.ccx(a[i], g[i - 1], g[i]);
    }
    for i in 1..m - 1 {
        if c_add.bit(bit_off + i) {
            b.x(a[i]);
        }
    }
    toggle_apex(b);
    if c_add.bit(bit_off + m - 1) {
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        cc.push(a[m - 1]);
        mcx_dirty(b, &cc, tgt, &apex_pool);
    }
}

/// Exact 0-clean dirty-ancilla carry-out comparator:
/// `tgt ^= all(ctrls) & [a + c_add >= 2^n]` (where `0 <= c_add < 2^n`).
/// - Automatically trims trailing zero bits of `c_add` (`ctz` shortcut!).
/// - Uses `m - 1` dirty wires from `dirty_pool` (`4(m) - 6` CCX for `ctrls.is_empty()`),
///   OR falls back to recursive 2-half dirty carry using as few as **`1` dirty wire** (`O(n log n)`) if `dirty_pool.len() < m - 1`!
pub fn carry_add_const_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    c_add: &U256,
    tgt: u16,
    dirty_pool: &[u16],
) {
    let n = a.len();
    if n == 0 {
        return;
    }
    let c_masked = c_add.mask_bits(n);
    // Find first set bit (ctz)
    let mut ctz = 0usize;
    while ctz < n && !c_masked.bit(ctz) {
        ctz += 1;
    }
    if ctz == n {
        // c_add == 0 -> a + 0 < 2^n always
        return;
    }
    let a_eff = &a[ctz..n];
    let m = a_eff.len();
    let mut pool = disjoint_pool(dirty_pool, &[ctrls, a_eff, &[tgt]]);
    // Trimmed low bits a[0..ctz] are completely untouched and can serve as dirty wires!
    pool.extend_from_slice(&a[..ctz]);

    if m == 1 {
        // c_add == 2^{n-1}: carry out iff a[n-1] == 1
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        cc.push(a_eff[0]);
        mcx_dirty(b, &cc, tgt, &pool);
        return;
    }

    if pool.len() >= m - 1 {
        let g = &pool[..m - 1];
        let extra = &pool[m - 1..];
        carry_const_half_ladder(b, ctrls, a_eff, &c_masked, ctz, tgt, g, extra);
        // Step D: uncompute g[0..m-1] back to g_0 WITHOUT touching tgt!
        for i in 1..m - 1 {
            if c_masked.bit(ctz + i) {
                b.x(a_eff[i]);
            }
        }
        for i in (1..m - 1).rev() {
            b.ccx(a_eff[i], g[i - 1], g[i]);
        }
        for i in 1..m - 1 {
            if c_masked.bit(ctz + i) {
                b.x(a_eff[i]);
            }
        }
        b.cx(a_eff[0], g[0]);
        for i in 1..m - 1 {
            if c_masked.bit(ctz + i) {
                b.cx(a_eff[i], g[i]);
            }
        }
        for i in 1..m - 1 {
            if c_masked.bit(ctz + i) {
                b.x(a_eff[i]);
            }
        }
        for i in 1..m - 1 {
            b.ccx(a_eff[i], g[i - 1], g[i]);
        }
        for i in 1..m - 1 {
            if c_masked.bit(ctz + i) {
                b.x(a_eff[i]);
            }
        }
        return;
    }

    // Tight-dirty fallback (`1 <= pool.len() < m - 1`): split `a_eff` into `(lo, hi)` of size `(L, H)` with `L = m / 2`.
    // Carry out of `a_eff + c_eff` = `carry(hi + c_hi) ^ (all_prop(hi) & carry(lo + c_lo))`?
    // Even simpler: compute `d ^= carry(lo + c_lo)` borrowing `hi` (H >= L - 1!), then `carry([d, hi] + [1, c_hi])` borrowing `lo`!
    assert!(!pool.is_empty(), "carry_add_const_dirty requires >= 1 disjoint dirty wire");
    let d = pool[0];
    let left_n = m / 2;
    let right_n = m - left_n;
    let lo = &a_eff[..left_n];
    let hi = &a_eff[left_n..];
    // Extract c_lo (width left_n) and c_hi (width right_n)
    let mut c_lo = U256::ZERO;
    for i in 0..left_n {
        if c_masked.bit(ctz + i) { c_lo.set_bit(i, true); }
    }
    // Build [d, hi] with constant `c_hi_ext = 2 * c_hi + 1` (carry-in bit = d!)
    // Since d is dirty (`d_0`), carry_out(hi + c_hi + d) =
    //   carry_out(hi + c_hi + 0) ^ (d & (carry_out(hi + c_hi + 1) ^ carry_out(hi + c_hi + 0)))
    // Wait: carry_out(hi + c_hi + 1) ^ carry_out(hi + c_hi + 0) == [hi + c_hi == 2^H - 1] == [hi == ~c_hi]!!
    // THAT'S ONE SINGLE `mcx_dirty`!!
    // CHECK THAT IDENTITY!!
    //   carry_out(a_eff + c_eff) = carry_out(hi + c_hi) ^ ([hi == ~c_hi] & carry_out(lo + c_lo))!!
    // Verify:
    // - If hi + c_hi >= 2^H: carry_out(a_eff + c_eff) == 1 (and hi != ~c_hi so 1 ^ 0 = 1) ✓
    // - If hi + c_hi <= 2^H - 2: carry_out(a_eff + c_eff) == 0 (and hi != ~c_hi so 0 ^ 0 = 0) ✓
    // - If hi + c_hi == 2^H - 1 (i.e. hi == ~c_hi): carry_out(a_eff + c_eff) == carry_out(lo + c_lo) (0 ^ 1&c_lo = c_lo) ✓!!
    // NO NESTED CARRY NEEDED AT ALL — JUST 1 `carry_hi` + 2 `mcx_dirty([ctrls, hi==~c_hi, d] -> tgt)` + 2 `carry_lo(-> d)`!!
    let mut hi_pool = Vec::with_capacity(pool.len() + left_n);
    hi_pool.extend_from_slice(&pool);
    hi_pool.extend_from_slice(lo);

    let mut c_hi = U256::ZERO;
    for i in 0..right_n {
        if c_masked.bit(ctz + left_n + i) { c_hi.set_bit(i, true); }
    }
    // 1. tgt ^= all(ctrls) & carry(hi + c_hi) (borrows lo!)
    carry_add_const_dirty(b, ctrls, hi, &c_hi, tgt, &hi_pool);

    // 2. tgt ^= all(ctrls) & [hi == ~c_hi] & carry(lo + c_lo) using dirty wire `d`!
    let mut lo_pool = Vec::with_capacity(pool.len() + right_n);
    lo_pool.extend_from_slice(&pool[1..]);
    lo_pool.extend_from_slice(hi);
    lo_pool.push(tgt);

    let toggle_hi_eq = |b: &mut DirtyBuilder| {
        for i in 0..right_n {
            if c_hi.bit(i) { b.x(hi[i]); } // match hi[i] == !c_hi[i]
        }
        let mut cc = Vec::with_capacity(ctrls.len() + right_n + 1);
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(hi);
        cc.push(d);
        let mut p_eq = Vec::with_capacity(pool.len() + left_n);
        p_eq.extend_from_slice(&pool[1..]);
        p_eq.extend_from_slice(lo);
        mcx_dirty(b, &cc, tgt, &p_eq);
        for i in 0..right_n {
            if c_hi.bit(i) { b.x(hi[i]); }
        }
    };

    toggle_hi_eq(b);
    carry_add_const_dirty(b, &[], lo, &c_lo, d, &lo_pool);
    toggle_hi_eq(b);
    carry_add_const_dirty(b, &[], lo, &c_lo, d, &lo_pool);
}

/// Exact 0-clean dirty-ancilla less-than-constant comparator:
/// `tgt ^= all(ctrls) & [a < c_val]` for `0 <= c_val <= 2^n` (`n = a.len()`).
/// - `c_val == 0`: no-op (`a < 0` is always false).
/// - `c_val >= 2^n`: `mcx_dirty(ctrls, tgt)`.
/// - `0 < c_val < 2^n`: `[a < c_val]` == `!(a + (2^n - c_val) >= 2^n)`.
///   Notice: `a < c_val` <=> `(~a) + c_val >= 2^n`!! (CHECK: `2^n - 1 - a + c_val >= 2^n` <=> `c_val - 1 >= a` <=> `a < c_val`!!)
///   Using `(~a) + c_val >= 2^n` directly avoids even subtracting `c_val` from `2^n`, AND directly inherits `ctz(c_val)`!!
pub fn cmp_lt_const_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    c_val: &U256,
    tgt: u16,
    dirty_pool: &[u16],
) {
    let n = a.len();
    if n == 0 {
        return;
    }
    let masked = c_val.mask_bits(n);
    if masked != *c_val {
        // c_val >= 2^n -> a < c_val is always true
        mcx_dirty(b, ctrls, tgt, dirty_pool);
        return;
    }
    if masked == U256::ZERO {
        return;
    }
    b.xs(a);
    carry_add_const_dirty(b, ctrls, a, &masked, tgt, dirty_pool);
    b.xs(a);
}

// =========================================================================
// 3. 0-CLEAN DIRTY-ANCILLA INCREMENT / DECREMENT & GENERAL CONSTANT ADDER
// =========================================================================

/// Exact 0-clean dirty-ancilla decrement: `if all(ctrls): a <- (a - 1) mod 2^m`,
/// optional `bout ^= all(ctrls) & [a_old == 0]`.
/// Uses Gidney's `a + g + ~g = a - 1 mod 2^m` (`4m` CCX for unctrl, `4(m+1)` CCX for 1-ctrl via `[c, a]`).
pub fn dec_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    bout: Option<u16>,
    dirty_pool: &[u16],
) {
    let m = a.len();
    if m == 0 {
        if let Some(bo) = bout {
            mcx_dirty(b, ctrls, bo, dirty_pool);
        }
        return;
    }
    let ex_bo: Vec<u16> = bout.into_iter().collect();
    let pool = disjoint_pool(dirty_pool, &[ctrls, a, &ex_bo]);

    if m <= 3 {
        if let Some(bo) = bout {
            zero_test_dirty(b, ctrls, a, bo, &pool);
        }
        b.xs(a);
        for i in (0..m).rev() {
            let mut cc = Vec::with_capacity(ctrls.len() + i);
            cc.extend_from_slice(ctrls);
            cc.extend_from_slice(&a[..i]);
            let mut p2 = pool.clone();
            p2.extend_from_slice(&a[i + 1..]);
            mcx_dirty(b, &cc, a[i], &p2);
        }
        b.xs(a);
        return;
    }

    // Fast path 1: uncontrolled `m`-bit decrement using `m` dirty wires (`4m` CCX!)
    if ctrls.is_empty() && pool.len() >= m {
        let g = &pool[..m];
        if let Some(bo) = bout {
            zero_test_dirty(b, &[], a, bo, &pool);
        }
        ttk_add(b, g, a, None);
        b.xs(g);
        ttk_add(b, g, a, None);
        b.xs(g);
        return;
    }

    // Fast path 2: 1-control decrement with `bout == None` and `m + 1` dirty wires:
    // 1-bit-wider `[c, a]` trick (`4(m+1)` CCX, ZERO controlled adders!)
    if ctrls.len() == 1 && bout.is_none() && pool.len() >= m + 1 {
        let c = ctrls[0];
        let g = &pool[..m + 1];
        let mut ca = Vec::with_capacity(m + 1);
        ca.push(c);
        ca.extend_from_slice(a);
        b.x(c);
        ttk_add(b, g, &ca, None);
        b.xs(g);
        ttk_add(b, g, &ca, None);
        b.xs(g);
        // Note: `c` flipped twice (`!c - 1` -> `c`), check:
        //   c=0 -> bit0=1 -> (2a+1) - 1 = 2a + 0 -> bit0=0 (= c!)
        //   c=1 -> bit0=0 -> (2a+0) - 1 = 2(a-1) + 1 -> bit0=1 (= c!)
        // So `c` is ALREADY restored after the 2nd ttk_add!
        return;
    }

    // Fast path 3: general `ctrls` with `>= m` dirty wires -> `add_reg_dirty(g, a); xs(g); add_reg_dirty(g, a); xs(g)`
    if pool.len() >= m {
        let g = &pool[..m];
        let rem = &pool[m..];
        if let Some(bo) = bout {
            zero_test_dirty(b, ctrls, a, bo, &pool);
        }
        if ctrls.len() >= 2 && !rem.is_empty() {
            // Collapse `ctrls` into dirty toggle `d = rem[0]` via `ctrl_dec_via_dirty_toggle`!
            let d = rem[0];
            let p_d = &rem[1..];
            for &q in a { b.cx(d, q); }
            let mut p_mcx = Vec::with_capacity(p_d.len() + m);
            p_mcx.extend_from_slice(p_d);
            p_mcx.extend_from_slice(g);
            mcx_dirty(b, ctrls, d, &p_mcx);
            // 1-ctrl dec on `[d, a]` using `g` + `a`? Need `m+1` dirty wires; if `p_d` has 1 wire use fast path 2!
            let mut g_ext = Vec::with_capacity(m + 1);
            g_ext.extend_from_slice(g);
            if !p_d.is_empty() {
                g_ext.push(p_d[0]);
            }
            dec_dirty(b, &[d], a, None, &g_ext);
            mcx_dirty(b, ctrls, d, &p_mcx);
            inc_dirty(b, &[d], a, None, &g_ext);
            for &q in a { b.cx(d, q); }
        } else {
            add_reg_dirty(b, ctrls, g, a, None, rem);
            b.xs(g);
            add_reg_dirty(b, ctrls, g, a, None, rem);
            b.xs(g);
        }
        return;
    }

    // Fallback when `pool.len() < m` (even as few as 1 dirty wire!): split `a` into `(lo, hi)`!
    if let Some(bo) = bout {
        zero_test_dirty(b, ctrls, a, bo, &pool);
    }
    let half = m / 2;
    let lo = &a[..half];
    let hi = &a[half..];
    // Dec `hi` iff `all(ctrls) & [lo == 0]`, then dec `lo` iff `all(ctrls)`.
    let mut p_hi = pool.clone();
    p_hi.extend_from_slice(lo);
    let mut p_lo = pool.clone();
    p_lo.extend_from_slice(hi);
    // Use dirty wire `d` (pool[0]) if ctrls.len() + lo.len() is large, or pass direct!
    if !pool.is_empty() && hi.len() >= 4 {
        let d = pool[0];
        let mut p_d = Vec::with_capacity(pool.len() + half);
        p_d.extend_from_slice(&pool[1..]);
        p_d.extend_from_slice(lo);
        for &q in hi { b.cx(d, q); }
        zero_test_dirty(b, ctrls, lo, d, &pool[1..]);
        dec_dirty(b, &[d], hi, None, &p_d);
        zero_test_dirty(b, ctrls, lo, d, &pool[1..]);
        inc_dirty(b, &[d], hi, None, &p_d);
        for &q in hi { b.cx(d, q); }
    } else {
        b.xs(lo);
        let mut cc = Vec::with_capacity(ctrls.len() + half);
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(lo);
        dec_dirty(b, &cc, hi, None, &pool);
        b.xs(lo);
    }
    dec_dirty(b, ctrls, lo, None, &p_lo);
}

/// Exact 0-clean dirty-ancilla increment: `if all(ctrls): a <- (a + 1) mod 2^m`,
/// optional `cout ^= all(ctrls) & [a_old == 2^m - 1]`.
pub fn inc_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    cout: Option<u16>,
    dirty_pool: &[u16],
) {
    b.xs(a);
    dec_dirty(b, ctrls, a, cout, dirty_pool);
    b.xs(a);
}

/// Helper: compute NAF (Non-Adjacent Form) terms `(bit_pos, is_neg)` for `c` mod `2^n`.
fn naf_terms(c: &U256, n: usize) -> Vec<(usize, bool)> {
    let mut rem = c.mask_bits(n);
    let mut terms = Vec::new();
    let mut i = 0usize;
    while i < n {
        if rem.bit(i) {
            if i + 1 < n && rem.bit(i + 1) {
                // -2^i and add 2^i to rem
                terms.push((i, true));
                let mut add = U256::ZERO;
                add.set_bit(i, true);
                rem = rem.add_mod_2n(&add, n).0;
            } else {
                terms.push((i, false));
                rem.set_bit(i, false);
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    terms
}

/// Uncontrolled exact 0-clean dirty-ancilla constant adder `a <- (a + c_val) mod 2^n`.
/// Uses:
/// 1. `n <= 4`: direct tiny exact cascade.
/// 2. Low-NAF fast path when NAF `inc_dirty`/`dec_dirty` is cheaper than divide-and-conquer
///    (e.g., secp256k1 `C = 2^32 + 977` has only 5 NAF terms!).
/// 3. **Fused-Carry Asymmetric Divide-and-Conquer** (`4L + 8H` CCX/split when `>= L` external dirty wires
///    are available — e.g. borrowed from idle `y(256)` — cutting HRS2017 CCX by ~28%!),
///    or 1-dirty-wire HRS2017 divide-and-conquer when only 1 dirty wire is available!
pub fn add_const_unctrl_dirty(
    b: &mut DirtyBuilder,
    a: &[u16],
    c_val: &U256,
    dirty_pool: &[u16],
) {
    let n = a.len();
    if n == 0 {
        return;
    }
    let c = c_val.mask_bits(n);
    // Trim trailing zero bits of c (no-op on low bits!)
    let mut ctz = 0usize;
    while ctz < n && !c.bit(ctz) {
        ctz += 1;
    }
    if ctz == n {
        return;
    }
    if ctz > 0 {
        let mut c_sh = U256::ZERO;
        for i in ctz..n {
            if c.bit(i) { c_sh.set_bit(i - ctz, true); }
        }
        let mut p2 = disjoint_pool(dirty_pool, &[&a[ctz..n]]);
        p2.extend_from_slice(&a[..ctz]);
        add_const_unctrl_dirty(b, &a[ctz..n], &c_sh, &p2);
        return;
    }

    let pool = disjoint_pool(dirty_pool, &[a]);

    // Base case: tiny n <= 3
    if n <= 3 {
        let mut val = c.0[0] as usize;
        for i in (0..n).rev() {
            if (val >> i) & 1 != 0 {
                inc_dirty(b, &[], &a[i..n], None, &pool);
                val ^= 1 << i;
            }
        }
        return;
    }

    // Check low-NAF fast path (exact cost: 4 * sum(n - pos))
    let naf = naf_terms(&c, n);
    let naf_ccx: usize = naf.iter().map(|&(pos, _)| 4 * (n - pos)).sum();
    let dnc_est: usize = (6 * n * (64 - (n as u64).leading_zeros() as usize)).max(16);
    if naf.len() <= 2 || (pool.len() >= n && naf_ccx <= dnc_est) {
        for &(pos, is_neg) in &naf {
            let mut p_suf = pool.clone();
            p_suf.extend_from_slice(&a[..pos]);
            if is_neg {
                dec_dirty(b, &[], &a[pos..n], None, &p_suf);
            } else {
                inc_dirty(b, &[], &a[pos..n], None, &p_suf);
            }
        }
        return;
    }

    assert!(!pool.is_empty(), "add_const_unctrl_dirty(n={}) needs >= 1 disjoint dirty wire", n);

    // Choose optimal split `(L, H)` (`L + H = n`):
    // - If `pool.len() >= L` (fused half-carry into external dirty wires + reverse!), we need `L >= H + 1` so `lo` has enough
    //   dirty wires (`>= H + 1`) for the 1-ctrl `inc_dirty(&[d], hi)` (`4(H+1)` CCX), AND `pool.len() - 1 >= L - 1` (`pool.len() >= L`)
    //   for the fused carry ladder (`2L` fwd + `2L` rev = `4L` CCX TOTAL!).
    //   Optimal ratio `L ~ 0.62 * n` minimizes `(4L + 8H) / H(L/n)`!
    let (left_n, use_fused) = if pool.len() >= (n * 3 + 4) / 5 && n >= 6 {
        let l = ((n * 3) / 5).max((n / 2) + 1).min(n - 2).min(pool.len());
        (l, true)
    } else if pool.len() >= (n / 2) + 1 && n >= 6 {
        let l = (n / 2) + 1;
        (l, l <= pool.len() && l < n)
    } else {
        (n / 2, false)
    };
    let right_n = n - left_n;
    let lo = &a[..left_n];
    let hi = &a[left_n..];

    let mut c_lo = U256::ZERO;
    for i in 0..left_n {
        if c.bit(i) { c_lo.set_bit(i, true); }
    }
    let mut c_hi = U256::ZERO;
    for i in 0..right_n {
        if c.bit(left_n + i) { c_hi.set_bit(i, true); }
    }

    let d = pool[0];
    let ext = &pool[1..];

    // Step 1: Propagate carry from `lo + c_lo` into `hi` using dirty toggle `d`:
    //   CX(d, hi); d ^= carry(lo, c_lo); if d: hi += 1; d ^= carry(lo, c_lo); if d: hi -= 1; CX(d, hi)
    // Notice `c_lo.bit(0) == 1` (trailing zeros were trimmed!).
    if use_fused && left_n >= 2 && ext.len() >= left_n - 1 {
        let g = &ext[..left_n - 1];
        let g_extra = &ext[left_n - 1..];
        let mut hi_inc_pool = Vec::with_capacity(left_n + g_extra.len());
        hi_inc_pool.extend_from_slice(lo);
        hi_inc_pool.extend_from_slice(g_extra);

        for &q in hi { b.cx(d, q); }
        // Fused forward half-carry: d -> d ^ carry, g -> g ^ carries (`2L - 2` CCX!)
        carry_const_half_ladder(b, &[], lo, &c_lo, 0, d, g, g_extra);
        // `if d: hi += 1` (does NOT touch `g` or leave `lo` mutated!)
        inc_dirty(b, &[d], hi, None, &hi_inc_pool);
        // Exact reverse of forward half-carry: BOTH uncomputes `g -> g_0` AND toggles `d -> d_0` (`2L - 2` CCX!)
        b.reverse(|b| carry_const_half_ladder(b, &[], lo, &c_lo, 0, d, g, g_extra));
        // `if d: hi -= 1`
        dec_dirty(b, &[d], hi, None, &hi_inc_pool);
        for &q in hi { b.cx(d, q); }
    } else {
        // 1-dirty-wire HRS2017 fallback (borrows `hi` for carry, `lo` for inc/dec!)
        let mut carry_pool = Vec::with_capacity(ext.len() + right_n);
        carry_pool.extend_from_slice(ext);
        carry_pool.extend_from_slice(hi);

        let mut inc_pool = Vec::with_capacity(ext.len() + left_n);
        inc_pool.extend_from_slice(ext);
        inc_pool.extend_from_slice(lo);

        for &q in hi { b.cx(d, q); }
        carry_add_const_dirty(b, &[], lo, &c_lo, d, &carry_pool);
        inc_dirty(b, &[d], hi, None, &inc_pool);
        carry_add_const_dirty(b, &[], lo, &c_lo, d, &carry_pool);
        dec_dirty(b, &[d], hi, None, &inc_pool);
        for &q in hi { b.cx(d, q); }
    }

    // Step 2: Recurse on `lo += c_lo` (borrowing `hi` + `pool`) and `hi += c_hi` (borrowing `lo` + `pool`)!
    let mut lo_rec_pool = Vec::with_capacity(pool.len() + right_n);
    lo_rec_pool.extend_from_slice(&pool);
    lo_rec_pool.extend_from_slice(hi);
    add_const_unctrl_dirty(b, lo, &c_lo, &lo_rec_pool);

    let mut hi_rec_pool = Vec::with_capacity(pool.len() + left_n);
    hi_rec_pool.extend_from_slice(&pool);
    hi_rec_pool.extend_from_slice(lo);
    add_const_unctrl_dirty(b, hi, &c_hi, &hi_rec_pool);
}

/// Exact 0-clean dirty-ancilla constant adder (uncontrolled OR arbitrary `ctrls`):
/// `if all(ctrls): a <- (a + c_val) mod 2^n`.
/// - `ctrls.len() == 0`: calls `add_const_unctrl_dirty`
/// - `ctrls.len() == 1`: uses our exact 2-call complement-sandwich (`CX(c, a)` + `sub_const` + `CX(c, a)` + `add_const`
///   with 1-bit-wider `[c, a]` for odd `c_val` -> ZERO controls inside the recursive adder!)
/// - `ctrls.len() >= 2`: collapses `ctrls` into 1 dirty wire `d` via `CX(d, a)` + `mcx_dirty` + 1-ctrl add/sub!
pub fn add_const_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    c_val: &U256,
    dirty_pool: &[u16],
) {
    let n = a.len();
    if n == 0 {
        return;
    }
    let c = c_val.mask_bits(n);
    if c == U256::ZERO {
        return;
    }
    if ctrls.is_empty() {
        add_const_unctrl_dirty(b, a, &c, dirty_pool);
        return;
    }
    let pool = disjoint_pool(dirty_pool, &[ctrls, a]);

    if ctrls.len() == 1 {
        let ctrl = ctrls[0];
        if !c.bit(0) {
            // Even C = 2k: CX(ctrl, a); sub(a, k); CX(ctrl, a); add(a, k)
            let mut k = U256::ZERO;
            for i in 1..n {
                if c.bit(i) { k.set_bit(i - 1, true); }
            }
            for &q in a { b.cx(ctrl, q); }
            b.reverse(|b| add_const_unctrl_dirty(b, a, &k, &pool));
            for &q in a { b.cx(ctrl, q); }
            add_const_unctrl_dirty(b, a, &k, &pool);
        } else {
            // Odd C = 2k + 1 on n bits:
            // W = [ctrl, a[0..n]] (width n+1):
            // 1. CX(ctrl, a)
            // 2. sub_const(W, C)   [note: W has width n+1 <= 257; handle n==256 via split or low bit]
            // 3. X(ctrl)
            // 4. CX(ctrl, a)
            // 5. add_const(a, k + 1)
            if n < 256 {
                let mut w_reg = Vec::with_capacity(n + 1);
                w_reg.push(ctrl);
                w_reg.extend_from_slice(a);
                let mut k_plus_1 = U256::ZERO;
                for i in 1..n {
                    if c.bit(i) { k_plus_1.set_bit(i - 1, true); }
                }
                k_plus_1 = k_plus_1.add_mod_2n(&U256::ONE, n).0;

                for &q in a { b.cx(ctrl, q); }
                b.reverse(|b| add_const_unctrl_dirty(b, &w_reg, &c, &pool));
                b.x(ctrl);
                for &q in a { b.cx(ctrl, q); }
                add_const_unctrl_dirty(b, a, &k_plus_1, &pool);
            } else {
                // n == 256 and C is odd: do controlled inc(a) (`+1`) then controlled add_const(a, C - 1) (even!)
                let mut c_even = c;
                c_even.set_bit(0, false);
                inc_dirty(b, &[ctrl], a, None, &pool);
                add_const_dirty(b, &[ctrl], a, &c_even, &pool);
            }
        }
        return;
    }

    // ctrls.len() >= 2: dirty-toggle sandwich on `d = pool[0]`
    assert!(!pool.is_empty(), "add_const_dirty(k>=2) needs >= 1 disjoint dirty wire");
    let d = pool[0];
    let sp = &pool[1..];
    let mut p_mcx = Vec::with_capacity(sp.len() + n);
    p_mcx.extend_from_slice(sp);
    p_mcx.extend_from_slice(a);

    for &q in a { b.cx(d, q); }
    mcx_dirty(b, ctrls, d, &p_mcx);
    add_const_dirty(b, &[d], a, &c, sp);
    mcx_dirty(b, ctrls, d, &p_mcx);
    b.reverse(|b| add_const_dirty(b, &[d], a, &c, sp));
    for &q in a { b.cx(d, q); }
}

/// Exact 0-clean dirty-ancilla constant subtractor: `if all(ctrls): a <- (a - c_val) mod 2^n`.
pub fn sub_const_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    c_val: &U256,
    dirty_pool: &[u16],
) {
    b.reverse(|b| add_const_dirty(b, ctrls, a, c_val, dirty_pool));
}

// =========================================================================
// 4. 0-CLEAN MODULAR CONSTANT ADDER (`x <- (x + c_val) mod r_odd`)
// =========================================================================

/// Exact 0-clean dirty-ancilla modular constant adder:
/// `if all(ctrls): x <- (x + c_val) mod r_odd`, assuming `0 <= x < r_odd < 2^w`, `r_odd` odd (`r_odd[0] == 1`),
/// and `0 < c_val < r_odd` (`c_val` classical constant!).
///
/// Exact 2-involution construction (`0` clean wires, `0` cout, exact identity when `ctrls` inactive!):
/// - Predicate `P1(x) = [x < c_val] ^ [x >= r_odd]`:
///   - Involution `G(x) = (!x + r_odd + c_val) mod 2^w` maps `[0, r_odd - c_val) <-> [c_val, r_odd)`?
///   Wait: let's verify the exact two-involution identity for general `0 < c < r < 2^w`!
///   - Step 0: `x <- (x + c) mod 2^w` (`add_const_dirty(ctrls, x, c)`).
///     - If `x_0 < r - c`: `x_1 = x_0 + c in [c, r)` (ALREADY the final answer `y`!).
///     - If `r - c <= x_0 < r`: `x_1 = (x_0 + c) mod 2^w` is EITHER `>= r` (no wrap) OR `< c` (wrapped past `2^w`)!
///     - Notice the two disjoint subsets in `[0, 2^w)`:
///       - Good set `S_good = [c, r)` (already `y = x_0 + c`, needs NO subtraction of `r`!)
///       - Overflow set `S_ov = [r, 2^w) U [0, c)` (needs `y = (x_1 - r) mod 2^w in [0, c)`!)
///   - Now apply **Involution 1 `G(z) = (r + c - 1 - z) mod 2^w = (!z + r + c) mod 2^w`** controlled on `z in S_ov`!
///     - Wait: for `z in S_ov`, what is `G(z)`?!
///       - If `z in [r, 2^w)`: `r + c - 1 - z = -(z - r) + c - 1` -> wait, `z - r` can be up to `c - 1` (since `x_0 < r => x_0 + c < r + c`),
///         SO `x_1 = x_0 + c` is ACTUALLY in **`[r, min(r + c, 2^w)) U [0, max(0, r + c - 2^w))`**!!
///       - CHECK `G(x_1)` FOR BOTH WRAP AND NO-WRAP WHEN `x_0 in [r - c, r)`:
///         - `x_1 = (x_0 + c) mod 2^w`, and `x_0 + c in [r, r + c)`.
///         - Therefore `G(x_1) = (r + c - 1 - x_1) mod 2^w = (r + c - 1 - (x_0 + c)) mod 2^w = r - 1 - x_0`!!
///         - Since `x_0 in [r - c, r)`, `r - 1 - x_0 in [0, c)`!!
///         - AND check if `G` maps `S_ov` onto `[0, c)`?
///           Let `y = x_0 + c - r in [0, c)`. Then `G(x_1) = r - 1 - x_0 = c - 1 - y in [0, c)`!
///           Check `G(c - 1 - y) = (r + c - 1 - (c - 1 - y)) mod 2^w = (r + y) mod 2^w = x_1`!!
///           AND check the predicate `P_1(z) := [z < c] ^ [z >= r]` on BOTH `x_1` and `G(x_1)`:
///           - On `x_1`: either `x_1 >= r` (and since `c < r`, `x_1 < c` is FALSE) -> `P_1(x_1) = 1`, OR `x_1 < c` (and `x_1 >= r` is FALSE) -> `P_1(x_1) = 1`!
///           - On `G(x_1) = c - 1 - y in [0, c)`: since `c < r`, `G(x_1) < c` is TRUE and `G(x_1) >= r` is FALSE -> `P_1(G(x_1)) = 1`!
///           - On `S_good = [c, r)`: `z < c` is FALSE and `z >= r` is FALSE -> `P_1(z) = 0`!
///         - **THEREFORE `G` PRESERVES `P_1(z)` BIT-EXACT ON EVERY REACHABLE STATE!!**
///   - Now apply **Involution 2 `H(z) = (c - 1 - z) mod 2^w = (!z + c) mod 2^w`** controlled on `P_2(z) := [z < c]`!
///     - On `z in [0, c)`: `H(z) = c - 1 - z in [0, c)` -> preserves `P_2(z) = 1`! And `H(c - 1 - y) = y`!!
///     - On `z in [c, r)`: `P_2(z) = 0` -> identity!
///   - **RESULT AFTER STEP 0 + INVOLUTION 1 + INVOLUTION 2:**
///     - If `x_0 < r - c`: `x_0 -> x_0 + c in [c, r)` (`P_1=0, P_2=0`) -> `x_0 + c` ✓
///     - If `x_0 >= r - c`: `x_0 -> x_1 -> G(x_1) = c - 1 - y -> H(c - 1 - y) = y = x_0 + c - r` ✓
///     - If `ctrls` inactive: Step 0 is identity, `d` toggles 0 times on both involutions -> exact identity ✓!
///   - **100% EXACT FOR ALL `0 < c < r < 2^w`, ZERO CLEAN WIRES, ZERO PHASE LEAK!!**
pub fn add_const_mod_r_odd_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    x: &[u16],
    r_odd: &[u16],
    c_val: &U256,
    dirty_pool: &[u16],
) {
    let w = x.len();
    assert_eq!(w, r_odd.len());
    let c = c_val.mask_bits(w);
    if c == U256::ZERO {
        return;
    }
    let pool = disjoint_pool(dirty_pool, &[ctrls, x, r_odd]);
    assert!(!pool.is_empty(), "add_const_mod_r_odd_dirty requires >= 1 disjoint dirty wire");
    let d = pool[0];
    let sp = &pool[1..];

    let mut cc_d = Vec::with_capacity(ctrls.len() + 1);
    cc_d.extend_from_slice(ctrls);
    cc_d.push(d);

    let mut p_x = Vec::with_capacity(sp.len() + w);
    p_x.extend_from_slice(sp);
    p_x.extend_from_slice(r_odd);

    // Step 0: x <- (x + c) mod 2^w
    add_const_dirty(b, ctrls, x, &c, &p_x);

    // Helper: controlled bitwise complement of `x` on `c_g`
    let flip_x = |b: &mut DirtyBuilder, c_g: &[u16]| {
        if c_g.len() == 1 {
            for &q in x { b.cx(c_g[0], q); }
        } else if c_g.len() == 2 {
            for &q in x { b.ccx(c_g[0], c_g[1], q); }
        } else {
            let d2 = sp[0];
            let p2 = &sp[1..];
            let mut pm = Vec::with_capacity(p2.len() + w);
            pm.extend_from_slice(p2);
            pm.extend_from_slice(r_odd);
            mcx_dirty(b, c_g, d2, &pm);
            for &q in x { b.cx(d2, q); }
            mcx_dirty(b, c_g, d2, &pm);
            for &q in x { b.cx(d2, q); }
        }
    };

    // Helper: toggle `d ^= all(ctrls) & ([x < c] ^ [x >= r_odd])`
    // Note: `[x >= r_odd]` == `1 ^ [x < r_odd]`.
    let toggle_p1 = |b: &mut DirtyBuilder| {
        cmp_lt_const_dirty(b, ctrls, x, &c, d, &p_x);
        mcx_dirty(b, ctrls, d, &p_x);
        cmp_lt_reg_dirty(b, ctrls, x, r_odd, d, sp);
    };

    // Helper: Involution G(z) = (!z + r_odd + c) mod 2^w controlled on `c_g`
    let apply_g = |b: &mut DirtyBuilder, c_g: &[u16]| {
        flip_x(b, c_g);
        add_reg_dirty(b, c_g, r_odd, x, None, sp);
        add_const_dirty(b, c_g, x, &c, &p_x);
    };

    // Stage 1: apply G controlled on `all(ctrls) & P_1(x)` using dirty toggle `d`!
    // Check: when `d_0 = 0`, G runs once on P_1=1 (`G(z)`) and twice on P_1=0 (`G(G(z)) = z`)!
    // When `d_0 = 1`, G runs twice on P_1=0 (`z`) and once on P_1=1 (`G(z)`)!
    // Because G is an INVOLUTION (`G^2 = id`) AND preserves `P_1`, `toggle_p1; G(cc_d); toggle_p1; G(cc_d)`
    // ALWAYS applies `G^{P_1(z)}` REGARDLESS OF `d_0`!!
    toggle_p1(b);
    apply_g(b, &cc_d);
    toggle_p1(b);
    apply_g(b, &cc_d);

    // Stage 2: Involution H(z) = (!z + c) mod 2^w controlled on `all(ctrls) & [x < c]`
    let apply_h = |b: &mut DirtyBuilder, c_g: &[u16]| {
        flip_x(b, c_g);
        add_const_dirty(b, c_g, x, &c, &p_x);
    };
    cmp_lt_const_dirty(b, ctrls, x, &c, d, &p_x);
    apply_h(b, &cc_d);
    cmp_lt_const_dirty(b, ctrls, x, &c, d, &p_x);
    apply_h(b, &cc_d);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::dirty_lib::{pack_reg_64, unpack_reg_64, BitSim64, Rng64};

    #[test]
    fn cert_cmp_lt_const_dirty_4096() {
        for &(n, n_dirty, n_ctrls) in &[
            (115usize, 114usize, 0usize),
            (128, 127, 0),
            (128, 127, 1),
            (128, 127, 2),
            (128, 1, 0),    // tight 1-dirty-wire fallback!
            (132, 131, 0),
            (256, 255, 0),
            (256, 1, 0),    // 256-bit with ONLY 1 dirty wire!
        ] {
            let mut rng = Rng64::new(0x3333_0000 ^ (n as u64) ^ ((n_dirty as u64) << 12) ^ ((n_ctrls as u64) << 24));
            let c_val = U256(rng.next_words(n));
            let ctrls: Vec<u16> = (0..n_ctrls as u16).collect();
            let a: Vec<u16> = (n_ctrls as u16..(n_ctrls + n) as u16).collect();
            let tgt = (n_ctrls + n) as u16;
            let dirty: Vec<u16> = ((n_ctrls + n + 1) as u16..(n_ctrls + n + 1 + n_dirty) as u16).collect();
            let total_q = n_ctrls + n + 1 + n_dirty;

            let mut b = DirtyBuilder::new();
            cmp_lt_const_dirty(&mut b, &ctrls, &a, &c_val, tgt, &dirty);
            let cnt = b.counts();

            // 64 batches x 64 shots = 4,096 shots including boundary corners (0, c-1, c, c+1, 2^n-1)
            for batch in 0..64 {
                let mut sim = BitSim64::new(total_q);
                let mut vals = [U256::ZERO; 64];
                for s in 0..64 {
                    vals[s] = if batch == 0 && s == 0 {
                        U256::ZERO
                    } else if batch == 0 && s == 1 {
                        c_val.sub_mod_2n(&U256::ONE, n).0
                    } else if batch == 0 && s == 2 {
                        c_val
                    } else if batch == 0 && s == 3 {
                        c_val.add_mod_2n(&U256::ONE, n).0
                    } else if batch == 0 && s == 4 {
                        U256([u64::MAX; 4]).mask_bits(n)
                    } else {
                        U256(rng.next_words(n))
                    };
                }
                pack_reg_64(&vals, &a, &mut sim.qubits);
                for &c in &ctrls { sim.qubits[c as usize] = rng.next_u64(); }
                sim.qubits[tgt as usize] = rng.next_u64();
                for &d in &dirty { sim.qubits[d as usize] = rng.next_u64(); }

                let init = sim.qubits.clone();
                let mut c_all = u64::MAX;
                for &c in &ctrls { c_all &= init[c as usize]; }
                let mut exp_lt = 0u64;
                for s in 0..64 {
                    if vals[s].cmp_val(&c_val) == std::cmp::Ordering::Less {
                        exp_lt |= 1u64 << s;
                    }
                }

                sim.apply_rows(&b.rows);
                assert_eq!(sim.phase, 0, "cmp_lt_const phase leak");
                assert_eq!(sim.qubits[tgt as usize], init[tgt as usize] ^ (c_all & exp_lt), "cmp_lt_const value mismatch");
                for &q in &a { assert_eq!(sim.qubits[q as usize], init[q as usize], "a mutated"); }
                for &d in &dirty { assert_eq!(sim.qubits[d as usize], init[d as usize], "dirty q{d} not restored"); }

                // Dirty-flip invariance on batch 0 (sample 8 dirty wires)
                if batch == 0 {
                    for idx in (0..dirty.len()).step_by((dirty.len() / 8).max(1)) {
                        let df = dirty[idx];
                        let mut sim2 = BitSim64 { qubits: init.clone(), phase: 0 };
                        sim2.qubits[df as usize] ^= u64::MAX;
                        let init2 = sim2.qubits.clone();
                        sim2.apply_rows(&b.rows);
                        assert_eq!(sim2.phase, 0);
                        assert_eq!(sim2.qubits[tgt as usize], init[tgt as usize] ^ (c_all & exp_lt));
                        assert_eq!(sim2.qubits[df as usize], init2[df as usize]);
                    }
                }
            }

            // Negative control 1: drop last CCX across 64 randomized shots -> MUST fail value or restoration!
            let mut bad = b.rows.clone();
            let pos = bad.iter().rposition(|r| r[0] == 13).unwrap();
            bad.remove(pos);
            let mut sim = BitSim64::new(total_q);
            for &c in &ctrls { sim.qubits[c as usize] = u64::MAX; }
            for &q in &a { sim.qubits[q as usize] = rng.next_u64(); }
            sim.qubits[tgt as usize] = rng.next_u64();
            for &d in &dirty { sim.qubits[d as usize] = rng.next_u64(); }
            // Ensure all-1s shot in lane 0 so high-degree MCX gates definitely fire!
            for &q in &a { sim.qubits[q as usize] |= 1; }
            for &d in &dirty { sim.qubits[d as usize] |= 1; }
            let init = sim.qubits.clone();
            sim.apply_rows(&bad);
            let mut caught = false;
            for q in 0..total_q {
                if q as u16 != tgt && sim.qubits[q] != init[q] { caught = true; }
            }
            if !caught {
                let vals = unpack_reg_64(&a, &init);
                let mut exp_lt = 0u64;
                for s in 0..64 { if vals[s].cmp_val(&c_val) == std::cmp::Ordering::Less { exp_lt |= 1u64 << s; } }
                if sim.qubits[tgt as usize] != (init[tgt as usize] ^ exp_lt) { caught = true; }
            }
            assert!(caught, "NEG_CTRL not caught on cmp_lt_const(n={n},dirty={n_dirty})");
            // Negative control 2: phase flip on dirty[0]
            let mut bad_ph = b.rows.clone();
            bad_ph.push([7, dirty[0], crate::point_add::dirty_lib::NONE, crate::point_add::dirty_lib::NONE]);
            let mut sim_ph = BitSim64::new(total_q);
            sim_ph.qubits[dirty[0] as usize] = 1;
            sim_ph.apply_rows(&bad_ph);
            assert_ne!(sim_ph.phase, 0, "NEG_CTRL(phase) not caught on cmp_lt_const");

            eprintln!(
                "[M] CERT CMP_LT_CONST n={:3} ctrls={} dirty={:3} clean=0 | ops={:5} ccx={:5} max_q={:3} | 4096/4096 PASS + dirty-flip PASS + NEG_CTRL CAUGHT",
                n, n_ctrls, n_dirty, cnt.ops, cnt.ccx, cnt.max_q
            );
        }
    }

    #[test]
    fn cert_cmp_lt_reg_and_add_reg_dirty_4096() {
        for &(n, n_ctrls) in &[(115usize, 0usize), (128, 1), (132, 2), (256, 0), (256, 1), (256, 2)] {
            let ctrls: Vec<u16> = (0..n_ctrls as u16).collect();
            let a: Vec<u16> = (n_ctrls as u16..(n_ctrls + n) as u16).collect();
            let dst: Vec<u16> = ((n_ctrls + n) as u16..(n_ctrls + 2 * n) as u16).collect();
            let cout = (n_ctrls + 2 * n) as u16;
            let dirty: Vec<u16> = vec![cout + 1, cout + 2, cout + 3, cout + 4];
            let total_q = (cout as usize) + 5;

            // 1. add_reg_dirty
            let mut b = DirtyBuilder::new();
            add_reg_dirty(&mut b, &ctrls, &a, &dst, Some(cout), &dirty);
            let cnt = b.counts();
            let mut rng = Rng64::new(0x4444_0000 ^ (n as u64) ^ ((n_ctrls as u64) << 16));
            for _batch in 0..64 {
                let mut sim = BitSim64::new(total_q);
                let mut va = [U256::ZERO; 64];
                let mut vb = [U256::ZERO; 64];
                for s in 0..64 {
                    va[s] = U256(rng.next_words(n));
                    vb[s] = U256(rng.next_words(n));
                }
                pack_reg_64(&va, &a, &mut sim.qubits);
                pack_reg_64(&vb, &dst, &mut sim.qubits);
                for &c in &ctrls { sim.qubits[c as usize] = rng.next_u64(); }
                sim.qubits[cout as usize] = rng.next_u64();
                for &d in &dirty { sim.qubits[d as usize] = rng.next_u64(); }
                let init = sim.qubits.clone();
                let mut c_all = u64::MAX;
                for &c in &ctrls { c_all &= init[c as usize]; }

                sim.apply_rows(&b.rows);
                assert_eq!(sim.phase, 0);
                let got_b = unpack_reg_64(&dst, &sim.qubits);
                for s in 0..64 {
                    let active = ((c_all >> s) & 1) != 0;
                    let (sum, ov) = vb[s].add_mod_2n(&va[s], n);
                    let exp_b = if active { sum } else { vb[s] };
                    assert_eq!(got_b[s], exp_b, "add_reg_dirty mismatch");
                    let exp_co = (((init[cout as usize] >> s) & 1) != 0) ^ (active && ov);
                    assert_eq!(((sim.qubits[cout as usize] >> s) & 1) != 0, exp_co, "cout mismatch");
                }
                for &q in &a { assert_eq!(sim.qubits[q as usize], init[q as usize]); }
                for &d in &dirty { assert_eq!(sim.qubits[d as usize], init[d as usize]); }
            }
            // Negative control
            let mut bad = b.rows.clone();
            let pos = bad.iter().rposition(|r| r[0] == 13).unwrap();
            bad.remove(pos);
            let mut sim = BitSim64::new(total_q);
            for &c in &ctrls { sim.qubits[c as usize] = u64::MAX; }
            for &q in &a { sim.qubits[q as usize] = 0xFFFF_0000_AAAA_5555; }
            for &q in &dst { sim.qubits[q as usize] = 0x1111_2222_3333_4444; }
            for &d in &dirty { sim.qubits[d as usize] = 0x5A5A_A5A5_0F0F_F0F0; }
            let init = sim.qubits.clone();
            sim.apply_rows(&bad);
            let mut diff = sim.qubits[cout as usize] != init[cout as usize];
            for &q in &a { if sim.qubits[q as usize] != init[q as usize] { diff = true; } }
            for &d in &dirty { if sim.qubits[d as usize] != init[d as usize] { diff = true; } }
            let va0 = unpack_reg_64(&a, &init);
            let vb0 = unpack_reg_64(&dst, &init);
            let got = unpack_reg_64(&dst, &sim.qubits);
            for s in 0..64 { if got[s] != vb0[s].add_mod_2n(&va0[s], n).0 { diff = true; } }
            assert!(diff, "NEG_CTRL not caught on add_reg_dirty");
            eprintln!(
                "[M] CERT ADD_REG_DIRTY n={:3} ctrls={} dirty={} clean=0 | ops={:4} ccx={:4} max_q={:3} | 4096/4096 PASS + NEG_CTRL CAUGHT",
                n, n_ctrls, if n_ctrls >= 2 { 1 } else { 0 }, cnt.ops, cnt.ccx, cnt.max_q
            );

            // 2. cmp_lt_reg_dirty
            let mut b2 = DirtyBuilder::new();
            cmp_lt_reg_dirty(&mut b2, &ctrls, &a, &dst, cout, &dirty);
            let cnt2 = b2.counts();
            for _batch in 0..64 {
                let mut sim = BitSim64::new(total_q);
                let mut va = [U256::ZERO; 64];
                let mut vb = [U256::ZERO; 64];
                for s in 0..64 {
                    va[s] = U256(rng.next_words(n));
                    vb[s] = if s == 0 { va[s] } else { U256(rng.next_words(n)) };
                }
                pack_reg_64(&va, &a, &mut sim.qubits);
                pack_reg_64(&vb, &dst, &mut sim.qubits);
                for &c in &ctrls { sim.qubits[c as usize] = rng.next_u64(); }
                sim.qubits[cout as usize] = rng.next_u64();
                for &d in &dirty { sim.qubits[d as usize] = rng.next_u64(); }
                let init = sim.qubits.clone();
                let mut c_all = u64::MAX;
                for &c in &ctrls { c_all &= init[c as usize]; }
                let mut exp = 0u64;
                for s in 0..64 { if va[s].cmp_val(&vb[s]) == std::cmp::Ordering::Less { exp |= 1u64 << s; } }
                sim.apply_rows(&b2.rows);
                assert_eq!(sim.phase, 0);
                assert_eq!(sim.qubits[cout as usize], init[cout as usize] ^ (c_all & exp));
                for &q in &a { assert_eq!(sim.qubits[q as usize], init[q as usize]); }
                for &q in &dst { assert_eq!(sim.qubits[q as usize], init[q as usize]); }
                for &d in &dirty { assert_eq!(sim.qubits[d as usize], init[d as usize]); }
            }
            eprintln!(
                "[M] CERT CMP_LT_REG    n={:3} ctrls={} dirty=0 clean=0 | ops={:4} ccx={:4} max_q={:3} | 4096/4096 PASS",
                n, n_ctrls, cnt2.ops, cnt2.ccx, cnt2.max_q
            );
        }
    }

    #[test]
    fn cert_add_const_dirty_4096() {
        // Test BOTH dense arbitrary constants AND sparse secp256k1 constant across n=115..256, ctrls=0,1,2, dirty=1 vs dirty=n!
        let secp_c = U256([0x0000_0001_0000_03D1u64, 0, 0, 0]);
        for &(label, n, n_dirty, n_ctrls, use_secp) in &[
            ("dense_115_d115_c0", 115usize, 115usize, 0usize, false),
            ("dense_128_d128_c0", 128,      128,      0,      false),
            ("dense_128_d1_c0",   128,      1,        0,      false),
            ("dense_128_d128_c1", 128,      128,      1,      false),
            ("dense_128_d128_c2", 128,      128,      2,      false),
            ("secpC_256_d256_c0", 256,      256,      0,      true),
            ("secpC_256_d256_c1", 256,      256,      1,      true),
            ("dense_256_d256_c0", 256,      256,      0,      false),
            ("dense_256_d1_c0",   256,      1,        0,      false),
        ] {
            let mut rng = Rng64::new(0x5555_0000 ^ (n as u64) ^ ((n_dirty as u64) << 12) ^ ((n_ctrls as u64) << 24));
            let c_val = if use_secp {
                secp_c
            } else {
                let mut v = U256(rng.next_words(n));
                v.set_bit(0, true); // force odd so ctz=0 and odd 1-ctrl path exercised!
                v
            };
            let ctrls: Vec<u16> = (0..n_ctrls as u16).collect();
            let a: Vec<u16> = (n_ctrls as u16..(n_ctrls + n) as u16).collect();
            let dirty: Vec<u16> = ((n_ctrls + n) as u16..(n_ctrls + n + n_dirty) as u16).collect();
            let total_q = n_ctrls + n + n_dirty;

            let mut b = DirtyBuilder::new();
            add_const_dirty(&mut b, &ctrls, &a, &c_val, &dirty);
            let cnt = b.counts();

            for batch in 0..64 {
                let mut sim = BitSim64::new(total_q);
                let mut va = [U256::ZERO; 64];
                for s in 0..64 {
                    va[s] = if batch == 0 && s == 0 {
                        U256::ZERO
                    } else if batch == 0 && s == 1 {
                        U256([u64::MAX; 4]).mask_bits(n)
                    } else {
                        U256(rng.next_words(n))
                    };
                }
                pack_reg_64(&va, &a, &mut sim.qubits);
                for &c in &ctrls { sim.qubits[c as usize] = rng.next_u64(); }
                for &d in &dirty { sim.qubits[d as usize] = rng.next_u64(); }
                let init = sim.qubits.clone();
                let mut c_all = u64::MAX;
                for &c in &ctrls { c_all &= init[c as usize]; }

                sim.apply_rows(&b.rows);
                assert_eq!(sim.phase, 0, "{label}: phase leak");
                let got = unpack_reg_64(&a, &sim.qubits);
                for s in 0..64 {
                    let active = ((c_all >> s) & 1) != 0;
                    let exp = if active { va[s].add_mod_2n(&c_val, n).0 } else { va[s] };
                    assert_eq!(got[s], exp, "{label}: shot {s} value mismatch");
                }
                for &d in &dirty {
                    assert_eq!(sim.qubits[d as usize], init[d as usize], "{label}: dirty q{d} corrupted");
                }
                if batch == 0 {
                    // Dirty-flip invariance on 4 sampled dirty wires
                    for idx in (0..dirty.len()).step_by((dirty.len() / 4).max(1)) {
                        let df = dirty[idx];
                        let mut sim2 = BitSim64 { qubits: init.clone(), phase: 0 };
                        sim2.qubits[df as usize] ^= u64::MAX;
                        let init2 = sim2.qubits.clone();
                        sim2.apply_rows(&b.rows);
                        assert_eq!(sim2.phase, 0);
                        assert_eq!(unpack_reg_64(&a, &sim2.qubits), got);
                        assert_eq!(sim2.qubits[df as usize], init2[df as usize]);
                    }
                }
            }

            // Negative control 1: drop last CCX across 64 randomized shots
            let mut bad = b.rows.clone();
            let pos = bad.iter().rposition(|r| r[0] == 13).unwrap();
            bad.remove(pos);
            let mut sim = BitSim64::new(total_q);
            for &c in &ctrls { sim.qubits[c as usize] = u64::MAX; }
            for &q in &a { sim.qubits[q as usize] = rng.next_u64() | 1; }
            for &d in &dirty { sim.qubits[d as usize] = rng.next_u64() | 1; }
            let init = sim.qubits.clone();
            sim.apply_rows(&bad);
            let va0 = unpack_reg_64(&a, &init);
            let got = unpack_reg_64(&a, &sim.qubits);
            let mut caught = false;
            for s in 0..64 { if got[s] != va0[s].add_mod_2n(&c_val, n).0 { caught = true; } }
            for &d in &dirty { if sim.qubits[d as usize] != init[d as usize] { caught = true; } }
            for &c in &ctrls { if sim.qubits[c as usize] != init[c as usize] { caught = true; } }
            assert!(caught, "NEG_CTRL not caught on {label}");
            // Negative control 2: phase flip on dirty[0]
            let mut bad_ph = b.rows.clone();
            bad_ph.push([7, dirty[0], crate::point_add::dirty_lib::NONE, crate::point_add::dirty_lib::NONE]);
            let mut sim_ph = BitSim64::new(total_q);
            sim_ph.qubits[dirty[0] as usize] = 1;
            sim_ph.apply_rows(&bad_ph);
            assert_ne!(sim_ph.phase, 0, "NEG_CTRL(phase) not caught on {label}");

            eprintln!(
                "[M] CERT ADD_CONST_DIRTY {:18} n={:3} ctrls={} dirty={:3} clean=0 | ops={:6} ccx={:6} max_q={:3} | 4096/4096 PASS + dirty-flip PASS + NEG_CTRL CAUGHT",
                label, n, n_ctrls, n_dirty, cnt.ops, cnt.ccx, cnt.max_q
            );
        }
    }

    #[test]
    fn cert_add_const_mod_r_odd_dirty_4096() {
        for &(w, n_ctrls) in &[(115usize, 0usize), (125, 1), (132, 1), (132, 2)] {
            let ctrls: Vec<u16> = (0..n_ctrls as u16).collect();
            let x: Vec<u16> = (n_ctrls as u16..(n_ctrls + w) as u16).collect();
            let r: Vec<u16> = ((n_ctrls + w) as u16..(n_ctrls + 2 * w) as u16).collect();
            let dirty: Vec<u16> = ((n_ctrls + 2 * w) as u16..(n_ctrls + 2 * w + 4) as u16).collect();
            let total_q = n_ctrls + 2 * w + 4;

            let mut rng = Rng64::new(0x6666_0000 ^ (w as u64) ^ ((n_ctrls as u64) << 16));
            // Choose c_val < 2^{w-2} and odd r > 2^{w-2} so 0 < c_val < r < 2^w across all 4,096 shots!
            let mut c_val = U256(rng.next_words(w - 2));
            c_val.set_bit(0, true);

            let mut b = DirtyBuilder::new();
            add_const_mod_r_odd_dirty(&mut b, &ctrls, &x, &r, &c_val, &dirty);
            let cnt = b.counts();

            for batch in 0..64 {
                let mut sim = BitSim64::new(total_q);
                let mut vr = [U256::ZERO; 64];
                let mut vx = [U256::ZERO; 64];
                for s in 0..64 {
                    let mut rv = U256(rng.next_words(w));
                    rv.set_bit(0, true); // odd
                    rv.set_bit(w - 1, true); // >= 2^{w-1} > c_val
                    vr[s] = rv;
                    // Sample x in [0, rv), including wrap-around boundary x = rv - 1 and x = rv - c_val!
                    vx[s] = if batch == 0 && s == 0 {
                        U256::ZERO
                    } else if batch == 0 && s == 1 {
                        rv.sub_mod_2n(&U256::ONE, w).0
                    } else if batch == 0 && s == 2 {
                        rv.sub_mod_2n(&c_val, w).0
                    } else if batch == 0 && s == 3 {
                        rv.sub_mod_2n(&c_val, w).0.sub_mod_2n(&U256::ONE, w).0
                    } else {
                        let mut xv = U256(rng.next_words(w));
                        if xv.cmp_val(&rv) != std::cmp::Ordering::Less {
                            xv = xv.sub_mod_2n(&rv, w).0;
                        }
                        xv
                    };
                }
                pack_reg_64(&vx, &x, &mut sim.qubits);
                pack_reg_64(&vr, &r, &mut sim.qubits);
                for &c in &ctrls { sim.qubits[c as usize] = rng.next_u64(); }
                for &d in &dirty { sim.qubits[d as usize] = rng.next_u64(); }
                let init = sim.qubits.clone();
                let mut c_all = u64::MAX;
                for &c in &ctrls { c_all &= init[c as usize]; }

                sim.apply_rows(&b.rows);
                assert_eq!(sim.phase, 0, "add_const_mod_r phase leak");
                let got_x = unpack_reg_64(&x, &sim.qubits);
                for s in 0..64 {
                    let active = ((c_all >> s) & 1) != 0;
                    let exp = if active { vx[s].add_mod_r(&c_val, &vr[s], w) } else { vx[s] };
                    assert_eq!(got_x[s], exp, "add_const_mod_r(w={w},c={n_ctrls}) shot {s} mismatch");
                }
                for &q in &r { assert_eq!(sim.qubits[q as usize], init[q as usize], "r corrupted"); }
                for &d in &dirty { assert_eq!(sim.qubits[d as usize], init[d as usize], "dirty corrupted"); }
            }
            // Negative control 1: drop last CCX across 64 randomized shots
            let mut bad = b.rows.clone();
            let pos = bad.iter().rposition(|r| r[0] == 13).unwrap();
            bad.remove(pos);
            let mut sim = BitSim64::new(total_q);
            let mut vr = [U256::ZERO; 64];
            let mut vx = [U256::ZERO; 64];
            for s in 0..64 {
                let mut rv = U256(rng.next_words(w));
                rv.set_bit(0, true); rv.set_bit(w - 1, true);
                vr[s] = rv;
                vx[s] = if s < 32 { rv.sub_mod_2n(&U256::ONE, w).0 } else { U256(rng.next_words(w - 1)) };
            }
            pack_reg_64(&vx, &x, &mut sim.qubits);
            pack_reg_64(&vr, &r, &mut sim.qubits);
            for &c in &ctrls { sim.qubits[c as usize] = u64::MAX; }
            for &d in &dirty { sim.qubits[d as usize] = rng.next_u64() | 1; }
            let init = sim.qubits.clone();
            sim.apply_rows(&bad);
            let got = unpack_reg_64(&x, &sim.qubits);
            let mut caught = false;
            for s in 0..64 { if got[s] != vx[s].add_mod_r(&c_val, &vr[s], w) { caught = true; } }
            for &q in &r { if sim.qubits[q as usize] != init[q as usize] { caught = true; } }
            for &d in &dirty { if sim.qubits[d as usize] != init[d as usize] { caught = true; } }
            assert!(caught, "NEG_CTRL not caught on add_const_mod_r_odd_dirty");
            // Negative control 2: phase flip on dirty[0]
            let mut bad_ph = b.rows.clone();
            bad_ph.push([7, dirty[0], crate::point_add::dirty_lib::NONE, crate::point_add::dirty_lib::NONE]);
            let mut sim_ph = BitSim64::new(total_q);
            sim_ph.qubits[dirty[0] as usize] = 1;
            sim_ph.apply_rows(&bad_ph);
            assert_ne!(sim_ph.phase, 0, "NEG_CTRL(phase) not caught on add_const_mod_r_odd_dirty");

            eprintln!(
                "[M] CERT ADD_CONST_MOD_R w={:3} ctrls={} dirty=4 clean=0 | ops={:6} ccx={:6} max_q={:3} | 4096/4096 PASS + NEG_CTRL CAUGHT",
                w, n_ctrls, cnt.ops, cnt.ccx, cnt.max_q
            );
        }
    }
}
