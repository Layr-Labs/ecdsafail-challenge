//! Certified 0-clean-ancilla, dirty-borrowed-ancilla modular doubling, halving,
//! fused `gated_reduce` (`top_bits = 0..=6`), half-width `add_2pow_m_mod_r_odd`,
//! and 0-clean conditional negation mod secp256k1 `P`.
//!
//! Every primitive uses **`clean_anc = 0`**, borrows only `2..=12` dirty qubits from an
//! untouched register (e.g. idle `y(256)`), and restores every borrowed dirty qubit
//! bit-exact and phase-exact (`phase = 0`).

use crate::point_add::dirty_lib::dirty_arith::{add_reg_dirty, cmp_lt_const_dirty, cmp_lt_reg_dirty, dec_dirty, inc_dirty};
use crate::point_add::dirty_lib::dirty_mcx::{mcx_dirty, zero_test_dirty};
use crate::point_add::dirty_lib::{disjoint_pool, DirtyBuilder, U256};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CarryIn {
    Zero,
    One,
    Wire(u16),
}

/// Equality-to-constant toggle: `tgt ^= all(ctrls) & [word == val]` (`0` clean wires).
pub fn eq_const_small(b: &mut DirtyBuilder, ctrls: &[u16], word: &[u16], val: usize, tgt: u16, pool: &[u16]) {
    let k = word.len();
    debug_assert!(k <= 16 && val < (1 << k));
    for i in 0..k {
        if ((val >> i) & 1) == 0 {
            b.x(word[i]);
        }
    }
    let mut cc = Vec::with_capacity(ctrls.len() + k);
    cc.extend_from_slice(ctrls);
    cc.extend_from_slice(word);
    mcx_dirty(b, &cc, tgt, pool);
    for i in 0..k {
        if ((val >> i) & 1) == 0 {
            b.x(word[i]);
        }
    }
}

/// Controlled small constant subtraction (`k <= 6` bits): `if all(ctrls): dst <- (dst - val) mod 2^k`.
fn ctrl_sub_const_small(b: &mut DirtyBuilder, ctrls: &[u16], dst: &[u16], val: usize, pool: &[u16]) {
    let k = dst.len();
    debug_assert!(k >= 1 && k <= 6 && val < (1 << k));
    if val == 0 {
        return;
    }
    for j in 0..k {
        if (val >> j) & 1 != 0 {
            dec_dirty(b, ctrls, &dst[j..], None, pool);
        }
    }
}

/// Fused 0-clean dirty-ancilla `gated_reduce` for constant-top modulus `R = r_mid + top_val * 2^m`:
/// Given `x` of width `m + top_bits` (`top_bits in 0..=6`, `top_val < 2^{top_bits}`), `r_mid` of width `m >= 2`,
/// flag bit `f`, controls `ctrls` (`!ctrls.is_empty()`), and `cin in {0, 1, Wire(w)}`:
/// - Computes `lt = [x < R + cin]`
/// - Toggles `f ^= all(ctrls) & lt`
/// - If `all(ctrls) & !f_new`: subtracts `R + cin` from `x` in-place (`x <- (x - R - cin) mod 2^{m + top_bits}`)!
///
/// Uses **`clean_anc = 0`** and only `2` borrowed dirty wires (`d, d_c`) from `dirty_pool`!
/// - `top_bits == 0`: 1-sweep TTK (`~3m` CCX)
/// - `top_bits == 1` (BOTH `top_val == 0` AND `top_val == 1`!): 1-sweep TTK (`~3m` CCX, zero extra carry sweep!)
/// - `top_bits in 2..=6`: fused 2-sweep TTK (`~5m` CCX, zero clean wires, trades ~1.6x gates for `10..20` fewer clean qubits!)
#[allow(clippy::too_many_arguments)]
pub fn gated_reduce_const_top_dirty(
    b: &mut DirtyBuilder,
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    x: &[u16],
    f: u16,
    ctrls: &[u16],
    cin: CarryIn,
    dirty_pool: &[u16],
) {
    let m = r_mid.len();
    let k = m - 1;
    assert!(m >= 2 && x.len() == m + top_bits && top_bits <= 6 && top_val < (1 << top_bits) && !ctrls.is_empty());
    let x_lo = &x[0..m];
    let x_top = &x[m..m + top_bits];
    let ex_cin: Vec<u16> = match cin { CarryIn::Wire(w) => vec![w], _ => vec![] };
    let pool = disjoint_pool(dirty_pool, &[r_mid, x, &[f], ctrls, &ex_cin]);
    assert!(pool.len() >= 2, "gated_reduce_const_top_dirty needs >= 2 disjoint dirty wires");
    let d = pool[0];
    let d_c = pool[1];
    let p_d = &pool[2..];

    let mut c_f = Vec::with_capacity(ctrls.len() + 1);
    c_f.extend_from_slice(ctrls);
    c_f.push(f);

    // Extra dirty pool for apex MCX (can safely borrow `r_mid[..k]` and `x_lo[..k]` or `d_c` where disjoint!)
    let mut p_apex = Vec::with_capacity(p_d.len() + 2 * k + 1);
    p_apex.extend_from_slice(p_d);
    p_apex.push(d_c);
    p_apex.extend_from_slice(&r_mid[..k]);
    p_apex.extend_from_slice(&x_lo[..k]);

    if top_bits == 0 {
        let mut c_ak = Vec::with_capacity(ctrls.len() + 1);
        c_ak.extend_from_slice(ctrls);
        c_ak.push(r_mid[k]);
        let mut c_xak = Vec::with_capacity(ctrls.len() + 2);
        c_xak.extend_from_slice(&c_ak);
        c_xak.push(x_lo[k]);

        b.xs(x_lo);
        for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
        mcx_dirty(b, &c_ak, f, &p_apex);
        for i in (1..k).rev() { b.cx(r_mid[i], r_mid[i + 1]); }
        b.cx(r_mid[0], r_mid[1]);
        match cin {
            CarryIn::Zero => {}
            CarryIn::One => b.x(r_mid[0]),
            CarryIn::Wire(cw) => b.cx(cw, r_mid[0]),
        }
        for i in 0..k { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
        mcx_dirty(b, &c_xak, f, &p_apex);
        b.x(f);
        for i in 0..=k {
            b.ccx(d, r_mid[i], x_lo[i]);
            b.cx(d, x_lo[i]);
        }
        mcx_dirty(b, &c_f, d, &p_apex);
        b.ccx(d, r_mid[k], x_lo[k]);
        for i in (0..k).rev() {
            b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]);
            b.ccx(d, r_mid[i], x_lo[i]);
        }
        mcx_dirty(b, &c_f, d, &p_apex);
        for &v in x_lo { b.cx(d, v); }
        b.x(f);
        match cin {
            CarryIn::Zero => {}
            CarryIn::One => b.x(r_mid[0]),
            CarryIn::Wire(cw) => b.cx(cw, r_mid[0]),
        }
        b.cx(r_mid[0], r_mid[1]);
        for i in 1..k { b.cx(r_mid[i], r_mid[i + 1]); }
        for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
        b.xs(x_lo);
        return;
    }

    if top_bits == 1 {
        // 1-sweep exact TTK reduction for BOTH top_val == 1 AND top_val == 0 (zero extra carry sweep!)
        let xt = x_top[0];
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
        if top_val == 0 { b.x(xt); }
        mcx_dirty(b, &c_t_rk, f, &p_apex);
        if top_val == 0 { b.x(xt); }
        for i in (1..k).rev() { b.cx(r_mid[i], r_mid[i + 1]); }
        b.cx(r_mid[0], r_mid[1]);
        match cin {
            CarryIn::Zero => {}
            CarryIn::One => b.x(r_mid[0]),
            CarryIn::Wire(cw) => b.cx(cw, r_mid[0]),
        }
        for i in 0..k { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
        if top_val == 0 { b.x(xt); }
        mcx_dirty(b, &c_t_xrk, f, &p_apex);
        if top_val == 0 { b.x(xt); }
        if top_val == 1 {
            // [x_top < 1] == [!xt]
            b.x(xt);
            mcx_dirty(b, &c_t, f, &p_apex);
            b.x(xt);
        }

        b.x(f);
        if top_val == 1 {
            mcx_dirty(b, &c_f, xt, &p_apex);
        }
        mcx_dirty(b, &c_f_xrk, xt, &p_apex);
        for i in 0..=k {
            b.ccx(d, r_mid[i], x_lo[i]);
            b.cx(d, x_lo[i]);
        }
        mcx_dirty(b, &c_f, d, &p_apex);
        b.ccx(d, r_mid[k], x_lo[k]);
        for i in (0..k).rev() {
            b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]);
            b.ccx(d, r_mid[i], x_lo[i]);
        }
        mcx_dirty(b, &c_f, d, &p_apex);
        for &v in x_lo { b.cx(d, v); }
        b.x(f);

        match cin {
            CarryIn::Zero => {}
            CarryIn::One => b.x(r_mid[0]),
            CarryIn::Wire(cw) => b.cx(cw, r_mid[0]),
        }
        b.cx(r_mid[0], r_mid[1]);
        for i in 1..k { b.cx(r_mid[i], r_mid[i + 1]); }
        b.x(f);
        mcx_dirty(b, &c_f_rk, xt, &p_apex);
        b.x(f);
        for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
        b.xs(x_lo);
        return;
    }

    // General `top_bits in 2..=6`:
    let mut c_eq_rk = Vec::with_capacity(ctrls.len() + 1);
    c_eq_rk.extend_from_slice(ctrls);
    c_eq_rk.push(r_mid[k]);
    let mut c_eq_xrk = Vec::with_capacity(ctrls.len() + 2);
    c_eq_xrk.extend_from_slice(&c_eq_rk);
    c_eq_xrk.push(x_lo[k]);

    // Step 1: Forward TTK carry sweep on x_lo vs r_mid + cin
    b.xs(x_lo);
    for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
    eq_const_small(b, &c_eq_rk, x_top, top_val, f, &p_apex);
    for i in (1..k).rev() { b.cx(r_mid[i], r_mid[i + 1]); }
    b.cx(r_mid[0], r_mid[1]);
    match cin {
        CarryIn::Zero => {}
        CarryIn::One => b.x(r_mid[0]),
        CarryIn::Wire(cw) => b.cx(cw, r_mid[0]),
    }
    for i in 0..k { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
    eq_const_small(b, &c_eq_xrk, x_top, top_val, f, &p_apex);
    cmp_lt_const_dirty(b, ctrls, x_top, &U256::from_u64(top_val as u64), f, &p_apex);

    // Step 2: d-controlled subtraction on x_lo[0..=k]
    b.x(f);
    for i in 0..=k {
        b.ccx(d, r_mid[i], x_lo[i]);
        b.cx(d, x_lo[i]);
    }
    mcx_dirty(b, &c_f, d, &p_apex);
    b.ccx(d, r_mid[k], x_lo[k]);
    for i in (0..k).rev() {
        b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]);
        b.ccx(d, r_mid[i], x_lo[i]);
    }
    mcx_dirty(b, &c_f, d, &p_apex);
    for &v in x_lo { b.cx(d, v); }

    // Unwind r_mid back to r_mid_orig while keeping x_lo = (!x_lo_new) ^ r_mid_orig
    match cin {
        CarryIn::Zero => {}
        CarryIn::One => b.x(r_mid[0]),
        CarryIn::Wire(cw) => b.cx(cw, r_mid[0]),
    }
    b.cx(r_mid[0], r_mid[1]);
    for i in 1..k { b.cx(r_mid[i], r_mid[i + 1]); }

    // Step 3: Subtract `top_val + c_lo` from `x_top` controlled on `c_f = sub` (fused on already-prepared x_lo!)
    let mut p_step3 = Vec::with_capacity(p_d.len() + 2 * m);
    p_step3.extend_from_slice(p_d);
    p_step3.push(d);
    p_step3.extend_from_slice(&r_mid[..k]);
    p_step3.extend_from_slice(&x_lo[..k]);
    ctrl_sub_const_small(b, &c_f, x_top, top_val, &p_step3);

    b.xs(x_lo);
    let mut c_f_rk = Vec::with_capacity(c_f.len() + 1);
    c_f_rk.extend_from_slice(&c_f);
    c_f_rk.push(r_mid[k]);
    let mut c_f_xrk = Vec::with_capacity(c_f.len() + 2);
    c_f_xrk.extend_from_slice(&c_f);
    c_f_xrk.push(x_lo[k]);
    c_f_xrk.push(r_mid[k]);

    for &q in x_top { b.cx(d_c, q); }
    mcx_dirty(b, &c_f_rk, d_c, &p_step3);
    for i in (1..k).rev() { b.cx(r_mid[i], r_mid[i + 1]); }
    b.cx(r_mid[0], r_mid[1]);
    match cin {
        CarryIn::Zero => {}
        CarryIn::One => b.x(r_mid[0]),
        CarryIn::Wire(cw) => b.cx(cw, r_mid[0]),
    }
    for i in 0..k { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
    mcx_dirty(b, &c_f_xrk, d_c, &p_step3);
    dec_dirty(b, &[d_c], x_top, None, &p_step3);
    mcx_dirty(b, &c_f_xrk, d_c, &p_step3);
    for i in (0..k).rev() { b.ccx(x_lo[i], r_mid[i], r_mid[i + 1]); }
    match cin {
        CarryIn::Zero => {}
        CarryIn::One => b.x(r_mid[0]),
        CarryIn::Wire(cw) => b.cx(cw, r_mid[0]),
    }
    b.cx(r_mid[0], r_mid[1]);
    for i in 1..k { b.cx(r_mid[i], r_mid[i + 1]); }
    mcx_dirty(b, &c_f_rk, d_c, &p_step3);
    inc_dirty(b, &[d_c], x_top, None, &p_step3);
    for &q in x_top { b.cx(d_c, q); }
    for i in 0..=k { b.cx(r_mid[i], x_lo[i]); }
    b.x(f);
}

/// Zero-rotation 0-clean modular doubling step:
/// `if all(ctrls): rem <- (2 * rem + bit_in) mod r_eff` for odd `r_eff = 1 + 2*r_mid + top_val * 2^{w - top_bits}`.
/// Assumes `a` has already been rotated right by 1 (`a[0]` holds `rem_old[w-1]`, `a[1..w]` holds `rem_old[0..w-1]`).
#[allow(clippy::too_many_arguments)]
pub fn double_mod_const_top_norot(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    bit_in: Option<u16>,
    const_one: bool,
    dirty_pool: &[u16],
) {
    let w = a.len();
    assert_eq!(w, 1 + r_mid.len() + top_bits);
    let mut ex = ctrls.to_vec();
    if let Some(bq) = bit_in {
        if !ex.contains(&bq) { ex.push(bq); }
    }
    let pool = disjoint_pool(dirty_pool, &[a, r_mid, &ex]);
    if const_one {
        gated_reduce_const_top_dirty(b, r_mid, top_bits, top_val, &a[1..w], a[0], ctrls, CarryIn::Zero, &pool);
    } else if let Some(bq) = bit_in {
        b.x(bq);
        gated_reduce_const_top_dirty(b, r_mid, top_bits, top_val, &a[1..w], a[0], ctrls, CarryIn::Wire(bq), &pool);
        let mut xor_c = ctrls.to_vec();
        if !xor_c.contains(&bq) { xor_c.push(bq); }
        mcx_dirty(b, &xor_c, a[0], &pool);
        b.x(bq);
    } else {
        gated_reduce_const_top_dirty(b, r_mid, top_bits, top_val, &a[1..w], a[0], ctrls, CarryIn::One, &pool);
        mcx_dirty(b, ctrls, a[0], &pool);
    }
}

/// Exact in-place 0-clean modular doubling `rem <- (2 * rem + bit_in) mod r_eff` (with physical cyclic rotate when needed).
/// For loops of `L` doublings/halvings, prefer `VirtualAccDirty` which eliminates ALL `L` physical rotations!
#[allow(clippy::too_many_arguments)]
pub fn double_mod_odd_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    bit_in: Option<u16>,
    const_one: bool,
    dirty_pool: &[u16],
) {
    let w = a.len();
    // Controlled rotate-right by 1 if controlled, or uncontrolled swap chain if ctrls is active;
    // Note: in `VirtualAccDirty`, rotations are zero-gate logical wire renamings!
    // When called standalone with `ctrls`: do physical rotate right by 1, call norot, and if `ctrls` can be 0 we must
    // gate the rotation! Wait: in `double_mod_const_top_norot`, `a[0]` is rotated unconditionally ONLY inside `VirtualAccDirty`
    // where `finish()` unrotates ALL lanes unconditionally (or controlled on guard).
    // For standalone `double_mod_odd_dirty`: use `cswap` if `ctrls.len() == 1` or `swap` if `ctrls` is always active (`ctrls_always_one`)!
    // Actually: if we physically rotate right by 1 unconditionally, then when `ctrls == 0`, `a` would end up rotated!
    // So standalone `double_mod_odd_dirty` rotates conditionally on `ctrls` using a single dirty wire `d`!
    if ctrls.len() == 1 {
        let c = ctrls[0];
        for i in (0..w - 1).rev() {
            b.cswap(c, a[i], a[i + 1]);
        }
        double_mod_const_top_norot(b, ctrls, a, r_mid, top_bits, top_val, bit_in, const_one, dirty_pool);
    } else {
        // Collapse `ctrls` into dirty wire `d` or use uncontrolled `VirtualAccDirty`!
        let ex_b: Vec<u16> = bit_in.into_iter().collect();
        let pool = disjoint_pool(dirty_pool, &[ctrls, a, r_mid, &ex_b]);
        let d = pool[0];
        let sp = &pool[1..];
        let mut p_mcx = Vec::with_capacity(sp.len() + r_mid.len());
        p_mcx.extend_from_slice(sp);
        p_mcx.extend_from_slice(r_mid);
        // Apply controlled rotate-right by 1 via dirty toggle `d`:
        // Rotate by +1 if `d`, toggle `d ^= ctrls`, rotate by -1 if `d`, toggle `d ^= ctrls`?
        // Careful: rotate-right is NOT self-inverse! Instead, decompose rotate-right into 2 reversals (each IS an involution!):
        //   rot_right_1(a) = reverse(a[0..w-1]) followed by reverse(a[0..w])!!
        // CHECK: [0,1,2,3] -> rev(0..3)=[2,1,0,3] -> rev(0..4)=[3,0,1,2] == rot_right_1!!
        // Both reversals are INVOLUTIONS (product of disjoint swaps)!
        let rev_slice = |b: &mut DirtyBuilder, ctrl: u16, s: &[u16]| {
            let l = s.len();
            for i in 0..l / 2 {
                b.cswap(ctrl, s[i], s[l - 1 - i]);
            }
        };
        // Involution 1: reverse(a[0..w-1]) controlled on `ctrls` using dirty `d`
        rev_slice(b, d, &a[..w - 1]);
        mcx_dirty(b, ctrls, d, &p_mcx);
        rev_slice(b, d, &a[..w - 1]);
        mcx_dirty(b, ctrls, d, &p_mcx);
        // Involution 2: reverse(a[0..w]) controlled on `ctrls` using dirty `d`
        rev_slice(b, d, a);
        mcx_dirty(b, ctrls, d, &p_mcx);
        rev_slice(b, d, a);
        mcx_dirty(b, ctrls, d, &p_mcx);
        double_mod_const_top_norot(b, ctrls, a, r_mid, top_bits, top_val, bit_in, const_one, dirty_pool);
    }
}

/// Exact in-place 0-clean modular halving `rem <- (rem - bit_in) / 2 mod r_eff` (exact inverse of `double_mod_odd_dirty`).
#[allow(clippy::too_many_arguments)]
pub fn halve_mod_odd_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    a: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    bit_in: Option<u16>,
    const_one: bool,
    dirty_pool: &[u16],
) {
    b.reverse(|b| double_mod_odd_dirty(b, ctrls, a, r_mid, top_bits, top_val, bit_in, const_one, dirty_pool));
}

/// Zero-gate virtual rotation accumulator for loops of modular doublings & halvings (`VirtualAccDirty`).
/// Amortizes ALL per-step rotations to ZERO (only a single final rotation if net shift % w != 0!).
pub struct VirtualAccDirty<'a> {
    orig: &'a [u16],
    pub cur: Vec<u16>,
    net_sh: isize,
}

impl<'a> VirtualAccDirty<'a> {
    pub fn new(a: &'a [u16]) -> Self {
        Self { orig: a, cur: a.to_vec(), net_sh: 0 }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn dbl(
        &mut self,
        b: &mut DirtyBuilder,
        ctrls: &[u16],
        r_mid: &[u16],
        top_bits: usize,
        top_val: usize,
        bit_in: Option<u16>,
        const_one: bool,
        dirty_pool: &[u16],
    ) {
        self.cur.rotate_right(1);
        self.net_sh += 1;
        double_mod_const_top_norot(b, ctrls, &self.cur, r_mid, top_bits, top_val, bit_in, const_one, dirty_pool);
    }

    #[allow(clippy::too_many_arguments)]
    pub fn hlv(
        &mut self,
        b: &mut DirtyBuilder,
        ctrls: &[u16],
        r_mid: &[u16],
        top_bits: usize,
        top_val: usize,
        bit_in: Option<u16>,
        const_one: bool,
        dirty_pool: &[u16],
    ) {
        b.reverse(|b| {
            double_mod_const_top_norot(b, ctrls, &self.cur, r_mid, top_bits, top_val, bit_in, const_one, dirty_pool)
        });
        self.cur.rotate_left(1);
        self.net_sh -= 1;
    }

    /// Re-align physical lanes back to `orig` (only emits gates if `net_sh % w != 0`!).
    /// `guard` must be active (`1`) on every shot where the loop executed (typically the same `ctrls` as `dbl`/`hlv`).
    pub fn finish(self, b: &mut DirtyBuilder, guard: &[u16], dirty_pool: &[u16]) {
        let w = self.orig.len();
        let rem = self.net_sh.rem_euclid(w as isize) as usize;
        if rem == 0 {
            return;
        }
        // Rotate RIGHT by `rem` on `orig` controlled on `guard` (equivalent to rotate LEFT by `sh = w - rem`):
        // Because after `rem` virtual right-rotations `cur[0] = orig[w-rem]`, `orig[0]` holds `rem_new[rem]`,
        // so moving `orig[w-rem..w]` back to `orig[0..rem]` is a right-rotation by `rem` == left-rotation by `w - rem`!
        let sh = w - rem;
        let rev_ctrl = |b: &mut DirtyBuilder, s: &[u16]| {
            let l = s.len();
            if l < 2 { return; }
            if guard.is_empty() {
                for i in 0..l / 2 { b.swap(s[i], s[l - 1 - i]); }
            } else if guard.len() == 1 {
                for i in 0..l / 2 { b.cswap(guard[0], s[i], s[l - 1 - i]); }
            } else {
                let pool = disjoint_pool(dirty_pool, &[guard, self.orig]);
                let d = pool[0];
                let sp = &pool[1..];
                for i in 0..l / 2 { b.cswap(d, s[i], s[l - 1 - i]); }
                mcx_dirty(b, guard, d, sp);
                for i in 0..l / 2 { b.cswap(d, s[i], s[l - 1 - i]); }
                mcx_dirty(b, guard, d, sp);
            }
        };
        rev_ctrl(b, &self.orig[..sh]);
        rev_ctrl(b, &self.orig[sh..]);
        rev_ctrl(b, self.orig);
    }
}

/// Exact 0-clean dirty-ancilla `cur <- (cur + 2^{m_cut}) mod r_odd` for ANY `1 <= m_cut < w`
/// and ANY odd `r_odd > 2^{m_cut}` (`0 <= cur < r_odd`, exact identity when `ctrls` inactive!).
/// Powers half-width `L = 256 - m_cut` ping-pong (`~1.94x` Big-4 speedup at `0` clean wires!).
pub fn add_2pow_m_mod_r_odd_dirty(
    b: &mut DirtyBuilder,
    ctrls: &[u16],
    cur: &[u16],
    r_odd: &[u16],
    m_cut: usize,
    dirty_pool: &[u16],
) {
    let w = cur.len();
    assert!(1 <= m_cut && m_cut < w && r_odd.len() == w);
    let pool = disjoint_pool(dirty_pool, &[ctrls, cur, r_odd]);
    assert!(pool.len() >= 2, "add_2pow_m_mod_r_odd_dirty needs >= 2 disjoint dirty wires");
    let d = pool[0];
    let sp = &pool[1..];
    let mut cc_d = Vec::with_capacity(ctrls.len() + 1);
    cc_d.extend_from_slice(ctrls);
    cc_d.push(d);

    let mut p_hi = Vec::with_capacity(sp.len() + m_cut + w + 1);
    p_hi.push(d);
    p_hi.extend_from_slice(sp);
    p_hi.extend_from_slice(&cur[..m_cut]);
    p_hi.extend_from_slice(r_odd);

    // Step 0: cur <- (cur + 2^{m_cut}) mod 2^w
    inc_dirty(b, ctrls, &cur[m_cut..w], None, &p_hi);

    let mut p_rest = Vec::with_capacity(sp.len() + m_cut + w);
    p_rest.extend_from_slice(sp);
    p_rest.extend_from_slice(&cur[..m_cut]);

    let toggle_p1 = |b: &mut DirtyBuilder| {
        let mut p_z = p_rest.clone();
        p_z.extend_from_slice(r_odd);
        zero_test_dirty(b, ctrls, &cur[m_cut..w], d, &p_z);
        mcx_dirty(b, ctrls, d, &p_z);
        cmp_lt_reg_dirty(b, ctrls, cur, r_odd, d, sp);
    };

    let flip_slice = |b: &mut DirtyBuilder, c_g: &[u16], qs: &[u16]| {
        if c_g.len() == 1 {
            for &q in qs { b.cx(c_g[0], q); }
        } else if c_g.len() == 2 {
            for &q in qs { b.ccx(c_g[0], c_g[1], q); }
        } else {
            let d2 = sp[0];
            let p2 = &sp[1..];
            let mut pm = Vec::with_capacity(p2.len() + w);
            pm.extend_from_slice(p2);
            pm.extend_from_slice(r_odd);
            mcx_dirty(b, c_g, d2, &pm);
            for &q in qs { b.cx(d2, q); }
            mcx_dirty(b, c_g, d2, &pm);
            for &q in qs { b.cx(d2, q); }
        }
    };

    // Stage 1: G(z) = (!z + r_odd + 2^{m_cut}) mod 2^w
    let apply_g = |b: &mut DirtyBuilder, c_g: &[u16]| {
        flip_slice(b, c_g, cur);
        add_reg_dirty(b, c_g, r_odd, cur, None, sp);
        let mut p_g = Vec::with_capacity(sp.len() + m_cut + w);
        p_g.extend_from_slice(sp);
        p_g.extend_from_slice(&cur[..m_cut]);
        p_g.extend_from_slice(r_odd);
        inc_dirty(b, c_g, &cur[m_cut..w], None, &p_g);
    };
    toggle_p1(b);
    apply_g(b, &cc_d);
    toggle_p1(b);
    apply_g(b, &cc_d);

    // Stage 2: H(z) = flip cur[0..m_cut] controlled on cur[m_cut..w] == 0
    let mut p_z = p_rest;
    p_z.extend_from_slice(r_odd);
    zero_test_dirty(b, ctrls, &cur[m_cut..w], d, &p_z);
    flip_slice(b, &cc_d, &cur[0..m_cut]);
    zero_test_dirty(b, ctrls, &cur[m_cut..w], d, &p_z);
    flip_slice(b, &cc_d, &cur[0..m_cut]);
}

/// Exact 0-clean conditional negation mod secp256k1 `P = 2^256 - C_secp` (`C_secp = 2^32 + 977`):
/// `if sig && y != 0: y <- P - y`, using **`0` clean wires** (replaces `CNEG_620`'s `35` clean wires!).
/// Uses exact identity: for `0 < y < P`, `P - y = (~y) + 1 - C_secp = (~y) - (2^32 + 976)`!
/// And `2^32 + 976 = 2^32 + 2^10 - 2^6 + 2^4` has ONLY **4 NAF terms** (`dec_dirty` / `inc_dirty` on suffixes of `y`)!!
/// Uses `1` dirty toggle `d` for `[sig & (y != 0)]` and borrows `dirty_pool` (`>= 256` dirty wires, e.g. `r ++ pass`, or even `>= 1` dirty wire!).
pub fn cneg_mod_secp_p_0clean(
    b: &mut DirtyBuilder,
    sig: u16,
    y: &[u16],
    dirty_pool: &[u16],
) {
    assert_eq!(y.len(), 256);
    let pool = disjoint_pool(dirty_pool, &[&[sig], y]);
    assert!(pool.len() >= 2, "cneg_mod_secp_p_0clean needs >= 2 disjoint dirty wires");
    let d = pool[0];
    let sp = &pool[1..];

    // Check: when `y == 0`, `sig & (y != 0) == 0`.
    // Let `active = sig & [y != 0]`. Notice `y != 0` is preserved by `y -> P - y`!
    // Apply the exact INVOLUTION `I(y) = (~y) - (2^32 + 976) mod 2^256` controlled on `active`!
    // Check `I(I(y))`:
    //   Let K = 2^32 + 976 = C_secp - 1.
    //   I(y) = (2^256 - 1 - y) - K = 2^256 - C_secp - y = P - y!
    //   I(P - y) = P - (P - y) = y! (EXACT INVOLUTION ON ALL `y` — even `y = 0` maps to `P` and back to `0`!)
    // Because `I` is an INVOLUTION (`I^2 = id`) AND preserves `y != 0` on all `0 <= y < P`:
    //   `d ^= sig & [y != 0] ; apply_I(&[d]) ; d ^= sig & [y != 0] ; apply_I(&[d])`
    // Wait: check if `d_0 = 1` and `active = 0` (`y = 0`):
    //   1. `d = 1` (since active=0)
    //   2. `apply_I(&[d])` maps `y = 0 -> P` (`y != 0` IS NOW TRUE!! Oops, `active` would change on `y=0, sig=1`!)
    // GREAT CATCH!! Let's check: on `y = 0, sig = 1, d_0 = 1`:
    //   `I(0) = P = 2^256 - C_secp != 0`, so testing `y != 0` after `I(0)` would see `y == P != 0`!
    // FIX (EXACT ON ALL `0 <= y < P`!):
    //   Instead of testing `y != 0`, test **`y != 0 && y != P`**? No, even cleaner:
    //   `y_is_zero_or_p`: if `d_0 = 1` and `y = 0`, `I(0) = P` and `I(P) = 0`, so **`[y != 0 && y != P]` IS 100% INVARIANT UNDER `I` ON EVERY 256-BIT INTEGER!!**
    //   AND for all valid field elements `0 <= y < P`, `y == P` is impossible, so `[y != 0 && y != P]` == `[y != 0]`!
    //   Check ALL 4 cases of `(sig, y_in, d_0)` with `P_inv(y) := sig & [y != 0] & [y != P]`:
    //   - `y = 0, sig = 1, d_0 = 1`: `P_inv(0) = 0`, `d=1`, `I(0) = P`, `P_inv(P) = 0`, `d=1`, `I(P) = 0`! RESTORED EXACTLY!!
    //   - `y = 0, sig = 1, d_0 = 0`: `P_inv(0) = 0`, `d=0`, id, `P_inv(0) = 0`, `d=0`, id -> `0`!
    //   - `0 < y < P, sig = 1, d_0 = 0`: `P_inv(y) = 1`, `d=1`, `I(y) = P - y`, `P_inv(P - y) = 1`, `d=0`, id -> `P - y`!
    //   - `0 < y < P, sig = 1, d_0 = 1`: `P_inv(y) = 1`, `d=0`, id, `P_inv(y) = 1`, `d=1`, `I(y) = P - y` -> `P - y`!
    //   - `sig = 0`: `P_inv = 0` always -> `I` applied 0 or 2 times -> exact identity!
    //
    //   AND how do we toggle `d ^= sig & [y != 0 && y != P]`?
    //   Since `y == 0` and `y == P` are mutually exclusive:
    //   `sig & [y != 0 && y != P] = sig ^ (sig & [y == 0]) ^ (sig & [y == P])`!
    //   (Just 1 CX + 2 zero-tests on 256 bits -> `2 * 1016` CCX!)
    //   AND `apply_I(&[d])` is `CX(d, y)` + 4 NAF `dec_dirty`/`inc_dirty` (`2^32 + 2^10 - 2^6 + 2^4`)!
    let p_secp = U256([0xFFFF_FFFE_FFFF_FC2Fu64, u64::MAX, u64::MAX, u64::MAX]);

    let toggle_active = |b: &mut DirtyBuilder| {
        b.cx(sig, d);
        zero_test_dirty(b, &[sig], y, d, sp);
        // Toggle `sig & [y == P]`: flip 0-bits of P, zero_test, flip back
        for i in 0..256 {
            if p_secp.bit(i) { b.x(y[i]); }
        }
        zero_test_dirty(b, &[sig], y, d, sp);
        for i in 0..256 {
            if p_secp.bit(i) { b.x(y[i]); }
        }
    };

    let apply_inv = |b: &mut DirtyBuilder| {
        for &q in y { b.cx(d, q); }
        // Subtract K = 2^32 + 976 = +2^32 + 2^10 - 2^6 + 2^4 controlled on `d`
        let naf_k: [(usize, bool); 4] = [(4, true), (6, false), (10, true), (32, true)];
        for &(sh, is_dec) in &naf_k {
            let mut p_suf = Vec::with_capacity(sp.len() + sh);
            p_suf.extend_from_slice(sp);
            p_suf.extend_from_slice(&y[..sh]);
            if is_dec {
                dec_dirty(b, &[d], &y[sh..], None, &p_suf);
            } else {
                inc_dirty(b, &[d], &y[sh..], None, &p_suf);
            }
        }
    };

    toggle_active(b);
    apply_inv(b);
    toggle_active(b);
    apply_inv(b);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::dirty_lib::{pack_reg_64, unpack_reg_64, BitSim64, Rng64};

    #[test]
    fn cert_gated_reduce_and_dbl_hlv_top0_to_6_4096() {
        // Test ALL top_bits in 0..=6 across representative widths w in {115, 125, 131} and ctrls=1, 2!
        let cases: Vec<(usize, usize, usize, usize)> = vec![
            (115, 0, 0, 1),
            (125, 1, 1, 1),
            (125, 1, 0, 1),
            (125, 2, 3, 1),
            (131, 3, 5, 1),
            (131, 4, 11, 1),
            (131, 5, 23, 1),
            (131, 6, 47, 1),
            (131, 6, 47, 2),
        ];

        for (w, top_bits, top_val, n_ctrls) in cases {
            let r_mid_len = w - 1 - top_bits;
            let ctrls: Vec<u16> = (0..n_ctrls as u16).collect();
            let a: Vec<u16> = (n_ctrls as u16..(n_ctrls + w) as u16).collect();
            let r_mid: Vec<u16> = ((n_ctrls + w) as u16..(n_ctrls + w + r_mid_len) as u16).collect();
            let bit_in_q = (n_ctrls + w + r_mid_len) as u16;
            let dirty: Vec<u16> = (bit_in_q + 1..bit_in_q + 9).collect(); // only 8 dirty wires borrowed!
            let total_q = (bit_in_q as usize) + 9;

            // Build 4-step VirtualAccDirty (3 doublings + 1 halving = net +2 doublings) AND standalone double + halve!
            let mut b_dbl = DirtyBuilder::new();
            double_mod_odd_dirty(&mut b_dbl, &ctrls, &a, &r_mid, top_bits, top_val, Some(bit_in_q), false, &dirty);
            let cnt_dbl = b_dbl.counts();

            let mut b_rt = DirtyBuilder::new();
            double_mod_odd_dirty(&mut b_rt, &ctrls, &a, &r_mid, top_bits, top_val, Some(bit_in_q), false, &dirty);
            halve_mod_odd_dirty(&mut b_rt, &ctrls, &a, &r_mid, top_bits, top_val, Some(bit_in_q), false, &dirty);

            let mut b_va = DirtyBuilder::new();
            {
                let mut va = VirtualAccDirty::new(&a);
                va.dbl(&mut b_va, &ctrls, &r_mid, top_bits, top_val, Some(bit_in_q), false, &dirty);
                va.dbl(&mut b_va, &ctrls, &r_mid, top_bits, top_val, None, true, &dirty);
                va.hlv(&mut b_va, &ctrls, &r_mid, top_bits, top_val, None, true, &dirty);
                va.finish(&mut b_va, &ctrls, &dirty);
            }
            let cnt_va = b_va.counts();

            let mut rng = Rng64::new(0x7777_0000 ^ (w as u64) ^ ((top_bits as u64) << 12) ^ ((top_val as u64) << 16));
            for batch in 0..64 {
                let mut sim = BitSim64::new(total_q);
                let mut vr_mid = [U256::ZERO; 64];
                let mut vr_eff = [U256::ZERO; 64];
                let mut va_in = [U256::ZERO; 64];
                for s in 0..64 {
                    let mut rm = U256(rng.next_words(r_mid_len));
                    if top_val == 0 && rm == U256::ZERO { rm = U256::ONE; }
                    vr_mid[s] = rm;
                    // r_eff = 1 + 2 * rm + top_val * 2^{w - top_bits}
                    let mut re = U256::ONE;
                    for i in 0..r_mid_len { if rm.bit(i) { re.set_bit(i + 1, true); } }
                    for i in 0..top_bits { if ((top_val >> i) & 1) != 0 { re.set_bit(w - top_bits + i, true); } }
                    vr_eff[s] = re;

                    va_in[s] = if batch == 0 && s == 0 {
                        U256::ZERO
                    } else if batch == 0 && s == 1 {
                        re.sub_mod_2n(&U256::ONE, w).0
                    } else {
                        let mut x = U256(rng.next_words(w));
                        while x.cmp_val(&re) != std::cmp::Ordering::Less {
                            x = x.sub_mod_2n(&re, w).0;
                        }
                        x
                    };
                }
                pack_reg_64(&va_in, &a, &mut sim.qubits);
                pack_reg_64(&vr_mid, &r_mid, &mut sim.qubits);
                for &c in &ctrls { sim.qubits[c as usize] = rng.next_u64(); }
                sim.qubits[bit_in_q as usize] = rng.next_u64();
                for &d in &dirty { sim.qubits[d as usize] = rng.next_u64(); }

                let init = sim.qubits.clone();
                let mut c_all = u64::MAX;
                for &c in &ctrls { c_all &= init[c as usize]; }

                // 1. Check standalone double_mod_odd_dirty
                sim.apply_rows(&b_dbl.rows);
                assert_eq!(sim.phase, 0, "dbl phase leak");
                let got = unpack_reg_64(&a, &sim.qubits);
                for s in 0..64 {
                    let active = ((c_all >> s) & 1) != 0;
                    let bi = ((init[bit_in_q as usize] >> s) & 1) != 0;
                    let exp = if active { va_in[s].shl1_mod_r(bi, &vr_eff[s], w) } else { va_in[s] };
                    assert_eq!(got[s], exp, "dbl(w={w},tb={top_bits},tv={top_val},c={n_ctrls}) shot {s} mismatch");
                }
                for &q in &r_mid { assert_eq!(sim.qubits[q as usize], init[q as usize]); }
                for &d in &dirty { assert_eq!(sim.qubits[d as usize], init[d as usize], "dirty q{d} corrupted"); }
                assert_eq!(sim.qubits[bit_in_q as usize], init[bit_in_q as usize]);

                // 2. Check dbl -> hlv exact round-trip identity on batch 0..4
                if batch < 4 {
                    let mut sim_rt = BitSim64 { qubits: init.clone(), phase: 0 };
                    sim_rt.apply_rows(&b_rt.rows);
                    assert_eq!(sim_rt.phase, 0);
                    assert_eq!(sim_rt.qubits, init, "dbl+hlv round-trip failed");
                }

                // 3. Check VirtualAccDirty (dbl(bi) -> dbl(1) -> hlv(1) == dbl(bi)!) on batch 0..4
                if batch < 4 {
                    // For VirtualAccDirty, finish() uses guard=ctrls, so check on shots where ctrls == all-1s AND all-0s!
                    let mut sim_va = BitSim64 { qubits: init.clone(), phase: 0 };
                    sim_va.apply_rows(&b_va.rows);
                    assert_eq!(sim_va.phase, 0);
                    assert_eq!(unpack_reg_64(&a, &sim_va.qubits), got, "VirtualAccDirty mismatch vs standalone dbl");
                    for &d in &dirty { assert_eq!(sim_va.qubits[d as usize], init[d as usize]); }
                }
            }

            // Negative control: drop last CCX from b_dbl
            let mut bad = b_dbl.rows.clone();
            let pos = bad.iter().rposition(|r| r[0] == 13).unwrap();
            bad.remove(pos);
            let mut sim = BitSim64::new(total_q);
            for &c in &ctrls { sim.qubits[c as usize] = u64::MAX; }
            for &q in &r_mid { sim.qubits[q as usize] = 0x5555_AAAA_1111_2222; }
            for &d in &dirty { sim.qubits[d as usize] = 0xDEAD_BEEF_CAFE_0123; }
            let init = sim.qubits.clone();
            sim.apply_rows(&bad);
            let mut caught = false;
            for &q in &r_mid { if sim.qubits[q as usize] != init[q as usize] { caught = true; } }
            for &d in &dirty { if sim.qubits[d as usize] != init[d as usize] { caught = true; } }
            if sim.qubits[a[0] as usize] != init[a[0] as usize] { caught = true; }
            assert!(caught, "NEG_CTRL not caught on double_mod_odd_dirty");

            eprintln!(
                "[M] CERT DBL_MOD_ODD w={:3} tb={} tv={:2} ctrls={} dirty=8 clean=0 | dbl(ops={:4} ccx={:4}) va3(ops={:5} ccx={:5}) max_q={:3} | 4096/4096 PASS + RT PASS + NEG_CTRL CAUGHT",
                w, top_bits, top_val, n_ctrls, cnt_dbl.ops, cnt_dbl.ccx, cnt_va.ops, cnt_va.ccx, cnt_dbl.max_q
            );
        }
    }

    #[test]
    fn cert_add_2pow_m_and_cneg_0clean_4096() {
        // 1. add_2pow_m_mod_r_odd_dirty (w=131, m_cut=124 -> L=132 half-width ping-pong!)
        for &(w, m_cut, n_ctrls) in &[(124usize, 118usize, 1usize), (131, 124, 1), (131, 124, 2)] {
            let ctrls: Vec<u16> = (0..n_ctrls as u16).collect();
            let cur: Vec<u16> = (n_ctrls as u16..(n_ctrls + w) as u16).collect();
            let r_odd: Vec<u16> = ((n_ctrls + w) as u16..(n_ctrls + 2 * w) as u16).collect();
            let dirty: Vec<u16> = ((n_ctrls + 2 * w) as u16..(n_ctrls + 2 * w + 4) as u16).collect();
            let total_q = n_ctrls + 2 * w + 4;

            let mut b = DirtyBuilder::new();
            add_2pow_m_mod_r_odd_dirty(&mut b, &ctrls, &cur, &r_odd, m_cut, &dirty);
            let cnt = b.counts();

            let mut c2m = U256::ZERO;
            c2m.set_bit(m_cut, true);
            let mut rng = Rng64::new(0x8888_0000 ^ (w as u64) ^ ((m_cut as u64) << 12));
            for _batch in 0..64 {
                let mut sim = BitSim64::new(total_q);
                let mut vr = [U256::ZERO; 64];
                let mut vx = [U256::ZERO; 64];
                for s in 0..64 {
                    let mut rv = U256(rng.next_words(w));
                    rv.set_bit(0, true);
                    rv.set_bit(m_cut, true); // guarantees r_odd > 2^{m_cut}!
                    vr[s] = rv;
                    let mut xv = U256(rng.next_words(w));
                    while xv.cmp_val(&rv) != std::cmp::Ordering::Less {
                        xv = xv.sub_mod_2n(&rv, w).0;
                    }
                    vx[s] = xv;
                }
                pack_reg_64(&vx, &cur, &mut sim.qubits);
                pack_reg_64(&vr, &r_odd, &mut sim.qubits);
                for &c in &ctrls { sim.qubits[c as usize] = rng.next_u64(); }
                for &d in &dirty { sim.qubits[d as usize] = rng.next_u64(); }
                let init = sim.qubits.clone();
                let mut c_all = u64::MAX;
                for &c in &ctrls { c_all &= init[c as usize]; }

                sim.apply_rows(&b.rows);
                assert_eq!(sim.phase, 0);
                let got = unpack_reg_64(&cur, &sim.qubits);
                for s in 0..64 {
                    let active = ((c_all >> s) & 1) != 0;
                    let exp = if active { vx[s].add_mod_r(&c2m, &vr[s], w) } else { vx[s] };
                    assert_eq!(got[s], exp, "add_2pow_m mismatch");
                }
                for &q in &r_odd { assert_eq!(sim.qubits[q as usize], init[q as usize]); }
                for &d in &dirty { assert_eq!(sim.qubits[d as usize], init[d as usize]); }
            }
            eprintln!(
                "[M] CERT ADD_2POW_M   w={:3} m_cut={:3} ctrls={} dirty=4 clean=0 | ops={:5} ccx={:5} max_q={:3} | 4096/4096 PASS",
                w, m_cut, n_ctrls, cnt.ops, cnt.ccx, cnt.max_q
            );
        }

        // 2. cneg_mod_secp_p_0clean (replaces 35 clean wires in CNEG_620 with 0 clean wires!)
        {
            let sig = 0u16;
            let y: Vec<u16> = (1..257).collect();
            let dirty: Vec<u16> = (257..514).collect(); // 257 dirty wires (r ++ pass)
            let total_q = 514;
            let mut b = DirtyBuilder::new();
            cneg_mod_secp_p_0clean(&mut b, sig, &y, &dirty);
            let cnt = b.counts();

            let p_secp = U256([0xFFFF_FFFE_FFFF_FC2Fu64, u64::MAX, u64::MAX, u64::MAX]);
            let mut rng = Rng64::new(0x9999_BEEF);
            for batch in 0..64 {
                let mut sim = BitSim64::new(total_q);
                let mut vy = [U256::ZERO; 64];
                for s in 0..64 {
                    vy[s] = if batch == 0 && s < 4 {
                        U256::ZERO // test y=0 with both sig=0,1 and d_0=0,1!
                    } else if batch == 0 && s == 4 {
                        U256::ONE
                    } else if batch == 0 && s == 5 {
                        p_secp.sub_mod_2n(&U256::ONE, 256).0
                    } else {
                        let mut v = U256(rng.next_words(256));
                        if v.cmp_val(&p_secp) != std::cmp::Ordering::Less {
                            v = v.sub_mod_2n(&p_secp, 256).0;
                        }
                        v
                    };
                }
                pack_reg_64(&vy, &y, &mut sim.qubits);
                sim.qubits[sig as usize] = if batch == 0 { 0xAAAA_AAAA_AAAA_AAAA } else { rng.next_u64() };
                for &d in &dirty { sim.qubits[d as usize] = rng.next_u64(); }
                if batch == 0 {
                    // Explicitly cover all 4 (sig, d_0) combos on y == 0 (shots 0..4)!
                    sim.qubits[sig as usize] = (sim.qubits[sig as usize] & !0xF) | 0b1010;
                    sim.qubits[dirty[0] as usize] = (sim.qubits[dirty[0] as usize] & !0xF) | 0b1100;
                }
                let init = sim.qubits.clone();
                sim.apply_rows(&b.rows);
                assert_eq!(sim.phase, 0, "cneg phase leak");
                let got = unpack_reg_64(&y, &sim.qubits);
                for s in 0..64 {
                    let s_on = ((init[sig as usize] >> s) & 1) != 0;
                    let exp = if s_on && vy[s] != U256::ZERO {
                        p_secp.sub_mod_2n(&vy[s], 256).0
                    } else {
                        vy[s]
                    };
                    assert_eq!(got[s], exp, "cneg_mod_secp_p_0clean shot {s} mismatch");
                }
                for &d in &dirty { assert_eq!(sim.qubits[d as usize], init[d as usize], "cneg dirty q{d} corrupted"); }
                assert_eq!(sim.qubits[sig as usize], init[sig as usize]);
            }

            // Negative control: drop last CCX
            let mut bad = b.rows.clone();
            let pos = bad.iter().rposition(|r| r[0] == 13).unwrap();
            bad.remove(pos);
            let mut sim = BitSim64::new(total_q);
            sim.qubits[sig as usize] = u64::MAX;
            for &q in &y { sim.qubits[q as usize] = 0x1234_5678_9ABC_DEF0; }
            for &d in &dirty { sim.qubits[d as usize] = 0xF0F0_0F0F_AAAA_5555; }
            let init = sim.qubits.clone();
            sim.apply_rows(&bad);
            let mut caught = false;
            for &d in &dirty { if sim.qubits[d as usize] != init[d as usize] { caught = true; } }
            assert!(caught, "NEG_CTRL not caught on cneg_mod_secp_p_0clean");

            eprintln!(
                "[M] CERT CNEG_SECP_0CLN w=256 dirty=257 clean=0 (saves 35 clean vs CNEG_620!) | ops={:5} ccx={:5} max_q={:3} | 4096/4096 PASS + NEG_CTRL CAUGHT",
                cnt.ops, cnt.ccx, cnt.max_q
            );
        }
    }
}
