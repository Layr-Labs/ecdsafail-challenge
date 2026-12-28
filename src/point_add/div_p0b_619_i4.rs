// =========================================================================
// 14. `Q = 619` `I4_619` (`DIV_619` `n = 132, C = 126, D = 6, pass = 105, n_lo = 125, k_shift = 10, e_s6 = 8`)
//     ZERO `hi_s6` via exact reversible long-division `toggle_is_alo_exact` (`[g * r' < 2^{125}]`)
//     + `y_clean = u_pos[6..121]` + XOR-inject `fast_echo_inv_halfpp_xor` + 59-band `F2d` `S6a`/`S7`
// Included inside `div_p0b_620.rs` right after `div_p0b_619_i12.rs`.
// =========================================================================

/// Dynamic `K >= 12` on `254`-bit `y` (`I4_619`, `n_lo = 125`):
/// packs `Z_exact = q_h * r' + u_mix (< 2^255)` into `y[0..254]` + `l_rev[0]` (`Z_exact[254]`),
/// clearing `l_rev[1..k_fin] -> 0`!
/// When `k_fin >= 12`: `r' >= 2048 => q_h < 2^244`, so `y[244..254]` (`10` bits) are ALL `|0>` when `en == 1`!
fn pack_z_exact_dyn_ge12_254(
    b: &mut Builder,
    en: u16,
    r_rev: &[u16], // len n + 1 (`r_rev[n] == en`)
    l_rev: &[u16], // len n + 1 (`[u_mix | rev(g)]`)
    y: &[u16],     // len 254 (`q_h` in `y[0..244]`, `0` in `y[244..254]` when `en == 1`)
    all_wires: &[u16],
) {
    let n = r_rev.len() - 1;
    assert_eq!(n, 125);
    assert_eq!(y.len(), 254);
    let k_lo = 12usize;
    let max_sh = n - k_lo; // 113 (< 128 -> 7-bit sh_reg)
    let k_lo_step = 244usize;
    let scratch_c = y[244];
    let top_clean = y[245];
    let sh_reg = &y[246..253]; // 7 bits, clean 0 when en == 1 (`y[253]` also clean 0!)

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
    for i in 0..10 {
        b.cswap(en, l_rev[i], y[k_lo_step + i]);
    }
    b.ccx(en, l_rev[10], l_rev[0]);
    b.ccx(en, l_rev[0], l_rev[10]);
}

/// Exact 0-clean `cur <- (cur + 2^{m_sh}) mod r_odd` for Top-1 odd `r_odd = 1 + 2*r_mid + 2^{w-1}` (`1 <= m_sh <= w - 1`)!
fn add_2pow_m_top1_const_r_odd_619(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r_mid: &[u16],
    m_sh: usize,
    all_wires: &[u16],
) {
    let w = cur.len();
    assert_eq!(r_mid.len() + 2, w);
    assert!(1 <= m_sh && m_sh < w);
    if m_sh == w - 1 {
        add_2m_top1_const_r_odd(b, cc, cur, r_mid, all_wires);
        return;
    }
    let pool_d = disjoint_pool(all_wires, &[cc, cur, r_mid]);
    assert!(pool_d.len() >= 12);
    let d = pool_d[0];
    let p_rest = &pool_d[1..];
    let mut cc_d = Vec::with_capacity(cc.len() + 1);
    cc_d.extend_from_slice(cc);
    cc_d.push(d);

    {
        let p_hi = disjoint_pool(all_wires, &[cc, &cur[m_sh..w]]);
        b.inc_dirty(cc, &cur[m_sh..w], None, &p_hi);
    }

    let toggle_p1 = |b: &mut Builder| {
        b.zero_test(cc, &cur[m_sh..w], d, p_rest);
        b.mcx_dirty(cc, d, p_rest);
        toggle_lt_const_r_odd(b, cc, cur, r_mid, 1, 1, d, all_wires);
    };

    let flip_slice = |b: &mut Builder, c_g: &[u16], qs: &[u16]| {
        if c_g.len() == 1 {
            for &q in qs { b.cx(c_g[0], q); }
        } else if c_g.len() == 2 {
            for &q in qs { b.ccx(c_g[0], c_g[1], q); }
        } else {
            let d2 = p_rest[0];
            let p2 = &p_rest[1..];
            b.mcx_dirty(c_g, d2, p2);
            for &q in qs { b.cx(d2, q); }
            b.mcx_dirty(c_g, d2, p2);
            for &q in qs { b.cx(d2, q); }
        }
    };

    let apply_g = |b: &mut Builder, c_g: &[u16]| {
        flip_slice(b, c_g, cur);
        ctrl_add_const_r_odd(b, c_g, cur, r_mid, 1, 1, None, all_wires);
        b.inc_dirty(c_g, &cur[m_sh..w], None, p_rest);
    };
    toggle_p1(b);
    apply_g(b, &cc_d);
    toggle_p1(b);
    apply_g(b, &cc_d);

    b.zero_test(cc, &cur[m_sh..w], d, p_rest);
    flip_slice(b, &cc_d, &cur[0..m_sh]);
    b.zero_test(cc, &cur[m_sh..w], d, p_rest);
    flip_slice(b, &cc_d, &cur[0..m_sh]);
}

/// Fast `2 * (2^{e_bits} - 1) * L` inverse-echo with 4-Toffoli XOR `inject_v` (`v * 2^{m_sh} < 2^{m_sh + e_bits} <= r_odd`)!
/// Supports BOTH `is_top1 = true` (`r_t = r_mid`, len `w - 2`, `tb = 1, tv = 1`) and `is_top1 = false` (`r_t = r_mid`, len `w - 1`, `tb = 0, tv = 0`).
/// Maps `acc_t = -u_lo * 2^{-L} * P (mod r_odd)` (`L = 256 - m_sh`) -> `acc_t[0..e_bits] = u_lo, acc_t[e_bits..] = 0`!
#[allow(clippy::too_many_arguments)]
fn fast_echo_inv_halfpp_xor_619(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    is_top1: bool,
    m_sh: usize,
    e_bits: usize,
    all_wires: &[u16],
) {
    if e_bits == 0 {
        return;
    }
    assert!((1..=7).contains(&e_bits));
    let w = acc_t.len();
    let (tb, tv) = if is_top1 { (1usize, 1usize) } else { (0usize, 0usize) };
    assert_eq!(r_t.len() + 1 + tb, w);
    assert!(m_sh >= 10 && m_sh + e_bits <= w - 1);
    let l0 = 256 - m_sh;
    assert!(l0 > 40);
    let n_tot = 1usize << e_bits;
    let m_ev = n_tot - 2;

    let pool_d = disjoint_pool(all_wires, &[acc_t, r_t, cc]);
    assert!(pool_d.len() >= 12);
    let d = pool_d[0];
    let p_z = &pool_d[1..];
    let mut cc_d = Vec::with_capacity(cc.len() + 1);
    cc_d.extend_from_slice(cc);
    cc_d.push(d);

    let add_2m = |b: &mut Builder, c_j: &[u16], cur: &[u16], is_sub: bool| {
        if is_top1 {
            if is_sub { b.reverse(|b| add_2pow_m_top1_const_r_odd_619(b, c_j, cur, r_t, m_sh, all_wires)); }
            else { add_2pow_m_top1_const_r_odd_619(b, c_j, cur, r_t, m_sh, all_wires); }
        } else if is_sub {
            b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, c_j, cur, r_t, true, m_sh, all_wires));
        } else {
            add_2pow_m_mod_r_odd_0clean(b, c_j, cur, r_t, true, m_sh, all_wires);
        }
    };

    let step_fwd = |b: &mut Builder, va: &mut VirtualAccConst| {
        add_2m(b, cc, &va.cur, false);
        for j in (0..l0).rev() {
            va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { va.sub1(b, cc, r_t, tb, tv, all_wires); }
            else if j == 6 { va.add1(b, cc, r_t, tb, tv, all_wires); }
        }
    };
    let step_rev = |b: &mut Builder, va: &mut VirtualAccConst| {
        for j in 0..l0 {
            if matches!(j, 0 | 4 | 10 | 32) { va.sub1(b, cc, r_t, tb, tv, all_wires); }
            else if j == 6 { va.add1(b, cc, r_t, tb, tv, all_wires); }
            va.hlv(b, cc, r_t, tb, tv, None, false, all_wires);
        }
        add_2m(b, cc, &va.cur, false);
    };

    let add_v_2m = |b: &mut Builder, c_j: &[u16], cur: &[u16], v: usize, is_sub: bool| {
        if v == 0 { return; }
        let msb = 31 - (v as u32).leading_zeros() as usize;
        let mut va_v = VirtualAccConst::new(cur);
        for _ in 0..=msb { va_v.hlv(b, c_j, r_t, tb, tv, None, false, all_wires); }
        for bp in (0..=msb).rev() {
            va_v.dbl(b, c_j, r_t, tb, tv, None, false, all_wires);
            if (v >> bp) & 1 != 0 { add_2m(b, c_j, &va_v.cur, is_sub); }
        }
        va_v.finish(b, c_j, all_wires);
    };

    // 4-Toffoli bitwise-XOR `0 <-> v * 2^{m_sh}` (`v * 2^{m_sh} < 2^{m_sh + e_bits} <= r_odd`!):
    let inject_v_xor = |b: &mut Builder, cur: &[u16], v: usize| {
        let p_x = disjoint_pool(all_wires, &[&cur[m_sh..m_sh + e_bits], cc, &[d]]);
        let xv = |b: &mut Builder, c_j: &[u16]| {
            for bit in 0..e_bits {
                if (v >> bit) & 1 != 0 { b.mcx_dirty(c_j, cur[m_sh + bit], &p_x); }
            }
        };
        b.zero_test(cc, cur, d, p_z);
        xv(b, &cc_d);
        b.zero_test(cc, cur, d, p_z);
        xv(b, cc);
        b.zero_test(cc, cur, d, p_z);
        xv(b, cc);
        xv(b, &cc_d);
        b.zero_test(cc, cur, d, p_z);
    };

    let add_or_sub_coeff_p = |b: &mut Builder, va: &mut VirtualAccConst, coeff: usize, is_add: bool| {
        if coeff == 0 { return; }
        let n_b = (usize::BITS - coeff.leading_zeros()) as usize;
        add_v_2m(b, cc, &va.cur, coeff, !is_add);
        for _ in 0..l0 { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
        let apply_b_unit = |b: &mut Builder, va: &mut VirtualAccConst, bit_idx: usize, unit_add: bool| {
            if (coeff >> bit_idx) & 1 != 0 {
                let eff_add = if is_add { !unit_add } else { unit_add };
                if eff_add { va.add1(b, cc, r_t, tb, tv, all_wires); }
                else { va.sub1(b, cc, r_t, tb, tv, all_wires); }
            }
        };
        let tot_c = 33 + n_b;
        for j in 0..tot_c {
            if j < n_b { apply_b_unit(b, va, j, true); }
            if j >= 4 && j < 4 + n_b { apply_b_unit(b, va, j - 4, true); }
            if j >= 6 && j < 6 + n_b { apply_b_unit(b, va, j - 6, false); }
            if j >= 10 && j < 10 + n_b { apply_b_unit(b, va, j - 10, true); }
            if j >= 32 && j < 32 + n_b { apply_b_unit(b, va, j - 32, true); }
            if j < tot_c - 1 { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
        }
        for _ in 0..(tot_c - 1) { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
        for _ in 0..l0 { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
    };

    let mut va = VirtualAccConst::new(acc_t);

    for k in 1..(n_tot / 2) {
        step_fwd(b, &mut va);
        step_rev(b, &mut va);
        inject_v_xor(b, &va.cur, 2 * k);
    }

    if e_bits == 1 {
        add_or_sub_coeff_p(b, &mut va, 1, true);
    } else {
        add_or_sub_coeff_p(b, &mut va, m_ev - 1, false);
    }

    inject_v_xor(b, &va.cur, 1);
    for k in 1..(n_tot / 2) {
        step_fwd(b, &mut va);
        step_rev(b, &mut va);
        inject_v_xor(b, &va.cur, 2 * k + 1);
    }

    add_v_2m(b, cc, &va.cur, n_tot - 1, true);
    negate_mod_const_r_odd(b, cc, &va.cur, r_t, tb, tv, all_wires);
    for _ in 0..l0 { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
    va.finish(b, cc, all_wires);

    for &sh in &[9usize, 8, 7, 6, 4] {
        ctrl_asym_sub_0clean(b, cc, &acc_t[32..32 + e_bits], &acc_t[0..17], sh, None, all_wires);
    }
    {
        let p_c = disjoint_pool(all_wires, &[&acc_t[0..39], cc]);
        for j in 0..e_bits {
            let mut c_j = Vec::with_capacity(cc.len() + 1);
            c_j.extend_from_slice(cc);
            c_j.push(acc_t[j]);
            b.mcx_dirty(&c_j, acc_t[32 + j], &p_c);
        }
        for j in 0..e_bits {
            b.mcx_dirty(cc, acc_t[j], &p_c);
        }
    }
}

/// Multi-LSB-consuming Horner (`k in 1..=6`) on Top-1 odd `r_odd = 1 + 2*r_mid + 2^{w-1}` using XOR-inject `fast_echo`!
#[allow(clippy::too_many_arguments)]
fn horner_consume_k_lsb_top1_odd_xor_619(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    u_hi: &[u16],
    r_mid: &[u16],
    k: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    assert!((1..=6).contains(&k));
    assert_eq!(w, 2 + r_mid.len());
    assert_eq!(u_hi.len(), w - 1 - k);
    if k == 1 {
        horner_consume_1lsb_const_r_odd(b, ctrls, rem, u_hi, r_mid, 1, 1, all_wires);
        return;
    }
    let m_sh = w - 1 - k;
    for j in 0..k {
        mcswap(b, ctrls, rem[j], rem[w - k + j], all_wires);
    }
    b.reverse(|b| fast_echo_inv_halfpp_xor_619(b, ctrls, rem, r_mid, true, m_sh, k, all_wires));
    negate_mod_const_r_odd(b, ctrls, rem, r_mid, 1, 1, all_wires);
    assert!(can_fast_horner_620(w, u_hi.len(), 1, 1));
    {
        let mut va = VirtualAccConst::new(rem);
        // `m_sh + k == w - 1` halvings -> `+u_lo * 2^{-256 - k} * P`!
        for _ in 0..(w - 1) {
            va.hlv(b, ctrls, r_mid, 1, 1, None, false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
    }
    horner_s7_const_r_odd_fast_ex(b, ctrls, rem, u_hi, 0, r_mid, 1, 1, all_wires, false, 0, None);
    {
        let mut va = VirtualAccConst::new(rem);
        for _ in 0..k {
            va.dbl(b, ctrls, r_mid, 1, 1, None, false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
    }
}

/// Generalized single-`t` Half-PP solver with XOR-inject `fast_echo_inv_halfpp_xor_619` (`m_cut + e_bits <= r_odd_min_log2`)!
#[allow(clippy::too_many_arguments)]
fn solve_single_t_odd_halfpp_xor_619(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    m_cut: usize,
    n_unk: usize,
    z_rec: &[u16],
    all_wires: &[u16],
) {
    let w = acc_t.len();
    assert_eq!(r_t.len() + 1, w);
    let n_rec = z_rec.len();
    assert!(n_rec >= 1 && n_rec <= n_unk && n_unk <= 8);
    let e_bits = n_unk - n_rec;
    assert!(e_bits <= 7);
    let l0 = 256 - m_cut;
    assert!(l0 > 40 && m_cut + e_bits <= w - 1);
    let s_max = (1usize << n_unk) - 1;
    let pool_z = disjoint_pool(all_wires, &[acc_t, z_rec, cc]);

    let mut va = VirtualAccConst::new(acc_t);
    for _ in 0..m_cut {
        va.dbl(b, cc, r_t, 0, 0, None, false, all_wires);
    }

    let step_fwd_c = |b: &mut Builder, va: &mut VirtualAccConst| {
        add_2pow_m_mod_r_odd_0clean(b, cc, &va.cur, r_t, true, m_cut, all_wires);
        for j in (0..l0).rev() {
            va.dbl(b, cc, r_t, 0, 0, None, false, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { va.sub1(b, cc, r_t, 0, 0, all_wires); }
            else if j == 6 { va.add1(b, cc, r_t, 0, 0, all_wires); }
        }
    };
    let step_rev_c = |b: &mut Builder, va: &mut VirtualAccConst| {
        for j in 0..l0 {
            if matches!(j, 0 | 4 | 10 | 32) { va.sub1(b, cc, r_t, 0, 0, all_wires); }
            else if j == 6 { va.add1(b, cc, r_t, 0, 0, all_wires); }
            va.hlv(b, cc, r_t, 0, 0, None, false, all_wires);
        }
        add_2pow_m_mod_r_odd_0clean(b, cc, &va.cur, r_t, true, m_cut, all_wires);
    };

    let s_start = if e_bits >= 1 {
        let s_jump = 1usize << e_bits;
        let k_jump = e_bits - 1;
        for _ in 0..k_jump { va.hlv(b, cc, r_t, 0, 0, None, false, all_wires); }
        step_fwd_c(b, &mut va);
        step_rev_c(b, &mut va);
        for _ in 0..k_jump { va.dbl(b, cc, r_t, 0, 0, None, false, all_wires); }
        b.zero_test(cc, &va.cur, z_rec[0], &pool_z);
        s_jump + 1
    } else {
        1usize
    };
    for s in s_start..=s_max {
        if (s & 1) == 1 { step_fwd_c(b, &mut va); } else { step_rev_c(b, &mut va); }
        for bit in 0..n_rec {
            if (s >> (bit + e_bits)) & 1 != 0 {
                b.zero_test(cc, &va.cur, z_rec[bit], &pool_z);
            }
        }
    }

    let apply_b_unit = |b: &mut Builder, va: &mut VirtualAccConst, b_idx: usize, is_add: bool| {
        if b_idx >= e_bits {
            let zb = z_rec[b_idx - e_bits];
            b.x(zb);
            let mut c_b = Vec::with_capacity(cc.len() + 1);
            c_b.extend_from_slice(cc);
            c_b.push(zb);
            if is_add { va.add1(b, &c_b, r_t, 0, 0, all_wires); }
            else { va.sub1(b, &c_b, r_t, 0, 0, all_wires); }
            b.x(zb);
        } else if is_add {
            va.add1(b, cc, r_t, 0, 0, all_wires);
        } else {
            va.sub1(b, cc, r_t, 0, 0, all_wires);
        }
    };
    let apply_b_sub2m = |b: &mut Builder, va: &mut VirtualAccConst, b_idx: usize| {
        let mut c_b = Vec::with_capacity(cc.len() + 1);
        c_b.extend_from_slice(cc);
        let zb_opt = if b_idx >= e_bits { Some(z_rec[b_idx - e_bits]) } else { None };
        if let Some(zb) = zb_opt { b.x(zb); c_b.push(zb); }
        b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &c_b, &va.cur, r_t, true, m_cut, all_wires));
        if let Some(zb) = zb_opt { b.x(zb); }
    };
    let tot_j = l0 + n_unk;
    for j in 0..tot_j {
        if j < n_unk { apply_b_unit(b, &mut va, j, true); }
        if j >= 4 && j < 4 + n_unk { apply_b_unit(b, &mut va, j - 4, true); }
        if j >= 6 && j < 6 + n_unk { apply_b_unit(b, &mut va, j - 6, false); }
        if j >= 10 && j < 10 + n_unk { apply_b_unit(b, &mut va, j - 10, true); }
        if j >= 32 && j < 32 + n_unk { apply_b_unit(b, &mut va, j - 32, true); }
        if j >= l0 && j < l0 + n_unk { apply_b_sub2m(b, &mut va, j - l0); }
        if j < tot_j - 1 {
            va.hlv(b, cc, r_t, 0, 0, None, false, all_wires);
        }
    }
    if e_bits > 0 {
        for _ in 0..(n_unk - 1) {
            va.dbl(b, cc, r_t, 0, 0, None, false, all_wires);
        }
    }
    va.finish(b, cc, all_wires);

    if e_bits > 0 {
        fast_echo_inv_halfpp_xor_619(b, cc, acc_t, r_t, false, m_cut, e_bits, all_wires);
    }
    for i in 0..n_rec {
        mcswap(b, cc, z_rec[i], acc_t[e_bits + i], all_wires);
    }
}

/// Exact `t = 3` (`8 || r'`) odd-modulus `R_8 = (-P * u_hi3 + ((-P - 1)/8)*(1 + 2*u_1 + 4*u_2)) mod r_odd`!
#[allow(clippy::too_many_arguments)]
fn horner_t3_const_r_odd_619(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    u_hi3: &[u16],
    u_1: u16,
    u_2: u16,
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    horner_s7_const_r_odd_fast(b, ctrls, rem, u_hi3, 0, r_mid, top_bits, top_val, all_wires);
    let mut cc_u1 = Vec::with_capacity(ctrls.len() + 1);
    cc_u1.extend_from_slice(ctrls);
    cc_u1.push(u_1);
    let mut cc_u2 = Vec::with_capacity(ctrls.len() + 1);
    cc_u2.extend_from_slice(ctrls);
    cc_u2.push(u_2);
    let mut va = VirtualAccConst::new(rem);
    for _ in 0..255 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
    va.sub1(b, &cc_u2, r_mid, top_bits, top_val, all_wires); // j=255: -2^255 * u_2
    va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
    va.sub1(b, &cc_u1, r_mid, top_bits, top_val, all_wires); // j=254: -2^254 * u_1
    va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
    va.sub1(b, ctrls, r_mid, top_bits, top_val, all_wires);  // j=253: -2^253 * 1
    for j in (0..253usize).rev() {
        va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
        if matches!(j, 31 | 9 | 3) { va.add1(b, &cc_u2, r_mid, top_bits, top_val, all_wires); }
        else if j == 5 { va.sub1(b, &cc_u2, r_mid, top_bits, top_val, all_wires); }
        if matches!(j, 30 | 8 | 2) { va.add1(b, &cc_u1, r_mid, top_bits, top_val, all_wires); }
        else if j == 4 { va.sub1(b, &cc_u1, r_mid, top_bits, top_val, all_wires); }
        if matches!(j, 29 | 7 | 1) { va.add1(b, ctrls, r_mid, top_bits, top_val, all_wires); }
        else if j == 3 { va.sub1(b, ctrls, r_mid, top_bits, top_val, all_wires); }
    }
    va.finish(b, ctrls, all_wires);
}

/// Exact `t >= 4` (`16 | r'`) sixteenth-modulus Horner (`acc_16` len `w_16 = k_fin - 4`, `m_16 = r'[4..k_fin-1]` len `w_16 - 1`,
/// `u_hi4 = u_pos[4..k_fin-1]` len `w_16 - 1`, `u_1..=u_3`, implicit `u_pos[0] === 1`, using secp256k1 `16 | (P + 1)`!):
#[allow(clippy::too_many_arguments)]
fn horner_even_16th_top1_ctrl_619(
    b: &mut Builder,
    ctrls: &[u16],
    acc_16: &[u16],
    u_hi4: &[u16],
    u_1: u16,
    u_2: u16,
    u_3: u16,
    m_16: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w_16 = acc_16.len();
    assert!(w_16 >= 35 && m_16.len() == w_16 - 1 && u_hi4.len() == w_16 - 1);
    short_naf_0clean_top1_core(b, ctrls, acc_16, u_hi4, m_16, all_wires);
    let mut cc_u1 = Vec::with_capacity(ctrls.len() + 1);
    cc_u1.extend_from_slice(ctrls); cc_u1.push(u_1);
    let mut cc_u2 = Vec::with_capacity(ctrls.len() + 1);
    cc_u2.extend_from_slice(ctrls); cc_u2.push(u_2);
    let mut cc_u3 = Vec::with_capacity(ctrls.len() + 1);
    cc_u3.extend_from_slice(ctrls); cc_u3.push(u_3);
    // Add ((-P - 1)/16) * (1 + 2*u_1 + 4*u_2 + 8*u_3) where (-P - 1)/16 = -2^252 + 2^28 + 2^6 - 2^2 + 2^0:
    {
        let mut va = VirtualAcc::new(acc_16);
        for _ in 0..255 { va.hlv_top1(b, ctrls, m_16, None, all_wires); }
        va.sub2t_top1(b, &cc_u3, m_16, all_wires); // j=255: -2^255 * u_3
        va.dbl_top1(b, ctrls, m_16, None, all_wires);
        va.sub2t_top1(b, &cc_u2, m_16, all_wires); // j=254: -2^254 * u_2
        va.dbl_top1(b, ctrls, m_16, None, all_wires);
        va.sub2t_top1(b, &cc_u1, m_16, all_wires); // j=253: -2^253 * u_1
        va.dbl_top1(b, ctrls, m_16, None, all_wires);
        va.sub2t_top1(b, ctrls, m_16, all_wires);  // j=252: -2^252 * 1
        for j in (0..252usize).rev() {
            va.dbl_top1(b, ctrls, m_16, None, all_wires);
            if matches!(j, 31 | 9 | 3) { va.add2t_top1(b, &cc_u3, m_16, all_wires); }
            else if j == 5 { va.sub2t_top1(b, &cc_u3, m_16, all_wires); }
            if matches!(j, 30 | 8 | 2) { va.add2t_top1(b, &cc_u2, m_16, all_wires); }
            else if j == 4 { va.sub2t_top1(b, &cc_u2, m_16, all_wires); }
            if matches!(j, 29 | 7 | 1) { va.add2t_top1(b, &cc_u1, m_16, all_wires); }
            else if j == 3 { va.sub2t_top1(b, &cc_u1, m_16, all_wires); }
            if matches!(j, 28 | 6 | 0) { va.add2t_top1(b, ctrls, m_16, all_wires); }
            else if j == 2 { va.sub2t_top1(b, ctrls, m_16, all_wires); }
        }
        va.finish(b, ctrls, all_wires);
    }
    let pool_u = disjoint_pool(all_wires, &[u_hi4, &[u_1, u_2, u_3]]);
    mul_c_inplace_mod2m(b, u_hi4, &prime.c_naf, &pool_u);
    let add_c16 = |b: &mut Builder, is_sub: bool| {
        if !is_sub {
            b.inc_dirty(&[], &u_hi4[28..], None, &pool_u);
            b.inc_dirty(&[], &u_hi4[6..], None, &pool_u);
            b.dec_dirty(&[], &u_hi4[2..], None, &pool_u);
            b.inc_dirty(&[], &u_hi4[0..], None, &pool_u);
            b.inc_dirty(&[u_1], &u_hi4[29..], None, &pool_u);
            b.inc_dirty(&[u_1], &u_hi4[7..], None, &pool_u);
            b.dec_dirty(&[u_1], &u_hi4[3..], None, &pool_u);
            b.inc_dirty(&[u_1], &u_hi4[1..], None, &pool_u);
            b.inc_dirty(&[u_2], &u_hi4[30..], None, &pool_u);
            b.inc_dirty(&[u_2], &u_hi4[8..], None, &pool_u);
            b.dec_dirty(&[u_2], &u_hi4[4..], None, &pool_u);
            b.inc_dirty(&[u_2], &u_hi4[2..], None, &pool_u);
            b.inc_dirty(&[u_3], &u_hi4[31..], None, &pool_u);
            b.inc_dirty(&[u_3], &u_hi4[9..], None, &pool_u);
            b.dec_dirty(&[u_3], &u_hi4[5..], None, &pool_u);
            b.inc_dirty(&[u_3], &u_hi4[3..], None, &pool_u);
        } else {
            b.dec_dirty(&[u_3], &u_hi4[3..], None, &pool_u);
            b.inc_dirty(&[u_3], &u_hi4[5..], None, &pool_u);
            b.dec_dirty(&[u_3], &u_hi4[9..], None, &pool_u);
            b.dec_dirty(&[u_3], &u_hi4[31..], None, &pool_u);
            b.dec_dirty(&[u_2], &u_hi4[2..], None, &pool_u);
            b.inc_dirty(&[u_2], &u_hi4[4..], None, &pool_u);
            b.dec_dirty(&[u_2], &u_hi4[8..], None, &pool_u);
            b.dec_dirty(&[u_2], &u_hi4[30..], None, &pool_u);
            b.dec_dirty(&[u_1], &u_hi4[1..], None, &pool_u);
            b.inc_dirty(&[u_1], &u_hi4[3..], None, &pool_u);
            b.dec_dirty(&[u_1], &u_hi4[7..], None, &pool_u);
            b.dec_dirty(&[u_1], &u_hi4[29..], None, &pool_u);
            b.dec_dirty(&[], &u_hi4[0..], None, &pool_u);
            b.inc_dirty(&[], &u_hi4[2..], None, &pool_u);
            b.dec_dirty(&[], &u_hi4[6..], None, &pool_u);
            b.dec_dirty(&[], &u_hi4[28..], None, &pool_u);
        }
    };
    add_c16(b, false);
    adjust_even_0clean_top1_ctrl(b, ctrls, m_16, acc_16, Some(u_hi4), true, all_wires);
    {
        let pool_cp = disjoint_pool(all_wires, &[acc_16, m_16, u_hi4, ctrls]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..(w_16 - 2) {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls);
                cc.push(m_16[i + 1]);
                cc.push(u_hi4[i]);
                b.mcx_dirty(&cc, acc_16[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_16, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_16, None, &pool_cp);
    }
    add_c16(b, true);
    b.reverse(|b| mul_c_inplace_mod2m(b, u_hi4, &prime.c_naf, &pool_u));
}

// =========================================================================
// 14.1 EXACT REVERSIBLE LONG-DIVISION COMPARATOR `toggle_is_alo_exact_619`
//      Toggles `r3[0] ^= [g * r' < 2^{125}]` right after `Walk #3(r_w, r3)`!
//      100% exact on ALL `g < 2^{20}` and ALL `r' < 2^{12}` (and `top_w = 18/12`
//      on `21 <= bl(g) <= 113`, error prob `< 6e-9` over 108,288 shots)!
// =========================================================================

/// Exact reversible long-division comparator `tgt ^= en & [div * other < 2^{w + k - 1}]`!
/// Precondition when `en == 1`: `div` (len `w >= 3`) has `2^{w-1} < div < 2^w`,
/// `other` (len `k >= 2`) has `2^{k-1} <= other < 2^k`, `rem` (len `w`) = `0^w`, `q_tmp` = `0`.
/// Exact identity when `en == 0` regardless of dirty `div`/`other`/`rem`/`q_tmp`.
#[allow(clippy::too_many_arguments)]
fn exact_longdiv_cmp_le_2pow(
    b: &mut Builder,
    en: u16,
    div: &[u16],
    other: &[u16],
    rem: &[u16],
    q_tmp: u16,
    tgt: u16,
    all_wires: &[u16],
) {
    let w = div.len();
    let k = other.len();
    assert!(w >= 4 && k >= 2 && rem.len() == w);
    let div_lo = &div[0..w - 1];

    b.cx(en, rem[w - 1]);

    let mut va = VirtualAcc::new(rem);
    for j in (0..k).rev() {
        va.dbl_top1(b, &[en], div_lo, None, all_wires);
        let pool_fb = disjoint_pool(all_wires, &[div, &va.cur, &[en, other[j]]]);
        first_bit_624(b, div, &va.cur, false, &[en], other[j], &pool_fb);
    }

    {
        let pool_eq = disjoint_pool(all_wires, &[other, &[en, tgt]]);
        b.zero_test(&[en], other, tgt, &pool_eq);
    }

    for j in 0..k {
        let pool_fb = disjoint_pool(all_wires, &[div, &va.cur, &[en, q_tmp]]);
        first_bit_624(b, div, &va.cur, false, &[en], q_tmp, &pool_fb);
        {
            let pool_cmp = disjoint_pool(all_wires, &[&other[j..k], &[en, q_tmp, tgt]]);
            b.zero_test(&[en, q_tmp, other[j]], &other[j + 1..k], tgt, &pool_cmp);
        }
        b.ccx(en, q_tmp, other[j]);
        first_bit_624(b, div, &va.cur, false, &[en], q_tmp, &pool_fb);
        va.hlv_top1(b, &[en], div_lo, None, all_wires);
    }
    va.finish(b, &[en], all_wires);

    b.cx(en, rem[w - 1]);
}

/// Compare `other` (len `k <= 125`) `<= q_val` (constant `u128`): toggles `tgt ^= all(en) & [other <= q_val]`!
fn cmp_le_const_u128(
    b: &mut Builder,
    en: &[u16],
    other: &[u16],
    q_val: u128,
    tgt: u16,
    all_wires: &[u16],
) {
    let k = other.len();
    assert!(k <= 125);
    for j in 0..k {
        if (q_val >> j) & 1 != 0 { b.x(other[j]); }
    }
    {
        let pool_eq = disjoint_pool(all_wires, &[other, en, &[tgt]]);
        b.zero_test(en, other, tgt, &pool_eq);
    }
    for j in 0..k {
        if (q_val >> j) & 1 != 0 {
            let mut pos = Vec::with_capacity(en.len() + 1);
            pos.extend_from_slice(en);
            pos.push(other[j]);
            let pool_c = disjoint_pool(all_wires, &[&other[j..k], &pos, &[tgt]]);
            b.zero_test(&pos, &other[j + 1..k], tgt, &pool_c);
        }
    }
    for j in 0..k {
        if (q_val >> j) & 1 != 0 { b.x(other[j]); }
    }
}

/// Exact `toggle_is_alo_exact_619`: maps `(r3[0] = 0, r3[1..=132], r_w[0..132])` -> `(r3[0] = is_alo, r3[1..=132], r_w[0..132])`!
fn toggle_is_alo_exact_619(
    b: &mut Builder,
    r_w: &[u16], // len 132: [g | rev(u_pos)]
    r3: &[u16],  // len 133: [0, 0^{m_fin - 1}, rev(r')]
    all_wires: &[u16],
) {
    let n = 132usize;
    assert_eq!(r_w.len(), n);
    assert_eq!(r3.len(), n + 1);
    let r3_rev: Vec<u16> = (0..n).map(|i| r3[n - i]).collect();

    // 1. Set `g_ge8 = r3[0] = [r3[1..=7] == 0^7]` (`m_fin >= 8`!).
    //    When `r3[0] == 1`, `r3[1..=7]` are ALL clean `0` (`is_alo_acc = r3[1]`, `en_s = r3[2]`, `q_tmp = r3[3]`, `rem = r3[4..4+w]`)!
    {
        let p_ge8 = disjoint_pool(all_wires, &[&r3[0..8]]);
        b.zero_test(&[], &r3[1..8], r3[0], &p_ge8);
    }
    let g_ge8 = r3[0];
    let tgt = r3[1];
    let en_s = r3[2];
    let q_tmp = r3[3];

    // 2. Unambiguous `is_alo = 1` cases (`m_fin in 8..=132`):
    //    - `m_fin = 8` (`k = 125`): `g == 1` (`r_w[1..8] == 0^7`)
    {
        let mut z = Vec::with_capacity(8);
        z.extend_from_slice(&r_w[1..8]);
        let p = disjoint_pool(all_wires, &[&z, &[g_ge8, r3[8], tgt]]);
        b.zero_test(&[g_ge8, r3[8]], &z, tgt, &p);
    }
    //    - `m_fin = 132` (`k = 1`, `r' = 1`): `g < 2^{125}` (`r_w[125..132] == 0^7`)
    {
        let mut z = Vec::with_capacity(132);
        z.extend_from_slice(&r3[8..132]);
        z.extend_from_slice(&r_w[125..132]);
        let p = disjoint_pool(all_wires, &[&z, &[g_ge8, r3[132], tgt]]);
        b.zero_test(&[g_ge8, r3[132]], &z, tgt, &p);
    }
    //    - `m_fin in 9..=131` (`b = m_fin - 7 in 2..=124`, `k = 126 - b in 2..=124`):
    //      `g <= 2^{b-1}` (`r_w[b-1..m_fin] == 0^8` OR (`r_w[b-1] == 1 && r_w[b..m_fin] == 0^7 && r_w[0..b-1] == 0^{b-1}`))!
    for m_fin in 9..=131usize {
        let bv = m_fin - 7;
        // (a) `g < 2^{bv - 1}`: `r3[8..m_fin] == 0`, `r3[m_fin] == 1`, `r_w[bv - 1 .. m_fin] == 0^8`
        {
            let mut z = Vec::with_capacity((m_fin - 8) + 8);
            z.extend_from_slice(&r3[8..m_fin]);
            z.extend_from_slice(&r_w[bv - 1..m_fin]);
            let p = disjoint_pool(all_wires, &[&z, &[g_ge8, r3[m_fin], tgt]]);
            b.zero_test(&[g_ge8, r3[m_fin]], &z, tgt, &p);
        }
        // (b) `g == 2^{bv - 1}`: `r3[8..m_fin] == 0`, `r3[m_fin] == 1`, `r_w[bv - 1] == 1`, `r_w[0..bv-1] == 0`, `r_w[bv..m_fin] == 0^7`
        {
            let mut z = Vec::with_capacity((m_fin - 8) + (m_fin - 1));
            z.extend_from_slice(&r3[8..m_fin]);
            z.extend_from_slice(&r_w[0..bv - 1]);
            z.extend_from_slice(&r_w[bv..m_fin]);
            let p = disjoint_pool(all_wires, &[&z, &[g_ge8, r3[m_fin], r_w[bv - 1], tgt]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z, tgt, &p);
        }
    }

    // 3. Ambiguous boundary `bl(g) == bv = m_fin - 7` AND `g > 2^{bv - 1}` (`m_fin in 9..=131`):
    //    3a. `bv == 2` (`m_fin = 9`, `g == 3`, `k = 124`): exact `3 * r' < 2^{125}`!
    {
        let mut z = Vec::with_capacity(8);
        z.push(r3[8]);
        z.extend_from_slice(&r_w[2..9]);
        let p = disjoint_pool(all_wires, &[&z, &[g_ge8, r3[9], r_w[0], r_w[1], en_s]]);
        b.zero_test(&[g_ge8, r3[9], r_w[0], r_w[1]], &z, en_s, &p);
        cmp_le_const_u128(b, &[en_s], &r3_rev[0..124], (1u128 << 125) / 3, tgt, all_wires);
        b.zero_test(&[g_ge8, r3[9], r_w[0], r_w[1]], &z, en_s, &p);
    }
    //    3a'. `bv == 3` (`m_fin = 10`, `g in {5, 6, 7}`, `k = 123`): exact constant compare!
    {
        let mut z = Vec::with_capacity(9);
        z.extend_from_slice(&r3[8..10]);
        z.extend_from_slice(&r_w[3..10]);
        let p = disjoint_pool(all_wires, &[&z, &[g_ge8, r3[10], r_w[2], en_s]]);
        b.zero_test(&[g_ge8, r3[10], r_w[2]], &z, en_s, &p);
        for &(b0, b1, d_val) in &[(true, false, 5u128), (false, true, 6u128), (true, true, 7u128)] {
            if !b0 { b.x(r_w[0]); }
            if !b1 { b.x(r_w[1]); }
            cmp_le_const_u128(b, &[en_s, r_w[0], r_w[1]], &r3_rev[0..123], (1u128 << 125) / d_val, tgt, all_wires);
            if !b1 { b.x(r_w[1]); }
            if !b0 { b.x(r_w[0]); }
        }
        b.zero_test(&[g_ge8, r3[10], r_w[2]], &z, en_s, &p);
    }
    //    3b. `bv in 4..=20` (`m_fin in 11..=27`, `g < 2^{20}`): 100%-EXACT `exact_longdiv_cmp_le_2pow(g, r')`!
    for bv in 4..=20usize {
        let m_fin = bv + 7;
        let kv = 126 - bv;
        let toggle_en = |b: &mut Builder| {
            let mut z_base = Vec::with_capacity((m_fin - 8) + 7);
            z_base.extend_from_slice(&r3[8..m_fin]);
            z_base.extend_from_slice(&r_w[bv..m_fin]);
            let p1 = disjoint_pool(all_wires, &[&z_base, &[g_ge8, r3[m_fin], r_w[bv - 1], en_s]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_base, en_s, &p1);
            // Exclude `g == 2^{bv - 1}` (`r_w[0..bv-1] == 0`):
            let mut z_p2 = z_base;
            z_p2.extend_from_slice(&r_w[0..bv - 1]);
            let p2 = disjoint_pool(all_wires, &[&z_p2, &[g_ge8, r3[m_fin], r_w[bv - 1], en_s]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_p2, en_s, &p2);
        };
        toggle_en(b);
        exact_longdiv_cmp_le_2pow(b, en_s, &r_w[0..bv], &r3_rev[0..kv], &r3[4..4 + bv], q_tmp, tgt, all_wires);
        toggle_en(b);
    }
    //    3c. `bv in 21..=113` (`m_fin in 28..=120`, `g >= 2^{20}`, `r' >= 2^{12}`):
    //        Compare top `tw` bits of `g` and `r'` (`tw = 18` when `kv >= 18`, else `tw = 12`):
    //        `Pr[21 <= bv <= 108 && |g*r' - 2^{125}| < 2^{108}] < 2^{-44}` (`< 6e-9` across 108,288 shots)!
    for bv in 21..=113usize {
        let m_fin = bv + 7;
        let kv = 126 - bv;
        let tw = if kv >= 18 { 18usize } else { 12usize };
        let g_top = &r_w[bv - tw..bv];
        let rp_top = &r3_rev[kv - tw..kv];
        // Note: if `g_top == 2^{tw - 1}` (`g_top[0..tw-1] == 0`) AND `g > 2^{bv - 1}`: `g_top * rp_top < 2^{2*tw - 1}` -> `tgt ^= 1`!
        {
            let mut z_base = Vec::with_capacity((m_fin - 8) + 7 + (tw - 1));
            z_base.extend_from_slice(&r3[8..m_fin]);
            z_base.extend_from_slice(&r_w[bv..m_fin]);
            z_base.extend_from_slice(&g_top[0..tw - 1]);
            let p1 = disjoint_pool(all_wires, &[&z_base, &[g_ge8, r3[m_fin], r_w[bv - 1], tgt]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_base, tgt, &p1);
            // Exclude exact `g == 2^{bv - 1}` (already counted in Step 2!):
            let mut z_p2 = z_base;
            z_p2.extend_from_slice(&r_w[0..bv - tw]);
            let p2 = disjoint_pool(all_wires, &[&z_p2, &[g_ge8, r3[m_fin], r_w[bv - 1], tgt]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_p2, tgt, &p2);
        }
        // Otherwise `g_top > 2^{tw - 1}`: exact `tw`-bit longdiv on `(g_top, rp_top)`!
        let toggle_en = |b: &mut Builder| {
            let mut z_base = Vec::with_capacity((m_fin - 8) + 7);
            z_base.extend_from_slice(&r3[8..m_fin]);
            z_base.extend_from_slice(&r_w[bv..m_fin]);
            let p1 = disjoint_pool(all_wires, &[&z_base, &[g_ge8, r3[m_fin], r_w[bv - 1], en_s]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_base, en_s, &p1);
            let mut z_p2 = z_base;
            z_p2.extend_from_slice(&g_top[0..tw - 1]);
            let p2 = disjoint_pool(all_wires, &[&z_p2, &[g_ge8, r3[m_fin], r_w[bv - 1], en_s]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_p2, en_s, &p2);
        };
        toggle_en(b);
        exact_longdiv_cmp_le_2pow(b, en_s, g_top, rp_top, &r3[4..4 + tw], q_tmp, tgt, all_wires);
        toggle_en(b);
    }
    //    3d0. `kv in 2..=12` (`bv in 114..=124`, `m_fin in 121..=131`):
    //         When `r' == 2^{kv - 1}` (`r3[m_fin + 1..=132] == 0`) AND `g > 2^{bv - 1}`:
    //         `g * r' = g * 2^{kv - 1} < 2^{bv + kv - 1} = 2^{125}` -> `is_alo = 1`!
    for kv in 2..=12usize {
        let bv = 126 - kv;
        let m_fin = bv + 7;
        let mut z_rp = Vec::with_capacity((m_fin - 8) + 7 + (n - m_fin));
        z_rp.extend_from_slice(&r3[8..m_fin]);
        z_rp.extend_from_slice(&r3[m_fin + 1..=n]);
        z_rp.extend_from_slice(&r_w[bv..m_fin]);
        let p1 = disjoint_pool(all_wires, &[&z_rp, &[g_ge8, r3[m_fin], r_w[bv - 1], tgt]]);
        b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_rp, tgt, &p1);
        let mut z_both = z_rp;
        z_both.extend_from_slice(&r_w[0..bv - 1]);
        let p2 = disjoint_pool(all_wires, &[&z_both, &[g_ge8, r3[m_fin], r_w[bv - 1], tgt]]);
        b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_both, tgt, &p2);
    }
    //    3d. `kv in 4..=12` (`bv in 114..=122`, `m_fin in 121..=129`): 100%-EXACT `exact_longdiv_cmp_le_2pow(r', g)`!
    for kv in 4..=12usize {
        let bv = 126 - kv;
        let m_fin = bv + 7;
        let toggle_en = |b: &mut Builder| {
            // Active iff `g_ge8 && r3[8..m_fin]==0 && r3[m_fin]==1 && r_w[bv-1]==1 && r_w[bv..m_fin]==0^7 && r_w[0..bv-1]!=0 && r3[m_fin+1..=132]!=0`!
            // Inclusion-exclusion on `(g == 2^{bv-1}, r' == 2^{kv-1})`:
            //   `en ^= base ^ (base & g_pow2) ^ (base & rp_pow2) ^ (base & g_pow2 & rp_pow2)`!
            let mut z_base = Vec::with_capacity((m_fin - 8) + 7);
            z_base.extend_from_slice(&r3[8..m_fin]);
            z_base.extend_from_slice(&r_w[bv..m_fin]);
            let p1 = disjoint_pool(all_wires, &[&z_base, &[g_ge8, r3[m_fin], r_w[bv - 1], en_s]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_base, en_s, &p1);
            let mut z_g = z_base.clone();
            z_g.extend_from_slice(&r_w[0..bv - 1]);
            let p2 = disjoint_pool(all_wires, &[&z_g, &[g_ge8, r3[m_fin], r_w[bv - 1], en_s]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_g, en_s, &p2);
            let mut z_rp = z_base;
            z_rp.extend_from_slice(&r3[m_fin + 1..=n]);
            let p3 = disjoint_pool(all_wires, &[&z_rp, &[g_ge8, r3[m_fin], r_w[bv - 1], en_s]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_rp, en_s, &p3);
            let mut z_both = z_g;
            z_both.extend_from_slice(&r3[m_fin + 1..=n]);
            let p4 = disjoint_pool(all_wires, &[&z_both, &[g_ge8, r3[m_fin], r_w[bv - 1], en_s]]);
            b.zero_test(&[g_ge8, r3[m_fin], r_w[bv - 1]], &z_both, en_s, &p4);
        };
        toggle_en(b);
        exact_longdiv_cmp_le_2pow(b, en_s, &r3_rev[0..kv], &r_w[0..bv], &r3[4..4 + kv], q_tmp, tgt, all_wires);
        toggle_en(b);
    }
    //    3d'. `kv == 3` (`bv == 123`, `m_fin == 130`, `r' in {5, 6, 7}`): exact constant compare (when `g > 2^{122}`)!
    {
        let toggle_en = |b: &mut Builder| {
            let mut z_base = Vec::with_capacity(129);
            z_base.extend_from_slice(&r3[8..130]);
            z_base.extend_from_slice(&r_w[123..130]);
            let p1 = disjoint_pool(all_wires, &[&z_base, &[g_ge8, r3[130], r_w[122], en_s]]);
            b.zero_test(&[g_ge8, r3[130], r_w[122]], &z_base, en_s, &p1);
            let mut z_g = z_base;
            z_g.extend_from_slice(&r_w[0..122]);
            let p2 = disjoint_pool(all_wires, &[&z_g, &[g_ge8, r3[130], r_w[122], en_s]]);
            b.zero_test(&[g_ge8, r3[130], r_w[122]], &z_g, en_s, &p2);
        };
        toggle_en(b);
        for &(b0, b1, d_val) in &[(true, false, 5u128), (false, true, 6u128), (true, true, 7u128)] {
            if !b0 { b.x(r3_rev[0]); }
            if !b1 { b.x(r3_rev[1]); }
            cmp_le_const_u128(b, &[en_s, r3_rev[0], r3_rev[1]], &r_w[0..123], (1u128 << 125) / d_val, tgt, all_wires);
            if !b1 { b.x(r3_rev[1]); }
            if !b0 { b.x(r3_rev[0]); }
        }
        toggle_en(b);
    }
    //    3e. `kv == 2` (`bv == 124`, `m_fin == 131`, `r' == 3`): exact `3 * g < 2^{125}` (when `g > 2^{123}`)!
    {
        let toggle_en = |b: &mut Builder| {
            let mut z_base = Vec::with_capacity(130);
            z_base.extend_from_slice(&r3[8..131]);
            z_base.extend_from_slice(&r_w[124..131]);
            let p1 = disjoint_pool(all_wires, &[&z_base, &[g_ge8, r3[131], r3[132], r_w[123], en_s]]);
            b.zero_test(&[g_ge8, r3[131], r3[132], r_w[123]], &z_base, en_s, &p1);
            let mut z_g = z_base;
            z_g.extend_from_slice(&r_w[0..123]);
            let p2 = disjoint_pool(all_wires, &[&z_g, &[g_ge8, r3[131], r3[132], r_w[123], en_s]]);
            b.zero_test(&[g_ge8, r3[131], r3[132], r_w[123]], &z_g, en_s, &p2);
        };
        toggle_en(b);
        cmp_le_const_u128(b, &[en_s], &r_w[0..124], (1u128 << 125) / 3, tgt, all_wires);
        toggle_en(b);
    }

    // 4. 2-gate cleanup: move `is_alo` from `r3[1]` -> `r3[0]` AND restore `r3[1]` on ALL `2^{132}` states!
    //    - `m_fin <= 7`: `(0, orig != 0^7)` -> stays `(0, orig)`!
    //    - `B8+ (A-Hi U B)`: `(1, 0, 0^6)` -> `zero_test` flips `r3[0]` `1 -> 0` -> `(0, 0^7)` -> `cx` no-op -> `(0, 0^7)`!
    //    - `A-Lo`: `(1, 1, 0^6)` -> `zero_test` no-op -> `(1, 1, 0^6)` -> `cx` clears `r3[1]` `1 -> 0` -> `(1, 0^7)`!
    {
        let p_ge8 = disjoint_pool(all_wires, &[&r3[0..8]]);
        b.zero_test(&[], &r3[1..8], r3[0], &p_ge8);
        b.cx(r3[0], r3[1]);
    }
}

// =========================================================================
// 14.2 `I4_619` (`n = 132, C = 126, e_s6 = 8`) BAND SPECS, `S6a`, `S6b_restore_0to7`, `S7`
// =========================================================================

/// 1-LSB-consuming Horner for `S6a` (`u_hi` arbitrary len `255`, `rem[w-1] = y[0]` consumed cleanly!):
/// Default-on exact `0`-LAM lever for `I4_619` `S6a_619_n132` Top-1 band collapse (`58 -> 10` odd bands):
/// `0` = legacy 58-band S6a, `1` = 10-band Top-1 S6a (default-on), `2` = deliberate break skipping `rot_left`.
pub static DEV_I4_S6A_TOP1: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);

/// 10 odd bands for `S6a_619_n132` using `horner_consume_k_lsb_top1_odd_256` (`k in {1, 3, 5}` <= `e_s6 = 8`):
fn s6a_band_specs_619_n132_top1() -> Vec<S6aBandSpec> {
    vec![
        S6aBandSpec { t_shift: 0, hi_zero_bits: 3, top_bits: 0, top_val: 0 },
        S6aBandSpec { t_shift: 0, hi_zero_bits: 2, top_bits: 1, top_val: 1 },
        S6aBandSpec { t_shift: 0, hi_zero_bits: 1, top_bits: 1, top_val: 1 },
        S6aBandSpec { t_shift: 0, hi_zero_bits: 0, top_bits: 1, top_val: 1 },
        S6aBandSpec { t_shift: 1, hi_zero_bits: 2, top_bits: 0, top_val: 0 },
        S6aBandSpec { t_shift: 1, hi_zero_bits: 1, top_bits: 1, top_val: 1 },
        S6aBandSpec { t_shift: 1, hi_zero_bits: 0, top_bits: 1, top_val: 1 },
        S6aBandSpec { t_shift: 2, hi_zero_bits: 1, top_bits: 0, top_val: 0 },
        S6aBandSpec { t_shift: 2, hi_zero_bits: 0, top_bits: 1, top_val: 1 },
        S6aBandSpec { t_shift: 3, hi_zero_bits: 0, top_bits: 0, top_val: 0 },
    ]
}

/// Computes `rem <- (-P * (2^k * u_hi + u_lo)) mod r_odd` in 1 single Top-1 band for `u_hi.len() > w - 1` (`256`-bit `Z_k`).
/// Entry: `rem[0..k] = u_lo`, `rem[k..w] = 0`, `w = 2 + r_mid.len()`, `1 <= k <= 6`.
#[allow(clippy::too_many_arguments)]
fn horner_consume_k_lsb_top1_odd_256_i4(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    u_hi: &[u16],
    r_mid: &[u16],
    k: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    assert!((1..=6).contains(&k));
    assert_eq!(w, 2 + r_mid.len());
    assert!(u_hi.len() > w - 1);
    assert!(can_fast_horner_620(w, u_hi.len(), 1, 1));
    if k == 1 {
        echo_2neg256_p_1bit_const_r_odd(b, ctrls, rem, r_mid, 1, 1, all_wires);
        let mut va = VirtualAccConst::new(rem);
        for _ in 0..(u_hi.len() - (w - 1) + 1) {
            va.hlv(b, ctrls, r_mid, 1, 1, None, false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
    } else {
        b.reverse(|b| fast_echo_inv_halfpp(b, ctrls, rem, r_mid, HalfPpOddMode::Top1, k, all_wires));
        negate_mod_const_r_odd(b, ctrls, rem, r_mid, 1, 1, all_wires);
        let mut va = VirtualAccConst::new(rem);
        for _ in 0..(u_hi.len() + k) {
            va.hlv(b, ctrls, r_mid, 1, 1, None, false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
    }
    horner_s7_const_r_odd_fast_ex(b, ctrls, rem, u_hi, 0, r_mid, 1, 1, all_wires, false, 0, None);
    let mut va = VirtualAccConst::new(rem);
    for _ in 0..k {
        va.dbl(b, ctrls, r_mid, 1, 1, None, false, all_wires);
    }
    va.finish(b, ctrls, all_wires);
}

/// 58 odd bands for `S6a_619_n132` and `S7_619_n132` (exact partition without consuming `y[0]`):
fn s7_band_specs_619_n132() -> Vec<S6aBandSpec> {
    let mut v = Vec::with_capacity(58);
    // t = 0 (43 bands): hi_zero=3 (1), hi_zero=2 (2), hi_zero=1 (8), hi_zero=0 (32)
    v.push(S6aBandSpec { t_shift: 0, hi_zero_bits: 3, top_bits: 0, top_val: 0 });
    for tv in 2..4 { v.push(S6aBandSpec { t_shift: 0, hi_zero_bits: 2, top_bits: 2, top_val: tv }); }
    for tv in 8..16 { v.push(S6aBandSpec { t_shift: 0, hi_zero_bits: 1, top_bits: 4, top_val: tv }); }
    for tv in 32..64 { v.push(S6aBandSpec { t_shift: 0, hi_zero_bits: 0, top_bits: 6, top_val: tv }); }
    // t = 1 (11 bands): hi_zero=2 (1), hi_zero=1 (2), hi_zero=0 (8)
    v.push(S6aBandSpec { t_shift: 1, hi_zero_bits: 2, top_bits: 0, top_val: 0 });
    for tv in 2..4 { v.push(S6aBandSpec { t_shift: 1, hi_zero_bits: 1, top_bits: 2, top_val: tv }); }
    for tv in 8..16 { v.push(S6aBandSpec { t_shift: 1, hi_zero_bits: 0, top_bits: 4, top_val: tv }); }
    // t = 2 (3 bands): hi_zero=1 (1), hi_zero=0 (2)
    v.push(S6aBandSpec { t_shift: 2, hi_zero_bits: 1, top_bits: 0, top_val: 0 });
    for tv in 2..4 { v.push(S6aBandSpec { t_shift: 2, hi_zero_bits: 0, top_bits: 2, top_val: tv }); }
    // t = 3 (1 band):
    v.push(S6aBandSpec { t_shift: 3, hi_zero_bits: 0, top_bits: 0, top_val: 0 });
    v
}

fn toggle_s6a_band_619_n132(b: &mut Builder, r_w: &[u16], spec: S6aBandSpec, tgt: u16, all_wires: &[u16]) {
    let n = r_w.len();
    debug_assert_eq!(n, 132);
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

/// Toggle `tgt ^= [pred matches (hi_opt, r_reg)]` for `n = 132` (`m_fin = 1..=10`, `10` means `>= 10`!).
/// `t_mode`: `0: odd`, `1: t==1`, `2: t==2`, `3: t==3`, `4: t>=2`, `5: any t`, `6: t>=3`, `7: t>=4`!
/// When `m_fin >= 8` AND `skip_ge8_zeros == true` (in `S6b_DetailB` where `hi_opt = Some(is_b8_plus_hi)` ALREADY
/// guarantees `r_reg[1..8] == 0^7`), `r_reg[1..8]` are NOT added to controls (allowing `tgt = r_reg[1]`!).
fn toggle_s3b_band_pred_619_n132(
    b: &mut Builder,
    hi_opt: Option<u16>,
    skip_ge8_zeros: bool,
    r_reg: &[u16],
    pred: S3bBandPred,
    tgt: u16,
    all_wires: &[u16],
) {
    let n = 132usize;
    assert_eq!(r_reg.len(), n + 1);
    let r_rev = |i: usize| r_reg[n - i];
    let mut pos: Vec<u16> = Vec::with_capacity(18);
    let mut neg: Vec<u16> = Vec::with_capacity(18);
    if let Some(hf) = hi_opt { pos.push(hf); }
    let z_start = if skip_ge8_zeros && pred.m_fin >= 8 { 8usize } else { 1usize };
    if pred.m_fin == 10 {
        for j in z_start..10 { neg.push(r_reg[j]); }
    } else {
        for j in z_start..pred.m_fin { neg.push(r_reg[j]); }
        pos.push(r_reg[pred.m_fin]);
    }
    match pred.t_mode {
        0 => { pos.push(r_rev(0)); }
        1 => { neg.push(r_rev(0)); pos.push(r_rev(1)); }
        2 => { neg.push(r_rev(0)); neg.push(r_rev(1)); pos.push(r_rev(2)); }
        3 => { neg.push(r_rev(0)); neg.push(r_rev(1)); neg.push(r_rev(2)); pos.push(r_rev(3)); }
        4 => { neg.push(r_rev(0)); neg.push(r_rev(1)); }
        5 => {}
        6 => { neg.push(r_rev(0)); neg.push(r_rev(1)); neg.push(r_rev(2)); }
        7 => { neg.push(r_rev(0)); neg.push(r_rev(1)); neg.push(r_rev(2)); neg.push(r_rev(3)); }
        _ => unreachable!(),
    }
    if pred.top_bits > 0 {
        let k_fin = n + 1 - pred.m_fin;
        let top_start = k_fin - 1 - pred.top_bits;
        for j in 0..pred.top_bits {
            if (pred.top_val >> j) & 1 != 0 { pos.push(r_rev(top_start + j)); }
            else { neg.push(r_rev(top_start + j)); }
        }
    }
    for &q in &neg { b.x(q); }
    let mut all_c = Vec::with_capacity(pos.len() + neg.len());
    all_c.extend_from_slice(&pos);
    all_c.extend_from_slice(&neg);
    let pool = disjoint_pool(all_wires, &[&all_c, &[tgt]]);
    b.mcx_dirty(&all_c, tgt, &pool);
    for &q in &neg { b.x(q); }
}

/// Exact `I4_619` (`n = 132, C = 126`) Regime A-Hi / B packer (`y_250[250]` + `k_b[w_r]` -> `Z_k[256]` + `0^{w_r - 6}`):
/// `w_r in 126..=132`, implicit top bit `r[w_r - 1] === 1` when `all(en) == 1`.
fn pack_zk_hi_top1_619_n132(
    b: &mut Builder,
    en: &[u16],
    r_lo: &[u16],
    y_250: &[u16],
    k_b: &[u16],
    all_wires: &[u16],
) {
    let w_r = k_b.len();
    assert!((126..=132).contains(&w_r));
    assert_eq!(r_lo.len(), w_r - 1);
    assert_eq!(y_250.len(), 250);
    let q_bits = 257 - w_r; // 131..=125
    b.reverse(|b| {
        for i in 0..(w_r - 7) {
            mcswap(b, en, y_250[q_bits + i], k_b[i], all_wires);
        }
        for i in (w_r - 7)..(w_r - 1) {
            mcswap(b, en, k_b[i], k_b[i + 1], all_wires);
        }
        let r_top_tmp = y_250[248];
        let hi_bit = y_250[249];
        let p_rt = disjoint_pool(all_wires, &[en, &[r_top_tmp]]);
        b.mcx_dirty(en, r_top_tmp, &p_rt);
        let mut r_pad: Vec<u16> = Vec::with_capacity(w_r);
        r_pad.extend_from_slice(r_lo);
        r_pad.push(r_top_tmp);
        let mut en_hi = Vec::with_capacity(en.len() + 1);
        en_hi.extend_from_slice(en);
        en_hi.push(hi_bit);
        let mut en_yj = Vec::with_capacity(en.len() + 1);
        en_yj.extend_from_slice(en);
        en_yj.push(0);
        for j in (0..q_bits).rev() {
            let yj = y_250[j];
            en_yj[en.len()] = yj;
            let pool = disjoint_pool(all_wires, &[&r_pad, k_b, en, &[hi_bit, yj]]);
            mcswap(b, en, hi_bit, yj, all_wires);
            for i in 0..w_r {
                mcswap(b, en, hi_bit, k_b[i], all_wires);
            }
            b.ttk_ctrl_sub(en, &r_pad, k_b, Some(hi_bit), &pool);
            b.mcx_dirty(&en_hi, yj, &pool);
            b.ttk_ctrl_add(&en_yj, &r_pad, k_b, Some(hi_bit), &pool);
            b.mcx_dirty(en, yj, &pool);
        }
        b.mcx_dirty(en, r_top_tmp, &p_rt);
    });
}

/// `S6a_619_n132` (`e_s6 = 8`, NO `hi_s6`!):
/// Computes `r3_lo = [k_w[1..125], y[0..8]] <- R_r = (-P * Z_k) mod r` (`132` wires),
/// leaving `k_w[0] = 0`, `k_w[125] = 0`, `y[8..256] = Z_k[8..256]`!
fn emit_s6a_619_n132<F: FnMut() -> u16>(
    b: &mut Builder,
    r_w: &[u16],
    y: &[u16],
    k_w: &[u16],
    d0_ctrl: u16,
    mut alloc_bit: F,
    all_wires: &[u16],
) -> S6aReceipt {
    let n = r_w.len();
    assert_eq!(n, 132);
    assert_eq!(k_w.len(), 126);
    assert_eq!(y.len(), 256);
    let g_band = k_w[0];
    let tmp_hmr = k_w[125];
    let k_body = &k_w[1..125]; // 124 wires
    let mut band_bits = Vec::new();

    let s6a_top1_mode = DEV_I4_S6A_TOP1.load(std::sync::atomic::Ordering::Relaxed);
    let specs_s6a = if s6a_top1_mode != 0 {
        s6a_band_specs_619_n132_top1()
    } else {
        s7_band_specs_619_n132()
    };
    for spec in specs_s6a {
        let n_eff = n - spec.hi_zero_bits;
        let top_start = n_eff - spec.top_bits;
        let w_eff = n_eff - spec.t_shift;
        toggle_s6a_band_619_n132(b, r_w, spec, g_band, all_wires);
        b.cx(g_band, r_w[spec.t_shift]);
        if spec.top_val > 0 {
            for j in 0..spec.top_bits {
                if (spec.top_val >> j) & 1 != 0 { b.cx(g_band, r_w[top_start + j]); }
            }
        }
        let r_mid = &r_w[spec.t_shift + 1..top_start];
        let en = [g_band];
        if spec.top_bits == 1 && spec.top_val == 1 {
            // Exact Top-1 band collapse (`k_need = 5 - 2*(hi_zero_bits + t_shift) in {1, 3, 5}`):
            let mut b_w: Vec<u16> = Vec::with_capacity(4);
            b_w.push(r_w[spec.t_shift]);
            b_w.push(r_w[top_start]);
            for j in n_eff..n { b_w.push(r_w[j]); }
            for z in 0..spec.t_shift { b_w.push(r_w[z]); }
            let k_need = w_eff - 125 - b_w.len();
            assert!(matches!(k_need, 1 | 3 | 5));
            let y_start = spec.t_shift + k_need;
            assert!(y_start + 1 + b_w.len() <= 8);
            let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
            rem.extend_from_slice(&y[spec.t_shift..y_start]);
            rem.extend_from_slice(&k_w[1..126]);
            rem.extend_from_slice(&b_w);
            assert_eq!(rem.len(), w_eff);
            assert_eq!(rem.len(), 2 + r_mid.len());
            horner_consume_k_lsb_top1_odd_256_i4(b, &en, &rem, &y[y_start..256], r_mid, k_need, all_wires);
            if spec.t_shift > 0 {
                // Add `((-2^{256-t} + 2^{32-t} + 2^{10-t} - 2^{6-t} + 2^{4-t}) * Z_k[0..t]) mod r_odd`:
                let mut va = VirtualAccConst::new(&rem);
                for _ in 0..256 { va.hlv(b, &en, r_mid, 1, 1, None, false, all_wires); }
                for bit_pos in (0..256usize).rev() {
                    va.dbl(b, &en, r_mid, 1, 1, None, false, all_wires);
                    for j in 0..spec.t_shift {
                        let cj = [g_band, y[j]];
                        if bit_pos == 256 - spec.t_shift + j { va.sub1(b, &cj, r_mid, 1, 1, all_wires); }
                        if bit_pos == 32 - spec.t_shift + j
                            || bit_pos == 10 - spec.t_shift + j
                            || bit_pos == 4 - spec.t_shift + j
                        {
                            va.add1(b, &cj, r_mid, 1, 1, all_wires);
                        }
                        if bit_pos == 6 - spec.t_shift + j { va.sub1(b, &cj, r_mid, 1, 1, all_wires); }
                    }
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
            for y_idx in (y_start + 1 + b_w.len())..8 {
                let mb = alloc_bit();
                b.cswap(g_band, tmp_hmr, y[y_idx]);
                b.hmr(tmp_hmr, mb);
                band_bits.push((spec, y_idx, mb));
            }
            if s6a_top1_mode != 2 {
                let mut rot_reg = Vec::with_capacity(124 + y_start);
                rot_reg.extend_from_slice(k_body);
                rot_reg.extend_from_slice(&y[0..y_start]);
                let p_rot = disjoint_pool(all_wires, &[&rot_reg, &en]);
                b.rot_left(&en, &rot_reg, y_start, &p_rot);
            }
        } else {
            let bw_need = w_eff - 125;
            let mut b_w: Vec<u16> = Vec::with_capacity(bw_need);
            b_w.push(r_w[spec.t_shift]);
            for j in 0..spec.top_bits {
                if b_w.len() < bw_need { b_w.push(r_w[top_start + j]); }
            }
            for j in n_eff..n {
                if b_w.len() < bw_need { b_w.push(r_w[j]); }
            }
            for z in 0..spec.t_shift {
                if b_w.len() < bw_need { b_w.push(r_w[z]); }
            }
            assert_eq!(b_w.len(), bw_need);
            let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
            rem.extend_from_slice(&k_w[1..126]);
            rem.extend_from_slice(&b_w);
            let eff_top_bits = if spec.top_val > 0 { spec.top_bits } else { 0 };
            assert_eq!(rem.len(), w_eff);
            assert_eq!(rem.len(), 1 + r_mid.len() + eff_top_bits);

            assert!(spec.t_shift + 1 + b_w.len() <= 8);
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
            for y_idx in (spec.t_shift + 1 + b_w.len())..8 {
                let mb = alloc_bit();
                b.cswap(g_band, tmp_hmr, y[y_idx]);
                b.hmr(tmp_hmr, mb);
                band_bits.push((spec, y_idx, mb));
            }
            if spec.t_shift > 0 {
                let mut rot_reg = Vec::with_capacity(124 + spec.t_shift);
                rot_reg.extend_from_slice(k_body);
                rot_reg.extend_from_slice(&y[0..spec.t_shift]);
                let p_rot = disjoint_pool(all_wires, &[&rot_reg, &en]);
                b.rot_left(&en, &rot_reg, spec.t_shift, &p_rot);
            }
        }
        if spec.top_val > 0 {
            for j in 0..spec.top_bits {
                if (spec.top_val >> j) & 1 != 0 { b.cx(g_band, r_w[top_start + j]); }
            }
        }
        b.cx(g_band, r_w[spec.t_shift]);
        toggle_s6a_band_619_n132(b, r_w, spec, g_band, all_wires);
    }

    // 16 | r (`r_w[0..4] == 0000`) band: `rem` (128) = `k_body` (124) + `r_w[0..4]` (4)!
    let mut div16_bits = Vec::new();
    {
        let p_g = disjoint_pool(all_wires, &[&r_w[0..4], &[g_band]]);
        b.zero_test(&[], &r_w[0..4], g_band, &p_g);
        let r_16 = &r_w[4..n]; // 128 wires
        let mut rem: Vec<u16> = Vec::with_capacity(128);
        rem.extend_from_slice(k_body);
        rem.extend_from_slice(&r_w[0..4]);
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

        for idx in 0..4usize {
            let bw = r_w[idx];
            let y_idx = 4 + idx;
            b.cswap(g_band, bw, y[y_idx]);
            let mb = alloc_bit();
            b.cswap(g_band, tmp_hmr, bw);
            b.hmr(tmp_hmr, mb);
            div16_bits.push((y_idx, mb));
        }
        let mut rot_reg = Vec::with_capacity(128);
        rot_reg.extend_from_slice(k_body);
        rot_reg.extend_from_slice(&y[0..4]);
        let p_rot = disjoint_pool(all_wires, &[&rot_reg, &[g_band]]);
        b.rot_left(&[g_band], &rot_reg, 4, &p_rot);
        b.zero_test(&[], &r_w[0..4], g_band, &p_g);
    }

    S6aReceipt { band_bits, div16_bits, m_y6: NONE }
}

/// `S6b_restore_0to7` (`n = 132, C = 126, e_s6 = 8`, ZERO `Case A`, `Walk #1` `RELAY_S_CAP = 26` domain `r >= 2^{111}`!):
fn emit_s6b_restore_0to7_619_n132(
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
    assert_eq!(n, 132);
    assert_eq!(k_w.len(), 126);
    assert_eq!(y.len(), 256);
    let mut r3_lo: Vec<u16> = Vec::with_capacity(132);
    r3_lo.extend_from_slice(&k_w[1..125]);
    r3_lo.extend_from_slice(&y[0..8]);

    let g_b = k_w[0];
    let toggle_hi_b_t = |b: &mut Builder, t_mode: usize| {
        for z in 0..t_mode.min(4) { b.x(r_w[z]); }
        let mut pred = Vec::with_capacity(6);
        for z in 0..t_mode.min(4) { pred.push(r_w[z]); }
        if t_mode < 4 { pred.push(r_w[t_mode]); }
        let pool = disjoint_pool(all_wires, &[&pred, &[g_b]]);
        b.mcx_dirty(&pred, g_b, &pool);
        for z in 0..t_mode.min(4) { b.x(r_w[z]); }
    };

    // Subcase B-t0 (`t == 0`, `r >= 2^{111}` odd): `tmp2 = [k_w[125], r_w[0]^1]` (`n_unk=8, n_rec=2, e=6, m_cut=104`)!
    {
        toggle_hi_b_t(b, 0);
        let en = [g_b];
        b.cx(g_b, r_w[0]);
        let r_mid = &r_w[1..132];
        let tmp2 = [k_w[125], r_w[0]];
        {
            let mut va = VirtualAccConst::new(&r3_lo);
            for _ in 0..8 { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va.finish(b, &en, all_wires);
            b.reverse(|b| horner_s7_const_r_odd_fast(b, &en, &r3_lo, &y[8..256], 0, r_mid, 0, 0, all_wires));
            let mut va2 = VirtualAccConst::new(&r3_lo);
            for _ in 0..256 { va2.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va2.finish(b, &en, all_wires);
        }
        negate_mod_const_r_odd(b, &en, &r3_lo, r_mid, 0, 0, all_wires);
        solve_single_t_odd_halfpp_xor_619(b, &en, &r3_lo, r_mid, 104, 8, &tmp2, all_wires);
        for i in 0..8usize { b.cswap(g_b, y[i], k_w[1 + i]); }
        b.cx(g_b, r_w[0]);
        toggle_hi_b_t(b, 0);
    }

    // Subcases B-t1, B-t2, B-t3 (`t in 1..=3`, `2^t || r`):
    //   t=1: n_unk=7, n_rec=3 ([k_w[125], r_w[0], r_w[1]^1]), e=4, m_cut=105
    //   t=2: n_unk=6, n_rec=4 ([k_w[125], r_w[0], r_w[1], r_w[2]^1]), e=2, m_cut=106
    //   t=3: n_unk=5, n_rec=5 ([k_w[125], r_w[0], r_w[1], r_w[2], r_w[3]^1]), e=0, m_cut=107
    for t in 1..=3usize {
        toggle_hi_b_t(b, t);
        let en = [g_b];
        b.cx(g_b, r_w[t]);
        let r_mid = &r_w[t + 1..132];
        let r3_odd = &r3_lo[t..132];
        let z_lo_t = &r3_lo[0..t];
        let n_unk = 8 - t;
        let n_rec = 2 + t; // 3, 4, 5
        let m_cut = 104 + t; // 105, 106, 107 (note m_cut + (n_unk - n_rec) = 109, 108, 107 <= 111 - t!)
        let mut tmp_v: Vec<u16> = Vec::with_capacity(n_rec);
        tmp_v.push(k_w[125]);
        for j in 0..=t { tmp_v.push(r_w[j]); }
        assert_eq!(tmp_v.len(), n_rec);
        {
            let mut va = VirtualAccConst::new(r3_odd);
            for _ in 0..256 { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
            for bit_pos in (0..256usize).rev() {
                va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires);
                for j in 0..t {
                    if bit_pos == 256 - t + j { va.add1(b, &[g_b, z_lo_t[j]], r_mid, 0, 0, all_wires); }
                    if bit_pos == 32 - t + j || bit_pos == 10 - t + j || bit_pos == 4 - t + j {
                        va.sub1(b, &[g_b, z_lo_t[j]], r_mid, 0, 0, all_wires);
                    }
                    if bit_pos == 6 - t + j { va.add1(b, &[g_b, z_lo_t[j]], r_mid, 0, 0, all_wires); }
                }
            }
            for _ in 0..n_unk { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va.finish(b, &en, all_wires);
        }
        b.reverse(|b| horner_s7_const_r_odd_fast(b, &en, r3_odd, &y[8..256], 0, r_mid, 0, 0, all_wires));
        {
            let mut va = VirtualAccConst::new(r3_odd);
            for _ in 0..(256 - t) { va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va.finish(b, &en, all_wires);
        }
        negate_mod_const_r_odd(b, &en, r3_odd, r_mid, 0, 0, all_wires);
        solve_single_t_odd_halfpp_xor_619(b, &en, r3_odd, r_mid, m_cut, n_unk, &tmp_v, all_wires);
        // `r3_lo[0..8]` (`k_w[1..9]`) now holds `Z_k[0..8]`, `tmp_v` restored to `0`!
        for i in 0..8usize { b.cswap(g_b, y[i], k_w[1 + i]); }
        b.cx(g_b, r_w[t]);
        toggle_hi_b_t(b, t);
    }

    // Subcase B-div16 (`t >= 4`, `16 | r`): `tmp4 = [k_w[125], r_w[0], r_w[1], r_w[2]]` (`k_bits=4, m_cut=103`)!
    {
        toggle_hi_b_t(b, 4);
        let en = [g_b];
        let r_16 = &r_w[4..132];
        let r3_hi = &r3_lo[4..132];
        let z_lo4 = &r3_lo[0..4];
        let tmp4 = [k_w[125], r_w[0], r_w[1], r_w[2]];
        // Copy known low `min(t_16, 4)` bits of `Z_k[4..8]` (`C^{-1} mod 256 === 0x31 = 1 + 16 + 32`!):
        {
            let p_m = disjoint_pool(all_wires, &[&r3_hi[0..4], z_lo4]);
            b.ttk_ctrl_add(&[], &z_lo4[0..4], &r3_hi[0..4], None, &p_m);
            b.ttk_ctrl_add(&[], &z_lo4[0..3], &r3_hi[1..4], None, &p_m);
            let pool = disjoint_pool(all_wires, &[&r3_hi[0..4], &r_16[0..4], &tmp4, &en]);
            for b_idx in 0..4usize {
                for z in 0..=b_idx { b.x(r_16[z]); }
                let mut cc = Vec::with_capacity(b_idx + 3);
                cc.push(g_b);
                for z in 0..=b_idx { cc.push(r_16[z]); }
                cc.push(r3_hi[b_idx]);
                b.mcx_dirty(&cc, tmp4[b_idx], &pool);
                for z in 0..=b_idx { b.x(r_16[z]); }
            }
            b.ttk_ctrl_sub(&[], &z_lo4[0..3], &r3_hi[1..4], None, &p_m);
            b.ttk_ctrl_sub(&[], &z_lo4[0..4], &r3_hi[0..4], None, &p_m);
        }
        let mut z_full = Vec::with_capacity(256);
        z_full.extend_from_slice(z_lo4);
        z_full.extend_from_slice(&tmp4);
        z_full.extend_from_slice(&y[8..256]);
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
        {
            let mut va = VirtualAccBoundedT::new(r3_hi, 4);
            for _ in 0..252 { va.dbl(b, &en, r_16, all_wires); }
            va.finish(b, &en, all_wires);
        }
        for s_t in 0..4usize {
            for z in 0..=s_t { b.x(r_16[z]); }
            let mut cc = Vec::with_capacity(s_t + 2);
            cc.push(g_b);
            for z in 0..=s_t { cc.push(r_16[z]); }
            b.reverse(|b| double_mod_even_iron_safe(b, &cc, &r3_hi[s_t + 1..], &r_16[s_t + 1..], None, r3_hi[s_t], all_wires));
            for z in 0..=s_t { b.x(r_16[z]); }
        }
        negate_mod_0clean(b, &en, r3_hi, r_16, all_wires);
        run_shared_pingpong_halfpp_gen(b, &en, r3_hi, r_16, false, 4, 103, &tmp4, all_wires);
        for i in 0..4usize { b.cswap(g_b, y[i], z_lo4[i]); }
        b.cswap(g_b, y[4], k_w[125]);
        b.cswap(g_b, y[5], r_w[0]);
        b.cswap(g_b, y[6], r_w[1]);
        b.cswap(g_b, y[7], r_w[2]);
        toggle_hi_b_t(b, 4);
    }

    // ---- REPAY ALL `S6a` PHASE BITS ON RESTORED `y[0..8]`! ----
    if !omit_s6a_phase_mutant {
        let cache = k_w[0];
        let mut idx = 0usize;
        while idx < s6a_rec.band_bits.len() {
            let spec = s6a_rec.band_bits[idx].0;
            toggle_s6a_band_619_n132(b, r_w, spec, cache, all_wires);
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
            toggle_s6a_band_619_n132(b, r_w, spec, cache, all_wires);
        }
        let p_g = disjoint_pool(all_wires, &[&r_w[0..4], &[cache]]);
        b.zero_test(&[], &r_w[0..4], cache, &p_g);
        for &(y_idx, mb) in &s6a_rec.div16_bits {
            b.cz_via_dirty(cache, y[y_idx], mb, d0_ctrl);
        }
        b.zero_test(&[], &r_w[0..4], cache, &p_g);
    }
}

/// 59-band `S7_619_n132` (`n = 132, C = 126`, 58 odd bands + 1 `16 | r` band, fused `F2d` `top_bits <= 6`!):
fn emit_s7_619_n132(
    b: &mut Builder,
    r_w: &[u16],
    y: &[u16],
    k_w: &[u16],
    d0_ctrl: u16,
    all_wires: &[u16],
) {
    let n = r_w.len();
    assert_eq!(n, 132);
    assert_eq!(k_w.len(), 126);
    assert_eq!(y.len(), 256);
    let g_band = k_w[0];
    let c_u128 = 0x1_0000_03d1u128;

    for spec in s7_band_specs_619_n132() {
        let n_eff = n - spec.hi_zero_bits;
        let top_start = n_eff - spec.top_bits;
        let w_eff = n_eff - spec.t_shift;
        toggle_s6a_band_619_n132(b, r_w, spec, g_band, all_wires);
        b.cx(g_band, r_w[spec.t_shift]);
        if spec.top_val > 0 {
            for j in 0..spec.top_bits {
                if (spec.top_val >> j) & 1 != 0 { b.cx(g_band, r_w[top_start + j]); }
            }
        }
        let r_mid = &r_w[spec.t_shift + 1..top_start];
        let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
        rem.extend_from_slice(&k_w[1..126]);
        rem.push(r_w[spec.t_shift]);
        for j in 0..spec.top_bits {
            if rem.len() < w_eff { rem.push(r_w[top_start + j]); }
        }
        for j in n_eff..n {
            if rem.len() < w_eff { rem.push(r_w[j]); }
        }
        for z in 0..spec.t_shift {
            if rem.len() < w_eff { rem.push(r_w[z]); }
        }
        let eff_top_bits = if spec.top_val > 0 { spec.top_bits } else { 0 };
        assert_eq!(rem.len(), w_eff);
        assert_eq!(rem.len(), 1 + r_mid.len() + eff_top_bits);

        let y_lo = &y[0..spec.t_shift];
        let y_hi = &y[spec.t_shift..256];
        let en = [g_band];
        horner_s7_const_r_odd_fast(b, &en, &rem, y, spec.t_shift, r_mid, eff_top_bits, spec.top_val, all_wires);
        ctrl_asym_add_0clean(b, &en, &rem, y_hi, 0, None, all_wires);
        negate_mod_const_r_odd(b, &en, &rem, r_mid, eff_top_bits, spec.top_val, all_wires);
        if USE_FAST_S7_620 && eff_top_bits >= 1 && spec.top_val >= (1usize << (eff_top_bits - 1)) && y_hi.len() > w_eff - 1 {
            let chunk_w = w_eff - 1;
            let bot_w = y_hi.len() - chunk_w;
            let mut va = VirtualAccConst::new(&rem);
            for _ in 0..bot_w { va.hlv(b, &en, r_mid, eff_top_bits, spec.top_val, None, false, all_wires); }
            add_mod_const_r_odd_0clean(b, &en, &va.cur, &y_hi[bot_w..], r_mid, eff_top_bits, spec.top_val, all_wires);
            for &yj in y_hi[0..bot_w].iter().rev() { va.dbl(b, &en, r_mid, eff_top_bits, spec.top_val, Some(yj), false, all_wires); }
            va.finish(b, &en, all_wires);
        } else {
            let mut va = VirtualAccConst::new(&rem);
            for _ in 0..(256 - spec.t_shift) { va.hlv(b, &en, r_mid, eff_top_bits, spec.top_val, None, false, all_wires); }
            for &yj in y_hi.iter().rev() { va.dbl(b, &en, r_mid, eff_top_bits, spec.top_val, Some(yj), false, all_wires); }
            va.finish(b, &en, all_wires);
        }
        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, 0, None, all_wires);
        for sh in 0..64usize {
            if (c_u128 >> sh) & 1 != 0 { ctrl_asym_sub_0clean(b, &en, &rem, y_hi, sh, None, all_wires); }
        }
        if spec.t_shift > 0 {
            let pool_y = disjoint_pool(all_wires, &[y_hi, y_lo, &en]);
            for j in 0..spec.t_shift {
                let cc = [g_band, y_lo[j]];
                b.dec_dirty(&cc, &y_hi[32 - spec.t_shift + j..], None, &pool_y);
                b.dec_dirty(&cc, &y_hi[10 - spec.t_shift + j..], None, &pool_y);
                b.inc_dirty(&cc, &y_hi[6 - spec.t_shift + j..], None, &pool_y);
                b.dec_dirty(&cc, &y_hi[4 - spec.t_shift + j..], None, &pool_y);
            }
        }
        let mut y_rot: Vec<u16> = Vec::with_capacity(256);
        y_rot.extend_from_slice(y_hi);
        y_rot.extend_from_slice(y_lo);
        {
            let mut va = VirtualAccConst::new(&rem);
            for &yj in y_rot.iter().rev() { va.step_div(b, &en, r_mid, eff_top_bits, spec.top_val, yj, all_wires); }
            va.finish(b, &en, all_wires);
        }
        if spec.t_shift > 0 {
            let p_ry = disjoint_pool(all_wires, &[y, &en]);
            b.rot_right(&en, y, spec.t_shift, &p_ry);
        }
        if spec.top_val > 0 {
            for j in 0..spec.top_bits {
                if (spec.top_val >> j) & 1 != 0 { b.cx(g_band, r_w[top_start + j]); }
            }
        }
        b.cx(g_band, r_w[spec.t_shift]);
        toggle_s6a_band_619_n132(b, r_w, spec, g_band, all_wires);
    }

    // 16 | r (`r_w[0..4] == 0000`) band: `rem` (128) = `k_w[1..126]` (125) + `r_w[0..3]` (3)!
    {
        let p_g = disjoint_pool(all_wires, &[&r_w[0..4], &[g_band]]);
        b.zero_test(&[], &r_w[0..4], g_band, &p_g);
        let r_16 = &r_w[4..n]; // 128 wires
        let mut rem: Vec<u16> = Vec::with_capacity(128);
        rem.extend_from_slice(&k_w[1..126]);
        rem.extend_from_slice(&r_w[0..3]);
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
            for j in 0..4usize {
                va.sub2t(&mut sub, &[y[j]], r_16, &all_no_g);
                va.hlv(&mut sub, &[], r_16, None, &all_no_g);
            }
            va.finish(&mut sub, &[], &all_no_g);
            let pool_m = disjoint_pool(&all_no_g, &[y_m]);
            mul_c_inplace_mod2m(&mut sub, y_m, &prime_secp_c_naf(), &pool_m);
            add_ylo_c4(&mut sub, y_m, false);
            adjust_even_0clean_ctrl(&mut sub, &[], r_16, &rem, Some(y_m), true, &all_no_g);
            xor_lo(&mut sub, y_m, &rem);
            add_ylo_c4(&mut sub, y_m, true);
            sub.reverse(|s| mul_c_inplace_mod2m(s, y_m, &prime_secp_c_naf(), &pool_m));
        }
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
        for sh in 0..64usize {
            if (c_u128 >> sh) & 1 != 0 { asym_0fire_no_ov(&mut sub, &rem, y_hi2, sh, true, &all_no_g); }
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
}

// =========================================================================
// 14.3 FULL `I4_619` (`DIV_619` `n = 132, C = 126, D = 6, pass = 105`) EMITTER
// =========================================================================

pub fn emit_div_619_n132(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_div_619_n132_impl(r, y_in, clean, pass, bit0, false, false)
}

pub fn emit_div_619_n132_poison(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_div_619_n132_impl(r, y_in, clean, pass, bit0, true, false)
}

fn emit_div_619_n132_impl(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    omit_ms1_mutant: bool,
    omit_s6a_phase_mutant: bool,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    let n = r.len();
    assert_eq!(n, 132);
    assert_eq!(y_in.len(), 256);
    assert_eq!(clean.len(), 126);
    assert_eq!(pass.len(), 105);
    let width = 619usize;
    let n_lo = 125usize;
    let k_shift = 10usize;
    {
        let mut lanes: Vec<u16> = Vec::with_capacity(width);
        lanes.extend_from_slice(r);
        lanes.extend_from_slice(y_in);
        lanes.extend_from_slice(clean);
        lanes.extend_from_slice(pass);
        lanes.sort_unstable();
        assert!(lanes.iter().copied().eq(0..width as u16), "emit_div_619_n132 requires bijection on 0..619");
    }

    let prime = PrimeSpec::secp256k1();
    let d0_ctrl = pass[0];
    let mut next_bit = bit0;
    let mut alloc_bit = || -> u16 {
        let bt = next_bit;
        next_bit += 1;
        bt
    };
    let m_s1 = alloc_bit();
    let mut m_gu: Vec<u16> = Vec::with_capacity(124);
    for _ in 0..124 { m_gu.push(alloc_bit()); }

    let mut all_wires: Vec<u16> = Vec::with_capacity(width);
    all_wires.extend_from_slice(r);
    all_wires.extend_from_slice(y_in);
    all_wires.extend_from_slice(clean);
    all_wires.extend_from_slice(pass);

    let mut b = Builder::new();
    b.opt627 = true;
    let mut sc: Vec<(&'static str, usize, usize)> = Vec::new();
    let mut prev_len = 0usize;
    let mut mark_stage = |name: &'static str, rows: &mut Vec<Row>, prev: &mut usize| {
        let d_ops = rows.len() - *prev;
        let d_ccx = count_ccx(&rows[*prev..]);
        sc.push((name, d_ops, d_ccx));
        *prev = rows.len();
    };

    // ---- STAGE 1: `divide_reduced_619` (`k_shift = 10`, `r >= 1024`) ----
    let l_lo: Vec<u16> = r.to_vec();
    let mut y: Vec<u16> = y_in.to_vec();
    let mut r_lo: Vec<u16> = clean.to_vec();
    let [r_top, sign, l_top, hi] = divide_reduced_619(&mut b, &l_lo, &mut y, &mut r_lo, k_shift);
    let y_orig_246 = y;
    assert_eq!(y_orig_246.len(), 246);
    assert_eq!(r_lo.len(), n);
    {
        let pool_hi = disjoint_pool(&all_wires, &[&l_lo[125..132], &[hi]]);
        b.x(hi);
        b.zero_test(&[], &l_lo[125..132], hi, &pool_hi);
    }
    mark_stage("S1_P0a_r1024", &mut b.rows, &mut prev_len);

    // ---- STAGE 2: Unconditional `n = 132` Walk #1 (1-cache `[l_top]`) ----
    let mut r_reg: Vec<u16> = Vec::with_capacity(n + 1);
    r_reg.extend_from_slice(&r_lo);
    r_reg.push(r_top);
    {
        let loan = disjoint_pool(&all_wires, &[&l_lo, &r_reg, &[sign, l_top, hi]]);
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
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg, &[l_top as i32], |kind, a, bc, t| match kind {
            0 => b.x(t), 1 => b.cx(bc, t), 2 => b.ccx(a, bc, t), _ => unreachable!(),
        }).expect("I4_619 Walk1");
    }
    mark_stage("S2_Walk1", &mut b.rows, &mut prev_len);

    let y_clean: &[u16] = &y_orig_246[131..246]; // 115 clean wires (`u_pos[6..121]`!)
    let y_extra: &[u16] = &y_orig_246[125..131]; // 6 extra wires (`r >= 2^{126..131}`)
    let all_no_hi = all_wires_without(&all_wires, &[hi, d0_ctrl]);

    // ---- STAGE 3A_LO Part 1 (`A-Lo`: !hi, `n_lo = 125`, `diff = 7`) ----
    // Step 3A.0: Compress 6 guaranteed zero bits of g (`l_lo[m_fin - 6 .. m_fin]`) -> `l_lo[126..132]`!
    {
        let mut sub_3a0 = Builder::new();
        sub_3a0.opt627 = true;
        let flag = r_reg[0];
        for i in 2..(n - 6) {
            if i == 2 {
                sub_3a0.cx(r_reg[8], flag);
            } else {
                let pool_f = disjoint_pool(&all_no_hi, &[&r_reg[8..=i + 6], &[flag]]);
                sub_3a0.zero_test(&[r_reg[i + 6]], &r_reg[8..i + 6], flag, &pool_f);
            }
            sub_3a0.cswap(flag, l_lo[i], l_lo[i + 6]);
        }
        let pool_end = disjoint_pool(&all_no_hi, &[&r_reg[8..n], &[flag]]);
        sub_3a0.x(flag);
        sub_3a0.zero_test(&[], &r_reg[8..n], flag, &pool_end);
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub_3a0.rows);
        b.x(hi);
    }

    let l_125: Vec<u16> = l_lo[0..n_lo + 1].to_vec(); // len 126
    let r_125: Vec<u16> = r_reg[7..=n].to_vec();      // len 126, `r_125[0] = r_reg[7] === 0` on A-Lo!
    let r_rev_lo: Vec<u16> = (0..=n_lo).map(|i| r_125[n_lo - i]).collect();
    let l_rev_lo: Vec<u16> = (0..=n_lo).map(|i| l_125[n_lo - i]).collect();
    let mut y_lo_254: Vec<u16> = y_orig_246.clone();
    y_lo_254.push(r_reg[0]); // 246
    y_lo_254.push(r_reg[1]); // 247
    y_lo_254.push(r_reg[2]); // 248
    y_lo_254.push(r_reg[3]); // 249
    y_lo_254.push(r_reg[4]); // 250
    y_lo_254.push(l_top);    // 251 = fire_s3a!
    y_lo_254.push(r_reg[5]); // 252
    y_lo_254.push(r_reg[6]); // 253
    assert_eq!(y_lo_254.len(), 254);
    let fire_s3a = y_lo_254[251];

    {
        let mut sub = Builder::new();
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
            let pool_y = disjoint_pool(&all_no_hi, &[&y_lo_254[0..251], &[fire_s3a]]);
            sub.rot_right(&[fire_s3a], &y_lo_254[0..251], 1, &pool_y);
            toggle_rp_eq1(&mut sub, fire_s3a);
            sub.x(fire_s3a);
        }
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        b.x(hi);

        // S3a_lo ge12 UNCONTROLLED: `ge12_sw = n_lo - 10 = 115 == y_clean.len()`!
        {
            let en = r_rev_lo[n_lo];
            let ge12_sw = n_lo - 10; // 115
            for i in 0..ge12_sw { b.cswap(hi, r_rev_lo[11 + i], y_clean[i]); }
            let pool_e = disjoint_pool(&all_wires, &[&r_rev_lo[11..n_lo], &[en]]);
            b.x(en);
            b.zero_test(&[], &r_rev_lo[11..n_lo], en, &pool_e);
            pack_z_exact_dyn_ge12_254(&mut b, en, &r_rev_lo, &l_rev_lo, &y_lo_254, &all_wires);
            b.zero_test(&[], &r_rev_lo[11..n_lo], en, &pool_e);
            b.x(en);
            for i in (0..ge12_sw).rev() { b.cswap(hi, r_rev_lo[11 + i], y_clean[i]); }
        }
        // S3a_lo kv = 1..=11 UNCONTROLLED:
        {
            let en = r_rev_lo[n_lo];
            b.cswap(hi, r_rev_lo[n_lo], y_clean[0]);
            b.cswap(hi, r_rev_lo[n_lo - 1], y_clean[1]);
            b.cswap(hi, r_rev_lo[n_lo - 2], y_clean[2]);
            b.cx(hi, r_rev_lo[n_lo - 2]);
            for kv in 1..=11usize {
                let pool_e = disjoint_pool(&all_wires, &[&r_rev_lo[kv - 1..n_lo], &[en]]);
                b.zero_test(&[r_rev_lo[kv - 1]], &r_rev_lo[kv..n_lo], en, &pool_e);
                pack_z_exact_fixed_k(&mut b, en, &r_rev_lo, &l_rev_lo, &y_lo_254, kv, r_rev_lo[n_lo - 1], &all_wires);
                b.zero_test(&[r_rev_lo[kv - 1]], &r_rev_lo[kv..n_lo], en, &pool_e);
            }
            b.cx(hi, r_rev_lo[n_lo - 2]);
            b.cswap(hi, r_rev_lo[n_lo - 2], y_clean[2]);
            b.cswap(hi, r_rev_lo[n_lo - 1], y_clean[1]);
            b.cswap(hi, r_rev_lo[n_lo], y_clean[0]);
        }
        {
            let mut sub_g0 = Builder::new();
            sub_g0.opt627 = true;
            sub_g0.cx(l_rev_lo[0], l_rev_lo[n_lo]);
            let pool_g0 = disjoint_pool(&all_no_hi, &[&l_rev_lo]);
            sub_g0.zero_test(&[], &l_rev_lo[1..=n_lo], l_rev_lo[0], &pool_g0);
            b.x(hi);
            emit_controlled(&mut b, hi, d0_ctrl, &sub_g0.rows);
            b.x(hi);
        }
        b.cswap(hi, r_rev_lo[n_lo], y_clean[0]);
        b.cswap(hi, r_rev_lo[n_lo - 1], y_clean[1]);
        b.cswap(hi, l_rev_lo[0], y_clean[2]);
        b.cx(hi, r_rev_lo[n_lo - 1]);
        stage3b_lo_n127_cases123(&mut b, &r_rev_lo, &l_rev_lo, &y_lo_254, &prime, &all_wires);
        b.cx(hi, r_rev_lo[n_lo - 1]);
        b.cswap(hi, l_rev_lo[0], y_clean[2]);
        b.cswap(hi, r_rev_lo[n_lo - 1], y_clean[1]);
        b.cswap(hi, r_rev_lo[n_lo], y_clean[0]);

        b.x(hi);
        {
            let mut y_255 = Vec::with_capacity(255);
            y_255.extend_from_slice(&y_lo_254);
            y_255.push(l_rev_lo[n_lo]);
            b.x(l_rev_lo[n_lo]);
            horner_0clean_top1_ctrl(&mut b, &[hi, r_rev_lo[n_lo - 1]], &l_rev_lo[..n_lo], &y_255, &r_rev_lo[..n_lo - 1], &prime, &all_wires);
            b.x(l_rev_lo[n_lo]);
        }
        let mut sub_post = Builder::new();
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

    // ---- STAGE 3B_HI (`A-Hi U B`, `hi == 1`, `n = 132, n_lo = 125`): `y_clean[0..115]` = `u_pos[6..121]`! ----
    let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect();
    let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect();

    // Only `l_top` (`g_band`) and `r_reg[0]` (`hmr` target) are touched uncontrolled on A-Lo -> 2 swaps!
    b.x(hi);
    b.cswap(hi, l_top, l_lo[126]);
    b.cswap(hi, r_reg[0], l_lo[127]);
    b.x(hi);

    let g_band = l_top;
    let mut repay_list: Vec<S3bRepayEntry> = Vec::new();
    let erase_from_zero_r0 = |b: &mut Builder,
                              pred: S3bBandPred,
                              extra_wires: &[(u16, usize)],
                              alloc_bit: &mut dyn FnMut() -> u16,
                              repay: &mut Vec<S3bRepayEntry>| {
        for &(w, uidx) in extra_wires {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], w);
            b.hmr(r_reg[0], mb);
            repay.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::UPos(uidx), m_bit: mb });
        }
    };
    let erase_band_wires = |b: &mut Builder,
                            pred: S3bBandPred,
                            u0_idx: usize,
                            extra_wires: &[(u16, usize)],
                            alloc_bit: &mut dyn FnMut() -> u16,
                            repay: &mut Vec<S3bRepayEntry>| {
        let mb0 = alloc_bit();
        b.hmr(r_reg[0], mb0);
        repay.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::UPos(u0_idx), m_bit: mb0 });
        erase_from_zero_r0(b, pred, extra_wires, alloc_bit, repay);
    };
    let setup_g_trick = |b: &mut Builder, m_fin: usize, y_ex_g: u16, is_undo: bool| {
        if m_fin == 1 {
            b.cx(g_band, l_lo[0]);
            return;
        }
        let p_g = disjoint_pool(&all_wires, &[&l_lo[1..m_fin], &[g_band, r_reg[0], l_lo[0], y_ex_g]]);
        let tog_g1 = |b: &mut Builder| { b.zero_test(&[g_band], &l_lo[1..m_fin], r_reg[0], &p_g); };
        tog_g1(b);
        if !is_undo {
            b.cx(r_reg[0], l_lo[0]);
            b.x(r_reg[0]);
            mcswap(b, &[g_band, r_reg[0]], l_lo[0], y_ex_g, &all_wires);
            b.x(r_reg[0]);
        } else {
            b.x(r_reg[0]);
            mcswap(b, &[g_band, r_reg[0]], l_lo[0], y_ex_g, &all_wires);
            b.x(r_reg[0]);
            b.cx(r_reg[0], l_lo[0]);
        }
        tog_g1(b);
    };

    // ---- 3B.1: `m_fin in 1..=7` (`k_fin = 132..=126`, `C_rem = 124`: `r_reg[0], y_clean[115], aux8[8]`) ----
    for m_fin in 1..=7usize {
        let k_fin = n + 1 - m_fin; // 132..=126
        let aux8: [u16; 8] = match m_fin {
            1 => [hi, l_lo[0], y_extra[0], y_extra[1], y_extra[2], y_extra[3], y_extra[4], y_extra[5]],
            2 => [hi, l_lo[0], r_reg[1],   y_extra[1], y_extra[2], y_extra[3], y_extra[4], y_extra[5]],
            3 => [hi, l_lo[0], r_reg[1],   r_reg[2],   y_extra[2], y_extra[3], y_extra[4], y_extra[5]],
            4 => [hi, l_lo[0], r_reg[1],   r_reg[2],   r_reg[3],   y_extra[3], y_extra[4], y_extra[5]],
            5 => [hi, l_lo[0], r_reg[1],   r_reg[2],   r_reg[3],   r_reg[4],   y_extra[4], y_extra[5]],
            6 => [hi, l_lo[0], r_reg[1],   r_reg[2],   r_reg[3],   r_reg[4],   r_reg[5],   y_extra[5]],
            7 => [hi, l_lo[0], r_reg[1],   r_reg[2],   r_reg[3],   r_reg[4],   r_reg[5],   r_reg[6]],
            _ => unreachable!(),
        };
        let y_ex_g: u16 = if m_fin == 1 { 0 } else { y_extra[m_fin - 2] };

        // ---- (a) t == 0 (ODD r'): 1 SINGLE Top-1 band for EVERY `m_fin in 1..=7` (`k_lsb = 7 - m_fin` in `6..=0`)! ----
        {
            let k_lsb = 7 - m_fin; // 6, 5, 4, 3, 2, 1, 0!
            let pred = S3bBandPred { m_fin, t_mode: 0, top_bits: 0, top_val: 0 };
            toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            setup_g_trick(&mut b, m_fin, y_ex_g, false);
            b.cx(g_band, r_rev_hi[0]);
            b.cx(g_band, r_reg[m_fin]);

            let r_mid = &r_rev_hi[1..k_fin - 1];
            let en = [g_band];

            if k_lsb == 0 {
                // `m_fin = 7, k_fin = 126`: `126 == 126` clean wires (`0` consumed)!
                let mut rem: Vec<u16> = Vec::with_capacity(k_fin);
                rem.push(r_reg[0]);               // u_pos[0]
                rem.extend_from_slice(&aux8[0..5]); // u_pos[1..6]
                rem.extend_from_slice(y_clean);   // u_pos[6..121]
                rem.extend_from_slice(&aux8[5..8]); // u_pos[121..124]
                rem.push(r_rev_hi[0]);            // u_pos[124]
                rem.push(r_reg[m_fin]);           // 0 after swap!
                assert_eq!(rem.len(), k_fin);

                horner_s7_const_r_odd_fast(&mut b, &en, &rem, &l_rev_hi[0..k_fin - 1], 0, r_mid, 1, 1, &all_wires);
                negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                let ms1 = alloc_bit();
                b.cswap(g_band, r_reg[0], sign);
                b.hmr(r_reg[0], ms1);
                b.cswap(g_band, r_reg[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, sign, &all_wires);
                negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                for j in 0..(k_fin - 1) { b.cswap(g_band, rem[j], l_rev_hi[j]); }
                let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(10);
                for idx in 1..6 { ex_w.push((rem[idx], idx)); }
                for idx in 121..(k_fin - 1) { ex_w.push((rem[idx], idx)); }
                erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);
            } else {
                // `m_fin in 1..=6` (`k_lsb in 6..=1`): put `r_reg[0]` at `rem[k_lsb - 1]` and `y_clean` at `rem[6..121]`!
                let mut aux_pool: Vec<u16> = Vec::with_capacity(10);
                aux_pool.extend_from_slice(&aux8);
                aux_pool.push(r_rev_hi[0]);
                aux_pool.push(r_reg[m_fin]);
                let mut ap = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(k_fin);
                for _ in 0..(k_lsb - 1) { rem.push(aux_pool[ap]); ap += 1; }
                rem.push(r_reg[0]); // rem[k_lsb - 1] -> clean 0 after 2 swap loops!
                for _ in k_lsb..6 { rem.push(aux_pool[ap]); ap += 1; }
                rem.extend_from_slice(y_clean); // rem[6..121] = u_pos[6..121]!
                while rem.len() < k_fin - k_lsb { rem.push(aux_pool[ap]); ap += 1; }
                rem.extend_from_slice(&l_rev_hi[0..k_lsb]); // consumed u_pos[0..k_lsb]
                assert_eq!(rem.len(), k_fin);

                horner_consume_k_lsb_top1_odd_xor_619(&mut b, &en, &rem, &l_rev_hi[k_lsb..k_fin - 1], r_mid, k_lsb, &all_wires);
                negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                let ms1 = alloc_bit();
                b.cswap(g_band, r_reg[0], sign);
                b.hmr(r_reg[0], ms1);
                b.cswap(g_band, r_reg[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, sign, &all_wires);
                negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                for j in (k_fin - k_lsb)..(k_fin - 1) { b.cswap(g_band, rem[j], l_rev_hi[j]); }
                for j in 0..(k_fin - k_lsb) { b.cswap(g_band, rem[j], l_rev_hi[j]); }
                // Now `rem[k_lsb - 1] == r_reg[0]` is CLEAN 0 globally!
                let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(12);
                for idx in 0..(k_lsb - 1) { ex_w.push((rem[idx], k_fin - k_lsb + idx)); }
                for idx in k_lsb..6 { ex_w.push((rem[idx], idx)); }
                for idx in 121..(k_fin - k_lsb) { ex_w.push((rem[idx], idx)); }
                erase_from_zero_r0(&mut b, pred, &ex_w, &mut alloc_bit, &mut repay_list);
            }

            b.cx(g_band, r_reg[m_fin]);
            b.cx(g_band, r_rev_hi[0]);
            setup_g_trick(&mut b, m_fin, y_ex_g, true);
            b.cx(g_band, hi);
            toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
        }

        // ---- (b) t == 1 (`2 || r'`, `w_h = k_fin - 1 = 131..=125`): `k_lsb = (4 - m_fin).max(0)` (`3, 2, 1, 0, 0, 0, 0`)! ----
        {
            let w_h = k_fin - 1;
            let k_lsb = 4usize.saturating_sub(m_fin); // 3, 2, 1, 0, 0, 0, 0
            let use_top1_t1 = m_fin <= 4;
            let pred = S3bBandPred { m_fin, t_mode: 1, top_bits: 0, top_val: 0 };
            toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            setup_g_trick(&mut b, m_fin, y_ex_g, false);
            b.cx(g_band, l_rev_hi[0]);
            b.cx(g_band, r_rev_hi[1]);
            if use_top1_t1 { b.cx(g_band, r_reg[m_fin]); }

            let mut aux_pool: Vec<u16> = Vec::with_capacity(12);
            aux_pool.extend_from_slice(&aux8);
            aux_pool.push(l_rev_hi[0]);
            aux_pool.push(r_rev_hi[0]);
            aux_pool.push(r_rev_hi[1]);
            if use_top1_t1 { aux_pool.push(r_reg[m_fin]); }

            let r_mid = &r_rev_hi[2..k_fin - 1];
            let en = [g_band];
            if k_lsb == 0 {
                let mut ap = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(w_h);
                rem.push(r_reg[0]); // u_pos[1]
                for _ in 1..5 { rem.push(aux_pool[ap]); ap += 1; } // u_pos[2..6]
                rem.extend_from_slice(y_clean); // rem[5..120] = u_pos[6..121]
                while rem.len() < w_h { rem.push(aux_pool[ap]); ap += 1; }
                assert_eq!(rem.len(), w_h);

                horner_t1_const_r_odd(&mut b, &en, &rem, &l_rev_hi[1..k_fin - 1], r_mid, 1, 1, &all_wires);
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                let ms1 = alloc_bit();
                b.cswap(g_band, r_reg[0], sign);
                b.hmr(r_reg[0], ms1);
                b.cswap(g_band, r_reg[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, sign, &all_wires);
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                for j in 0..(w_h - 1) { b.cswap(g_band, rem[j], l_rev_hi[1 + j]); }
                let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(12);
                for idx in 1..5 { ex_w.push((rem[idx], 1 + idx)); }
                for idx in 120..(w_h - 1) { ex_w.push((rem[idx], 1 + idx)); }
                erase_band_wires(&mut b, pred, 1, &ex_w, &mut alloc_bit, &mut repay_list);
            } else {
                let mut ap = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(w_h);
                for _ in 0..(k_lsb - 1) { rem.push(aux_pool[ap]); ap += 1; }
                rem.push(r_reg[0]); // rem[k_lsb - 1] -> clean 0 after 2 swap loops!
                for _ in k_lsb..5 { rem.push(aux_pool[ap]); ap += 1; }
                rem.extend_from_slice(y_clean); // rem[5..120] = u_pos[6..121]!
                while rem.len() < w_h - k_lsb { rem.push(aux_pool[ap]); ap += 1; }
                rem.extend_from_slice(&l_rev_hi[1..1 + k_lsb]);
                assert_eq!(rem.len(), w_h);

                horner_consume_k_lsb_top1_odd_xor_619(&mut b, &en, &rem, &l_rev_hi[1 + k_lsb..k_fin - 1], r_mid, k_lsb, &all_wires);
                {
                    let mut va = VirtualAccConst::new(&rem);
                    for _ in 0..255 { va.hlv(&mut b, &en, r_mid, 1, 1, None, false, &all_wires); }
                    va.sub1(&mut b, &en, r_mid, 1, 1, &all_wires);
                    for j in (0..255usize).rev() {
                        va.dbl(&mut b, &en, r_mid, 1, 1, None, false, &all_wires);
                        if matches!(j, 31 | 9 | 3) { va.add1(&mut b, &en, r_mid, 1, 1, &all_wires); }
                        else if j == 5 { va.sub1(&mut b, &en, r_mid, 1, 1, &all_wires); }
                    }
                    va.finish(&mut b, &en, &all_wires);
                }
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                let ms1 = alloc_bit();
                b.cswap(g_band, r_reg[0], sign);
                b.hmr(r_reg[0], ms1);
                b.cswap(g_band, r_reg[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, sign, &all_wires);
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                for j in (w_h - k_lsb)..(w_h - 1) { b.cswap(g_band, rem[j], l_rev_hi[1 + j]); }
                for j in 0..(w_h - k_lsb) { b.cswap(g_band, rem[j], l_rev_hi[1 + j]); }
                let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(12);
                for idx in 0..(k_lsb - 1) { ex_w.push((rem[idx], 1 + w_h - k_lsb + idx)); }
                for idx in k_lsb..5 { ex_w.push((rem[idx], 1 + idx)); }
                for idx in 120..(w_h - k_lsb) { ex_w.push((rem[idx], 1 + idx)); }
                erase_from_zero_r0(&mut b, pred, &ex_w, &mut alloc_bit, &mut repay_list);
            }

            if use_top1_t1 { b.cx(g_band, r_reg[m_fin]); }
            b.cx(g_band, r_rev_hi[1]);
            b.cx(g_band, l_rev_hi[0]);
            setup_g_trick(&mut b, m_fin, y_ex_g, true);
            b.cx(g_band, hi);
            toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
        }

        // ---- (c) t >= 2 (`4 | r'`): `m=1`: `t=2 (2 bands) + t=3 + t>=4`; `m=2,3`: `t=2 + t>=3`; `m=4..=7`: `t>=2`! ----
        if m_fin == 1 {
            // B1 t == 2 (`w = 130`, `top_bits = 1` -> 2 bands, `130 == 130` clean wires!):
            for tv in 0..2usize {
                let pred = S3bBandPred { m_fin: 1, t_mode: 2, top_bits: 1, top_val: tv };
                toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
                b.cx(g_band, hi);
                setup_g_trick(&mut b, 1, 0, false);
                b.cx(g_band, l_rev_hi[0]);
                b.cx(g_band, r_rev_hi[2]);
                b.cx(g_band, r_reg[1]);
                if tv == 1 { b.cx(g_band, r_rev_hi[130]); }
                let mut rem: Vec<u16> = Vec::with_capacity(130);
                rem.push(r_reg[0]); // u_pos[2]
                rem.extend_from_slice(&aux8[0..3]); // u_pos[3..6]
                rem.extend_from_slice(y_clean);     // rem[4..119] = u_pos[6..121]
                rem.extend_from_slice(&aux8[3..8]); // u_pos[121..126]
                rem.push(l_rev_hi[0]);
                rem.push(r_rev_hi[0]);
                rem.push(r_rev_hi[1]);
                rem.push(r_rev_hi[2]);
                rem.push(r_reg[1]);
                rem.push(r_rev_hi[130]); // rem[129] = 0 after swap!
                assert_eq!(rem.len(), 130);
                let r_mid = &r_rev_hi[3..130]; // len 127; 1 + 127 + 2 = 130
                let eff_tv = tv | 2;
                let en = [g_band];
                horner_t2_const_r_odd(&mut b, &en, &rem, &l_rev_hi[2..131], l_rev_hi[1], r_mid, 2, eff_tv, &all_wires);
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 2, eff_tv, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                let ms1 = alloc_bit();
                b.cswap(g_band, r_reg[0], sign);
                b.hmr(r_reg[0], ms1);
                b.cswap(g_band, r_reg[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 2, eff_tv, sign, &all_wires);
                {
                    // Toggle `sign` iff `rem == h = r_mid + (eff_tv << 127)` AND `u_1 == 1`:
                    b.x(rem[129]);
                    if tv == 0 { b.x(rem[127]); }
                    for i in 0..127 { b.cx(r_mid[i], rem[i]); }
                    let p_eq = disjoint_pool(&all_wires, &[&rem, &[g_band, l_rev_hi[1], sign]]);
                    b.zero_test(&[g_band, l_rev_hi[1], rem[129], rem[128], rem[127]], &rem[0..127], sign, &p_eq);
                    for i in 0..127 { b.cx(r_mid[i], rem[i]); }
                    if tv == 0 { b.x(rem[127]); }
                    b.x(rem[129]);
                }
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 2, eff_tv, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                for j in 0..129 { b.cswap(g_band, rem[j], l_rev_hi[2 + j]); }
                let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(14);
                for idx in 1..4 { ex_w.push((rem[idx], 2 + idx)); }
                for idx in 119..129 { ex_w.push((rem[idx], 2 + idx)); }
                erase_band_wires(&mut b, pred, 2, &ex_w, &mut alloc_bit, &mut repay_list);
                if tv == 1 { b.cx(g_band, r_rev_hi[130]); }
                b.cx(g_band, r_reg[1]);
                b.cx(g_band, r_rev_hi[2]);
                b.cx(g_band, l_rev_hi[0]);
                setup_g_trick(&mut b, 1, 0, true);
                b.cx(g_band, hi);
                toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
            }
            // B1 t == 3 (`8 || r'`, `w = 129`, `129 == 129` clean wires, 1 band!):
            {
                let pred = S3bBandPred { m_fin: 1, t_mode: 3, top_bits: 0, top_val: 0 };
                toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
                b.cx(g_band, hi);
                setup_g_trick(&mut b, 1, 0, false);
                b.cx(g_band, l_rev_hi[0]);
                b.cx(g_band, r_rev_hi[3]);
                let mut rem: Vec<u16> = Vec::with_capacity(129);
                rem.push(r_reg[0]); // u_pos[3]
                rem.extend_from_slice(&aux8[0..2]); // u_pos[4..6]
                rem.extend_from_slice(y_clean);     // rem[3..118] = u_pos[6..121]
                rem.extend_from_slice(&aux8[2..8]); // u_pos[121..127]
                rem.push(l_rev_hi[0]);
                rem.push(r_rev_hi[0]);
                rem.push(r_rev_hi[1]);
                rem.push(r_rev_hi[2]);
                rem.push(r_rev_hi[3]); // rem[128] = 0 after swap!
                assert_eq!(rem.len(), 129);
                let r_mid = &r_rev_hi[4..131]; // len 127; 1 + 127 + 1 = 129
                let en = [g_band];
                horner_t3_const_r_odd_619(&mut b, &en, &rem, &l_rev_hi[3..131], l_rev_hi[1], l_rev_hi[2], r_mid, 1, 1, &all_wires);
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                b.ccx(g_band, sign, l_rev_hi[2]);
                let ms1 = alloc_bit();
                b.cswap(g_band, r_reg[0], sign);
                b.hmr(r_reg[0], ms1);
                b.cswap(g_band, r_reg[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, sign, &all_wires);
                {
                    // Toggle `sign` iff `rem == h = r_mid + 2^127` AND `u_2 == 1`:
                    b.x(rem[128]);
                    for i in 0..127 { b.cx(r_mid[i], rem[i]); }
                    let p_eq = disjoint_pool(&all_wires, &[&rem, &[g_band, l_rev_hi[2], sign]]);
                    b.zero_test(&[g_band, l_rev_hi[2], rem[128], rem[127]], &rem[0..127], sign, &p_eq);
                    for i in 0..127 { b.cx(r_mid[i], rem[i]); }
                    b.x(rem[128]);
                }
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                b.ccx(g_band, sign, l_rev_hi[2]);
                for j in 0..128 { b.cswap(g_band, rem[j], l_rev_hi[3 + j]); }
                let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(14);
                for idx in 1..3 { ex_w.push((rem[idx], 3 + idx)); }
                for idx in 118..128 { ex_w.push((rem[idx], 3 + idx)); }
                erase_band_wires(&mut b, pred, 3, &ex_w, &mut alloc_bit, &mut repay_list);
                b.cx(g_band, r_rev_hi[3]);
                b.cx(g_band, l_rev_hi[0]);
                setup_g_trick(&mut b, 1, 0, true);
                b.cx(g_band, hi);
                toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
            }
            // B1 t >= 4 (`16 | r'`, `w = 128`, 1 band!):
            {
                let pred = S3bBandPred { m_fin: 1, t_mode: 7, top_bits: 0, top_val: 0 };
                toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
                b.cx(g_band, hi);
                setup_g_trick(&mut b, 1, 0, false);
                b.cx(g_band, l_rev_hi[0]);
                let mut rem: Vec<u16> = Vec::with_capacity(128);
                rem.push(r_reg[0]); // u_pos[4]
                rem.push(aux8[0]);  // u_pos[5]
                rem.extend_from_slice(y_clean);     // rem[2..117] = u_pos[6..121]
                rem.extend_from_slice(&aux8[1..8]); // u_pos[121..128]
                rem.push(l_rev_hi[0]);
                rem.push(r_rev_hi[0]);
                rem.push(r_rev_hi[1]);
                rem.push(r_rev_hi[2]); // rem[127] = 0 after swap!
                assert_eq!(rem.len(), 128);
                let m_16 = &r_rev_hi[4..131]; // len 127
                let en = [g_band];
                horner_even_16th_top1_ctrl_619(&mut b, &en, &rem, &l_rev_hi[4..131], l_rev_hi[1], l_rev_hi[2], l_rev_hi[3], m_16, &prime, &all_wires);
                complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_16, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                b.ccx(g_band, sign, l_rev_hi[2]);
                b.ccx(g_band, sign, l_rev_hi[3]);
                let ms1 = alloc_bit();
                b.cswap(g_band, r_reg[0], sign);
                b.hmr(r_reg[0], ms1);
                b.cswap(g_band, r_reg[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                xor_2x_plus_u1_ge_r4_top1(&mut b, &en, &rem, l_rev_hi[3], m_16, sign, &all_wires);
                complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_16, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                b.ccx(g_band, sign, l_rev_hi[2]);
                b.ccx(g_band, sign, l_rev_hi[3]);
                for j in 0..127 { b.cswap(g_band, rem[j], l_rev_hi[4 + j]); }
                let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(14);
                ex_w.push((rem[1], 5));
                for idx in 117..127 { ex_w.push((rem[idx], 4 + idx)); }
                erase_band_wires(&mut b, pred, 4, &ex_w, &mut alloc_bit, &mut repay_list);
                b.cx(g_band, l_rev_hi[0]);
                setup_g_trick(&mut b, 1, 0, true);
                b.cx(g_band, hi);
                toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
            }
        } else if m_fin <= 3 {
            // `m_fin in 2..=3`: split into `t == 2` (`horner_t2`) + `t >= 3` (`horner_even_eighth`)!
            {
                let w_2 = k_fin - 2; // 129, 128
                let use_top1_t2 = m_fin == 2;
                let pred = S3bBandPred { m_fin, t_mode: 2, top_bits: 0, top_val: 0 };
                toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
                b.cx(g_band, hi);
                setup_g_trick(&mut b, m_fin, y_ex_g, false);
                b.cx(g_band, l_rev_hi[0]);
                b.cx(g_band, r_rev_hi[2]);
                if use_top1_t2 { b.cx(g_band, r_reg[m_fin]); }
                let mut aux_pool: Vec<u16> = Vec::with_capacity(14);
                aux_pool.extend_from_slice(&aux8);
                aux_pool.push(l_rev_hi[0]);
                aux_pool.push(r_rev_hi[0]);
                aux_pool.push(r_rev_hi[1]);
                aux_pool.push(r_rev_hi[2]);
                if use_top1_t2 { aux_pool.push(r_reg[m_fin]); }
                let mut ap = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(w_2);
                rem.push(r_reg[0]); // u_pos[2]
                for _ in 1..4 { rem.push(aux_pool[ap]); ap += 1; }
                rem.extend_from_slice(y_clean); // rem[4..119] = u_pos[6..121]
                while rem.len() < w_2 { rem.push(aux_pool[ap]); ap += 1; }
                assert_eq!(rem.len(), w_2);
                let r_mid = &r_rev_hi[3..k_fin - 1];
                let en = [g_band];
                horner_t2_const_r_odd(&mut b, &en, &rem, &l_rev_hi[2..k_fin - 1], l_rev_hi[1], r_mid, 1, 1, &all_wires);
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                let ms1 = alloc_bit();
                b.cswap(g_band, r_reg[0], sign);
                b.hmr(r_reg[0], ms1);
                b.cswap(g_band, r_reg[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, sign, &all_wires);
                {
                    let m_len = r_mid.len();
                    b.x(rem[w_2 - 1]);
                    for i in 0..m_len { b.cx(r_mid[i], rem[i]); }
                    let p_eq = disjoint_pool(&all_wires, &[&rem, &[g_band, l_rev_hi[1], sign]]);
                    b.zero_test(&[g_band, l_rev_hi[1], rem[w_2 - 1], rem[w_2 - 2]], &rem[0..m_len], sign, &p_eq);
                    for i in 0..m_len { b.cx(r_mid[i], rem[i]); }
                    b.x(rem[w_2 - 1]);
                }
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                for j in 0..(w_2 - 1) { b.cswap(g_band, rem[j], l_rev_hi[2 + j]); }
                let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(14);
                for idx in 1..4 { ex_w.push((rem[idx], 2 + idx)); }
                for idx in 119..(w_2 - 1) { ex_w.push((rem[idx], 2 + idx)); }
                erase_band_wires(&mut b, pred, 2, &ex_w, &mut alloc_bit, &mut repay_list);
                if use_top1_t2 { b.cx(g_band, r_reg[m_fin]); }
                b.cx(g_band, r_rev_hi[2]);
                b.cx(g_band, l_rev_hi[0]);
                setup_g_trick(&mut b, m_fin, y_ex_g, true);
                b.cx(g_band, hi);
                toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
            }
            // t >= 3 (`8 | r'`, `w_8 = k_fin - 3 = 128, 127`):
            {
                let w_8 = k_fin - 3;
                let pred = S3bBandPred { m_fin, t_mode: 6, top_bits: 0, top_val: 0 };
                toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
                b.cx(g_band, hi);
                setup_g_trick(&mut b, m_fin, y_ex_g, false);
                b.cx(g_band, l_rev_hi[0]);
                let mut aux_pool: Vec<u16> = Vec::with_capacity(14);
                aux_pool.extend_from_slice(&aux8);
                aux_pool.push(l_rev_hi[0]);
                aux_pool.push(r_rev_hi[0]);
                aux_pool.push(r_rev_hi[1]);
                aux_pool.push(r_rev_hi[2]);
                let mut ap = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(w_8);
                rem.push(r_reg[0]); // u_pos[3]
                for _ in 1..3 { rem.push(aux_pool[ap]); ap += 1; }
                rem.extend_from_slice(y_clean); // rem[3..118] = u_pos[6..121]
                while rem.len() < w_8 { rem.push(aux_pool[ap]); ap += 1; }
                assert_eq!(rem.len(), w_8);
                let m_8 = &r_rev_hi[3..k_fin - 1];
                let en = [g_band];
                horner_even_eighth_top1_ctrl(&mut b, &en, &rem, &l_rev_hi[3..k_fin - 1], l_rev_hi[1], l_rev_hi[2], m_8, &prime, &all_wires);
                complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_8, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                b.ccx(g_band, sign, l_rev_hi[2]);
                let ms1 = alloc_bit();
                b.cswap(g_band, r_reg[0], sign);
                b.hmr(r_reg[0], ms1);
                b.cswap(g_band, r_reg[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                xor_2x_plus_u1_ge_r4_top1(&mut b, &en, &rem, l_rev_hi[2], m_8, sign, &all_wires);
                complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_8, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                b.ccx(g_band, sign, l_rev_hi[2]);
                for j in 0..(w_8 - 1) { b.cswap(g_band, rem[j], l_rev_hi[3 + j]); }
                let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(14);
                for idx in 1..3 { ex_w.push((rem[idx], 3 + idx)); }
                for idx in 118..(w_8 - 1) { ex_w.push((rem[idx], 3 + idx)); }
                erase_band_wires(&mut b, pred, 3, &ex_w, &mut alloc_bit, &mut repay_list);
                b.cx(g_band, l_rev_hi[0]);
                setup_g_trick(&mut b, m_fin, y_ex_g, true);
                b.cx(g_band, hi);
                toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
            }
        } else {
            // `m_fin in 4..=7`: unified `t >= 2` (`w_q = k_fin - 2 = 127..=124`)!
            let pred = S3bBandPred { m_fin, t_mode: 4, top_bits: 0, top_val: 0 };
            let w_q = k_fin - 2;
            toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            setup_g_trick(&mut b, m_fin, y_ex_g, false);
            b.cx(g_band, l_rev_hi[0]);
            let mut aux_pool: Vec<u16> = Vec::with_capacity(12);
            aux_pool.extend_from_slice(&aux8);
            aux_pool.push(l_rev_hi[0]);
            aux_pool.push(r_rev_hi[0]);
            aux_pool.push(r_rev_hi[1]);
            let mut ap = 0usize;
            let mut rem: Vec<u16> = Vec::with_capacity(w_q);
            rem.push(r_reg[0]); // u_pos[2]
            for _ in 1..4 { rem.push(aux_pool[ap]); ap += 1; }
            rem.extend_from_slice(y_clean); // rem[4..119] = u_pos[6..121]
            while rem.len() < w_q { rem.push(aux_pool[ap]); ap += 1; }
            assert_eq!(rem.len(), w_q);
            let m_q = &r_rev_hi[2..k_fin - 1];
            let en = [g_band];
            horner_even_quarter_top1_ctrl(&mut b, &en, &rem, &l_rev_hi[2..k_fin - 1], l_rev_hi[1], m_q, &prime, &all_wires);
            complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_q, &all_wires);
            b.ccx(g_band, sign, l_rev_hi[1]);
            let ms1 = alloc_bit();
            b.cswap(g_band, r_reg[0], sign);
            b.hmr(r_reg[0], ms1);
            b.cswap(g_band, r_reg[0], sign);
            repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
            xor_2x_plus_u1_ge_r4_top1(&mut b, &en, &rem, l_rev_hi[1], m_q, sign, &all_wires);
            complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_q, &all_wires);
            b.ccx(g_band, sign, l_rev_hi[1]);
            for j in 0..(w_q - 1) { b.cswap(g_band, rem[j], l_rev_hi[2 + j]); }
            let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(14);
            for idx in 1..4 { ex_w.push((rem[idx], 2 + idx)); }
            for idx in 119..(w_q - 1) { ex_w.push((rem[idx], 2 + idx)); }
            erase_band_wires(&mut b, pred, 2, &ex_w, &mut alloc_bit, &mut repay_list);
            b.cx(g_band, l_rev_hi[0]);
            setup_g_trick(&mut b, m_fin, y_ex_g, true);
            b.cx(g_band, hi);
            toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
        }
    }
    mark_stage("S3B_B1_to_B7a", &mut b.rows, &mut prev_len);

    // ---- 3B.2: B8a (`m_fin == 8, k_fin == 125`, 1 band, `horner_consume_msb_top1_ctrl`) ----
    {
        let pred = S3bBandPred { m_fin: 8, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
        b.cx(g_band, hi);
        let mut c_b8a: Vec<u16> = Vec::with_capacity(124);
        c_b8a.push(r_reg[0]); // u_pos[0]
        c_b8a.push(hi);       // u_pos[1]
        c_b8a.extend_from_slice(&r_reg[1..5]); // u_pos[2..6]
        c_b8a.extend_from_slice(y_clean);      // u_pos[6..121]
        c_b8a.extend_from_slice(&r_reg[5..8]); // u_pos[121..123] + r_reg[7]=0 after 1-MSB swap!
        assert_eq!(c_b8a.len(), 124);
        let en = [g_band];
        horner_consume_msb_top1_ctrl(&mut b, &en, &c_b8a, &l_rev_hi[0..123], l_rev_hi[123], &r_rev_hi[0..124], &prime, &all_wires);
        let mut acc = c_b8a.clone();
        acc.push(l_rev_hi[123]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..124], &all_wires);
        let ms1 = alloc_bit();
        b.cswap(g_band, acc[0], sign);
        b.hmr(acc[0], ms1);
        b.cswap(g_band, acc[0], sign);
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..124], &en, &[sign]]);
        b.ccx(g_band, acc[124], sign);
        b.x(acc[124]);
        b.ttk_gt(&[g_band, acc[124], acc[123]], &acc[0..123], &r_rev_hi[1..124], sign, &pool);
        b.x(acc[124]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..124], &all_wires);
        for j in 0..123 { b.cswap(g_band, acc[j], l_rev_hi[j]); }
        b.cswap(g_band, acc[123], l_rev_hi[123]);
        let ex_w = [(hi, 1usize), (r_reg[1], 2), (r_reg[2], 3), (r_reg[3], 4), (r_reg[4], 5), (r_reg[5], 121), (r_reg[6], 122)];
        erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);
        b.cx(g_band, hi);
        toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
    }

    // ---- 3B.3: B9a (`m_fin == 9, k_fin == 124`, 1 band, `horner_0clean_top1_ctrl`) ----
    {
        let pred = S3bBandPred { m_fin: 9, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
        let mut acc: Vec<u16> = Vec::with_capacity(124);
        acc.push(r_reg[0]); // u_pos[0]
        acc.extend_from_slice(&r_reg[1..6]); // u_pos[1..6]
        acc.extend_from_slice(y_clean);      // u_pos[6..121]
        acc.extend_from_slice(&r_reg[6..9]); // u_pos[121..123] + r_reg[8]=0 after swap!
        assert_eq!(acc.len(), 124);
        let en = [g_band];
        horner_0clean_top1_ctrl(&mut b, &en, &acc, &l_rev_hi[0..123], &r_rev_hi[0..123], &prime, &all_wires);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..123], &all_wires);
        let ms1 = alloc_bit();
        b.cswap(g_band, acc[0], sign);
        b.hmr(acc[0], ms1);
        b.cswap(g_band, acc[0], sign);
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..123], &en, &[sign]]);
        b.ccx(g_band, acc[123], sign);
        b.x(acc[123]);
        b.ttk_gt(&[g_band, acc[123], acc[122]], &acc[0..122], &r_rev_hi[1..123], sign, &pool);
        b.x(acc[123]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..123], &all_wires);
        for j in 0..123 { b.cswap(g_band, acc[j], l_rev_hi[j]); }
        let ex_w = [(r_reg[1], 1usize), (r_reg[2], 2), (r_reg[3], 3), (r_reg[4], 4), (r_reg[5], 5), (r_reg[6], 121), (r_reg[7], 122)];
        erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);
        toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
    }

    // ---- 3B.4: B10+ (`m_fin >= 10, k_fin <= 123`, 1 band, `horner_masked_ge4_0clean_ctrl`) ----
    {
        let pred = S3bBandPred { m_fin: 10, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
        let mut acc: Vec<u16> = Vec::with_capacity(123);
        acc.push(r_reg[0]); // u_pos[0]
        acc.extend_from_slice(&r_reg[2..7]); // u_pos[1..6]
        acc.extend_from_slice(y_clean);      // u_pos[6..121]
        acc.push(r_reg[7]); // u_pos[121]
        acc.push(r_reg[8]); // acc[122] = 0 after swap!
        assert_eq!(acc.len(), 123);
        let mask_bit = r_reg[1];
        let en = [g_band];
        horner_masked_ge4_0clean_ctrl(&mut b, &en, &acc, mask_bit, &l_rev_hi[0..122], &r_rev_hi[0..123], &prime, &all_wires);
        negate_mod_0clean(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..123], &all_wires);
        let ms1 = alloc_bit();
        b.cswap(g_band, acc[0], sign);
        b.hmr(acc[0], ms1);
        b.cswap(g_band, acc[0], sign);
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..123], &en, &[sign]]);
        b.ccx(g_band, acc[122], sign);
        b.x(acc[122]);
        b.ttk_gt(&[g_band, acc[122]], &acc[0..122], &r_rev_hi[1..123], sign, &pool);
        b.x(acc[122]);
        negate_mod_0clean(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..123], &all_wires);
        for j in 0..122usize {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..123], &[g_band, mask_bit]]);
            b.cx(g_band, mask_bit);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..123], mask_bit, &p_z);
            mcswap(&mut b, &[g_band, mask_bit], acc[j], l_rev_hi[j], &all_wires);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..123], mask_bit, &p_z);
            b.cx(g_band, mask_bit);
        }
        let ex_w = [(r_reg[2], 1usize), (r_reg[3], 2), (r_reg[4], 3), (r_reg[5], 4), (r_reg[6], 5), (r_reg[7], 121)];
        erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);
        toggle_s3b_band_pred_619_n132(&mut b, Some(hi), false, &r_reg, pred, g_band, &all_wires);
    }

    // Restore A-Lo's 2 protected wires (`l_top`, `r_reg[0]`):
    b.x(hi);
    b.cswap(hi, r_reg[0], l_lo[127]);
    b.cswap(hi, l_top, l_lo[126]);
    b.x(hi);
    mark_stage("S3B_B8a_B9a_B10", &mut b.rows, &mut prev_len);

    // ---- STAGE 3A_LO Part 2 + S3c_lo + S4A_Walk2 + S5.1..5.3b (`A-Lo`: !hi, `n_lo = 125`) ----
    {
        b.x(hi);
        b.cswap(hi, r_reg[0], l_lo[126]);
        b.cswap(hi, r_reg[0], sign);
        b.hmr(r_reg[0], m_s1);
        b.cswap(hi, r_reg[0], sign);
        b.cswap(hi, r_reg[0], l_lo[126]);
        b.x(hi);
    }

    let aux0_lo = r_125[n_lo];    // r_reg[132]
    let k_125 = &r_125[0..n_lo];  // r_reg[7..132]
    let r_125_w = &l_125[0..n_lo]; // l_lo[0..125]
    let mut y_lo_255: Vec<u16> = y_lo_254.clone();
    y_lo_255.push(l_125[n_lo]); // y254 = l_lo[125]
    {
        b.x(hi);
        let mut sub = Builder::new();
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
            let en = r_rev_lo[n_lo];
            toggle_rp_ge3(&mut sub, en);
            xor_gt_half(&mut sub, en, sign);
            toggle_rp_ge3(&mut sub, en);
            negate_lrev(&mut sub, sign);
        }
        {
            let flag = r_125[0];
            for i in 1..n_lo {
                if i == 1 {
                    sub.cx(r_125[1], flag);
                } else {
                    let pool_f = disjoint_pool(&all_no_hi, &[&r_125[1..=i], &[flag]]);
                    sub.zero_test(&[r_125[i]], &r_125[1..i], flag, &pool_f);
                }
                sub.cswap(flag, l_125[i], l_125[i + 1]);
            }
            let pool_end = disjoint_pool(&all_no_hi, &[&r_125[1..n_lo], &[flag]]);
            sub.x(flag);
            sub.zero_test(&[], &r_125[1..n_lo], flag, &pool_end);
        }
        let y254 = l_125[n_lo];
        joint_match_624(&mut sub, &all_no_hi, &r_125, &l_125, 1, 0, &[], &[], y254);
        sub.cx(y254, l_125[0]);
        stage3c_lo_n127(&mut sub, &l_125[0..n_lo], &r_125, &y_lo_255, &all_no_hi);

        {
            let cache_a = l_lo[126]; // clean 0 on A-Lo!
            let loan = disjoint_pool(&all_no_hi, &[&l_125[0..n_lo], &r_125, &[sign, cache_a]]);
            let cfg_lo = crate::point_add::ymask::relay::Relay2n1Cfg {
                n: n_lo,
                l: l_125[0..n_lo].iter().map(|&q| q as i32).collect(),
                r: r_125.iter().map(|&q| q as i32).collect(),
                loan: loan.iter().map(|&q| q as i32).collect(),
                sign: Some(sign as i32),
                back: true,
                all_gcd: true,
                no_prelude: true,
            };
            crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_lo, &[cache_a as i32], |kind, a, bc, t| match kind {
                0 => sub.x(t), 1 => sub.cx(bc, t), 2 => sub.ccx(a, bc, t), _ => unreachable!(),
            }).unwrap();
            sub.x(aux0_lo);
        }
        let toggle_2x_eq_lo = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[r_125_w, reg, &[tgt], en]);
            for i in 0..n_lo - 1 { b.cx(r_125_w[i + 1], reg[i]); }
            let mut z = Vec::with_capacity(n_lo + 1);
            z.push(r_125_w[0]);
            z.extend_from_slice(reg);
            b.zero_test(en, &z, tgt, &pool);
            for i in 0..n_lo - 1 { b.cx(r_125_w[i + 1], reg[i]); }
        };
        let toggle_2x_gt_lo = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[r_125_w, reg, &[tgt], en]);
            let mut cc = Vec::with_capacity(en.len() + 1);
            cc.extend_from_slice(en);
            cc.push(reg[n_lo - 1]);
            b.mcx_dirty(&cc, tgt, &pool);
            b.x(reg[n_lo - 1]);
            b.ttk_gt(&cc, &reg[0..n_lo - 1], &r_125_w[1..n_lo], tgt, &pool);
            b.x(reg[n_lo - 1]);
        };
        {
            let pool = disjoint_pool(&all_no_hi, &[r_125_w, k_125, &[aux0_lo, sign]]);
            sub.cx(sign, aux0_lo);
            sub.zero_test(&[sign], k_125, aux0_lo, &pool);
            toggle_2x_eq_lo(&mut sub, &[sign], k_125, aux0_lo);
            for &q in k_125 { sub.cx(aux0_lo, q); }
            sub.ttk_ctrl_add(&[aux0_lo], r_125_w, k_125, None, &pool);
            sub.inc_dirty(&[aux0_lo], k_125, None, &pool);
            toggle_2x_eq_lo(&mut sub, &[sign], k_125, aux0_lo);
            sub.zero_test(&[sign], k_125, aux0_lo, &pool);
            sub.cx(sign, aux0_lo);
            toggle_2x_gt_lo(&mut sub, &[], k_125, sign);
            sub.zero_test(&[], k_125, sign, &pool);
        }
        three_step_swap_mod_r_1clean(&mut sub, r_125_w, k_125, &y_lo_255, aux0_lo, &all_no_hi);
        {
            let pool_s = disjoint_pool(&all_no_hi, &[k_125, &[sign]]);
            sub.x(sign);
            sub.zero_test(&[], k_125, sign, &pool_s);
            toggle_2x_eq_lo(&mut sub, &[], k_125, sign);
            toggle_2x_gt_lo(&mut sub, &[sign], k_125, aux0_lo);
        }
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        if !omit_ms1_mutant {
            b.cz_via_dirty(hi, aux0_lo, m_s1, d0_ctrl);
        }
        let mut sub2 = Builder::new();
        sub2.opt627 = true;
        {
            let pool_s = disjoint_pool(&all_no_hi, &[k_125, &[sign]]);
            let pool_neg = disjoint_pool(&all_no_hi, &[r_125_w, k_125, &[aux0_lo]]);
            for &q in k_125 { sub2.cx(aux0_lo, q); }
            sub2.ttk_ctrl_add(&[aux0_lo], r_125_w, k_125, None, &pool_neg);
            sub2.inc_dirty(&[aux0_lo], k_125, None, &pool_neg);
            toggle_2x_eq_lo(&mut sub2, &[], k_125, sign);
            sub2.zero_test(&[], k_125, sign, &pool_s);
            sub2.x(sign);
        }
        {
            toggle_2x_eq_lo(&mut sub2, &[], k_125, aux0_lo);
            let pool_k = disjoint_pool(&all_no_hi, &[k_125, &[sign]]);
            sub2.zero_test(&[], k_125, sign, &pool_k);
            let toggle_rp2_q0_0 = |b: &mut Builder| {
                let pool_r = disjoint_pool(&all_no_hi, &[r_125_w, &y_lo_255[..n_lo - 1], &[sign, aux0_lo]]);
                let pass = |b: &mut Builder| {
                    for t in 1..n_lo { b.mcx_dirty(&[sign, r_125_w[t], y_lo_255[t - 1]], aux0_lo, &pool_r); }
                };
                pass(b);
                b.dec_dirty(&[], r_125_w, None, &pool_r);
                pass(b);
                b.inc_dirty(&[], r_125_w, None, &pool_r);
            };
            toggle_rp2_q0_0(&mut sub2);
            for i in 0..n_lo - 1 {
                let pool_m = disjoint_pool(&all_no_hi, &[&[sign, aux0_lo, r_125_w[i + 1], k_125[i]]]);
                sub2.mcx_dirty(&[sign, aux0_lo, r_125_w[i + 1]], k_125[i], &pool_m);
            }
            toggle_rp2_q0_0(&mut sub2);
            sub2.zero_test(&[], k_125, sign, &pool_k);
            sub2.x(aux0_lo);
            toggle_2x_eq_lo(&mut sub2, &[aux0_lo], k_125, sign);
            sub2.x(aux0_lo);
        }
        emit_controlled(&mut b, hi, d0_ctrl, &sub2.rows);
        b.x(hi);
    }
    mark_stage("S4A_S5_Lo_PreHmr", &mut b.rows, &mut prev_len);

    // ---- SYNCHRONIZED `Hmr(m_gu[0..124])` (`y_clean[0..115]` = `u_pos[6..121]`, A-Lo `r_reg[7..131]`) ----
    for k in 0..115usize { b.cswap(hi, y_clean[k], r_reg[13 + k]); }
    for k in 0..115usize { b.hmr(r_reg[13 + k], m_gu[6 + k]); }
    for k in 0..115usize { b.cswap(hi, y_clean[k], r_reg[13 + k]); }
    for &j in &[0usize, 1, 2, 3, 4, 5, 121, 122, 123] {
        b.cswap(hi, r_reg[0], r_reg[7 + j]);
        b.hmr(r_reg[7 + j], m_gu[j]);
        b.cswap(hi, r_reg[0], r_reg[7 + j]);
    }
    mark_stage("S5_SyncHmr", &mut b.rows, &mut prev_len);

    // ---- STAGE 4B_WALK2 + STAGE 5_HI (`A-Hi U B`: hi == 1) ----
    let r_w_join: Vec<u16> = l_lo[0..n].to_vec();
    let mut y_join: Vec<u16> = y_orig_246.clone();
    y_join.push(l_top);
    y_join.push(r_reg[n]);
    y_join.push(sign);
    y_join.push(hi);
    y_join.extend_from_slice(&r_reg[0..6]);
    assert_eq!(y_join.len(), 256);
    let k_w_join: Vec<u16> = r_reg[6..n].to_vec(); // len 126!

    {
        let mut sub_hi = Builder::new();
        sub_hi.opt627 = true;
        {
            let loan = disjoint_pool(&all_no_hi, &[&l_lo, &r_reg, &[sign, l_top]]);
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
            crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_w2, &[l_top as i32], |kind, a, bc, t| match kind {
                0 => sub_hi.x(t), 1 => sub_hi.cx(bc, t), 2 => sub_hi.ccx(a, bc, t), _ => unreachable!(),
            }).expect("I4_619 Walk2");
            sub_hi.x(r_reg[n]);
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
            sub_hi.cx(sign, aux0_hi);
            sub_hi.zero_test(&[sign], k_n, aux0_hi, &pool);
            toggle_2x_eq_n(&mut sub_hi, &[sign], k_n, aux0_hi);
            for &q in k_n { sub_hi.cx(aux0_hi, q); }
            sub_hi.ttk_ctrl_add(&[aux0_hi], &l_lo, k_n, None, &pool);
            sub_hi.inc_dirty(&[aux0_hi], k_n, None, &pool);
            toggle_2x_eq_n(&mut sub_hi, &[sign], k_n, aux0_hi);
            sub_hi.zero_test(&[sign], k_n, aux0_hi, &pool);
            sub_hi.cx(sign, aux0_hi);
            toggle_2x_gt_n(&mut sub_hi, &[], k_n, sign);
            sub_hi.zero_test(&[], k_n, sign, &pool);
        }
        crate::point_add::ymask::relay::factor_limb(&mut sub_hi.rows, 0);
        emit_controlled(&mut b, hi, d0_ctrl, &sub_hi.rows);
    }
    mark_stage("S4B_Walk2_S51_Hi", &mut b.rows, &mut prev_len);

    // ---- STAGE 5_LO (`A-Lo`: !hi) -> align to `(r_w_join, y_join, k_w_join)`! ----
    {
        let mut sub = Builder::new();
        sub.opt627 = true;
        let mut y_a = y_lo_255.clone();
        let mut k_125_mut: Vec<u16> = k_125.to_vec();
        let [s_mut, yp1, yp2, yp3] = super::div_622::divide_reduced_622_r16(&mut sub, r_125_w, &mut y_a, &mut k_125_mut);
        y_a.push(yp1);
        y_a.push(yp2);
        y_a.push(yp3);
        {
            let pool_s = disjoint_pool(&all_no_hi, &[&k_125_mut, &[s_mut]]);
            sub.zero_test(&[], &k_125_mut, s_mut, &pool_s);
            sub.x(s_mut);
            let pool_y = disjoint_pool(&all_no_hi, &[&y_a, &[s_mut]]);
            sub.rot_left(&[s_mut], &y_a, 1, &pool_y);
            sub.ccx(s_mut, aux0_lo, y_a[0]);
            sub.ccx(s_mut, y_a[0], aux0_lo);
            sub.x(s_mut);
            sub.zero_test(&[], &k_125_mut, s_mut, &pool_s);
        }
        y_a.push(s_mut);
        y_a.push(aux0_lo);
        assert_eq!(y_a.len(), 256);
        pack_reduced_0clean(&mut sub, r_125_w, &mut y_a, &mut k_125_mut);
        let mut cur_all = Vec::with_capacity(388);
        cur_all.extend_from_slice(&y_a);
        cur_all.extend_from_slice(&k_125_mut);
        cur_all.push(sign);
        cur_all.extend_from_slice(&l_lo[126..132]);
        let mut tgt_all = Vec::with_capacity(388);
        for &q in &y_join {
            if q == hi { tgt_all.push(r_reg[6]); } else { tgt_all.push(q); }
        }
        tgt_all.extend_from_slice(&r_reg[7..132]);
        tgt_all.extend_from_slice(&l_lo[125..132]);
        assert_eq!(cur_all.len(), 388);
        assert_eq!(tgt_all.len(), 388);
        emit_perm_swaps(&mut sub, &cur_all, &tgt_all);
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        b.x(hi);
    }

    // ---- STAGE 5_HI Pack (`A-Hi U B`: hi == 1) -> align to `(r_w_join, y_join, k_w_join)`! ----
    {
        let pool_hi = disjoint_pool(&all_wires, &[&l_lo[125..132], &[hi]]);
        b.x(hi);
        b.zero_test(&[], &l_lo[125..132], hi, &pool_hi);
        for j in 125..132 { b.x(l_lo[j]); }
        mcswap(&mut b, &l_lo[125..132], r_reg[6], hi, &all_wires);
        for j in 125..132 { b.x(l_lo[j]); }

        let y_250: Vec<u16> = y_join[0..250].to_vec();
        for w_r in (126..=132usize).rev() {
            for j in w_r..132 { b.x(l_lo[j]); }
            let mut en = Vec::with_capacity(133 - w_r);
            en.push(l_lo[w_r - 1]);
            for j in w_r..132 { en.push(l_lo[j]); }
            pack_zk_hi_top1_619_n132(&mut b, &en, &l_lo[0..w_r - 1], &y_250, &r_reg[0..w_r], &all_wires);
            for j in 0..6usize {
                mcswap(&mut b, &en, r_reg[j], r_reg[w_r - 6 + j], &all_wires);
            }
            for j in w_r..132 { b.x(l_lo[j]); }
        }
    }
    mark_stage("S5_PackAlign", &mut b.rows, &mut prev_len);

    // ---- STAGE 6a + 6b (`S6a_619_n132` -> `Walk #3` -> `DetailB (ZERO hi_s6!)` -> `Walk #4` -> `S6b_restore_0to7`) ----
    let r_w = r_w_join;
    let y = y_join;
    let k_w = k_w_join;
    let s6a_rec = emit_s6a_619_n132(&mut b, &r_w, &y, &k_w, d0_ctrl, &mut alloc_bit, &all_wires);
    mark_stage("S6a_619_n132", &mut b.rows, &mut prev_len);

    {
        let mut r3: Vec<u16> = Vec::with_capacity(n + 1);
        r3.extend_from_slice(&k_w[1..125]);
        r3.extend_from_slice(&y[0..8]);
        r3.push(k_w[0]);
        let sign_s6 = k_w[125];
        let loan = disjoint_pool(&all_wires, &[&r_w, &r3, &[sign_s6]]);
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
        }).expect("I4_619 S6b_Walk3");
        mark_stage("S6b_Walk3", &mut b.rows, &mut prev_len);

        // 1. Compute exact `r3[0] = is_alo` (`[g * r' < 2^{125}]`, ZERO `hi_s6`!):
        let iso_start = b.rows.len();
        toggle_is_alo_exact_619(&mut b, &r_w, &r3, &all_wires);
        let iso_end = b.rows.len();
        mark_stage("S6b_IsALo_Fwd", &mut b.rows, &mut prev_len);

        // 2. A-Lo Repayment (`ctrl_alo = r3[0] == 1`):
        if !omit_ms1_mutant {
            b.cz_via_dirty(r3[0], sign_s6, m_s1, d0_ctrl);
        }
        {
            let ctrl_alo = r3[0];
            let all_ph = all_wires_without(&all_wires, &[ctrl_alo, d0_ctrl]);
            let mut sub_3a0 = Builder::new();
            sub_3a0.opt627 = true;
            {
                let flag = r3[1];
                for i in 2..(n - 6) {
                    if i == 2 {
                        sub_3a0.cx(r3[8], flag);
                    } else {
                        let pool_f = disjoint_pool(&all_ph, &[&r3[8..=i + 6], &[flag]]);
                        sub_3a0.zero_test(&[r3[i + 6]], &r3[8..i + 6], flag, &pool_f);
                    }
                    sub_3a0.cswap(flag, r_w[i], r_w[i + 6]);
                }
                let pool_end = disjoint_pool(&all_ph, &[&r3[8..n], &[flag]]);
                sub_3a0.x(flag);
                sub_3a0.zero_test(&[], &r3[8..n], flag, &pool_end);
            }
            let mut sub_ph = Builder::new();
            sub_ph.opt627 = false;
            let mut m_gu_pad = m_gu.clone();
            while m_gu_pad.len() < n_lo + 1 { m_gu_pad.push(alloc_bit()); }
            phase_product_624(&mut sub_ph, &r_w[0..n_lo + 1], &r3[6..=n], &m_gu_pad, &all_ph, r3[2]);
            emit_controlled(&mut b, ctrl_alo, d0_ctrl, &sub_3a0.rows);
            emit_phase_gated(&mut b, ctrl_alo, d0_ctrl, &sub_ph.rows, m_gu_pad[124], m_gu_pad[125] + 1);
            let rev_3a0: Vec<Row> = sub_3a0.rows.iter().rev().copied().collect();
            emit_controlled(&mut b, ctrl_alo, d0_ctrl, &rev_3a0);
        }

        // 3. `B8a, B9a, B10+` (`m_fin >= 8 && A-Hi U B`): flip `r3[0]` by `[r3[1..=7] == 0^7]` -> `r3[0] === is_b8_plus_hi`!
        {
            let p_ge8 = disjoint_pool(&all_wires, &[&r3[0..8]]);
            b.zero_test(&[], &r3[1..8], r3[0], &p_ge8);
            let hi_ge8 = r3[0];
            let cache_k = r3[1]; // CLEAN 0 whenever `hi_ge8 == 1` (may be 1 on `m_fin == 1` when `hi_ge8 == 0`, so gate Z on BOTH `hi_ge8` and `cache_k`!)
            let ccz3_via_dirty = |b: &mut Builder, c1: u16, c2: u16, tgt: u16, m_bit: u16| {
                let p_d = disjoint_pool(&all_wires, &[&[c1, c2, tgt, d0_ctrl]]);
                b.mcx_dirty(&[c1, c2, tgt], d0_ctrl, &p_d);
                b.rows.push([7, d0_ctrl, m_bit, NONE]);
                b.mcx_dirty(&[c1, c2, tgt], d0_ctrl, &p_d);
                b.rows.push([7, d0_ctrl, m_bit, NONE]);
            };
            // (a) `m_gu[6..121]` (`u_pos[6 + k]` at `r_w[125 - k]`, active iff `hi_ge8 == 1 && r3[8..=125 - k] != 0`):
            for k in 0..115usize {
                let hi_end = 125 - k; // 125 down to 11 (>= 8!)
                let p_z = disjoint_pool(&all_wires, &[&r3[8..=hi_end], &[hi_ge8, cache_k, r_w[125 - k], d0_ctrl]]);
                b.cx(hi_ge8, cache_k);
                b.zero_test(&[hi_ge8], &r3[8..=hi_end], cache_k, &p_z);
                ccz3_via_dirty(&mut b, hi_ge8, cache_k, r_w[125 - k], m_gu[6 + k]);
                b.zero_test(&[hi_ge8], &r3[8..=hi_end], cache_k, &p_z);
                b.cx(hi_ge8, cache_k);
            }
            // (b) `repay_list` entries with `m_fin >= 8` (`B8a`, `B9a`, `B10+`):
            let mut r_idx = 0usize;
            while r_idx < repay_list.len() {
                let pred = repay_list[r_idx].pred;
                if pred.m_fin < 8 {
                    r_idx += 1;
                    continue;
                }
                if pred.m_fin == 10 {
                    let entry = &repay_list[r_idx];
                    match entry.tgt {
                        S3bRepayTarget::Sign => {
                            if !omit_ms1_mutant {
                                toggle_s3b_band_pred_619_n132(&mut b, Some(hi_ge8), true, &r3, pred, cache_k, &all_wires);
                                ccz3_via_dirty(&mut b, hi_ge8, cache_k, sign_s6, entry.m_bit);
                                toggle_s3b_band_pred_619_n132(&mut b, Some(hi_ge8), true, &r3, pred, cache_k, &all_wires);
                            }
                        }
                        S3bRepayTarget::UPos(j) => {
                            // Active iff `hi_ge8 == 1 && r3[8..10] == 0 && r3[10..=131 - j] != 0`!
                            let hi_end = 131 - j;
                            b.x(r3[8]); b.x(r3[9]);
                            let c_b10 = [hi_ge8, r3[8], r3[9]];
                            let p_z = disjoint_pool(&all_wires, &[&c_b10, &r3[10..=hi_end], &[cache_k, r_w[131 - j], d0_ctrl]]);
                            b.mcx_dirty(&c_b10, cache_k, &p_z);
                            b.zero_test(&c_b10, &r3[10..=hi_end], cache_k, &p_z);
                            ccz3_via_dirty(&mut b, hi_ge8, cache_k, r_w[131 - j], entry.m_bit);
                            b.zero_test(&c_b10, &r3[10..=hi_end], cache_k, &p_z);
                            b.mcx_dirty(&c_b10, cache_k, &p_z);
                            b.x(r3[9]); b.x(r3[8]);
                        }
                    }
                    r_idx += 1;
                } else {
                    toggle_s3b_band_pred_619_n132(&mut b, Some(hi_ge8), true, &r3, pred, cache_k, &all_wires);
                    while r_idx < repay_list.len() && repay_list[r_idx].pred == pred {
                        let entry = &repay_list[r_idx];
                        match entry.tgt {
                            S3bRepayTarget::Sign => {
                                if !omit_ms1_mutant { ccz3_via_dirty(&mut b, hi_ge8, cache_k, sign_s6, entry.m_bit); }
                            }
                            S3bRepayTarget::UPos(j) => {
                                ccz3_via_dirty(&mut b, hi_ge8, cache_k, r_w[131 - j], entry.m_bit);
                            }
                        }
                        r_idx += 1;
                    }
                    toggle_s3b_band_pred_619_n132(&mut b, Some(hi_ge8), true, &r3, pred, cache_k, &all_wires);
                }
            }
            b.zero_test(&[], &r3[1..8], r3[0], &p_ge8);
        }

        // 4. Uncompute `r3[0] = is_alo -> 0` (exact reverse of `toggle_is_alo_exact_619`!):
        let rev_iso: Vec<Row> = b.rows[iso_start..iso_end].iter().rev().copied().collect();
        b.rows.extend_from_slice(&rev_iso);
        mark_stage("S6b_IsALo_Rev", &mut b.rows, &mut prev_len);

        // 5. `B1..B7a` (`m_fin <= 7`, `r3[1..=7] != 0` ALREADY implies `r >= 2^{125}`!):
        let cache_s6 = r3[0]; // CLEAN 0 globally!
        {
            // (a) `m_gu[6..121]`: ALL 115 bits active for EVERY `m_fin <= 7` (`k_fin >= 126 > 121`)!
            let p_le7 = disjoint_pool(&all_wires, &[&r3[0..8]]);
            b.x(cache_s6);
            b.zero_test(&[], &r3[1..8], cache_s6, &p_le7);
            for k in 0..115usize {
                b.cz_via_dirty(cache_s6, r_w[125 - k], m_gu[6 + k], d0_ctrl);
            }
            b.zero_test(&[], &r3[1..8], cache_s6, &p_le7);
            b.x(cache_s6);

            // (b) `repay_list` entries with `m_fin <= 7`:
            let mut r_idx = 0usize;
            while r_idx < repay_list.len() {
                let pred = repay_list[r_idx].pred;
                if pred.m_fin >= 8 {
                    r_idx += 1;
                    continue;
                }
                toggle_s3b_band_pred_619_n132(&mut b, None, false, &r3, pred, cache_s6, &all_wires);
                while r_idx < repay_list.len() && repay_list[r_idx].pred == pred {
                    let entry = &repay_list[r_idx];
                    match entry.tgt {
                        S3bRepayTarget::Sign => {
                            if !omit_ms1_mutant { b.cz_via_dirty(cache_s6, sign_s6, entry.m_bit, d0_ctrl); }
                        }
                        S3bRepayTarget::UPos(j) => {
                            b.cz_via_dirty(cache_s6, r_w[131 - j], entry.m_bit, d0_ctrl);
                        }
                    }
                    r_idx += 1;
                }
                toggle_s3b_band_pred_619_n132(&mut b, None, false, &r3, pred, cache_s6, &all_wires);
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
        }).expect("I4_619 S6b_Walk4");
        mark_stage("S6b_Walk4", &mut b.rows, &mut prev_len);

        emit_s6b_restore_0to7_619_n132(&mut b, &r_w, &k_w, &y, &s6a_rec, d0_ctrl, omit_s6a_phase_mutant, &prime, &all_wires);
        for bt in bit0..next_bit { b.rows.push([4, bt, NONE, NONE]); }
        mark_stage("S6b_restore_0to7", &mut b.rows, &mut prev_len);
    }

    emit_s7_619_n132(&mut b, &r_w, &y, &k_w, d0_ctrl, &all_wires);
    mark_stage("S7_619_n132", &mut b.rows, &mut prev_len);

    {
        let mut cur_phys = Vec::with_capacity(256 + n + 126);
        cur_phys.extend_from_slice(&r_w);
        cur_phys.extend_from_slice(&y);
        cur_phys.extend_from_slice(&k_w);
        let mut tgt_phys = Vec::with_capacity(256 + n + 126);
        tgt_phys.extend_from_slice(r);
        tgt_phys.extend_from_slice(y_in);
        tgt_phys.extend_from_slice(clean);
        emit_perm_swaps(&mut b, &cur_phys, &tgt_phys);
    }
    mark_stage("S7c_PermRestore", &mut b.rows, &mut prev_len);

    (b, sc, next_bit - bit0)
}

#[cfg(test)]
mod tests_div_619_i4 {
    use super::*;
    use crate::point_add::{cuts, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::{U256, U512};
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn p_secp() -> U256 {
        U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap()
    }

    fn mul_mod_p(a: U256, b: U256) -> U256 {
        let p = p_secp();
        let prod = a.widening_mul(b);
        U256::from_limbs((prod % U512::from(p)).into_limbs()[0..4].try_into().unwrap())
    }

    fn inv_mod_p(a: U256) -> U256 {
        let p = p_secp();
        let mut exp = p - U256::from(2u64);
        let mut base = a % p;
        let mut acc = U256::from(1u64);
        while !exp.is_zero() {
            if exp.bit(0) { acc = mul_mod_p(acc, base); }
            base = mul_mod_p(base, base);
            exp >>= 1usize;
        }
        acc
    }

    fn run_post619_stats_i4(rows: &[Row]) -> (usize, usize, u16) {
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
            let mut alg = AlgebraSink::new(619, |rs: &[Row]| tail.push_slice(rs));
            let mut sp_cfg = StreamPostConfig::default();
            sp_cfg.max_width = 619;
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

    #[test]
    fn test_i4_toggle_is_alo_exact() {
        // Standalone certification of `toggle_is_alo_exact_619` across ALL adversarial `bl(g)+bl(r') == 126` corners!
        let n = 132usize;
        let r_w: Vec<u16> = (0..n as u16).collect();
        let r3: Vec<u16> = (n as u16..(2 * n + 1) as u16).collect();
        let dirty: Vec<u16> = ((2 * n + 1) as u16..619u16).collect();
        let all_wires: Vec<u16> = (0..619u16).collect();

        let mut b = Builder::new();
        b.opt627 = true;
        toggle_is_alo_exact_619(&mut b, &r_w, &r3, &all_wires);
        let cs = cuts::piece_stats(&b.rows);
        eprintln!("[M] TOGGLE_IS_ALO_EXACT_619 BUILD: max_q={:?} raw_ops={} raw_ccx={}", cs.max_q, cs.ops, cs.ccx);
        assert!(cs.max_q.unwrap() <= 618);

        let mut h = Shake256::default();
        h.update(b"toggle-is-alo-exact-619-v1");
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(b"toggle-is-alo-exact-619-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(619, 65536, &mut xof_sim);
        let mut st = SimExecState::new();
        let mut init_dirty = vec![0u64; dirty.len()];
        for (i, &q) in dirty.iter().enumerate() {
            let mut b8 = [0u8; 8];
            xof.read(&mut b8);
            init_dirty[i] = u64::from_le_bytes(b8);
            sim.qubits[q as usize] = init_dirty[i];
        }
        let pow125 = U256::from(1u64) << 125;
        let mut exp_alo = 0u64;
        let mut init_rw = vec![0u64; n];
        let mut init_r3 = vec![0u64; n + 1];
        let mut lane_cases: Vec<(U256, U256, usize)> = Vec::with_capacity(64);
        let add_boundary = |v: &mut Vec<(U256, U256, usize)>, g: U256, delta: i64| {
            let bv = g.bit_len();
            let kv = 126 - bv;
            let q: U256 = pow125 / g;
            let rp: U256 = if delta < 0 { q - U256::from((-delta) as u64) } else { q + U256::from(delta as u64) };
            assert_eq!(rp.bit_len(), kv);
            let m_fin = 133 - kv;
            v.push((g, rp, m_fin));
        };
        // Exact boundary Q and Q+1 for b = 2, 3, 4 (even+odd+pow2), 5, 8, 12, 16, 20, k = 2, 3, 4, 8, 12 + m_fin = 1..=8 + deep b=30,50,90!
        lane_cases.push((U256::from(1u64), (U256::from(1u64) << 131) + U256::from(7u64), 1)); // m_fin=1
        lane_cases.push((U256::from(3u64), (U256::from(1u64) << 128) + U256::from(5u64), 4)); // m_fin=4
        lane_cases.push((U256::from(1u64), (U256::from(1u64) << 125) + U256::from(3u64), 7)); // m_fin=7
        lane_cases.push((U256::from(1u64), (U256::from(1u64) << 125) - U256::from(1u64), 8)); // m_fin=8 g=1 -> alo=1
        lane_cases.push((U256::from(2u64), (U256::from(1u64) << 124) + U256::from(1u64), 8)); // m_fin=8 g=2 -> alo=0
        lane_cases.push((U256::from(2u64), (U256::from(1u64) << 124) - U256::from(1u64), 9)); // m_fin=9 g=2 (pow2) -> alo=1
        add_boundary(&mut lane_cases, U256::from(3u64), 0);   // b=2 g=3 exact Q -> alo=1
        add_boundary(&mut lane_cases, U256::from(3u64), 1);   // b=2 g=3 exact Q+1 -> alo=0
        lane_cases.push((U256::from(4u64), (U256::from(1u64) << 123) - U256::from(1u64), 10)); // b=3 g=4 pow2 -> alo=1
        add_boundary(&mut lane_cases, U256::from(5u64), 0);   // b=3 odd Q
        add_boundary(&mut lane_cases, U256::from(5u64), 1);   // b=3 odd Q+1
        add_boundary(&mut lane_cases, U256::from(6u64), 0);   // b=3 EVEN g=6 Q
        add_boundary(&mut lane_cases, U256::from(6u64), 1);   // b=3 EVEN g=6 Q+1
        add_boundary(&mut lane_cases, U256::from(12u64), 0);  // b=4 t=2 Q
        add_boundary(&mut lane_cases, U256::from(12u64), 1);  // b=4 t=2 Q+1
        add_boundary(&mut lane_cases, U256::from(15u64), 0);  // b=4 odd Q
        add_boundary(&mut lane_cases, U256::from(15u64), 1);  // b=4 odd Q+1
        add_boundary(&mut lane_cases, U256::from(24u64), 0);  // b=5 t=3 Q
        add_boundary(&mut lane_cases, U256::from(24u64), 1);  // b=5 t=3 Q+1
        add_boundary(&mut lane_cases, U256::from(200u64), 0); // b=8 even Q
        add_boundary(&mut lane_cases, U256::from(200u64), 1); // b=8 even Q+1
        add_boundary(&mut lane_cases, U256::from(3001u64), 0);// b=12 odd Q
        add_boundary(&mut lane_cases, U256::from(3001u64), 1);// b=12 odd Q+1
        add_boundary(&mut lane_cases, U256::from(48000u64), 0);// b=16 even Q
        add_boundary(&mut lane_cases, U256::from(48000u64), 1);// b=16 even Q+1
        add_boundary(&mut lane_cases, U256::from(777777u64), 0);// b=20 odd Q
        add_boundary(&mut lane_cases, U256::from(777777u64), 1);// b=20 odd Q+1
        // High-k symmetry (r' = 1, 2, 3, 5, 6, 200, 3000):
        lane_cases.push(((U256::from(1u64) << 125) - U256::from(1u64), U256::from(1u64), 132)); // k=1 alo=1
        lane_cases.push(((U256::from(1u64) << 125) + U256::from(3u64), U256::from(1u64), 132)); // k=1 alo=0
        let add_k_boundary = |v: &mut Vec<(U256, U256, usize)>, rp: U256, delta: i64| {
            let kv = rp.bit_len();
            let q: U256 = pow125 / rp;
            let g: U256 = if delta < 0 { q - U256::from((-delta) as u64) } else { q + U256::from(delta as u64) };
            v.push((g, rp, 133 - kv));
        };
        add_k_boundary(&mut lane_cases, U256::from(3u64), 0);    // k=2 Q
        add_k_boundary(&mut lane_cases, U256::from(3u64), 1);    // k=2 Q+1
        add_k_boundary(&mut lane_cases, U256::from(6u64), 0);    // k=3 even Q
        add_k_boundary(&mut lane_cases, U256::from(6u64), 1);    // k=3 even Q+1
        add_k_boundary(&mut lane_cases, U256::from(12u64), 0);   // k=4 t=2 Q
        add_k_boundary(&mut lane_cases, U256::from(12u64), 1);   // k=4 t=2 Q+1
        add_k_boundary(&mut lane_cases, U256::from(3000u64), 0); // k=12 even Q
        add_k_boundary(&mut lane_cases, U256::from(3000u64), 1); // k=12 even Q+1
        // Power-of-2 r' with g > 2^{b-1} (g * 2^{k-1} < 2^{b+k-1} = 2^{125} -> MUST be alo=1!):
        lane_cases.push(((U256::from(1u64) << 123) + U256::from(1u64), U256::from(2u64), 131)); // k=2 r'=2
        lane_cases.push(((U256::from(1u64) << 122) + U256::from(1u64), U256::from(4u64), 130)); // k=3 r'=4
        lane_cases.push(((U256::from(1u64) << 121) + U256::from(5u64), U256::from(8u64), 129)); // k=4 r'=8
        lane_cases.push(((U256::from(1u64) << 113) + U256::from(7u64), U256::from(2048u64), 121)); // k=12 r'=2048
        lane_cases.push(((U256::from(1u64) << 122), U256::from(4u64), 130)); // both pow2 -> alo=1!
        // Mid-range b = 30, 60, 90 (well separated from 2^{-18}):
        for &bv in &[25usize, 40, 63, 85, 110] {
            let kv = 126 - bv;
            let g_lo = (U256::from(1u64) << (bv - 1)) + (U256::from(1u64) << (bv - 3));
            let rp_lo = (U256::from(1u64) << (kv - 1)) + (U256::from(1u64) << (kv - 3)); // < 2^{125}
            let rp_hi = (U256::from(1u64) << kv) - U256::from(1u64); // > 2^{125}
            lane_cases.push((g_lo, rp_lo, 133 - kv));
            lane_cases.push((g_lo, rp_hi, 133 - kv));
        }
        // Fill remaining lanes up to 64 with random m_fin in 8..=131 (both b <= m-8 and b >= m-6):
        while lane_cases.len() < 64 {
            let idx = lane_cases.len();
            let m_fin = 8 + (idx * 7) % 120;
            let kv = 133 - m_fin;
            let mut buf = [0u8; 32];
            xof.read(&mut buf);
            let mut rp = (U256::from_le_bytes::<32>(buf) & ((U256::from(1u64) << (kv - 1)) - U256::from(1u64)))
                | (U256::from(1u64) << (kv - 1));
            if rp.is_zero() { rp = U256::from(1u64); }
            let bv = if idx % 2 == 0 { (m_fin - 8).max(1) } else { m_fin - 6 };
            let g = (U256::from(1u64) << (bv - 1)) | U256::from(1u64);
            lane_cases.push((g, rp, m_fin));
        }
        assert_eq!(lane_cases.len(), 64);

        for (lane, &(g, rp, m_fin)) in lane_cases.iter().enumerate() {
            let mask = 1u64 << lane;
            let kv = 133 - m_fin;
            assert_eq!(rp.bit_len(), kv);
            let prod = U512::from(g) * U512::from(rp);
            if prod < U512::from(pow125) { exp_alo |= mask; }
            for i in 0..m_fin {
                if g.bit(i) { init_rw[i] |= mask; }
            }
            let mut buf = [0u8; 32];
            xof.read(&mut buf);
            let u_rand = U256::from_le_bytes::<32>(buf);
            for i in m_fin..n {
                if u_rand.bit(i - m_fin) { init_rw[i] |= mask; }
            }
            for i in 0..kv {
                if rp.bit(i) { init_r3[n - i] |= mask; }
            }
        }
        for i in 0..n { sim.qubits[r_w[i] as usize] = init_rw[i]; }
        for i in 0..=n { sim.qubits[r3[i] as usize] = init_r3[i]; }

        let mut op_buf = Vec::with_capacity(65536);
        for chunk in b.rows.chunks(65536) {
            op_buf.clear();
            for &r in chunk { op_buf.push(row_to_op(r)); }
            sim.apply_chunk(&mut st, op_buf.iter());
        }
        let got_alo = sim.qubits[r3[0] as usize];
        let diff_alo = got_alo ^ exp_alo;
        let rw_bad = (0..n).filter(|&i| sim.qubits[r_w[i] as usize] != init_rw[i]).count();
        let r3_bad = (1..=n).filter(|&i| sim.qubits[r3[i] as usize] != init_r3[i]).count();
        let d_bad = dirty.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_dirty[i]).count();
        let ph = sim.phase.count_ones();
        if diff_alo != 0 {
            for lane in 0..64usize {
                if (diff_alo >> lane) & 1 != 0 {
                    let (g, rp, mf) = lane_cases[lane];
                    eprintln!("  [IS_ALO FAIL] lane={lane} m_fin={mf} b={} k={} g={:#x} exp={} got={}",
                        g.bit_len(), rp.bit_len(), g, (exp_alo >> lane) & 1, (got_alo >> lane) & 1);
                }
            }
        }
        eprintln!("[M] TOGGLE_IS_ALO_EXACT_619 64-SHOT CERT: ops={} bad={}/64 rw_bad={rw_bad} r3_bad={r3_bad} dirty={d_bad} ph={ph}",
            cs.ops, diff_alo.count_ones());
        assert_eq!((diff_alo, rw_bad, r3_bad, d_bad, ph), (0, 0, 0, 0, 0));
    }

    fn eval_div_619_i4_batch(
        rows: &[Row],
        seed: &[u8],
        inject_corners: bool,
    ) -> (usize, usize, usize, usize, usize) {
        let (n, c_len, n_lo, w_sm) = (132usize, 126usize, 125usize, 123usize);
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + c_len) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + c_len) as u16..619u16).collect();
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << (n - 1);
        let top_alo = U256::from(1u64) << n_lo;
        let r_min = U256::from(1u64) << w_sm;
        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
        let sm_cut = U256::from(1u64) << w_sm;
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();

        let mut sim = Simulator::new(619, 65536, &mut xof_sim);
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
                        0 => { rv = sm_cut + U256::from(1u64); }
                        1 => { rv = sm_cut + U256::from(2u64); }
                        2 => { rv = sm_cut + U256::from(4u64); }
                        3 => { rv = sm_cut + U256::from(8u64); }
                        4 => { rv = sm_cut + U256::from(16u64); }
                        5 => { rv = sm_cut + U256::from(32u64); }
                        6 => { rv = top_alo - U256::from(1u64); } // exact top of A-Lo (odd)
                        7 => { rv = top_alo - U256::from(2u64); } // exact top of A-Lo (t=1)
                        8 => { rv = top_alo - U256::from(16u64); } // exact top of A-Lo (16|r)
                        9 => { rv = top_alo + U256::from(2u64); } // exact bottom of A-Hi (t=1)
                        10 => { rv = top_alo + U256::from(3u64); } // exact bottom of A-Hi (odd)
                        11 => { rv = top_alo + U256::from(4u64); } // exact bottom of A-Hi (t=2)
                        12 => { rv = top_alo + U256::from(16u64); } // exact bottom of A-Hi (16|r)
                        // Exact bl(g) + bl(r') == 126 seam corners (BOTH < 2^{125} and >= 2^{125}!)
                        13 => { let g = U256::from(3u64); let rp = top_alo / g; rv = g * rp; yv = (yv / g) * g; } // A-Lo b=2 exact Q!
                        14 => { let g = U256::from(3u64); let rp = top_alo / g + U256::from(1u64); rv = g * rp; yv = (yv / g) * g; } // A-Hi b=2 exact Q+1!
                        15 => { let g = U256::from(6u64); let rp = top_alo / g; rv = g * rp; yv = (yv / g) * g; } // A-Lo b=3 even Q!
                        16 => { let g = U256::from(6u64); let rp = top_alo / g + U256::from(1u64); rv = g * rp; yv = (yv / g) * g; } // A-Hi b=3 even Q+1!
                        17 => { let g = U256::from(15u64); let rp = top_alo / g; rv = g * rp; yv = (yv / g) * g; } // A-Lo b=4 odd Q!
                        18 => { let g = U256::from(15u64); let rp = top_alo / g + U256::from(1u64); rv = g * rp; yv = (yv / g) * g; } // A-Hi b=4 odd Q+1!
                        19..=23 => { rv &= top_alo - U256::from(1u64); } // random A-Lo
                        24..=27 => { rv = (rv & (top_alo - U256::from(1u64))) | top_alo; } // B7a / A-Hi lowest
                        28..=30 => { rv = (rv & ((top_bit >> 2) - U256::from(1u64))) | (top_bit >> 2); }
                        31..=33 => { rv = (rv & ((top_bit >> 1) - U256::from(1u64))) | (top_bit >> 1); }
                        34 => { rv = top_bit + U256::from(15u64); } // B1 t=0
                        35 => { rv = top_bit + U256::from(18u64); } // B1 t=1
                        36 => { rv = top_bit + U256::from(20u64); } // B1 t=2 tv=0
                        37 => { rv = top_bit + (top_bit >> 1) + U256::from(20u64); } // B1 t=2 tv=1
                        38 => { rv = top_bit + U256::from(24u64); } // B1 t=3
                        39 => { rv = top_bit + U256::from(32u64); } // B1 t>=4 (32|r)
                        40 => { rv = top_bit + U256::from(48u64); } // B1 t>=4 (16||r)
                        41 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 t=0
                        42 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(10u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 t=1
                        43 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(12u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 t=2
                        44 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(16u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 t>=3
                        45 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // B3a t=0
                        46 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(22u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // B3a t=1
                        47 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(24u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // B3a t>=3
                        48 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(27u64)); yv = (yv / U256::from(9u64)) * U256::from(9u64); } // B4a
                        49 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(29u64)); yv = (yv / U256::from(17u64)) * U256::from(17u64); } // B5a
                        50 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(37u64)); yv = (yv / U256::from(33u64)) * U256::from(33u64); } // B6a
                        51 => { rv = U256::from(65u64) * ((top_bit >> 6) + U256::from(43u64)); yv = (yv / U256::from(65u64)) * U256::from(65u64); } // B7a
                        52 => { rv = U256::from(129u64) * ((top_bit >> 7) + U256::from(47u64)); yv = (yv / U256::from(129u64)) * U256::from(129u64); } // B8a
                        53 => { rv = U256::from(257u64) * ((top_bit >> 8) + U256::from(53u64)); yv = (yv / U256::from(257u64)) * U256::from(257u64); } // B9a
                        54 => { rv = U256::from(513u64) * ((top_bit >> 9) + U256::from(59u64)); yv = (yv / U256::from(513u64)) * U256::from(513u64); } // B10+ odd
                        55 => { rv = U256::from(513u64) * ((top_bit >> 9) + U256::from(64u64)); yv = (yv / U256::from(513u64)) * U256::from(513u64); } // B10+ even
                        56 => { rv = top_bit + U256::from(12345u64); yv = ((yv >> 1usize) / rv) * rv; } // r'=1
                        57 => { rv = top_bit + U256::from(12346u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 1usize); } // r'=2
                        58 => { rv = U256::from(3u64) * ((top_bit / U256::from(3u64)) + U256::from(7u64)); yv = ((yv >> 1usize) / rv) * rv + (rv / U256::from(3u64)); } // r'=3
                        59 => { rv = r_mask; } // 2^132 - 1 (top band, odd)
                        60 => { rv = r_mask - U256::from(1u64); } // t=1
                        61 => { rv = r_mask - U256::from(3u64); } // t=2
                        62 => { rv = r_mask - U256::from(7u64); } // t=3
                        63 => { rv = r_mask - U256::from(15u64); } // 16|r
                        _ => { rv |= top_bit; }
                    }
                }
                if rv >= r_min && rv <= r_mask && yv < p - U256::from(3u64) * rv && yv >= rv * c_secp {
                    if rv == top_alo || rv == top_bit { continue; }
                    if (yv % rv).is_zero() && yv.bit(255) { continue; }
                    if (yv % rv) < (U256::from(1u64) << (n - 19)) && !(yv % rv).is_zero() { continue; }
                    let y_out = mul_mod_p(yv, inv_mod_p(rv));
                    break (rv, yv, y_out);
                }
            };
            exp_r[lane] = rv;
            exp_out[lane] = y_out;
            for j in 0..n { if rv.bit(j) { sim.qubits[r_w[j] as usize] |= mask; } }
            for j in 0..256 { if y_in.bit(j) { sim.qubits[y_w[j] as usize] |= mask; } }
        }
        let init_qubits = sim.qubits.clone();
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
                if vb < 24 {
                    eprintln!("  [DIV619_I4] lane={lane:2} r={:#x} r_ok={} y_ok={} ph={}",
                        exp_r[lane], got_r == exp_r[lane], got_y == exp_out[lane], (sim.phase >> lane) & 1);
                }
                if got_y != exp_out[lane] { vb += 1; }
            }
            if got_r != exp_r[lane] { rb += 1; }
        }
        let anc = clean_w.iter().filter(|&&q| sim.qubits[q as usize] != 0).count();
        let pd = pass_w.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_pass[i]).count();
        let ph = sim.phase.count_ones() as usize;
        let _ = init_qubits;
        (vb, rb, anc, pd, ph)
    }

    #[test]
    fn test_div_619_n132_cert() {
        let (n, c_len) = (132usize, 126usize);
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + c_len) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + c_len) as u16..619u16).collect();

        let (mut b, sc, n_cl) = emit_div_619_n132(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty I4_619");
        eprintln!("[M] DIV_619_N132(I4) BUILD: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl}", cs.ops, cs.ccx, cs.hmr);
        for &(name, ops, ccx) in &sc {
            eprintln!("    stage {name:20}: ops={ops:10} ccx={ccx:9}");
        }
        assert!(max_q <= 618, "I4_619 max_q={max_q} > 618!");
        let (vb, rb, anc, pd, ph) = eval_div_619_i4_batch(&b.rows, b"div619-n132-clean-v1", true);
        eprintln!("[M] DIV_619_N132(I4) 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={vb}/64 r_bad={rb} anc={anc} pd={pd} ph={ph}",
            cs.ops, cs.ccx, cs.hmr);
        assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "I4_619 64-shot FAILED!");
        b.x(y_w[0]);
        let (vvb, _, _, _, _) = eval_div_619_i4_batch(&b.rows, b"div619-n132-valpoison", true);
        b.rows.pop();
        eprintln!("[M] DIV_619_N132(I4) VALUE-POISON: val_bad={vvb}/64");
        assert_eq!(vvb, 64);
        let (post_ops, post_ccx, post_max_q) = run_post619_stats_i4(&b.rows);
        eprintln!("[M] DIV_619_N132(I4) POST619: post_ops={post_ops} post_ccx={post_ccx} post_max_q={post_max_q}");
        assert!(post_max_q <= 618);
        drop(b);

        let (bp, _, _) = emit_div_619_n132_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let (pvb, prb, panc, ppd, pph) = eval_div_619_i4_batch(&bp.rows, b"div619-n132-ms1poison", true);
        eprintln!("[M] DIV_619_N132(I4) PHASE-POISON(ms1): val_bad={pvb} ph={pph}/64");
        assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
        assert!(pph > 0);
        drop(bp);

        let (bp2, _, _) = emit_div_619_n132_impl(&r_w, &y_w, &clean_w, &pass_w, 60_000, false, true);
        let (p2vb, p2rb, p2anc, p2pd, p2ph) = eval_div_619_i4_batch(&bp2.rows, b"div619-n132-s6apoison", true);
        eprintln!("[M] DIV_619_N132(I4) PHASE-POISON(s6a): val_bad={p2vb} ph={p2ph}/64");
        assert_eq!((p2vb, p2rb, p2anc, p2pd), (0, 0, 0, 0));
        assert!(p2ph > 0);
    }

    #[test]
    fn test_div_619_n132_4096() {
        let (n, c_len) = (132usize, 126usize);
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + c_len) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + c_len) as u16..619u16).collect();

        let (b, _, n_cl) = emit_div_619_n132(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty I4_619");
        assert!(max_q <= 618);
        let rows_ref: &[Row] = &b.rows;
        let results: Vec<(usize, usize, usize, usize, usize)> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..8usize).map(|tid| {
                s.spawn(move || {
                    let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0usize, 0, 0, 0, 0);
                    for batch in (tid * 8)..((tid + 1) * 8) {
                        let seed = format!("div619-n132-4096-b{batch:02}");
                        let (vb, rb, anc, pd, ph) = eval_div_619_i4_batch(rows_ref, seed.as_bytes(), batch < 4);
                        tvb += vb; trb += rb; tanc += anc; tpd += pd; tph += ph;
                        if vb + rb + anc + pd + ph > 0 { break; }
                    }
                    (tvb, trb, tanc, tpd, tph)
                })
            }).collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0, 0, 0, 0, 0);
        for (vb, rb, anc, pd, ph) in results { tvb += vb; trb += rb; tanc += anc; tpd += pd; tph += ph; }
        eprintln!("[M] DIV_619_N132(I4) 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl} val_bad={tvb}/4096 r_bad={trb} anc={tanc} pd={tpd} ph={tph}",
            cs.ops, cs.ccx, cs.hmr);
        assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0));
    }
}
