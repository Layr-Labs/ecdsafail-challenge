// =================================================================================================
// `Q = 620` (`max_q <= 619`) ZERO-HELPER (`H = 0`) `t_final` RECOVERY (`Asym-(125, 131)`)
// Included directly inside `walkpair_k5.rs` so it shares the private helper scope cleanly.
// =================================================================================================

/// Classical bit slots for Regime 2 (`t_big[124] == 1`) `t_fin[0]` & `t_fin[1]` erasures (4 sectors each).
pub const ASYM125_TFINAL_0H_R2_T0_BASE: u16 = 63240; // 63240..=63243
pub const ASYM125_TFINAL_0H_R2_T1_BASE: u16 = 63244; // 63244..=63247

/// Relay `s_cap` override for `Q = 620` `t_final` (`RELAY_S_CAP = 26`, 0/288,768 GK shift tail).
pub const Q620_TFINAL_RELAY_SCAP: Option<usize> = Some(26);

/// `W1` `e = 18, Q = 620` entry erasures on `q494..512` (`lam[238..256]`), repaid & cleared by `ScanB_620`.
pub const W1_ENTRY_HMR_E18_620: [(u16, u16); 18] = [
    (494, 64001), (495, 64002), (496, 64003), (497, 64004), (498, 64005),
    (499, 11879), (500, 11871), (501, 11863), (502, 11855), (503, 11847),
    (504, 10862), (505, 10863), (506, 10864), (507, 10865),
    (508, 10866), (509, 10867), (510, 10868), (511, 10869),
];

/// `W2` `e = 18, Q = 620` entry erasures on `q494..512` (`lam[238..256]`), repaid & cleared by `ScanI_620`.
pub const W2_ENTRY_HMR_E18_620: [(u16, u16); 18] = [
    (494, 64009), (495, 64010), (496, 64011), (497, 64012), (498, 64013),
    (499, 11882), (500, 11874), (501, 11866), (502, 11858), (503, 11850),
    (504, 11338), (505, 11339), (506, 11340), (507, 11341),
    (508, 11342), (509, 11343), (510, 11344), (511, 11345),
];

/// `W3` `e = 18, Q = 620` entry erasures on `q494..512` (`lam[238..256]`), repaid & cleared by `ScanBp_620`.
pub const W3_ENTRY_HMR_E18_620: [(u16, u16); 18] = [
    (494, 64017), (495, 64018), (496, 64019), (497, 64020), (498, 64021),
    (499, 11883), (500, 11875), (501, 11867), (502, 11859), (503, 11851),
    (504, 11346), (505, 11347), (506, 11348), (507, 11349),
    (508, 11350), (509, 11351), (510, 11352), (511, 11353),
];

/// `W4` `e = 18, Q = 620` entry erasures on `q494..512` (`m[238..256]`), repaid & cleared by `ScanIp_620`.
pub const W4_ENTRY_HMR_E18_620: [(u16, u16); 18] = [
    (494, 64025), (495, 64026), (496, 64027), (497, 64028), (498, 64029),
    (499, 11884), (500, 11876), (501, 11868), (502, 11860), (503, 11852),
    (504, 11354), (505, 11355), (506, 11356), (507, 11357),
    (508, 11358), (509, 11359), (510, 11360), (511, 11361),
];

// `scaled_run` specialized for Regime 2 (`n = 125`, `w_lo = w[0..124]`, implicit `w[124] === 1`).
fn scaled_run_const_w_msb_125(e: &mut Emit, x: &[u16], w_lo: &[u16], q: u16, count: usize, low: Option<&[u16]>, d: &[u16]) {
    let a_lo = &w_lo[1..]; // 123 bits; full `a` is `[a_lo, CONST_1]` (124 bits)
    let nx = x.len();      // 125
    assert_eq!(nx, 125);
    assert_eq!(w_lo.len(), 124);
    let mut z = x.to_vec();
    let center = |s: &mut Emit| {
        s.xs(a_lo);
        add_cout_const_msb0(s, a_lo, &x[..nx - 1], x[nx - 1], d);
        s.xs(a_lo);
        s.x(x[nx - 1]);
        s.x(w_lo[0]);
        s.cinc_dirty(&w_lo[..1], x, d);
        s.x(w_lo[0]);
    };
    center(e);
    let propagate = |s: &mut Emit| {
        for j in 1..31 {
            s.x(w_lo[j]);
            s.ccx(w_lo[j], d[j], d[j + 1]);
            s.x(w_lo[j]);
        }
    };
    for step in 1..=count {
        z.rotate_right(1);
        e.cx(z[0], q);
        e.cx(q, z[0]);
        e.ccx(q, w_lo[0], z[0]);
        e.x(q);
        for &b in &z { e.cx(q, b); }
        add_cout_const_msb1(e, a_lo, &z[..nx - 1], z[nx - 1], d);
        for &b in &z { e.cx(q, b); }
        e.x(q);
        let mask = |s: &mut Emit| {
            for j in 0..32 {
                s.cx(w_lo[j + 1], z[j]);
                if let Some(p) = low {
                    if j >= step { s.cx(p[j - step], z[j]); }
                    if j > step { s.cx(p[j - step - 1], z[j]); }
                }
            }
        };
        mask(e);
        let read = |s: &mut Emit| {
            for j in 1..32 {
                s.cx(z[j - 1], z[j]);
                s.ccx(z[j], d[j], q);
                s.cx(z[j - 1], z[j]);
            }
        };
        e.cx(z[0], q);
        read(e);
        e.reverse(propagate);
        e.x(d[1]);
        e.cx(w_lo[0], d[1]);
        propagate(e);
        read(e);
        mask(e);
    }
    if count % 2 == 1 {
        e.reverse(propagate);
        e.x(d[1]);
        e.cx(w_lo[0], d[1]);
        propagate(e);
    }
    e.crot_left(&[], &z, count % nx, d);
    e.reverse(center);
}

// `scaled_slice` specialized for Regime 2 (`n = 125`, `w_lo = w[0..124]`, implicit `w[124] === 1`).
fn scaled_slice_const_w_msb_125(e: &mut Emit, x: &[u16], w_lo: &[u16], u: &[u16], upper: bool, f: u16, d: &[u16]) {
    let n = x.len();
    assert_eq!(n, 125);
    assert_eq!(w_lo.len(), 124);
    let lo = if upper { &x[31..n - 33] } else { &x[31..95] }; // upper: 31..92 (61 = u[64..125]), lower: 31..95 (64 = u[0..64])
    let hi = if upper { &x[n - 33..] } else { &x[95..] };
    let (tap, pool) = (d[0], &d[1..]);
    let add = |s: &mut Emit, c: u16| {
        s.add_cout(if upper { &u[64..] } else { &u[..64] }, lo, c);
    };
    let borrow = |s: &mut Emit, nonzero: bool| {
        let read = |v: &mut Emit| {
            if nonzero { v.cx(tap, f); }
            v.zero_test(&[tap], hi, f, pool);
        };
        read(s);
        s.reverse(|v| add(v, tap));
        read(s);
        add(s, tap);
    };
    add(e, f);
    e.cinc_dirty(&[f], hi, d);
    borrow(e, true);
    e.cge(&[x[124]], &x[..124], w_lo, f, d);
    csub_asym_dirty_mc(e, &[f], w_lo, x, d);
    e.cx(f, x[124]);
    borrow(e, false);
}

// `scaled_poly` specialized for Regime 2 (`n = 125`, `w_lo = w[0..124]`, implicit `w[124] === 1`).
fn scaled_poly_const_w_msb_125(e: &mut Emit, x: &[u16], w_lo: &[u16], u: &[u16], q: u16, d: &[u16]) {
    let n = x.len();
    assert_eq!(n, 125);
    assert_eq!(w_lo.len(), 124);
    for i in 64..n {
        e.cx(u[i], x[i - 33]);
    }
    let mut prev = 320usize;
    for (k, j, neg) in [
        (0, 256, false), (64, 32, true), (64, 10, true), (64, 6, false),
        (64, 4, true), (64, 0, true), (0, 32, true), (0, 10, true),
        (0, 6, false), (0, 4, true), (0, 0, true),
    ] {
        scaled_run_const_w_msb_125(e, x, w_lo, q, prev - (k + j), None, d);
        let term = |s: &mut Emit| scaled_slice_const_w_msb_125(s, x, w_lo, u, k == 64, q, d);
        if neg { e.reverse(term); } else { term(e); }
        prev = k + j;
    }
    let low = |s: &mut Emit| {
        for i in (0..30).rev() {
            s.cadd_const_u64(&[u[i]], &u[i + 1..31], ((1u64 << 30) - 489) & ((1u64 << (30 - i)) - 1), d);
        }
    };
    low(e);
    e.reverse(|s| scaled_run_const_w_msb_125(s, x, w_lo, q, 31, Some(&u[..31]), d));
    e.reverse(low);
}

/// `reduce_r_sh0` for `n = 125, r_reg.len() = 131`, using implicit `V[0] === 1` and `V[124] === 1` (gated on `m_top`).
fn reduce_r_sh0_odd_msb1_125(
    e: &mut Emit,
    r_reg: &[u16],
    v_mid: &[u16],
    m_top: u16,
    h0: u16,
    dp: &[u16],
) {
    assert_eq!(r_reg.len(), 131);
    assert_eq!(v_mid.len(), 123);
    let n = 125usize;
    let extra = 6usize;
    for s in (0..=extra).rev() {
        let scr = if s == extra { h0 } else { r_reg[n + s] };
        let hi = r_reg[n - 1 + s];
        let x_lo = r_reg[s];
        let x_mid = &r_reg[s + 1..n - 1 + s]; // 123 bits
        e.cge(&[m_top, hi, x_lo], x_mid, v_mid, scr, dp);
        e.x(x_lo);
        e.clt(&[m_top, hi, x_lo], v_mid, x_mid, scr, dp);
        e.x(x_lo);
        e.cdec_dirty(&[m_top, scr], &r_reg[s..n + s], dp);
        csub_asym_dirty_mc(e, &[m_top, scr], v_mid, &r_reg[s + 1..n + s], dp);
        e.ccx(m_top, scr, hi);
    }
}

/// `add_mod_full` specialized for Regime 2 `V` odd (`n = 125, n_r = 131, sh === 0`):
#[allow(clippy::too_many_arguments)]
fn add_mod_full_sh0_n125_mt(
    e: &mut Emit,
    r_reg: &[u16],
    m_virt: &[u16],
    t_vec: &[u16],
    t1_is_one: bool,
    d_lo: &[u16],
    h0: u16,
    h1: u16,
    dp_add: &[u16],
) {
    assert_eq!(r_reg.len(), 131);
    assert_eq!(m_virt.len(), 125);
    assert_eq!(t_vec.len(), 125);
    assert_eq!(d_lo.len(), 124);
    let mt = m_virt[124];
    let mut base_pool = Vec::with_capacity(dp_add.len() + 99 + 97);
    base_pool.extend_from_slice(dp_add);
    base_pool.extend_from_slice(&r_reg[..99]);
    base_pool.extend_from_slice(&t_vec[2..99]);
    let dp_1 = make_dirty(&base_pool, &[], &[&[h0, h1, mt], d_lo, m_virt]);

    e.reverse(|s| odd_run(s, d_lo, h1, m_virt, h0, dp_add, 198));
    add_at_58_mt(e, m_virt, d_lo, h1, h0, dp_add);
    e.reverse(|sub| terminal_high_product(sub, r_reg, t_vec, m_virt, d_lo, h1, h0, dp_add));
    for p_idx in (0..198usize).rev() {
        if p_idx > 132 { continue; }
        if p_idx == 132 {
            odd_run(e, d_lo, h1, m_virt, h0, dp_add, 66);
        } else {
            single_odd(e, d_lo, h1, m_virt, h0, dp_add);
        }
        if p_idx == 32 || p_idx == 10 || p_idx == 4 || p_idx == 0 {
            e.reverse(|sub| unit_odd(sub, &[], d_lo, h1, m_virt, h0, &dp_1));
        } else if p_idx == 6 {
            unit_odd(e, &[], d_lo, h1, m_virt, h0, &dp_1);
        }
        if (101..=132).contains(&p_idx) {
            let j = p_idx - 2; // j in 99..=130
            e.reverse(|s| slice_odd(s, r_reg[j], 0, &t_vec[2..99], d_lo, h1, m_virt, h0, dp_add));
        }
        if t1_is_one {
            if (100..=131).contains(&p_idx) {
                let j = p_idx - 1; // j in 99..=130
                e.reverse(|sub| unit_odd(sub, &[r_reg[j]], d_lo, h1, m_virt, h0, &dp_1));
            }
            if p_idx == 1 {
                e.reverse(|s| slice_odd_const1(s, &r_reg[..99], d_lo, h1, m_virt, h0, dp_add));
            }
        }
        if (2..=124).contains(&p_idx) {
            e.reverse(|s| slice_odd(s, t_vec[p_idx], 0, &r_reg[..99], d_lo, h1, m_virt, h0, dp_add));
        }
    }
}

/// `add_mod_full` specialized for Regime 2 `2 || V` (`v_half_virt = [t_big[1..124], g_2divv]`, `n = 124, n_r = 131, sh === 0`):
#[allow(clippy::too_many_arguments)]
fn add_mod_full_sh0_2divv_125(
    e: &mut Emit,
    r_reg: &[u16],
    v_half_virt: &[u16],
    t_vec: &[u16],
    d_lo: &[u16],
    h0: u16,
    h1: u16,
    dp_add: &[u16],
) {
    assert_eq!(r_reg.len(), 131);
    assert_eq!(v_half_virt.len(), 124);
    assert_eq!(t_vec.len(), 125);
    assert_eq!(d_lo.len(), 123);
    let mut base_pool = Vec::with_capacity(dp_add.len() + 99 + 97);
    base_pool.extend_from_slice(dp_add);
    base_pool.extend_from_slice(&r_reg[..99]);
    base_pool.extend_from_slice(&t_vec[2..99]);
    let dp_1 = make_dirty(&base_pool, &[], &[&[h0, h1, v_half_virt[123]], d_lo, v_half_virt]);

    e.reverse(|s| odd_run(s, d_lo, h1, v_half_virt, h0, dp_add, 198));
    add_at_58(e, v_half_virt, d_lo, h1, h0, dp_add);
    e.reverse(|sub| terminal_high_product_ex(sub, r_reg, &t_vec[..124], v_half_virt, d_lo, h1, h0, dp_add, Some(t_vec[124])));
    for p_idx in (0..198usize).rev() {
        if p_idx > 132 { continue; }
        if p_idx == 132 {
            odd_run(e, d_lo, h1, v_half_virt, h0, dp_add, 66);
        } else {
            single_odd(e, d_lo, h1, v_half_virt, h0, dp_add);
        }
        if p_idx == 32 || p_idx == 10 || p_idx == 4 || p_idx == 0 {
            e.reverse(|sub| unit_odd(sub, &[], d_lo, h1, v_half_virt, h0, &dp_1));
        } else if p_idx == 6 {
            unit_odd(e, &[], d_lo, h1, v_half_virt, h0, &dp_1);
        }
        if (101..=132).contains(&p_idx) {
            let j = p_idx - 2; // j in 99..=130
            e.reverse(|s| slice_odd(s, r_reg[j], 0, &t_vec[2..99], d_lo, h1, v_half_virt, h0, dp_add));
        }
        if (99..=130).contains(&p_idx) {
            e.reverse(|sub| unit_odd(sub, &[r_reg[p_idx]], d_lo, h1, v_half_virt, h0, &dp_1));
        }
        if (2..=124).contains(&p_idx) {
            e.reverse(|s| slice_odd(s, t_vec[p_idx], 0, &r_reg[..99], d_lo, h1, v_half_virt, h0, dp_add));
        }
        if p_idx == 0 {
            e.reverse(|s| slice_odd(s, v_half_virt[0], 0, &r_reg[..99], d_lo, h1, v_half_virt, h0, dp_add));
        }
    }
}

fn step_mod_sh0_keep_w_125(e: &mut Emit, d125: &[u16], r0: &[u16], v_mid: &[u16], w: u16, dp: &[u16]) {
    assert_eq!(d125.len(), 125);
    assert_eq!(r0.len(), 125);
    assert_eq!(v_mid.len(), 123);
    e.sub_mod(r0, d125);
    e.xs(d125);
    e.clt(&[], d125, r0, w, dp);
    e.xs(d125);
    e.cinc_dirty(&[w], d125, dp);
    e.reverse(|s| csub_asym_dirty_mc(s, &[w], v_mid, &d125[1..125], dp));
    e.cx(w, d125[124]);
}

fn step_mod_sh0_w_125(e: &mut Emit, d125: &[u16], r0: &[u16], v_mid: &[u16], w: u16, dp: &[u16]) {
    step_mod_sh0_keep_w_125(e, d125, r0, v_mid, w, dp);
    e.add_mod(r0, d125);
    e.clt(&[], d125, r0, w, dp);
    e.cge(&[d125[124], d125[0]], &d125[1..124], v_mid, w, dp);
    e.x(d125[0]);
    e.clt(&[d125[124], d125[0]], v_mid, &d125[1..124], w, dp);
    e.x(d125[0]);
    e.sub_mod(r0, d125);
}

fn step_b_dt_hi_125(e: &mut Emit, d0: u16, d_hi: &[u16], r_odd: u16, r_hi: &[u16], v_mid: &[u16], dp: &[u16]) {
    assert_eq!(v_mid.len(), 123);
    e.cadd_mod(&[d0], r_hi, d_hi, dp);
    e.cinc_dirty(&[d0, r_odd], d_hi, dp);
    e.x(r_odd);
    csub_asym_dirty_mc(e, &[d0, r_odd], v_mid, d_hi, dp);
    e.ccx(d0, r_odd, d_hi[123]);
    e.x(r_odd);
}

fn step_d_ue_hi_125(e: &mut Emit, r_odd: u16, r_hi: &[u16], v_mid: &[u16], dp: &[u16]) {
    assert_eq!(v_mid.len(), 123);
    for &q in r_hi { e.cx(r_odd, q); }
    e.cinc_dirty(&[r_odd], r_hi, dp);
    e.reverse(|s| csub_asym_dirty_mc(s, &[r_odd], v_mid, r_hi, dp));
    e.cx(r_odd, r_hi[123]);
}

fn step_e_dh_hi2_125(e: &mut Emit, d_hi: &[u16], r_odd: u16, r_hi: &[u16], v_mid: &[u16], dp: &[u16]) {
    let x1 = d_hi[0];
    e.cadd_mod(&[x1], &r_hi[..123], &d_hi[1..124], dp);
    e.cinc_dirty(&[x1, r_odd], &d_hi[1..124], dp);
    e.x(r_odd);
    e.csub_mod(&[x1, r_odd], v_mid, &d_hi[1..124], dp);
    e.x(r_odd);
}

fn step_f_usum_hi_odd_125(e: &mut Emit, r_odd: u16, r_hi: &[u16], v_mid: &[u16], dp: &[u16]) {
    assert_eq!(v_mid.len(), 123);
    mul3_mod2n_dirty(e, r_hi, dp);
    e.xs(r_hi);
    e.cinc_dirty(&[], r_hi, dp);
    e.x(r_odd);
    e.cinc_dirty(&[r_odd], r_hi, dp);
    e.cadd_mod(&[r_odd], v_mid, &r_hi[1..124], dp);
    e.x(r_odd);
    e.reverse(|s| csub_asym_dirty_mc(s, &[r_odd], v_mid, r_hi, dp));
    e.cx(r_odd, r_hi[123]);
    e.cdec_dirty(&[r_odd], r_hi, dp);
}

fn eval_x_bit_sh0_125(
    e: &mut Emit,
    j: usize,
    ctrls: &[u16],
    d125: &[u16],
    r0: &[u16],
    v_hi: &[u16],
    dst: u16,
    dp: &[u16],
) {
    let d0 = d125[0];
    let d_hi = &d125[1..125];
    let r_odd = r0[0];
    let r_hi = &r0[1..125];
    match j {
        0 => {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(d0);
            e.mcx_dirty(&cc, dst, dp);
        }
        1 => {
            step_b_dt_hi_125(e, d0, d_hi, r_odd, r_hi, v_hi, dp);
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(d_hi[0]);
            e.mcx_dirty(&cc, dst, dp);
            e.reverse(|s| step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_hi, dp));
        }
        2 => {
            step_b_dt_hi_125(e, d0, d_hi, r_odd, r_hi, v_hi, dp);
            step_d_ue_hi_125(e, r_odd, r_hi, v_hi, dp);
            xor_first_one_dirty(e, ctrls, r_hi, d_hi, dst, dp);
            e.reverse(|s| step_d_ue_hi_125(s, r_odd, r_hi, v_hi, dp));
            e.reverse(|s| step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_hi, dp));
        }
        3 => {
            step_b_dt_hi_125(e, d0, d_hi, r_odd, r_hi, v_hi, dp);
            step_d_ue_hi_125(e, r_odd, r_hi, v_hi, dp);
            xor_first_one_dirty(e, ctrls, &r_hi[..123], &d_hi[1..124], dst, dp);
            e.reverse(|s| step_d_ue_hi_125(s, r_odd, r_hi, v_hi, dp));
            e.reverse(|s| step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_hi, dp));
        }
        4 => {
            step_b_dt_hi_125(e, d0, d_hi, r_odd, r_hi, v_hi, dp);
            step_e_dh_hi2_125(e, d_hi, r_odd, r_hi, v_hi, dp);
            step_d_ue_hi_125(e, r_odd, r_hi, v_hi, dp);
            xor_first_one_dirty(e, ctrls, &r_hi[1..124], &d_hi[1..124], dst, dp);
            e.reverse(|s| step_d_ue_hi_125(s, r_odd, r_hi, v_hi, dp));
            e.reverse(|s| step_e_dh_hi2_125(s, d_hi, r_odd, r_hi, v_hi, dp));
            e.reverse(|s| step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_hi, dp));
        }
        5 => {
            step_f_usum_hi_odd_125(e, r_odd, r_hi, v_hi, dp);
            xor_first_one_dirty(e, ctrls, r_hi, d_hi, dst, dp);
            e.reverse(|s| step_f_usum_hi_odd_125(s, r_odd, r_hi, v_hi, dp));
        }
        _ => unreachable!(),
    }
}

fn eval_dot_l_x_sh0_125(
    e: &mut Emit,
    en: u16,
    l6: &[u16],
    d125: &[u16],
    r0: &[u16],
    v_hi: &[u16],
    dst: u16,
    dp: &[u16],
) {
    assert_eq!(l6.len(), 6);
    let d0 = d125[0];
    let d_hi = &d125[1..125];
    let r_odd = r0[0];
    let r_hi = &r0[1..125];

    e.mcx_dirty(&[en, l6[0], d0], dst, dp);
    step_f_usum_hi_odd_125(e, r_odd, r_hi, v_hi, dp);
    xor_first_one_dirty(e, &[en, l6[5]], r_hi, d_hi, dst, dp);
    e.reverse(|s| step_f_usum_hi_odd_125(s, r_odd, r_hi, v_hi, dp));
    step_b_dt_hi_125(e, d0, d_hi, r_odd, r_hi, v_hi, dp);
    e.mcx_dirty(&[en, l6[1], d_hi[0]], dst, dp);
    step_d_ue_hi_125(e, r_odd, r_hi, v_hi, dp);
    xor_first_one_dirty(e, &[en, l6[2]], r_hi, d_hi, dst, dp);
    xor_first_one_dirty(e, &[en, l6[3]], &r_hi[..123], &d_hi[1..124], dst, dp);
    e.reverse(|s| step_d_ue_hi_125(s, r_odd, r_hi, v_hi, dp));
    e.reverse(|s| step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_hi, dp));
}

#[allow(clippy::too_many_arguments)]
fn xor_alpha1_into_l_sh0_125(
    e: &mut Emit,
    r_reg: &[u16],
    v_mid: &[u16],
    g: u16,
    d125: &[u16],
    h0: u16,
    l1: &[u16],
    m5: &[u16],
    dp_work: &[u16],
) {
    assert_eq!(l1.len(), 6);
    assert_eq!(m5.len(), 5);
    let r0 = &r_reg[0..125];

    reduce_r_sh0_odd_msb1_125(e, r_reg, v_mid, g, h0, dp_work);
    e.x(g);

    assert!(dp_work.len() >= 140);
    let m0 = m5[0];
    let m1 = m5[1];
    let m2 = m5[2];
    let m_a4 = m5[3];
    let m_a13 = m5[4];
    let m_a3 = dp_work[0];
    let m_a14 = dp_work[1];
    let m_b5 = dp_work[2];
    let m_b10 = dp_work[3];
    let m_b7 = dp_work[4];
    let m_b12 = dp_work[5];
    let dp_in = &dp_work[6..];
    let d0 = d125[0];
    let d_hi = &d125[1..125];
    let r_odd = r0[0];
    let r_hi = &r0[1..125];

    let toggle_012 = |s: &mut Emit, idx: usize, dst: u16| {
        if idx == 0 {
            s.cx(r0[0], dst);
            s.clt(&[], d125, r0, dst, dp_in);
        } else {
            for _ in 0..(idx - 1) {
                step_mod_sh0_w_125(s, d125, r0, v_mid, g, dp_in);
            }
            step_mod_sh0_keep_w_125(s, d125, r0, v_mid, g, dp_in);
            s.cx(r0[0], dst);
            s.clt(&[], d125, r0, dst, dp_in);
            s.reverse(|v| step_mod_sh0_keep_w_125(v, d125, r0, v_mid, g, dp_in));
            for _ in 0..(idx - 1) {
                s.reverse(|v| step_mod_sh0_w_125(v, d125, r0, v_mid, g, dp_in));
            }
        }
    };

    let toggle_color_a = |s: &mut Emit| {
        step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        s.cx(d_hi[0], m_a3);
        step_d_ue_hi_125(s, r_odd, r_hi, v_mid, dp_in);
        s.cx(m_a4, m_a13);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_a4, dp_in);
        s.cx(m_a4, m_a13);
        xor_first_one_dirty(s, &[], &r_hi[..123], &d_hi[1..124], m_a14, dp_in);
        s.reverse(|v| step_d_ue_hi_125(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi_125(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        step_mod_sh0_w_125(s, d125, r0, v_mid, g, dp_in);
        step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        s.cx(d_hi[0], m_a3);
        step_d_ue_hi_125(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_a4, dp_in);
        s.reverse(|v| step_d_ue_hi_125(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi_125(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        step_mod_sh0_w_125(s, d125, r0, v_mid, g, dp_in);
        step_mod_sh0_keep_w_125(s, d125, r0, v_mid, g, dp_in);
        step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        step_d_ue_hi_125(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_a13, dp_in);
        xor_first_one_dirty(s, &[], &r_hi[..123], &d_hi[1..124], m_a14, dp_in);
        s.reverse(|v| step_d_ue_hi_125(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi_125(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_mod_sh0_keep_w_125(v, d125, r0, v_mid, g, dp_in));
        s.reverse(|v| step_mod_sh0_w_125(v, d125, r0, v_mid, g, dp_in));
        s.reverse(|v| step_mod_sh0_w_125(v, d125, r0, v_mid, g, dp_in));
    };

    let toggle_color_b = |s: &mut Emit| {
        step_f_usum_hi_odd_125(s, r_odd, r_hi, v_mid, dp_in);
        s.cx(m_b7, m_b12);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_b7, dp_in);
        s.cx(m_b7, m_b12);
        s.reverse(|v| step_f_usum_hi_odd_125(v, r_odd, r_hi, v_mid, dp_in));
        step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        step_d_ue_hi_125(s, r_odd, r_hi, v_mid, dp_in);
        s.cx(m_b5, m_b10);
        xor_first_one_dirty(s, &[], &r_hi[..123], &d_hi[1..124], m_b5, dp_in);
        s.cx(m_b5, m_b10);
        s.reverse(|v| step_d_ue_hi_125(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi_125(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        step_mod_sh0_w_125(s, d125, r0, v_mid, g, dp_in);
        step_f_usum_hi_odd_125(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_b7, dp_in);
        s.reverse(|v| step_f_usum_hi_odd_125(v, r_odd, r_hi, v_mid, dp_in));
        step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        step_d_ue_hi_125(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], &r_hi[..123], &d_hi[1..124], m_b5, dp_in);
        s.reverse(|v| step_d_ue_hi_125(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi_125(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        step_mod_sh0_keep_w_125(s, d125, r0, v_mid, g, dp_in);
        step_f_usum_hi_odd_125(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_b12, dp_in);
        s.reverse(|v| step_f_usum_hi_odd_125(v, r_odd, r_hi, v_mid, dp_in));
        step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        step_d_ue_hi_125(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], &r_hi[..123], &d_hi[1..124], m_b10, dp_in);
        s.reverse(|v| step_d_ue_hi_125(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi_125(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_mod_sh0_keep_w_125(v, d125, r0, v_mid, g, dp_in));
        s.reverse(|v| step_mod_sh0_w_125(v, d125, r0, v_mid, g, dp_in));
    };

    let toggle_color_c = |s: &mut Emit| {
        step_f_usum_hi_odd_125(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_b7, dp_in);
        s.reverse(|v| step_f_usum_hi_odd_125(v, r_odd, r_hi, v_mid, dp_in));
        step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        s.cx(d_hi[0], m_a3);
        s.reverse(|v| step_b_dt_hi_125(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        step_mod_sh0_keep_w_125(s, d125, r0, v_mid, g, dp_in);
        step_f_usum_hi_odd_125(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_b7, dp_in);
        s.reverse(|v| step_f_usum_hi_odd_125(v, r_odd, r_hi, v_mid, dp_in));
        step_b_dt_hi_125(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        s.cx(d_hi[0], m_a3);
        s.reverse(|v| step_b_dt_hi_125(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_mod_sh0_keep_w_125(v, d125, r0, v_mid, g, dp_in));
    };

    let toggle_pred8 = |s: &mut Emit, dst: u16| {
        eval_x_bit_sh0_125(s, 1, &[], d125, r0, v_mid, dst, dp_in);
        step_mod_sh0_w_125(s, d125, r0, v_mid, g, dp_in);
        step_mod_sh0_keep_w_125(s, d125, r0, v_mid, g, dp_in);
        eval_x_bit_sh0_125(s, 1, &[], d125, r0, v_mid, dst, dp_in);
        s.reverse(|v| step_mod_sh0_keep_w_125(v, d125, r0, v_mid, g, dp_in));
        s.reverse(|v| step_mod_sh0_w_125(v, d125, r0, v_mid, g, dp_in));
    };

    let swap_bits = |mt: u8, b1: u8, b2: u8| -> u8 {
        let v1 = (mt >> b1) & 1;
        let v2 = (mt >> b2) & 1;
        if v1 == v2 { mt } else { mt ^ (1u8 << b1) ^ (1u8 << b2) }
    };

    let mut blk1: Vec<(i8, u8, u8, [u16; 5])> = Vec::new();
    let mut blk2: Vec<(i8, u8, u8, [u16; 5])> = Vec::new();
    for (gi, &(ke_mode, _pc, terms)) in ANF_GROUPS_A1_ONLY.iter().enumerate() {
        for &(mt, ob) in terms {
            match gi {
                0 => blk1.push((ke_mode, swap_bits(mt, 3, 4), ob, [m0, m1, m2, m_a13, m_b5])),
                1 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a14, m_b5])),
                2 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a4, m_b5])),
                3 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a4, m_b10])),
                4 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a4, m_b7])),
                5 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a4, m_b12])),
                6 => blk1.push((ke_mode, swap_bits(mt, 3, 4), ob, [m0, m1, m2, m_a13, m_b7])),
                7 => blk1.push((ke_mode, swap_bits(mt, 2, 3), ob, [m0, m1, m2, m_a3, m_b12])),
                8 => blk2.push((ke_mode, swap_bits(mt, 3, 4), ob, [m0, m1, m2, m_b7, m_a4])),
                9 => blk2.push((ke_mode, swap_bits(mt, 2, 3), ob, [m0, m1, m2, m_a3, m_a4])),
                10 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a4, m_b5])),
                _ => unreachable!(),
            }
        }
    }

    let emit_active = |s: &mut Emit, cur: usize, items: &[(i8, u8, u8, [u16; 5])]| {
        let mut t_neg = Vec::new();
        let mut t_ke0 = Vec::new();
        let mut t_ke1 = Vec::new();
        for &(ke, mt, ob, ws) in items {
            if (cur & (!(mt as usize))) == 0 {
                match ke {
                    -1 => t_neg.push((mt, ob, ws)),
                    0 => t_ke0.push((mt, ob, ws)),
                    1 => t_ke1.push((mt, ob, ws)),
                    _ => unreachable!(),
                }
            }
        }
        let mut cc = Vec::with_capacity(6);
        for (mt, ob, ws) in t_neg {
            cc.clear();
            for i in 0..5 { if (mt >> i) & 1 != 0 { cc.push(ws[i]); } }
            s.mcx_dirty(&cc, l1[ob as usize], dp_in);
        }
        if !t_ke0.is_empty() || !t_ke1.is_empty() {
            s.ccx(r0[0], v_mid[0], r0[1]);
            for (mt, ob, ws) in t_ke0 {
                cc.clear();
                cc.push(r0[1]);
                for i in 0..5 { if (mt >> i) & 1 != 0 { cc.push(ws[i]); } }
                s.mcx_dirty(&cc, l1[ob as usize], dp_in);
            }
            if !t_ke1.is_empty() {
                s.x(r0[1]);
                for (mt, ob, ws) in t_ke1 {
                    cc.clear();
                    cc.push(r0[1]);
                    for i in 0..5 { if (mt >> i) & 1 != 0 { cc.push(ws[i]); } }
                    s.mcx_dirty(&cc, l1[ob as usize], dp_in);
                }
                s.x(r0[1]);
            }
            s.ccx(r0[0], v_mid[0], r0[1]);
        }
    };

    {
        let mut cur: usize = 0;
        for step in 0..32usize {
            let g_code = step ^ (step >> 1);
            let diff = cur ^ g_code;
            if diff != 0 {
                match diff.trailing_zeros() as usize {
                    0 => toggle_012(e, 0, m0),
                    1 => toggle_012(e, 1, m1),
                    2 => toggle_012(e, 2, m2),
                    3 => toggle_color_a(e),
                    4 => toggle_color_b(e),
                    _ => unreachable!(),
                }
                cur = g_code;
            }
            emit_active(e, cur, &blk1);
        }
        if cur != 0 {
            match cur.trailing_zeros() as usize {
                0 => toggle_012(e, 0, m0),
                1 => toggle_012(e, 1, m1),
                2 => toggle_012(e, 2, m2),
                3 => toggle_color_a(e),
                4 => toggle_color_b(e),
                _ => unreachable!(),
            }
        }
    }

    {
        let mut cur: usize = 0;
        for step in 0..32usize {
            let g_code = step ^ (step >> 1);
            let diff = cur ^ g_code;
            if diff != 0 {
                match diff.trailing_zeros() as usize {
                    0 => toggle_012(e, 0, m0),
                    1 => toggle_012(e, 1, m1),
                    2 => toggle_012(e, 2, m2),
                    3 => toggle_color_c(e),
                    4 => toggle_pred8(e, m_a4),
                    _ => unreachable!(),
                }
                cur = g_code;
            }
            emit_active(e, cur, &blk2);
        }
        if cur != 0 {
            match cur.trailing_zeros() as usize {
                0 => toggle_012(e, 0, m0),
                1 => toggle_012(e, 1, m1),
                2 => toggle_012(e, 2, m2),
                3 => toggle_color_c(e),
                4 => toggle_pred8(e, m_a4),
                _ => unreachable!(),
            }
        }
    }

    e.x(g);
    e.reverse(|s| reduce_r_sh0_odd_msb1_125(s, r_reg, v_mid, g, h0, dp_work));
}

#[allow(clippy::too_many_arguments)]
fn recover_r2_odd_b0_branch_125(
    e: &mut Emit,
    r_reg: &[u16],
    t_big: &[u16],
    t_vec: &[u16],
    t_out_mid: &[u16],
    dpool: &[u16],
    g_en: u16,
    dst: u16,
    t1_is_one: bool,
) {
    let v_mid = &t_big[1..124];
    let h0 = t_big[0];
    let h1 = t_big[124];
    let d_lo = &dpool[0..124];
    let dp_add = &dpool[124..234]; // 110 wires, disjoint from loan = 234, dummy = 235
    let loan = dpool[234];
    let dummy = dpool[235];
    let mut m_virt = Vec::with_capacity(125);
    m_virt.push(dummy);
    m_virt.extend_from_slice(v_mid);
    m_virt.push(g_en);
    let mut d125 = Vec::with_capacity(125);
    d125.extend_from_slice(d_lo);
    d125.push(h1);
    let mut dp_ctz = Vec::with_capacity(dp_add.len() + t_out_mid.len());
    dp_ctz.extend_from_slice(dp_add);
    dp_ctz.extend_from_slice(t_out_mid);

    e.cx(g_en, h0);
    e.cx(g_en, h1);

    let toggle_c_wrap = |s: &mut Emit, out_w: u16| {
        reduce_r_sh0_odd_msb1_125(s, r_reg, v_mid, g_en, h0, dp_add);
        s.add_mod(&r_reg[..125], &d125);
        s.clt(&[], &d125, &r_reg[..125], out_w, dp_add);
        s.cge(&[d125[124], d125[0]], &d125[1..124], v_mid, out_w, dp_add);
        s.x(d125[0]);
        s.clt(&[d125[124], d125[0]], v_mid, &d125[1..124], out_w, dp_add);
        s.x(d125[0]);
        s.sub_mod(&r_reg[..125], &d125);
        s.reverse(|v| reduce_r_sh0_odd_msb1_125(v, r_reg, v_mid, g_en, h0, dp_add));
    };
    let xor_ctz = |s: &mut Emit, cw_opt: Option<u16>, out_w: u16| {
        reduce_r_sh0_odd_msb1_125(s, r_reg, v_mid, g_en, h0, dp_add);
        match cw_opt {
            None => {
                xor_first_one_dirty(s, &[g_en], &r_reg[..125], &d125, out_w, &dp_ctz);
            }
            Some(cw) => {
                s.x(cw);
                xor_first_one_dirty(s, &[g_en, cw], &r_reg[..125], &d125, out_w, &dp_ctz);
                s.x(cw);
                s.x(r_reg[0]);
                for i in 1..124 { s.cx(t_big[i], r_reg[i]); }
                s.x(r_reg[124]);
                xor_first_one_dirty(s, &[g_en, cw], &r_reg[..125], &d125, out_w, &dp_ctz);
                s.x(r_reg[124]);
                for i in 1..124 { s.cx(t_big[i], r_reg[i]); }
                s.x(r_reg[0]);
            }
        }
        s.reverse(|v| reduce_r_sh0_odd_msb1_125(v, r_reg, v_mid, g_en, h0, dp_add));
    };

    add_mod_full_sh0_n125_mt(e, r_reg, &m_virt, t_vec, t1_is_one, d_lo, h0, h1, dp_add);
    xor_ctz(e, None, dst);
    xor_ctz(e, Some(loan), dst);
    e.reverse(|s| add_mod_full_sh0_n125_mt(s, r_reg, &m_virt, t_vec, t1_is_one, d_lo, h0, h1, dp_add));
    toggle_c_wrap(e, loan);
    add_mod_full_sh0_n125_mt(e, r_reg, &m_virt, t_vec, t1_is_one, d_lo, h0, h1, dp_add);
    xor_ctz(e, Some(loan), dst);
    e.reverse(|s| add_mod_full_sh0_n125_mt(s, r_reg, &m_virt, t_vec, t1_is_one, d_lo, h0, h1, dp_add));
    xor_ctz(e, Some(loan), dst);
    toggle_c_wrap(e, loan);
    xor_ctz(e, Some(loan), dst);
    xor_ctz(e, None, dst);

    e.cx(g_en, h1);
    e.cx(g_en, h0);
}

/// 2-sector Regime 1 (`t_big[124] == 0`, `n = 124, n_r = 131, extra = 7, sh_max = 25`) Phase A + Phase B.
#[allow(clippy::too_many_arguments)]
fn emit_t_final_r1_phase_ab_2sec_620(
    e: &mut Emit,
    r_reg: &[u16],
    t_big_full: &[u16],
    t_out_full: &[u16],
    dpool: &[u16],
    b_t0: u16,
    scap_override: Option<usize>,
) {
    let n = 124usize;
    let n_r = r_reg.len();
    assert_eq!(n_r, 131);
    assert_eq!(t_big_full.len(), 125);
    assert_eq!(t_out_full.len(), 125);
    assert!(matches!(dpool.len(), 237 | 238));
    let t_big = &t_big_full[..124];
    let t_out = &t_out_full[..124];
    let b_r1 = t_big_full[124];
    let g = t_out_full[124];
    let r_lo = &r_reg[..n];
    let r_hi = &r_reg[n..];
    let a = dpool[235];
    let dp234 = &dpool[..234];
    let slots = [b_t0, 63226];
    let extra = 7usize;
    let sh_max = 25usize; // n - (sh_max + 1) = 98!

    {
        let qw = sh_max + 1 + extra; // 33
        let bl_lo = n - (sh_max + 1); // 98
        let q = &t_out[..qw];
        e.x(b_r1);
        e.nonzero_test(&[b_r1], &t_big[bl_lo..], g, dpool);
        e.divmod_inplace_any_d(&[g], r_reg, t_big, q, t_out[bl_lo], Some(t_out[qw]), dpool);
        e.nonzero_test(&[b_r1], &t_big[bl_lo..], g, dpool);
        for sh in 0..=sh_max {
            let j = n - sh;
            let gate = |s: &mut Emit| {
                s.xs(&t_big[j..]);
                let mut cc = Vec::with_capacity(1 + n - (j - 1));
                cc.push(b_r1);
                cc.extend_from_slice(&t_big[j - 1..]);
                s.mcx_dirty(&cc, g, dpool);
                s.xs(&t_big[j..]);
            };
            gate(e);
            for i in 0..sh { e.cswap(&[g], q[i], t_out[j + i], dpool); }
            for x in 0..extra {
                if sh + 1 + x < qw { e.cswap(&[g], q[sh + 1 + x], r_hi[x], dpool); }
            }
            if sh != 11 { e.cswap(&[g], q[sh], t_out[11], dpool); }
            gate(e);
        }
        e.x(b_r1);
    }

    let shift_out = |s: &mut Emit| {
        for i in 1..n - 1 {
            s.cx(t_big[i], t_big[i + 1]);
            s.cx(t_big[i + 1], t_big[i]);
            s.cx(t_big[i], t_big[i + 1]);
        }
        s.cx(t_big[n - 1], a);
        s.cx(a, t_big[n - 1]);
        s.cx(t_big[n - 1], a);
    };
    let mut l_2n1: Vec<i32> = Vec::with_capacity(n);
    l_2n1.push(t_big[0] as i32);
    for i in 2..n { l_2n1.push(t_big[i] as i32); }
    l_2n1.push(a as i32);
    let mut r_vec: Vec<i32> = r_lo.iter().map(|&q| q as i32).collect();
    r_vec.push(b_r1 as i32);
    let loan_vec: Vec<i32> = dp234.iter().map(|&q| q as i32).collect();
    let rel_cfg_fwd = relay::Relay2n1Cfg {
        n,
        l: l_2n1,
        r: r_vec,
        loan: loan_vec,
        sign: Some(t_big[1] as i32),
        back: false,
        all_gcd: false,
        no_prelude: false,
    };
    let r_rows = e.capture(|s| {
        s.reverse(shift_out);
        relay::set_relay_s_cap_override(scap_override);
        let _r_res = relay::emit_2n1_canonical(&rel_cfg_fwd, &[g as i32], |kind, x, y, t| match kind {
            0 => s.x(t),
            1 => s.cx(y, t),
            _ => s.ccx(x, y, t),
        })
        .expect("emit_t_final_r1_2sec_620: relay_2n1_canonical fwd 124 1c");
        relay::set_relay_s_cap_override(None);
        let _ = _r_res;
    });

    let mut l_u16 = t_big.to_vec(); l_u16.push(a);
    let mut r_u16 = r_lo.to_vec(); r_u16.push(b_r1);
    let u_lsb: Vec<u16> = (1..=n).rev().map(|j| l_u16[j]).collect();
    let w_lsb: Vec<u16> = (1..=n).rev().map(|j| r_u16[j]).collect();
    let w_rows = e.capture(|u| {
        let apply_sign = |s: &mut Emit, sg: u16| {
            s.xs(&w_lsb);
            s.cadd_mod(&[sg], &w_lsb, &u_lsb, dp234);
            s.xs(&w_lsb);
            for &q in &u_lsb { s.cx(sg, q); }
        };
        let toggle_sign_from_usigned = |s: &mut Emit, sg: u16| {
            let high = u_lsb[n - 1];
            s.cx(high, sg);
            s.x(high);
            s.clt(&[high], &w_lsb[1..n], &u_lsb[..n - 1], sg, dp234);
            s.x(high);
        };
        let en_even = t_big[0];
        let park_q_hi = |s: &mut Emit| {
            for sh in 1..=sh_max {
                let j = n - sh;
                let toggle_en_sh = |t: &mut Emit| {
                    t.xs(&w_lsb[j..n]);
                    t.mcx_dirty(&w_lsb[j - 1..n], en_even, dp234);
                    t.xs(&w_lsb[j..n]);
                };
                toggle_en_sh(s);
                for i in j..n { s.cswap(&[en_even], t_out[i], u_lsb[i], dp234); }
                toggle_en_sh(s);
            }
        };
        u.cx(t_big[1], r_reg[0]);
        u.cx(r_reg[0], t_big[1]);
        apply_sign(u, r_reg[0]);
        toggle_sign_from_usigned(u, r_reg[0]);
        u.cswap(&[], t_out[11], r_reg[0], dp234);
        u.x(en_even);
        park_q_hi(u);
        scaled_poly(u, t_out, &w_lsb, &u_lsb, en_even, dp234);
        park_q_hi(u);
        u.x(en_even);
        u.hmr(t_out[0], b_t0);
        u.cswap(&[], r_reg[0], t_out[0], dp234);
        toggle_sign_from_usigned(u, r_reg[0]);
        u.reverse(|sub| apply_sign(sub, r_reg[0]));
        u.cx(r_reg[0], t_big[1]);
        u.cx(t_big[1], r_reg[0]);
    });
    let s5a_rows = e.capture(|u| {
        emit_s5a_fold(u, n, r_reg, r_lo, r_hi, t_big, t_out, a, b_r1, dp234, 0);
    });
    for ja in 0..2usize {
        if ja == 1 { e.x(a); }
        let flag = |s: &mut Emit| {
            s.x(a); s.x(b_r1);
            s.ccx(a, b_r1, g);
            s.x(b_r1); s.x(a);
        };
        flag(e);
        e.x(g);
        for &r in &r_rows { e.push(r); }
        e.x(g);
        sector_body(e, a, b_r1, g, ja, &w_rows, Some(slots[ja]));
        e.x(g);
        for &r in r_rows.iter().rev() { e.push(r); }
        e.x(g);
        sector_body(e, a, b_r1, g, ja, &s5a_rows, Some(slots[ja]));
        flag(e);
        if ja == 1 { e.x(a); }
    }
}

/// Zero-helper (`H = 0`) `Q = 620` `t_final` recovery for `Asym-(125, 131)` (`max_q <= 619`).
#[allow(clippy::too_many_arguments)]
pub fn emit_t_final_asym125_0h_ex(
    e: &mut Emit,
    r_reg: &[u16],
    t_big: &[u16],
    t_out: &[u16],
    dpool: &[u16],
    b_t0: u16,
    b_cwrap: u16,
    poison_r1: bool,
    poison_r2: bool,
) {
    emit_t_final_asym125_0h_core(e, r_reg, t_big, t_out, dpool, b_t0, b_cwrap, poison_r1, poison_r2, &mut |_, _| {});
}

#[allow(clippy::too_many_arguments)]
fn emit_t_final_asym125_0h_core(
    e: &mut Emit,
    r_reg: &[u16],
    t_big: &[u16],
    t_out: &[u16],
    dpool: &[u16],
    b_t0: u16,
    b_cwrap: u16,
    poison_r1: bool,
    poison_r2: bool,
    mark: &mut dyn FnMut(&'static str, &Emit),
) {
    assert_eq!(r_reg.len(), 131);
    assert_eq!(t_big.len(), 125);
    assert_eq!(t_out.len(), 125);
    assert!(matches!(dpool.len(), 237 | 238));

    let g = t_out[124];
    let a = dpool[235];
    let b = dpool[236];
    let dp234 = &dpool[..234];
    let r_lo = &r_reg[..125];
    let r_hi = &r_reg[125..131];

    // STEP 2a: Regime 1 (`t_big[124] == 0`, `n = 124, extra = 7, sh_max = 25`) Phase A + Phase B (2 sectors)
    emit_t_final_r1_phase_ab_2sec_620(e, r_reg, t_big, t_out, dpool, b_t0, Q620_TFINAL_RELAY_SCAP);
    mark("2A_R1_PhaseAB", e);

    // STEP 1: Regime 2 (`t_big[124] == 1`, `n = 125, extra = 6, sh === 0`) Phase A + Phase B
    {
        reduce_r_sh0(e, 125, r_reg, t_big, t_big[124], t_out[11], dpool);
        e.cswap(&[t_big[124]], t_out[11], r_reg[125], dpool);
        for i in 125..130usize {
            e.cswap(&[t_big[124]], r_reg[i], r_reg[i + 1], dpool);
        }
    }
    mark("1A_R2_PhaseA", e);
    {
        let n = 125usize;
        let shift_out = |s: &mut Emit| {
            for i in 1..n - 1 {
                s.cx(t_big[i], t_big[i + 1]);
                s.cx(t_big[i + 1], t_big[i]);
                s.cx(t_big[i], t_big[i + 1]);
            }
            s.cx(t_big[n - 1], a);
            s.cx(a, t_big[n - 1]);
            s.cx(t_big[n - 1], a);
        };
        let mut l_2n1: Vec<i32> = Vec::with_capacity(n);
        l_2n1.push(t_big[0] as i32);
        for i in 2..n { l_2n1.push(t_big[i] as i32); }
        l_2n1.push(a as i32);
        let mut r_vec: Vec<i32> = r_lo.iter().map(|&q| q as i32).collect();
        r_vec.push(b as i32);
        let loan_vec: Vec<i32> = dp234.iter().map(|&q| q as i32).collect();
        let rel_cfg_fwd = relay::Relay2n1Cfg {
            n,
            l: l_2n1,
            r: r_vec,
            loan: loan_vec,
            sign: Some(t_big[1] as i32),
            back: false,
            all_gcd: false,
            no_prelude: false,
        };
        let r_rows = e.capture(|s| {
            s.reverse(shift_out);
            relay::set_relay_s_cap_override(Q620_TFINAL_RELAY_SCAP);
            let _r_res = relay::emit_2n1_canonical(&rel_cfg_fwd, &[g as i32], |kind, x, y, t| match kind {
                0 => s.x(t),
                1 => s.cx(y, t),
                _ => s.ccx(x, y, t),
            })
            .expect("emit_t_final_0h_620: relay_2n1_canonical fwd 125 1c");
            relay::set_relay_s_cap_override(None);
            let _ = _r_res;
        });

        let mut l_u16 = t_big.to_vec(); l_u16.push(a);
        let mut r_u16 = r_lo.to_vec(); r_u16.push(b);
        let u_lsb: Vec<u16> = (1..=n).rev().map(|j| l_u16[j]).collect();
        let w_lsb: Vec<u16> = (1..=n).rev().map(|j| r_u16[j]).collect();
        assert_eq!(w_lsb[124], r_reg[1]);
        let mut x_125: Vec<u16> = t_out[..124].to_vec();
        x_125.push(r_reg[1]);

        let w_rows = e.capture(|u| {
            let apply_sign = |s: &mut Emit, sg: u16| {
                s.xs(&w_lsb);
                s.cadd_mod(&[sg], &w_lsb, &u_lsb, dp234);
                s.xs(&w_lsb);
                for &q in &u_lsb { s.cx(sg, q); }
            };
            let toggle_sign_from_usigned = |s: &mut Emit, sg: u16| {
                let high = u_lsb[n - 1];
                s.cx(high, sg);
                s.x(high);
                s.clt(&[high], &w_lsb[1..n], &u_lsb[..n - 1], sg, dp234);
                s.x(high);
            };
            let en_even = t_big[0];
            u.cx(t_big[1], r_reg[0]);
            u.cx(r_reg[0], t_big[1]);
            apply_sign(u, r_reg[0]);
            toggle_sign_from_usigned(u, r_reg[0]);
            u.cswap(&[], t_out[11], r_reg[0], dp234);
            u.x(r_reg[1]);
            u.x(en_even);
            scaled_poly_const_w_msb_125(u, &x_125, &w_lsb[..124], &u_lsb, en_even, dp234);
            u.x(en_even);
            u.hmr(t_out[0], 0);
            u.cswap(&[], t_out[1], t_out[0], dp234);
            u.hmr(t_out[0], 1);
            u.cswap(&[], r_reg[1], t_out[1], dp234);
            u.x(r_reg[1]);
            u.cswap(&[], r_reg[0], t_out[0], dp234);
            toggle_sign_from_usigned(u, r_reg[0]);
            u.reverse(|sub| apply_sign(sub, r_reg[0]));
            u.cx(r_reg[0], t_big[1]);
            u.cx(t_big[1], r_reg[0]);
        });
        let s5a_rows = e.capture(|u| {
            emit_s5a_fold(u, n, r_reg, r_lo, r_hi, t_big, t_out, a, b, dp234, 0);
        });
        for j in 0..4usize {
            let label = |s: &mut Emit| { if j & 1 != 0 { s.x(a); } if j & 2 != 0 { s.x(b); } };
            let flag = |s: &mut Emit| {
                s.x(a); s.x(b);
                s.mcx_dirty(&[a, b, t_big[124]], g, dp234);
                s.x(a); s.x(b);
            };
            let hmr_slots = [
                ASYM125_TFINAL_0H_R2_T0_BASE + j as u16,
                ASYM125_TFINAL_0H_R2_T1_BASE + j as u16,
            ];
            label(e);
            flag(e);
            e.x(g);
            for &r in &r_rows { e.push(r); }
            e.x(g);
            sector_body_multi_hmr(e, a, b, g, &w_rows, &hmr_slots);
            e.x(g);
            for &r in r_rows.iter().rev() { e.push(r); }
            e.x(g);
            sector_body_multi_hmr(e, a, b, g, &s5a_rows, &hmr_slots);
            flag(e);
            label(e);
        }
    }
    mark("1B_R2_PhaseB", e);

    // STEP 2b: Regime 1 (`t_big[124] == 0`) Phase C in 2 sectors
    {
        let slots = [b_t0, 63226];
        let rows_all = e.capture(|u| {
            final_pair_part2(u, r_reg, &t_big[..124], &t_out[..124], [a, t_big[124]], &dpool[..235], b_t0, b_cwrap, poison_r1);
        });
        for ja in 0..2usize {
            if ja == 1 { e.x(a); }
            let flag = |s: &mut Emit| {
                s.x(a); s.x(t_big[124]);
                s.ccx(a, t_big[124], g);
                s.x(t_big[124]); s.x(a);
            };
            flag(e);
            sector_body(e, a, t_big[124], g, ja, &rows_all, Some(slots[ja]));
            flag(e);
            if ja == 1 { e.x(a); }
        }
        for slot in slots { e.bstore0(slot); }
    }
    mark("2B_R1_PhaseC", e);

    // STEP 3: Regime 2 (`t_big[124] == 1`) Phase C
    let mut t_vec = Vec::with_capacity(125);
    t_vec.push(t_out[0]);
    t_vec.push(t_out[0]);
    t_vec.extend_from_slice(&t_out[2..124]);
    t_vec.push(t_out[1]); // parked T_final[124]

    // 3A.3: `V` odd `b_1` -> `t_out[0]`
    {
        let v_mid = &t_big[1..124];
        let d_lo = &dpool[0..124];
        let dp_add = &dpool[124..224]; // 100 wires
        let m5 = &dpool[224..229];
        let l1 = &dpool[229..235];
        let dummy = b;
        let mut m_virt = Vec::with_capacity(125);
        m_virt.push(dummy);
        m_virt.extend_from_slice(v_mid);
        m_virt.push(g);
        let mut d125 = Vec::with_capacity(125);
        d125.extend_from_slice(d_lo);
        d125.push(t_big[124]);
        let mut dp_work = Vec::with_capacity(dp_add.len() + 122);
        dp_work.extend_from_slice(dp_add);
        dp_work.extend_from_slice(&t_out[2..124]);

        let eval_dot_full = |s: &mut Emit| {
            reduce_r_sh0_odd_msb1_125(s, r_reg, v_mid, g, t_big[0], &dp_work);
            eval_dot_l_x_sh0_125(s, g, l1, &d125, &r_reg[0..125], v_mid, t_out[0], &dp_work);
            s.reverse(|v| reduce_r_sh0_odd_msb1_125(v, r_reg, v_mid, g, t_big[0], &dp_work));
        };

        e.ccx(t_big[124], t_big[0], g);
        e.cx(g, t_big[0]);
        e.cx(g, t_big[124]);

        e.reverse(|s| add_mod_full_sh0_n125_mt(s, r_reg, &m_virt, &t_vec, false, d_lo, t_big[0], t_big[124], dp_add));
        eval_dot_full(e);
        add_mod_full_sh0_n125_mt(e, r_reg, &m_virt, &t_vec, false, d_lo, t_big[0], t_big[124], dp_add);
        eval_dot_full(e);
        xor_alpha1_into_l_sh0_125(e, r_reg, v_mid, g, &d125, t_big[0], l1, m5, &dp_work);
        e.reverse(|s| add_mod_full_sh0_n125_mt(s, r_reg, &m_virt, &t_vec, false, d_lo, t_big[0], t_big[124], dp_add));
        eval_dot_full(e);
        add_mod_full_sh0_n125_mt(e, r_reg, &m_virt, &t_vec, false, d_lo, t_big[0], t_big[124], dp_add);
        eval_dot_full(e);
        xor_alpha1_into_l_sh0_125(e, r_reg, v_mid, g, &d125, t_big[0], l1, m5, &dp_work);

        e.cx(g, t_big[124]);
        e.cx(g, t_big[0]);
        e.ccx(t_big[124], t_big[0], g);
    }
    mark("3A3_R2_odd_b1", e);

    // 3A.2: `2 || V` => `b_1` -> `t_out[0]`
    {
        let d_lo = &dpool[0..123];
        let dp_add = &dpool[123..234]; // 111 wires
        let loan = dpool[234];
        let h0 = t_big[0];
        let h1 = t_big[124];
        let mut v_half_virt = Vec::with_capacity(124);
        v_half_virt.extend_from_slice(&t_big[1..124]);
        v_half_virt.push(t_out[124]);
        let mut d124 = Vec::with_capacity(124);
        d124.extend_from_slice(d_lo);
        d124.push(h1);
        let mut dp_ctz = Vec::with_capacity(dp_add.len() + 122);
        dp_ctz.extend_from_slice(dp_add);
        dp_ctz.extend_from_slice(&t_out[2..124]);

        let toggle_c_wrap_2divv = |s: &mut Emit, dst: u16| {
            reduce_r_sh0(s, 124, r_reg, &v_half_virt, t_out[124], h0, dp_add);
            double_mod_odd_inplace(s, &r_reg[..124], &v_half_virt, dp_add);
            s.add_mod(&r_reg[..124], &d124);
            s.clt(&[], &d124, &r_reg[..124], dst, dp_add);
            s.cge(&[], &d124, &v_half_virt, dst, dp_add);
            s.sub_mod(&r_reg[..124], &d124);
            s.reverse(|v| double_mod_odd_inplace(v, &r_reg[..124], &v_half_virt, dp_add));
            s.reverse(|v| reduce_r_sh0(v, 124, r_reg, &v_half_virt, t_out[124], h0, dp_add));
        };
        let xor_ctz_2divv = |s: &mut Emit, cw_opt: Option<u16>, dst: u16| {
            reduce_r_sh0(s, 124, r_reg, &v_half_virt, t_out[124], h0, dp_add);
            double_mod_odd_inplace(s, &r_reg[..124], &v_half_virt, dp_add);
            match cw_opt {
                None => {
                    xor_first_one_dirty(s, &[t_out[124]], &r_reg[..124], &d124, dst, &dp_ctz);
                }
                Some(cw) => {
                    s.x(cw);
                    xor_first_one_dirty(s, &[t_out[124], cw], &r_reg[..124], &d124, dst, &dp_ctz);
                    s.x(cw);
                    for i in 0..124 { s.cx(v_half_virt[i], r_reg[i]); }
                    xor_first_one_dirty(s, &[t_out[124], cw], &r_reg[..124], &d124, dst, &dp_ctz);
                    for i in 0..124 { s.cx(v_half_virt[i], r_reg[i]); }
                }
            }
            s.reverse(|v| double_mod_odd_inplace(v, &r_reg[..124], &v_half_virt, dp_add));
            s.reverse(|v| reduce_r_sh0(v, 124, r_reg, &v_half_virt, t_out[124], h0, dp_add));
        };

        e.x(t_big[0]);
        e.mcx_dirty(&[t_big[124], t_big[0], t_big[1]], t_out[124], dp234);
        e.x(t_big[0]);
        e.cx(t_out[124], t_big[124]);

        add_mod_full_sh0_2divv_125(e, r_reg, &v_half_virt, &t_vec, d_lo, h0, h1, dp_add);
        xor_ctz_2divv(e, None, t_out[0]);
        xor_ctz_2divv(e, Some(loan), t_out[0]);
        e.reverse(|s| add_mod_full_sh0_2divv_125(s, r_reg, &v_half_virt, &t_vec, d_lo, h0, h1, dp_add));
        toggle_c_wrap_2divv(e, loan);
        add_mod_full_sh0_2divv_125(e, r_reg, &v_half_virt, &t_vec, d_lo, h0, h1, dp_add);
        xor_ctz_2divv(e, Some(loan), t_out[0]);
        e.reverse(|s| add_mod_full_sh0_2divv_125(s, r_reg, &v_half_virt, &t_vec, d_lo, h0, h1, dp_add));
        xor_ctz_2divv(e, Some(loan), t_out[0]);
        toggle_c_wrap_2divv(e, loan);
        xor_ctz_2divv(e, Some(loan), t_out[0]);
        xor_ctz_2divv(e, None, t_out[0]);

        e.cx(t_out[124], t_big[124]);
        e.x(t_big[0]);
        e.mcx_dirty(&[t_big[124], t_big[0], t_big[1]], t_out[124], dp234);
        e.x(t_big[0]);
    }
    mark("3A2_R2_2divV", e);

    // 3A.1: `4 | V` => `b_1 = 1 ^ r_reg[1]` -> `t_out[0]`
    {
        e.x(t_big[0]);
        e.x(t_big[1]);
        e.x(r_reg[1]);
        e.mcx_dirty(&[t_big[124], t_big[0], t_big[1], r_reg[1]], t_out[0], dpool);
        e.x(r_reg[1]);
        e.x(t_big[1]);
        e.x(t_big[0]);
    }

    // 3B.2: `V` odd `b_0` -> `t_out[124]`
    e.cswap(&[], t_out[0], t_out[124], dpool);
    e.cswap(&[t_big[124], t_big[0]], t_out[0], t_out[124], dpool);
    recover_r2_odd_b0_branch_125(e, r_reg, t_big, &t_vec, &t_out[2..124], dpool, t_out[0], t_out[124], true);
    mark("3B2_R2_odd_b0_A", e);
    e.ccx(t_big[124], t_big[0], t_out[0]);
    recover_r2_odd_b0_branch_125(e, r_reg, t_big, &t_vec, &t_out[2..124], dpool, t_out[0], t_out[124], false);
    e.ccx(t_big[124], t_big[0], t_out[0]);
    e.cswap(&[t_big[124], t_big[0]], t_out[0], t_out[124], dpool);
    e.cswap(&[], t_out[0], t_out[124], dpool);
    mark("3B2_R2_odd_b0_B", e);

    // 3B.1: `V` even => `b_0 === 1` -> `t_out[124]`
    {
        e.x(t_big[0]);
        e.ccx(t_big[124], t_big[0], t_out[124]);
        e.x(t_big[0]);
    }

    // 3C: Permute Regime 2 `(b_1, T_final[124], b_0)` -> `(b_0, b_1, T_final[124])` and repay `63240..=63247`
    e.cswap(&[t_big[124]], t_out[0], t_out[1], dpool);
    e.cswap(&[t_big[124]], t_out[0], t_out[124], dpool);

    for j in 0..4usize {
        let label = |s: &mut Emit| { if j & 1 != 0 { s.x(a); } if j & 2 != 0 { s.x(b); } };
        label(e);
        e.x(a); e.x(b);
        if !poison_r2 {
            emit_zc_mc_dirty(e, &[a, b, t_big[124], t_out[0]], ASYM125_TFINAL_0H_R2_T0_BASE + j as u16, dpool[0], &dpool[1..235]);
            emit_zc_mc_dirty(e, &[a, b, t_big[124], t_out[1]], ASYM125_TFINAL_0H_R2_T1_BASE + j as u16, dpool[0], &dpool[1..235]);
        }
        e.x(b); e.x(a);
        label(e);
    }
    for j in 0..4usize {
        e.bstore0(ASYM125_TFINAL_0H_R2_T0_BASE + j as u16);
        e.bstore0(ASYM125_TFINAL_0H_R2_T1_BASE + j as u16);
    }
    mark("3C_R2_PermRepay", e);
}

/// Exact `Q = 620` (`max_q <= 619`) `Asym-(125, 131)` level params (`0..=5` helpers):
/// `r = 0..256`, `p = 256..494` (`238` wires, `e_walk = 18`), `v = 494..619` (`125` wires), `sig = 619`, `width = 620`.
/// `5h -> k <= 119` body, `4h -> k = 120`, `3h -> k = 121`, `2h -> k = 122`, `1h -> k = 123`, `0h -> k = 124`.
pub fn asym125_level_params_620(n_helpers: usize) -> WalkParams {
    assert!(n_helpers <= 5, "asym125_620 ladder has 0..=5 helpers, got {n_helpers}");
    let mut p = asym127_level_params_621(0);
    p.p_lanes = (256u16..494u16).collect();
    p.v_lanes = (494u16..619u16).collect();
    p.sig_lane = 619;
    p.h_lanes = [NONE; 5];
    for i in 0..n_helpers {
        let w = p.v_lanes.pop().unwrap();
        p.h_lanes[i] = w;
    }
    p.v_lim = p.v_lanes.len();
    p.r_lim = 256 - p.v_lim;
    p.bit_base = if n_helpers == 5 { 62557 } else { 62552 };
    p.width = 620;
    p.assert_disjoint();
    p
}

pub fn emit_w1_asym125_walk_620(e: &mut Emit, cfg: WalkConfig) {
    let p_body = asym125_level_params_620(5);
    let p_4h = asym125_level_params_620(4);
    let p_3h = asym125_level_params_620(3);
    let p_2h = asym125_level_params_620(2);
    let p_1h = asym125_level_params_620(1);
    let p_0h = asym125_level_params_620(0);
    emit_w1_level_0(e, &p_body);
    for k in 1..p_body.v_lim {
        route_body(e, &p_body, k, cfg, false);
    }
    emit_w1_level_4h(
        e, &p_4h, 120,
        cfg.d_cap_c_for(&p_body, 120), cfg.ctz_for(&p_body, 120),
        [63172, 63173, 63174, 63175],
    );
    emit_w1_level_3h(
        e, &p_3h, 121,
        cfg.d_cap_c_for(&p_body, 121), cfg.ctz_for(&p_body, 121),
        SYM128_K125_BITS_624, 63179,
    );
    emit_w1_k127_2h(e, &p_2h, cfg.d_cap_c_for(&p_body, 122), cfg.ctz_for(&p_body, 122));
    emit_w1_k127_2h(e, &p_1h, cfg.d_cap_c_for(&p_body, 123), cfg.ctz_for(&p_body, 123));
    emit_w1_k124_0h(e, &p_0h, cfg.d_cap_c_for(&p_body, 124), cfg.ctz_for(&p_body, 124));
    let t_fin = p_0h.t_reg(125);
    for j in 0..125usize {
        e.hmr(t_fin[j], 62552 + j as u16);
    }
}

pub fn emit_w2_asym125_walk_body_620_no_tfin_repay_ex(e: &mut Emit, cfg: WalkConfig, poison_k124: bool) {
    let p_body = asym125_level_params_620(5);
    let p_4h = asym125_level_params_620(4);
    let p_3h = asym125_level_params_620(3);
    let p_2h = asym125_level_params_620(2);
    let p_1h = asym125_level_params_620(1);
    let p_0h = asym125_level_params_620(0);
    emit_w2_k124_0h_ex(e, &p_0h, cfg.d_cap_c_for(&p_body, 124), cfg.ctz_for(&p_body, 124), poison_k124);
    emit_w2_k127_2h(e, &p_1h, cfg.d_cap_c_for(&p_body, 123), cfg.ctz_for(&p_body, 123));
    emit_w2_k127_2h(e, &p_2h, cfg.d_cap_c_for(&p_body, 122), cfg.ctz_for(&p_body, 122));
    emit_w2_level_3h_ex(
        e, &p_3h, 121,
        cfg.d_cap_c_for(&p_body, 121), cfg.ctz_for(&p_body, 121),
        SYM128_K125_BITS_624, 63179, false,
    );
    emit_w2_level_4h(
        e, &p_4h, 120,
        cfg.d_cap_c_for(&p_body, 120), cfg.ctz_for(&p_body, 120),
        [63172, 63173, 63174, 63175],
    );
    for k in (1..p_body.v_lim).rev() {
        route_body(e, &p_body, k, cfg, true);
    }
    emit_w2_level_0(e, &p_body);
}

pub fn emit_w2_asym125_full_core_620(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_asym125_full_core_620_ex(e, cfg, false, false, false)
}

pub fn emit_w2_asym125_full_core_620_ex(
    e: &mut Emit,
    cfg: WalkConfig,
    poison_r1: bool,
    poison_r2: bool,
    poison_walk: bool,
) {
    let p_0h = asym125_level_params_620(0);
    let t_fin = p_0h.t_reg(125);
    emit_t_final_asym125_0h_ex(
        e,
        &p_0h.r_lanes[..131],
        &p_0h.v_lanes,
        &t_fin,
        &p_0h.p_lanes,
        SYM128_TFINAL_T0_BIT,
        p_0h.scratch_bit,
        poison_r1,
        poison_r2,
    );
    for j in 0..125usize {
        if !poison_walk {
            e.z_c(t_fin[j], 62552 + j as u16);
        }
        e.bstore0(62552 + j as u16);
    }
    emit_w2_asym125_walk_body_620_no_tfin_repay_ex(e, cfg, false);
}

pub fn emit_w1_asym125_e18_620(e: &mut Emit, cfg: WalkConfig) {
    let w256: Vec<u16> = (256..512).collect();
    let carries15: Vec<u16> = (532..547).collect();
    let tmp15: Vec<u16> = (516..531).collect();
    uncompute_patch0_carries_977(e, &w256, &carries15, &tmp15);
    for &(q, b) in &W1_ENTRY_HMR_E18_620 {
        e.hmr(q, b);
    }
    let v0 = asym125_level_params_620(5).v_lanes[0];
    e.x(v0);
    emit_w1_asym125_walk_620(e, cfg);
}

pub fn emit_w2_asym125_e18_620_from_erased(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_asym125_full_core_620(e, cfg);
    let v0 = asym125_level_params_620(5).v_lanes[0];
    e.x(v0);
}

pub fn emit_w3_asym125_e18_620_from_erased(e: &mut Emit, cfg: WalkConfig) {
    let v0 = asym125_level_params_620(5).v_lanes[0];
    e.x(v0);
    emit_w1_asym125_walk_620(e, cfg);
}

pub fn emit_w4_asym125_e18_620_from_erased(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_asym125_full_core_620(e, cfg);
    let v0 = asym125_level_params_620(5).v_lanes[0];
    e.x(v0);
}



/// `W3` `e = 19, Q = 619` (`H2: Asym-(125,131)`) entry erasures on `q493..512` (`lam[237..256]`), repaid by `ScanBp_619`.
pub const W3_ENTRY_HMR_E19_619: [(u16, u16); 19] = [
    (493, 64016), (494, 64017), (495, 64018), (496, 64019), (497, 64020), (498, 64021),
    (499, 11883), (500, 11875), (501, 11867), (502, 11859), (503, 11851),
    (504, 11346), (505, 11347), (506, 11348), (507, 11349),
    (508, 11350), (509, 11351), (510, 11352), (511, 11353),
];

/// `W4` `e = 19, Q = 619` (`H2: Asym-(125,131)`) entry erasures on `q493..512` (`m[237..256]`), repaid by `ScanIp_619`.
pub const W4_ENTRY_HMR_E19_619: [(u16, u16); 19] = [
    (493, 64024), (494, 64025), (495, 64026), (496, 64027), (497, 64028), (498, 64029),
    (499, 11886), (500, 11878), (501, 11870), (502, 11862), (503, 11854),
    (504, 11839), (505, 11840), (506, 11841), (507, 11842),
    (508, 11843), (509, 11844), (510, 11845), (511, 11846),
];

/// Exact `Q = 619` (`max_q <= 618`) `H2: Asym-(125, 131)` level params (`0..=5` helpers):
/// `r = 0..256`, `p = 256..493` (`237` wires, `e_walk = 19`), `v = 493..618` (`125` wires), `sig = 618`, `width = 619`.
pub fn asym125_level_params_619(n_helpers: usize) -> WalkParams {
    assert!(n_helpers <= 5, "asym125_619 ladder has 0..=5 helpers, got {n_helpers}");
    let mut p = asym125_level_params_620(0);
    p.p_lanes = (256u16..493u16).collect();
    p.v_lanes = (493u16..618u16).collect();
    p.sig_lane = 618;
    p.h_lanes = [NONE; 5];
    for i in 0..n_helpers {
        let w = p.v_lanes.pop().unwrap();
        p.h_lanes[i] = w;
    }
    p.v_lim = p.v_lanes.len();
    p.r_lim = 256 - p.v_lim;
    p.bit_base = if n_helpers == 5 { 62557 } else { 62552 };
    p.width = 619;
    p.assert_disjoint();
    p
}

pub fn emit_w1_asym125_walk_619(e: &mut Emit, cfg: WalkConfig) {
    let p_body = asym125_level_params_619(5);
    let p_4h = asym125_level_params_619(4);
    let p_3h = asym125_level_params_619(3);
    let p_2h = asym125_level_params_619(2);
    let p_1h = asym125_level_params_619(1);
    let p_0h = asym125_level_params_619(0);
    emit_w1_level_0(e, &p_body);
    for k in 1..p_body.v_lim {
        route_body(e, &p_body, k, cfg, false);
    }
    emit_w1_level_4h(e, &p_4h, 120, cfg.d_cap_c_for(&p_body, 120), cfg.ctz_for(&p_body, 120), [63172, 63173, 63174, 63175]);
    emit_w1_level_3h(e, &p_3h, 121, cfg.d_cap_c_for(&p_body, 121), cfg.ctz_for(&p_body, 121), SYM128_K125_BITS_624, 63179);
    emit_w1_k127_2h(e, &p_2h, cfg.d_cap_c_for(&p_body, 122), cfg.ctz_for(&p_body, 122));
    emit_w1_k127_2h(e, &p_1h, cfg.d_cap_c_for(&p_body, 123), cfg.ctz_for(&p_body, 123));
    emit_w1_k124_0h(e, &p_0h, cfg.d_cap_c_for(&p_body, 124), cfg.ctz_for(&p_body, 124));
    let t_fin = p_0h.t_reg(125);
    for j in 0..125usize {
        e.hmr(t_fin[j], 62552 + j as u16);
    }
}

pub fn emit_w2_asym125_walk_body_619_no_tfin_repay_ex(e: &mut Emit, cfg: WalkConfig, poison_k124: bool) {
    let p_body = asym125_level_params_619(5);
    let p_4h = asym125_level_params_619(4);
    let p_3h = asym125_level_params_619(3);
    let p_2h = asym125_level_params_619(2);
    let p_1h = asym125_level_params_619(1);
    let p_0h = asym125_level_params_619(0);
    emit_w2_k124_0h_ex(e, &p_0h, cfg.d_cap_c_for(&p_body, 124), cfg.ctz_for(&p_body, 124), poison_k124);
    emit_w2_k127_2h(e, &p_1h, cfg.d_cap_c_for(&p_body, 123), cfg.ctz_for(&p_body, 123));
    emit_w2_k127_2h(e, &p_2h, cfg.d_cap_c_for(&p_body, 122), cfg.ctz_for(&p_body, 122));
    emit_w2_level_3h_ex(e, &p_3h, 121, cfg.d_cap_c_for(&p_body, 121), cfg.ctz_for(&p_body, 121), SYM128_K125_BITS_624, 63179, false);
    emit_w2_level_4h(e, &p_4h, 120, cfg.d_cap_c_for(&p_body, 120), cfg.ctz_for(&p_body, 120), [63172, 63173, 63174, 63175]);
    for k in (1..p_body.v_lim).rev() {
        route_body(e, &p_body, k, cfg, true);
    }
    emit_w2_level_0(e, &p_body);
}

pub fn emit_w2_asym125_full_core_619(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_asym125_full_core_619_ex(e, cfg, false, false, false)
}

pub fn emit_w2_asym125_full_core_619_ex(
    e: &mut Emit,
    cfg: WalkConfig,
    poison_r1: bool,
    poison_r2: bool,
    poison_walk: bool,
) {
    let p_0h = asym125_level_params_619(0);
    let t_fin = p_0h.t_reg(125);
    emit_t_final_asym125_0h_ex(
        e, &p_0h.r_lanes[..131], &p_0h.v_lanes, &t_fin, &p_0h.p_lanes,
        SYM128_TFINAL_T0_BIT, p_0h.scratch_bit, poison_r1, poison_r2,
    );
    for j in 0..125usize {
        if !poison_walk { e.z_c(t_fin[j], 62552 + j as u16); }
        e.bstore0(62552 + j as u16);
    }
    emit_w2_asym125_walk_body_619_no_tfin_repay_ex(e, cfg, false);
}

pub fn emit_w3_asym125_e19_619_from_erased(e: &mut Emit, cfg: WalkConfig) {
    let v0 = asym125_level_params_619(5).v_lanes[0];
    e.x(v0);
    emit_w1_asym125_walk_619(e, cfg);
}

pub fn emit_w4_asym125_e19_619_from_erased(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_asym125_full_core_619(e, cfg);
    let v0 = asym125_level_params_619(5).v_lanes[0];
    e.x(v0);
}

#[cfg(test)]
mod tests_walk_620 {
    use super::*;
    use crate::point_add::{cuts, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::U256;
    use quantum_ecc::eval_stream::generate_test_points;
    use sha3::{
        digest::{ExtendableOutput, Update},
        Shake256,
    };

    fn xof_w620(tag: &str) -> sha3::Shake256Reader {
        let mut h = Shake256::default();
        h.update(tag.as_bytes());
        h.finalize_xof()
    }

    #[test]
    fn test_walk_620_cert_1024() {
        let cfg = WalkConfig {
            k_fast_w1: 99,
            k_fast_w2: 99,
            k_tail_start: 123,
            ..WalkConfig::n256_q626_c20_k123()
        };
        let p_body = asym125_level_params_620(5);
        assert_eq!(p_body.width, 620);
        let p = U256::from_str_radix(
            "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
            16,
        )
        .unwrap();
        let sub_mod = |a: U256, b: U256| if a >= b { a - b } else { a + (p - b) };

        let w1_rows = {
            let mut e = Emit::buffered(620);
            e.x(p_body.v_lanes[0]);
            emit_w1_asym125_walk_620(&mut e, cfg);
            e.into_rows()
        };
        let w2_rows = {
            let mut e = Emit::buffered(620);
            emit_w2_asym125_full_core_620(&mut e, cfg);
            e.x(p_body.v_lanes[0]);
            e.into_rows()
        };
        let cs1 = cuts::piece_stats(&w1_rows);
        let cs2 = cuts::piece_stats(&w2_rows);
        eprintln!(
            "[M] WALK_620_PROD W1: max_q={} ops={} ccx={} hmr={} | W2: max_q={} ops={} ccx={} hmr={}",
            cs1.max_q.unwrap(), cs1.ops, cs1.ccx, cs1.hmr,
            cs2.max_q.unwrap(), cs2.ops, cs2.ccx, cs2.hmr
        );
        assert!(cs1.max_q.unwrap() <= 619 && cs2.max_q.unwrap() <= 619);

        // 1. 1,024-shot round-trip (16 batches x 64 real ECDSA shots, parallelized across 8 threads)
        let w1_ref: &[Row] = &w1_rows;
        let w2_ref: &[Row] = &w2_rows;
        let mut all_batches: Vec<(Vec<U256>, Vec<U256>)> = Vec::with_capacity(16);
        let mut xp = xof_w620("walk-620-prod-1024");
        for _ in 0..16usize {
            let pts = generate_test_points(&mut xp, 64, 4);
            let mut dxs = Vec::with_capacity(64);
            let mut dys = Vec::with_capacity(64);
            for s in 0..64 {
                dxs.push(sub_mod(pts.targets[s].0, pts.offsets[s].0));
                dys.push(sub_mod(pts.targets[s].1, pts.offsets[s].1));
            }
            all_batches.push((dxs, dys));
        }
        let batches_ref = &all_batches;
        let res: Vec<(usize, usize, usize)> = std::thread::scope(|sc| {
            let hs: Vec<_> = (0..8usize).map(|tid| {
                sc.spawn(move || {
                    let mut buf = Vec::with_capacity(65_536);
                    let (mut tv, mut tp, mut tc) = (0usize, 0, 0);
                    for batch in (tid * 2)..((tid + 1) * 2) {
                        let (dxs, dys) = &batches_ref[batch];
                        let mut xs = xof_w620(&format!("walk-620-prod-sim-{batch}"));
                        let mut sim = Simulator::new(620, 65_535, &mut xs);
                        let mut exec = SimExecState::new();
                        for s in 0..64 {
                            let m = 1u64 << s;
                            for b in 0..256 { if dxs[s].bit(b) { sim.qubits[b] |= m; } }
                            for b in 0..238 { if dys[s].bit(b) { sim.qubits[256 + b] |= m; } }
                        }
                        let snap0 = sim.qubits.clone();
                        for rows in [w1_ref, w2_ref] {
                            for ch in rows.chunks(65_536) {
                                buf.clear();
                                for &r in ch { buf.push(row_to_op(r)); }
                                sim.apply_chunk(&mut exec, buf.iter());
                            }
                        }
                        let vd = (0..620usize).filter(|&q| sim.qubits[q] != snap0[q]).count();
                        let pe = sim.phase.count_ones() as usize;
                        let cb = sim.bits.iter().filter(|&&b| b != 0).count();
                        if vd + pe + cb > 0 {
                            eprintln!("[FAIL] WALK_620 batch={batch}: vd={vd} pe={pe} cb={cb}");
                        }
                        tv += vd; tp += pe; tc += cb;
                    }
                    (tv, tp, tc)
                })
            }).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let tot_val: usize = res.iter().map(|x| x.0).sum();
        let tot_ph: usize = res.iter().map(|x| x.1).sum();
        let tot_cb: usize = res.iter().map(|x| x.2).sum();
        eprintln!(
            "[M] WALK_620_1024_CERT: val_diff={tot_val} ph_err={tot_ph} cbit_leak={tot_cb} w1_ops={} w2_ops={}",
            cs1.ops, cs2.ops
        );
        assert_eq!((tot_val, tot_ph, tot_cb), (0, 0, 0), "WALK_620 1024-shot FAILED!");

        // 2. Three positive-control phase poisons (poison_r1, poison_r2, poison_walk) on 64 shots
        for (name, pr1, pr2, pw) in [
            ("poison_r1", true, false, false),
            ("poison_r2", false, true, false),
            ("poison_walk", false, false, true),
        ] {
            let w2p = {
                let mut e = Emit::buffered(620);
                emit_w2_asym125_full_core_620_ex(&mut e, cfg, pr1, pr2, pw);
                e.x(p_body.v_lanes[0]);
                e.into_rows()
            };
            let (dxs, dys) = &all_batches[0];
            let mut xs = xof_w620(&format!("walk-620-{name}"));
            let mut sim = Simulator::new(620, 65_535, &mut xs);
            let mut exec = SimExecState::new();
            for s in 0..64 {
                let m = 1u64 << s;
                for b in 0..256 { if dxs[s].bit(b) { sim.qubits[b] |= m; } }
                for b in 0..238 { if dys[s].bit(b) { sim.qubits[256 + b] |= m; } }
            }
            let snap0 = sim.qubits.clone();
            let mut buf = Vec::with_capacity(65_536);
            for rows in [w1_ref, &w2p[..]] {
                for ch in rows.chunks(65_536) {
                    buf.clear();
                    for &r in ch { buf.push(row_to_op(r)); }
                    sim.apply_chunk(&mut exec, buf.iter());
                }
            }
            let vd = (0..620usize).filter(|&q| sim.qubits[q] != snap0[q]).count();
            let pe = sim.phase.count_ones() as usize;
            let cb = sim.bits.iter().filter(|&&b| b != 0).count();
            eprintln!("[M] WALK_620_{name}: val_diff={vd} ph_err={pe}/64 cbit_leak={cb}");
            assert_eq!((vd, cb), (0, 0), "{name} corrupted value or cbits!");
            assert!(pe > 0, "{name} did NOT fire phase error!");
        }
    }


    #[test]
    fn test_walk_619_h2_cert_1024() {
        let cfg = WalkConfig {
            k_fast_w1: 99,
            k_fast_w2: 99,
            k_tail_start: 123,
            ..WalkConfig::n256_q626_c20_k123()
        };
        let p_body = asym125_level_params_619(5);
        assert_eq!(p_body.width, 619);
        let p = U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap();
        let sub_mod = |a: U256, b: U256| if a >= b { a - b } else { a + (p - b) };

        let w1_rows = {
            let mut e = Emit::buffered(619);
            e.x(p_body.v_lanes[0]);
            emit_w1_asym125_walk_619(&mut e, cfg);
            e.into_rows()
        };
        let w2_rows = {
            let mut e = Emit::buffered(619);
            emit_w2_asym125_full_core_619(&mut e, cfg);
            e.x(p_body.v_lanes[0]);
            e.into_rows()
        };
        let cs1 = cuts::piece_stats(&w1_rows);
        let cs2 = cuts::piece_stats(&w2_rows);
        eprintln!(
            "[M] WALK_619_H2_ASYM125 W3: max_q={} ops={} ccx={} hmr={} | W4: max_q={} ops={} ccx={} hmr={}",
            cs1.max_q.unwrap(), cs1.ops, cs1.ccx, cs1.hmr,
            cs2.max_q.unwrap(), cs2.ops, cs2.ccx, cs2.hmr
        );
        assert!(cs1.max_q.unwrap() <= 618 && cs2.max_q.unwrap() <= 618);

        let w1_ref: &[Row] = &w1_rows;
        let w2_ref: &[Row] = &w2_rows;
        let mut all_batches: Vec<(Vec<U256>, Vec<U256>)> = Vec::with_capacity(16);
        let mut xp = xof_w620("walk-619-h2-prod-1024");
        for _ in 0..16usize {
            let pts = generate_test_points(&mut xp, 64, 4);
            let mut dxs = Vec::with_capacity(64);
            let mut dys = Vec::with_capacity(64);
            for s in 0..64 {
                dxs.push(sub_mod(pts.targets[s].0, pts.offsets[s].0));
                dys.push(sub_mod(pts.targets[s].1, pts.offsets[s].1));
            }
            all_batches.push((dxs, dys));
        }
        let batches_ref = &all_batches;
        let res: Vec<(usize, usize, usize)> = std::thread::scope(|sc| {
            let hs: Vec<_> = (0..8usize).map(|tid| {
                sc.spawn(move || {
                    let mut buf = Vec::with_capacity(65_536);
                    let (mut tv, mut tp, mut tc) = (0usize, 0, 0);
                    for batch in (tid * 2)..((tid + 1) * 2) {
                        let (dxs, dys) = &batches_ref[batch];
                        let mut xs = xof_w620(&format!("walk-619-h2-sim-{batch}"));
                        let mut sim = Simulator::new(619, 65_535, &mut xs);
                        let mut exec = SimExecState::new();
                        for s in 0..64 {
                            let m = 1u64 << s;
                            for b in 0..256 { if dxs[s].bit(b) { sim.qubits[b] |= m; } }
                            for b in 0..237 { if dys[s].bit(b) { sim.qubits[256 + b] |= m; } }
                        }
                        let snap0 = sim.qubits.clone();
                        for rows in [w1_ref, w2_ref] {
                            for ch in rows.chunks(65_536) {
                                buf.clear();
                                for &r in ch { buf.push(row_to_op(r)); }
                                sim.apply_chunk(&mut exec, buf.iter());
                            }
                        }
                        let vd = (0..619usize).filter(|&q| sim.qubits[q] != snap0[q]).count();
                        let pe = sim.phase.count_ones() as usize;
                        let cb = sim.bits.iter().filter(|&&b| b != 0).count();
                        tv += vd; tp += pe; tc += cb;
                    }
                    (tv, tp, tc)
                })
            }).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let tot_val: usize = res.iter().map(|x| x.0).sum();
        let tot_ph: usize = res.iter().map(|x| x.1).sum();
        let tot_cb: usize = res.iter().map(|x| x.2).sum();
        eprintln!("[M] WALK_619_H2_1024_CERT: val_diff={tot_val} ph_err={tot_ph} cbit_leak={tot_cb}");
        assert_eq!((tot_val, tot_ph, tot_cb), (0, 0, 0), "WALK_619_H2 1024-shot FAILED!");

        // 3 phase-poison negative controls on batch 0:
        for (pname, pr1, pr2, pw) in [("r1", true, false, false), ("r2", false, true, false), ("walk", false, false, true)] {
            let w2p = {
                let mut e = Emit::buffered(619);
                emit_w2_asym125_full_core_619_ex(&mut e, cfg, pr1, pr2, pw);
                e.x(p_body.v_lanes[0]);
                e.into_rows()
            };
            let (dxs, dys) = &all_batches[0];
            let mut xs = xof_w620(&format!("walk-619-h2-poison-{pname}"));
            let mut sim = Simulator::new(619, 65_535, &mut xs);
            let mut exec = SimExecState::new();
            for s in 0..64 {
                let m = 1u64 << s;
                for b in 0..256 { if dxs[s].bit(b) { sim.qubits[b] |= m; } }
                for b in 0..237 { if dys[s].bit(b) { sim.qubits[256 + b] |= m; } }
            }
            let mut buf = Vec::with_capacity(65_536);
            for rows in [w1_ref, &w2p[..]] {
                for ch in rows.chunks(65_536) {
                    buf.clear();
                    for &r in ch { buf.push(row_to_op(r)); }
                    sim.apply_chunk(&mut exec, buf.iter());
                }
            }
            let pe = sim.phase.count_ones();
            eprintln!("[M] WALK_619_H2_POISON({pname}): ph_err={pe}/64");
            assert!(pe > 0, "WALK_619_H2 poison({pname}) was VACUOUS!");
        }
    }

}
