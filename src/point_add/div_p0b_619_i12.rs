// =========================================================================
// 13. `Q = 619` `I12_619` (`DIV_619` `n = 125, C = 123, D = 2, pass = 115, n_lo = 121, k_shift = 6, e_s6 = 5`)
//     WITH EXPLICIT `hi_s6 = y[4]` + `S6b_restore_0to4` (cached-Pr + Half-PP)
// Included inside `div_p0b_620.rs` right after `mul_p0b_619_i10.rs`.
// =========================================================================

fn s6a_band_specs_619_n125() -> Vec<S6aBandSpec> {
    vec![
        // t = 0 (`r_w[0] == 1`): w_eff = 123 (1 band), 124 (1 band), 125 (2 bands)
        S6aBandSpec { t_shift: 0, hi_zero_bits: 2, top_bits: 0, top_val: 0 },
        S6aBandSpec { t_shift: 0, hi_zero_bits: 1, top_bits: 1, top_val: 1 },
        S6aBandSpec { t_shift: 0, hi_zero_bits: 0, top_bits: 2, top_val: 2 },
        S6aBandSpec { t_shift: 0, hi_zero_bits: 0, top_bits: 2, top_val: 3 },
        // t = 1 (`2 || r`): w_eff = 123 (1 band), 124 (1 band)
        S6aBandSpec { t_shift: 1, hi_zero_bits: 1, top_bits: 0, top_val: 0 },
        S6aBandSpec { t_shift: 1, hi_zero_bits: 0, top_bits: 1, top_val: 1 },
    ]
}

fn toggle_s6a_band_619_n125(b: &mut Builder, r_w: &[u16], spec: S6aBandSpec, tgt: u16, all_wires: &[u16]) {
    let n = r_w.len();
    debug_assert_eq!(n, 125);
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

fn toggle_s3b_band_pred_619_n125(
    b: &mut Builder,
    hi_flag: u16,
    r_reg: &[u16],
    pred: S3bBandPred,
    tgt: u16,
    all_wires: &[u16],
) {
    let n = 125usize;
    assert_eq!(r_reg.len(), n + 1);
    let r_rev = |i: usize| r_reg[n - i];
    let mut pos: Vec<u16> = Vec::with_capacity(14);
    let mut neg: Vec<u16> = Vec::with_capacity(14);
    pos.push(hi_flag);
    if pred.m_fin == 6 {
        for j in 1..6 { neg.push(r_reg[j]); }
    } else {
        for j in 1..pred.m_fin { neg.push(r_reg[j]); }
        pos.push(r_reg[pred.m_fin]);
    }
    match pred.t_mode {
        0 => { pos.push(r_rev(0)); }
        1 => { neg.push(r_rev(0)); pos.push(r_rev(1)); }
        2 => { neg.push(r_rev(0)); neg.push(r_rev(1)); pos.push(r_rev(2)); }
        3 => { neg.push(r_rev(0)); neg.push(r_rev(1)); neg.push(r_rev(2)); }
        4 => { neg.push(r_rev(0)); neg.push(r_rev(1)); }
        5 => {}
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

/// Exact `I12_619` (`n = 125, C = 123`) Regime A-Hi / B packer (`y_254[254]` + `k_b[w_r]` -> `Z_k[256]` + `0^{w_r - 2}`):
/// `w_r in 122..=125`, implicit top bit `r[w_r - 1] === 1` when `all(en) == 1`.
fn pack_zk_hi_top1_619_n125(
    b: &mut Builder,
    en: &[u16],
    r_lo: &[u16],
    y_254: &[u16],
    k_b: &[u16],
    all_wires: &[u16],
) {
    let w_r = k_b.len();
    assert!((122..=125).contains(&w_r));
    assert_eq!(r_lo.len(), w_r - 1);
    assert_eq!(y_254.len(), 254);
    let q_bits = 257 - w_r; // 135..=132
    b.reverse(|b| {
        for i in 0..(w_r - 3) {
            mcswap(b, en, y_254[q_bits + i], k_b[i], all_wires);
        }
        for i in (w_r - 3)..(w_r - 1) {
            mcswap(b, en, k_b[i], k_b[i + 1], all_wires);
        }
        let r_top_tmp = y_254[252];
        let hi_bit = y_254[253];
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
            let yj = y_254[j];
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

fn emit_s6a_619_n125<F: FnMut() -> u16>(
    b: &mut Builder,
    r_w: &[u16],
    y: &[u16],
    k_w: &[u16],
    d0_ctrl: u16,
    mut alloc_bit: F,
    all_wires: &[u16],
) -> S6aReceipt {
    let n = r_w.len();
    assert_eq!(n, 125);
    assert_eq!(k_w.len(), 123);
    assert_eq!(y.len(), 256);
    let g_band = k_w[0];
    let tmp_hmr = k_w[122];
    let k_body = &k_w[1..122]; // 121 wires
    let mut band_bits = Vec::new();

    for spec in s6a_band_specs_619_n125() {
        let n_eff = n - spec.hi_zero_bits;
        let top_start = n_eff - spec.top_bits;
        let w_eff = n_eff - spec.t_shift;
        toggle_s6a_band_619_n125(b, r_w, spec, g_band, all_wires);
        b.cx(g_band, r_w[spec.t_shift]);
        if spec.top_val > 0 {
            for j in 0..spec.top_bits {
                if (spec.top_val >> j) & 1 != 0 { b.cx(g_band, r_w[top_start + j]); }
            }
        }
        let r_mid = &r_w[spec.t_shift + 1..top_start];
        let mut b_w: Vec<u16> = Vec::with_capacity(w_eff - 122);
        b_w.push(r_w[spec.t_shift]);
        for j in 0..spec.top_bits {
            if 122 + b_w.len() < w_eff { b_w.push(r_w[top_start + j]); }
        }
        for j in n_eff..n {
            if 122 + b_w.len() < w_eff { b_w.push(r_w[j]); }
        }
        for z in 0..spec.t_shift {
            if 122 + b_w.len() < w_eff { b_w.push(r_w[z]); }
        }
        assert_eq!(122 + b_w.len(), w_eff);
        assert!(spec.t_shift + 1 + b_w.len() <= 4);
        let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
        rem.extend_from_slice(&k_w[1..123]);
        rem.extend_from_slice(&b_w);
        let eff_top_bits = if spec.top_val > 0 { spec.top_bits } else { 0 };
        assert_eq!(rem.len(), 1 + r_mid.len() + eff_top_bits);

        let en = [g_band];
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
        for y_idx in (spec.t_shift + 1 + b_w.len())..4 {
            let mb = alloc_bit();
            b.cswap(g_band, tmp_hmr, y[y_idx]);
            b.hmr(tmp_hmr, mb);
            band_bits.push((spec, y_idx, mb));
        }
        if spec.t_shift > 0 {
            let mut rot_reg = Vec::with_capacity(121 + spec.t_shift);
            rot_reg.extend_from_slice(k_body);
            rot_reg.extend_from_slice(&y[0..spec.t_shift]);
            let p_rot = disjoint_pool(all_wires, &[&rot_reg, &en]);
            b.rot_left(&en, &rot_reg, spec.t_shift, &p_rot);
        }
        if spec.top_val > 0 {
            for j in 0..spec.top_bits {
                if (spec.top_val >> j) & 1 != 0 { b.cx(g_band, r_w[top_start + j]); }
            }
        }
        b.cx(g_band, r_w[spec.t_shift]);
        toggle_s6a_band_619_n125(b, r_w, spec, g_band, all_wires);
    }

    // 4 | r (`r_w[0..2] == 00`) band:
    let mut div4_bits = Vec::new();
    {
        let p_g = disjoint_pool(all_wires, &[&r_w[0..2], &[g_band]]);
        b.zero_test(&[], &r_w[0..2], g_band, &p_g);
        let r_4 = &r_w[2..n]; // 123 wires
        let mut rem: Vec<u16> = Vec::with_capacity(123);
        rem.extend_from_slice(k_body);
        rem.push(r_w[0]);
        rem.push(r_w[1]);
        let all_no_g = all_wires_without(all_wires, &[g_band, d0_ctrl]);
        let mut sub = Builder::new();
        sub.opt627 = true;
        let w_lo = r_4.len() - 1;
        let y_m = &y[2..2 + w_lo];
        let xor_lo = |s: &mut Builder, src: &[u16], dst: &[u16]| {
            let pool_cp = disjoint_pool(&all_no_g, &[r_4, src, dst]);
            let pass = |s: &mut Builder| {
                for i in 0..w_lo { s.ccx(r_4[i + 1], src[i], dst[i]); }
            };
            pass(s);
            s.dec_dirty(&[], r_4, None, &pool_cp);
            pass(s);
            s.inc_dirty(&[], r_4, None, &pool_cp);
        };
        let add_ylo_c2 = |s: &mut Builder, reg: &[u16], is_sub: bool| {
            let pool_y = disjoint_pool(&all_no_g, &[reg, &y[0..2]]);
            for j in 0..2usize {
                let q = y[j];
                if is_sub {
                    s.dec_dirty(&[q], &reg[30 + j..], None, &pool_y);
                    s.dec_dirty(&[q], &reg[8 + j..], None, &pool_y);
                    s.inc_dirty(&[q], &reg[4 + j..], None, &pool_y);
                    s.dec_dirty(&[q], &reg[2 + j..], None, &pool_y);
                } else {
                    s.inc_dirty(&[q], &reg[30 + j..], None, &pool_y);
                    s.inc_dirty(&[q], &reg[8 + j..], None, &pool_y);
                    s.dec_dirty(&[q], &reg[4 + j..], None, &pool_y);
                    s.inc_dirty(&[q], &reg[2 + j..], None, &pool_y);
                }
            }
        };
        {
            let ext = disjoint_pool(&all_no_g, &[&rem, y, r_4]);
            let z = &ext[..33];
            let d = ext[33];
            let mut va = VirtualAcc::new(&rem);
            for &zj in y.iter().rev() { va.dbl(&mut sub, &[], r_4, Some(zj), &all_no_g); }
            negate_mod_0clean(&mut sub, &[], &va.cur, r_4, &all_no_g);
            for &q in z { va.hlv(&mut sub, &[], r_4, Some(q), &all_no_g); }
            negate_mod_0clean(&mut sub, &[d], &va.cur, r_4, &all_no_g);
            va.sub2t(&mut sub, &[d], r_4, &all_no_g);
            extend_c_624(&mut sub, y, z, Some(d), &all_no_g);
            va.add2t(&mut sub, &[d], r_4, &all_no_g);
            sub.reverse(|s| extend_c_624(s, y, z, Some(d), &all_no_g));
            negate_mod_0clean(&mut sub, &[d], &va.cur, r_4, &all_no_g);
            extend_c_624(&mut sub, y, z, None, &all_no_g);
            for &q in z.iter().rev().chain(y.iter().rev()) { va.dbl(&mut sub, &[], r_4, Some(q), &all_no_g); }
            sub.reverse(|s| extend_c_624(s, y, z, None, &all_no_g));
            for j in 0..2usize {
                va.sub2t(&mut sub, &[y[j]], r_4, &all_no_g);
                va.hlv(&mut sub, &[], r_4, None, &all_no_g);
            }
            va.finish(&mut sub, &[], &all_no_g);
        }
        let pool_y = disjoint_pool(&all_no_g, &[y_m]);
        mul_c_inplace_mod2m(&mut sub, y_m, &prime_secp_c_naf(), &pool_y);
        add_ylo_c2(&mut sub, y_m, false);
        adjust_even_0clean_ctrl(&mut sub, &[], r_4, &rem, Some(y_m), true, &all_no_g);
        xor_lo(&mut sub, y_m, &rem);
        add_ylo_c2(&mut sub, y_m, true);
        sub.reverse(|s| mul_c_inplace_mod2m(s, y_m, &prime_secp_c_naf(), &pool_y));
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(b, g_band, d0_ctrl, &sub.rows);

        for (idx, &bw) in [r_w[0], r_w[1]].iter().enumerate() {
            let y_idx = 2 + idx;
            b.cswap(g_band, bw, y[y_idx]);
            let mb = alloc_bit();
            b.cswap(g_band, tmp_hmr, bw);
            b.hmr(tmp_hmr, mb);
            div4_bits.push((y_idx, mb));
        }
        let mut rot_reg = Vec::with_capacity(123);
        rot_reg.extend_from_slice(k_body);
        rot_reg.extend_from_slice(&y[0..2]);
        let p_rot = disjoint_pool(all_wires, &[&rot_reg, &[g_band]]);
        b.rot_left(&[g_band], &rot_reg, 2, &p_rot);
        b.zero_test(&[], &r_w[0..2], g_band, &p_g);
    }

    let m_y4 = alloc_bit();
    b.hmr(y[4], m_y4);
    S6aReceipt { band_bits, div16_bits: div4_bits, m_y6: m_y4 }
}

fn emit_s6b_restore_0to4_619_n125(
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
    assert_eq!(n, 125);
    assert_eq!(k_w.len(), 123);
    assert_eq!(y.len(), 256);
    let mut r3_lo: Vec<u16> = Vec::with_capacity(125);
    r3_lo.extend_from_slice(&k_w[1..122]);
    r3_lo.extend_from_slice(&y[0..4]);

    // ---- `r >= 2^{98}` (`Walk #1` `RELAY_S_CAP = 26` domain on `n = 125`): Half-PP `L = 158..162` (~21M raw, ZERO Case A!) ----
    let g_b = k_w[0];
    let toggle_hi_b_t = |b: &mut Builder, t_mode: usize| {
        if t_mode == 0 {
            b.cx(r_w[0], g_b);
        } else if t_mode == 1 {
            b.x(r_w[0]);
            b.ccx(r_w[0], r_w[1], g_b);
            b.x(r_w[0]);
        } else {
            b.x(r_w[0]);
            b.x(r_w[1]);
            b.ccx(r_w[0], r_w[1], g_b);
            b.x(r_w[1]);
            b.x(r_w[0]);
        }
    };

    // Subcase B-t0 (`t == 0`, `r >= 2^{98}` odd): `tmp3 = [k_w[122], y[4], r_w[0]^1]` (`n_unk=5, n_rec=3, e=2`, `m=98, L=158`!)
    {
        toggle_hi_b_t(b, 0);
        let en = [g_b];
        b.cx(g_b, r_w[0]);
        let r_mid = &r_w[1..125];
        let tmp3 = [k_w[122], y[4], r_w[0]];
        {
            let mut va = VirtualAccConst::new(&r3_lo);
            for _ in 0..5 { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va.finish(b, &en, all_wires);
            b.reverse(|b| horner_s7_const_r_odd_fast(b, &en, &r3_lo, &y[5..256], 0, r_mid, 0, 0, all_wires));
            let mut va2 = VirtualAccConst::new(&r3_lo);
            for _ in 0..256 { va2.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va2.finish(b, &en, all_wires);
        }
        negate_mod_const_r_odd(b, &en, &r3_lo, r_mid, 0, 0, all_wires);
        solve_single_t_odd_halfpp_gen(b, &en, &r3_lo, r_mid, HalfPpOddMode::ConstM(103), 5, &tmp3, all_wires);
        for i in 0..5usize { b.cswap(g_b, y[i], k_w[1 + i]); }
        b.cx(g_b, r_w[0]);
        toggle_hi_b_t(b, 0);
    }

    // Subcase B-t1 (`t == 1`, `2 || r`, `r >= 2^{98}`): `tmp4 = [k_w[122], y[4], r_w[0], r_w[1]^1]` (`n_unk=4, n_rec=4, e=0`, `m=97, L=159`!)
    {
        toggle_hi_b_t(b, 1);
        let en = [g_b];
        b.cx(g_b, r_w[1]);
        let r_mid = &r_w[2..125];
        let r3_odd = &r3_lo[1..125];
        let z0 = r3_lo[0];
        let tmp4 = [k_w[122], y[4], r_w[0], r_w[1]];
        {
            let mut va = VirtualAccConst::new(r3_odd);
            for _ in 0..256 { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
            for bit_pos in (0..256usize).rev() {
                va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires);
                if bit_pos == 255 { va.add1(b, &[g_b, z0], r_mid, 0, 0, all_wires); }
                if matches!(bit_pos, 31 | 9 | 3) { va.sub1(b, &[g_b, z0], r_mid, 0, 0, all_wires); }
                if bit_pos == 5 { va.add1(b, &[g_b, z0], r_mid, 0, 0, all_wires); }
            }
            for _ in 0..4 { va.hlv(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va.finish(b, &en, all_wires);
        }
        b.reverse(|b| horner_s7_const_r_odd_fast(b, &en, r3_odd, &y[5..256], 0, r_mid, 0, 0, all_wires));
        {
            let mut va = VirtualAccConst::new(r3_odd);
            for _ in 0..255 { va.dbl(b, &en, r_mid, 0, 0, None, false, all_wires); }
            va.finish(b, &en, all_wires);
        }
        negate_mod_const_r_odd(b, &en, r3_odd, r_mid, 0, 0, all_wires);
        solve_single_t_odd_halfpp_gen(b, &en, r3_odd, r_mid, HalfPpOddMode::ConstM(102), 4, &tmp4, all_wires);
        for i in 0..5usize { b.cswap(g_b, y[i], k_w[1 + i]); }
        b.cx(g_b, r_w[1]);
        toggle_hi_b_t(b, 1);
    }

    // Subcase B-div4 (`t >= 2`, `4 | r`, `r >= 2^{98}`): `tmp3 = [k_w[122], y[4], r_w[0]]` (`k_bits = 3, m_cut = 94, L = 162`)!
    {
        toggle_hi_b_t(b, 2);
        let en = [g_b];
        let r_4 = &r_w[2..125];
        let r3_hi = &r3_lo[2..125];
        let z_lo2 = &r3_lo[0..2];
        let tmp3 = [k_w[122], y[4], r_w[0]];
        // Copy known low `min(t_4, 3)` bits of `Z_k[2..5]` (`C^{-1} mod 32 = 17 => r3_hi[0..3] ^ (4 * z_lo2[0])`)!
        {
            b.cx(z_lo2[0], r3_hi[2]);
            let pool = disjoint_pool(all_wires, &[&r3_hi[0..3], &r_4[0..3], &tmp3, &en]);
            for b_idx in 0..3usize {
                for z in 0..=b_idx { b.x(r_4[z]); }
                let mut cc = Vec::with_capacity(b_idx + 3);
                cc.push(g_b);
                for z in 0..=b_idx { cc.push(r_4[z]); }
                cc.push(r3_hi[b_idx]);
                b.mcx_dirty(&cc, tmp3[b_idx], &pool);
                for z in 0..=b_idx { b.x(r_4[z]); }
            }
            b.cx(z_lo2[0], r3_hi[2]);
        }
        let mut z_full = Vec::with_capacity(256);
        z_full.extend_from_slice(z_lo2);
        z_full.extend_from_slice(&tmp3);
        z_full.extend_from_slice(&y[5..256]);
        b.reverse(|b| {
            let w_lo = r_4.len() - 1;
            let y_m = &z_full[2..2 + w_lo];
            let xor_lo = |s: &mut Builder, src: &[u16], dst: &[u16]| {
                let pool_cp = disjoint_pool(all_wires, &[r_4, src, dst, &en]);
                let pass = |s: &mut Builder| {
                    for i in 0..w_lo { s.mcx_dirty(&[g_b, r_4[i + 1], src[i]], dst[i], &pool_cp); }
                };
                pass(s);
                s.dec_dirty(&[], r_4, None, &pool_cp);
                pass(s);
                s.inc_dirty(&[], r_4, None, &pool_cp);
            };
            let add_ylo_c2 = |s: &mut Builder, reg: &[u16], is_sub: bool| {
                let pool_y = disjoint_pool(all_wires, &[reg, z_lo2]);
                for j in 0..2usize {
                    let q = z_lo2[j];
                    if is_sub {
                        s.dec_dirty(&[q], &reg[30 + j..], None, &pool_y);
                        s.dec_dirty(&[q], &reg[8 + j..], None, &pool_y);
                        s.inc_dirty(&[q], &reg[4 + j..], None, &pool_y);
                        s.dec_dirty(&[q], &reg[2 + j..], None, &pool_y);
                    } else {
                        s.inc_dirty(&[q], &reg[30 + j..], None, &pool_y);
                        s.inc_dirty(&[q], &reg[8 + j..], None, &pool_y);
                        s.dec_dirty(&[q], &reg[4 + j..], None, &pool_y);
                        s.inc_dirty(&[q], &reg[2 + j..], None, &pool_y);
                    }
                }
            };
            short_naf_0clean_core(b, &en, r3_hi, &z_full, r_4, all_wires);
            {
                let mut va = VirtualAcc::new(r3_hi);
                for j in 0..2usize {
                    va.sub2t(b, &[g_b, z_lo2[j]], r_4, all_wires);
                    va.hlv(b, &en, r_4, None, all_wires);
                }
                va.finish(b, &en, all_wires);
            }
            let pool_y = disjoint_pool(all_wires, &[y_m]);
            mul_c_inplace_mod2m(b, y_m, &prime.c_naf, &pool_y);
            add_ylo_c2(b, y_m, false);
            adjust_even_0clean_ctrl(b, &en, r_4, r3_hi, Some(y_m), true, all_wires);
            xor_lo(b, y_m, r3_hi);
            add_ylo_c2(b, y_m, true);
            b.reverse(|s| mul_c_inplace_mod2m(s, y_m, &prime.c_naf, &pool_y));
        });
        {
            let mut va = VirtualAccBoundedT::new(r3_hi, 3);
            for _ in 0..254 { va.dbl(b, &en, r_4, all_wires); }
            va.finish(b, &en, all_wires);
        }
        for s_t in 0..3usize {
            for z in 0..=s_t { b.x(r_4[z]); }
            let mut cc = Vec::with_capacity(s_t + 2);
            cc.push(g_b);
            for z in 0..=s_t { cc.push(r_4[z]); }
            b.reverse(|b| double_mod_even_iron_safe(b, &cc, &r3_hi[s_t + 1..], &r_4[s_t + 1..], None, r3_hi[s_t], all_wires));
            for z in 0..=s_t { b.x(r_4[z]); }
        }
        negate_mod_0clean(b, &en, r3_hi, r_4, all_wires);
        run_shared_pingpong_halfpp_gen(b, &en, r3_hi, r_4, false, 3, 99, &tmp3, all_wires);
        b.cswap(g_b, y[3], y[4]); // y[3] = Z_k[3], y[4] = 0
        b.cswap(g_b, y[0], z_lo2[0]);
        b.cswap(g_b, y[1], z_lo2[1]);
        b.cswap(g_b, y[2], k_w[122]);
        b.cswap(g_b, y[4], r_w[0]); // restores r_w[0] = 0!
        toggle_hi_b_t(b, 2);
    }

    // ---- REPAY ALL `S6a` PHASE BITS ON RESTORED `y[0..5]`! ----
    if !omit_s6a_phase_mutant {
        b.z_cond(y[4], s6a_rec.m_y6);
        let cache = k_w[0];
        let mut idx = 0usize;
        while idx < s6a_rec.band_bits.len() {
            let spec = s6a_rec.band_bits[idx].0;
            toggle_s6a_band_619_n125(b, r_w, spec, cache, all_wires);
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
            toggle_s6a_band_619_n125(b, r_w, spec, cache, all_wires);
        }
        let p_g = disjoint_pool(all_wires, &[&r_w[0..2], &[cache]]);
        b.zero_test(&[], &r_w[0..2], cache, &p_g);
        for &(y_idx, mb) in &s6a_rec.div16_bits {
            b.cz_via_dirty(cache, y[y_idx], mb, d0_ctrl);
        }
        b.zero_test(&[], &r_w[0..2], cache, &p_g);
    }
}

fn emit_s7_619_n125(
    b: &mut Builder,
    r_w: &[u16],
    y: &[u16],
    k_w: &[u16],
    d0_ctrl: u16,
    all_wires: &[u16],
) {
    let n = r_w.len();
    assert_eq!(n, 125);
    assert_eq!(k_w.len(), 123);
    assert_eq!(y.len(), 256);
    let g_band = k_w[0];
    let c_u128 = 0x1_0000_03d1u128;

    for spec in s6a_band_specs_619_n125() {
        let n_eff = n - spec.hi_zero_bits;
        let top_start = n_eff - spec.top_bits;
        let w_eff = n_eff - spec.t_shift;
        toggle_s6a_band_619_n125(b, r_w, spec, g_band, all_wires);
        b.cx(g_band, r_w[spec.t_shift]);
        if spec.top_val > 0 {
            for j in 0..spec.top_bits {
                if (spec.top_val >> j) & 1 != 0 { b.cx(g_band, r_w[top_start + j]); }
            }
        }
        let r_mid = &r_w[spec.t_shift + 1..top_start];
        let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
        rem.extend_from_slice(&k_w[1..123]);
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
        toggle_s6a_band_619_n125(b, r_w, spec, g_band, all_wires);
    }

    // 4 | r (`r_w[0..2] == 00`) band:
    {
        let p_g = disjoint_pool(all_wires, &[&r_w[0..2], &[g_band]]);
        b.zero_test(&[], &r_w[0..2], g_band, &p_g);
        let r_4 = &r_w[2..n]; // 123 wires
        let mut rem: Vec<u16> = Vec::with_capacity(123);
        rem.extend_from_slice(&k_w[1..123]);
        rem.push(r_w[0]);
        let all_no_g = all_wires_without(all_wires, &[g_band, d0_ctrl]);
        let mut sub = Builder::new();
        sub.opt627 = true;
        let w_lo = r_4.len() - 1;
        let y_hi2 = &y[2..256];
        let y_m = &y[2..2 + w_lo];
        let reg_lo = &rem[..w_lo];
        let xor_lo = |s: &mut Builder, src: &[u16], dst: &[u16]| {
            let pool_cp = disjoint_pool(&all_no_g, &[r_4, src, dst]);
            let pass = |s: &mut Builder| {
                for i in 0..w_lo { s.ccx(r_4[i + 1], src[i], dst[i]); }
            };
            pass(s);
            s.dec_dirty(&[], r_4, None, &pool_cp);
            pass(s);
            s.inc_dirty(&[], r_4, None, &pool_cp);
        };
        let add_ylo_c2 = |s: &mut Builder, reg: &[u16], is_sub: bool| {
            let pool_y = disjoint_pool(&all_no_g, &[reg, &y[0..2]]);
            for j in 0..2usize {
                let q = y[j];
                if is_sub {
                    s.dec_dirty(&[q], &reg[30 + j..], None, &pool_y);
                    s.dec_dirty(&[q], &reg[8 + j..], None, &pool_y);
                    s.inc_dirty(&[q], &reg[4 + j..], None, &pool_y);
                    s.dec_dirty(&[q], &reg[2 + j..], None, &pool_y);
                } else {
                    s.inc_dirty(&[q], &reg[30 + j..], None, &pool_y);
                    s.inc_dirty(&[q], &reg[8 + j..], None, &pool_y);
                    s.dec_dirty(&[q], &reg[4 + j..], None, &pool_y);
                    s.inc_dirty(&[q], &reg[2 + j..], None, &pool_y);
                }
            }
        };
        {
            let ext = disjoint_pool(&all_no_g, &[&rem, y, r_4]);
            let z = &ext[..33];
            let d = ext[33];
            let mut va = VirtualAcc::new(&rem);
            for &zj in y.iter().rev() { va.dbl(&mut sub, &[], r_4, Some(zj), &all_no_g); }
            negate_mod_0clean(&mut sub, &[], &va.cur, r_4, &all_no_g);
            for &q in z { va.hlv(&mut sub, &[], r_4, Some(q), &all_no_g); }
            negate_mod_0clean(&mut sub, &[d], &va.cur, r_4, &all_no_g);
            va.sub2t(&mut sub, &[d], r_4, &all_no_g);
            extend_c_624(&mut sub, y, z, Some(d), &all_no_g);
            va.add2t(&mut sub, &[d], r_4, &all_no_g);
            sub.reverse(|s| extend_c_624(s, y, z, Some(d), &all_no_g));
            negate_mod_0clean(&mut sub, &[d], &va.cur, r_4, &all_no_g);
            extend_c_624(&mut sub, y, z, None, &all_no_g);
            for &q in z.iter().rev().chain(y.iter().rev()) { va.dbl(&mut sub, &[], r_4, Some(q), &all_no_g); }
            sub.reverse(|s| extend_c_624(s, y, z, None, &all_no_g));
            for j in 0..2usize {
                va.sub2t(&mut sub, &[y[j]], r_4, &all_no_g);
                va.hlv(&mut sub, &[], r_4, None, &all_no_g);
            }
            va.finish(&mut sub, &[], &all_no_g);
            let pool_m = disjoint_pool(&all_no_g, &[y_m]);
            mul_c_inplace_mod2m(&mut sub, y_m, &prime_secp_c_naf(), &pool_m);
            add_ylo_c2(&mut sub, y_m, false);
            adjust_even_0clean_ctrl(&mut sub, &[], r_4, &rem, Some(y_m), true, &all_no_g);
            xor_lo(&mut sub, y_m, &rem);
            add_ylo_c2(&mut sub, y_m, true);
            sub.reverse(|s| mul_c_inplace_mod2m(s, y_m, &prime_secp_c_naf(), &pool_m));
        }
        {
            let pool_m = disjoint_pool(&all_no_g, &[y_m]);
            mul_c_inplace_mod2m(&mut sub, y_m, &prime_secp_c_naf(), &pool_m);
            add_ylo_c2(&mut sub, y_m, false);
            xor_lo(&mut sub, y_m, &rem);
            add_ylo_c2(&mut sub, y_m, true);
            sub.reverse(|s| mul_c_inplace_mod2m(s, y_m, &prime_secp_c_naf(), &pool_m));
        }
        asym_0fire_no_ov(&mut sub, &rem, y_hi2, 0, false, &all_no_g);
        negate_mod_0clean(&mut sub, &[], &rem, r_4, &all_no_g);
        {
            let mut va = VirtualAcc::new(&rem);
            for _ in 0..254 { va.hlv(&mut sub, &[], r_4, None, &all_no_g); }
            va.finish(&mut sub, &[], &all_no_g);
        }
        adjust_even_0clean_ctrl(&mut sub, &[], r_4, &rem, None, false, &all_no_g);
        {
            let mut va = VirtualAcc::new(&rem);
            for &q in y_hi2.iter().rev() { va.dbl(&mut sub, &[], r_4, Some(q), &all_no_g); }
            va.finish(&mut sub, &[], &all_no_g);
        }
        adjust_even_0clean_ctrl(&mut sub, &[], r_4, &rem, Some(y_m), true, &all_no_g);
        xor_lo(&mut sub, y_m, &rem);
        asym_0fire_no_ov(&mut sub, &rem, y_hi2, 0, true, &all_no_g);
        {
            let pool_r = disjoint_pool(&all_no_g, &[reg_lo]);
            mul_c_inplace_mod2m(&mut sub, reg_lo, &prime_secp_c_naf(), &pool_r);
            add_ylo_c2(&mut sub, reg_lo, false);
            xor_lo(&mut sub, reg_lo, y_m);
            add_ylo_c2(&mut sub, reg_lo, true);
            sub.reverse(|s| mul_c_inplace_mod2m(s, reg_lo, &prime_secp_c_naf(), &pool_r));
        }
        for sh in 0..64usize {
            if (c_u128 >> sh) & 1 != 0 { asym_0fire_no_ov(&mut sub, &rem, y_hi2, sh, true, &all_no_g); }
        }
        add_ylo_c2(&mut sub, y_hi2, true);
        let mut y_rot: Vec<u16> = Vec::with_capacity(256);
        y_rot.extend_from_slice(y_hi2);
        y_rot.extend_from_slice(&y[0..2]);
        let mut k_cur = rem.clone();
        divide_reduced_0clean(&mut sub, r_4, &mut y_rot, &mut k_cur);
        let mut cur = Vec::with_capacity(256 + rem.len());
        cur.extend_from_slice(&y_rot);
        cur.extend_from_slice(&k_cur);
        let mut tgt = Vec::with_capacity(256 + rem.len());
        tgt.extend_from_slice(y);
        tgt.extend_from_slice(&rem);
        emit_perm_swaps(&mut sub, &cur, &tgt);
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(b, g_band, d0_ctrl, &sub.rows);
        b.zero_test(&[], &r_w[0..2], g_band, &p_g);
    }
}

pub fn emit_div_619_n125(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_div_619_n125_impl(r, y_in, clean, pass, bit0, false, false)
}

pub fn emit_div_619_n125_poison(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_div_619_n125_impl(r, y_in, clean, pass, bit0, true, false)
}

fn emit_div_619_n125_impl(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    omit_ms1_mutant: bool,
    omit_s6a_phase_mutant: bool,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    let n = r.len();
    assert_eq!(n, 125);
    assert_eq!(y_in.len(), 256);
    assert_eq!(clean.len(), 123);
    assert_eq!(pass.len(), 115);
    let width = 619usize;
    let n_lo = 121usize;
    let k_shift = 6usize;
    {
        let mut lanes: Vec<u16> = Vec::with_capacity(width);
        lanes.extend_from_slice(r);
        lanes.extend_from_slice(y_in);
        lanes.extend_from_slice(clean);
        lanes.extend_from_slice(pass);
        lanes.sort_unstable();
        assert!(lanes.iter().copied().eq(0..width as u16), "emit_div_619_n125 requires bijection on 0..619");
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
    let mut m_gu: Vec<u16> = Vec::with_capacity(120);
    for _ in 0..120 { m_gu.push(alloc_bit()); }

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

    // ---- STAGE 1: `divide_reduced_619` (`k_shift = 6`, `r >= 64`) ----
    let l_lo: Vec<u16> = r.to_vec();
    let mut y: Vec<u16> = y_in.to_vec();
    let mut r_lo: Vec<u16> = clean.to_vec();
    let [r_top, sign, l_top, hi] = divide_reduced_619(&mut b, &l_lo, &mut y, &mut r_lo, k_shift);
    let y_orig_250 = y;
    assert_eq!(y_orig_250.len(), 250);
    assert_eq!(r_lo.len(), n);
    {
        let pool_hi = disjoint_pool(&all_wires, &[&l_lo[121..125], &[hi]]);
        b.x(hi);
        b.zero_test(&[], &l_lo[121..125], hi, &pool_hi);
    }
    mark_stage("S1_P0a_r64", &mut b.rows, &mut prev_len);

    // ---- STAGE 2: Unconditional n=125 Walk #1 (1-cache `[l_top]`) ----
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
        }).expect("I12_619 Walk1");
    }
    mark_stage("S2_Walk1", &mut b.rows, &mut prev_len);

    let y_clean: &[u16] = &y_orig_250[135..250]; // 115 clean wires on A-Hi U B (r >= 2^{121})!
    let y_extra: &[u16] = &y_orig_250[132..135]; // 3 extra wires (r >= 2^{122..124})!
    let all_no_hi = all_wires_without(&all_wires, &[hi, d0_ctrl]);

    // ---- STAGE 3A_LO Part 1 (`A-Lo`: hi == 0, n_lo = 121, diff = 4) ----
    // Step 3A.0: Compress 3 guaranteed zero bits of g (`l_lo[m_fin - 3 .. m_fin]`) -> `l_lo[122..125]`!
    {
        let mut sub_3a0 = Builder::new();
        sub_3a0.opt627 = true;
        let flag = r_reg[0];
        for i in 2..(n - 3) {
            if i == 2 {
                sub_3a0.cx(r_reg[5], flag);
            } else {
                let pool_f = disjoint_pool(&all_no_hi, &[&r_reg[5..=i + 3], &[flag]]);
                sub_3a0.zero_test(&[r_reg[i + 3]], &r_reg[5..i + 3], flag, &pool_f);
            }
            sub_3a0.cswap(flag, l_lo[i], l_lo[i + 3]);
        }
        let pool_end = disjoint_pool(&all_no_hi, &[&r_reg[5..n], &[flag]]);
        sub_3a0.x(flag);
        sub_3a0.zero_test(&[], &r_reg[5..n], flag, &pool_end);
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub_3a0.rows);
        b.x(hi);
    }

    let l_121: Vec<u16> = l_lo[0..n_lo + 1].to_vec(); // len 122
    let r_121: Vec<u16> = r_reg[4..=n].to_vec();      // len 122, r_121[0] = r_reg[4] === 0 on A-Lo!
    let r_rev_lo: Vec<u16> = (0..=n_lo).map(|i| r_121[n_lo - i]).collect();
    let l_rev_lo: Vec<u16> = (0..=n_lo).map(|i| l_121[n_lo - i]).collect();
    let mut y_lo_254: Vec<u16> = y_orig_250.clone();
    y_lo_254.push(r_reg[0]); // 250
    y_lo_254.push(l_top);    // 251 = fire_s3a!
    y_lo_254.push(r_reg[1]); // 252
    y_lo_254.push(r_reg[2]); // 253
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

        // S3a_lo ge11 UNCONTROLLED: ge11_sw = 121 - 9 = 112 <= 115 = y_clean.len()!
        {
            let en = r_rev_lo[n_lo];
            let ge11_sw = n_lo - 9; // 112
            for i in 0..ge11_sw { b.cswap(hi, r_rev_lo[10 + i], y_clean[i]); }
            let pool_e = disjoint_pool(&all_wires, &[&r_rev_lo[10..n_lo], &[en]]);
            b.x(en);
            b.zero_test(&[], &r_rev_lo[10..n_lo], en, &pool_e);
            pack_z_exact_dyn_ge11_254_n127(&mut b, en, &r_rev_lo, &l_rev_lo, &y_lo_254, &all_wires);
            b.zero_test(&[], &r_rev_lo[10..n_lo], en, &pool_e);
            b.x(en);
            for i in (0..ge11_sw).rev() { b.cswap(hi, r_rev_lo[10 + i], y_clean[i]); }
        }
        // S3a_lo kv = 1..=10 UNCONTROLLED:
        {
            let en = r_rev_lo[n_lo];
            b.cswap(hi, r_rev_lo[n_lo], y_clean[0]);
            b.cswap(hi, r_rev_lo[n_lo - 1], y_clean[1]);
            b.cswap(hi, r_rev_lo[n_lo - 2], y_clean[2]);
            b.cx(hi, r_rev_lo[n_lo - 2]);
            for kv in 1..=10usize {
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

    // ---- STAGE 3B_HI (`A-Hi U B`, hi == 1, n = 125, n_lo = 121): B1..B6+ ----
    let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect();
    let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect();

    // Protect A-Lo's `l_top` and `r_reg[0..3]` using clean `l_lo[122..125]` (3) + `r_reg[3]` (1)!
    b.x(hi);
    b.cswap(hi, l_top, l_lo[122]);
    b.cswap(hi, r_reg[0], l_lo[123]);
    b.cswap(hi, r_reg[1], l_lo[124]);
    b.cswap(hi, r_reg[2], r_reg[3]);
    b.x(hi);

    let g_band = l_top;
    let mut repay_list: Vec<S3bRepayEntry> = Vec::new();
    let erase_band_wires = |b: &mut Builder,
                            pred: S3bBandPred,
                            u0_idx: usize,
                            extra_wires: &[(u16, usize)],
                            alloc_bit: &mut dyn FnMut() -> u16,
                            repay: &mut Vec<S3bRepayEntry>| {
        let mb0 = alloc_bit();
        b.hmr(r_reg[0], mb0);
        repay.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::UPos(u0_idx), m_bit: mb0 });
        for &(w, uidx) in extra_wires {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], w);
            b.hmr(r_reg[0], mb);
            repay.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::UPos(uidx), m_bit: mb });
        }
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

    // 3B.1: `m_fin in 1..=3` (`k_fin = 125, 124, 123`), `121` clean wires (`r_reg[0], y_clean[115], aux5[5]`)!
    for m_fin in 1..=3usize {
        let k_fin = n + 1 - m_fin; // 125, 124, 123
        let aux5: [u16; 5] = match m_fin {
            1 => [hi, l_lo[0], y_extra[0], y_extra[1], y_extra[2]],
            2 => [hi, l_lo[0], r_reg[1], y_extra[1], y_extra[2]],
            3 => [hi, l_lo[0], r_reg[1], r_reg[2], y_extra[2]],
            _ => unreachable!(),
        };
        let y_ex_g: u16 = if m_fin == 1 { 0 } else { y_extra[m_fin - 2] };

        // (a) t == 0: m=1 (top_bits=1 -> 2 bands, consume_1msb), m=2 (1 band, consume_1msb), m=3 (1 band, 0 consumed)!
        let top_bits_t0 = if m_fin == 1 { 1usize } else { 0usize };
        let consume_1msb_t0 = m_fin <= 2;
        let top_start_t0 = k_fin - 1 - top_bits_t0;
        for tv in 0..(1usize << top_bits_t0) {
            let pred = S3bBandPred { m_fin, t_mode: 0, top_bits: top_bits_t0, top_val: tv };
            toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            setup_g_trick(&mut b, m_fin, y_ex_g, false);
            b.cx(g_band, r_rev_hi[0]);
            b.cx(g_band, r_reg[m_fin]);
            for j in 0..top_bits_t0 {
                if (tv >> j) & 1 != 0 { b.cx(g_band, r_rev_hi[top_start_t0 + j]); }
            }
            let mut rem: Vec<u16> = Vec::with_capacity(k_fin);
            rem.push(r_reg[0]);               // u_pos[0]
            rem.push(aux5[0]);                // u_pos[1]
            rem.push(aux5[1]);                // u_pos[2]
            rem.extend_from_slice(y_clean);   // u_pos[3..118]
            rem.extend_from_slice(&aux5[2..5]); // u_pos[118..121]
            rem.push(r_rev_hi[0]);            // u_pos[121]
            rem.push(r_reg[m_fin]);           // u_pos[122] (or 0 on m=3)
            for j in 0..top_bits_t0 { rem.push(r_rev_hi[top_start_t0 + j]); } // u_pos[123] (0 after swap on m=1!)
            if consume_1msb_t0 { rem.push(l_rev_hi[k_fin - 2]); }
            assert_eq!(rem.len(), k_fin);

            let r_mid = &r_rev_hi[1..top_start_t0];
            let eff_tb = top_bits_t0 + 1;
            let eff_tv = tv | (1usize << top_bits_t0);
            let en = [g_band];
            if consume_1msb_t0 {
                horner_consume_1msb_const_r_odd(&mut b, &en, &rem, &l_rev_hi[0..k_fin - 2], r_mid, eff_tb, eff_tv, &all_wires);
            } else {
                horner_s7_const_r_odd_fast(&mut b, &en, &rem, &l_rev_hi[0..k_fin - 1], 0, r_mid, eff_tb, eff_tv, &all_wires);
            }
            negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, eff_tb, eff_tv, &all_wires);
            let ms1 = alloc_bit();
            b.cswap(g_band, rem[0], sign);
            b.hmr(rem[0], ms1);
            b.cswap(g_band, rem[0], sign);
            repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
            gt_const_r_half_odd(&mut b, &en, &rem, r_mid, eff_tb, eff_tv, sign, &all_wires);
            negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, eff_tb, eff_tv, &all_wires);
            let n_sw = if consume_1msb_t0 { k_fin - 2 } else { k_fin - 1 };
            for j in 0..n_sw { b.cswap(g_band, rem[j], l_rev_hi[j]); }
            if consume_1msb_t0 { b.cswap(g_band, rem[k_fin - 2], l_rev_hi[k_fin - 2]); }
            let zero_idx = if consume_1msb_t0 { k_fin - 2 } else { k_fin - 1 };
            let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(8);
            ex_w.push((aux5[0], 1));
            ex_w.push((aux5[1], 2));
            for idx in 118..zero_idx { ex_w.push((rem[idx], idx)); }
            erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);

            for j in 0..top_bits_t0 {
                if (tv >> j) & 1 != 0 { b.cx(g_band, r_rev_hi[top_start_t0 + j]); }
            }
            b.cx(g_band, r_reg[m_fin]);
            b.cx(g_band, r_rev_hi[0]);
            setup_g_trick(&mut b, m_fin, y_ex_g, true);
            b.cx(g_band, hi);
            toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        }

        // (b) t == 1 (`2 || r'`, `w_h = k_fin - 1 = 124, 123, 122`, 0 consumed bits on ALL 3!):
        {
            let w_h = k_fin - 1;
            let pred = S3bBandPred { m_fin, t_mode: 1, top_bits: 0, top_val: 0 };
            toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            setup_g_trick(&mut b, m_fin, y_ex_g, false);
            b.cx(g_band, l_rev_hi[0]);
            b.cx(g_band, r_rev_hi[1]);
            let pool_ex = [l_rev_hi[0], r_rev_hi[0], r_rev_hi[1]];
            let mut rem: Vec<u16> = Vec::with_capacity(w_h);
            rem.push(r_reg[0]);               // u_pos[1]
            rem.push(aux5[0]);                // u_pos[2]
            rem.extend_from_slice(y_clean);   // u_pos[3..118]
            rem.extend_from_slice(&aux5[1..5]); // u_pos[118..122]
            let need_ex = w_h - rem.len();
            for j in 0..need_ex { rem.push(pool_ex[j]); }
            assert_eq!(rem.len(), w_h);
            let r_mid = &r_rev_hi[2..k_fin - 1];
            let en = [g_band];
            horner_t1_const_r_odd(&mut b, &en, &rem, &l_rev_hi[1..k_fin - 1], r_mid, 1, 1, &all_wires);
            complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
            let ms1 = alloc_bit();
            b.cswap(g_band, rem[0], sign);
            b.hmr(rem[0], ms1);
            b.cswap(g_band, rem[0], sign);
            repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
            gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, sign, &all_wires);
            complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
            for j in 0..(w_h - 1) { b.cswap(g_band, rem[j], l_rev_hi[1 + j]); }
            let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(8);
            ex_w.push((aux5[0], 2));
            for idx in 117..(w_h - 1) { ex_w.push((rem[idx], 1 + idx)); }
            erase_band_wires(&mut b, pred, 1, &ex_w, &mut alloc_bit, &mut repay_list);
            b.cx(g_band, r_rev_hi[1]);
            b.cx(g_band, l_rev_hi[0]);
            setup_g_trick(&mut b, m_fin, y_ex_g, true);
            b.cx(g_band, hi);
            toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        }

        // (c) t >= 2 (`4 | r'`, `w_q = k_fin - 2 = 123, 122, 121`, 0 consumed bits on ALL 3!):
        {
            let pred = S3bBandPred { m_fin, t_mode: 4, top_bits: 0, top_val: 0 };
            let w_q = k_fin - 2;
            toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            setup_g_trick(&mut b, m_fin, y_ex_g, false);
            b.cx(g_band, l_rev_hi[0]);
            let mut rem: Vec<u16> = Vec::with_capacity(w_q);
            rem.push(r_reg[0]);             // u_pos[2]
            rem.extend_from_slice(y_clean); // u_pos[3..118]
            let pool_ex = [aux5[0], aux5[1], aux5[2], aux5[3], aux5[4], l_rev_hi[0], r_rev_hi[0], r_rev_hi[1]];
            for j in 0..(w_q - 116) { rem.push(pool_ex[j]); }
            assert_eq!(rem.len(), w_q);
            let m_q = &r_rev_hi[2..k_fin - 1];
            let en = [g_band];
            horner_even_quarter_top1_ctrl(&mut b, &en, &rem, &l_rev_hi[2..k_fin - 1], l_rev_hi[1], m_q, &prime, &all_wires);
            complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_q, &all_wires);
            b.ccx(g_band, sign, l_rev_hi[1]);
            let ms1 = alloc_bit();
            b.cswap(g_band, rem[0], sign);
            b.hmr(rem[0], ms1);
            b.cswap(g_band, rem[0], sign);
            repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
            xor_2x_plus_u1_ge_r4_top1(&mut b, &en, &rem, l_rev_hi[1], m_q, sign, &all_wires);
            complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_q, &all_wires);
            b.ccx(g_band, sign, l_rev_hi[1]);
            for j in 0..(w_q - 1) { b.cswap(g_band, rem[j], l_rev_hi[2 + j]); }
            let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(8);
            for idx in 116..(w_q - 1) { ex_w.push((rem[idx], 2 + idx)); }
            erase_band_wires(&mut b, pred, 2, &ex_w, &mut alloc_bit, &mut repay_list);
            b.cx(g_band, l_rev_hi[0]);
            setup_g_trick(&mut b, m_fin, y_ex_g, true);
            b.cx(g_band, hi);
            toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        }
    }
    mark_stage("S3B_B1_to_B3a", &mut b.rows, &mut prev_len);

    // 3B.2: B4a (`m_fin == 4, k_fin == 122`, 1 band, `horner_consume_msb_top1_ctrl`!)
    {
        let pred = S3bBandPred { m_fin: 4, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        b.cx(g_band, hi);
        setup_g_trick(&mut b, 4, y_extra[2], false);
        let mut c_b4a: Vec<u16> = Vec::with_capacity(121);
        c_b4a.push(r_reg[0]); // u_pos[0]
        c_b4a.push(hi);       // u_pos[1]
        c_b4a.push(l_lo[0]);  // u_pos[2]
        c_b4a.extend_from_slice(y_clean); // u_pos[3..118]
        c_b4a.extend_from_slice(&r_reg[1..4]); // u_pos[118..121] (r_reg[3] becomes 0 after 1-MSB swap!)
        assert_eq!(c_b4a.len(), 121);
        let en = [g_band];
        horner_consume_msb_top1_ctrl(&mut b, &en, &c_b4a, &l_rev_hi[0..120], l_rev_hi[120], &r_rev_hi[0..121], &prime, &all_wires);
        let mut acc = c_b4a.clone();
        acc.push(l_rev_hi[120]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..121], &all_wires);
        let ms1 = alloc_bit();
        b.cswap(g_band, acc[0], sign);
        b.hmr(acc[0], ms1);
        b.cswap(g_band, acc[0], sign);
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..121], &en, &[sign]]);
        b.ccx(g_band, acc[121], sign);
        b.x(acc[121]);
        b.ttk_gt(&[g_band, acc[121], acc[120]], &acc[0..120], &r_rev_hi[1..121], sign, &pool);
        b.x(acc[121]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..121], &all_wires);
        for j in 0..120 { b.cswap(g_band, acc[j], l_rev_hi[j]); }
        b.cswap(g_band, acc[120], l_rev_hi[120]);
        let ex_w = [(hi, 1usize), (l_lo[0], 2), (r_reg[1], 118), (r_reg[2], 119)];
        erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);
        setup_g_trick(&mut b, 4, y_extra[2], true);
        b.cx(g_band, hi);
        toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
    }

    // 3B.3: B5a (`m_fin == 5, k_fin == 121`, 1 band, `horner_0clean_top1_ctrl`!)
    {
        let pred = S3bBandPred { m_fin: 5, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        b.cx(g_band, hi);
        let mut acc: Vec<u16> = Vec::with_capacity(121);
        acc.push(r_reg[0]); // u_pos[0]
        acc.push(hi);       // u_pos[1]
        acc.push(r_reg[1]); // u_pos[2]
        acc.extend_from_slice(y_clean); // u_pos[3..118]
        acc.extend_from_slice(&r_reg[2..5]); // u_pos[118..120] + r_reg[4]=0 after swap!
        assert_eq!(acc.len(), 121);
        let en = [g_band];
        horner_0clean_top1_ctrl(&mut b, &en, &acc, &l_rev_hi[0..120], &r_rev_hi[0..120], &prime, &all_wires);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..120], &all_wires);
        let ms1 = alloc_bit();
        b.cswap(g_band, acc[0], sign);
        b.hmr(acc[0], ms1);
        b.cswap(g_band, acc[0], sign);
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..120], &en, &[sign]]);
        b.ccx(g_band, acc[120], sign);
        b.x(acc[120]);
        b.ttk_gt(&[g_band, acc[120], acc[119]], &acc[0..119], &r_rev_hi[1..120], sign, &pool);
        b.x(acc[120]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..120], &all_wires);
        for j in 0..120 { b.cswap(g_band, acc[j], l_rev_hi[j]); }
        let ex_w = [(hi, 1usize), (r_reg[1], 2), (r_reg[2], 118), (r_reg[3], 119)];
        erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);
        b.cx(g_band, hi);
        toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
    }

    // 3B.4: B6+ (`m_fin >= 6, k_fin <= 120`, 1 band, `horner_masked_ge4_0clean_ctrl`!)
    {
        let pred = S3bBandPred { m_fin: 6, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        let mut acc: Vec<u16> = Vec::with_capacity(120);
        acc.push(r_reg[0]); // u_pos[0]
        acc.push(r_reg[2]); // u_pos[1]
        acc.push(r_reg[3]); // u_pos[2]
        acc.extend_from_slice(y_clean); // u_pos[3..118]
        acc.push(r_reg[4]); // u_pos[118]
        acc.push(r_reg[5]); // acc[119] = 0 after swap!
        assert_eq!(acc.len(), 120);
        let mask_bit = r_reg[1];
        let en = [g_band];
        horner_masked_ge4_0clean_ctrl(&mut b, &en, &acc, mask_bit, &l_rev_hi[0..119], &r_rev_hi[0..120], &prime, &all_wires);
        negate_mod_0clean(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..120], &all_wires);
        let ms1 = alloc_bit();
        b.cswap(g_band, acc[0], sign);
        b.hmr(acc[0], ms1);
        b.cswap(g_band, acc[0], sign);
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..120], &en, &[sign]]);
        b.ccx(g_band, acc[119], sign);
        b.x(acc[119]);
        b.ttk_gt(&[g_band, acc[119]], &acc[0..119], &r_rev_hi[1..120], sign, &pool);
        b.x(acc[119]);
        negate_mod_0clean(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..120], &all_wires);
        for j in 0..119usize {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..120], &[g_band, mask_bit]]);
            b.cx(g_band, mask_bit);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..120], mask_bit, &p_z);
            mcswap(&mut b, &[g_band, mask_bit], acc[j], l_rev_hi[j], &all_wires);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..120], mask_bit, &p_z);
            b.cx(g_band, mask_bit);
        }
        let m_b6_0 = alloc_bit();
        b.hmr(r_reg[0], m_b6_0);
        let m_b6_1 = alloc_bit();
        b.cswap(g_band, r_reg[0], r_reg[2]); b.hmr(r_reg[0], m_b6_1);
        let m_b6_2 = alloc_bit();
        b.cswap(g_band, r_reg[0], r_reg[3]); b.hmr(r_reg[0], m_b6_2);
        let m_b6_118 = alloc_bit();
        b.cswap(g_band, r_reg[0], r_reg[4]); b.hmr(r_reg[0], m_b6_118);
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::UPos(0), m_bit: m_b6_0 });
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::UPos(1), m_bit: m_b6_1 });
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::UPos(2), m_bit: m_b6_2 });
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::UPos(118), m_bit: m_b6_118 });
        toggle_s3b_band_pred_619_n125(&mut b, hi, &r_reg, pred, g_band, &all_wires);
    }

    // Restore A-Lo's protected `l_top` and `r_reg[0..3]`:
    b.x(hi);
    b.cswap(hi, r_reg[2], r_reg[3]);
    b.cswap(hi, r_reg[1], l_lo[124]);
    b.cswap(hi, r_reg[0], l_lo[123]);
    b.cswap(hi, l_top, l_lo[122]);
    b.x(hi);
    mark_stage("S3B_B4a_B5a_B6", &mut b.rows, &mut prev_len);

    // ---- STAGE 3A_LO Part 2 + S3c_lo + S4A_Walk2 + S5.1..5.3b (`A-Lo`: !hi, `n_lo = 121`) ----
    {
        b.x(hi);
        b.cswap(hi, r_reg[0], l_lo[122]);
        b.cswap(hi, r_reg[0], sign);
        b.hmr(r_reg[0], m_s1);
        b.cswap(hi, r_reg[0], sign);
        b.cswap(hi, r_reg[0], l_lo[122]);
        b.x(hi);
    }

    let aux0_lo = r_121[n_lo];    // r_reg[125]
    let k_121 = &r_121[0..n_lo];  // r_reg[4..125]
    let r_121_w = &l_121[0..n_lo]; // l_lo[0..121]
    let mut y_lo_255: Vec<u16> = y_lo_254.clone();
    y_lo_255.push(l_121[n_lo]); // y254 = l_lo[121]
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
            let flag = r_121[0];
            for i in 1..n_lo {
                if i == 1 {
                    sub.cx(r_121[1], flag);
                } else {
                    let pool_f = disjoint_pool(&all_no_hi, &[&r_121[1..=i], &[flag]]);
                    sub.zero_test(&[r_121[i]], &r_121[1..i], flag, &pool_f);
                }
                sub.cswap(flag, l_121[i], l_121[i + 1]);
            }
            let pool_end = disjoint_pool(&all_no_hi, &[&r_121[1..n_lo], &[flag]]);
            sub.x(flag);
            sub.zero_test(&[], &r_121[1..n_lo], flag, &pool_end);
        }
        let y254 = l_121[n_lo];
        joint_match_624(&mut sub, &all_no_hi, &r_121, &l_121, 1, 0, &[], &[], y254);
        sub.cx(y254, l_121[0]);
        stage3c_lo_n127(&mut sub, &l_121[0..n_lo], &r_121, &y_lo_255, &all_no_hi);

        {
            let cache_a = l_lo[122]; // clean 0 on A-Lo!
            let loan = disjoint_pool(&all_no_hi, &[&l_121[0..n_lo], &r_121, &[sign, cache_a]]);
            let cfg_lo = crate::point_add::ymask::relay::Relay2n1Cfg {
                n: n_lo,
                l: l_121[0..n_lo].iter().map(|&q| q as i32).collect(),
                r: r_121.iter().map(|&q| q as i32).collect(),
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
            let pool = disjoint_pool(&all_no_hi, &[r_121_w, reg, &[tgt], en]);
            for i in 0..n_lo - 1 { b.cx(r_121_w[i + 1], reg[i]); }
            let mut z = Vec::with_capacity(n_lo + 1);
            z.push(r_121_w[0]);
            z.extend_from_slice(reg);
            b.zero_test(en, &z, tgt, &pool);
            for i in 0..n_lo - 1 { b.cx(r_121_w[i + 1], reg[i]); }
        };
        let toggle_2x_gt_lo = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[r_121_w, reg, &[tgt], en]);
            let mut cc = Vec::with_capacity(en.len() + 1);
            cc.extend_from_slice(en);
            cc.push(reg[n_lo - 1]);
            b.mcx_dirty(&cc, tgt, &pool);
            b.x(reg[n_lo - 1]);
            b.ttk_gt(&cc, &reg[0..n_lo - 1], &r_121_w[1..n_lo], tgt, &pool);
            b.x(reg[n_lo - 1]);
        };
        {
            let pool = disjoint_pool(&all_no_hi, &[r_121_w, k_121, &[aux0_lo, sign]]);
            sub.cx(sign, aux0_lo);
            sub.zero_test(&[sign], k_121, aux0_lo, &pool);
            toggle_2x_eq_lo(&mut sub, &[sign], k_121, aux0_lo);
            for &q in k_121 { sub.cx(aux0_lo, q); }
            sub.ttk_ctrl_add(&[aux0_lo], r_121_w, k_121, None, &pool);
            sub.inc_dirty(&[aux0_lo], k_121, None, &pool);
            toggle_2x_eq_lo(&mut sub, &[sign], k_121, aux0_lo);
            sub.zero_test(&[sign], k_121, aux0_lo, &pool);
            sub.cx(sign, aux0_lo);
            toggle_2x_gt_lo(&mut sub, &[], k_121, sign);
            sub.zero_test(&[], k_121, sign, &pool);
        }
        three_step_swap_mod_r_1clean(&mut sub, r_121_w, k_121, &y_lo_255, aux0_lo, &all_no_hi);
        {
            let pool_s = disjoint_pool(&all_no_hi, &[k_121, &[sign]]);
            sub.x(sign);
            sub.zero_test(&[], k_121, sign, &pool_s);
            toggle_2x_eq_lo(&mut sub, &[], k_121, sign);
            toggle_2x_gt_lo(&mut sub, &[sign], k_121, aux0_lo);
        }
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        if !omit_ms1_mutant {
            b.cz_via_dirty(hi, aux0_lo, m_s1, d0_ctrl);
        }
        let mut sub2 = Builder::new();
        sub2.opt627 = true;
        {
            let pool_s = disjoint_pool(&all_no_hi, &[k_121, &[sign]]);
            let pool_neg = disjoint_pool(&all_no_hi, &[r_121_w, k_121, &[aux0_lo]]);
            for &q in k_121 { sub2.cx(aux0_lo, q); }
            sub2.ttk_ctrl_add(&[aux0_lo], r_121_w, k_121, None, &pool_neg);
            sub2.inc_dirty(&[aux0_lo], k_121, None, &pool_neg);
            toggle_2x_eq_lo(&mut sub2, &[], k_121, sign);
            sub2.zero_test(&[], k_121, sign, &pool_s);
            sub2.x(sign);
        }
        {
            toggle_2x_eq_lo(&mut sub2, &[], k_121, aux0_lo);
            let pool_k = disjoint_pool(&all_no_hi, &[k_121, &[sign]]);
            sub2.zero_test(&[], k_121, sign, &pool_k);
            let toggle_rp2_q0_0 = |b: &mut Builder| {
                let pool_r = disjoint_pool(&all_no_hi, &[r_121_w, &y_lo_255[..n_lo - 1], &[sign, aux0_lo]]);
                let pass = |b: &mut Builder| {
                    for t in 1..n_lo { b.mcx_dirty(&[sign, r_121_w[t], y_lo_255[t - 1]], aux0_lo, &pool_r); }
                };
                pass(b);
                b.dec_dirty(&[], r_121_w, None, &pool_r);
                pass(b);
                b.inc_dirty(&[], r_121_w, None, &pool_r);
            };
            toggle_rp2_q0_0(&mut sub2);
            for i in 0..n_lo - 1 {
                let pool_m = disjoint_pool(&all_no_hi, &[&[sign, aux0_lo, r_121_w[i + 1], k_121[i]]]);
                sub2.mcx_dirty(&[sign, aux0_lo, r_121_w[i + 1]], k_121[i], &pool_m);
            }
            toggle_rp2_q0_0(&mut sub2);
            sub2.zero_test(&[], k_121, sign, &pool_k);
            sub2.x(aux0_lo);
            toggle_2x_eq_lo(&mut sub2, &[aux0_lo], k_121, sign);
            sub2.x(aux0_lo);
        }
        emit_controlled(&mut b, hi, d0_ctrl, &sub2.rows);
        b.x(hi);
    }
    mark_stage("S4A_S5_Lo_PreHmr", &mut b.rows, &mut prev_len);

    // ---- SYNCHRONIZED `Hmr(m_gu[0..120])` ----
    for k in 0..115usize { b.cswap(hi, y_clean[k], r_reg[7 + k]); }
    for k in 0..115usize { b.hmr(r_reg[7 + k], m_gu[3 + k]); }
    for k in 0..115usize { b.cswap(hi, y_clean[k], r_reg[7 + k]); }
    for &j in &[0usize, 1, 2, 118, 119] {
        b.cswap(hi, r_reg[0], r_reg[4 + j]);
        b.hmr(r_reg[4 + j], m_gu[j]);
        b.cswap(hi, r_reg[0], r_reg[4 + j]);
    }
    mark_stage("S5_SyncHmr", &mut b.rows, &mut prev_len);

    // ---- STAGE 4B_WALK2 + STAGE 5_HI (`A-Hi U B`: hi == 1) ----
    let r_w_join: Vec<u16> = l_lo[0..n].to_vec();
    let mut y_join: Vec<u16> = y_orig_250.clone();
    y_join.push(l_top);
    y_join.push(r_reg[n]);
    y_join.push(sign);
    y_join.push(hi);
    y_join.push(r_reg[0]);
    y_join.push(r_reg[1]);
    assert_eq!(y_join.len(), 256);
    let k_w_join: Vec<u16> = r_reg[2..n].to_vec(); // len 123!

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
            }).expect("I12_619 Walk2");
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
        let mut k_121_mut: Vec<u16> = k_121.to_vec();
        let [s_mut, yp1, yp2, yp3] = super::div_622::divide_reduced_622_r16(&mut sub, r_121_w, &mut y_a, &mut k_121_mut);
        y_a.push(yp1);
        y_a.push(yp2);
        y_a.push(yp3);
        {
            let pool_s = disjoint_pool(&all_no_hi, &[&k_121_mut, &[s_mut]]);
            sub.zero_test(&[], &k_121_mut, s_mut, &pool_s);
            sub.x(s_mut);
            let pool_y = disjoint_pool(&all_no_hi, &[&y_a, &[s_mut]]);
            sub.rot_left(&[s_mut], &y_a, 1, &pool_y);
            sub.ccx(s_mut, aux0_lo, y_a[0]);
            sub.ccx(s_mut, y_a[0], aux0_lo);
            sub.x(s_mut);
            sub.zero_test(&[], &k_121_mut, s_mut, &pool_s);
        }
        y_a.push(s_mut);
        y_a.push(aux0_lo);
        assert_eq!(y_a.len(), 256);
        pack_reduced_0clean(&mut sub, r_121_w, &mut y_a, &mut k_121_mut);
        let mut cur_all = Vec::with_capacity(382);
        cur_all.extend_from_slice(&y_a);
        cur_all.extend_from_slice(&k_121_mut);
        cur_all.push(sign);
        cur_all.extend_from_slice(&l_lo[122..125]);
        cur_all.push(r_reg[3]);
        let mut tgt_all = Vec::with_capacity(382);
        for &q in &y_join {
            if q == hi { tgt_all.push(r_reg[2]); } else { tgt_all.push(q); }
        }
        tgt_all.extend_from_slice(&r_reg[3..125]);
        tgt_all.extend_from_slice(&l_lo[121..125]);
        assert_eq!(cur_all.len(), 382);
        assert_eq!(tgt_all.len(), 382);
        emit_perm_swaps(&mut sub, &cur_all, &tgt_all);
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        b.x(hi);
    }

    // ---- STAGE 5_HI Pack (`A-Hi U B`: hi == 1) -> align to `(r_w_join, y_join, k_w_join)`! ----
    {
        let pool_hi = disjoint_pool(&all_wires, &[&l_lo[121..125], &[hi]]);
        b.x(hi);
        b.zero_test(&[], &l_lo[121..125], hi, &pool_hi);
        for j in 121..125 { b.x(l_lo[j]); }
        mcswap(&mut b, &l_lo[121..125], r_reg[2], hi, &all_wires);
        for j in 121..125 { b.x(l_lo[j]); }

        let y_254: Vec<u16> = y_join[0..254].to_vec();
        for w_r in (122..=125usize).rev() {
            for j in w_r..125 { b.x(l_lo[j]); }
            let mut en = Vec::with_capacity(126 - w_r);
            en.push(l_lo[w_r - 1]);
            for j in w_r..125 { en.push(l_lo[j]); }
            pack_zk_hi_top1_619_n125(&mut b, &en, &l_lo[0..w_r - 1], &y_254, &r_reg[0..w_r], &all_wires);
            for j in 0..2usize {
                mcswap(&mut b, &en, r_reg[j], r_reg[w_r - 2 + j], &all_wires);
            }
            for j in w_r..125 { b.x(l_lo[j]); }
        }
    }
    mark_stage("S5_PackAlign", &mut b.rows, &mut prev_len);

    // ---- STAGE 6a + 6b (`S6a_619_n125` -> `Walk #3` -> `DetailB` -> `Walk #4` -> `S6b_restore_0to4`) ----
    let r_w = r_w_join;
    let y = y_join;
    let k_w = k_w_join;
    let s6a_rec = emit_s6a_619_n125(&mut b, &r_w, &y, &k_w, d0_ctrl, &mut alloc_bit, &all_wires);
    mark_stage("S6a_619_n125", &mut b.rows, &mut prev_len);

    {
        let mut r3: Vec<u16> = Vec::with_capacity(n + 1);
        r3.extend_from_slice(&k_w[1..122]);
        r3.extend_from_slice(&y[0..4]);
        r3.push(k_w[0]);
        let sign_s6 = k_w[122];
        let hi_s6 = y[4];
        {
            let pool_hi = disjoint_pool(&all_wires, &[&r_w[121..125], &[hi_s6]]);
            b.x(hi_s6);
            b.zero_test(&[], &r_w[121..125], hi_s6, &pool_hi);
        }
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
        }).expect("I12_619 S6b_Walk3");
        mark_stage("S6b_Walk3", &mut b.rows, &mut prev_len);

        if !omit_ms1_mutant {
            b.x(hi_s6);
            b.cz_via_dirty(hi_s6, sign_s6, m_s1, d0_ctrl);
            b.x(hi_s6);
        }
        {
            let all_ph = all_wires_without(&all_wires, &[hi_s6, d0_ctrl]);
            let mut sub_3a0 = Builder::new();
            sub_3a0.opt627 = true;
            {
                let flag = r3[1];
                for i in 2..(n - 3) {
                    if i == 2 {
                        sub_3a0.cx(r3[5], flag);
                    } else {
                        let pool_f = disjoint_pool(&all_ph, &[&r3[5..=i + 3], &[flag]]);
                        sub_3a0.zero_test(&[r3[i + 3]], &r3[5..i + 3], flag, &pool_f);
                    }
                    sub_3a0.cswap(flag, r_w[i], r_w[i + 3]);
                }
                let pool_end = disjoint_pool(&all_ph, &[&r3[5..n], &[flag]]);
                sub_3a0.x(flag);
                sub_3a0.zero_test(&[], &r3[5..n], flag, &pool_end);
            }
            let mut sub_ph = Builder::new();
            sub_ph.opt627 = false;
            let mut m_gu_pad = m_gu.clone();
            while m_gu_pad.len() < n_lo + 1 { m_gu_pad.push(alloc_bit()); }
            phase_product_624(&mut sub_ph, &r_w[0..n_lo + 1], &r3[3..=n], &m_gu_pad, &all_ph, r3[0]);
            b.x(hi_s6);
            emit_controlled(&mut b, hi_s6, d0_ctrl, &sub_3a0.rows);
            emit_phase_gated(&mut b, hi_s6, d0_ctrl, &sub_ph.rows, m_gu_pad[120], m_gu_pad[121] + 1);
            let rev_3a0: Vec<Row> = sub_3a0.rows.iter().rev().copied().collect();
            emit_controlled(&mut b, hi_s6, d0_ctrl, &rev_3a0);
            b.x(hi_s6);
        }

        let cache_s6 = r3[0];
        for k in 0..115usize {
            let hi_end = 121 - k;
            let p_z = disjoint_pool(&all_wires, &[&r3[1..=hi_end], &[hi_s6, cache_s6, r_w[121 - k], d0_ctrl]]);
            b.cx(hi_s6, cache_s6);
            b.zero_test(&[hi_s6], &r3[1..=hi_end], cache_s6, &p_z);
            b.cz_via_dirty(cache_s6, r_w[121 - k], m_gu[3 + k], d0_ctrl);
            b.zero_test(&[hi_s6], &r3[1..=hi_end], cache_s6, &p_z);
            b.cx(hi_s6, cache_s6);
        }
        let mut r_idx = 0usize;
        while r_idx < repay_list.len() {
            let pred = repay_list[r_idx].pred;
            if pred.m_fin == 6 {
                let entry = &repay_list[r_idx];
                match entry.tgt {
                    S3bRepayTarget::Sign => {
                        if !omit_ms1_mutant {
                            toggle_s3b_band_pred_619_n125(&mut b, hi_s6, &r3, pred, cache_s6, &all_wires);
                            b.cz_via_dirty(cache_s6, sign_s6, entry.m_bit, d0_ctrl);
                            toggle_s3b_band_pred_619_n125(&mut b, hi_s6, &r3, pred, cache_s6, &all_wires);
                        }
                    }
                    S3bRepayTarget::UPos(j) => {
                        let hi_end = 124 - j;
                        for z in 1..6 { b.x(r3[z]); }
                        let mut c_b6 = Vec::with_capacity(6);
                        c_b6.push(hi_s6);
                        for z in 1..6 { c_b6.push(r3[z]); }
                        let p_z = disjoint_pool(&all_wires, &[&c_b6, &r3[6..=hi_end], &[cache_s6, r_w[124 - j], d0_ctrl]]);
                        b.mcx_dirty(&c_b6, cache_s6, &p_z);
                        b.zero_test(&c_b6, &r3[6..=hi_end], cache_s6, &p_z);
                        b.cz_via_dirty(cache_s6, r_w[124 - j], entry.m_bit, d0_ctrl);
                        b.zero_test(&c_b6, &r3[6..=hi_end], cache_s6, &p_z);
                        b.mcx_dirty(&c_b6, cache_s6, &p_z);
                        for z in 1..6 { b.x(r3[z]); }
                    }
                }
                r_idx += 1;
            } else {
                toggle_s3b_band_pred_619_n125(&mut b, hi_s6, &r3, pred, cache_s6, &all_wires);
                while r_idx < repay_list.len() && repay_list[r_idx].pred == pred {
                    let entry = &repay_list[r_idx];
                    match entry.tgt {
                        S3bRepayTarget::Sign => {
                            if !omit_ms1_mutant { b.cz_via_dirty(cache_s6, sign_s6, entry.m_bit, d0_ctrl); }
                        }
                        S3bRepayTarget::UPos(j) => {
                            b.cz_via_dirty(cache_s6, r_w[124 - j], entry.m_bit, d0_ctrl);
                        }
                    }
                    r_idx += 1;
                }
                toggle_s3b_band_pred_619_n125(&mut b, hi_s6, &r3, pred, cache_s6, &all_wires);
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
        }).expect("I12_619 S6b_Walk4");
        {
            let pool_hi = disjoint_pool(&all_wires, &[&r_w[121..125], &[hi_s6]]);
            b.zero_test(&[], &r_w[121..125], hi_s6, &pool_hi);
            b.x(hi_s6);
        }
        mark_stage("S6b_Walk4", &mut b.rows, &mut prev_len);

        emit_s6b_restore_0to4_619_n125(&mut b, &r_w, &k_w, &y, &s6a_rec, d0_ctrl, omit_s6a_phase_mutant, &prime, &all_wires);
        for bt in bit0..next_bit { b.rows.push([4, bt, NONE, NONE]); }
        mark_stage("S6b_restore_0to4", &mut b.rows, &mut prev_len);
    }

    emit_s7_619_n125(&mut b, &r_w, &y, &k_w, d0_ctrl, &all_wires);
    mark_stage("S7_619_n125", &mut b.rows, &mut prev_len);

    {
        let mut cur_phys = Vec::with_capacity(256 + n + 123);
        cur_phys.extend_from_slice(&r_w);
        cur_phys.extend_from_slice(&y);
        cur_phys.extend_from_slice(&k_w);
        let mut tgt_phys = Vec::with_capacity(256 + n + 123);
        tgt_phys.extend_from_slice(r);
        tgt_phys.extend_from_slice(y_in);
        tgt_phys.extend_from_slice(clean);
        emit_perm_swaps(&mut b, &cur_phys, &tgt_phys);
    }
    mark_stage("S7c_PermRestore", &mut b.rows, &mut prev_len);

    (b, sc, next_bit - bit0)
}


#[cfg(test)]
mod tests_div_619 {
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

    fn run_post619_stats(rows: &[Row]) -> (usize, usize, u16) {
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
    fn test_relay_619_n120_121_122_132() {
        // Explicit certification of widened `(120..=132)` `band_norm`/`factor_block` fast path
        // on `n in {120, 121, 122, 125, 131, 132}` (fwd + back, 0-cache and 1-cache, dirty loans)!
        let mut h = Shake256::default();
        h.update(b"relay-619-n120-132-cert-v1");
        let mut xof = h.finalize_xof();
        for &n in &[120usize, 121, 122, 125, 131, 132] {
            for &use_cache in &[false, true] {
                let l: Vec<u16> = (0..n as u16).collect();
                let r: Vec<u16> = (n as u16..(2 * n + 1) as u16).collect();
                let sign = (2 * n + 1) as u16;
                let cache_q = (2 * n + 2) as u16;
                let loan: Vec<u16> = ((2 * n + 3) as u16..619u16).collect();
                let mut b = Builder::new();
                b.opt627 = true;
                let cache_slice: Vec<i32> = if use_cache { vec![cache_q as i32] } else { vec![] };
                let cfg_f = crate::point_add::ymask::relay::Relay2n1Cfg {
                    n,
                    l: l.iter().map(|&q| q as i32).collect(),
                    r: r.iter().map(|&q| q as i32).collect(),
                    loan: loan.iter().map(|&q| q as i32).collect(),
                    sign: Some(sign as i32),
                    back: false,
                    all_gcd: true,
                    no_prelude: false,
                };
                crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_f, &cache_slice, |kind, a, bc, t| match kind {
                    0 => b.x(t), 1 => b.cx(bc, t), 2 => b.ccx(a, bc, t), _ => unreachable!(),
                }).unwrap();
                let ops_fwd = b.rows.len();
                let cfg_b = crate::point_add::ymask::relay::Relay2n1Cfg { back: true, ..cfg_f };
                crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_b, &cache_slice, |kind, a, bc, t| match kind {
                    0 => b.x(t), 1 => b.cx(bc, t), 2 => b.ccx(a, bc, t), _ => unreachable!(),
                }).unwrap();

                let mut hs = Shake256::default();
                hs.update(format!("relay-{n}-{use_cache}").as_bytes());
                let mut xof_sim = hs.finalize_xof();
                let mut sim = Simulator::new(619, 65536, &mut xof_sim);
                let mut st = SimExecState::new();
                let mut init_loan = vec![0u64; loan.len()];
                for (i, &q) in loan.iter().enumerate() {
                    let mut b8 = [0u8; 8];
                    xof.read(&mut b8);
                    init_loan[i] = u64::from_le_bytes(b8);
                    sim.qubits[q as usize] = init_loan[i];
                }
                let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
                let top = U256::from(1u64) << (n - 1);
                let mut init_l = [U256::ZERO; 64];
                let mut init_r = [U256::ZERO; 64];
                for lane in 0..64usize {
                    let mut buf = [0u8; 64];
                    xof.read(&mut buf);
                    let mut lv = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_mask;
                    let mut rv = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) & r_mask;
                    match lane {
                        0 => { lv = top + U256::from(1u64); rv = U256::from(1u64); }
                        1 => { lv = r_mask; rv = r_mask - U256::from(1u64); }
                        2 => { lv = (U256::from(1u64) << (n - 18)) + U256::from(3u64); rv = U256::from(5u64); }
                        3 => { lv = top; rv = top >> 1usize; } // gcd = 2^{n-2}!
                        4 => { lv = top + U256::from(6u64); rv = U256::from(0u64); }
                        _ => {
                            lv |= U256::from(1u64) << (n - 1 - (lane % 16));
                            if rv >= lv { rv %= lv; }
                        }
                    }
                    if rv >= lv && !lv.is_zero() { rv %= lv; }
                    init_l[lane] = lv;
                    init_r[lane] = rv;
                    let m = 1u64 << lane;
                    for j in 0..n {
                        if lv.bit(j) { sim.qubits[l[j] as usize] |= m; }
                        if rv.bit(j) { sim.qubits[r[j] as usize] |= m; }
                    }
                }
                let mut op_buf = Vec::with_capacity(65536);
                for chunk in b.rows.chunks(65536) {
                    op_buf.clear();
                    for &row in chunk { op_buf.push(row_to_op(row)); }
                    sim.apply_chunk(&mut st, op_buf.iter());
                }
                let mut bad = 0usize;
                for lane in 0..64usize {
                    let (mut gl, mut gr) = (U256::ZERO, U256::ZERO);
                    for j in 0..n {
                        if (sim.qubits[l[j] as usize] >> lane) & 1 != 0 { gl.set_bit(j, true); }
                        if (sim.qubits[r[j] as usize] >> lane) & 1 != 0 { gr.set_bit(j, true); }
                    }
                    let r_top_nz = (sim.qubits[r[n] as usize] >> lane) & 1 != 0;
                    if gl != init_l[lane] || gr != init_r[lane] || r_top_nz { bad += 1; }
                }
                let loan_bad = loan.iter().enumerate().filter(|&(i, &q)| sim.qubits[q as usize] != init_loan[i]).count();
                let aux_bad = (sim.qubits[sign as usize] != 0) as usize + (sim.qubits[cache_q as usize] != 0) as usize;
                let ph = sim.phase.count_ones() as usize;
                eprintln!("[M] RELAY_619 n={n:3} cache={use_cache:5}: fwd_ops={ops_fwd:8} bad={bad}/64 loan_bad={loan_bad} aux_bad={aux_bad} ph={ph}");
                assert_eq!((bad, loan_bad, aux_bad, ph), (0, 0, 0, 0), "RELAY_619 n={n} cache={use_cache} FAILED!");
            }
        }
    }

    fn eval_div_619_batch(
        rows: &[Row],
        n: usize,
        c_len: usize,
        n_lo: usize,
        k_shift: usize,
        w_sm: usize,
        seed: &[u8],
        inject_corners: bool,
    ) -> (usize, usize, usize, usize, usize) {
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + c_len) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + c_len) as u16..619u16).collect();
        let p = p_secp();
        let c_secp = U256::from(0x1_0000_03d1u64);
        let top_bit = U256::from(1u64) << (n - 1);
        let top_alo = U256::from(1u64) << n_lo;
        let r_min = U256::from(1u64) << w_sm;
        let _ = k_shift;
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
                        0 => { rv = sm_cut + U256::from(1u64); }  // exact bottom of Walk1 RELAY_S_CAP domain (odd)
                        1 => { rv = sm_cut + U256::from(2u64); }  // bottom 2||r
                        2 => { rv = sm_cut + U256::from(4u64); }  // bottom 4||r
                        3 => { rv = sm_cut + U256::from(8u64); }  // bottom 8||r
                        4 => { rv = sm_cut + U256::from(16u64); } // bottom 16||r
                        5 => { rv = sm_cut + U256::from(32u64); } // bottom 32|r
                        6 => { rv = sm_cut << 1usize; }           // exact power of 2!
                        7 => { rv = (sm_cut << 2usize) + U256::from(1u64); }
                        8 => { rv = (sm_cut << 2usize) + U256::from(2u64); }
                        9 => { rv = (sm_cut << 2usize) + U256::from(4u64); }
                        10 => { rv = (sm_cut << 2usize) + U256::from(8u64); }
                        11 => { rv = (sm_cut << 2usize) + U256::from(16u64); }
                        12 => { rv = (sm_cut << 2usize) + U256::from(32u64); }
                        13 => { rv = (U256::from(1u64) << (n_lo - 4)) + U256::from(3u64); } // A-Lo deep
                        14 => { rv = top_alo - U256::from(1u64); } // exact top of A-Lo
                        15 => { rv = top_alo + U256::from(2u64); } // exact bottom of A-Hi
                        16 => { rv = top_alo + U256::from(3u64); } // odd bottom of A-Hi
                        17..=21 => { rv &= top_alo - U256::from(1u64); } // random A-Lo
                        22..=25 => { rv = (rv & (top_alo - U256::from(1u64))) | top_alo; } // A-Hi lowest band
                        26..=29 => { rv = (rv & ((top_bit >> 2) - U256::from(1u64))) | (top_bit >> 2); }
                        30..=33 => { rv = (rv & ((top_bit >> 1) - U256::from(1u64))) | (top_bit >> 1); }
                        34 => { rv = top_bit + U256::from(15u64); } // B1 t=0
                        35 => { rv = top_bit + U256::from(18u64); } // B1 t=1
                        36 => { rv = top_bit + U256::from(20u64); } // B1 t=2
                        37 => { rv = top_bit + U256::from(24u64); } // B1 t=3
                        38 => { rv = top_bit + U256::from(32u64); } // B1 t=5
                        39 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 t=0
                        40 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(10u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 t=1
                        41 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(12u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 t=2
                        42 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // B3a t=0
                        43 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(22u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // B3a t=1
                        44 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(24u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // B3a t>=2
                        45 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(27u64)); yv = (yv / U256::from(9u64)) * U256::from(9u64); } // B4a
                        46 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(29u64)); yv = (yv / U256::from(17u64)) * U256::from(17u64); } // B5a
                        47 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(37u64)); yv = (yv / U256::from(33u64)) * U256::from(33u64); } // B6+ t=0
                        48 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(40u64)); yv = (yv / U256::from(33u64)) * U256::from(33u64); } // B6+ t=3
                        49 => { rv = U256::from(65u64) * ((top_bit >> 6) + U256::from(43u64)); yv = (yv / U256::from(65u64)) * U256::from(65u64); } // B7+
                        50 => { rv = top_bit + U256::from(12345u64); yv = ((yv >> 1usize) / rv) * rv; } // r'=1
                        51 => { rv = top_bit + U256::from(12346u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 1usize); } // r'=2
                        52 => { rv = top_bit + U256::from(12348u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 2usize); } // r'=4
                        53 => { rv = U256::from(3u64) * ((top_bit / U256::from(3u64)) + U256::from(7u64)); yv = ((yv >> 1usize) / rv) * rv + (rv / U256::from(3u64)); } // r'=3
                        54 => { rv = r_mask; } // 2^n - 1 (top band, odd)
                        55 => { rv = r_mask - U256::from(1u64); } // 2^n - 2 (top band, t=1)
                        56 => { rv = r_mask - U256::from(3u64); } // 2^n - 4 (top band, t=2)
                        57 => { rv = r_mask - U256::from(15u64); } // 2^n - 16 (top band, 16|r)
                        _ => { rv |= top_bit; }
                    }
                }
                if rv >= r_min && rv <= r_mask && yv < p - U256::from(3u64) * rv && yv >= rv * c_secp {
                    if rv >= top_alo && (rv & (top_alo - U256::from(1u64))) < U256::from(2u64) { continue; }
                    if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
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
                if vb < 24 { eprintln!("  [DIV619 n={n}] lane={lane:2} r={:#x} r_ok={} y_ok={} ph={}", exp_r[lane], got_r == exp_r[lane], got_y == exp_out[lane], (sim.phase >> lane) & 1); }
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
    fn test_div_619_n125_cert() {
        let (n, c_len, n_lo, k_shift, w_sm) = (125usize, 123usize, 121usize, 6usize, 116usize);
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + c_len) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + c_len) as u16..619u16).collect();

        let (mut b, sc, n_cl) = emit_div_619_n125(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty I12_619");
        eprintln!("[M] DIV_619_N125(I12) BUILD: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl}", cs.ops, cs.ccx, cs.hmr);
        for &(name, ops, ccx) in &sc {
            eprintln!("    stage {name:20}: ops={ops:10} ccx={ccx:9}");
        }
        assert!(max_q <= 618, "I12_619 max_q={max_q} > 618!");
        let (vb, rb, anc, pd, ph) = eval_div_619_batch(&b.rows, n, c_len, n_lo, k_shift, w_sm, b"div619-n125-clean-v1", true);
        eprintln!("[M] DIV_619_N125(I12) 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={vb}/64 r_bad={rb} anc={anc} pd={pd} ph={ph}", cs.ops, cs.ccx, cs.hmr);
        assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "I12_619 64-shot FAILED!");
        b.x(y_w[0]);
        let (vvb, _, _, _, _) = eval_div_619_batch(&b.rows, n, c_len, n_lo, k_shift, w_sm, b"div619-n125-valpoison", true);
        b.rows.pop();
        eprintln!("[M] DIV_619_N125(I12) VALUE-POISON: val_bad={vvb}/64");
        assert_eq!(vvb, 64);
        let (post_ops, post_ccx, post_max_q) = run_post619_stats(&b.rows);
        eprintln!("[M] DIV_619_N125(I12) POST619: post_ops={post_ops} post_ccx={post_ccx} post_max_q={post_max_q}");
        assert!(post_max_q <= 618);
        drop(b);

        let (bp, _, _) = emit_div_619_n125_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let (pvb, prb, panc, ppd, pph) = eval_div_619_batch(&bp.rows, n, c_len, n_lo, k_shift, w_sm, b"div619-n125-ms1poison", true);
        eprintln!("[M] DIV_619_N125(I12) PHASE-POISON(ms1): val_bad={pvb} ph={pph}/64");
        assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
        assert!(pph > 0);
        drop(bp);

        let (bp2, _, _) = emit_div_619_n125_impl(&r_w, &y_w, &clean_w, &pass_w, 60_000, false, true);
        let (p2vb, p2rb, p2anc, p2pd, p2ph) = eval_div_619_batch(&bp2.rows, n, c_len, n_lo, k_shift, w_sm, b"div619-n125-s6apoison", true);
        eprintln!("[M] DIV_619_N125(I12) PHASE-POISON(s6a): val_bad={p2vb} ph={p2ph}/64");
        assert_eq!((p2vb, p2rb, p2anc, p2pd), (0, 0, 0, 0));
        assert!(p2ph > 0);
    }

    #[test]
    fn test_div_619_n125_4096() {
        let (n, c_len, n_lo, k_shift, w_sm) = (125usize, 123usize, 121usize, 6usize, 116usize);
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + c_len) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + c_len) as u16..619u16).collect();

        let (b, _, n_cl) = emit_div_619_n125(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty I12_619");
        assert!(max_q <= 618);
        let rows_ref: &[Row] = &b.rows;
        let results: Vec<(usize, usize, usize, usize, usize)> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..8usize).map(|tid| {
                s.spawn(move || {
                    let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0usize, 0, 0, 0, 0);
                    for batch in (tid * 8)..((tid + 1) * 8) {
                        let seed = format!("div619-n125-4096-b{batch:02}");
                        let (vb, rb, anc, pd, ph) = eval_div_619_batch(rows_ref, n, c_len, n_lo, k_shift, w_sm, seed.as_bytes(), batch < 4);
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
        eprintln!("[M] DIV_619_N125(I12) 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl} val_bad={tvb}/4096 r_bad={trb} anc={tanc} pd={tpd} ph={tph}", cs.ops, cs.ccx, cs.hmr);
        assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0));
    }

    #[test]
    fn test_fast_gr_top_bits_2_to_6() {
        let all_wires: Vec<u16> = (0..619u16).collect();
        let mut h = Shake256::default();
        h.update(b"fast-gr-top2to6-v1");
        let mut xof = h.finalize_xof();
        for top_bits in 2..=6usize {
            let w = 132usize;
            let m = w - 1 - top_bits;
            let top_val = (1usize << (top_bits - 1)) | ((top_bits * 5) & ((1usize << (top_bits - 1)) - 1));
            let en_q = 0u16;
            let bq_w = 1u16;
            let r_mid: Vec<u16> = (2..(2 + m) as u16).collect();
            let acc: Vec<u16> = (140..(140 + w) as u16).collect();
            let mut b = Builder::new();
            b.opt627 = true;
            // Test all 3 CarryIn620 modes: None (One), Some(bq_w) (Wire), const_one (Zero)!
            {
                let mut va = VirtualAccConst::new(&acc);
                va.dbl(&mut b, &[en_q], &r_mid, top_bits, top_val, None, false, &all_wires);
                va.dbl(&mut b, &[en_q], &r_mid, top_bits, top_val, Some(bq_w), false, &all_wires);
                va.dbl(&mut b, &[en_q], &r_mid, top_bits, top_val, None, true, &all_wires);
                va.finish(&mut b, &[en_q], &all_wires);
            }
            let mut hs = Shake256::default();
            hs.update(format!("gr-t{top_bits}").as_bytes());
            let mut xof_sim = hs.finalize_xof();
            let mut sim = Simulator::new(619, 65536, &mut xof_sim);
            let mut st = SimExecState::new();
            let mut init_dirty = vec![0u64; 619 - 280];
            for i in 0..init_dirty.len() {
                let mut b8 = [0u8; 8];
                xof.read(&mut b8);
                init_dirty[i] = u64::from_le_bytes(b8);
                sim.qubits[280 + i] = init_dirty[i];
            }
            let mut exp_acc = [U256::ZERO; 64];
            let r_lo_mask = (U256::from(1u64) << m) - U256::from(1u64);
            for lane in 0..64usize {
                let mask = 1u64 << lane;
                let en_on = lane < 48;
                if en_on { sim.qubits[en_q as usize] |= mask; }
                let mut buf = [0u8; 64];
                xof.read(&mut buf);
                let rm = U256::from_le_bytes::<32>(buf[0..32].try_into().unwrap()) & r_lo_mask;
                let r_eff = U256::from(1u64) + (rm << 1usize) + (U256::from(top_val as u64) << (1 + m));
                let a0 = U256::from_le_bytes::<32>(buf[32..64].try_into().unwrap()) % r_eff;
                let bbit = (lane & 1) as u64;
                if bbit != 0 { sim.qubits[bq_w as usize] |= mask; }
                for i in 0..m { if rm.bit(i) { sim.qubits[r_mid[i] as usize] |= mask; } }
                for i in 0..w { if a0.bit(i) { sim.qubits[acc[i] as usize] |= mask; } }
                if !en_on {
                    exp_acc[lane] = a0;
                } else {
                    let mut x = (a0 << 1usize) % r_eff;
                    x = ((x << 1usize) + U256::from(bbit)) % r_eff;
                    x = ((x << 1usize) + U256::from(1u64)) % r_eff;
                    exp_acc[lane] = x;
                }
            }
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
                if got != exp_acc[lane] { bad += 1; }
            }
            let db = (0..init_dirty.len()).filter(|&i| sim.qubits[280 + i] != init_dirty[i]).count();
            eprintln!("[M] FAST_GR_1LT top_bits={top_bits} top_val={top_val:#x}: 3step_ops={} ({}/step) bad={bad}/64 dirty={db} ph={}", b.rows.len(), b.rows.len() / 3, sim.phase.count_ones());
            assert_eq!((bad, db, sim.phase.count_ones()), (0, 0, 0));
        }
    }
}
