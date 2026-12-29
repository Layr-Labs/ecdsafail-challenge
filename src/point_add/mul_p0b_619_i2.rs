// =========================================================================
// 11. `Q = 619` `MUL_619` SHARED HELPERS + `I2_619` (`n = 124, C = 122, D = 2`)
// Included inside `div_p0b_620.rs` right after `mul_p0b_619_core.rs`.
// =========================================================================

/// Parametric `M4` band predicate toggle for `Q = 619` (`I2_619`: `n=124, m_hi_start=5, m_bmax=6`;
/// `I10_619`: `n=131, m_hi_start=8, m_bmax=9`).
#[allow(clippy::too_many_arguments)]
fn toggle_m4_band_pred_619(
    b: &mut Builder,
    n: usize,
    m_hi_start: usize,
    m_bmax: usize,
    hi_flag: u16,
    r_reg: &[u16],
    pred: S3bBandPred,
    tgt: u16,
    all_wires: &[u16],
) {
    assert_eq!(r_reg.len(), n + 1);
    let r_rev = |i: usize| r_reg[n - i];
    let mut pos: Vec<u16> = Vec::with_capacity(18);
    let mut neg: Vec<u16> = Vec::with_capacity(18);
    if pred.m_fin >= m_hi_start {
        pos.push(hi_flag);
    }
    if pred.m_fin == m_bmax {
        for j in 1..m_bmax { neg.push(r_reg[j]); }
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

/// Parametric `Q = 619` `A-Lo` (`r < 2^{n_lo}`): 1-control `ymask` on `n_lo in {120, 124}`, `vw = 617`!
#[allow(clippy::too_many_arguments)]
fn emit_mul_619_alo_gen<F: FnMut() -> u16>(
    b: &mut Builder,
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    n_lo: usize,
    mut alloc_bit: F,
    omit_sg1_mutant: bool,
    omit_bit2_mutant: bool,
    omit_sg2_mutant: bool,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = r.len();
    let c_len = clean.len();
    assert_eq!(c_len, n_lo + 2, "emit_mul_619_alo_gen requires clean.len() == n_lo + 2");
    assert_eq!(y_in.len(), 256);
    assert_eq!(n + 256 + c_len + pass.len(), 619);

    let d0_ctrl = pass[0];
    let a_lo = clean[c_len - 1];
    let h0 = clean[n_lo];
    let r_lo = &r[0..n_lo];
    let k_lo = &clean[0..n_lo];
    let mut pass_sub: Vec<u16> = Vec::with_capacity(617 - 257 - 2 * n_lo);
    pass_sub.extend_from_slice(&pass[1..]);
    pass_sub.extend_from_slice(&r[n_lo..n]);
    assert_eq!(pass_sub.len(), 617 - 257 - 2 * n_lo);

    let m_alo_base = alloc_bit();
    for _ in 1..n_lo { let _ = alloc_bit(); }
    let m_bit1 = alloc_bit();
    for _ in 1..n_lo { let _ = alloc_bit(); }
    let m_bit2 = alloc_bit();
    let m_sg1 = alloc_bit();
    let m_sg2 = alloc_bit();

    {
        let p_alo = disjoint_pool(all_wires, &[&r[n_lo..n], &[a_lo]]);
        b.zero_test(&[], &r[n_lo..n], a_lo, &p_alo);
    }

    // Step 1A: M1_0clean on A-Lo (`a_lo == 1`)
    {
        let all_no_alo = all_wires_without(all_wires, &[a_lo, d0_ctrl]);
        let mut sub = Builder::new();
        sub.spare = false;
        sub.opt627 = true;
        emit_m1_0clean_inplace(&mut sub, r_lo, y_in, k_lo, prime, &all_no_alo);
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(b, a_lo, d0_ctrl, &sub.rows);
    }

    // Step 2 + 3: ymask on `n_lo`, 1-control gated on `a_lo`
    let chunks = crate::point_add::ymask::build_ymask_reg_a_chunks_q621(
        r_lo,
        y_in,
        k_lo,
        h0,
        &pass_sub,
        m_alo_base,
        m_bit2,
        m_sg2,
        false,
        omit_sg2_mutant,
    );

    // Step 2: respre on A-Lo -> Hmr(k_lo[0..n_lo] -> m_alo_base)
    {
        let y_lo_m = &y_in[0..n_lo - 1];
        let pool_y = disjoint_pool(all_wires, &[y_lo_m, &[a_lo]]);
        b.reverse(|b| mul_c_inplace_mod2m(b, y_lo_m, &prime.c_naf, &pool_y));
        {
            let pool_cp = disjoint_pool(all_wires, &[r_lo, k_lo, y_lo_m, &[a_lo]]);
            let copy_mask = |b: &mut Builder| {
                for i in 0..(n_lo - 1) {
                    b.mcx_dirty(&[a_lo, r_lo[i + 1], y_lo_m[i]], k_lo[i], &pool_cp);
                }
            };
            copy_mask(b);
            b.dec_dirty(&[], r_lo, None, &pool_cp);
            copy_mask(b);
            b.inc_dirty(&[], r_lo, None, &pool_cp);
        }
        b.reverse(|b| adjust_even_0clean_ctrl(b, &[a_lo], r_lo, k_lo, Some(y_lo_m), true, all_wires));
        mul_c_inplace_mod2m(b, y_lo_m, &prime.c_naf, &pool_y);
    }
    emit_controlled(b, a_lo, d0_ctrl, &chunks.respre_shift);
    b.rows.extend_from_slice(&chunks.respre_outer);
    emit_controlled(b, a_lo, d0_ctrl, &chunks.respre_mid);
    b.rows.extend(chunks.respre_outer.iter().rev().copied());
    for j in 0..n_lo {
        b.hmr(k_lo[j], m_alo_base + j as u16);
    }

    let run_relay_uncontrolled = |b: &mut Builder, reverse: bool| {
        b.x(k_lo[0]);
        b.cx(a_lo, k_lo[0]);
        if !reverse {
            b.rows.extend_from_slice(&chunks.relay_only);
        } else {
            b.rows.extend(chunks.relay_only.iter().rev().copied());
        }
        b.cx(a_lo, k_lo[0]);
        b.x(k_lo[0]);
    };

    let signrec_gated_rows: Vec<Row> = {
        let mut sg_b = Builder::new();
        sg_b.spare = false;
        sg_b.opt627 = true;
        emit_marked_gated1(&mut sg_b, a_lo, d0_ctrl, &chunks.signrec_marked);
        sg_b.rows
    };

    // 3a. inv1
    emit_controlled(b, a_lo, d0_ctrl, &chunks.inv_prelude);
    b.hmr(h0, m_sg1);
    run_relay_uncontrolled(b, false);
    b.rows.extend_from_slice(&signrec_gated_rows);

    // 3b. mask1
    emit_controlled(b, a_lo, d0_ctrl, &chunks.mask1);
    for j in 0..n_lo {
        b.hmr(k_lo[j], m_bit1 + j as u16);
    }

    // 3c. residue_post
    emit_phase_gated1(b, a_lo, d0_ctrl, &chunks.residue_post);
    b.hmr(h0, m_bit2);

    // 3d. inv2
    emit_controlled(b, a_lo, d0_ctrl, &chunks.inv_prelude);
    if !omit_sg1_mutant {
        b.cz_via_dirty(a_lo, h0, m_sg1, d0_ctrl);
    }
    b.hmr(h0, m_sg2);
    run_relay_uncontrolled(b, false);
    b.rows.extend_from_slice(&signrec_gated_rows);

    // 3e. Repay Z(A-Lo & k_lo, m_bit1) + ctrl1(a_lo) mask1_inv_phase
    if !omit_bit2_mutant {
        for j in 0..n_lo {
            b.cz_via_dirty(a_lo, k_lo[j], m_bit1 + j as u16, d0_ctrl);
        }
    }
    emit_controlled1_with_z(b, a_lo, d0_ctrl, &chunks.mask1_inv_phase);

    // 3f. inv3_rev
    b.rows.extend(signrec_gated_rows.iter().rev().copied());
    run_relay_uncontrolled(b, true);
    {
        let d0_p = pass_sub[0];
        if !omit_sg2_mutant {
            b.cz_via_dirty(a_lo, d0_p, m_sg2, d0_ctrl);
        }
        emit_controlled(b, a_lo, d0_ctrl, &chunks.inv3_pre_toggle);
        b.rows.extend(chunks.inv3_pmod.iter().rev().copied());
        emit_controlled(b, a_lo, d0_ctrl, &chunks.inv3_zero_d0);
        if !omit_sg2_mutant {
            b.cz_via_dirty(a_lo, d0_p, m_sg2, d0_ctrl);
        }
        b.rows.extend_from_slice(&chunks.inv3_pmod);
        emit_controlled(b, a_lo, d0_ctrl, &chunks.inv3_pre_toggle);
        let rev_pmod: Vec<Row> = chunks.inv3_pmod.iter().rev().copied().collect();
        emit_controlled(b, a_lo, d0_ctrl, &rev_pmod);
    }

    {
        let p_alo = disjoint_pool(all_wires, &[&r[n_lo..n], &[a_lo]]);
        b.zero_test(&[], &r[n_lo..n], a_lo, &p_alo);
    }
}

/// Parametric `Q = 619` `prep_t012_and_t3_619` (`k_er in 5..=8`, `k_t3 = k_er - 3 in 2..=5`):
/// Uses `acc[0]` (always `1` on `t >= 3`, flipped `1 -> 0` cleanly!) to support up to `k_t3 = 5` (`I10_619`)!
#[allow(clippy::too_many_arguments)]
fn prep_t012_and_t3_619(
    b: &mut Builder,
    en: &[u16],
    acc: &[u16],
    u_hi: &[u16],
    r_rev: &[u16],
    base_clean: &[u16],
    k_er: usize,
    solve_t3_here: bool,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let k_fin = acc.len();
    let l_hi = u_hi.len();
    assert!((5..=8).contains(&k_er));
    assert_eq!(r_rev.len(), k_fin);
    assert_eq!(l_hi, k_fin - 1 - k_er);
    assert!(base_clean.len() >= 2);
    let k_t3 = k_er - 3; // 2..=5

    // ---- (a) t >= 3 (`8 | r'`) ----
    {
        for z in 0..3 { b.x(r_rev[z]); }
        let mut cc_3: Vec<u16> = Vec::with_capacity(en.len() + 3);
        cc_3.extend_from_slice(en);
        for z in 0..3 { cc_3.push(r_rev[z]); }
        let g_3 = base_clean[0];
        let p_g = disjoint_pool(all_wires, &[&cc_3, &[g_3]]);
        b.mcx_dirty(&cc_3, g_3, &p_g);
        for z in 0..3 { b.x(r_rev[z]); }

        let mut en_3: Vec<u16> = Vec::with_capacity(en.len() + 1);
        en_3.extend_from_slice(en);
        en_3.push(g_3);

        // Flip `acc[0]` (`1 -> 0` on `t >= 3`!) so we have up to 5 clean wires `[r_rev[0], r_rev[1], r_rev[2], base_clean[1], acc[0]]`!
        let p_a0 = disjoint_pool(all_wires, &[&en_3, &[acc[0]]]);
        b.mcx_dirty(&en_3, acc[0], &p_a0);
        let cand5 = [r_rev[0], r_rev[1], r_rev[2], base_clean[1], acc[0]];
        let tmp_t3: &[u16] = &cand5[0..k_t3];

        let acc_8 = &acc[3..k_fin];
        let r_8 = &r_rev[3..k_fin];
        let m_8 = &r_rev[3..k_fin - 1];
        let w_8 = k_fin - 3;

        // Extract `u_pos[3..k_er]` parity bits using `C^{-1} mod 256 = 49 = 1 + 16 + 32` without reading `acc[0]` (implicit `1`)!
        // `W_1 * 49 mod 2^{k_er} = W_1 + (W_1[1..k_er-4] << 5) + 16 + (W_1[1..k_er-5] << 6) + 32`!
        {
            let p_m = disjoint_pool(all_wires, &[&acc[1..k_er], &en_3]);
            if k_er >= 6 {
                b.ttk_ctrl_add(&en_3, &acc[1..k_er - 4], &acc[5..k_er], None, &p_m);
            }
            if k_er >= 7 {
                b.ttk_ctrl_add(&en_3, &acc[1..k_er - 5], &acc[6..k_er], None, &p_m);
            }
            if k_er >= 5 {
                b.inc_dirty(&en_3, &acc[4..k_er], None, &p_m);
            }
            if k_er >= 6 {
                b.inc_dirty(&en_3, &acc[5..k_er], None, &p_m);
            }

            let pool = disjoint_pool(all_wires, &[&acc[3..k_er], &r_8[0..k_t3], tmp_t3, &en_3]);
            for b_idx in 0..k_t3 {
                for z in 0..=b_idx { b.x(r_8[z]); }
                let mut cc = Vec::with_capacity(en_3.len() + b_idx + 2);
                cc.extend_from_slice(&en_3);
                for z in 0..=b_idx { cc.push(r_8[z]); }
                cc.push(acc[3 + b_idx]);
                b.mcx_dirty(&cc, tmp_t3[b_idx], &pool);
                for z in 0..=b_idx { b.x(r_8[z]); }
            }

            if k_er >= 6 {
                b.dec_dirty(&en_3, &acc[5..k_er], None, &p_m);
            }
            if k_er >= 5 {
                b.dec_dirty(&en_3, &acc[4..k_er], None, &p_m);
            }
            if k_er >= 7 {
                b.ttk_ctrl_sub(&en_3, &acc[1..k_er - 5], &acc[6..k_er], None, &p_m);
            }
            if k_er >= 6 {
                b.ttk_ctrl_sub(&en_3, &acc[1..k_er - 4], &acc[5..k_er], None, &p_m);
            }
        }

        let mut u_hi3: Vec<u16> = Vec::with_capacity(w_8 - 1);
        u_hi3.extend_from_slice(tmp_t3);
        u_hi3.extend_from_slice(u_hi);
        assert_eq!(u_hi3.len(), w_8 - 1);
        b.reverse(|b| horner_even_eighth_top1_ctrl(b, &en_3, acc_8, &u_hi3, acc[1], acc[2], m_8, prime, all_wires));
        {
            let mut va = VirtualAcc::new(acc_8);
            for _ in 0..(w_8 - 1) { va.dbl_top1(b, &en_3, m_8, None, all_wires); }
            va.finish(b, &en_3, all_wires);
        }
        for s_t in 0..k_t3 {
            for z in 0..=s_t { b.x(m_8[z]); }
            let mut cc = Vec::with_capacity(en_3.len() + s_t + 1);
            cc.extend_from_slice(&en_3);
            for z in 0..=s_t { cc.push(m_8[z]); }
            b.reverse(|b| super::div_622::double_mod_even_iron_safe_top1(b, &cc, &acc_8[s_t + 1..], &m_8[s_t + 1..], None, acc_8[s_t], all_wires));
            for z in 0..=s_t { b.x(m_8[z]); }
        }
        negate_mod_0clean_top1(b, &en_3, acc_8, m_8, all_wires);
        // Always park parity bits `tmp_t3[0..min(v_2(r_8), k_t3)]` into zero `acc_8[0..min(v_2(r_8), k_t3)]` so `tmp_t3 === 0`!
        let _ = solve_t3_here;
        for b_idx in 0..k_t3 {
            for z in 0..=b_idx { b.x(r_8[z]); }
            let mut cc = Vec::with_capacity(en_3.len() + b_idx + 1);
            cc.extend_from_slice(&en_3);
            for z in 0..=b_idx { cc.push(r_8[z]); }
            mcswap(b, &cc, tmp_t3[b_idx], acc_8[b_idx], all_wires);
            for z in 0..=b_idx { b.x(r_8[z]); }
        }
        // Restore `acc[0]: 0 -> 1` on `t >= 3`!
        b.mcx_dirty(&en_3, acc[0], &p_a0);

        for z in 0..3 { b.x(r_rev[z]); }
        b.mcx_dirty(&cc_3, g_3, &p_g);
        for z in 0..3 { b.x(r_rev[z]); }
    }

    // ---- (b) t in {0, 1, 2}: fast odd-only top-1 Horner prep ----
    for t in 0..=2usize {
        for z in 0..t { b.x(r_rev[z]); }
        let mut cc_t: Vec<u16> = Vec::with_capacity(en.len() + t + 1);
        cc_t.extend_from_slice(en);
        for z in 0..=t { cc_t.push(r_rev[z]); }
        let unk_bits = k_er - t;
        let acc_t = &acc[t..k_fin];
        let m_odd = &r_rev[t..k_fin - 1];
        let z_lo_t = &acc[0..t];
        {
            let mut va = VirtualAcc::new(acc_t);
            if t > 0 {
                for _ in 0..256 { va.hlv_odd_top1(b, &cc_t, m_odd, None, false, all_wires); }
                for bit_pos in (0..256usize).rev() {
                    va.dbl_odd_top1(b, &cc_t, m_odd, None, false, all_wires);
                    for j in 0..t {
                        let mut c_zj = Vec::with_capacity(cc_t.len() + 1);
                        c_zj.extend_from_slice(&cc_t);
                        c_zj.push(z_lo_t[j]);
                        if bit_pos == 256 - t + j {
                            va.add1_odd_top1(b, &c_zj, m_odd, all_wires);
                        }
                        if bit_pos == 32 - t + j || bit_pos == 10 - t + j || bit_pos == 4 - t + j {
                            va.sub1_odd_top1(b, &c_zj, m_odd, all_wires);
                        }
                        if bit_pos == 6 - t + j {
                            va.add1_odd_top1(b, &c_zj, m_odd, all_wires);
                        }
                    }
                }
            }
            for _ in 0..unk_bits { va.hlv_odd_top1(b, &cc_t, m_odd, None, false, all_wires); }
            va.finish(b, &cc_t, all_wires);
        }
        b.reverse(|b| short_naf_odd_only_top1_fast(b, &cc_t, acc_t, u_hi, m_odd, all_wires));
        {
            let mut va = VirtualAcc::new(acc_t);
            for _ in 0..(l_hi + unk_bits) { va.dbl_odd_top1(b, &cc_t, m_odd, None, false, all_wires); }
            va.finish(b, &cc_t, all_wires);
        }
        negate_mod_0clean_top1(b, &cc_t, acc_t, m_odd, all_wires);
        if t >= 1 {
            let p_a0 = disjoint_pool(all_wires, &[&cc_t, &[acc[0]]]);
            b.mcx_dirty(&cc_t, acc[0], &p_a0);
        }
        for z in 0..t { b.x(r_rev[z]); }
    }
}

/// Merged Half-PP `t >= 3` solver on `(acc, r_in)` (`is_top1 = false`, `k_t3 = k_er - 3 in 2..=5`, `r_in >= 2^{m_cut}`):
/// Latches `g_t3 = g_flag` (`=== 0` globally!), uses `[r_in[0..3], en[0], acc[0]]` (`acc[0]` flipped `1 -> 0` when `k_t3 == 5`!).
#[allow(clippy::too_many_arguments)]
fn solve_t3_merged_halfpp_619(
    b: &mut Builder,
    en: &[u16],
    acc: &[u16],
    r_in: &[u16],
    k_er: usize,
    m_cut: usize,
    g_flag: u16,
    extra_z: Option<u16>,
    all_wires: &[u16],
) {
    assert!(!en.is_empty() && r_in.len() == acc.len());
    let k_t3 = k_er - 3;
    assert!((2..=5).contains(&k_t3));
    for z in 0..3 { b.x(r_in[z]); }
    let mut cc_3 = Vec::with_capacity(en.len() + 3);
    cc_3.extend_from_slice(en);
    for z in 0..3 { cc_3.push(r_in[z]); }
    let p_g = disjoint_pool(all_wires, &[&cc_3, &[g_flag]]);
    b.mcx_dirty(&cc_3, g_flag, &p_g);
    for z in 0..3 { b.x(r_in[z]); }

    let mut z_dst: Vec<u16> = Vec::with_capacity(k_t3);
    z_dst.push(r_in[0]);
    z_dst.push(r_in[1]);
    if k_t3 >= 3 { z_dst.push(r_in[2]); }
    let mut flip_en0 = false;
    if k_t3 >= 4 {
        if let Some(ez) = extra_z {
            assert!(!acc.contains(&ez) && !r_in.contains(&ez) && ez != g_flag);
            z_dst.push(ez);
        } else {
            let ew = en[0];
            assert!(!acc.contains(&ew) && !r_in.contains(&ew) && ew != g_flag);
            b.cx(g_flag, ew);
            flip_en0 = true;
            z_dst.push(ew);
        }
    }
    let flip_a0 = k_t3 >= 5;
    if flip_a0 {
        b.cx(g_flag, acc[0]); // acc[0] == u_pos[0] == 1 on t >= 3!
        z_dst.push(acc[0]);
    }
    assert_eq!(z_dst.len(), k_t3);

    let acc_8 = &acc[3..];
    let r_8 = &r_in[3..];
    for b_idx in 0..k_t3 {
        for z in 0..=b_idx { b.x(r_8[z]); }
        let mut cc = Vec::with_capacity(1 + b_idx + 1);
        cc.push(g_flag);
        for z in 0..=b_idx { cc.push(r_8[z]); }
        mcswap(b, &cc, acc_8[b_idx], z_dst[b_idx], all_wires);
        for z in 0..=b_idx { b.x(r_8[z]); }
    }
    // `r_8 >= 2^{m_cut - 3}`, so for all `t_8 < k_t3`, `r_odd >= 2^{(m_cut - 3) - (k_t3 - 1)} = 2^{m_cut - k_er + 1}`!
    run_shared_pingpong_halfpp_gen(b, &[g_flag], acc_8, r_8, false, k_t3, m_cut + 1 - k_er, &z_dst, all_wires);
    for i in 0..k_t3 {
        mcswap(b, &[g_flag], z_dst[i], acc_8[i], all_wires);
    }
    if flip_a0 { b.cx(g_flag, acc[0]); }
    if flip_en0 { b.cx(g_flag, en[0]); }

    for z in 0..3 { b.x(r_in[z]); }
    b.mcx_dirty(&cc_3, g_flag, &p_g);
    for z in 0..3 { b.x(r_in[z]); }
}

/// Parametric 1-control `t in {0, 1, 2}` Half-PP solver with `fast_echo_inv_halfpp`!
#[allow(clippy::too_many_arguments)]
fn solve_t012_halfpp_619(
    b: &mut Builder,
    en: &[u16],
    acc: &[u16],
    r_in: &[u16],
    k_er: usize,
    mode_t0: HalfPpOddMode,
    g_flag: u16,
    extra_tmp: &[u16],
    all_wires: &[u16],
) {
    assert!(!en.is_empty() && (5..=8).contains(&k_er));
    let is_top1 = matches!(mode_t0, HalfPpOddMode::Top1);
    assert_eq!(r_in.len(), if is_top1 { acc.len() - 1 } else { acc.len() });
    for &ew in en {
        assert!(!acc.contains(&ew) && !r_in.contains(&ew) && ew != g_flag && !extra_tmp.contains(&ew));
    }
    let mode_for_t = |t: usize| match mode_t0 {
        HalfPpOddMode::Top1 => HalfPpOddMode::Top1,
        HalfPpOddMode::Sh1 => HalfPpOddMode::Sh1,
        HalfPpOddMode::ConstM(m0) => HalfPpOddMode::ConstM(m0 - t),
    };

    // ---- (1) t == 2 (`!r_in[0], !r_in[1], r_in[2]`, `k_er - 2` unknown bits) ----
    {
        let n_unk = k_er - 2;
        b.x(r_in[0]); b.x(r_in[1]);
        let mut cc_2 = Vec::with_capacity(en.len() + 3);
        cc_2.extend_from_slice(en);
        cc_2.push(r_in[0]); cc_2.push(r_in[1]); cc_2.push(r_in[2]);
        let p_f2 = disjoint_pool(all_wires, &[&cc_2, &[g_flag]]);
        b.mcx_dirty(&cc_2, g_flag, &p_f2);
        b.x(r_in[0]); b.x(r_in[1]);

        b.cx(g_flag, r_in[2]);
        let mut z_rec: Vec<u16> = Vec::with_capacity(n_unk);
        for &w in &[acc[0], r_in[0], r_in[1], r_in[2]] {
            if z_rec.len() < n_unk { z_rec.push(w); }
        }
        for &tw in extra_tmp {
            if z_rec.len() < n_unk { z_rec.push(tw); }
        }
        let mut flipped_en: Vec<u16> = Vec::with_capacity(en.len());
        for &ew in en {
            if z_rec.len() < n_unk {
                b.cx(g_flag, ew);
                flipped_en.push(ew);
                z_rec.push(ew);
            }
        }
        solve_single_t_odd_halfpp_gen(b, &[g_flag], &acc[2..], &r_in[3..], mode_for_t(2), n_unk, &z_rec, all_wires);
        for &ew in &flipped_en { b.cx(g_flag, ew); }
        b.cx(g_flag, r_in[2]);
        b.cx(g_flag, acc[0]); // restore acc[0] = u_pos[0] = 1

        b.x(r_in[0]); b.x(r_in[1]);
        b.mcx_dirty(&cc_2, g_flag, &p_f2);
        b.x(r_in[0]); b.x(r_in[1]);
    }

    // ---- (2) t == 1 (`!r_in[0], r_in[1]`, `k_er - 1` unknown bits) ----
    {
        let n_unk = k_er - 1;
        b.x(r_in[0]);
        let mut cc_1 = Vec::with_capacity(en.len() + 2);
        cc_1.extend_from_slice(en);
        cc_1.push(r_in[0]); cc_1.push(r_in[1]);
        let p_f1 = disjoint_pool(all_wires, &[&cc_1, &[g_flag]]);
        b.mcx_dirty(&cc_1, g_flag, &p_f1);
        b.x(r_in[0]);

        b.cx(g_flag, r_in[1]);
        let mut z_rec: Vec<u16> = Vec::with_capacity(n_unk);
        for &w in &[acc[0], r_in[0], r_in[1]] {
            if z_rec.len() < n_unk { z_rec.push(w); }
        }
        for &tw in extra_tmp {
            if z_rec.len() < n_unk { z_rec.push(tw); }
        }
        let mut flipped_en: Vec<u16> = Vec::with_capacity(en.len());
        for &ew in en {
            if z_rec.len() < n_unk {
                b.cx(g_flag, ew);
                flipped_en.push(ew);
                z_rec.push(ew);
            }
        }
        solve_single_t_odd_halfpp_gen(b, &[g_flag], &acc[1..], &r_in[2..], mode_for_t(1), n_unk, &z_rec, all_wires);
        for &ew in &flipped_en { b.cx(g_flag, ew); }
        b.cx(g_flag, r_in[1]);
        b.cx(g_flag, acc[0]); // restore acc[0] = u_pos[0] = 1

        b.x(r_in[0]);
        b.mcx_dirty(&cc_1, g_flag, &p_f1);
        b.x(r_in[0]);
    }

    // ---- (3) t == 0 (`r_in[0] == 1`, `k_er` unknown bits) ----
    {
        let n_unk = k_er;
        let mut cc_0 = Vec::with_capacity(en.len() + 1);
        cc_0.extend_from_slice(en);
        cc_0.push(r_in[0]);
        let p_f0 = disjoint_pool(all_wires, &[&cc_0, &[g_flag]]);
        b.mcx_dirty(&cc_0, g_flag, &p_f0);

        b.cx(g_flag, r_in[0]);
        let mut z_rec: Vec<u16> = Vec::with_capacity(n_unk);
        z_rec.push(r_in[0]);
        for &tw in extra_tmp {
            if z_rec.len() < n_unk { z_rec.push(tw); }
        }
        let mut flipped_en: Vec<u16> = Vec::with_capacity(en.len());
        for &ew in en {
            if z_rec.len() < n_unk {
                b.cx(g_flag, ew);
                flipped_en.push(ew);
                z_rec.push(ew);
            }
        }
        solve_single_t_odd_halfpp_gen(b, &[g_flag], acc, &r_in[1..], mode_for_t(0), n_unk, &z_rec, all_wires);
        for &ew in &flipped_en { b.cx(g_flag, ew); }
        b.cx(g_flag, r_in[0]);

        b.mcx_dirty(&cc_0, g_flag, &p_f0);
    }
}

// =========================================================================
// `I2_619` (`MUL_619` `n = 124, C = 122, D = 2, pass = 117, n_lo = 120, k_shift = 6, k_er = 5`)
// =========================================================================

fn m1_band_specs_619_n124() -> Vec<M1BandSpec620> {
    vec![
        // t = 0 (4 bands: w_eff = 122, 123, 124)
        M1BandSpec620 { t_shift: 0, hi_zero_bits: 2, top_bits: 0, top_val: 0 },
        M1BandSpec620 { t_shift: 0, hi_zero_bits: 1, top_bits: 1, top_val: 1 },
        M1BandSpec620 { t_shift: 0, hi_zero_bits: 0, top_bits: 2, top_val: 2 },
        M1BandSpec620 { t_shift: 0, hi_zero_bits: 0, top_bits: 2, top_val: 3 },
        // t = 1 (2 bands: w_eff = 122, 123)
        M1BandSpec620 { t_shift: 1, hi_zero_bits: 1, top_bits: 0, top_val: 0 },
        M1BandSpec620 { t_shift: 1, hi_zero_bits: 0, top_bits: 1, top_val: 1 },
        // t >= 2 (`4 | r`, 1 band: w_eff = 122)
        M1BandSpec620 { t_shift: 2, hi_zero_bits: 0, top_bits: 0, top_val: 0 },
    ]
}

fn toggle_m1_band_619_n124(b: &mut Builder, r_w: &[u16], spec: M1BandSpec620, tgt: u16, all_wires: &[u16]) {
    let n = r_w.len();
    debug_assert_eq!(n, 124);
    let n_eff = n - spec.hi_zero_bits;
    let top_start = n_eff - spec.top_bits;
    let need_ge120 = spec.top_bits == 0;
    let t_zeros = spec.t_shift.min(2);
    for z in 0..t_zeros { b.x(r_w[z]); }
    for j in 0..spec.top_bits {
        if (spec.top_val >> j) & 1 == 0 { b.x(r_w[top_start + j]); }
    }
    for j in n_eff..n { b.x(r_w[j]); }

    let mut pred = Vec::with_capacity(8);
    for z in 0..t_zeros { pred.push(r_w[z]); }
    if spec.t_shift < 2 { pred.push(r_w[spec.t_shift]); }
    for j in 0..spec.top_bits { pred.push(r_w[top_start + j]); }
    for j in n_eff..n { pred.push(r_w[j]); }

    if !need_ge120 {
        let pool = disjoint_pool(all_wires, &[&pred, &[tgt]]);
        b.mcx_dirty(&pred, tgt, &pool);
    } else {
        let pool = disjoint_pool(all_wires, &[&pred, &r_w[120..n_eff], &[tgt]]);
        b.mcx_dirty(&pred, tgt, &pool);
        b.zero_test(&pred, &r_w[120..n_eff], tgt, &pool);
    }

    for j in n_eff..n { b.x(r_w[j]); }
    for j in 0..spec.top_bits {
        if (spec.top_val >> j) & 1 == 0 { b.x(r_w[top_start + j]); }
    }
    for z in 0..t_zeros { b.x(r_w[z]); }
}

fn emit_m1_619_hi_n124<F: FnMut() -> u16>(
    b: &mut Builder,
    r_w: &[u16],
    y: &[u16],
    clean: &[u16],
    d0_ctrl: u16,
    mut alloc_bit: F,
    all_wires: &[u16],
) -> M1Receipt620 {
    let n = r_w.len();
    assert_eq!(n, 124);
    assert_eq!(y.len(), 256);
    assert_eq!(clean.len(), 122);
    let g_band = clean[0];
    let mut hi_bits: Vec<(M1BandSpec620, usize, u16)> = Vec::new();
    let c_u128 = 0x1_0000_03d1u128;

    for spec in m1_band_specs_619_n124() {
        if spec.t_shift < 2 {
            let n_eff = n - spec.hi_zero_bits;
            let top_start = n_eff - spec.top_bits;
            let w_eff = n_eff - spec.t_shift;
            toggle_m1_band_619_n124(b, r_w, spec, g_band, all_wires);
            b.cx(g_band, r_w[spec.t_shift]);
            if spec.top_val > 0 {
                for j in 0..spec.top_bits {
                    if (spec.top_val >> j) & 1 != 0 {
                        b.cx(g_band, r_w[top_start + j]);
                    }
                }
            }
            let r_mid = &r_w[spec.t_shift + 1..top_start];
            let mut b_w: Vec<u16> = Vec::with_capacity(w_eff - 121);
            b_w.push(r_w[spec.t_shift]);
            for j in 0..spec.top_bits {
                if 121 + b_w.len() < w_eff { b_w.push(r_w[top_start + j]); }
            }
            for j in n_eff..n {
                if 121 + b_w.len() < w_eff { b_w.push(r_w[j]); }
            }
            for z in 0..spec.t_shift {
                if 121 + b_w.len() < w_eff { b_w.push(r_w[z]); }
            }
            assert_eq!(121 + b_w.len(), w_eff);
            let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
            rem.extend_from_slice(&clean[1..122]);
            rem.extend_from_slice(&b_w);
            let eff_top_bits = if spec.top_val > 0 { spec.top_bits } else { 0 };
            assert_eq!(rem.len(), 1 + r_mid.len() + eff_top_bits);

            let en = [g_band];
            let y_lo = &y[0..spec.t_shift];
            let y_hi = &y[spec.t_shift..256];
            b.reverse(|b| {
                for sh in 0..64usize {
                    if (c_u128 >> sh) & 1 != 0 {
                        ctrl_asym_sub_0clean(b, &en, &rem, y_hi, sh, None, all_wires);
                    }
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
                    for &yj in y_rot.iter().rev() {
                        va.step_div(b, &en, r_mid, eff_top_bits, spec.top_val, yj, all_wires);
                    }
                    va.finish(b, &en, all_wires);
                }
                if spec.t_shift > 0 {
                    let p_ry = disjoint_pool(all_wires, &[y, &en]);
                    b.rot_right(&en, y, spec.t_shift, &p_ry);
                }
            });

            let m120 = alloc_bit();
            b.hmr(clean[121], m120);
            hi_bits.push((spec, 120 + spec.t_shift, m120));
            for (idx, &bw) in b_w.iter().enumerate() {
                let mb = alloc_bit();
                b.cswap(g_band, clean[121], bw);
                b.hmr(clean[121], mb);
                hi_bits.push((spec, 121 + idx + spec.t_shift, mb));
            }

            if spec.top_val > 0 {
                for j in 0..spec.top_bits {
                    if (spec.top_val >> j) & 1 != 0 {
                        b.cx(g_band, r_w[top_start + j]);
                    }
                }
            }
            b.cx(g_band, r_w[spec.t_shift]);
            toggle_m1_band_619_n124(b, r_w, spec, g_band, all_wires);
        } else {
            // 4 | r && r >= 2^{120}:
            toggle_m1_band_619_n124(b, r_w, spec, g_band, all_wires);
            let r_4 = &r_w[2..n]; // 122 wires
            let mut rem: Vec<u16> = Vec::with_capacity(122);
            rem.extend_from_slice(&clean[1..122]);
            rem.push(r_w[0]);
            let all_no_g = all_wires_without(all_wires, &[g_band, d0_ctrl]);
            let mut sub = Builder::new();
            sub.opt627 = true;
            let y_hi2 = &y[2..256];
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
            sub.reverse(|s| {
                for sh in 0..64usize {
                    if (c_u128 >> sh) & 1 != 0 {
                        asym_0fire_no_ov(s, &rem, y_hi2, sh, true, &all_no_g);
                    }
                }
                add_ylo_c2(s, y_hi2, true);
                let mut y_rot: Vec<u16> = Vec::with_capacity(256);
                y_rot.extend_from_slice(y_hi2);
                y_rot.extend_from_slice(&y[0..2]);
                let mut k_cur = rem.clone();
                divide_reduced_0clean(s, r_4, &mut y_rot, &mut k_cur);
                let mut cur = Vec::with_capacity(256 + rem.len());
                cur.extend_from_slice(&y_rot);
                cur.extend_from_slice(&k_cur);
                let mut tgt = Vec::with_capacity(256 + rem.len());
                tgt.extend_from_slice(y);
                tgt.extend_from_slice(&rem);
                emit_perm_swaps(s, &cur, &tgt);
            });
            crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
            emit_controlled(b, g_band, d0_ctrl, &sub.rows);

            let m120 = alloc_bit();
            b.hmr(clean[121], m120);
            hi_bits.push((spec, 122, m120));
            let m121 = alloc_bit();
            b.cswap(g_band, clean[121], r_w[0]);
            b.hmr(clean[121], m121);
            hi_bits.push((spec, 123, m121));

            toggle_m1_band_619_n124(b, r_w, spec, g_band, all_wires);
        }
    }

    let mut m_k_lo: Vec<u16> = Vec::with_capacity(120);
    for j in 0..120usize {
        let mb = alloc_bit();
        b.hmr(clean[1 + j], mb);
        m_k_lo.push(mb);
    }
    M1Receipt620 { m_k_lo, hi_bits }
}

pub fn emit_mul_619_n124(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_mul_619_n124_impl(r, y_in, clean, pass, bit0, false, false)
}

pub fn emit_mul_619_n124_poison(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_mul_619_n124_impl(r, y_in, clean, pass, bit0, true, false)
}

fn emit_mul_619_n124_impl(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    omit_m1_phase_mutant: bool,
    omit_m4_phase_mutant: bool,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    let n = r.len();
    assert_eq!(n, 124);
    assert_eq!(y_in.len(), 256);
    assert_eq!(clean.len(), 122);
    assert_eq!(pass.len(), 117);
    let width = 619usize;
    let n_lo = 120usize;
    let k_shift = 6usize;
    let k_er = 5usize;
    {
        let mut lanes: Vec<u16> = Vec::with_capacity(width);
        lanes.extend_from_slice(r);
        lanes.extend_from_slice(y_in);
        lanes.extend_from_slice(clean);
        lanes.extend_from_slice(pass);
        lanes.sort_unstable();
        assert!(lanes.iter().copied().eq(0..width as u16), "emit_mul_619_n124 requires bijection on 0..619");
    }

    let prime = PrimeSpec::secp256k1();
    let d0_ctrl = pass[0];
    let mut next_bit = bit0;
    let mut alloc_bit = || -> u16 {
        let bt = next_bit;
        next_bit += 1;
        bt
    };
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

    // ---- STAGE 1B: `M1_619_Hi_n124` (`r >= 2^{120}`, 7 bands) ----
    let m1_rec = emit_m1_619_hi_n124(&mut b, r, y_in, clean, d0_ctrl, &mut alloc_bit, &all_wires);
    mark_stage("S1B_M1_Hi", &mut b.rows, &mut prev_len);

    // ---- STAGES 1A + 2 + 3: `A-Lo` (`64 <= r < 2^{120}`, `n_lo = 120`, 1-control `ymask`) ----
    emit_mul_619_alo_gen(&mut b, r, y_in, clean, pass, n_lo, &mut alloc_bit, false, false, false, &prime, &all_wires);
    mark_stage("S1A_S2_S3_ALo", &mut b.rows, &mut prev_len);

    // ---- STAGE 4: Unified Repayment on `A-Hi U B` (`r >= 2^{120}`) ----
    let l_lo: Vec<u16> = r.to_vec();
    let mut y_div: Vec<u16> = y_in.to_vec();
    let mut r_lo: Vec<u16> = clean.to_vec();
    let div_start = b.rows.len();
    let [r_top, sign, l_top, hi] = divide_reduced_619(&mut b, &l_lo, &mut y_div, &mut r_lo, k_shift);
    let div_end = b.rows.len();
    let y_orig_250 = y_div;
    assert_eq!(y_orig_250.len(), 250);
    assert_eq!(r_lo.len(), n);
    {
        let p_hi = disjoint_pool(&all_wires, &[&l_lo[120..124], &[hi]]);
        b.x(hi);
        b.zero_test(&[], &l_lo[120..124], hi, &p_hi);
    }
    mark_stage("S4_P0a_Fwd", &mut b.rows, &mut prev_len);

    let mut r_reg: Vec<u16> = Vec::with_capacity(n + 1);
    r_reg.extend_from_slice(&r_lo);
    r_reg.push(r_top);

    let walk1_start = b.rows.len();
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
        }).expect("I2_619 Walk1");
    }
    let walk1_end = b.rows.len();
    mark_stage("S4_Walk1_Fwd", &mut b.rows, &mut prev_len);

    let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect();
    let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect();
    let y_clean_114: &[u16] = &y_orig_250[136..250];
    let g_band = l_top;
    let mut m4_repay: Vec<M4RepayEntry> = Vec::new();

    let toggle_pred = |b: &mut Builder, pred: S3bBandPred, tgt: u16| {
        toggle_m4_band_pred_619(b, n, 5, 6, hi, &r_reg, pred, tgt, &all_wires);
    };

    // Free `l_lo[0]` on `B1..B4a` ONCE before `S4_Fwd`!
    for m_fin in 1..=4usize {
        let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_pred(&mut b, pred_m, g_band);
        if m_fin == 1 {
            b.cx(g_band, l_lo[0]);
        } else {
            let y_ex_g = y_orig_250[131 + m_fin];
            let p_g = disjoint_pool(&all_wires, &[&l_lo[1..m_fin], &[g_band, r_reg[0], l_lo[0], y_ex_g]]);
            b.zero_test(&[g_band], &l_lo[1..m_fin], r_reg[0], &p_g);
            b.cx(r_reg[0], l_lo[0]);
            b.x(r_reg[0]);
            mcswap(&mut b, &[g_band, r_reg[0]], l_lo[0], y_ex_g, &all_wires);
            b.x(r_reg[0]);
            b.zero_test(&[g_band], &l_lo[1..m_fin], r_reg[0], &p_g);
        }
        toggle_pred(&mut b, pred_m, g_band);
    }

    // ---- S4_Fwd: B1 -> B2 -> B3a ----
    for m_fin in 1..=3usize {
        let k_fin = n + 1 - m_fin; // 124, 123, 122
        let mut y_save: Vec<u16> = Vec::with_capacity(k_fin - 6);
        y_save.extend_from_slice(y_clean_114);
        y_save.push(hi);
        y_save.extend_from_slice(&y_orig_250[132 + m_fin..136]);
        assert_eq!(y_save.len(), k_fin - 6);

        // (a) t == 0 (odd r'): 4 bands total (`m=1: 2; m=2: 1; m=3: 1`)
        let use_top1_wire = m_fin <= 2;
        let top_bits_t0 = if use_top1_wire { 2 - m_fin } else { 0 };
        let top_start_t0 = k_fin - 1 - top_bits_t0;
        for tv in 0..(1usize << top_bits_t0) {
            let pred = S3bBandPred { m_fin, t_mode: 0, top_bits: top_bits_t0, top_val: tv };
            toggle_pred(&mut b, pred, g_band);
            b.cx(g_band, hi);
            b.cx(g_band, r_rev_hi[0]);
            if use_top1_wire { b.cx(g_band, r_reg[m_fin]); }
            for j in 0..top_bits_t0 {
                if (tv >> j) & 1 != 0 { b.cx(g_band, r_rev_hi[top_start_t0 + j]); }
            }
            let mut aux3: Vec<u16> = Vec::with_capacity(3);
            for j in 1..m_fin { aux3.push(r_reg[j]); }
            aux3.push(r_rev_hi[0]);
            if use_top1_wire { aux3.push(r_reg[m_fin]); }
            for j in 0..top_bits_t0 { aux3.push(r_rev_hi[top_start_t0 + j]); }
            assert_eq!(aux3.len(), 3);

            let mut rem: Vec<u16> = Vec::with_capacity(k_fin);
            rem.push(r_reg[0]); // 0 after swap
            rem.push(l_lo[0]);  // sign_W1
            rem.extend_from_slice(&aux3); // u_pos[2..5]
            rem.extend_from_slice(&y_save); // u_pos[5..k_fin-1]
            rem.push(l_rev_hi[0]); // consumed u_pos[0]
            assert_eq!(rem.len(), k_fin);

            let r_mid = &r_rev_hi[1..top_start_t0];
            let eff_tb = top_bits_t0 + 1;
            let eff_tv = tv | (1usize << top_bits_t0);
            let en = [g_band];
            horner_consume_1lsb_const_r_odd(&mut b, &en, &rem, &l_rev_hi[1..k_fin - 1], r_mid, eff_tb, eff_tv, &all_wires);
            negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, eff_tb, eff_tv, &all_wires);
            let m_u1 = alloc_bit();
            b.cswap(g_band, rem[0], l_rev_hi[1]);
            b.hmr(rem[0], m_u1);
            b.cswap(g_band, rem[0], l_rev_hi[1]);
            m4_repay.push(M4RepayEntry { pred, u_idx: 1, m_bit: m_u1 });
            gt_const_r_half_odd(&mut b, &en, &rem, r_mid, eff_tb, eff_tv, l_rev_hi[1], &all_wires);
            negate_mod_const_r_odd(&mut b, &[g_band, l_rev_hi[1]], &rem, r_mid, eff_tb, eff_tv, &all_wires);
            b.cswap(g_band, sign, l_rev_hi[1]);
            for j in 0..(k_fin - 1) { b.cswap(g_band, rem[j], l_rev_hi[j]); }
            for idx in 0..3usize {
                let mb = alloc_bit();
                b.cswap(g_band, r_reg[0], aux3[idx]);
                b.hmr(r_reg[0], mb);
                m4_repay.push(M4RepayEntry { pred, u_idx: 2 + idx, m_bit: mb });
            }
            for j in 0..top_bits_t0 {
                if (tv >> j) & 1 != 0 { b.cx(g_band, r_rev_hi[top_start_t0 + j]); }
            }
            if use_top1_wire { b.cx(g_band, r_reg[m_fin]); }
            b.cx(g_band, r_rev_hi[0]);
            toggle_pred(&mut b, pred, g_band);
        }

        // (b) t == 1 (`2 || r'`): 1 band per m_fin (3 bands total, NO consume_1lsb needed!)
        {
            let w_h = k_fin - 1;
            let pred = S3bBandPred { m_fin, t_mode: 1, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, pred, g_band);
            b.cx(g_band, hi);
            b.cx(g_band, l_rev_hi[0]);
            b.cx(g_band, r_rev_hi[1]);
            let mut aux_p: Vec<u16> = Vec::with_capacity(6);
            for j in 1..m_fin { aux_p.push(r_reg[j]); }
            aux_p.push(l_rev_hi[0]);
            aux_p.push(r_rev_hi[0]);
            aux_p.push(r_rev_hi[1]);
            let mut rem: Vec<u16> = Vec::with_capacity(w_h);
            rem.push(r_reg[0]); // u_pos[1]
            rem.push(l_lo[0]);  // sign_W1
            rem.extend_from_slice(&aux_p[0..2]); // u_pos[3..5]
            rem.extend_from_slice(&y_save);      // u_pos[5..k_fin-1]
            rem.push(aux_p[2]); // 0 after swap
            assert_eq!(rem.len(), w_h);
            let r_mid = &r_rev_hi[2..k_fin - 1];
            let en = [g_band];
            horner_t1_const_r_odd(&mut b, &en, &rem, &l_rev_hi[1..k_fin - 1], r_mid, 1, 1, &all_wires);
            complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
            let m_u2 = alloc_bit();
            b.cswap(g_band, rem[0], l_rev_hi[2]);
            b.hmr(rem[0], m_u2);
            b.cswap(g_band, rem[0], l_rev_hi[2]);
            m4_repay.push(M4RepayEntry { pred, u_idx: 2, m_bit: m_u2 });
            gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, l_rev_hi[2], &all_wires);
            complement_minus1_const_r_odd(&mut b, &[g_band, l_rev_hi[2]], &rem, r_mid, 1, 1, &all_wires);
            b.cswap(g_band, sign, l_rev_hi[2]);
            for j in 0..(w_h - 1) { b.cswap(g_band, rem[j], l_rev_hi[1 + j]); }
            let m_u1 = alloc_bit();
            b.hmr(r_reg[0], m_u1);
            m4_repay.push(M4RepayEntry { pred, u_idx: 1, m_bit: m_u1 });
            for idx in 0..2usize {
                let mb = alloc_bit();
                b.cswap(g_band, r_reg[0], aux_p[idx]);
                b.hmr(r_reg[0], mb);
                m4_repay.push(M4RepayEntry { pred, u_idx: 3 + idx, m_bit: mb });
            }
            b.cx(g_band, r_rev_hi[1]);
            b.cx(g_band, l_rev_hi[0]);
            toggle_pred(&mut b, pred, g_band);
        }

        // (c) t >= 2 (`4 | r'`): 1 band per m_fin (3 bands total!)
        {
            let w_q = k_fin - 2;
            let pred = S3bBandPred { m_fin, t_mode: 4, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, pred, g_band);
            b.cx(g_band, hi);
            b.cx(g_band, l_rev_hi[0]);
            let mut aux_q: Vec<u16> = Vec::with_capacity(6);
            for j in 1..m_fin { aux_q.push(r_reg[j]); }
            aux_q.push(l_rev_hi[0]);
            aux_q.push(r_rev_hi[0]);
            aux_q.push(r_rev_hi[1]);
            let mut rem: Vec<u16> = Vec::with_capacity(w_q);
            rem.push(r_reg[0]); // u_pos[2]
            rem.push(l_lo[0]);  // sign_W1
            rem.push(aux_q[0]); // u_pos[4]
            rem.extend_from_slice(&y_save); // u_pos[5..k_fin-1]
            rem.push(aux_q[1]); // 0 after swap
            assert_eq!(rem.len(), w_q);
            let m_q = &r_rev_hi[2..k_fin - 1];
            let en = [g_band];
            horner_even_quarter_top1_ctrl(&mut b, &en, &rem, &l_rev_hi[2..k_fin - 1], l_rev_hi[1], m_q, &prime, &all_wires);
            complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_q, &all_wires);
            b.ccx(g_band, sign, l_rev_hi[1]);
            let m_u3 = alloc_bit();
            b.cswap(g_band, rem[0], l_rev_hi[3]);
            b.hmr(rem[0], m_u3);
            b.cswap(g_band, rem[0], l_rev_hi[3]);
            m4_repay.push(M4RepayEntry { pred, u_idx: 3, m_bit: m_u3 });
            xor_2x_plus_u1_ge_r4_top1(&mut b, &en, &rem, l_rev_hi[1], m_q, l_rev_hi[3], &all_wires);
            complement_minus1_top1(&mut b, &[g_band, l_rev_hi[3]], &rem, m_q, &all_wires);
            b.ccx(g_band, l_rev_hi[3], l_rev_hi[1]);
            b.cswap(g_band, sign, l_rev_hi[3]);
            for j in 0..(w_q - 1) { b.cswap(g_band, rem[j], l_rev_hi[2 + j]); }
            let m_u2 = alloc_bit();
            b.hmr(r_reg[0], m_u2);
            m4_repay.push(M4RepayEntry { pred, u_idx: 2, m_bit: m_u2 });
            let mb4 = alloc_bit();
            b.cswap(g_band, r_reg[0], aux_q[0]);
            b.hmr(r_reg[0], mb4);
            m4_repay.push(M4RepayEntry { pred, u_idx: 4, m_bit: mb4 });
            b.cx(g_band, l_rev_hi[0]);
            toggle_pred(&mut b, pred, g_band);
        }
    }
    mark_stage("S4_Fwd_B1_to_B3a", &mut b.rows, &mut prev_len);

    // ---- S4_Fwd: B4a (`m_fin == 4, k_fin == 121`, 1-LSB consume) ----
    {
        let pred = S3bBandPred { m_fin: 4, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_pred(&mut b, pred, g_band);
        b.cx(g_band, hi);
        let mut c_b4a: Vec<u16> = Vec::with_capacity(120);
        c_b4a.push(r_reg[0]); // 0 after swap
        c_b4a.push(l_lo[0]);  // sign_W1
        c_b4a.extend_from_slice(&r_reg[1..4]); // u_pos[2..5]
        c_b4a.extend_from_slice(y_clean_114);  // u_pos[5..119]
        c_b4a.push(hi);       // u_pos[119]
        assert_eq!(c_b4a.len(), 120);
        let en = [g_band];
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b4a, &l_rev_hi[1..120], l_rev_hi[0], &r_rev_hi[0..120], &prime, &all_wires);
        let mut acc = c_b4a.clone();
        acc.push(l_rev_hi[0]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..120], &all_wires);
        let m_u1 = alloc_bit();
        b.cswap(g_band, acc[0], l_rev_hi[1]);
        b.hmr(acc[0], m_u1);
        b.cswap(g_band, acc[0], l_rev_hi[1]);
        m4_repay.push(M4RepayEntry { pred, u_idx: 1, m_bit: m_u1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..120], &en, &[l_rev_hi[1]]]);
        b.ccx(g_band, acc[120], l_rev_hi[1]);
        b.x(acc[120]);
        b.ttk_gt(&[g_band, acc[120], acc[119]], &acc[0..119], &r_rev_hi[1..120], l_rev_hi[1], &pool);
        b.x(acc[120]);
        negate_mod_0clean_top1(&mut b, &[g_band, l_rev_hi[1]], &acc, &r_rev_hi[0..120], &all_wires);
        b.cswap(g_band, sign, l_rev_hi[1]);
        for j in 0..120 { b.cswap(g_band, c_b4a[j], l_rev_hi[j]); }
        for idx in 0..3usize {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], r_reg[1 + idx]);
            b.hmr(r_reg[0], mb);
            m4_repay.push(M4RepayEntry { pred, u_idx: 2 + idx, m_bit: mb });
        }
        toggle_pred(&mut b, pred, g_band);
    }

    // ---- S4_Fwd: B6+ (`m_fin >= 6, k_fin <= 119`) ----
    {
        let pred = S3bBandPred { m_fin: 6, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_pred(&mut b, pred, g_band);
        let mut acc: Vec<u16> = Vec::with_capacity(119);
        acc.push(r_reg[0]); // u_pos[0]
        acc.extend_from_slice(&r_reg[2..6]); // u_pos[1..5]
        acc.extend_from_slice(&y_clean_114[0..113]); // u_pos[5..118]
        acc.push(y_clean_114[113]); // 0 after swap
        assert_eq!(acc.len(), 119);
        let mask_bit = r_reg[1];
        let en = [g_band];
        horner_masked_ge4_0clean_ctrl(&mut b, &en, &acc, mask_bit, &l_rev_hi[0..118], &r_rev_hi[0..119], &prime, &all_wires);
        negate_mod_0clean(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..119], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..119], &en, &[mask_bit]]);
        b.ccx(g_band, acc[118], mask_bit);
        b.x(acc[118]);
        b.ttk_gt(&[g_band, acc[118]], &acc[0..118], &r_rev_hi[1..119], mask_bit, &pool);
        b.x(acc[118]);
        negate_mod_0clean(&mut b, &[g_band, mask_bit], &acc, &r_rev_hi[0..119], &all_wires);
        b.cswap(g_band, sign, mask_bit);
        let m2 = acc[118];
        for j in 0..118usize {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..119], &[g_band, m2]]);
            b.cx(g_band, m2);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..119], m2, &p_z);
            mcswap(&mut b, &[g_band, m2], acc[j], l_rev_hi[j], &all_wires);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..119], m2, &p_z);
            b.cx(g_band, m2);
        }
        b.cswap(g_band, r_reg[1], y_clean_114[113]);
        let mb0 = alloc_bit();
        b.hmr(r_reg[0], mb0);
        m4_repay.push(M4RepayEntry { pred, u_idx: 0, m_bit: mb0 });
        for idx in 0..4usize {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], r_reg[2 + idx]);
            b.hmr(r_reg[0], mb);
            m4_repay.push(M4RepayEntry { pred, u_idx: 1 + idx, m_bit: mb });
        }
        toggle_pred(&mut b, pred, g_band);
    }

    // ---- S4_Fwd: B5a (`m_fin == 5, k_fin == 120`, runs LAST -> moves sign_W1 to l_top!) ----
    {
        let pred = S3bBandPred { m_fin: 5, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_pred(&mut b, pred, g_band);
        let mut c_b5a: Vec<u16> = Vec::with_capacity(119);
        c_b5a.push(r_reg[0]); // 0 after swap
        c_b5a.push(r_reg[1]); // sign_W1
        c_b5a.extend_from_slice(&r_reg[2..5]); // u_pos[2..5]
        c_b5a.extend_from_slice(y_clean_114);  // u_pos[5..119]
        assert_eq!(c_b5a.len(), 119);
        let en = [g_band];
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b5a, &l_rev_hi[1..119], l_rev_hi[0], &r_rev_hi[0..119], &prime, &all_wires);
        let mut acc = c_b5a.clone();
        acc.push(l_rev_hi[0]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..119], &all_wires);
        let m_u1 = alloc_bit();
        b.cswap(g_band, acc[0], l_rev_hi[1]);
        b.hmr(acc[0], m_u1);
        b.cswap(g_band, acc[0], l_rev_hi[1]);
        m4_repay.push(M4RepayEntry { pred, u_idx: 1, m_bit: m_u1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..119], &en, &[l_rev_hi[1]]]);
        b.ccx(g_band, acc[119], l_rev_hi[1]);
        b.x(acc[119]);
        b.ttk_gt(&[g_band, acc[119], acc[118]], &acc[0..118], &r_rev_hi[1..119], l_rev_hi[1], &pool);
        b.x(acc[119]);
        negate_mod_0clean_top1(&mut b, &[g_band, l_rev_hi[1]], &acc, &r_rev_hi[0..119], &all_wires);
        b.cswap(g_band, sign, l_rev_hi[1]);
        for j in 0..119 { b.cswap(g_band, c_b5a[j], l_rev_hi[j]); }
        for idx in 0..3usize {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], r_reg[2 + idx]);
            b.hmr(r_reg[0], mb);
            m4_repay.push(M4RepayEntry { pred, u_idx: 2 + idx, m_bit: mb });
        }
        b.cswap(g_band, r_reg[0], r_reg[1]);
        toggle_pred(&mut b, pred, g_band);
        b.swap(r_reg[0], l_top);
    }

    // Move B6+ sign_W1 (`y_clean_114[113]`) -> `l_top`, B1..B4a sign_W1 (`l_lo[0]`) -> `l_top`, undo g-trick!
    {
        let p_b6 = disjoint_pool(&all_wires, &[&r_reg[1..6], &[hi, r_reg[0]]]);
        b.zero_test(&[hi], &r_reg[1..6], r_reg[0], &p_b6);
        b.cswap(r_reg[0], y_clean_114[113], l_top);
        b.zero_test(&[hi], &r_reg[1..6], r_reg[0], &p_b6);
    }
    {
        let p_14 = disjoint_pool(&all_wires, &[&r_reg[1..5], &[r_reg[0]]]);
        b.x(r_reg[0]);
        b.zero_test(&[], &r_reg[1..5], r_reg[0], &p_14);
        b.cswap(r_reg[0], l_lo[0], l_top);
        b.zero_test(&[], &r_reg[1..5], r_reg[0], &p_14);
        b.x(r_reg[0]);
        for m_fin in (1..=4usize).rev() {
            let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, pred_m, r_reg[0]);
            if m_fin == 1 {
                b.cx(r_reg[0], l_lo[0]);
            } else {
                let y_ex_g = y_orig_250[131 + m_fin];
                let p_g = disjoint_pool(&all_wires, &[&l_lo[1..m_fin], &[r_reg[0], r_reg[1], l_lo[0], y_ex_g]]);
                b.zero_test(&[r_reg[0]], &l_lo[1..m_fin], r_reg[1], &p_g);
                b.x(r_reg[1]);
                mcswap(&mut b, &[r_reg[0], r_reg[1]], l_lo[0], y_ex_g, &all_wires);
                b.x(r_reg[1]);
                b.ccx(r_reg[0], r_reg[1], l_lo[0]);
                b.zero_test(&[r_reg[0]], &l_lo[1..m_fin], r_reg[1], &p_g);
            }
            toggle_pred(&mut b, pred_m, r_reg[0]);
        }
    }
    mark_stage("S4_Fwd_B4a_B5a_B6", &mut b.rows, &mut prev_len);

    // ---- STAGE 4 MID: UNCONDITIONAL `Walk #2` + `S5.1` + `Z(k, m1_rec)` + `rev(S5.1)` + `rev(Walk #2)` ----
    let walk2_start = b.rows.len();
    {
        let loan = disjoint_pool(&all_wires, &[&l_lo, &r_reg, &[sign, l_top, hi]]);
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
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_w2, &[], |kind, a, bc, t| match kind {
            0 => b.x(t), 1 => b.cx(bc, t), 2 => b.ccx(a, bc, t), _ => unreachable!(),
        }).expect("I2_619 Walk2");
        b.x(r_reg[n]);
    }
    let walk2_end = b.rows.len();
    let s51_start = b.rows.len();
    {
        let aux0_hi = r_reg[n];
        let k_n = &r_reg[0..n];
        let toggle_2x_eq_n = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_wires, &[&l_lo, reg, &[tgt], en]);
            for i in 0..n - 1 { b.cx(l_lo[i + 1], reg[i]); }
            let mut z = Vec::with_capacity(n + 1);
            z.push(l_lo[0]);
            z.extend_from_slice(reg);
            b.zero_test(en, &z, tgt, &pool);
            for i in 0..n - 1 { b.cx(l_lo[i + 1], reg[i]); }
        };
        let toggle_2x_gt_n = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_wires, &[&l_lo, reg, &[tgt], en]);
            let mut cc = Vec::with_capacity(en.len() + 1);
            cc.extend_from_slice(en);
            cc.push(reg[n - 1]);
            b.mcx_dirty(&cc, tgt, &pool);
            b.x(reg[n - 1]);
            b.ttk_gt(&cc, &reg[0..n - 1], &l_lo[1..n], tgt, &pool);
            b.x(reg[n - 1]);
        };
        let pool = disjoint_pool(&all_wires, &[&l_lo, k_n, &[aux0_hi, sign]]);
        b.cx(sign, aux0_hi);
        b.zero_test(&[sign], k_n, aux0_hi, &pool);
        toggle_2x_eq_n(&mut b, &[sign], k_n, aux0_hi);
        for &q in k_n { b.cx(aux0_hi, q); }
        b.ttk_ctrl_add(&[aux0_hi], &l_lo, k_n, None, &pool);
        b.inc_dirty(&[aux0_hi], k_n, None, &pool);
        toggle_2x_eq_n(&mut b, &[sign], k_n, aux0_hi);
        b.zero_test(&[sign], k_n, aux0_hi, &pool);
        b.cx(sign, aux0_hi);
        toggle_2x_gt_n(&mut b, &[], k_n, sign);
        b.zero_test(&[], k_n, sign, &pool);
    }
    let s51_end = b.rows.len();

    if !omit_m1_phase_mutant {
        let g_z = r_reg[n];
        let k_n = &r_reg[0..n];
        for t_eff in 0..=2usize {
            let t_zeros = t_eff.min(2);
            for z in 0..t_zeros { b.x(l_lo[z]); }
            let mut pred = Vec::with_capacity(4);
            for z in 0..t_zeros { pred.push(l_lo[z]); }
            if t_eff < 2 { pred.push(l_lo[t_eff]); }
            let pool = disjoint_pool(&all_wires, &[&pred, &l_lo[120..124], &[g_z]]);
            b.mcx_dirty(&pred, g_z, &pool);
            b.zero_test(&pred, &l_lo[120..124], g_z, &pool);
            for j in 0..120usize {
                b.cz_via_dirty(g_z, k_n[j + t_eff], m1_rec.m_k_lo[j], d0_ctrl);
            }
            b.zero_test(&pred, &l_lo[120..124], g_z, &pool);
            b.mcx_dirty(&pred, g_z, &pool);
            for z in 0..t_zeros { b.x(l_lo[z]); }
        }
        let mut idx = 0usize;
        while idx < m1_rec.hi_bits.len() {
            let spec = m1_rec.hi_bits[idx].0;
            toggle_m1_band_619_n124(&mut b, &l_lo, spec, g_z, &all_wires);
            while idx < m1_rec.hi_bits.len() && m1_rec.hi_bits[idx].0 == spec {
                let (_, k_idx, mb) = m1_rec.hi_bits[idx];
                b.cz_via_dirty(g_z, k_n[k_idx], mb, d0_ctrl);
                idx += 1;
            }
            toggle_m1_band_619_n124(&mut b, &l_lo, spec, g_z, &all_wires);
        }
    }

    let rev_s51: Vec<Row> = b.rows[s51_start..s51_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_s51);
    let rev_w2: Vec<Row> = b.rows[walk2_start..walk2_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_w2);
    mark_stage("S4_Walk2_Z_Rev", &mut b.rows, &mut prev_len);

    // ---- STAGE 4 REV (`S4_Rev`: B6+ -> G1(B1) -> G2(B2+B3a) -> G3(B4a+B5a+B6-Big)) ----
    {
        let z_alo = [hi, r_reg[1], r_reg[2], r_reg[3], r_reg[4]];
        let p_alo = disjoint_pool(&all_wires, &[&z_alo, &[r_reg[0], sign, l_top]]);
        b.zero_test(&[], &z_alo, r_reg[0], &p_alo);
        b.cswap(r_reg[0], sign, l_top);
        b.zero_test(&[], &z_alo, r_reg[0], &p_alo);
    }

    let repay_m_fin = |b: &mut Builder, m_fin: usize, g_rep: u16| {
        if omit_m4_phase_mutant { return; }
        let entries: Vec<&M4RepayEntry> = m4_repay.iter().filter(|e| e.pred.m_fin == m_fin).collect();
        let mut i = 0usize;
        while i < entries.len() {
            let pred = entries[i].pred;
            if m_fin == 6 {
                let e = entries[i];
                let hi_end = 123 - e.u_idx;
                for z in 1..6 { b.x(r_reg[z]); }
                let mut c_b6 = Vec::with_capacity(6);
                c_b6.push(hi);
                for z in 1..6 { c_b6.push(r_reg[z]); }
                let p_z = disjoint_pool(&all_wires, &[&c_b6, &r_reg[6..=hi_end], &[g_rep, l_rev_hi[e.u_idx], d0_ctrl]]);
                b.mcx_dirty(&c_b6, g_rep, &p_z);
                b.zero_test(&c_b6, &r_reg[6..=hi_end], g_rep, &p_z);
                b.cz_via_dirty(g_rep, l_rev_hi[e.u_idx], e.m_bit, d0_ctrl);
                b.zero_test(&c_b6, &r_reg[6..=hi_end], g_rep, &p_z);
                b.mcx_dirty(&c_b6, g_rep, &p_z);
                for z in 1..6 { b.x(r_reg[z]); }
                i += 1;
            } else {
                toggle_pred(b, pred, g_rep);
                while i < entries.len() && entries[i].pred == pred {
                    let e = entries[i];
                    b.cz_via_dirty(g_rep, l_rev_hi[e.u_idx], e.m_bit, d0_ctrl);
                    i += 1;
                }
                toggle_pred(b, pred, g_rep);
            }
        }
    };

    // 1. S4_Rev B6+ (`m_fin >= 6, k_fin <= 119`):
    //    - B6-Tiny: `3 <= r' < 32` (`r_odd >= 3`), `8`-bit width (`k_er - 1 = 4` bits, `s = 1..15`)
    //    - B6-Med:  `32 <= r' < 2^{58}`, `solve_small_cached_pr(w_sm = 58, k_bits = 5)` (`~0.4M` raw!)
    //    - B6-Big:  `r' >= 2^{58}` -> aligned into Group 3 (`B4a + B5a + B6-Big`, Half-PP `L = 198`)!
    {
        let g6 = r_reg[0];
        let pred = S3bBandPred { m_fin: 6, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_pred(&mut b, pred, g6);
        let mut acc: Vec<u16> = Vec::with_capacity(119);
        acc.extend_from_slice(&r_reg[2..6]); // 4 wires
        acc.push(y_clean_114[113]);          // 1 wire -> acc[0..5]
        acc.extend_from_slice(&y_clean_114[0..113]); // acc[5..118]
        acc.push(r_reg[1]);                  // acc[118]
        assert_eq!(acc.len(), 119);
        let r_119 = &r_rev_hi[0..119];
        let m2 = acc[118];
        for j in 0..118usize {
            let p_z = disjoint_pool(&all_wires, &[&r_119[j + 1..119], &[g6, m2]]);
            b.cx(g6, m2);
            b.zero_test(&[g6], &r_119[j + 1..119], m2, &p_z);
            mcswap(&mut b, &[g6, m2], acc[j], l_rev_hi[j], &all_wires);
            b.zero_test(&[g6], &r_119[j + 1..119], m2, &p_z);
            b.cx(g6, m2);
        }
        negate_mod_0clean(&mut b, &[g6, sign], &acc, r_119, &all_wires);
        {
            let pool = disjoint_pool(&all_wires, &[&acc, &r_119[1..119], &[g6, sign]]);
            b.ccx(g6, acc[118], sign);
            b.x(acc[118]);
            b.ttk_gt(&[g6, acc[118]], &acc[0..118], &r_119[1..119], sign, &pool);
            b.x(acc[118]);
        }
        negate_mod_0clean(&mut b, &[g6, l_top], &acc, r_119, &all_wires);
        // Extract parity bits `u_pos[0..5]` (for `r' >= 2`, `C^{-1} mod 32 = 17 = 1 + 16`!):
        {
            let p_m = disjoint_pool(&all_wires, &[&acc[0..5]]);
            b.cx(acc[0], acc[4]); // `acc[0..5] += (acc[0..1] << 4)` (1 single CX!)
            let pool = disjoint_pool(&all_wires, &[&acc[0..5], &r_119[0..5], &l_rev_hi[0..5], &[g6]]);
            for b_idx in 0..5usize {
                for z in 0..=b_idx { b.x(r_119[z]); }
                let mut cc = Vec::with_capacity(b_idx + 3);
                cc.push(g6);
                for z in 0..=b_idx { cc.push(r_119[z]); }
                cc.push(acc[b_idx]);
                b.mcx_dirty(&cc, l_rev_hi[b_idx], &pool);
                for z in 0..=b_idx { b.x(r_119[z]); }
            }
            b.cx(acc[0], acc[4]);
            let _ = p_m;
        }
        b.reverse(|b| horner_masked_ge4_0clean_ctrl(b, &[g6], &acc, sign, &l_rev_hi[0..118], r_119, &prime, &all_wires));

        // Case 2a (B6-Tiny): `3 <= r' < 32 && r_odd >= 3` (`r_119[5..119] == 0`):
        {
            let p_sm = disjoint_pool(&all_wires, &[r_119, &[g6, sign]]);
            b.zero_test(&[g6], &r_119[5..119], sign, &p_sm);
            for t_p in 0..5usize {
                for z in 0..t_p { b.x(r_119[z]); }
                let mut pos_c = Vec::with_capacity(t_p + 2);
                pos_c.push(g6);
                for z in 0..=t_p { pos_c.push(r_119[z]); }
                b.zero_test(&pos_c, &r_119[t_p + 1..119], sign, &p_sm);
                for z in 0..t_p { b.x(r_119[z]); }
            }
            let en_sm = [g6, sign];
            let acc_8 = &acc[0..8];
            let r_8 = &r_119[0..8];
            let r_5 = &r_119[0..5];
            let z_sm = &acc[8..12]; // 4 bits!
            for s_t in 0..3usize {
                for z in 0..=s_t { b.x(r_8[z]); }
                let mut cc = Vec::with_capacity(s_t + 3);
                cc.push(g6); cc.push(sign);
                for z in 0..=s_t { cc.push(r_8[z]); }
                b.reverse(|b| double_mod_even_iron_safe(b, &cc, &acc_8[s_t + 1..], &r_8[s_t + 1..], None, acc_8[s_t], &all_wires));
                for z in 0..=s_t { b.x(r_8[z]); }
            }
            let add_unit_sm = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_add: bool| {
                for t in 0..4usize {
                    if s_cur >= (1usize << (4 - t)) { continue; }
                    for z in 0..t { b.x(r_8[z]); }
                    let mut cc = Vec::with_capacity(t + 3);
                    cc.push(g6); cc.push(sign);
                    for z in 0..=t { cc.push(r_8[z]); }
                    if is_add {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, false, &all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, true, &all_wires);
                    } else {
                        b.reverse(|b| {
                            b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, false, &all_wires));
                            super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, true, &all_wires);
                        });
                    }
                    for z in 0..t { b.x(r_8[z]); }
                }
            };
            let pool_zsm = disjoint_pool(&all_wires, &[acc_8, r_8, z_sm, &en_sm]);
            for s in 1..=15usize {
                let odd_s = (s & 1) == 1;
                let mut va = VirtualAccBoundedT::new(acc_8, 4);
                if odd_s {
                    add_unit_sm(&mut b, &va.cur, s, true);
                    for j in (0..256usize).rev() {
                        va.dbl(&mut b, &en_sm, r_8, &all_wires);
                        if matches!(j, 32 | 10 | 4 | 0) { add_unit_sm(&mut b, &va.cur, s, false); }
                        else if j == 6 { add_unit_sm(&mut b, &va.cur, s, true); }
                    }
                } else {
                    for j in 0..256usize {
                        if matches!(j, 0 | 4 | 10 | 32) { add_unit_sm(&mut b, &va.cur, s, false); }
                        else if j == 6 { add_unit_sm(&mut b, &va.cur, s, true); }
                        va.hlv(&mut b, &en_sm, r_8, &all_wires);
                    }
                    add_unit_sm(&mut b, &va.cur, s, true);
                }
                va.finish(&mut b, &en_sm, &all_wires);

                let bl = (usize::BITS - s.leading_zeros()) as usize;
                for t in 0..4usize {
                    let n_unk = 4 - t;
                    if s > (1usize << n_unk) - 1 || t + bl >= 5 { continue; }
                    for z in 0..t { b.x(r_8[z]); }
                    let mut cc = Vec::with_capacity(t + 3);
                    cc.push(g6); cc.push(sign);
                    for z in 0..=t { cc.push(r_8[z]); }
                    let mut acc_and_rhi: Vec<u16> = Vec::with_capacity(8 + 5 - (t + bl));
                    acc_and_rhi.extend_from_slice(acc_8);
                    acc_and_rhi.extend_from_slice(&r_5[t + bl..5]);
                    for bit in 0..n_unk {
                        if (s >> bit) & 1 != 0 {
                            b.zero_test(&cc, acc_8, z_sm[t + bit], &pool_zsm);
                            b.zero_test(&cc, &acc_and_rhi, z_sm[t + bit], &pool_zsm);
                        }
                    }
                    for z in 0..t { b.x(r_8[z]); }
                }
            }
            let mut va_z = VirtualAcc::new(acc_8);
            let apply_bit_sm = |b: &mut Builder, cur_a: &[u16], b_idx: usize, is_add: bool| {
                for t in 0..(4 - b_idx) {
                    for z in 0..t { b.x(r_8[z]); }
                    let zb = z_sm[t + b_idx];
                    b.x(zb);
                    let mut cc = Vec::with_capacity(t + 4);
                    cc.push(g6); cc.push(sign);
                    for z in 0..=t { cc.push(r_8[z]); }
                    cc.push(zb);
                    if is_add {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, false, &all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, true, &all_wires);
                    } else {
                        b.reverse(|b| {
                            b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, false, &all_wires));
                            super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, true, &all_wires);
                        });
                    }
                    b.x(zb);
                    for z in 0..t { b.x(r_8[z]); }
                }
            };
            for j in 0..(256 + 4) {
                if j < 4 { apply_bit_sm(&mut b, &va_z.cur, j, true); }
                if j >= 4 && j < 8 { apply_bit_sm(&mut b, &va_z.cur, j - 4, true); }
                if j >= 6 && j < 10 { apply_bit_sm(&mut b, &va_z.cur, j - 6, false); }
                if j >= 10 && j < 14 { apply_bit_sm(&mut b, &va_z.cur, j - 10, true); }
                if j >= 32 && j < 36 { apply_bit_sm(&mut b, &va_z.cur, j - 32, true); }
                if j >= 256 { apply_bit_sm(&mut b, &va_z.cur, j - 256, false); }
                if j < 256 + 3 { va_z.hlv(&mut b, &en_sm, r_8, None, &all_wires); }
            }
            for _ in 0..3 { va_z.dbl(&mut b, &en_sm, r_8, None, &all_wires); }
            va_z.finish(&mut b, &en_sm, &all_wires);
            let f_mv = acc_8[0];
            let f_hi = acc_8[1];
            for j in 0..4usize {
                let p_f = disjoint_pool(&all_wires, &[r_5, &[g6, sign, f_mv, f_hi, z_sm[j], l_rev_hi[j]]]);
                b.ccx(g6, sign, f_hi);
                b.zero_test(&[g6, sign], &r_5[j + 1..5], f_hi, &p_f);
                b.mcx_dirty(&[g6, sign, f_hi], f_mv, &p_f);
                b.zero_test(&[g6, sign, f_hi], &r_5[0..=j], f_mv, &p_f);
                mcswap(&mut b, &[g6, sign, f_mv], z_sm[j], l_rev_hi[j], &all_wires);
                b.zero_test(&[g6, sign, f_hi], &r_5[0..=j], f_mv, &p_f);
                b.mcx_dirty(&[g6, sign, f_hi], f_mv, &p_f);
                b.zero_test(&[g6, sign], &r_5[j + 1..5], f_hi, &p_f);
                b.ccx(g6, sign, f_hi);
            }
            for t_p in 0..5usize {
                for z in 0..t_p { b.x(r_119[z]); }
                let mut pos_c = Vec::with_capacity(t_p + 2);
                pos_c.push(g6);
                for z in 0..=t_p { pos_c.push(r_119[z]); }
                b.zero_test(&pos_c, &r_119[t_p + 1..119], sign, &p_sm);
                for z in 0..t_p { b.x(r_119[z]); }
            }
            b.zero_test(&[g6], &r_119[5..119], sign, &p_sm);
        }

        // Case 2b (B6-Med): `32 <= r' < 2^{56}` (`r_119[56..119] == 0 && r_119[5..56] != 0`):
        // Uses `solve_small_cached_pr(w_sm = 56, k_bits = 5)`: `p_r = acc[56..112]` (`56` zeros!), `z_dst = acc[112..117]`, `c_ov = acc[117]`!
        {
            let p_med = disjoint_pool(&all_wires, &[&r_119[5..119], &[g6, sign]]);
            b.zero_test(&[g6], &r_119[56..119], sign, &p_med);
            b.zero_test(&[g6], &r_119[5..119], sign, &p_med);
            // sign == [g6 && 32 <= r' < 2^{56}]!
            let en_m = [g6, sign];
            let acc_56 = &acc[0..56];
            let r_56 = &r_119[0..56];
            let p_r = &acc[56..112];
            let z_dst = &acc[112..117];
            let c_ov = acc[117];
            for s_t in 0..5usize {
                for z in 0..=s_t { b.x(r_56[z]); }
                let mut cc = Vec::with_capacity(s_t + 3);
                cc.push(g6); cc.push(sign);
                for z in 0..=s_t { cc.push(r_56[z]); }
                b.reverse(|b| double_mod_even_iron_safe(b, &cc, &acc_56[s_t + 1..], &r_56[s_t + 1..], None, acc_56[s_t], &all_wires));
                for z in 0..=s_t { b.x(r_56[z]); }
            }
            solve_small_cached_pr(&mut b, &en_m, acc_56, r_56, p_r, z_dst, c_ov, 5, &all_wires);
            for t in 0..5usize {
                for z in 0..t { b.x(r_56[z]); }
                let mut cc = Vec::with_capacity(t + 3);
                cc.push(g6); cc.push(sign);
                for z in 0..=t { cc.push(r_56[z]); }
                for j in t..5usize {
                    mcswap(&mut b, &cc, z_dst[j], l_rev_hi[j], &all_wires);
                }
                for z in 0..t { b.x(r_56[z]); }
            }
            b.zero_test(&[g6], &r_119[5..119], sign, &p_med);
            b.zero_test(&[g6], &r_119[56..119], sign, &p_med);
        }

        // Case 1 (B6-Big): `r' >= 2^{56}` (`r_119[56..119] != 0`) -> align into Group 3 (`B4a + B5a + B6-Big`)!
        {
            let p_big = disjoint_pool(&all_wires, &[&r_119[56..119], &[g6, sign]]);
            b.cx(g6, sign);
            b.zero_test(&[g6], &r_119[56..119], sign, &p_big);
            for s_t in 0..5usize {
                for z in 0..=s_t { b.x(r_119[z]); }
                let mut cc = Vec::with_capacity(s_t + 3);
                cc.push(g6); cc.push(sign);
                for z in 0..=s_t { cc.push(r_119[z]); }
                b.reverse(|b| double_mod_even_iron_safe(b, &cc, &acc[s_t + 1..], &r_119[s_t + 1..], None, acc[s_t], &all_wires));
                for z in 0..=s_t { b.x(r_119[z]); }
            }
            for t in 1..=2usize {
                for z in 0..t { b.x(r_119[z]); }
                let mut cc = Vec::with_capacity(t + 3);
                cc.push(g6); cc.push(sign);
                for z in 0..=t { cc.push(r_119[z]); }
                let p_l0 = disjoint_pool(&all_wires, &[&cc, &[l_rev_hi[0]]]);
                b.mcx_dirty(&cc, l_rev_hi[0], &p_l0);
                for z in 0..t { b.x(r_119[z]); }
            }
            for t in 0..5usize {
                for z in 0..t { b.x(r_119[z]); }
                let mut cc = Vec::with_capacity(t + 3);
                cc.push(g6); cc.push(sign);
                for z in 0..=t { cc.push(r_119[z]); }
                for j in t..5usize {
                    mcswap(&mut b, &cc, acc[j], l_rev_hi[j], &all_wires);
                }
                for z in 0..t { b.x(r_119[z]); }
            }
            mcswap(&mut b, &[g6, sign], r_reg[1], y_clean_114[113], &all_wires);
            b.zero_test(&[g6], &r_119[56..119], sign, &p_big);
            b.cx(g6, sign);
        }
        toggle_pred(&mut b, pred, g6);
    }
    mark_stage("S4_Rev_B6", &mut b.rows, &mut prev_len);

    // Helper: `run_prep_m` for `m_fin in 1..=5`:
    let run_prep_m = |b: &mut Builder, m_fin: usize, base_c: &[u16], park_top_in_sign: bool, solve_t3_here: bool| {
        let k_fin = n + 1 - m_fin;
        let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
        let use_r0_flag = m_fin >= 2;
        if use_r0_flag { toggle_pred(b, pred_m, r_reg[0]); }
        let en: Vec<u16> = if use_r0_flag { vec![r_reg[0]] } else { vec![r_reg[1]] };
        let mut y_save: Vec<u16> = Vec::with_capacity(k_fin - 6);
        y_save.extend_from_slice(y_clean_114);
        if m_fin <= 4 { y_save.push(hi); }
        if m_fin <= 3 { y_save.extend_from_slice(&y_orig_250[132 + m_fin..136]); }
        assert_eq!(y_save.len(), k_fin - 6);
        for j in 0..(k_fin - 6) {
            mcswap(b, &en, l_rev_hi[5 + j], y_save[j], &all_wires);
        }
        let acc_top = if use_r0_flag { r_reg[1] } else { r_reg[0] };
        let mut acc: Vec<u16> = Vec::with_capacity(k_fin);
        acc.extend_from_slice(&l_rev_hi[0..5]);
        acc.extend_from_slice(&y_save);
        acc.push(acc_top);
        let r_m = &r_rev_hi[0..k_fin];
        let m_lo = &r_rev_hi[0..k_fin - 1];
        let mut en_s = en.clone();
        en_s.push(sign);
        negate_mod_0clean_top1(b, &en_s, &acc, m_lo, &all_wires);
        {
            let pool = disjoint_pool(&all_wires, &[&acc, &r_m[1..k_fin], &en, &[sign]]);
            let mut c_hi = en.clone();
            c_hi.push(acc[k_fin - 1]);
            b.mcx_dirty(&c_hi, sign, &pool);
            b.x(acc[k_fin - 1]);
            let mut c_mid = c_hi.clone();
            c_mid.push(acc[k_fin - 2]);
            b.ttk_gt(&c_mid, &acc[0..k_fin - 2], &r_m[1..k_fin - 1], sign, &pool);
            b.x(acc[k_fin - 1]);
        }
        let mut en_lt = en.clone();
        en_lt.push(l_top);
        negate_mod_0clean_top1(b, &en_lt, &acc, m_lo, &all_wires);
        prep_t012_and_t3_619(b, &en, &acc, &l_rev_hi[5..k_fin - 1], r_m, base_c, k_er, solve_t3_here, &prime, &all_wires);
        if park_top_in_sign { b.cswap(r_reg[0], r_reg[1], sign); }
        if use_r0_flag { toggle_pred(b, pred_m, r_reg[0]); }
    };

    // ---- GROUP 1 (`B1`, `m_fin = 1, k_fin = 124`, Half-PP `L = 133`) ----
    {
        let m_fin = 1usize;
        let k_fin = 124usize;
        b.cx(r_reg[1], l_lo[0]);
        run_prep_m(&mut b, m_fin, &[sign, l_lo[0]], false, false);
        b.x(r_reg[1]);
        b.cswap(r_reg[1], sign, r_reg[0]);
        b.x(r_reg[1]);
        let mut acc: Vec<u16> = Vec::with_capacity(k_fin);
        acc.extend_from_slice(&l_rev_hi[0..5]);
        acc.extend_from_slice(y_clean_114);
        acc.push(hi);
        acc.extend_from_slice(&y_orig_250[133..136]);
        acc.push(r_reg[0]);
        solve_t3_merged_halfpp_619(&mut b, &[r_reg[1]], &acc, &r_rev_hi[0..k_fin], k_er, k_fin - 1, sign, Some(l_lo[0]), &all_wires);
        solve_t012_halfpp_619(&mut b, &[r_reg[1]], &acc, &r_rev_hi[0..k_fin - 1], k_er, HalfPpOddMode::Top1, sign, &[l_lo[0]], &all_wires);
        b.cx(r_reg[1], hi);
        b.x(r_reg[1]);
        b.cswap(r_reg[1], sign, r_reg[0]);
        b.x(r_reg[1]);
        b.cx(r_reg[1], l_lo[0]);
        repay_m_fin(&mut b, m_fin, r_reg[0]);
    }
    mark_stage("S4_Rev_B1", &mut b.rows, &mut prev_len);

    // ---- GROUP 2 (`B2 + B3a`, `m_fin in {2, 3}, k_fin = 123`, Half-PP `L = 134/135`) ----
    {
        let run_g_23 = |b: &mut Builder, is_undo: bool| {
            for m_fin in [3usize, 2] {
                let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
                toggle_pred(b, pred_m, r_reg[0]);
                let y_ex_g = y_orig_250[131 + m_fin];
                let p_g = disjoint_pool(&all_wires, &[&l_lo[1..m_fin], &[r_reg[0], r_reg[1], l_lo[0], y_ex_g]]);
                b.zero_test(&[r_reg[0]], &l_lo[1..m_fin], r_reg[1], &p_g);
                if !is_undo {
                    b.ccx(r_reg[0], r_reg[1], l_lo[0]);
                    b.x(r_reg[1]);
                    mcswap(b, &[r_reg[0], r_reg[1]], l_lo[0], y_ex_g, &all_wires);
                    b.x(r_reg[1]);
                } else {
                    b.x(r_reg[1]);
                    mcswap(b, &[r_reg[0], r_reg[1]], l_lo[0], y_ex_g, &all_wires);
                    b.x(r_reg[1]);
                    b.ccx(r_reg[0], r_reg[1], l_lo[0]);
                }
                b.zero_test(&[r_reg[0]], &l_lo[1..m_fin], r_reg[1], &p_g);
                toggle_pred(b, pred_m, r_reg[0]);
            }
        };
        run_g_23(&mut b, false);
        for m_fin in [3usize, 2] { run_prep_m(&mut b, m_fin, &[sign, l_lo[0]], true, false); }
        let toggle_g23 = |b: &mut Builder| {
            for m_fin in [2usize, 3] { toggle_pred(b, S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 }, r_reg[0]); }
        };
        toggle_g23(&mut b);
        let g23 = r_reg[0];
        b.cswap(g23, sign, r_reg[1]);
        b.x(r_reg[2]);
        mcswap(&mut b, &[g23, r_reg[2]], y_orig_250[134], l_lo[0], &all_wires);
        mcswap(&mut b, &[g23, r_reg[2]], y_orig_250[134], y_orig_250[135], &all_wires);
        mcswap(&mut b, &[g23, r_reg[2]], y_orig_250[135], r_reg[1], &all_wires);
        b.x(r_reg[2]);

        let toggle_park_b45 = |b: &mut Builder| {
            b.x(g23); b.x(r_reg[1]);
            mcswap(b, &[g23, r_reg[1]], sign, r_reg[3], &all_wires);
            b.x(r_reg[1]); b.x(g23);
        };
        toggle_park_b45(&mut b);

        let mut acc_123: Vec<u16> = Vec::with_capacity(123);
        acc_123.extend_from_slice(&l_rev_hi[0..5]);
        acc_123.extend_from_slice(y_clean_114);
        acc_123.push(hi);
        acc_123.push(y_orig_250[134]);
        acc_123.push(y_orig_250[135]);
        acc_123.push(r_reg[1]);
        let r_eff_123 = &r_rev_hi[0..123];
        solve_t3_merged_halfpp_619(&mut b, &[g23], &acc_123, r_eff_123, k_er, 121, sign, None, &all_wires);
        solve_t012_halfpp_619(&mut b, &[g23], &acc_123, r_eff_123, k_er, HalfPpOddMode::ConstM(121), sign, &[], &all_wires);

        toggle_park_b45(&mut b);
        b.cx(g23, hi);
        b.x(r_reg[2]);
        mcswap(&mut b, &[g23, r_reg[2]], y_orig_250[134], l_lo[0], &all_wires);
        b.x(r_reg[2]);
        toggle_g23(&mut b);
        run_g_23(&mut b, true);
        for m_fin in [3usize, 2] { repay_m_fin(&mut b, m_fin, r_reg[0]); }
    }
    mark_stage("S4_Rev_B2_B3a", &mut b.rows, &mut prev_len);

    // ---- GROUP 3 (`B4a + B5a + B6-Big`, `k_fin = 121`, `r' >= 2^{56}`, `L = 200`, `r_reg[2], r_reg[3]` FREE!) ----
    {
        for m_fin in [5usize, 4] { run_prep_m(&mut b, m_fin, &[sign, r_reg[3]], true, false); }
        let toggle_g46 = |b: &mut Builder| {
            let r_119 = &r_rev_hi[0..119];
            for z in 1..6 { b.x(r_reg[z]); }
            let mut c_b6: Vec<u16> = Vec::with_capacity(6);
            c_b6.push(hi);
            for z in 1..6 { c_b6.push(r_reg[z]); }
            {
                let p_big = disjoint_pool(&all_wires, &[&c_b6, &r_119[56..119], &[r_reg[0]]]);
                b.mcx_dirty(&c_b6, r_reg[0], &p_big);
                b.zero_test(&c_b6, &r_119[56..119], r_reg[0], &p_big);
            }
            for z in 1..6 { b.x(r_reg[z]); }
            for m_fin in [4usize, 5] { toggle_pred(b, S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 }, r_reg[0]); }
        };
        toggle_g46(&mut b);
        let g46 = r_reg[0];
        b.cswap(g46, sign, r_reg[1]);
        // On B5a & B6-Big (`g46 && !r_reg[4]`): flip `hi: 1 -> 0`, and swap `hi <-> r_reg[1]`!
        b.x(r_reg[4]);
        b.ccx(g46, r_reg[4], hi);
        mcswap(&mut b, &[g46, r_reg[4]], hi, r_reg[1], &all_wires);
        b.x(r_reg[4]);

        let mut acc_121: Vec<u16> = Vec::with_capacity(121);
        acc_121.extend_from_slice(&l_rev_hi[0..5]);
        acc_121.extend_from_slice(y_clean_114);
        acc_121.push(hi);
        acc_121.push(r_reg[1]);
        let r_eff_121 = &r_rev_hi[0..121]; // r_reg[124..=4], leaving r_reg[2], r_reg[3] 100% FREE CLEAN ZERO WIRES!
        solve_t3_merged_halfpp_619(&mut b, &[g46], &acc_121, r_eff_121, k_er, 56, sign, None, &all_wires);
        solve_t012_halfpp_619(&mut b, &[g46], &acc_121, r_eff_121, k_er, HalfPpOddMode::ConstM(56), sign, &[r_reg[2], r_reg[3]], &all_wires);

        b.cx(g46, hi); // restores hi: 0 -> 1 on ALL of B4a, B5a, B6-Big!
        toggle_g46(&mut b);
        for m_fin in [6usize, 5, 4] { repay_m_fin(&mut b, m_fin, r_reg[0]); }
    }
    mark_stage("S4_Rev_B4a_to_B6", &mut b.rows, &mut prev_len);

    b.swap(sign, l_top);

    let rev_w1: Vec<Row> = b.rows[walk1_start..walk1_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_w1);
    {
        let p_hi = disjoint_pool(&all_wires, &[&l_lo[120..124], &[hi]]);
        b.zero_test(&[], &l_lo[120..124], hi, &p_hi);
        b.x(hi);
    }
    let rev_div: Vec<Row> = b.rows[div_start..div_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_div);
    for bt in bit0..next_bit { b.rows.push([4, bt, NONE, NONE]); }
    mark_stage("S4_Walk1_P0a_Rev", &mut b.rows, &mut prev_len);

    (b, sc, next_bit - bit0)
}
