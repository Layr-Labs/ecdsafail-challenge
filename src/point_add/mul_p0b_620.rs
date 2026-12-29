// =========================================================================
// 8. `Q = 620` (`n = 131, C = 127`) `MUL_620` EMITTER (`I10`)
// Included inside `div_p0b_620.rs` right after `div_p0b_620_full.rs`.
// =========================================================================

use super::mul_621::{emit_m1_0clean_inplace, horner_consume_lsb_top1_ctrl};

#[derive(Clone, Copy, PartialEq, Eq)]
struct M1BandSpec620 {
    t_shift: usize,      // 0..=4 (4 means 16 | r!)
    hi_zero_bits: usize, // 0, 1, or 2
    top_bits: usize,     // 0, 2, or 4
    top_val: usize,
}

struct M1Receipt620 {
    m_k_lo: Vec<u16>,                          // len 125: phase on k[j + min(v2(r), 4)] for r >= 2^125
    hi_bits: Vec<(M1BandSpec620, usize, u16)>, // (band, k_bit_idx in 125..131, m_bit)
}

fn m1_band_specs_620() -> Vec<M1BandSpec620> {
    let mut v = Vec::with_capacity(17);
    // t = 0 (11 bands):
    v.push(M1BandSpec620 { t_shift: 0, hi_zero_bits: 2, top_bits: 0, top_val: 0 });
    for tv in 2..4 {
        v.push(M1BandSpec620 { t_shift: 0, hi_zero_bits: 1, top_bits: 2, top_val: tv });
    }
    for tv in 8..16 {
        v.push(M1BandSpec620 { t_shift: 0, hi_zero_bits: 0, top_bits: 4, top_val: tv });
    }
    // t = 1 (3 bands):
    v.push(M1BandSpec620 { t_shift: 1, hi_zero_bits: 1, top_bits: 0, top_val: 0 });
    for tv in 2..4 {
        v.push(M1BandSpec620 { t_shift: 1, hi_zero_bits: 0, top_bits: 2, top_val: tv });
    }
    // t = 2, 3, >=4 (1 band each):
    v.push(M1BandSpec620 { t_shift: 2, hi_zero_bits: 0, top_bits: 0, top_val: 0 });
    v.push(M1BandSpec620 { t_shift: 3, hi_zero_bits: 0, top_bits: 0, top_val: 0 });
    v.push(M1BandSpec620 { t_shift: 4, hi_zero_bits: 0, top_bits: 0, top_val: 0 });
    v
}

/// Toggle `tgt ^= [r >= 2^{125} && r matches spec]` on `r_w[0..131]`.
fn toggle_m1_band_620(b: &mut Builder, r_w: &[u16], spec: M1BandSpec620, tgt: u16, all_wires: &[u16]) {
    let n = r_w.len();
    debug_assert_eq!(n, 131);
    let n_eff = n - spec.hi_zero_bits;
    let top_start = n_eff - spec.top_bits;
    let need_ge125 = spec.top_bits == 0; // Whenever top_bits > 0, top_val has MSB 1 at bit >= 129 >= 125!
    let t_zeros = spec.t_shift.min(4);
    for z in 0..t_zeros { b.x(r_w[z]); }
    for j in 0..spec.top_bits {
        if (spec.top_val >> j) & 1 == 0 { b.x(r_w[top_start + j]); }
    }
    for j in n_eff..n { b.x(r_w[j]); }

    let mut pred = Vec::with_capacity(12);
    for z in 0..t_zeros { pred.push(r_w[z]); }
    if spec.t_shift < 4 { pred.push(r_w[spec.t_shift]); }
    for j in 0..spec.top_bits { pred.push(r_w[top_start + j]); }
    for j in n_eff..n { pred.push(r_w[j]); }

    if !need_ge125 {
        let pool = disjoint_pool(all_wires, &[&pred, &[tgt]]);
        b.mcx_dirty(&pred, tgt, &pool);
    } else {
        // Need `pred && (r_w[125..n_eff] != 0)` (note `r_w[n_eff..n]` are already constrained 0 in `pred`!):
        let pool = disjoint_pool(all_wires, &[&pred, &r_w[125..n_eff], &[tgt]]);
        b.mcx_dirty(&pred, tgt, &pool);
        b.zero_test(&pred, &r_w[125..n_eff], tgt, &pool);
    }

    for j in n_eff..n { b.x(r_w[j]); }
    for j in 0..spec.top_bits {
        if (spec.top_val >> j) & 1 == 0 { b.x(r_w[top_start + j]); }
    }
    for z in 0..t_zeros { b.x(r_w[z]); }
}

/// 1-control marked-span emitter (single clean control `c`, 1 dirty loan `d0`):
/// spans inside `[1, 0xE001, _, _] .. [1, 0xE002, _, _]` are emitted via `emit_controlled`; unmarked spans UNCONTROLLED!
fn emit_marked_gated1(b: &mut Builder, c: u16, d0: u16, marked_rows: &[Row]) {
    let mut gated = false;
    let mut gbuf: Vec<Row> = Vec::new();
    for &row in marked_rows {
        if row[0] == 1 && row[1] == 0xE001 {
            assert!(!gated, "emit_marked_gated1: nested 0xE001");
            gated = true;
            gbuf.clear();
        } else if row[0] == 1 && row[1] == 0xE002 {
            assert!(gated, "emit_marked_gated1: unmatched 0xE002");
            emit_controlled(b, c, d0, &gbuf);
            gbuf.clear();
            gated = false;
        } else if gated {
            gbuf.push(row);
        } else {
            b.rows.push(row);
        }
    }
    assert!(!gated, "emit_marked_gated1: unclosed 0xE001");
}

/// 1-control emitter for `{X, CX, CCX, Z(cl_bit)}` sub-circuits.
fn emit_controlled1_with_z(b: &mut Builder, c: u16, d0: u16, sub_rows: &[Row]) {
    let mut span_start = 0usize;
    for (i, &row) in sub_rows.iter().enumerate() {
        if row[0] == 7 {
            if span_start < i {
                emit_controlled(b, c, d0, &sub_rows[span_start..i]);
            }
            b.cz_via_dirty(c, row[1], row[2], d0);
            span_start = i + 1;
        }
    }
    if span_start < sub_rows.len() {
        emit_controlled(b, c, d0, &sub_rows[span_start..]);
    }
}

/// 1-control diagonal phase emitter (gates ONLY classical-Z `[7, q, m, NONE]` on `c == 1`).
fn emit_phase_gated1(b: &mut Builder, c: u16, d0: u16, sub_rows: &[Row]) {
    for &row in sub_rows {
        assert_ne!(row[0], 9, "emit_phase_gated1 requires no ungated CZ rows");
        if row[0] == 7 {
            b.cz_via_dirty(c, row[1], row[2], d0);
        } else {
            b.rows.push(row);
        }
    }
}

/// STAGE 1B (`M1_620_Hi`): runs on `r >= 2^{125}` (`17`-band `S7b_620^dagger` + `Hmr(k)`), exact identity on `r < 2^{125}`!
/// Maps `|r, Y_in, 0^{127}>` ->
///   - `r < 2^{125}`:  `|r, Y_in, 0^{127}>` (untouched, 0 phase)
///   - `r >= 2^{125}`: `|r, Y_out, 0^{127}>` with phase `(-1)^{<k >> t_eff, m_k_lo> ^ <k[hi], hi_bits>}`!
fn emit_m1_620_hi<F: FnMut() -> u16>(
    b: &mut Builder,
    r_w: &[u16],
    y: &[u16],
    clean: &[u16],
    d0_ctrl: u16,
    mut alloc_bit: F,
    all_wires: &[u16],
) -> M1Receipt620 {
    let n = r_w.len();
    assert_eq!(n, 131);
    assert_eq!(y.len(), 256);
    assert_eq!(clean.len(), 127);
    let g_band = clean[0];
    let mut hi_bits: Vec<(M1BandSpec620, usize, u16)> = Vec::new();
    let c_u128 = 0x1_0000_03d1u128;

    for spec in m1_band_specs_620() {
        if spec.t_shift < 4 {
            let n_eff = n - spec.hi_zero_bits;
            let top_start = n_eff - spec.top_bits;
            let w_eff = n_eff - spec.t_shift;
            toggle_m1_band_620(b, r_w, spec, g_band, all_wires);
            b.cx(g_band, r_w[spec.t_shift]);
            if spec.top_val > 0 {
                for j in 0..spec.top_bits {
                    if (spec.top_val >> j) & 1 != 0 {
                        b.cx(g_band, r_w[top_start + j]);
                    }
                }
            }
            let r_mid = &r_w[spec.t_shift + 1..top_start];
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
            let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
            rem.extend_from_slice(&clean[1..127]);
            rem.extend_from_slice(&b_w);
            let eff_top_bits = if spec.top_val > 0 { spec.top_bits } else { 0 };
            assert_eq!(rem.len(), 1 + r_mid.len() + eff_top_bits);

            let en = [g_band];
            let y_lo = &y[0..spec.t_shift];
            let y_hi = &y[spec.t_shift..256];

            // Exact reverse of S7b_620_odd_band (Steps 5 & 6): maps (Y_in, 0) -> (Y_out, k >> t_shift)!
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

            // Erase rem[125] (= clean[126] = k[125 + t_shift]) FIRST -> frees clean[126] as tmp_hmr for b_w!
            let m125 = alloc_bit();
            b.hmr(clean[126], m125);
            hi_bits.push((spec, 125 + spec.t_shift, m125));
            for (idx, &bw) in b_w.iter().enumerate() {
                let mb = alloc_bit();
                b.cswap(g_band, clean[126], bw);
                b.hmr(clean[126], mb);
                hi_bits.push((spec, 126 + idx + spec.t_shift, mb));
            }

            if spec.top_val > 0 {
                for j in 0..spec.top_bits {
                    if (spec.top_val >> j) & 1 != 0 {
                        b.cx(g_band, r_w[top_start + j]);
                    }
                }
            }
            b.cx(g_band, r_w[spec.t_shift]);
            toggle_m1_band_620(b, r_w, spec, g_band, all_wires);
        } else {
            // 16 | r && r >= 2^{125}:
            toggle_m1_band_620(b, r_w, spec, g_band, all_wires);
            let r_16 = &r_w[4..n]; // 127 wires
            let mut rem: Vec<u16> = Vec::with_capacity(127);
            rem.extend_from_slice(&clean[1..127]);
            rem.push(r_w[0]);
            let all_no_g = all_wires_without(all_wires, &[g_band, d0_ctrl]);
            let mut sub = Builder::new();
            sub.opt627 = true;
            let y_hi2 = &y[4..256];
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
            sub.reverse(|s| {
                for sh in 0..64usize {
                    if (c_u128 >> sh) & 1 != 0 {
                        asym_0fire_no_ov(s, &rem, y_hi2, sh, true, &all_no_g);
                    }
                }
                add_ylo_c4(s, y_hi2, true);
                let mut y_rot: Vec<u16> = Vec::with_capacity(256);
                y_rot.extend_from_slice(y_hi2);
                y_rot.extend_from_slice(&y[0..4]);
                let mut k_cur = rem.clone();
                divide_reduced_0clean(s, r_16, &mut y_rot, &mut k_cur);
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

            let m125 = alloc_bit();
            b.hmr(clean[126], m125);
            hi_bits.push((spec, 129, m125));
            let m126 = alloc_bit();
            b.cswap(g_band, clean[126], r_w[0]);
            b.hmr(clean[126], m126);
            hi_bits.push((spec, 130, m126));

            toggle_m1_band_620(b, r_w, spec, g_band, all_wires);
        }
    }

    // Synchronized Hmr of clean[1..126] (`(k >> t_eff)[0..125]` on A-Hi U B, `0` on A-Lo!):
    let mut m_k_lo: Vec<u16> = Vec::with_capacity(125);
    for j in 0..125usize {
        let mb = alloc_bit();
        b.hmr(clean[1 + j], mb);
        m_k_lo.push(mb);
    }

    M1Receipt620 { m_k_lo, hi_bits }
}

/// STAGES 1A + 2 + 3 (`A-Lo`: `r < 2^{125}`, `n_lo = 125`):
/// 1-control `a_lo = clean[126]`, `h0 = clean[125]`, `pass_sub = pass[2..106] ++ r[125..131]` (`vw = 617`).
/// Maps `A-Lo` `|r, Y_in, 0^{127}> -> |r, Y_out, 0^{127}>` (0 phase!), and is EXACT identity on `r >= 2^{125}`!
fn emit_mul_620_alo<F: FnMut() -> u16>(
    b: &mut Builder,
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    mut alloc_bit: F,
    omit_sg1_mutant: bool,
    omit_bit2_mutant: bool,
    omit_sg2_mutant: bool,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n_lo = 125usize;
    let d0_ctrl = pass[0];
    let a_lo = clean[126]; // clean 0 on ALL inputs!
    let h0 = clean[125];   // clean 0 on ALL inputs!
    let r_lo = &r[0..n_lo];
    let k_lo = &clean[0..n_lo];
    let mut pass_sub: Vec<u16> = Vec::with_capacity(110);
    pass_sub.extend_from_slice(&pass[2..106]);
    pass_sub.extend_from_slice(&r[125..131]);
    assert_eq!(pass_sub.len(), 110);

    let m_alo_base = alloc_bit();
    for _ in 1..n_lo { let _ = alloc_bit(); }
    let m_bit1 = alloc_bit();
    for _ in 1..n_lo { let _ = alloc_bit(); }
    let m_bit2 = alloc_bit();
    let m_sg1 = alloc_bit();
    let m_sg2 = alloc_bit();

    // Compute a_lo = [r[125..131] == 0] into clean[126]:
    {
        let p_alo = disjoint_pool(all_wires, &[&r[125..131], &[a_lo]]);
        b.zero_test(&[], &r[125..131], a_lo, &p_alo);
    }

    // Step 1A: M1_0clean on A-Lo (`a_lo == 1`):
    {
        let all_no_alo = all_wires_without(all_wires, &[a_lo, d0_ctrl]);
        let mut sub = Builder::new();
        sub.spare = false;
        sub.opt627 = true;
        emit_m1_0clean_inplace(&mut sub, r_lo, y_in, k_lo, prime, &all_no_alo);
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(b, a_lo, d0_ctrl, &sub.rows);
    }

    // Step 2 + 3: ymask on n_lo = 125, 1-control gated on `a_lo`:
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

    // Step 2: respre on A-Lo -> Hmr(k_lo[0..125] -> m_alo_base):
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

    // Step 3: 3x UNCONTROLLED relay_only (flip k_lo[0] on !a_lo so relay_only is identity on A-Hi U B!):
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

    // Uncompute a_lo -> 0:
    {
        let p_alo = disjoint_pool(all_wires, &[&r[125..131], &[a_lo]]);
        b.zero_test(&[], &r[125..131], a_lo, &p_alo);
    }
}

/// 1-LSB-consuming Horner on odd `r_eff = 1 + 2*r_mid + top_val*2^{1+m}` (`r_eff >= 2^{125}`):
/// `rem` (len `w`) enters with `rem[0..w-1] == 0`, `rem[w-1] == u_lsb`; `u_hi` has len `w - 2`.
/// Computes `rem <- (-P * (2 * u_hi + u_lsb)) mod r_eff`!
fn horner_consume_1lsb_const_r_odd(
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
    let l = u_hi.len();
    assert_eq!(w, 1 + r_mid.len() + top_bits);
    assert_eq!(l, w - 2);
    mcswap(b, ctrls, rem[0], rem[w - 1], all_wires);
    echo_2neg256_p_1bit_const_r_odd(b, ctrls, rem, r_mid, top_bits, top_val, all_wires);
    let fast = can_fast_horner_620(w, l, top_bits, top_val);
    {
        let mut va = VirtualAccConst::new(rem);
        let n_hlv = if fast { 1 } else { l + 1 };
        for _ in 0..n_hlv {
            va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
    }
    horner_s7_const_r_odd_fast_ex(b, ctrls, rem, u_hi, 0, r_mid, top_bits, top_val, all_wires, false, 0, None);
    {
        let mut va = VirtualAccConst::new(rem);
        va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
        va.finish(b, ctrls, all_wires);
    }
}

