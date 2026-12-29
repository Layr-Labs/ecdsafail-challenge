// =========================================================================
// 7. COMPLETE `Q = 620` `DIV_620` EMITTER (`n = 131, C = 127`, `I4`)
// Included inside `div_p0b_620.rs` right after `div_p0b_620_ext.rs`.
// =========================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
struct S3bBandPred {
    m_fin: usize,    // 1..=8 (8 means >= 8!)
    t_mode: u8,      // 0: odd (t==0), 1: t==1, 2: t==2, 3: t>=3, 4: t>=2, 5: any t!
    top_bits: usize, // 0..=4 (on r'[k_fin - 1 - top_bits .. k_fin - 1] for t==0, or r'[k_fin - 1 - top_bits .. k_fin - 1] for t==1)
    top_val: usize,
}

#[derive(Clone, Copy)]
enum S3bRepayTarget {
    Sign,
    UPos(usize),
}

struct S3bRepayEntry {
    pred: S3bBandPred,
    tgt: S3bRepayTarget,
    m_bit: u16,
}

/// Exact `t >= 3` (`8 | r'`) eighth-modulus Horner (`acc_8` len `w_8 = k_fin - 3`, `m_8 = r'[3..k_fin-1]` len `w_8 - 1`,
/// `u_hi3 = u_pos[3..k_fin-1]` len `w_8 - 1`, `u_1 = u_pos[1]`, `u_2 = u_pos[2]`, implicit `u_pos[0] === 1`):
/// Computes `acc_8 = 2^{-3} * ((-P * u_pos) - (4*u_2 + 2*u_1 + 1)) mod r_8` (exact for BOTH odd and even `r_8`!).
fn horner_even_eighth_top1_ctrl(
    b: &mut Builder,
    ctrls: &[u16],
    acc_8: &[u16],
    u_hi3: &[u16],
    u_1: u16,
    u_2: u16,
    m_8: &[u16],
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let w_8 = acc_8.len();
    assert!(w_8 >= 35 && m_8.len() == w_8 - 1 && u_hi3.len() == w_8 - 1);
    short_naf_0clean_top1_core(b, ctrls, acc_8, u_hi3, m_8, all_wires);
    let mut cc_u1 = Vec::with_capacity(ctrls.len() + 1);
    cc_u1.extend_from_slice(ctrls);
    cc_u1.push(u_1);
    let mut cc_u2 = Vec::with_capacity(ctrls.len() + 1);
    cc_u2.extend_from_slice(ctrls);
    cc_u2.push(u_2);
    // Add ((-P - 1)/8) * (1 + 2*u_1 + 4*u_2) = (-2^253 + 2^29 + 2^7 - 2^3 + 2^1) * (1 + 2*u_1 + 4*u_2):
    {
        let mut va = VirtualAcc::new(acc_8);
        for _ in 0..255 { va.hlv_top1(b, ctrls, m_8, None, all_wires); }
        va.sub2t_top1(b, &cc_u2, m_8, all_wires); // j = 255: -2^255 * u_2
        va.dbl_top1(b, ctrls, m_8, None, all_wires); // j = 254
        va.sub2t_top1(b, &cc_u1, m_8, all_wires); // -2^254 * u_1
        va.dbl_top1(b, ctrls, m_8, None, all_wires); // j = 253
        va.sub2t_top1(b, ctrls, m_8, all_wires); // -2^253 * 1
        for j in (0..253usize).rev() {
            va.dbl_top1(b, ctrls, m_8, None, all_wires);
            if matches!(j, 31 | 9 | 3) { va.add2t_top1(b, &cc_u2, m_8, all_wires); }
            else if j == 5 { va.sub2t_top1(b, &cc_u2, m_8, all_wires); }
            if matches!(j, 30 | 8 | 2) { va.add2t_top1(b, &cc_u1, m_8, all_wires); }
            else if j == 4 { va.sub2t_top1(b, &cc_u1, m_8, all_wires); }
            if matches!(j, 29 | 7 | 1) { va.add2t_top1(b, ctrls, m_8, all_wires); }
            else if j == 3 { va.sub2t_top1(b, ctrls, m_8, all_wires); }
        }
        va.finish(b, ctrls, all_wires);
    }
    // Even fill on r_8: `(C * u_hi3 + (C-1)/8 * (1 + 2*u_1 + 4*u_2)) mod 2^{t_8}`
    let pool_u = disjoint_pool(all_wires, &[u_hi3, &[u_1, u_2]]);
    mul_c_inplace_mod2m(b, u_hi3, &prime.c_naf, &pool_u);
    b.inc_dirty(&[], &u_hi3[29..], None, &pool_u);
    b.inc_dirty(&[], &u_hi3[7..], None, &pool_u);
    b.dec_dirty(&[], &u_hi3[3..], None, &pool_u);
    b.inc_dirty(&[], &u_hi3[1..], None, &pool_u);
    b.inc_dirty(&[u_1], &u_hi3[30..], None, &pool_u);
    b.inc_dirty(&[u_1], &u_hi3[8..], None, &pool_u);
    b.dec_dirty(&[u_1], &u_hi3[4..], None, &pool_u);
    b.inc_dirty(&[u_1], &u_hi3[2..], None, &pool_u);
    b.inc_dirty(&[u_2], &u_hi3[31..], None, &pool_u);
    b.inc_dirty(&[u_2], &u_hi3[9..], None, &pool_u);
    b.dec_dirty(&[u_2], &u_hi3[5..], None, &pool_u);
    b.inc_dirty(&[u_2], &u_hi3[3..], None, &pool_u);

    adjust_even_0clean_top1_ctrl(b, ctrls, m_8, acc_8, Some(u_hi3), true, all_wires);
    {
        let pool_cp = disjoint_pool(all_wires, &[acc_8, m_8, u_hi3, ctrls]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..(w_8 - 2) {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls);
                cc.push(m_8[i + 1]);
                cc.push(u_hi3[i]);
                b.mcx_dirty(&cc, acc_8[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_8, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_8, None, &pool_cp);
    }

    b.dec_dirty(&[u_2], &u_hi3[3..], None, &pool_u);
    b.inc_dirty(&[u_2], &u_hi3[5..], None, &pool_u);
    b.dec_dirty(&[u_2], &u_hi3[9..], None, &pool_u);
    b.dec_dirty(&[u_2], &u_hi3[31..], None, &pool_u);
    b.dec_dirty(&[u_1], &u_hi3[2..], None, &pool_u);
    b.inc_dirty(&[u_1], &u_hi3[4..], None, &pool_u);
    b.dec_dirty(&[u_1], &u_hi3[8..], None, &pool_u);
    b.dec_dirty(&[u_1], &u_hi3[30..], None, &pool_u);
    b.dec_dirty(&[], &u_hi3[1..], None, &pool_u);
    b.inc_dirty(&[], &u_hi3[3..], None, &pool_u);
    b.dec_dirty(&[], &u_hi3[7..], None, &pool_u);
    b.dec_dirty(&[], &u_hi3[29..], None, &pool_u);
    b.reverse(|b| mul_c_inplace_mod2m(b, u_hi3, &prime.c_naf, &pool_u));
}

/// Exact `t = 2` (`4 || r'`) odd-modulus `R_4 = (-P * u_hi2 + ((-P - 1)/4)*(1 + 2*u_1)) mod r_odd` on `rem` (len `k_fin - 2`,
/// where `r_odd = 1 + 2*r_mid + top_val*2^{1+m}`!).
fn horner_t2_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    u_hi2: &[u16],
    u_1: u16,
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    let chunk_w = w - 1;
    if can_fast_horner_620(w, u_hi2.len(), top_bits, top_val) && u_hi2.len() <= chunk_w && (u_hi2.len() + 33) >= chunk_w + 32 {
        horner_s7_const_r_odd_fast_ex(b, ctrls, rem, u_hi2, 0, r_mid, top_bits, top_val, all_wires, true, 2, Some(u_1));
        return;
    }
    horner_s7_const_r_odd_fast(b, ctrls, rem, u_hi2, 0, r_mid, top_bits, top_val, all_wires);
    let mut cc_u1 = Vec::with_capacity(ctrls.len() + 1);
    cc_u1.extend_from_slice(ctrls);
    cc_u1.push(u_1);
    let mut va = VirtualAccConst::new(rem);
    for _ in 0..255 { va.hlv(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); }
    va.sub1(b, &cc_u1, r_mid, top_bits, top_val, all_wires); // j=255
    va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires); // j=254
    va.sub1(b, ctrls, r_mid, top_bits, top_val, all_wires); // -2^254
    for j in (0..254usize).rev() {
        va.dbl(b, ctrls, r_mid, top_bits, top_val, None, false, all_wires);
        if matches!(j, 31 | 9 | 3) { va.add1(b, &cc_u1, r_mid, top_bits, top_val, all_wires); }
        else if j == 5 { va.sub1(b, &cc_u1, r_mid, top_bits, top_val, all_wires); }
        if matches!(j, 30 | 8 | 2) { va.add1(b, ctrls, r_mid, top_bits, top_val, all_wires); }
        else if j == 4 { va.sub1(b, ctrls, r_mid, top_bits, top_val, all_wires); }
    }
    va.finish(b, ctrls, all_wires);
}

/// Toggle `tgt ^= [pred matches (hi_flag, r_reg)]`, where `r_reg[0..=131] = [0^{m_fin} | rev(r')]` (`r_rev[i] = r_reg[131 - i]`)!
fn toggle_s3b_band_pred(
    b: &mut Builder,
    hi_flag: u16,
    r_reg: &[u16], // len 132
    pred: S3bBandPred,
    tgt: u16,
    all_wires: &[u16],
) {
    let n = 131usize;
    assert_eq!(r_reg.len(), n + 1);
    let r_rev = |i: usize| r_reg[n - i];
    let mut pos: Vec<u16> = Vec::with_capacity(16);
    let mut neg: Vec<u16> = Vec::with_capacity(16);
    pos.push(hi_flag);
    if pred.m_fin == 8 {
        // m_fin >= 8: r_reg[1..8] == 0^7
        for j in 1..8 { neg.push(r_reg[j]); }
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

/// Exact `Q = 620` (`n = 131, C = 127`) Regime A-Hi / B packer (`y_252[252]` + `k_b[w_r]` -> `Z_k[256]` + `0^{w_r - 4}`):
/// `w_r in 127..=131`, implicit top bit `r[w_r - 1] === 1` when `all(en) == 1`.
/// Output layout: `y_252[0..252] = Z_k[0..252]`, `k_b[w_r - 4..w_r] = Z_k[252..256]`, `k_b[0..w_r - 4] = 0^{w_r - 4}`!
fn pack_zk_hi_top1_620(
    b: &mut Builder,
    en: &[u16],
    r_lo: &[u16],  // w_r - 1 wires
    y_252: &[u16], // 252 wires
    k_b: &[u16],   // w_r wires
    all_wires: &[u16],
) {
    let w_r = k_b.len();
    assert!((127..=131).contains(&w_r));
    assert_eq!(r_lo.len(), w_r - 1);
    assert_eq!(y_252.len(), 252);
    let q_bits = 257 - w_r; // 130..=126
    // Forward division of Z_k = y_252[0..252] ++ k_b[w_r - 4..w_r] by r = r_lo + 2^{w_r - 1} with k_b[0..w_r - 4] = 0:
    //   y_252[q_bits..252] has `252 - q_bits = w_r - 5` bits -> swap into k_b[0..w_r - 5]!
    //   k_b[w_r - 4..w_r] (`4` bits: Z_k[252..256]) -> shift down by 1 into k_b[w_r - 5..w_r - 1], leaving k_b[w_r - 1] = 0!
    //   y_252[250] (`r_top_tmp`) and y_252[251] (`hi_bit`) are clean 0 (since `q_bits <= 130 < 250`)!
    b.reverse(|b| {
        for i in 0..(w_r - 5) {
            mcswap(b, en, y_252[q_bits + i], k_b[i], all_wires);
        }
        // Shift k_b[w_r - 4..w_r] down by 1 into k_b[w_r - 5..w_r - 1] (k_b[w_r - 5] is clean 0!):
        for i in (w_r - 5)..(w_r - 1) {
            mcswap(b, en, k_b[i], k_b[i + 1], all_wires);
        }
        let r_top_tmp = y_252[250];
        let hi_bit = y_252[251];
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
            let yj = y_252[j];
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

pub fn emit_div_620_n131(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_div_620_impl(r, y_in, clean, pass, bit0, false, false)
}

pub fn emit_div_620_poison(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_div_620_impl(r, y_in, clean, pass, bit0, true, false)
}

fn emit_div_620_impl(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    omit_ms1_mutant: bool,
    omit_s6a_phase_mutant: bool,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    let n = r.len();
    assert_eq!(n, 131);
    assert_eq!(y_in.len(), 256);
    assert_eq!(clean.len(), 127);
    assert_eq!(pass.len(), 106);
    let width = 620usize;
    let n_lo5 = 126usize;
    {
        let mut lanes: Vec<u16> = Vec::with_capacity(width);
        lanes.extend_from_slice(r);
        lanes.extend_from_slice(y_in);
        lanes.extend_from_slice(clean);
        lanes.extend_from_slice(pass);
        lanes.sort_unstable();
        assert!(lanes.iter().copied().eq(0..width as u16), "emit_div_620 requires bijection on 0..620");
    }

    let prime = PrimeSpec::secp256k1();
    let d0_ctrl = pass[0];
    let mut next_bit = bit0;
    let mut alloc_bit = || -> u16 {
        let bt = next_bit;
        next_bit += 1;
        bt
    };
    let m_s1 = alloc_bit(); // shared by A-Lo, B7a, B8+
    let mut m_gu: Vec<u16> = Vec::with_capacity(125);
    for _ in 0..125 { m_gu.push(alloc_bit()); }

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

    // ---- STAGE 1: `divide_reduced_620_r256` (8 zero-gate shifts, r >= 256) ----
    let l_lo: Vec<u16> = r.to_vec();
    let mut y: Vec<u16> = y_in.to_vec();
    let mut r_lo: Vec<u16> = clean.to_vec();
    let [r_top, sign, l_top, hi] = divide_reduced_620_r256(&mut b, &l_lo, &mut y, &mut r_lo);
    let y_orig_248 = y;
    assert_eq!(y_orig_248.len(), 248);
    assert_eq!(r_lo.len(), n);
    // hi = r[126] | r[127] | r[128] | r[129] | r[130] (0 on A-Lo r < 2^126, 1 on A-Hi U B r >= 2^126!)
    {
        let pool_hi = disjoint_pool(&all_wires, &[&l_lo[126..131], &[hi]]);
        b.x(hi);
        b.zero_test(&[], &l_lo[126..131], hi, &pool_hi);
    }
    mark_stage("S1_P0a_r256", &mut b.rows, &mut prev_len);

    // ---- STAGE 2: Unconditional n=131 Walk #1 (1-cache `[l_top]`) ----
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
        }).expect("DIV_620 Walk1");
    }
    mark_stage("S2_Walk1", &mut b.rows, &mut prev_len);

    let y_clean: &[u16] = &y_orig_248[130..248]; // 118 clean wires on A-Hi U B!
    let y_extra: &[u16] = &y_orig_248[126..130]; // 4 extra wires (r >= 2^{127..130})!
    let all_no_hi = all_wires_without(&all_wires, &[hi, d0_ctrl]);

    // ---- STAGE 3A_LO Part 1 (`A-Lo`: hi == 0, n_lo5 = 126) ----
    // Step 3A.0: Compress 4 guaranteed zero bits of g (`l_lo[m_fin - 4 .. m_fin]`) -> `l_lo[127..131]`!
    {
        let mut sub_3a0 = Builder::new();
        sub_3a0.opt627 = true;
        let flag = r_reg[0]; // === 0 on A-Lo!
        for i in 2..(n - 4) {
            if i == 2 {
                sub_3a0.cx(r_reg[6], flag);
            } else {
                let pool_f = disjoint_pool(&all_no_hi, &[&r_reg[6..=i + 4], &[flag]]);
                sub_3a0.zero_test(&[r_reg[i + 4]], &r_reg[6..i + 4], flag, &pool_f);
            }
            sub_3a0.cswap(flag, l_lo[i], l_lo[i + 4]);
        }
        let pool_end = disjoint_pool(&all_no_hi, &[&r_reg[6..n], &[flag]]);
        sub_3a0.x(flag);
        sub_3a0.zero_test(&[], &r_reg[6..n], flag, &pool_end);
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub_3a0.rows);
        b.x(hi);
    }

    let l_126: Vec<u16> = l_lo[0..n_lo5 + 1].to_vec(); // len 127
    let r_126: Vec<u16> = r_reg[5..=n].to_vec();       // len 127, r_126[0] = r_reg[5] === 0 on A-Lo!
    let r_rev_lo: Vec<u16> = (0..=n_lo5).map(|i| r_126[n_lo5 - i]).collect();
    let l_rev_lo: Vec<u16> = (0..=n_lo5).map(|i| l_126[n_lo5 - i]).collect();
    let mut y_lo_254: Vec<u16> = y_orig_248.clone();
    y_lo_254.push(r_reg[0]);
    y_lo_254.push(r_reg[1]);
    y_lo_254.push(r_reg[2]);
    y_lo_254.push(l_top);
    y_lo_254.push(r_reg[3]);
    y_lo_254.push(r_reg[4]);
    assert_eq!(y_lo_254.len(), 254);
    let fire_s3a = y_lo_254[251]; // l_top === 0 on A-Lo!

    {
        let mut sub = Builder::new();
        sub.opt627 = true;
        let toggle_rp_eq1 = |b: &mut Builder, tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo5], &[tgt]]);
            b.zero_test(&[r_rev_lo[0]], &r_rev_lo[1..n_lo5], tgt, &pool);
        };
        let toggle_rp_eq2 = |b: &mut Builder, tgt: u16| {
            let mut z = Vec::with_capacity(n_lo5 - 1);
            z.push(r_rev_lo[0]);
            z.extend_from_slice(&r_rev_lo[2..n_lo5]);
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo5], &[tgt]]);
            b.zero_test(&[r_rev_lo[1]], &z, tgt, &pool);
        };
        let toggle_rp_ge3 = |b: &mut Builder, tgt: u16| {
            b.x(tgt);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[..n_lo5], &[tgt]]);
            b.zero_test(&[r_rev_lo[0]], &r_rev_lo[2..n_lo5], tgt, &pool);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
        };
        let negate_lrev = |b: &mut Builder, en: u16| {
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo5], &l_rev_lo, &[en]]);
            b.reverse(|b| add_leading_inner_624(b, &[en], &r_rev_lo[1..n_lo5], &l_rev_lo[2..=n_lo5], &pool, false));
            for &v in &l_rev_lo[..n_lo5] { b.cx(en, v); }
            toggle_kfin_suffix(b, &[en], &r_rev_lo, 0, n_lo5, &l_rev_lo[..n_lo5], &pool);
            let pool_a = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo5], &l_rev_lo, &[en]]);
            b.ttk_ctrl_add(&[en], &r_rev_lo[0..n_lo5], &l_rev_lo[0..n_lo5], Some(l_rev_lo[n_lo5]), &pool_a);
            b.inc_dirty(&[en], &l_rev_lo, None, &pool_a);
        };
        let xor_gt_half = |b: &mut Builder, en: u16, tgt: u16| {
            let xor_k = |b: &mut Builder| {
                let a: Vec<_> = r_rev_lo[1..n_lo5].iter().rev().copied().collect();
                let x: Vec<_> = l_rev_lo[2..=n_lo5].iter().rev().copied().collect();
                let pool = disjoint_pool(&all_no_hi, &[&a, &x, &[tgt, en]]);
                first_bit_624(b, &a, &x, false, &[en], tgt, &pool);
            };
            b.cx(en, tgt);
            xor_k(b);
            let pool_sub = disjoint_pool(&all_no_hi, &[&r_rev_lo[1..n_lo5], &l_rev_lo, &[en, tgt]]);
            let d_pad = pool_sub[0];
            let pool_s2 = &pool_sub[1..];
            let mut half_r_pad = Vec::with_capacity(n_lo5);
            half_r_pad.extend_from_slice(&r_rev_lo[1..n_lo5]);
            half_r_pad.push(d_pad);
            b.ttk_ctrl_sub(&[en], &half_r_pad, &l_rev_lo[0..n_lo5], Some(l_rev_lo[n_lo5]), pool_s2);
            b.inc_dirty(&[en, d_pad], &l_rev_lo[n_lo5 - 1..=n_lo5], None, pool_s2);
            b.dec_dirty(&[en], &l_rev_lo, None, pool_s2);
            xor_k(b);
            b.inc_dirty(&[en], &l_rev_lo, None, pool_s2);
            b.dec_dirty(&[en, d_pad], &l_rev_lo[n_lo5 - 1..=n_lo5], None, pool_s2);
            b.ttk_ctrl_add(&[en], &half_r_pad, &l_rev_lo[0..n_lo5], Some(l_rev_lo[n_lo5]), pool_s2);
        };
        {
            toggle_rp_ge3(&mut sub, fire_s3a);
            sub.ccx(fire_s3a, y_lo_254[0], sign);
            let en_neg = r_rev_lo[n_lo5];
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

        // S3a_lo ge11 UNCONTROLLED: ge11_sw = n_lo5 - 9 = 117 <= 118 = y_clean.len()!
        {
            let en = r_rev_lo[n_lo5];
            let ge11_sw = n_lo5 - 9; // 117
            for i in 0..ge11_sw { b.cswap(hi, r_rev_lo[10 + i], y_clean[i]); }
            let pool_e = disjoint_pool(&all_wires, &[&r_rev_lo[10..n_lo5], &[en]]);
            b.x(en);
            b.zero_test(&[], &r_rev_lo[10..n_lo5], en, &pool_e);
            pack_z_exact_dyn_ge11_254_n127(&mut b, en, &r_rev_lo, &l_rev_lo, &y_lo_254, &all_wires);
            b.zero_test(&[], &r_rev_lo[10..n_lo5], en, &pool_e);
            b.x(en);
            for i in (0..ge11_sw).rev() { b.cswap(hi, r_rev_lo[10 + i], y_clean[i]); }
        }
        // S3a_lo kv = 1..=10 UNCONTROLLED:
        {
            let en = r_rev_lo[n_lo5];
            b.cswap(hi, r_rev_lo[n_lo5], y_clean[0]);
            b.cswap(hi, r_rev_lo[n_lo5 - 1], y_clean[1]);
            b.cswap(hi, r_rev_lo[n_lo5 - 2], y_clean[2]);
            b.cx(hi, r_rev_lo[n_lo5 - 2]);
            for kv in 1..=10usize {
                let pool_e = disjoint_pool(&all_wires, &[&r_rev_lo[kv - 1..n_lo5], &[en]]);
                b.zero_test(&[r_rev_lo[kv - 1]], &r_rev_lo[kv..n_lo5], en, &pool_e);
                pack_z_exact_fixed_k(&mut b, en, &r_rev_lo, &l_rev_lo, &y_lo_254, kv, r_rev_lo[n_lo5 - 1], &all_wires);
                b.zero_test(&[r_rev_lo[kv - 1]], &r_rev_lo[kv..n_lo5], en, &pool_e);
            }
            b.cx(hi, r_rev_lo[n_lo5 - 2]);
            b.cswap(hi, r_rev_lo[n_lo5 - 2], y_clean[2]);
            b.cswap(hi, r_rev_lo[n_lo5 - 1], y_clean[1]);
            b.cswap(hi, r_rev_lo[n_lo5], y_clean[0]);
        }
        {
            let mut sub_g0 = Builder::new();
            sub_g0.opt627 = true;
            sub_g0.cx(l_rev_lo[0], l_rev_lo[n_lo5]);
            let pool_g0 = disjoint_pool(&all_no_hi, &[&l_rev_lo]);
            sub_g0.zero_test(&[], &l_rev_lo[1..=n_lo5], l_rev_lo[0], &pool_g0);
            b.x(hi);
            emit_controlled(&mut b, hi, d0_ctrl, &sub_g0.rows);
            b.x(hi);
        }
        b.cswap(hi, r_rev_lo[n_lo5], y_clean[0]);
        b.cswap(hi, r_rev_lo[n_lo5 - 1], y_clean[1]);
        b.cswap(hi, l_rev_lo[0], y_clean[2]);
        b.cx(hi, r_rev_lo[n_lo5 - 1]);
        stage3b_lo_n127_cases123(&mut b, &r_rev_lo, &l_rev_lo, &y_lo_254, &prime, &all_wires);
        b.cx(hi, r_rev_lo[n_lo5 - 1]);
        b.cswap(hi, l_rev_lo[0], y_clean[2]);
        b.cswap(hi, r_rev_lo[n_lo5 - 1], y_clean[1]);
        b.cswap(hi, r_rev_lo[n_lo5], y_clean[0]);

        b.x(hi);
        {
            let mut y_255 = Vec::with_capacity(255);
            y_255.extend_from_slice(&y_lo_254);
            y_255.push(l_rev_lo[n_lo5]);
            b.x(l_rev_lo[n_lo5]);
            horner_0clean_top1_ctrl(&mut b, &[hi, r_rev_lo[n_lo5 - 1]], &l_rev_lo[..n_lo5], &y_255, &r_rev_lo[..n_lo5 - 1], &prime, &all_wires);
            b.x(l_rev_lo[n_lo5]);
        }
        let mut sub_post = Builder::new();
        sub_post.opt627 = true;
        {
            let mut z2 = Vec::with_capacity(n_lo5 - 1);
            z2.push(r_rev_lo[0]);
            z2.extend_from_slice(&r_rev_lo[2..n_lo5]);
            let pool_eq2 = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo5], &[l_rev_lo[0]]]);
            sub_post.zero_test(&[r_rev_lo[1]], &z2, l_rev_lo[0], &pool_eq2);
        }
        {
            let en_neg = r_rev_lo[n_lo5];
            let toggle_en_neg = |b: &mut Builder| {
                b.cx(sign, en_neg);
                let pool1 = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo5], &[sign, en_neg]]);
                b.cx(r_rev_lo[1], r_rev_lo[0]);
                b.zero_test(&[sign, r_rev_lo[0]], &r_rev_lo[2..n_lo5], en_neg, &pool1);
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

    // ---- STAGE 3B_HI (`A-Hi U B`, hi == 1): B1..B8+ using `g_band = l_top`, `y_clean[k] = u_pos[3 + k]`! ----
    let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect();
    let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect();

    // Protect A-Lo's `l_top` (`g_band`!) and `r_reg[0..4]` using clean `l_lo[127..131]` (4) + `r_reg[5]` (1)!
    // (Note: `toggle_s3b_band_pred` checks `hi == 1` on ALL bands including `m_fin == 1`, so on A-Lo `g_band === 0`
    // and NO S3B_Hi band ever fires; `r_reg[0] === 0` guarantees every `b.hmr(r_reg[0])` is clean!)
    b.x(hi);
    b.cswap(hi, l_top, l_lo[127]);
    b.cswap(hi, r_reg[0], l_lo[128]);
    b.cswap(hi, r_reg[1], l_lo[129]);
    b.cswap(hi, r_reg[2], l_lo[130]);
    b.cswap(hi, r_reg[3], r_reg[5]);
    b.x(hi);

    // Now on ALL lanes: `r_reg[0] == 0`, `l_top == 0`!
    let g_band = l_top;
    let mut repay_list: Vec<S3bRepayEntry> = Vec::new();

    // Helper: inside a single isolated `g_band == 1` band (after computing `W_2` and swapping `W_2` into `l_rev_hi`),
    // erase `rem[0] = r_reg[0]` AND a list of `(wire, u_pos_idx)` entries back to 0 using `r_reg[0]`!
    // Note: wires in `y_clean` are NEVER passed here â€” they stay alive until `S5_SyncHmr`!
    let erase_band_wires = |b: &mut Builder,
                            pred: S3bBandPred,
                            u0_idx: usize,
                            extra_wires: &[(u16, usize)],
                            alloc_bit: &mut dyn FnMut() -> u16,
                            repay: &mut Vec<S3bRepayEntry>| {
        // First erase `r_reg[0]` (which holds `u_pos[u0_idx]` on this band, and `0` on all other lanes!):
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

    // Helper: `g`-trick setup/teardown for `m_fin in 2..=5`:
    //   On `g == 1` (`l_lo[1..m_fin] == 0`), `l_lo[0] == 1 -> flip to 0`!
    //   On `g >= 2` (`l_lo[1..m_fin] != 0`), `y_extra_g == 0 -> swap with l_lo[0]`!
    //   Result: `l_lo[0]` is CLEAN 0 on ALL inputs of `m_fin`!
    let setup_g_trick = |b: &mut Builder, m_fin: usize, y_ex_g: u16, is_undo: bool| {
        if m_fin == 1 {
            b.cx(g_band, l_lo[0]);
            return;
        }
        // Let `d_g` be clean? Use `r_reg[0]` (which is clean `0` BEFORE `rem` is built, AND clean `0` AFTER `erase_band_wires`!!)!
        // `r_reg[0] = g_band & [l_lo[1..m_fin] == 0]` (i.e. `g == 1`!):
        let p_g = disjoint_pool(&all_wires, &[&l_lo[1..m_fin], &[g_band, r_reg[0], l_lo[0], y_ex_g]]);
        let tog_g1 = |b: &mut Builder| {
            b.zero_test(&[g_band], &l_lo[1..m_fin], r_reg[0], &p_g);
        };
        tog_g1(b);
        if !is_undo {
            // If g == 1 (`r_reg[0] == 1`): flip l_lo[0] (1 -> 0); else (`g_band && !r_reg[0]`): swap l_lo[0] with y_ex_g!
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

    // ---- 3B.1: Unified band emitter for `m_fin in 1..=5` (`B1, B2, B3a, B4a, B5a`)! ----
    // For each `m_fin in 1..=5`, `C_rem = 125` clean wires (`r_reg[0], y_clean[118], aux[6]`):
    //   - `aux` (`6` clean wires, NOT in `y_clean`, NOT `r_reg[0]`, NOT `g_band`):
    //       m_fin=1: [hi, l_lo[0], y_extra[0], y_extra[1], y_extra[2], y_extra[3]]
    //       m_fin=2: [hi, l_lo[0], r_reg[1],   y_extra[1], y_extra[2], y_extra[3]] (g-trick uses y_extra[0])
    //       m_fin=3: [hi, l_lo[0], r_reg[1],   r_reg[2],   y_extra[2], y_extra[3]] (g-trick uses y_extra[1])
    //       m_fin=4: [hi, l_lo[0], r_reg[1],   r_reg[2],   r_reg[3],   y_extra[3]] (g-trick uses y_extra[2])
    //       m_fin=5: [hi, l_lo[0], r_reg[1],   r_reg[2],   r_reg[3],   r_reg[4]]   (g-trick uses y_extra[3])
    for m_fin in 1..=5usize {
        let k_fin = n + 1 - m_fin; // 131, 130, 129, 128, 127
        let aux6: [u16; 6] = match m_fin {
            1 => [hi, l_lo[0], y_extra[0], y_extra[1], y_extra[2], y_extra[3]],
            2 => [hi, l_lo[0], r_reg[1], y_extra[1], y_extra[2], y_extra[3]],
            3 => [hi, l_lo[0], r_reg[1], r_reg[2], y_extra[2], y_extra[3]],
            4 => [hi, l_lo[0], r_reg[1], r_reg[2], r_reg[3], y_extra[3]],
            5 => [hi, l_lo[0], r_reg[1], r_reg[2], r_reg[3], r_reg[4]],
            _ => unreachable!(),
        };
        let y_ex_g: u16 = if m_fin == 1 { 0 } else { y_extra[m_fin - 2] };

        // ---- (a) t == 0 (ODD r'): W8.2a Top-1 `k = 5 - m_fin` MSB collapse on `m_fin in 1..=3` (14 bands -> 3!) ----
        if big4_s3b_s4fwd_top1_enabled() && m_fin <= 3 {
            let k_msb = 5 - m_fin;
            let pred = S3bBandPred { m_fin, t_mode: 0, top_bits: 0, top_val: 0 };
            toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            setup_g_trick(&mut b, m_fin, y_ex_g, false);
            b.cx(g_band, r_rev_hi[0]);
            b.cx(g_band, r_reg[m_fin]);

            let mut rem: Vec<u16> = Vec::with_capacity(k_fin);
            rem.push(r_reg[0]);
            rem.push(aux6[0]);
            rem.push(aux6[1]);
            rem.extend_from_slice(y_clean);
            rem.extend_from_slice(&aux6[2..6]);
            rem.push(r_rev_hi[0]);
            rem.push(r_reg[m_fin]);
            rem.extend_from_slice(&l_rev_hi[126..k_fin - 1]);
            assert_eq!(rem.len(), k_fin);

            let r_mid = &r_rev_hi[1..k_fin - 1];
            let en = [g_band];
            horner_consume_k_msb_top1_odd(&mut b, &en, &rem, &l_rev_hi[0..126], r_mid, k_msb, &all_wires);
            negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
            let ms1 = alloc_bit();
            b.cswap(g_band, rem[0], sign);
            b.hmr(rem[0], ms1);
            b.cswap(g_band, rem[0], sign);
            repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
            gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, sign, &all_wires);
            negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);

            for j in 0..126 { b.cswap(g_band, rem[j], l_rev_hi[j]); }
            b.cswap(g_band, rem[126], l_rev_hi[k_fin - 2]);
            if big4_s3b_s4fwd_top1_break() != 1 {
                let p_rot = disjoint_pool(&all_wires, &[&l_rev_hi[126..k_fin - 1], &en]);
                b.rot_left(&en, &l_rev_hi[126..k_fin - 1], 1, &p_rot);
            }

            let ex_w: [(u16, usize); 7] = [
                (aux6[0], 1), (aux6[1], 2),
                (aux6[2], 121), (aux6[3], 122), (aux6[4], 123), (aux6[5], 124),
                (r_rev_hi[0], 125),
            ];
            erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);

            b.cx(g_band, r_reg[m_fin]);
            b.cx(g_band, r_rev_hi[0]);
            setup_g_trick(&mut b, m_fin, y_ex_g, true);
            b.cx(g_band, hi);
            toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        } else {
        let use_top1_wire = m_fin <= 4;
        let top_bits_t0 = if use_top1_wire { 4 - m_fin } else { 0 };
        let top_start_t0 = k_fin - 1 - top_bits_t0;
        for tv in 0..(1usize << top_bits_t0) {
            let pred = S3bBandPred { m_fin, t_mode: 0, top_bits: top_bits_t0, top_val: tv };
            toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            setup_g_trick(&mut b, m_fin, y_ex_g, false);
            b.cx(g_band, r_rev_hi[0]);
            if use_top1_wire { b.cx(g_band, r_reg[m_fin]); }
            for j in 0..top_bits_t0 {
                if (tv >> j) & 1 != 0 { b.cx(g_band, r_rev_hi[top_start_t0 + j]); }
            }
            let mut rem: Vec<u16> = Vec::with_capacity(k_fin);
            rem.push(r_reg[0]);
            rem.push(aux6[0]);
            rem.push(aux6[1]);
            rem.extend_from_slice(y_clean);
            rem.extend_from_slice(&aux6[2..6]);
            rem.push(r_rev_hi[0]);
            if use_top1_wire { rem.push(r_reg[m_fin]); }
            for j in 0..top_bits_t0 { rem.push(r_rev_hi[top_start_t0 + j]); }
            rem.push(l_rev_hi[k_fin - 2]);
            assert_eq!(rem.len(), k_fin);

            let r_mid = &r_rev_hi[1..top_start_t0];
            let eff_tb = top_bits_t0 + 1;
            let eff_tv = tv | (1usize << top_bits_t0);
            let en = [g_band];
            horner_consume_1msb_const_r_odd(&mut b, &en, &rem, &l_rev_hi[0..k_fin - 2], r_mid, eff_tb, eff_tv, &all_wires);
            negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, eff_tb, eff_tv, &all_wires);
            let ms1 = alloc_bit();
            b.cswap(g_band, rem[0], sign);
            b.hmr(rem[0], ms1);
            b.cswap(g_band, rem[0], sign);
            repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
            gt_const_r_half_odd(&mut b, &en, &rem, r_mid, eff_tb, eff_tv, sign, &all_wires);
            negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, eff_tb, eff_tv, &all_wires);
            for j in 0..(k_fin - 2) { b.cswap(g_band, rem[j], l_rev_hi[j]); }
            b.cswap(g_band, rem[k_fin - 2], l_rev_hi[k_fin - 2]);

            let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(10);
            ex_w.push((aux6[0], 1));
            ex_w.push((aux6[1], 2));
            for j in 0..4 { ex_w.push((aux6[2 + j], 121 + j)); }
            if use_top1_wire {
                ex_w.push((r_rev_hi[0], 125));
                if top_bits_t0 > 0 {
                    ex_w.push((r_reg[m_fin], 126));
                    for j in 0..(top_bits_t0 - 1) {
                        ex_w.push((r_rev_hi[top_start_t0 + j], 127 + j));
                    }
                }
            }
            erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);

            for j in 0..top_bits_t0 {
                if (tv >> j) & 1 != 0 { b.cx(g_band, r_rev_hi[top_start_t0 + j]); }
            }
            if use_top1_wire { b.cx(g_band, r_reg[m_fin]); }
            b.cx(g_band, r_rev_hi[0]);
            setup_g_trick(&mut b, m_fin, y_ex_g, true);
            b.cx(g_band, hi);
            toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        }
        }

        // ---- (b) t == 1 (`2 || r'`): flip `r_reg[m_fin]` (`1 -> 0`) on `m_fin in 1..=2` -> 1 band for ALL `m_fin`, consume_1msb ONLY on `m_fin == 1`! ----
        {
            let w_h = k_fin - 1;
            let use_top1_t1 = m_fin <= 2;
            let consume_1msb_t1 = m_fin == 1;
            let top_start_t1 = k_fin - 1;
            let pred = S3bBandPred { m_fin, t_mode: 1, top_bits: 0, top_val: 0 };
            toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            setup_g_trick(&mut b, m_fin, y_ex_g, false);
            b.cx(g_band, l_rev_hi[0]); // u_pos[0]: 1 -> 0!
            b.cx(g_band, r_rev_hi[1]); // r'[1]: 1 -> 0!
            if use_top1_t1 { b.cx(g_band, r_reg[m_fin]); } // r'[k_fin - 1]: 1 -> 0!

            let mut pool_ex: Vec<u16> = vec![l_rev_hi[0], r_rev_hi[0], r_rev_hi[1]];
            if use_top1_t1 { pool_ex.push(r_reg[m_fin]); }
            let mut rem: Vec<u16> = Vec::with_capacity(w_h);
            rem.push(r_reg[0]);
            rem.push(aux6[0]);
            rem.extend_from_slice(y_clean);
            rem.extend_from_slice(&aux6[1..6]);
            let need_ex = if consume_1msb_t1 { w_h - 1 - rem.len() } else { w_h - rem.len() };
            for j in 0..need_ex { rem.push(pool_ex[j]); }
            if consume_1msb_t1 { rem.push(l_rev_hi[k_fin - 2]); }
            assert_eq!(rem.len(), w_h);

            let r_mid = &r_rev_hi[2..top_start_t1];
            let eff_tb = 1usize;
            let eff_tv = 1usize;
            let en = [g_band];
            if consume_1msb_t1 {
                horner_consume_1msb_const_r_odd(&mut b, &en, &rem, &l_rev_hi[1..k_fin - 2], r_mid, eff_tb, eff_tv, &all_wires);
                let mut va = VirtualAccConst::new(&rem);
                for _ in 0..255 { va.hlv(&mut b, &en, r_mid, eff_tb, eff_tv, None, false, &all_wires); }
                va.sub1(&mut b, &en, r_mid, eff_tb, eff_tv, &all_wires);
                for j in (0..255usize).rev() {
                    va.dbl(&mut b, &en, r_mid, eff_tb, eff_tv, None, false, &all_wires);
                    if matches!(j, 31 | 9 | 3) { va.add1(&mut b, &en, r_mid, eff_tb, eff_tv, &all_wires); }
                    else if j == 5 { va.sub1(&mut b, &en, r_mid, eff_tb, eff_tv, &all_wires); }
                }
                va.finish(&mut b, &en, &all_wires);
            } else {
                horner_t1_const_r_odd(&mut b, &en, &rem, &l_rev_hi[1..k_fin - 1], r_mid, eff_tb, eff_tv, &all_wires);
            }
            complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, eff_tb, eff_tv, &all_wires);
            let ms1 = alloc_bit();
            b.cswap(g_band, rem[0], sign);
            b.hmr(rem[0], ms1);
            b.cswap(g_band, rem[0], sign);
            repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
            gt_const_r_half_odd(&mut b, &en, &rem, r_mid, eff_tb, eff_tv, sign, &all_wires);
            complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, eff_tb, eff_tv, &all_wires);

            let n_sw = if consume_1msb_t1 { w_h - 2 } else { w_h - 1 };
            for j in 0..n_sw { b.cswap(g_band, rem[j], l_rev_hi[1 + j]); }
            if consume_1msb_t1 {
                b.cswap(g_band, rem[w_h - 2], l_rev_hi[k_fin - 2]);
            }
            let zero_idx = if consume_1msb_t1 { w_h - 2 } else { w_h - 1 };
            let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(10);
            ex_w.push((aux6[0], 2));
            for idx in 120..zero_idx {
                ex_w.push((rem[idx], 1 + idx));
            }
            erase_band_wires(&mut b, pred, 1, &ex_w, &mut alloc_bit, &mut repay_list);

            if use_top1_t1 { b.cx(g_band, r_reg[m_fin]); }
            b.cx(g_band, r_rev_hi[1]);
            b.cx(g_band, l_rev_hi[0]);
            setup_g_trick(&mut b, m_fin, y_ex_g, true);
            b.cx(g_band, hi);
            toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        }

        // ---- (c) t >= 2 (`4 | r'`) ----
        if m_fin == 1 {
            // B1 t == 2 (`4 || r'`, r_odd = r' >> 2, width 129, 0 consumed bits!)
            {
                let pred = S3bBandPred { m_fin: 1, t_mode: 2, top_bits: 0, top_val: 0 };
                toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
                b.cx(g_band, hi);
                setup_g_trick(&mut b, 1, 0, false);
                b.cx(g_band, l_rev_hi[0]); // u_pos[0]: 1 -> 0
                b.cx(g_band, r_rev_hi[2]); // r'[2]: 1 -> 0
                // rem (len 129): rem[0]=r_reg[0] (u_pos[2]), rem[1..119]=y_clean (u_pos[3..121]),
                //   rem[119..125]=aux6[0..6] (u_pos[121..127]), rem[125..129]=[l_rev_hi[0], r_rev_hi[0], r_rev_hi[1], r_rev_hi[2]]!
                let mut rem: Vec<u16> = Vec::with_capacity(129);
                rem.push(r_reg[0]);
                rem.extend_from_slice(y_clean);
                rem.extend_from_slice(&aux6);
                rem.push(l_rev_hi[0]);
                rem.push(r_rev_hi[0]);
                rem.push(r_rev_hi[1]);
                rem.push(r_rev_hi[2]);
                assert_eq!(rem.len(), 129);
                let r_mid = &r_rev_hi[3..130]; // 127 wires; 1 + 127 + 1 = 129!
                let en = [g_band];
                horner_t2_const_r_odd(&mut b, &en, &rem, &l_rev_hi[2..130], l_rev_hi[1], r_mid, 1, 1, &all_wires);
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]); // u_1 ^= sign!
                let ms1 = alloc_bit();
                b.cswap(g_band, rem[0], sign);
                b.hmr(rem[0], ms1);
                b.cswap(g_band, rem[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                // [2*R_4 + u_1 >= r_odd] <=> [R_4 > (r_odd - 1)/2] (since r_odd is ODD, 2*R_4 + u_1 >= r_odd <=> 2*R_4 + u_1 >= 2*h + 1 <=> R_4 > h OR (R_4 == h && u_1 == 1)!)
                // Wait: check! r_odd = 2*h + 1. If R_4 == h and u_1 == 1: 2*h + 1 >= 2*h + 1 (TRUE!). If R_4 == h and u_1 == 0: 2*h < 2*h + 1 (FALSE!).
                gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, sign, &all_wires);
                {
                    // Toggle `sign` iff `rem == h = r_mid + 2^127` AND `u_1 == 1` (`rem[128]==0, rem[127]==1, rem[0..127]==r_mid`):
                    b.x(rem[128]);
                    for i in 0..127 { b.cx(r_mid[i], rem[i]); }
                    let p_eq = disjoint_pool(&all_wires, &[&rem, &[g_band, l_rev_hi[1], sign]]);
                    b.zero_test(&[g_band, l_rev_hi[1], rem[128], rem[127]], &rem[0..127], sign, &p_eq);
                    for i in 0..127 { b.cx(r_mid[i], rem[i]); }
                    b.x(rem[128]);
                }
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                for j in 0..128 { b.cswap(g_band, rem[j], l_rev_hi[2 + j]); } // rem[128] = r_rev_hi[2] is clean 0!
                let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(10);
                for idx in 119..128 { ex_w.push((rem[idx], 2 + idx)); }
                erase_band_wires(&mut b, pred, 2, &ex_w, &mut alloc_bit, &mut repay_list);
                b.cx(g_band, r_rev_hi[2]);
                b.cx(g_band, l_rev_hi[0]);
                setup_g_trick(&mut b, 1, 0, true);
                b.cx(g_band, hi);
                toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            }
            // B1 t >= 3 (`8 | r'`, r_8 = r' >> 3, width 128, top-1, 0 consumed bits!)
            {
                let pred = S3bBandPred { m_fin: 1, t_mode: 3, top_bits: 0, top_val: 0 };
                toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
                b.cx(g_band, hi);
                setup_g_trick(&mut b, 1, 0, false);
                b.cx(g_band, l_rev_hi[0]); // u_pos[0]: 1 -> 0
                // rem (len 128): rem[0..118] = y_clean? Wait: we want `rem[0] = r_reg[0]` (`tmp_hmr`!) and `y_clean[k]` = `u_pos[3 + k]`!
                //   Here `u_hi3 = l_rev_hi[3..130]` (bit j of u_hi3 is `u_pos[3 + j]`!)
                //   So `rem[0..118]` MUST hold `u_pos[3..121]` -> Put `rem[0] = r_reg[0]` (u_pos[3]), `rem[1..118] = y_clean[1..118]` (`u_pos[4..121]`!),
                //   and AFTER swapping with `u_hi3`, swap `r_reg[0]` (`u_pos[3]`) into `y_clean[0]` (`0`, untouched!) so `y_clean[0..118]` STILL holds `u_pos[3..121]`!!
                //   WHOA!! THAT'S SO CLEAN!! Count wires: `1(r_reg[0]) + 117(y_clean[1..118]) + 6(aux6) + 1(l_rev_hi[0]) + 3(r'[0..3]) = 128 == 128`!!
                let mut rem: Vec<u16> = Vec::with_capacity(128);
                rem.push(r_reg[0]);
                rem.extend_from_slice(&y_clean[1..118]);
                rem.extend_from_slice(&aux6);
                rem.push(l_rev_hi[0]);
                rem.push(r_rev_hi[0]);
                rem.push(r_rev_hi[1]);
                rem.push(r_rev_hi[2]);
                assert_eq!(rem.len(), 128);
                let m_8 = &r_rev_hi[3..130]; // 127 wires!
                let en = [g_band];
                horner_even_eighth_top1_ctrl(&mut b, &en, &rem, &l_rev_hi[3..130], l_rev_hi[1], l_rev_hi[2], m_8, &prime, &all_wires);
                complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_8, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                b.ccx(g_band, sign, l_rev_hi[2]);
                let ms1 = alloc_bit();
                b.cswap(g_band, rem[0], sign);
                b.hmr(rem[0], ms1);
                b.cswap(g_band, rem[0], sign);
                repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
                xor_2x_plus_u1_ge_r4_top1(&mut b, &en, &rem, l_rev_hi[2], m_8, sign, &all_wires);
                complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_8, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                b.ccx(g_band, sign, l_rev_hi[2]);
                for j in 0..127 { b.cswap(g_band, rem[j], l_rev_hi[3 + j]); } // rem[127] = r_rev_hi[2] is clean 0!
                // Move `r_reg[0]` (`u_pos[3]`) -> `y_clean[0]` (`0`) so `r_reg[0]` is ALREADY clean `0` and `y_clean[0..118] = u_pos[3..121]`!
                b.cswap(g_band, r_reg[0], y_clean[0]);
                // Erase `rem[118..127]` (`aux6`, `l_rev_hi[0]`, `r'[0]`, `r'[1]`) via `r_reg[0]` (`0` on ALL lanes!):
                for idx in 118..127 {
                    let mb = alloc_bit();
                    b.cswap(g_band, r_reg[0], rem[idx]);
                    b.hmr(r_reg[0], mb);
                    repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::UPos(3 + idx), m_bit: mb });
                }
                b.cx(g_band, l_rev_hi[0]);
                setup_g_trick(&mut b, 1, 0, true);
                b.cx(g_band, hi);
                toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            }
        } else {
            // B2..B5a t >= 2 (`4 | r'`, `r_4 = r' >> 2`, width `w_q = k_fin - 2` in 125..=128, 0 consumed bits!)
            let pred = S3bBandPred { m_fin, t_mode: 4, top_bits: 0, top_val: 0 };
            let w_q = k_fin - 2; // 128, 127, 126, 125
            toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            setup_g_trick(&mut b, m_fin, y_ex_g, false);
            b.cx(g_band, l_rev_hi[0]); // u_pos[0]: 1 -> 0
            let mut rem: Vec<u16> = Vec::with_capacity(w_q);
            rem.push(r_reg[0]); // u_pos[2]
            rem.extend_from_slice(y_clean); // u_pos[3..121]
            let pool_ex = [aux6[0], aux6[1], aux6[2], aux6[3], aux6[4], aux6[5], l_rev_hi[0], r_rev_hi[0], r_rev_hi[1]];
            for j in 0..(w_q - 119) { rem.push(pool_ex[j]); }
            assert_eq!(rem.len(), w_q);
            let m_q = &r_rev_hi[2..k_fin - 1]; // len w_q - 1!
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
            for j in 0..(w_q - 1) { b.cswap(g_band, rem[j], l_rev_hi[2 + j]); } // rem[w_q - 1] is clean 0!
            let mut ex_w: Vec<(u16, usize)> = Vec::with_capacity(10);
            for idx in 119..(w_q - 1) { ex_w.push((rem[idx], 2 + idx)); }
            erase_band_wires(&mut b, pred, 2, &ex_w, &mut alloc_bit, &mut repay_list);
            b.cx(g_band, l_rev_hi[0]);
            setup_g_trick(&mut b, m_fin, y_ex_g, true);
            b.cx(g_band, hi);
            toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        }
    }
    mark_stage("S3B_B1_to_B5a", &mut b.rows, &mut prev_len);

    // ---- 3B.2: B6a (`m_fin == 6, k_fin == 126`, 1 band, `horner_consume_msb_top1_ctrl` verbatim!) ----
    {
        let pred = S3bBandPred { m_fin: 6, t_mode: 5, top_bits: 0, top_val: 0 };
        let k_fin = 126usize;
        toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        b.cx(g_band, hi);
        // Clean wires (125): r_reg[0] (u_pos[0]), hi (u_pos[1]), r_reg[1] (u_pos[2]), y_clean[0..118] (u_pos[3..121]),
        //   r_reg[2..6] (`4` wires: u_pos[121..125] -> note r_reg[5] is rem[124], becomes 0 after 1-MSB swap!!)!
        let mut c_b6a: Vec<u16> = Vec::with_capacity(125);
        c_b6a.push(r_reg[0]);
        c_b6a.push(hi);
        c_b6a.push(r_reg[1]);
        c_b6a.extend_from_slice(y_clean);
        c_b6a.extend_from_slice(&r_reg[2..6]);
        assert_eq!(c_b6a.len(), 125);
        let en = [g_band];
        horner_consume_msb_top1_ctrl(&mut b, &en, &c_b6a, &l_rev_hi[0..124], l_rev_hi[124], &r_rev_hi[0..125], &prime, &all_wires);
        let mut acc = c_b6a.clone();
        acc.push(l_rev_hi[124]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..125], &all_wires);
        let ms1 = alloc_bit();
        b.cswap(g_band, acc[0], sign);
        b.hmr(acc[0], ms1);
        b.cswap(g_band, acc[0], sign);
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..125], &en, &[sign]]);
        b.ccx(g_band, acc[125], sign);
        b.x(acc[125]);
        b.ttk_gt(&[g_band, acc[125], acc[124]], &acc[0..124], &r_rev_hi[1..125], sign, &pool);
        b.x(acc[125]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..125], &all_wires);
        for j in 0..124 { b.cswap(g_band, acc[j], l_rev_hi[j]); }
        b.cswap(g_band, acc[124], l_rev_hi[124]); // acc[124] = r_reg[5] is clean 0!
        let ex_w = [(hi, 1usize), (r_reg[1], 2), (r_reg[2], 121), (r_reg[3], 122), (r_reg[4], 123)];
        erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);
        b.cx(g_band, hi);
        toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        let _ = k_fin;
    }

    // ---- 3B.3: B7a (`m_fin == 7, k_fin == 125`, 1 band, `horner_0clean_top1_ctrl` verbatim!) ----
    {
        let pred = S3bBandPred { m_fin: 7, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        let mut acc: Vec<u16> = Vec::with_capacity(125);
        acc.push(r_reg[0]);
        acc.push(r_reg[1]);
        acc.push(r_reg[2]);
        acc.extend_from_slice(y_clean);
        acc.extend_from_slice(&r_reg[3..7]); // r_reg[6] is acc[124] (0 after swap!)
        assert_eq!(acc.len(), 125);
        let en = [g_band];
        horner_0clean_top1_ctrl(&mut b, &en, &acc, &l_rev_hi[0..124], &r_rev_hi[0..124], &prime, &all_wires);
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
        for j in 0..124 { b.cswap(g_band, acc[j], l_rev_hi[j]); } // acc[124] = r_reg[6] is clean 0!
        let ex_w = [(r_reg[1], 1usize), (r_reg[2], 2), (r_reg[3], 121), (r_reg[4], 122), (r_reg[5], 123)];
        erase_band_wires(&mut b, pred, 0, &ex_w, &mut alloc_bit, &mut repay_list);
        toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
    }

    // ---- 3B.4: B8+ (`m_fin >= 8, k_fin <= 124`, 1 band, `horner_masked_ge4_0clean_ctrl` verbatim!) ----
    {
        let pred = S3bBandPred { m_fin: 8, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        // acc (124): r_reg[0] (u_pos[0]), r_reg[2] (u_pos[1]), r_reg[3] (u_pos[2]), y_clean[0..118] (u_pos[3..121]), r_reg[4..7] (u_pos[121..124]);
        // mask_bit = r_reg[1]!
        let mut acc: Vec<u16> = Vec::with_capacity(124);
        acc.push(r_reg[0]);
        acc.push(r_reg[2]);
        acc.push(r_reg[3]);
        acc.extend_from_slice(y_clean);
        acc.extend_from_slice(&r_reg[4..7]);
        assert_eq!(acc.len(), 124);
        let mask_bit = r_reg[1];
        let en = [g_band];
        horner_masked_ge4_0clean_ctrl(&mut b, &en, &acc, mask_bit, &l_rev_hi[0..123], &r_rev_hi[0..124], &prime, &all_wires);
        negate_mod_0clean(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..124], &all_wires);
        let ms1 = alloc_bit();
        b.cswap(g_band, acc[0], sign);
        b.hmr(acc[0], ms1);
        b.cswap(g_band, acc[0], sign);
        repay_list.push(S3bRepayEntry { pred, tgt: S3bRepayTarget::Sign, m_bit: ms1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..124], &en, &[sign]]);
        b.ccx(g_band, acc[123], sign);
        b.x(acc[123]);
        b.ttk_gt(&[g_band, acc[123]], &acc[0..123], &r_rev_hi[1..124], sign, &pool);
        b.x(acc[123]);
        negate_mod_0clean(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..124], &all_wires);
        for j in 0..123usize {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..124], &[g_band, mask_bit]]);
            b.cx(g_band, mask_bit);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..124], mask_bit, &p_z);
            mcswap(&mut b, &[g_band, mask_bit], acc[j], l_rev_hi[j], &all_wires);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..124], mask_bit, &p_z);
            b.cx(g_band, mask_bit);
        }
        // Erase acc[0]=r_reg[0] (u_pos[0] when k_fin>=2), r_reg[2] (u_pos[1] when k_fin>=3), r_reg[3] (u_pos[2] when k_fin>=4),
        // r_reg[4] (u_pos[121] when k_fin>=123), r_reg[5] (u_pos[122] when k_fin>=124)! (acc[123] = r_reg[6] is clean 0!)
        // Wait: for `B8+`, `u_pos[j]` is ONLY active when `j < k_fin - 1` (`r_reg[1..=130-j] != 0`)!
        // Handle those 5 bits with exact `k_fin` predicate in `S6b_DetailB` via dedicated `m_b8_extra`!
        let m_b8_0 = alloc_bit();
        b.hmr(r_reg[0], m_b8_0);
        let m_b8_1 = alloc_bit();
        b.cswap(g_band, r_reg[0], r_reg[2]); b.hmr(r_reg[0], m_b8_1);
        let m_b8_2 = alloc_bit();
        b.cswap(g_band, r_reg[0], r_reg[3]); b.hmr(r_reg[0], m_b8_2);
        let m_b8_121 = alloc_bit();
        b.cswap(g_band, r_reg[0], r_reg[4]); b.hmr(r_reg[0], m_b8_121);
        let m_b8_122 = alloc_bit();
        b.cswap(g_band, r_reg[0], r_reg[5]); b.hmr(r_reg[0], m_b8_122);
        // Record in `b8_extra_bits` for S6b_DetailB:
        repay_list.push(S3bRepayEntry { pred: S3bBandPred { m_fin: 8, t_mode: 5, top_bits: 0, top_val: 0 }, tgt: S3bRepayTarget::UPos(0), m_bit: m_b8_0 });
        repay_list.push(S3bRepayEntry { pred: S3bBandPred { m_fin: 8, t_mode: 5, top_bits: 0, top_val: 0 }, tgt: S3bRepayTarget::UPos(1), m_bit: m_b8_1 });
        repay_list.push(S3bRepayEntry { pred: S3bBandPred { m_fin: 8, t_mode: 5, top_bits: 0, top_val: 0 }, tgt: S3bRepayTarget::UPos(2), m_bit: m_b8_2 });
        repay_list.push(S3bRepayEntry { pred: S3bBandPred { m_fin: 8, t_mode: 5, top_bits: 0, top_val: 0 }, tgt: S3bRepayTarget::UPos(121), m_bit: m_b8_121 });
        repay_list.push(S3bRepayEntry { pred: S3bBandPred { m_fin: 8, t_mode: 5, top_bits: 0, top_val: 0 }, tgt: S3bRepayTarget::UPos(122), m_bit: m_b8_122 });
        toggle_s3b_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
    }

    // Restore A-Lo's protected `l_top` and `r_reg[0..4]`:
    b.x(hi);
    b.cswap(hi, r_reg[3], r_reg[5]);
    b.cswap(hi, r_reg[2], l_lo[130]);
    b.cswap(hi, r_reg[1], l_lo[129]);
    b.cswap(hi, r_reg[0], l_lo[128]);
    b.cswap(hi, l_top, l_lo[127]);
    b.x(hi);
    mark_stage("S3B_B6a_B7a_B8", &mut b.rows, &mut prev_len);

    // ---- STAGE 3A_LO Part 2 + S3c_lo + S4A_Walk2 + S5.1..5.3b (`A-Lo`: !hi, `n_lo5 = 126`) ----
    // Erase `sign` on A-Lo ONLY (`!hi`, using clean `l_top`? Wait: on A-Lo `l_top` holds `y_lo_254[248]`!
    // On `A-Hi U B`, `sign` holds `sign_W2` (MUST be preserved!), while on `A-Lo`, `sign` holds `sign_W1` (MUST be erased into `m_s1`!)!
    // Use clean `r_reg[5]` (`=== 0` on A-Lo, wait: what about on A-Hi U B? On A-Hi U B `r_reg[5]` can be 1!
    // Wait: on A-Hi U B `l_top === 0` ALWAYS, while on A-Lo `l_lo[130] === 0` ALWAYS!)
    // Even simpler: swap `sign` with `l_lo[130]` on `!hi`, Hmr `l_lo[130]`? NO, on A-Hi U B `l_lo[130]` is `W_2[0]` (NONZERO!).
    // What wire is CLEAN `0` on BOTH `A-Lo` AND `A-Hi U B` right here?!
    // **`r_reg[0]` IS `0` ON `A-Hi U B`, AND ON `A-Lo` `l_lo[127]` IS `0`!**
    // Wait: if we swap `r_reg[0]` <-> `l_lo[127]` on `!hi` (`r_reg[0]` is now `0` on ALL lanes!!), THEN `cswap(!hi, r_reg[0], sign); hmr(r_reg[0], m_s1); cswap(!hi, r_reg[0], sign);`, THEN swap `r_reg[0]` <-> `l_lo[127]` back on `!hi`!!
    // CHECK THAT!! `r_reg[0]` is `0` on `A-Hi U B` AND (after swap with `l_lo[127]`) `0` on `A-Lo`!
    {
        b.x(hi);
        b.cswap(hi, r_reg[0], l_lo[127]);
        b.cswap(hi, r_reg[0], sign);
        b.hmr(r_reg[0], m_s1);
        b.cswap(hi, r_reg[0], sign);
        b.cswap(hi, r_reg[0], l_lo[127]);
        b.x(hi);
    }

    let aux0_lo = r_126[n_lo5]; // r_reg[131]
    let k_126 = &r_126[0..n_lo5]; // r_reg[5..131]
    let r_126_w = &l_126[0..n_lo5]; // l_lo[0..126]
    let mut y_lo_255: Vec<u16> = y_lo_254.clone();
    y_lo_255.push(l_126[n_lo5]); // y254 = l_lo[126]
    {
        b.x(hi);
        let mut sub = Builder::new();
        sub.opt627 = true;
        let toggle_rp_ge3 = |b: &mut Builder, tgt: u16| {
            b.x(tgt);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[..n_lo5], &[tgt]]);
            b.zero_test(&[r_rev_lo[0]], &r_rev_lo[2..n_lo5], tgt, &pool);
            b.cx(r_rev_lo[1], r_rev_lo[0]);
        };
        let negate_lrev = |b: &mut Builder, en: u16| {
            let pool = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo5], &l_rev_lo, &[en]]);
            b.reverse(|b| add_leading_inner_624(b, &[en], &r_rev_lo[1..n_lo5], &l_rev_lo[2..=n_lo5], &pool, false));
            for &v in &l_rev_lo[..n_lo5] { b.cx(en, v); }
            toggle_kfin_suffix(b, &[en], &r_rev_lo, 0, n_lo5, &l_rev_lo[..n_lo5], &pool);
            let pool_a = disjoint_pool(&all_no_hi, &[&r_rev_lo[0..n_lo5], &l_rev_lo, &[en]]);
            b.ttk_ctrl_add(&[en], &r_rev_lo[0..n_lo5], &l_rev_lo[0..n_lo5], Some(l_rev_lo[n_lo5]), &pool_a);
            b.inc_dirty(&[en], &l_rev_lo, None, &pool_a);
        };
        let xor_gt_half = |b: &mut Builder, en: u16, tgt: u16| {
            let xor_k = |b: &mut Builder| {
                let a: Vec<_> = r_rev_lo[1..n_lo5].iter().rev().copied().collect();
                let x: Vec<_> = l_rev_lo[2..=n_lo5].iter().rev().copied().collect();
                let pool = disjoint_pool(&all_no_hi, &[&a, &x, &[tgt, en]]);
                first_bit_624(b, &a, &x, false, &[en], tgt, &pool);
            };
            b.cx(en, tgt);
            xor_k(b);
            let pool_sub = disjoint_pool(&all_no_hi, &[&r_rev_lo[1..n_lo5], &l_rev_lo, &[en, tgt]]);
            let d_pad = pool_sub[0];
            let pool_s2 = &pool_sub[1..];
            let mut half_r_pad = Vec::with_capacity(n_lo5);
            half_r_pad.extend_from_slice(&r_rev_lo[1..n_lo5]);
            half_r_pad.push(d_pad);
            b.ttk_ctrl_sub(&[en], &half_r_pad, &l_rev_lo[0..n_lo5], Some(l_rev_lo[n_lo5]), pool_s2);
            b.inc_dirty(&[en, d_pad], &l_rev_lo[n_lo5 - 1..=n_lo5], None, pool_s2);
            b.dec_dirty(&[en], &l_rev_lo, None, pool_s2);
            xor_k(b);
            b.inc_dirty(&[en], &l_rev_lo, None, pool_s2);
            b.dec_dirty(&[en, d_pad], &l_rev_lo[n_lo5 - 1..=n_lo5], None, pool_s2);
            b.ttk_ctrl_add(&[en], &half_r_pad, &l_rev_lo[0..n_lo5], Some(l_rev_lo[n_lo5]), pool_s2);
        };
        {
            let en = r_rev_lo[n_lo5];
            toggle_rp_ge3(&mut sub, en);
            xor_gt_half(&mut sub, en, sign);
            toggle_rp_ge3(&mut sub, en);
            negate_lrev(&mut sub, sign);
        }
        {
            let flag = r_126[0];
            for i in 1..n_lo5 {
                if i == 1 {
                    sub.cx(r_126[1], flag);
                } else {
                    let pool_f = disjoint_pool(&all_no_hi, &[&r_126[1..=i], &[flag]]);
                    sub.zero_test(&[r_126[i]], &r_126[1..i], flag, &pool_f);
                }
                sub.cswap(flag, l_126[i], l_126[i + 1]);
            }
            let pool_end = disjoint_pool(&all_no_hi, &[&r_126[1..n_lo5], &[flag]]);
            sub.x(flag);
            sub.zero_test(&[], &r_126[1..n_lo5], flag, &pool_end);
        }
        let y254 = l_126[n_lo5];
        joint_match_624(&mut sub, &all_no_hi, &r_126, &l_126, 1, 0, &[], &[], y254);
        sub.cx(y254, l_126[0]);
        stage3c_lo_n127(&mut sub, &l_126[0..n_lo5], &r_126, &y_lo_255, &all_no_hi);

        {
            let cache_a = l_lo[127]; // clean 0 on A-Lo!
            let loan = disjoint_pool(&all_no_hi, &[&l_126[0..n_lo5], &r_126, &[sign, cache_a]]);
            let cfg_lo = crate::point_add::ymask::relay::Relay2n1Cfg {
                n: n_lo5,
                l: l_126[0..n_lo5].iter().map(|&q| q as i32).collect(),
                r: r_126.iter().map(|&q| q as i32).collect(),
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
            let pool = disjoint_pool(&all_no_hi, &[r_126_w, reg, &[tgt], en]);
            for i in 0..n_lo5 - 1 { b.cx(r_126_w[i + 1], reg[i]); }
            let mut z = Vec::with_capacity(n_lo5 + 1);
            z.push(r_126_w[0]);
            z.extend_from_slice(reg);
            b.zero_test(en, &z, tgt, &pool);
            for i in 0..n_lo5 - 1 { b.cx(r_126_w[i + 1], reg[i]); }
        };
        let toggle_2x_gt_lo = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
            let pool = disjoint_pool(&all_no_hi, &[r_126_w, reg, &[tgt], en]);
            let mut cc = Vec::with_capacity(en.len() + 1);
            cc.extend_from_slice(en);
            cc.push(reg[n_lo5 - 1]);
            b.mcx_dirty(&cc, tgt, &pool);
            b.x(reg[n_lo5 - 1]);
            b.ttk_gt(&cc, &reg[0..n_lo5 - 1], &r_126_w[1..n_lo5], tgt, &pool);
            b.x(reg[n_lo5 - 1]);
        };
        {
            let pool = disjoint_pool(&all_no_hi, &[r_126_w, k_126, &[aux0_lo, sign]]);
            sub.cx(sign, aux0_lo);
            sub.zero_test(&[sign], k_126, aux0_lo, &pool);
            toggle_2x_eq_lo(&mut sub, &[sign], k_126, aux0_lo);
            for &q in k_126 { sub.cx(aux0_lo, q); }
            sub.ttk_ctrl_add(&[aux0_lo], r_126_w, k_126, None, &pool);
            sub.inc_dirty(&[aux0_lo], k_126, None, &pool);
            toggle_2x_eq_lo(&mut sub, &[sign], k_126, aux0_lo);
            sub.zero_test(&[sign], k_126, aux0_lo, &pool);
            sub.cx(sign, aux0_lo);
            toggle_2x_gt_lo(&mut sub, &[], k_126, sign);
            sub.zero_test(&[], k_126, sign, &pool);
        }
        three_step_swap_mod_r_1clean(&mut sub, r_126_w, k_126, &y_lo_255, aux0_lo, &all_no_hi);
        {
            let pool_s = disjoint_pool(&all_no_hi, &[k_126, &[sign]]);
            sub.x(sign);
            sub.zero_test(&[], k_126, sign, &pool_s);
            toggle_2x_eq_lo(&mut sub, &[], k_126, sign);
            toggle_2x_gt_lo(&mut sub, &[sign], k_126, aux0_lo);
        }
        crate::point_add::ymask::relay::factor_limb(&mut sub.rows, 0);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        if !omit_ms1_mutant {
            b.cz_via_dirty(hi, aux0_lo, m_s1, d0_ctrl);
        }
        let mut sub2 = Builder::new();
        sub2.opt627 = true;
        {
            let pool_s = disjoint_pool(&all_no_hi, &[k_126, &[sign]]);
            let pool_neg = disjoint_pool(&all_no_hi, &[r_126_w, k_126, &[aux0_lo]]);
            for &q in k_126 { sub2.cx(aux0_lo, q); }
            sub2.ttk_ctrl_add(&[aux0_lo], r_126_w, k_126, None, &pool_neg);
            sub2.inc_dirty(&[aux0_lo], k_126, None, &pool_neg);
            toggle_2x_eq_lo(&mut sub2, &[], k_126, sign);
            sub2.zero_test(&[], k_126, sign, &pool_s);
            sub2.x(sign);
        }
        {
            toggle_2x_eq_lo(&mut sub2, &[], k_126, aux0_lo);
            let pool_k = disjoint_pool(&all_no_hi, &[k_126, &[sign]]);
            sub2.zero_test(&[], k_126, sign, &pool_k);
            let toggle_rp2_q0_0 = |b: &mut Builder| {
                let pool_r = disjoint_pool(&all_no_hi, &[r_126_w, &y_lo_255[..n_lo5 - 1], &[sign, aux0_lo]]);
                let pass = |b: &mut Builder| {
                    for t in 1..n_lo5 { b.mcx_dirty(&[sign, r_126_w[t], y_lo_255[t - 1]], aux0_lo, &pool_r); }
                };
                pass(b);
                b.dec_dirty(&[], r_126_w, None, &pool_r);
                pass(b);
                b.inc_dirty(&[], r_126_w, None, &pool_r);
            };
            toggle_rp2_q0_0(&mut sub2);
            for i in 0..n_lo5 - 1 {
                let pool_m = disjoint_pool(&all_no_hi, &[&[sign, aux0_lo, r_126_w[i + 1], k_126[i]]]);
                sub2.mcx_dirty(&[sign, aux0_lo, r_126_w[i + 1]], k_126[i], &pool_m);
            }
            toggle_rp2_q0_0(&mut sub2);
            sub2.zero_test(&[], k_126, sign, &pool_k);
            sub2.x(aux0_lo);
            toggle_2x_eq_lo(&mut sub2, &[aux0_lo], k_126, sign);
            sub2.x(aux0_lo);
        }
        emit_controlled(&mut b, hi, d0_ctrl, &sub2.rows);
        b.x(hi);
    }
    mark_stage("S4A_S5_Lo_PreHmr", &mut b.rows, &mut prev_len);

    // ---- SYNCHRONIZED `Hmr(m_gu[0..125])` ----
    // A-Lo (`hi==0`): `(g*u_pos)[0..125]` in `r_reg[5..130]` (`r_reg[130]===0`)!
    // A-Hi U B (`hi==1`): `u_pos[3..121]` in `y_clean[0..118]` (`r_reg[0]===0`)!
    for k in 0..118 { b.cswap(hi, y_clean[k], r_reg[8 + k]); }
    for k in 0..118 { b.hmr(r_reg[8 + k], m_gu[3 + k]); }
    for k in 0..118 { b.cswap(hi, y_clean[k], r_reg[8 + k]); }
    for &j in &[0usize, 1, 2, 121, 122, 123, 124] {
        b.cswap(hi, r_reg[0], r_reg[5 + j]);
        b.hmr(r_reg[5 + j], m_gu[j]);
        b.cswap(hi, r_reg[0], r_reg[5 + j]);
    }
    mark_stage("S5_SyncHmr", &mut b.rows, &mut prev_len);

    // ---- STAGE 4B_WALK2 + STAGE 5_HI (`A-Hi U B`: hi == 1) ----
    // Controlled on `hi` (1-cache `&[l_top as i32]` -> zero A-Lo parking conflicts!)
    let r_w_join: Vec<u16> = l_lo[0..n].to_vec();
    let mut y_join: Vec<u16> = y_orig_248.clone();
    y_join.push(l_top);
    y_join.push(r_reg[n]);
    y_join.push(sign);
    y_join.push(hi);
    y_join.push(r_reg[0]);
    y_join.push(r_reg[1]);
    y_join.push(r_reg[2]);
    y_join.push(r_reg[3]);
    assert_eq!(y_join.len(), 256);
    let k_w_join: Vec<u16> = r_reg[4..n].to_vec(); // len 127!

    if crate::point_add::cuts_620_wire::i4_s4b_uncond_enabled() {
        // W4.3: UNCONDITIONAL n=131 Walk #2 (0-cache, mirroring I12_620 S4B_Walk2_Uncond!).
        // On A-Lo (`hi == 0`), `r_reg[5..131]` (126 wires) and `l_lo[127..131]` (4 wires) are all clean 0!
        // Park A-Lo's `r_reg[1..5]` into `l_lo[127..131]` and `r_reg[n]` into `sign` on `!hi`,
        // handle `r_reg[0]` via `hi` + `r_reg[n]` exact identity guard, run Walk #2 UNCONDITIONALLY!
        let s4b_brk = crate::point_add::cuts_620_wire::i4_s4b_break_code();
        b.x(hi);
        b.cswap(hi, r_reg[n], sign);
        b.cswap(hi, r_reg[1], l_lo[n - 4]);
        b.cswap(hi, r_reg[2], l_lo[n - 3]);
        b.cswap(hi, r_reg[3], l_lo[n - 2]);
        if s4b_brk != 1 { b.cswap(hi, r_reg[4], l_lo[n - 1]); }
        b.x(hi);
        let pool_z1 = disjoint_pool(&all_wires, &[&r_reg[1..=n], &[r_reg[0], hi]]);
        b.zero_test(&[r_reg[0]], &r_reg[1..=n], hi, &pool_z1);
        b.zero_test(&[hi], &r_reg[1..=n], r_reg[0], &pool_z1);
        let pool_z2 = disjoint_pool(&all_wires, &[&r_reg[0..n], &[l_lo[n - 1], r_reg[n]]]);
        b.x(l_lo[n - 1]);
        b.zero_test(&[l_lo[n - 1]], &r_reg[0..n], r_reg[n], &pool_z2);
        b.x(l_lo[n - 1]);
        let loan = disjoint_pool(&all_wires, &[&l_lo, &r_reg, &[sign, hi]]);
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
        }).expect("DIV_620 Walk2 Uncond");
        b.x(l_lo[n - 1]);
        b.zero_test(&[l_lo[n - 1]], &r_reg[0..n], r_reg[n], &pool_z2);
        b.x(l_lo[n - 1]);
        b.x(r_reg[n]);
        b.cswap(r_reg[n], r_reg[0], hi);
        b.cx(r_reg[n], sign);
        b.x(r_reg[n]);
        b.cx(hi, r_reg[n]);
        b.x(hi);
        if s4b_brk != 1 { b.cswap(hi, r_reg[4], l_lo[n - 1]); }
        b.cswap(hi, r_reg[3], l_lo[n - 2]);
        b.cswap(hi, r_reg[2], l_lo[n - 3]);
        b.cswap(hi, r_reg[1], l_lo[n - 4]);
        b.cswap(hi, r_reg[n], sign);
        b.x(hi);
    }
    {
        let mut sub_hi = Builder::new();
        sub_hi.opt627 = true;
        if !crate::point_add::cuts_620_wire::i4_s4b_uncond_enabled() {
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
            }).expect("DIV_620 Walk2");
            sub_hi.x(r_reg[n]);
        }
        // S5.1 on `r_reg[0..n]` + clear `sign`:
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
        let mut k_126_mut: Vec<u16> = k_126.to_vec();
        let [s_mut, yp1, yp2, yp3] = super::div_622::divide_reduced_622_r16(&mut sub, r_126_w, &mut y_a, &mut k_126_mut);
        y_a.push(yp1);
        y_a.push(yp2);
        y_a.push(yp3);
        {
            let pool_s = disjoint_pool(&all_no_hi, &[&k_126_mut, &[s_mut]]);
            sub.zero_test(&[], &k_126_mut, s_mut, &pool_s);
            sub.x(s_mut);
            let pool_y = disjoint_pool(&all_no_hi, &[&y_a, &[s_mut]]);
            sub.rot_left(&[s_mut], &y_a, 1, &pool_y);
            sub.ccx(s_mut, aux0_lo, y_a[0]);
            sub.ccx(s_mut, y_a[0], aux0_lo);
            sub.x(s_mut);
            sub.zero_test(&[], &k_126_mut, s_mut, &pool_s);
        }
        y_a.push(s_mut);
        y_a.push(aux0_lo);
        assert_eq!(y_a.len(), 256);
        pack_reduced_0clean(&mut sub, r_126_w, &mut y_a, &mut k_126_mut);
        // cur_all (len 387): y_a[256] + k_126_mut[126] + sign + l_lo[127..131] (4) = 387!
        // tgt_all (len 387): y_join without `hi` (255) + r_reg[4] (temp for y_join[251] = Z_k[251]!) + r_reg[5..131] (126) + l_lo[126..131] (5) = 387!
        let mut cur_all = Vec::with_capacity(387);
        cur_all.extend_from_slice(&y_a);
        cur_all.extend_from_slice(&k_126_mut);
        cur_all.push(sign);
        cur_all.extend_from_slice(&l_lo[127..131]);
        let mut tgt_all = Vec::with_capacity(387);
        for &q in &y_join {
            if q == hi { tgt_all.push(r_reg[4]); } else { tgt_all.push(q); }
        }
        tgt_all.extend_from_slice(&r_reg[5..131]);
        tgt_all.extend_from_slice(&l_lo[126..131]);
        assert_eq!(cur_all.len(), 387);
        assert_eq!(tgt_all.len(), 387);
        emit_perm_swaps(&mut sub, &cur_all, &tgt_all);
        b.x(hi);
        emit_controlled(&mut b, hi, d0_ctrl, &sub.rows);
        b.x(hi);
    }

    // ---- STAGE 5_HI Pack (`A-Hi U B`: hi == 1) -> align to `(r_w_join, y_join, k_w_join)`! ----
    // First clear `hi` using `l_lo[126..131]` (`hi === (l_lo[126..131] != 0)` on ALL inputs!!):
    // Wait: on A-Lo, `l_lo[126..131] == 0` so `hi` stays `0`; on A-Hi U B, `l_lo[126..131] != 0` so `hi` flips `1 -> 0`!
    // AND BEFORE clearing `hi`, swap `A-Lo`'s `r_reg[4]` (`Z_k[251]`) into `hi`!
    {
        // On A-Lo: hi == 0, l_lo[126..131] == 0, r_reg[4] == Z_k[251]!
        // On A-Hi U B: hi == 1, l_lo[126..131] != 0!
        // First clear `hi` on A-Hi U B (`hi ^= [l_lo[126..131] != 0]`):
        let pool_hi = disjoint_pool(&all_wires, &[&l_lo[126..131], &[hi]]);
        b.x(hi);
        b.zero_test(&[], &l_lo[126..131], hi, &pool_hi);
        // Now `hi === 0` on ALL inputs! Move `A-Lo`'s `r_reg[4]` into `hi` controlled on `[l_lo[126..131] == 0]`!
        // Use `r_reg[131]` (`0` on A-Hi U B; wait: on A-Lo `r_reg[131]` is `y_join[249]`, NONZERO!)
        // Even simpler: `mcswap` controlled on `!l_lo[126..131]`!
        for j in 126..131 { b.x(l_lo[j]); }
        mcswap(&mut b, &l_lo[126..131], r_reg[4], hi, &all_wires);
        for j in 126..131 { b.x(l_lo[j]); }

        // Now `A-Lo` is 100% aligned to `(r_w_join, y_join, k_w_join)`!
        // On `A-Hi U B`, `y_252 = [y_orig_248[0..248], l_top, r_reg[131], sign, hi]` (`252` wires = `Q_r` + zeros!),
        // and `r_reg[0..w_r]` holds `k`!
        let y_252: Vec<u16> = y_join[0..252].to_vec();
        // Pack for each exact bit-length `w_r in 127..=131`:
        for w_r in (127..=131usize).rev() {
            for j in w_r..131 { b.x(l_lo[j]); }
            let mut en = Vec::with_capacity(132 - w_r);
            en.push(l_lo[w_r - 1]);
            for j in w_r..131 { en.push(l_lo[j]); }
            pack_zk_hi_top1_620(&mut b, &en, &l_lo[0..w_r - 1], &y_252, &r_reg[0..w_r], &all_wires);
            // Output of pack_zk_hi_top1_620:
            //   `y_252[0..252] = Z_k[0..252]` (ALREADY in `y_join[0..252]`!)
            //   `r_reg[w_r - 4..w_r] = Z_k[252..256]` -> move to `r_reg[0..4] = y_join[252..256]`!
            //   `r_reg[0..w_r - 4] = 0`, `r_reg[w_r..131] = 0` -> after swap, `r_reg[4..131] = k_w_join = 0^{127}`!
            for j in 0..4usize {
                mcswap(&mut b, &en, r_reg[j], r_reg[w_r - 4 + j], &all_wires);
            }
            for j in w_r..131 { b.x(l_lo[j]); }
        }
    }
    mark_stage("S5_PackAlign", &mut b.rows, &mut prev_len);

    // ---- STAGE 6a + 6b (`S6a_620` -> `Walk #3` -> `DetailB` -> `Walk #4` -> `s6b_restore_0to6`) ----
    let r_w = r_w_join;
    let y = y_join;
    let k_w = k_w_join;
    let s6a_rec = emit_s6a_620(&mut b, &r_w, &y, &k_w, d0_ctrl, &mut alloc_bit, &all_wires);
    mark_stage("S6a_620", &mut b.rows, &mut prev_len);

    {
        // r3[0..131] = [k_w[1..126], y[0..6]] (= R_r), r3[131] = k_w[0] (= 0), sign_s6 = k_w[126] (= 0), hi_s6 = y[6] (= 0)!
        let mut r3: Vec<u16> = Vec::with_capacity(n + 1);
        r3.extend_from_slice(&k_w[1..126]);
        r3.extend_from_slice(&y[0..6]);
        r3.push(k_w[0]);
        let sign_s6 = k_w[126];
        let hi_s6 = y[6];
        {
            let pool_hi = disjoint_pool(&all_wires, &[&r_w[126..131], &[hi_s6]]);
            b.x(hi_s6);
            b.zero_test(&[], &r_w[126..131], hi_s6, &pool_hi);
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
        }).expect("DIV_620 S6b_Walk3");
        mark_stage("S6b_Walk3", &mut b.rows, &mut prev_len);

        // 1. A-Lo (`!hi_s6`): repay `m_s1` + `(-1)^{<g * u_pos, m_gu[0..125]>}`!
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
                let flag = r3[1]; // === 0 on A-Lo!
                for i in 2..(n - 4) {
                    if i == 2 {
                        sub_3a0.cx(r3[6], flag);
                    } else {
                        let pool_f = disjoint_pool(&all_ph, &[&r3[6..=i + 4], &[flag]]);
                        sub_3a0.zero_test(&[r3[i + 4]], &r3[6..i + 4], flag, &pool_f);
                    }
                    sub_3a0.cswap(flag, r_w[i], r_w[i + 4]);
                }
                let pool_end = disjoint_pool(&all_ph, &[&r3[6..n], &[flag]]);
                sub_3a0.x(flag);
                sub_3a0.zero_test(&[], &r3[6..n], flag, &pool_end);
            }
            let mut sub_ph = Builder::new();
            sub_ph.opt627 = false;
            let mut m_gu_pad = m_gu.clone();
            while m_gu_pad.len() < n_lo5 + 1 {
                m_gu_pad.push(alloc_bit());
            }
            phase_product_624(&mut sub_ph, &r_w[0..n_lo5 + 1], &r3[4..=n], &m_gu_pad, &all_ph, r3[0]);
            b.x(hi_s6);
            emit_controlled(&mut b, hi_s6, d0_ctrl, &sub_3a0.rows);
            emit_phase_gated(&mut b, hi_s6, d0_ctrl, &sub_ph.rows, m_gu_pad[125], m_gu_pad[126] + 1);
            let rev_3a0: Vec<Row> = sub_3a0.rows.iter().rev().copied().collect();
            emit_controlled(&mut b, hi_s6, d0_ctrl, &rev_3a0);
            b.x(hi_s6);
        }

        // 2. A-Hi U B (`hi_s6 == 1`):
        //    (a) Unified `m_gu[3..121]` (`y_clean[0..118]` -> `u_pos[3 + k]` at `r_w[127 - k]`, active iff `r3[1..=127 - k] != 0`!)
        let cache_s6 = r3[0]; // clean 0 on ALL inputs!
        for k in 0..118usize {
            let hi_end = 127 - k;
            let p_z = disjoint_pool(&all_wires, &[&r3[1..=hi_end], &[hi_s6, cache_s6, r_w[127 - k], d0_ctrl]]);
            b.cx(hi_s6, cache_s6);
            b.zero_test(&[hi_s6], &r3[1..=hi_end], cache_s6, &p_z);
            b.cz_via_dirty(cache_s6, r_w[127 - k], m_gu[3 + k], d0_ctrl);
            b.zero_test(&[hi_s6], &r3[1..=hi_end], cache_s6, &p_z);
            b.cx(hi_s6, cache_s6);
        }
        //    (b) All recorded `repay_list` entries (grouped by `pred`! Note: for `m_fin == 8` UPos(j), ALSO guard `j < k_fin - 1` <=> `r3[8..=130-j] != 0`!):
        let mut r_idx = 0usize;
        while r_idx < repay_list.len() {
            let pred = repay_list[r_idx].pred;
            if pred.m_fin == 8 {
                let entry = &repay_list[r_idx];
                match entry.tgt {
                    S3bRepayTarget::Sign => {
                        if !omit_ms1_mutant {
                            toggle_s3b_band_pred(&mut b, hi_s6, &r3, pred, cache_s6, &all_wires);
                            b.cz_via_dirty(cache_s6, sign_s6, entry.m_bit, d0_ctrl);
                            toggle_s3b_band_pred(&mut b, hi_s6, &r3, pred, cache_s6, &all_wires);
                        }
                    }
                    S3bRepayTarget::UPos(j) => {
                        // Active iff hi_s6==1 && r3[1..8]==0 && r3[8..=130-j] != 0!
                        let hi_end = 130 - j;
                        for z in 1..8 { b.x(r3[z]); }
                        let mut c_b8 = Vec::with_capacity(8);
                        c_b8.push(hi_s6);
                        for z in 1..8 { c_b8.push(r3[z]); }
                        let p_z = disjoint_pool(&all_wires, &[&c_b8, &r3[8..=hi_end], &[cache_s6, r_w[130 - j], d0_ctrl]]);
                        b.mcx_dirty(&c_b8, cache_s6, &p_z);
                        b.zero_test(&c_b8, &r3[8..=hi_end], cache_s6, &p_z);
                        b.cz_via_dirty(cache_s6, r_w[130 - j], entry.m_bit, d0_ctrl);
                        b.zero_test(&c_b8, &r3[8..=hi_end], cache_s6, &p_z);
                        b.mcx_dirty(&c_b8, cache_s6, &p_z);
                        for z in 1..8 { b.x(r3[z]); }
                    }
                }
                r_idx += 1;
            } else {
                toggle_s3b_band_pred(&mut b, hi_s6, &r3, pred, cache_s6, &all_wires);
                while r_idx < repay_list.len() && repay_list[r_idx].pred == pred {
                    let entry = &repay_list[r_idx];
                    match entry.tgt {
                        S3bRepayTarget::Sign => {
                            if !omit_ms1_mutant {
                                b.cz_via_dirty(cache_s6, sign_s6, entry.m_bit, d0_ctrl);
                            }
                        }
                        S3bRepayTarget::UPos(j) => {
                            b.cz_via_dirty(cache_s6, r_w[130 - j], entry.m_bit, d0_ctrl);
                        }
                    }
                    r_idx += 1;
                }
                toggle_s3b_band_pred(&mut b, hi_s6, &r3, pred, cache_s6, &all_wires);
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
        }).expect("DIV_620 S6b_Walk4");
        {
            let pool_hi = disjoint_pool(&all_wires, &[&r_w[126..131], &[hi_s6]]);
            b.zero_test(&[], &r_w[126..131], hi_s6, &pool_hi);
            b.x(hi_s6);
        }
        mark_stage("S6b_Walk4", &mut b.rows, &mut prev_len);

        emit_s6b_restore_0to6(&mut b, &r_w, &k_w, &y, &s6a_rec, d0_ctrl, omit_s6a_phase_mutant, &prime, &all_wires);
        for bt in bit0..next_bit {
            b.rows.push([4, bt, NONE, NONE]);
        }
        mark_stage("S6b_restore_0to6", &mut b.rows, &mut prev_len);
    }

    // ---- STAGE 7 (`S7_620`, 17-band, ALREADY CERTIFIED 64/64!) ----
    emit_s7_620(&mut b, &r_w, &y, &k_w, d0_ctrl, &all_wires);
    mark_stage("S7_620_17band", &mut b.rows, &mut prev_len);

    // ---- STAGE 7c: Restore physical wire positions (r, y_in, clean)! ----
    {
        let mut cur_phys = Vec::with_capacity(256 + n + 127);
        cur_phys.extend_from_slice(&r_w);
        cur_phys.extend_from_slice(&y);
        cur_phys.extend_from_slice(&k_w);
        let mut tgt_phys = Vec::with_capacity(256 + n + 127);
        tgt_phys.extend_from_slice(r);
        tgt_phys.extend_from_slice(y_in);
        tgt_phys.extend_from_slice(clean);
        emit_perm_swaps(&mut b, &cur_phys, &tgt_phys);
    }
    mark_stage("S7c_PermRestore", &mut b.rows, &mut prev_len);

    (b, sc, next_bit - bit0)
}

