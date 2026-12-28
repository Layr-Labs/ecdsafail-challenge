// =========================================================================
// 9. `Q = 620` `MUL_620` STEP 4 (`S4_Fwd` + `Walk #2` + `Z(k)` + `S4_Rev`)
// Included inside `div_p0b_620.rs` right after `mul_p0b_620.rs`.
// =========================================================================

struct M4RepayEntry {
    pred: S3bBandPred,
    u_idx: usize,
    m_bit: u16,
}

/// Toggle `tgt ^= [pred matches (hi_flag, r_reg)]` for `MUL_620` (`hi_flag` ONLY checked on `m_fin >= 7`!).
fn toggle_m4_band_pred(
    b: &mut Builder,
    hi_flag: u16,
    r_reg: &[u16],
    pred: S3bBandPred,
    tgt: u16,
    all_wires: &[u16],
) {
    let n = 131usize;
    assert_eq!(r_reg.len(), n + 1);
    let r_rev = |i: usize| r_reg[n - i];
    let mut pos: Vec<u16> = Vec::with_capacity(16);
    let mut neg: Vec<u16> = Vec::with_capacity(16);
    if pred.m_fin >= 7 {
        pos.push(hi_flag);
    }
    if pred.m_fin == 8 {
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

/// 100% odd-only single-`t` `echo` unitary: maps `acc_t[0..e_bits] = v` (`v in 0..2^{e_bits}`, rest `0`)
/// -> `acc_t = +v * 2^{-256} * P mod r_odd` (`0` clean wires!).
/// If `use_const_lsb1 == true`, `r_t` is `r_mid` (implicit LSB `1` AND implicit top `1`, len `acc_t.len() - 2`).
fn echo_odd_single(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    is_top1: bool,
    use_const_lsb1: bool,
    e_bits: usize,
    all_wires: &[u16],
) {
    if e_bits == 0 {
        return;
    }
    let n_v = (1usize << e_bits) - 1;
    let pool_d = disjoint_pool(all_wires, &[acc_t, r_t, cc]);
    assert!(pool_d.len() >= n_v + 8);
    let dv = &pool_d[0..n_v];
    let p_z = &pool_d[n_v..];

    // Step 0: record `v in 1..=n_v` into dirty `dv[v - 1]`:
    for v in 1..=n_v {
        for j in 0..e_bits { if (v >> j) & 1 == 0 { b.x(acc_t[j]); } }
        let mut c_v = Vec::with_capacity(cc.len() + e_bits);
        c_v.extend_from_slice(cc);
        c_v.extend_from_slice(&acc_t[0..e_bits]);
        b.mcx_dirty(&c_v, dv[v - 1], p_z);
        for j in 0..e_bits { if (v >> j) & 1 == 0 { b.x(acc_t[j]); } }
    }

    // Step 1: map `acc_t[0..e_bits] = v` -> `acc_t[0..38] = v * C`:
    {
        let p_c = disjoint_pool(all_wires, &[&acc_t[0..38], cc]);
        for j in 0..e_bits {
            let mut c_j = Vec::with_capacity(cc.len() + 1);
            c_j.extend_from_slice(cc);
            c_j.push(acc_t[j]);
            b.mcx_dirty(&c_j, acc_t[32 + j], &p_c);
        }
        for &sh in &[4usize, 6, 7, 8, 9] {
            ctrl_asym_add_0clean(b, cc, &acc_t[32..32 + e_bits], &acc_t[0..16], sh, None, all_wires);
        }
    }

    let c_const = 0x1_0000_03d1u64;
    if use_const_lsb1 {
        let (tb, tv) = if is_top1 { (1usize, 1usize) } else { (0usize, 0usize) };
        assert_eq!(r_t.len() + 1 + tb, acc_t.len());
        // Step 2: 256 odd halvings:
        let mut va = VirtualAccConst::new(acc_t);
        for _ in 0..256 { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
        // Step 3: `v = n_v` down to `1`:
        for v in (1..=n_v).rev() {
            let vc = (v as u64) * c_const;
            let d = dv[v - 1];
            let mut cc_d = Vec::with_capacity(cc.len() + 1);
            cc_d.extend_from_slice(cc);
            cc_d.push(d);
            let check_av = |b: &mut Builder, va: &mut VirtualAccConst| {
                for _ in 0..256 { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
                for j in 0..39usize { if (vc >> j) & 1 != 0 { b.x(va.cur[j]); } }
                b.zero_test(cc, &va.cur, d, p_z);
                for j in 0..39usize { if (vc >> j) & 1 != 0 { b.x(va.cur[j]); } }
                for _ in 0..256 { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
            };
            let jv = |b: &mut Builder, c_j: &[u16], cur: &[u16]| {
                negate_mod_const_r_odd(b, c_j, cur, r_t, tb, tv, all_wires);
                let msb = 31 - (v as u32).leading_zeros() as usize;
                let mut va_v = VirtualAccConst::new(cur);
                for _ in 0..=msb {
                    va_v.hlv(b, c_j, r_t, tb, tv, None, false, all_wires);
                }
                for bp in (0..=msb).rev() {
                    va_v.dbl(b, c_j, r_t, tb, tv, None, (v >> bp) & 1 != 0, all_wires);
                }
            };
            jv(b, &cc_d, &va.cur);
            check_av(b, &mut va);
            jv(b, cc, &va.cur);
            check_av(b, &mut va);
            jv(b, cc, &va.cur);
            jv(b, &cc_d, &va.cur);
        }
        va.finish(b, cc, all_wires);
    } else {
        let mut va = VirtualAcc::new(acc_t);
        for _ in 0..256 {
            if is_top1 { va.hlv_odd_top1(b, cc, r_t, None, false, all_wires); }
            else { va.hlv_odd(b, cc, r_t, None, false, all_wires); }
        }
        for v in (1..=n_v).rev() {
            let vc = (v as u64) * c_const;
            let d = dv[v - 1];
            let mut cc_d = Vec::with_capacity(cc.len() + 1);
            cc_d.extend_from_slice(cc);
            cc_d.push(d);
            let check_av = |b: &mut Builder, va: &mut VirtualAcc| {
                for _ in 0..256 {
                    if is_top1 { va.dbl_odd_top1(b, cc, r_t, None, false, all_wires); }
                    else { va.dbl_odd(b, cc, r_t, None, false, all_wires); }
                }
                for j in 0..39usize { if (vc >> j) & 1 != 0 { b.x(va.cur[j]); } }
                b.zero_test(cc, &va.cur, d, p_z);
                for j in 0..39usize { if (vc >> j) & 1 != 0 { b.x(va.cur[j]); } }
                for _ in 0..256 {
                    if is_top1 { va.hlv_odd_top1(b, cc, r_t, None, false, all_wires); }
                    else { va.hlv_odd(b, cc, r_t, None, false, all_wires); }
                }
            };
            let jv = |b: &mut Builder, c_j: &[u16], cur: &[u16]| {
                if is_top1 { negate_mod_0clean_top1(b, c_j, cur, r_t, all_wires); }
                else { negate_mod_0clean(b, c_j, cur, r_t, all_wires); }
                let msb = 31 - (v as u32).leading_zeros() as usize;
                let mut va_v = VirtualAcc::new(cur);
                for _ in 0..=msb {
                    if is_top1 { va_v.hlv_odd_top1(b, c_j, r_t, None, false, all_wires); }
                    else { va_v.hlv_odd(b, c_j, r_t, None, false, all_wires); }
                }
                for bp in (0..=msb).rev() {
                    let bit = (v >> bp) & 1 != 0;
                    if is_top1 { va_v.dbl_odd_top1(b, c_j, r_t, None, bit, all_wires); }
                    else { va_v.dbl_odd(b, c_j, r_t, None, bit, all_wires); }
                }
            };
            jv(b, &cc_d, &va.cur);
            check_av(b, &mut va);
            jv(b, cc, &va.cur);
            check_av(b, &mut va);
            jv(b, cc, &va.cur);
            jv(b, &cc_d, &va.cur);
        }
        va.finish(b, cc, all_wires);
    }
}


/// Lever switch: half-width `L = 256 - m` ping-pong + echo in `S4_Rev` (`B1` & `B2+B3a`).
const USE_HALFPP_S4REV: bool = true;

/// Exact 0-clean-wire `cur <- (cur + 2^{w-1}) mod r_eff` for odd `r_eff = 2^{w-1} + 1 + 2*r_mid` (`0 <= cur < r_eff`).
fn add_2m_top1_const_r_odd(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r_mid: &[u16],
    all_wires: &[u16],
) {
    let w = cur.len();
    debug_assert_eq!(r_mid.len() + 2, w);
    let pool_w = disjoint_pool(all_wires, &[cc, cur, r_mid]);
    b.dec_dirty(cc, cur, None, &pool_w);
    ctrl_asym_sub_0clean(b, cc, r_mid, &cur[1..w], 0, None, all_wires);
    let mut cc_hi = Vec::with_capacity(cc.len() + 1);
    cc_hi.extend_from_slice(cc);
    cc_hi.push(cur[w - 1]);
    let pool_lo = disjoint_pool(all_wires, &[&cc_hi, &cur[0..w - 1], r_mid]);
    b.inc_dirty(&cc_hi, &cur[0..w - 1], None, &pool_lo);
    ctrl_asym_add_0clean(b, &cc_hi, r_mid, &cur[1..w - 1], 0, None, all_wires);
}

/// Exact `cur <- (cur + 2^{w-1-sh}) mod r_eff` for `B2+B3a` (`r_t` len `w - 1`, `r_t[w-2]=1` on `B2`, `0` with `r_t[w-3]=1` on `B3a`).
fn add_2m_sh1_const_r_odd(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r_t: &[u16],
    all_wires: &[u16],
) {
    let w = cur.len();
    debug_assert_eq!(r_t.len() + 1, w);
    let b2_bit = r_t[w - 2];
    let mut cc_b = Vec::with_capacity(cc.len() + 1);
    cc_b.extend_from_slice(cc);
    cc_b.push(b2_bit);
    add_2m_top1_const_r_odd(b, &cc_b, cur, &r_t[0..w - 2], all_wires);
    b.x(b2_bit);
    add_2m_top1_const_r_odd(b, &cc_b, &cur[0..w - 1], &r_t[0..w - 3], all_wires);
    b.x(b2_bit);
}

fn cond_dbl_b2_or_b3(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r_t: &[u16],
    on_b3: bool,
    all_wires: &[u16],
) {
    let w = cur.len();
    let b2_bit = r_t[w - 2];
    if on_b3 { b.x(b2_bit); }
    let mut cc_b = Vec::with_capacity(cc.len() + 1);
    cc_b.extend_from_slice(cc);
    cc_b.push(b2_bit);
    if on_b3 {
        let pool_r = disjoint_pool(all_wires, &[&cc_b, &cur[0..w - 1]]);
        b.rot_left(&cc_b, &cur[0..w - 1], 1, &pool_r);
        double_mod_const_r_odd_norot(b, &cc_b, &cur[0..w - 1], &r_t[0..w - 3], 1, 1, None, false, false, all_wires);
    } else {
        let pool_r = disjoint_pool(all_wires, &[&cc_b, cur]);
        b.rot_left(&cc_b, cur, 1, &pool_r);
        double_mod_const_r_odd_norot(b, &cc_b, cur, &r_t[0..w - 2], 1, 1, None, false, false, all_wires);
    }
    if on_b3 { b.x(b2_bit); }
}

fn cond_hlv_b2_or_b3(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r_t: &[u16],
    on_b3: bool,
    all_wires: &[u16],
) {
    b.reverse(|b| cond_dbl_b2_or_b3(b, cc, cur, r_t, on_b3, all_wires));
}

/// Half-width `L = 256 - m` `echo_odd_single`: maps `acc_t[0..e_bits] = v` -> `+v * 2^{-L} * P mod r_odd`
/// (`max_sh == 0`: `B1` with `is_top1 = true`; `max_sh == 1`: `B2+B3a` with `is_top1 = false`).
#[allow(clippy::too_many_arguments)]
fn echo_odd_single_halfpp(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    max_sh: usize,
    e_bits: usize,
    all_wires: &[u16],
) {
    if e_bits == 0 {
        return;
    }
    assert!(max_sh <= 1);
    let w = acc_t.len();
    let (tb, tv) = if max_sh == 0 { (1usize, 1usize) } else { (0usize, 0usize) };
    assert_eq!(r_t.len() + 1 + tb, w);
    let l0 = 256 - (w - 1);
    let n_v = (1usize << e_bits) - 1;
    let pool_d = disjoint_pool(all_wires, &[acc_t, r_t, cc]);
    assert!(pool_d.len() >= n_v + 8);
    let dv = &pool_d[0..n_v];
    let p_z = &pool_d[n_v..];

    for v in 1..=n_v {
        for j in 0..e_bits { if (v >> j) & 1 == 0 { b.x(acc_t[j]); } }
        let mut c_v = Vec::with_capacity(cc.len() + e_bits);
        c_v.extend_from_slice(cc);
        c_v.extend_from_slice(&acc_t[0..e_bits]);
        b.mcx_dirty(&c_v, dv[v - 1], p_z);
        for j in 0..e_bits { if (v >> j) & 1 == 0 { b.x(acc_t[j]); } }
    }
    {
        let p_c = disjoint_pool(all_wires, &[&acc_t[0..38], cc]);
        for j in 0..e_bits {
            let mut c_j = Vec::with_capacity(cc.len() + 1);
            c_j.extend_from_slice(cc);
            c_j.push(acc_t[j]);
            b.mcx_dirty(&c_j, acc_t[32 + j], &p_c);
        }
        for &sh in &[4usize, 6, 7, 8, 9] {
            ctrl_asym_add_0clean(b, cc, &acc_t[32..32 + e_bits], &acc_t[0..16], sh, None, all_wires);
        }
    }
    let c_const = 0x1_0000_03d1u64;
    let mut va = VirtualAccConst::new(acc_t);
    for _ in 0..l0 { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
    if max_sh == 1 { cond_hlv_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires); }

    for v in (1..=n_v).rev() {
        let vc = (v as u64) * c_const;
        let d = dv[v - 1];
        let mut cc_d = Vec::with_capacity(cc.len() + 1);
        cc_d.extend_from_slice(cc);
        cc_d.push(d);
        let check_av = |b: &mut Builder, va: &mut VirtualAccConst| {
            if max_sh == 1 { cond_dbl_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires); }
            for _ in 0..l0 { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
            for j in 0..39usize { if (vc >> j) & 1 != 0 { b.x(va.cur[j]); } }
            b.zero_test(cc, &va.cur, d, p_z);
            for j in 0..39usize { if (vc >> j) & 1 != 0 { b.x(va.cur[j]); } }
            for _ in 0..l0 { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
            if max_sh == 1 { cond_hlv_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires); }
        };
        let jv = |b: &mut Builder, c_j: &[u16], cur: &[u16]| {
            negate_mod_const_r_odd(b, c_j, cur, r_t, tb, tv, all_wires);
            let msb = 31 - (v as u32).leading_zeros() as usize;
            let mut va_v = VirtualAccConst::new(cur);
            for _ in 0..=msb {
                va_v.hlv(b, c_j, r_t, tb, tv, None, false, all_wires);
            }
            for bp in (0..=msb).rev() {
                va_v.dbl(b, c_j, r_t, tb, tv, None, false, all_wires);
                if (v >> bp) & 1 != 0 {
                    if max_sh == 0 {
                        add_2m_top1_const_r_odd(b, c_j, &va_v.cur, r_t, all_wires);
                    } else {
                        add_2m_sh1_const_r_odd(b, c_j, &va_v.cur, r_t, all_wires);
                    }
                }
            }
            va_v.finish(b, c_j, all_wires);
        };
        jv(b, &cc_d, &va.cur);
        check_av(b, &mut va);
        jv(b, cc, &va.cur);
        check_av(b, &mut va);
        jv(b, cc, &va.cur);
        jv(b, &cc_d, &va.cur);
    }
    va.finish(b, cc, all_wires);
}

/// Half-width `L = 256 - m` odd-only single-`t` solver (`max_sh == 0`: `B1`, `max_sh == 1`: `B2+B3a`).
/// Identical ABI to `solve_single_t_odd`: enters with `acc_t = -u * 2^{-256} * P mod r_odd`,
/// exits with `acc_t[0..n_unk] = u, acc_t[n_unk..] = 0`.
#[allow(clippy::too_many_arguments)]
fn solve_single_t_odd_halfpp(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    max_sh: usize,
    n_unk: usize,
    z_rec: &[u16],
    all_wires: &[u16],
) {
    assert!(max_sh <= 1);
    let w = acc_t.len();
    let (tb, tv) = if max_sh == 0 { (1usize, 1usize) } else { (0usize, 0usize) };
    assert_eq!(r_t.len() + 1 + tb, w);
    let l0 = 256 - (w - 1);
    let n_rec = z_rec.len();
    assert!(n_rec >= 1 && n_rec <= n_unk && n_unk <= 7);
    let e_bits = n_unk - n_rec;
    let s_max = (1usize << n_unk) - 1;
    let pool_z = disjoint_pool(all_wires, &[acc_t, z_rec, cc]);

    let mut va = VirtualAccConst::new(acc_t);
    // Entry rescale ONCE: -u * 2^{-256} * P -> -u * 2^{-L} * P (m = w - 1 - sh doublings):
    let m_shared = (w - 1) - max_sh;
    for _ in 0..m_shared {
        va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
    }
    if max_sh == 1 {
        cond_dbl_b2_or_b3(b, cc, &va.cur, r_t, false, all_wires);
    }

    let step_fwd_c = |b: &mut Builder, va: &mut VirtualAccConst| {
        if max_sh == 0 {
            add_2m_top1_const_r_odd(b, cc, &va.cur, r_t, all_wires);
        } else {
            add_2m_sh1_const_r_odd(b, cc, &va.cur, r_t, all_wires);
            cond_dbl_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires);
        }
        for j in (0..l0).rev() {
            va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { va.sub1(b, cc, r_t, tb, tv, all_wires); }
            else if j == 6 { va.add1(b, cc, r_t, tb, tv, all_wires); }
        }
    };
    let step_rev_c = |b: &mut Builder, va: &mut VirtualAccConst| {
        for j in 0..l0 {
            if matches!(j, 0 | 4 | 10 | 32) { va.sub1(b, cc, r_t, tb, tv, all_wires); }
            else if j == 6 { va.add1(b, cc, r_t, tb, tv, all_wires); }
            va.hlv(b, cc, r_t, tb, tv, None, false, all_wires);
        }
        if max_sh == 0 {
            add_2m_top1_const_r_odd(b, cc, &va.cur, r_t, all_wires);
        } else {
            cond_hlv_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires);
            add_2m_sh1_const_r_odd(b, cc, &va.cur, r_t, all_wires);
        }
    };

    let s_start = if e_bits >= 1 {
        let s_jump = 1usize << e_bits;
        let k_jump = e_bits - 1;
        for _ in 0..k_jump { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
        step_fwd_c(b, &mut va);
        step_rev_c(b, &mut va);
        for _ in 0..k_jump { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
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

    // Step 2: subtract M * P in `l0 + max_sh + n_unk` halvings -> leaves `-u_lo * 2^{-L} * P`!
    let apply_b_unit = |b: &mut Builder, va: &mut VirtualAccConst, b_idx: usize, is_add: bool| {
        if b_idx >= e_bits {
            let zb = z_rec[b_idx - e_bits];
            b.x(zb);
            let mut c_b = Vec::with_capacity(cc.len() + 1);
            c_b.extend_from_slice(cc);
            c_b.push(zb);
            if is_add { va.add1(b, &c_b, r_t, tb, tv, all_wires); }
            else { va.sub1(b, &c_b, r_t, tb, tv, all_wires); }
            b.x(zb);
        } else if is_add {
            va.add1(b, cc, r_t, tb, tv, all_wires);
        } else {
            va.sub1(b, cc, r_t, tb, tv, all_wires);
        }
    };
    let apply_b_sub2m = |b: &mut Builder, va: &mut VirtualAccConst, b_idx: usize, sh_tgt: usize| {
        let mut c_b = Vec::with_capacity(cc.len() + 2);
        c_b.extend_from_slice(cc);
        let zb_opt = if b_idx >= e_bits { Some(z_rec[b_idx - e_bits]) } else { None };
        if let Some(zb) = zb_opt { b.x(zb); c_b.push(zb); }
        if max_sh == 0 {
            b.reverse(|b| add_2m_top1_const_r_odd(b, &c_b, &va.cur, r_t, all_wires));
        } else {
            let b2_bit = r_t[w - 2];
            if sh_tgt == 1 { b.x(b2_bit); }
            c_b.push(b2_bit);
            if sh_tgt == 0 {
                b.reverse(|b| add_2m_top1_const_r_odd(b, &c_b, &va.cur, &r_t[0..w - 2], all_wires));
            } else {
                b.reverse(|b| add_2m_top1_const_r_odd(b, &c_b, &va.cur[0..w - 1], &r_t[0..w - 3], all_wires));
            }
            if sh_tgt == 1 { b.x(b2_bit); }
        }
        if let Some(zb) = zb_opt { b.x(zb); }
    };
    let tot_j = l0 + max_sh + n_unk;
    for j in 0..tot_j {
        if j < n_unk { apply_b_unit(b, &mut va, j, true); }
        if j >= 4 && j < 4 + n_unk { apply_b_unit(b, &mut va, j - 4, true); }
        if j >= 6 && j < 6 + n_unk { apply_b_unit(b, &mut va, j - 6, false); }
        if j >= 10 && j < 10 + n_unk { apply_b_unit(b, &mut va, j - 10, true); }
        if j >= 32 && j < 32 + n_unk { apply_b_unit(b, &mut va, j - 32, true); }
        if j >= l0 && j < l0 + n_unk { apply_b_sub2m(b, &mut va, j - l0, 0); }
        if max_sh == 1 && j >= l0 + 1 && j < l0 + 1 + n_unk { apply_b_sub2m(b, &mut va, j - (l0 + 1), 1); }
        if j < tot_j - 1 {
            va.hlv(b, cc, r_t, tb, tv, None, false, all_wires);
        }
    }
    if e_bits > 0 {
        for _ in 0..(n_unk - 1) {
            va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
        }
        if max_sh == 1 {
            cond_dbl_b2_or_b3(b, cc, &va.cur, r_t, false, all_wires);
        }
    }
    va.finish(b, cc, all_wires);

    if e_bits > 0 {
        negate_mod_const_r_odd(b, cc, acc_t, r_t, tb, tv, all_wires);
        b.reverse(|b| echo_odd_single_halfpp(b, cc, acc_t, r_t, max_sh, e_bits, all_wires));
    }
    for i in 0..n_rec {
        mcswap(b, cc, z_rec[i], acc_t[e_bits + i], all_wires);
    }
}

/// 100% odd-only single-`t` solver: maps `acc_t = -u * 2^{-256} * P mod r_odd` (`u in 0..2^{n_unk}`)
/// -> `acc_t[0..n_unk] = u, acc_t[n_unk..] = 0`, using `z_rec` (`len = n_rec <= n_unk`, clean `0` under `cc`!).
#[allow(clippy::too_many_arguments)]
fn solve_single_t_odd(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    is_top1: bool,
    use_const_lsb1: bool,
    n_unk: usize,
    z_rec: &[u16],
    all_wires: &[u16],
) {
    let n_rec = z_rec.len();
    assert!(n_rec >= 1 && n_rec <= n_unk && n_unk <= 7);
    let e_bits = n_unk - n_rec;
    let s_max = (1usize << n_unk) - 1;
    let pool_z = disjoint_pool(all_wires, &[acc_t, z_rec, cc]);

    if use_const_lsb1 {
        let (tb, tv) = if is_top1 { (1usize, 1usize) } else { (0usize, 0usize) };
        assert_eq!(r_t.len() + 1 + tb, acc_t.len());
        // Step 1 + Step 2 fused in one VirtualAccConst; record HIGH `n_rec` bits `u[e_bits..n_unk]`
        // and jump `0 -> 2^{e_bits}` in 2 P-steps when `e_bits >= 1`!
        let mut va = VirtualAccConst::new(acc_t);
        let step_fwd_c = |b: &mut Builder, va: &mut VirtualAccConst| {
            va.add1(b, cc, r_t, tb, tv, all_wires);
            for j in (0..256usize).rev() {
                va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
                if matches!(j, 32 | 10 | 4 | 0) { va.sub1(b, cc, r_t, tb, tv, all_wires); }
                else if j == 6 { va.add1(b, cc, r_t, tb, tv, all_wires); }
            }
        };
        let step_rev_c = |b: &mut Builder, va: &mut VirtualAccConst| {
            for j in 0..256usize {
                if matches!(j, 0 | 4 | 10 | 32) { va.sub1(b, cc, r_t, tb, tv, all_wires); }
                else if j == 6 { va.add1(b, cc, r_t, tb, tv, all_wires); }
                va.hlv(b, cc, r_t, tb, tv, None, false, all_wires);
            }
            va.add1(b, cc, r_t, tb, tv, all_wires);
        };
        let s_start = if e_bits >= 1 {
            let s_jump = 1usize << e_bits;
            let k_jump = e_bits - 1;
            for _ in 0..k_jump { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
            step_fwd_c(b, &mut va);
            step_rev_c(b, &mut va);
            for _ in 0..k_jump { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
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
        // Step 2: subtract `M * P` (`M = s_max - (u_hi << e_bits)`) in `256 + n_unk` odd-only halving sweep:
        let apply_b = |b: &mut Builder, va: &mut VirtualAccConst, b_idx: usize, is_add: bool| {
            if b_idx >= e_bits {
                let zb = z_rec[b_idx - e_bits];
                b.x(zb);
                let mut c_b = Vec::with_capacity(cc.len() + 1);
                c_b.extend_from_slice(cc);
                c_b.push(zb);
                if is_add { va.add1(b, &c_b, r_t, tb, tv, all_wires); }
                else { va.sub1(b, &c_b, r_t, tb, tv, all_wires); }
                b.x(zb);
            } else if is_add {
                va.add1(b, cc, r_t, tb, tv, all_wires);
            } else {
                va.sub1(b, cc, r_t, tb, tv, all_wires);
            }
        };
        for j in 0..(256 + n_unk) {
            if j < n_unk { apply_b(b, &mut va, j, true); }
            if j >= 4 && j < 4 + n_unk { apply_b(b, &mut va, j - 4, true); }
            if j >= 6 && j < 6 + n_unk { apply_b(b, &mut va, j - 6, false); }
            if j >= 10 && j < 10 + n_unk { apply_b(b, &mut va, j - 10, true); }
            if j >= 32 && j < 32 + n_unk { apply_b(b, &mut va, j - 32, true); }
            if j >= 256 { apply_b(b, &mut va, j - 256, false); }
            if j < 256 + n_unk - 1 {
                va.hlv(b, cc, r_t, tb, tv, None, false, all_wires);
            }
        }
        if e_bits > 0 {
            for _ in 0..(n_unk - 1) {
                va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
            }
        }
        va.finish(b, cc, all_wires);
        // Step 3: reverse `echo` if `e_bits > 0` -> `acc_t[0..e_bits] = u_lo` directly in place!
        if e_bits > 0 {
            negate_mod_const_r_odd(b, cc, acc_t, r_t, tb, tv, all_wires);
            b.reverse(|b| echo_odd_single(b, cc, acc_t, r_t, is_top1, true, e_bits, all_wires));
        }
    } else {
        let mut va = VirtualAcc::new(acc_t);
        let step_fwd_d = |b: &mut Builder, va: &mut VirtualAcc| {
            if is_top1 { va.add1_odd_top1(b, cc, r_t, all_wires); } else { va.add1_odd(b, cc, r_t, all_wires); }
            for j in (0..256usize).rev() {
                if is_top1 { va.dbl_odd_top1(b, cc, r_t, None, false, all_wires); }
                else { va.dbl_odd(b, cc, r_t, None, false, all_wires); }
                if matches!(j, 32 | 10 | 4 | 0) {
                    if is_top1 { va.sub1_odd_top1(b, cc, r_t, all_wires); } else { va.sub1_odd(b, cc, r_t, all_wires); }
                } else if j == 6 {
                    if is_top1 { va.add1_odd_top1(b, cc, r_t, all_wires); } else { va.add1_odd(b, cc, r_t, all_wires); }
                }
            }
        };
        let step_rev_d = |b: &mut Builder, va: &mut VirtualAcc| {
            for j in 0..256usize {
                if matches!(j, 0 | 4 | 10 | 32) {
                    if is_top1 { va.sub1_odd_top1(b, cc, r_t, all_wires); } else { va.sub1_odd(b, cc, r_t, all_wires); }
                } else if j == 6 {
                    if is_top1 { va.add1_odd_top1(b, cc, r_t, all_wires); } else { va.add1_odd(b, cc, r_t, all_wires); }
                }
                if is_top1 { va.hlv_odd_top1(b, cc, r_t, None, false, all_wires); }
                else { va.hlv_odd(b, cc, r_t, None, false, all_wires); }
            }
            if is_top1 { va.add1_odd_top1(b, cc, r_t, all_wires); } else { va.add1_odd(b, cc, r_t, all_wires); }
        };
        let s_start = if e_bits >= 1 {
            let s_jump = 1usize << e_bits;
            let k_jump = e_bits - 1;
            for _ in 0..k_jump {
                if is_top1 { va.hlv_odd_top1(b, cc, r_t, None, false, all_wires); }
                else { va.hlv_odd(b, cc, r_t, None, false, all_wires); }
            }
            step_fwd_d(b, &mut va);
            step_rev_d(b, &mut va);
            for _ in 0..k_jump {
                if is_top1 { va.dbl_odd_top1(b, cc, r_t, None, false, all_wires); }
                else { va.dbl_odd(b, cc, r_t, None, false, all_wires); }
            }
            b.zero_test(cc, &va.cur, z_rec[0], &pool_z);
            s_jump + 1
        } else {
            1usize
        };
        for s in s_start..=s_max {
            if (s & 1) == 1 { step_fwd_d(b, &mut va); } else { step_rev_d(b, &mut va); }
            for bit in 0..n_rec {
                if (s >> (bit + e_bits)) & 1 != 0 {
                    b.zero_test(cc, &va.cur, z_rec[bit], &pool_z);
                }
            }
        }
        let apply_b = |b: &mut Builder, va: &mut VirtualAcc, b_idx: usize, is_add: bool| {
            let mut c_b = Vec::with_capacity(cc.len() + 1);
            c_b.extend_from_slice(cc);
            if b_idx >= e_bits {
                b.x(z_rec[b_idx - e_bits]);
                c_b.push(z_rec[b_idx - e_bits]);
            }
            if is_top1 {
                if is_add { va.add1_odd_top1(b, &c_b, r_t, all_wires); }
                else { va.sub1_odd_top1(b, &c_b, r_t, all_wires); }
            } else if is_add {
                va.add1_odd(b, &c_b, r_t, all_wires);
            } else {
                va.sub1_odd(b, &c_b, r_t, all_wires);
            }
            if b_idx >= e_bits { b.x(z_rec[b_idx - e_bits]); }
        };
        for j in 0..(256 + n_unk) {
            if j < n_unk { apply_b(b, &mut va, j, true); }
            if j >= 4 && j < 4 + n_unk { apply_b(b, &mut va, j - 4, true); }
            if j >= 6 && j < 6 + n_unk { apply_b(b, &mut va, j - 6, false); }
            if j >= 10 && j < 10 + n_unk { apply_b(b, &mut va, j - 10, true); }
            if j >= 32 && j < 32 + n_unk { apply_b(b, &mut va, j - 32, true); }
            if j >= 256 { apply_b(b, &mut va, j - 256, false); }
            if j < 256 + n_unk - 1 {
                if is_top1 { va.hlv_odd_top1(b, cc, r_t, None, false, all_wires); }
                else { va.hlv_odd(b, cc, r_t, None, false, all_wires); }
            }
        }
        if e_bits > 0 {
            for _ in 0..(n_unk - 1) {
                if is_top1 { va.dbl_odd_top1(b, cc, r_t, None, false, all_wires); }
                else { va.dbl_odd(b, cc, r_t, None, false, all_wires); }
            }
        }
        va.finish(b, cc, all_wires);
        if e_bits > 0 {
            if is_top1 { negate_mod_0clean_top1(b, cc, acc_t, r_t, all_wires); }
            else { negate_mod_0clean(b, cc, acc_t, r_t, all_wires); }
            b.reverse(|b| echo_odd_single(b, cc, acc_t, r_t, is_top1, false, e_bits, all_wires));
        }
    }

    // Step 4: swap `z_rec[0..n_rec]` (`u[e_bits..n_unk]`) into `acc_t[e_bits..n_unk]`:
    for i in 0..n_rec {
        mcswap(b, cc, z_rec[i], acc_t[e_bits + i], all_wires);
    }
}

/// Shared multi-t ping-pong (`is_top1 = true` or `false`) on `acc` mod `r_in`, writing `u_miss` into `z_dst`.
fn run_shared_pingpong_mul_gen(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    r_in: &[u16],
    is_top1: bool,
    k_bits: usize,
    z_dst: &[u16],
    all_wires: &[u16],
) {
    assert!((1..=6).contains(&k_bits) && z_dst.len() == k_bits);
    assert_eq!(r_in.len(), if is_top1 { acc.len() - 1 } else { acc.len() });
    let s_max = (1usize << k_bits) - 1;
    let s_shared_end = if k_bits >= 2 { (1usize << (k_bits - 1)) - 1 } else { 0 };
    let add_unit_slices = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_add: bool| {
        for t in 0..k_bits {
            let lim = 1usize << (k_bits - t);
            if s_cur >= lim { continue; }
            for z in 0..t { b.x(r_in[z]); }
            let mut cc = Vec::with_capacity(ctrls.len() + t + 1);
            cc.extend_from_slice(ctrls);
            for z in 0..=t { cc.push(r_in[z]); }
            if is_top1 {
                if is_add {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &r_in[t..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &r_in[t..], None, true, all_wires);
                } else {
                    b.reverse(|b| {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &r_in[t..], None, false, all_wires));
                        super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &r_in[t..], None, true, all_wires);
                    });
                }
            } else if is_add {
                b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, false, all_wires));
                super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, true, all_wires);
            } else {
                b.reverse(|b| {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, true, all_wires);
                });
            }
            for z in 0..t { b.x(r_in[z]); }
        }
    };
    let pool_z = disjoint_pool(all_wires, &[acc, &r_in[..k_bits], z_dst, ctrls]);
    for s in 1..=s_max {
        let odd_s = (s & 1) == 1;
        if s <= s_shared_end {
            let mut va = VirtualAcc::new(acc);
            if odd_s {
                add_unit_slices(b, &va.cur, s, true);
                for j in (0..256usize).rev() {
                    if is_top1 { va.dbl_top1(b, ctrls, r_in, None, all_wires); }
                    else { va.dbl(b, ctrls, r_in, None, all_wires); }
                    if matches!(j, 32 | 10 | 4 | 0) { add_unit_slices(b, &va.cur, s, false); }
                    else if j == 6 { add_unit_slices(b, &va.cur, s, true); }
                }
            } else {
                for j in 0..256usize {
                    if matches!(j, 0 | 4 | 10 | 32) { add_unit_slices(b, &va.cur, s, false); }
                    else if j == 6 { add_unit_slices(b, &va.cur, s, true); }
                    if is_top1 { va.hlv_top1(b, ctrls, r_in, None, all_wires); }
                    else { va.hlv(b, ctrls, r_in, None, all_wires); }
                }
                add_unit_slices(b, &va.cur, s, true);
            }
            va.finish(b, ctrls, all_wires);
        } else {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(r_in[0]);
            let mut va = VirtualAcc::new(acc);
            if odd_s {
                if is_top1 { va.add1_odd_top1(b, &cc, r_in, all_wires); } else { va.add1_odd(b, &cc, r_in, all_wires); }
                for j in (0..256usize).rev() {
                    if is_top1 { va.dbl_odd_top1(b, &cc, r_in, None, false, all_wires); }
                    else { va.dbl_odd(b, &cc, r_in, None, false, all_wires); }
                    if matches!(j, 32 | 10 | 4 | 0) {
                        if is_top1 { va.sub1_odd_top1(b, &cc, r_in, all_wires); } else { va.sub1_odd(b, &cc, r_in, all_wires); }
                    } else if j == 6 {
                        if is_top1 { va.add1_odd_top1(b, &cc, r_in, all_wires); } else { va.add1_odd(b, &cc, r_in, all_wires); }
                    }
                }
            } else {
                for j in 0..256usize {
                    if matches!(j, 0 | 4 | 10 | 32) {
                        if is_top1 { va.sub1_odd_top1(b, &cc, r_in, all_wires); } else { va.sub1_odd(b, &cc, r_in, all_wires); }
                    } else if j == 6 {
                        if is_top1 { va.add1_odd_top1(b, &cc, r_in, all_wires); } else { va.add1_odd(b, &cc, r_in, all_wires); }
                    }
                    if is_top1 { va.hlv_odd_top1(b, &cc, r_in, None, false, all_wires); }
                    else { va.hlv_odd(b, &cc, r_in, None, false, all_wires); }
                }
                if is_top1 { va.add1_odd_top1(b, &cc, r_in, all_wires); } else { va.add1_odd(b, &cc, r_in, all_wires); }
            }
            va.finish(b, &cc, all_wires);
        }
        for t in 0..k_bits {
            let n_unk = k_bits - t;
            let max_t = (1usize << n_unk) - 1;
            if s > max_t { continue; }
            for z in 0..t { b.x(r_in[z]); }
            let mut cc = Vec::with_capacity(ctrls.len() + t + 1);
            cc.extend_from_slice(ctrls);
            for z in 0..=t { cc.push(r_in[z]); }
            for bit in 0..n_unk {
                if (s >> bit) & 1 != 0 {
                    b.zero_test(&cc, acc, z_dst[t + bit], &pool_z);
                }
            }
            for z in 0..t { b.x(r_in[z]); }
        }
    }
    let mut va_z = VirtualAcc::new(acc);
    let apply_bit_m = |b: &mut Builder, cur_a: &[u16], b_idx: usize, is_add: bool| {
        for t in 0..(k_bits - b_idx) {
            for z in 0..t { b.x(r_in[z]); }
            let zb = z_dst[t + b_idx];
            b.x(zb);
            let mut cc = Vec::with_capacity(ctrls.len() + t + 2);
            cc.extend_from_slice(ctrls);
            for z in 0..=t { cc.push(r_in[z]); }
            cc.push(zb);
            if is_top1 {
                if is_add {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &r_in[t..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &r_in[t..], None, true, all_wires);
                } else {
                    b.reverse(|b| {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &r_in[t..], None, false, all_wires));
                        super::div_622::double_mod_odd_only_0clean_top1_norot(b, &cc, &cur_a[t..], &r_in[t..], None, true, all_wires);
                    });
                }
            } else if is_add {
                b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, false, all_wires));
                super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, true, all_wires);
            } else {
                b.reverse(|b| {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, true, all_wires);
                });
            }
            b.x(zb);
            for z in 0..t { b.x(r_in[z]); }
        }
    };
    for j in 0..(256 + k_bits) {
        if j < k_bits { apply_bit_m(b, &va_z.cur, j, true); }
        if j >= 4 && j < 4 + k_bits { apply_bit_m(b, &va_z.cur, j - 4, true); }
        if j >= 6 && j < 6 + k_bits { apply_bit_m(b, &va_z.cur, j - 6, false); }
        if j >= 10 && j < 10 + k_bits { apply_bit_m(b, &va_z.cur, j - 10, true); }
        if j >= 32 && j < 32 + k_bits { apply_bit_m(b, &va_z.cur, j - 32, true); }
        if j >= 256 { apply_bit_m(b, &va_z.cur, j - 256, false); }
        if j < 256 + k_bits - 1 {
            if is_top1 { va_z.hlv_top1(b, ctrls, r_in, None, all_wires); }
            else { va_z.hlv(b, ctrls, r_in, None, all_wires); }
        }
    }
    for _ in 0..(k_bits - 1) {
        if is_top1 { va_z.dbl_top1(b, ctrls, r_in, None, all_wires); }
        else { va_z.dbl(b, ctrls, r_in, None, all_wires); }
    }
    va_z.finish(b, ctrls, all_wires);
}

/// Merged `t >= 3` solver on `(acc, r_in)` (`is_top1 = false`), latching `g_t3 = tmp[0]` and using
/// `z_dst = [tmp[1], r_in[0], r_in[1], r_in[2]]` (`4` clean zero wires!).
fn solve_t3_merged(
    b: &mut Builder,
    en: &[u16],
    acc: &[u16],
    r_in: &[u16],
    tmp: &[u16],
    tmp0_global0: bool,
    all_wires: &[u16],
) {
    assert!((tmp.len() >= 2 || (tmp0_global0 && tmp.len() == 1 && !en.is_empty())) && r_in.len() == acc.len());
    let g_t3 = tmp[0];
    for z in 0..3 { b.x(r_in[z]); }
    let mut cc_3 = Vec::with_capacity(en.len() + 3);
    cc_3.extend_from_slice(en);
    for z in 0..3 { cc_3.push(r_in[z]); }
    let p_g = disjoint_pool(all_wires, &[&cc_3, &[g_t3]]);
    b.mcx_dirty(&cc_3, g_t3, &p_g);
    for z in 0..3 { b.x(r_in[z]); }

    let en_t3: Vec<u16> = if tmp0_global0 {
        vec![g_t3]
    } else {
        let mut v = Vec::with_capacity(en.len() + 1);
        v.extend_from_slice(en);
        v.push(g_t3);
        v
    };
    let flip_en0 = tmp.len() == 1;
    let z0 = if flip_en0 {
        let ew = en[0];
        assert!(!acc.contains(&ew) && !r_in.contains(&ew) && ew != g_t3);
        b.cx(g_t3, ew);
        ew
    } else {
        tmp[1]
    };
    let acc_8 = &acc[3..];
    let r_8 = &r_in[3..];
    let z_dst = [z0, r_in[0], r_in[1], r_in[2]];
    // Move the `min(v_2(r_8), 4)` parked parity bits out of `acc_8[0..4]` into `z_dst[0..4]`:
    for b_idx in 0..4usize {
        for z in 0..=b_idx { b.x(r_8[z]); }
        let mut cc = Vec::with_capacity(en_t3.len() + b_idx + 1);
        cc.extend_from_slice(&en_t3);
        for z in 0..=b_idx { cc.push(r_8[z]); }
        mcswap(b, &cc, acc_8[b_idx], z_dst[b_idx], all_wires);
        for z in 0..=b_idx { b.x(r_8[z]); }
    }
    run_shared_pingpong_mul_gen(b, &en_t3, acc_8, r_8, false, 4, &z_dst, all_wires);
    for i in 0..4usize {
        mcswap(b, &en_t3, z_dst[i], acc_8[i], all_wires);
    }
    if flip_en0 {
        b.cx(g_t3, z0);
    }

    for z in 0..3 { b.x(r_in[z]); }
    b.mcx_dirty(&cc_3, g_t3, &p_g);
    for z in 0..3 { b.x(r_in[z]); }
}

/// Fast odd-only top-1 `short_naf` on `acc` (len `w`) with `x` (len `l <= 256`) mod odd `r = m_lo + 2^{w-1}` (`m_lo` len `w - 1`).
fn short_naf_odd_only_top1_fast(
    b: &mut Builder,
    en: &[u16],
    acc: &[u16],
    x: &[u16],
    m_lo: &[u16],
    all_wires: &[u16],
) {
    let l = x.len();
    let ext = disjoint_pool(all_wires, &[acc, x, m_lo, en]);
    let z = &ext[..33];
    let d = ext[33];
    let mut c_d = Vec::with_capacity(en.len() + 1);
    c_d.extend_from_slice(en);
    c_d.push(d);
    let mut va = VirtualAcc::new(acc);
    for &q in x.iter().rev() { va.dbl_odd_top1(b, en, m_lo, Some(q), false, all_wires); }
    negate_mod_0clean_top1(b, en, &va.cur, m_lo, all_wires);
    for _ in 0..(256 - l) { va.dbl_odd_top1(b, en, m_lo, None, false, all_wires); }
    for &q in z { va.hlv_odd_top1(b, en, m_lo, Some(q), false, all_wires); }
    negate_mod_0clean_top1(b, &c_d, &va.cur, m_lo, all_wires);
    va.sub1_odd_top1(b, &c_d, m_lo, all_wires);
    extend_c_624(b, x, z, Some(d), all_wires);
    va.add1_odd_top1(b, &c_d, m_lo, all_wires);
    b.reverse(|b| extend_c_624(b, x, z, Some(d), all_wires));
    negate_mod_0clean_top1(b, &c_d, &va.cur, m_lo, all_wires);
    extend_c_624(b, x, z, None, all_wires);
    for &q in z.iter().rev().chain(x.iter().rev()) { va.dbl_odd_top1(b, en, m_lo, Some(q), false, all_wires); }
    b.reverse(|b| extend_c_624(b, x, z, None, all_wires));
    va.finish(b, en, all_wires);
}

/// Stage A per-`m_fin` (`1..=7`):
/// - On `t >= 3`: if `solve_t3_here`, restores `acc[3..7] = u_lo7[3..7]` and zeroes `acc[7..k_fin]`;
///   otherwise leaves `acc[3..]` ready for `solve_t3_merged` (with parity bits parked in `acc[3..3+min(v_2(r_8),4)]`).
/// - On `t in {0, 1, 2}`: prepares `acc` for `solve_t012_odd_fast`.
#[allow(clippy::too_many_arguments)]
fn prep_t012_and_solve_t3_m1_to_7(
    b: &mut Builder,
    en: &[u16],
    acc: &[u16],
    u_hi: &[u16],
    r_rev: &[u16],
    base_clean: &[u16],
    solve_t3_here: bool,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let k_fin = acc.len();
    let l_hi = u_hi.len();
    assert_eq!(r_rev.len(), k_fin);
    assert_eq!(l_hi, k_fin - 8);
    assert!(base_clean.len() >= 2);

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
        let tmp4 = [base_clean[1], r_rev[0], r_rev[1], r_rev[2]];
        let acc_8 = &acc[3..k_fin];
        let r_8 = &r_rev[3..k_fin];
        let m_8 = &r_rev[3..k_fin - 1];
        let w_8 = k_fin - 3;

        {
            let p_m = disjoint_pool(all_wires, &[&acc[0..7]]);
            b.ttk_ctrl_add(&[], &acc[0..3], &acc[4..7], None, &p_m);
            b.ttk_ctrl_add(&[], &acc[0..2], &acc[5..7], None, &p_m);
            let pool = disjoint_pool(all_wires, &[&acc[3..7], &r_8[0..4], &tmp4, &en_3]);
            for b_idx in 0..4usize {
                for z in 0..=b_idx { b.x(r_8[z]); }
                let mut cc = Vec::with_capacity(en_3.len() + b_idx + 2);
                cc.extend_from_slice(&en_3);
                for z in 0..=b_idx { cc.push(r_8[z]); }
                cc.push(acc[3 + b_idx]);
                b.mcx_dirty(&cc, tmp4[b_idx], &pool);
                for z in 0..=b_idx { b.x(r_8[z]); }
            }
            b.ttk_ctrl_sub(&[], &acc[0..2], &acc[5..7], None, &p_m);
            b.ttk_ctrl_sub(&[], &acc[0..3], &acc[4..7], None, &p_m);
        }
        let mut u_hi3: Vec<u16> = Vec::with_capacity(w_8 - 1);
        u_hi3.extend_from_slice(&tmp4);
        u_hi3.extend_from_slice(u_hi);
        assert_eq!(u_hi3.len(), w_8 - 1);
        b.reverse(|b| horner_even_eighth_top1_ctrl(b, &en_3, acc_8, &u_hi3, acc[1], acc[2], m_8, prime, all_wires));
        {
            let mut va = VirtualAcc::new(acc_8);
            for _ in 0..(w_8 - 1) { va.dbl_top1(b, &en_3, m_8, None, all_wires); }
            va.finish(b, &en_3, all_wires);
        }
        for s_t in 0..4usize {
            for z in 0..=s_t { b.x(m_8[z]); }
            let mut cc = Vec::with_capacity(en_3.len() + s_t + 1);
            cc.extend_from_slice(&en_3);
            for z in 0..=s_t { cc.push(m_8[z]); }
            b.reverse(|b| super::div_622::double_mod_even_iron_safe_top1(b, &cc, &acc_8[s_t + 1..], &m_8[s_t + 1..], None, acc_8[s_t], all_wires));
            for z in 0..=s_t { b.x(m_8[z]); }
        }
        negate_mod_0clean_top1(b, &en_3, acc_8, m_8, all_wires);
        if solve_t3_here {
            run_shared_pingpong_mul_gen(b, &en_3, acc_8, m_8, true, 4, &tmp4, all_wires);
            for i in 0..4usize { mcswap(b, &en_3, tmp4[i], acc[3 + i], all_wires); }
        } else {
            // Park parity bits `tmp4[0..min(v_2(r_8), 4)]` into zero `acc_8[0..min(v_2(r_8), 4)]` so `tmp4 === 0`!
            for b_idx in 0..4usize {
                for z in 0..=b_idx { b.x(r_8[z]); }
                let mut cc = Vec::with_capacity(en_3.len() + b_idx + 1);
                cc.extend_from_slice(&en_3);
                for z in 0..=b_idx { cc.push(r_8[z]); }
                mcswap(b, &cc, tmp4[b_idx], acc_8[b_idx], all_wires);
                for z in 0..=b_idx { b.x(r_8[z]); }
            }
        }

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
        let unk_bits = 7 - t;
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

/// 100% odd-only `t in {0, 1, 2}` solver on `(acc, r_in)` (`t >= 3` untouched!):
/// - `t == 2`: latches `f2 = tmp[0]`, reuses `acc[0], r_in[0], r_in[1]` (+ `r_in[2]` when `is_top1`), `0` echo on `B5..8, B2, B1` and `1`-bit echo on `B3a4a`!
/// - `t == 1`: latches `f1 = tmp[0]`, reuses `acc[0], r_in[0]` (+ `r_in[1]` when `is_top1`), `2`-bit echo on `B5..8, B2, B1` and `3`-bit echo on `B3a4a`!
/// - `t == 0`: direct odd-only ping-pong + odd-only `echo`!
fn solve_t012_shared_127(
    b: &mut Builder,
    en: &[u16],
    acc: &[u16],
    r_in: &[u16],
    is_top1: bool,
    tmp: &[u16],
    all_wires: &[u16],
) {
    let k_tmp = tmp.len();
    assert!((2..=3).contains(&k_tmp));
    assert_eq!(r_in.len(), if is_top1 { acc.len() - 1 } else { acc.len() });

    // ---- (1) t == 2 (`!r_in[0], !r_in[1], r_in[2]`, 5 unknown bits `u_lo7[2..7]`) ----
    {
        let f2 = tmp[0];
        b.x(r_in[0]); b.x(r_in[1]);
        let mut cc_2 = Vec::with_capacity(en.len() + 3);
        cc_2.extend_from_slice(en);
        cc_2.push(r_in[0]); cc_2.push(r_in[1]); cc_2.push(r_in[2]);
        let p_f2 = disjoint_pool(all_wires, &[&cc_2, &[f2]]);
        b.mcx_dirty(&cc_2, f2, &p_f2);
        b.x(r_in[0]); b.x(r_in[1]);

        let mut en_f2 = Vec::with_capacity(en.len() + 1);
        en_f2.extend_from_slice(en);
        en_f2.push(f2);
        {
            let p_r2 = disjoint_pool(all_wires, &[&en_f2, &[r_in[2]]]);
            b.mcx_dirty(&en_f2, r_in[2], &p_r2); // flip LSB 1 -> 0 -> 5th clean wire!
            let z_rec = [acc[0], r_in[0], r_in[1], r_in[2], tmp[1]];
            solve_single_t_odd(b, &en_f2, &acc[2..], &r_in[3..], is_top1, true, 5, &z_rec, all_wires);
            b.mcx_dirty(&en_f2, r_in[2], &p_r2);
        }
        {
            let p_a0 = disjoint_pool(all_wires, &[&en_f2, &[acc[0]]]);
            b.mcx_dirty(&en_f2, acc[0], &p_a0); // restore acc[0] = u_lo7[0] = 1
        }

        b.x(r_in[0]); b.x(r_in[1]);
        b.mcx_dirty(&cc_2, f2, &p_f2);
        b.x(r_in[0]); b.x(r_in[1]);
    }

    // ---- (2) t == 1 (`!r_in[0], r_in[1]`, 6 unknown bits `u_lo7[1..7]`) ----
    {
        let f1 = tmp[0];
        b.x(r_in[0]);
        let mut cc_1 = Vec::with_capacity(en.len() + 2);
        cc_1.extend_from_slice(en);
        cc_1.push(r_in[0]); cc_1.push(r_in[1]);
        let p_f1 = disjoint_pool(all_wires, &[&cc_1, &[f1]]);
        b.mcx_dirty(&cc_1, f1, &p_f1);
        b.x(r_in[0]);

        let mut en_f1 = Vec::with_capacity(en.len() + 1);
        en_f1.extend_from_slice(en);
        en_f1.push(f1);
        {
            let p_r1 = disjoint_pool(all_wires, &[&en_f1, &[r_in[1]]]);
            b.mcx_dirty(&en_f1, r_in[1], &p_r1); // flip LSB 1 -> 0 -> extra clean wire!
            let mut z_rec: Vec<u16> = Vec::with_capacity(k_tmp + 2);
            z_rec.push(acc[0]);
            z_rec.push(r_in[0]);
            z_rec.push(r_in[1]);
            z_rec.extend_from_slice(&tmp[1..k_tmp]);
            solve_single_t_odd(b, &en_f1, &acc[1..], &r_in[2..], is_top1, true, 6, &z_rec, all_wires);
            b.mcx_dirty(&en_f1, r_in[1], &p_r1);
        }
        {
            let p_a0 = disjoint_pool(all_wires, &[&en_f1, &[acc[0]]]);
            b.mcx_dirty(&en_f1, acc[0], &p_a0); // restore acc[0] = u_lo7[0] = 1
        }

        b.x(r_in[0]);
        b.mcx_dirty(&cc_1, f1, &p_f1);
        b.x(r_in[0]);
    }

    // ---- (3) t == 0 (`r_in[0] == 1`, 7 unknown bits `u_lo7[0..7]`) ----
    {
        let mut cc_0 = Vec::with_capacity(en.len() + 1);
        cc_0.extend_from_slice(en);
        cc_0.push(r_in[0]);
        solve_single_t_odd(b, &cc_0, acc, r_in, is_top1, false, 7, tmp, all_wires);
    }
}

/// 1-control `t in {0, 1, 2}` solver when `g_flag` is GLOBALLY `0` on 100% of inputs and `en` is disjoint
/// from `acc`, `r_in`, `g_flag`, and `extra_tmp`:
/// latches `g_flag = [en && t_cond]`, then flips `r_in[t]` AND every wire in `en` (`1 -> 0` under `g_flag`)
/// as extra clean zero wires for `z_rec`, running `solve_single_t_odd` under 1-control `&[g_flag]`!
fn solve_t012_shared_127_global0(
    b: &mut Builder,
    en: &[u16],
    acc: &[u16],
    r_in: &[u16],
    is_top1: bool,
    g_flag: u16,
    extra_tmp: &[u16],
    max_sh_opt: Option<usize>,
    all_wires: &[u16],
) {
    assert!(!en.is_empty());
    assert_eq!(r_in.len(), if is_top1 { acc.len() - 1 } else { acc.len() });
    for &ew in en {
        assert!(!acc.contains(&ew) && !r_in.contains(&ew) && ew != g_flag && !extra_tmp.contains(&ew));
    }

    // ---- (1) t == 2 (`!r_in[0], !r_in[1], r_in[2]`, 5 unknown bits -> 5 clean wires, 0 echo!) ----
    {
        b.x(r_in[0]); b.x(r_in[1]);
        let mut cc_2 = Vec::with_capacity(en.len() + 3);
        cc_2.extend_from_slice(en);
        cc_2.push(r_in[0]); cc_2.push(r_in[1]); cc_2.push(r_in[2]);
        let p_f2 = disjoint_pool(all_wires, &[&cc_2, &[g_flag]]);
        b.mcx_dirty(&cc_2, g_flag, &p_f2);
        b.x(r_in[0]); b.x(r_in[1]);

        b.cx(g_flag, r_in[2]); // flip LSB 1 -> 0 -> 4th clean wire!
        let fifth = if !extra_tmp.is_empty() {
            extra_tmp[0]
        } else {
            b.cx(g_flag, en[0]);
            en[0]
        };
        let z_rec = [acc[0], r_in[0], r_in[1], r_in[2], fifth];
        if let Some(msh) = max_sh_opt {
            if USE_HALFPP_S4REV { solve_single_t_odd_halfpp(b, &[g_flag], &acc[2..], &r_in[3..], msh, 5, &z_rec, all_wires); }
            else { solve_single_t_odd(b, &[g_flag], &acc[2..], &r_in[3..], is_top1, true, 5, &z_rec, all_wires); }
        } else {
            solve_single_t_odd(b, &[g_flag], &acc[2..], &r_in[3..], is_top1, true, 5, &z_rec, all_wires);
        }
        if extra_tmp.is_empty() { b.cx(g_flag, en[0]); }
        b.cx(g_flag, r_in[2]);
        b.cx(g_flag, acc[0]); // restore acc[0] = u_lo7[0] = 1

        b.x(r_in[0]); b.x(r_in[1]);
        b.mcx_dirty(&cc_2, g_flag, &p_f2);
        b.x(r_in[0]); b.x(r_in[1]);
    }

    // ---- (2) t == 1 (`!r_in[0], r_in[1]`, 6 unknown bits -> flips r_in[1] + en!) ----
    {
        b.x(r_in[0]);
        let mut cc_1 = Vec::with_capacity(en.len() + 2);
        cc_1.extend_from_slice(en);
        cc_1.push(r_in[0]); cc_1.push(r_in[1]);
        let p_f1 = disjoint_pool(all_wires, &[&cc_1, &[g_flag]]);
        b.mcx_dirty(&cc_1, g_flag, &p_f1);
        b.x(r_in[0]);

        b.cx(g_flag, r_in[1]);
        let mut z_rec: Vec<u16> = Vec::with_capacity(6);
        z_rec.push(acc[0]);
        z_rec.push(r_in[0]);
        z_rec.push(r_in[1]);
        for &tw in extra_tmp {
            if z_rec.len() < 6 { z_rec.push(tw); }
        }
        let mut flipped_en: Vec<u16> = Vec::with_capacity(en.len());
        for &ew in en {
            if z_rec.len() < 6 {
                b.cx(g_flag, ew);
                flipped_en.push(ew);
                z_rec.push(ew);
            }
        }
        if let Some(msh) = max_sh_opt {
            if USE_HALFPP_S4REV { solve_single_t_odd_halfpp(b, &[g_flag], &acc[1..], &r_in[2..], msh, 6, &z_rec, all_wires); }
            else { solve_single_t_odd(b, &[g_flag], &acc[1..], &r_in[2..], is_top1, true, 6, &z_rec, all_wires); }
        } else {
            solve_single_t_odd(b, &[g_flag], &acc[1..], &r_in[2..], is_top1, true, 6, &z_rec, all_wires);
        }
        for &ew in &flipped_en { b.cx(g_flag, ew); }
        b.cx(g_flag, r_in[1]);
        b.cx(g_flag, acc[0]); // restore acc[0] = u_lo7[0] = 1

        b.x(r_in[0]);
        b.mcx_dirty(&cc_1, g_flag, &p_f1);
        b.x(r_in[0]);
    }

    // ---- (3) t == 0 (`r_in[0] == 1`, 7 unknown bits -> flips r_in[0] + en!) ----
    {
        let mut cc_0 = Vec::with_capacity(en.len() + 1);
        cc_0.extend_from_slice(en);
        cc_0.push(r_in[0]);
        let p_f0 = disjoint_pool(all_wires, &[&cc_0, &[g_flag]]);
        b.mcx_dirty(&cc_0, g_flag, &p_f0);

        b.cx(g_flag, r_in[0]);
        let mut z_rec: Vec<u16> = Vec::with_capacity(7);
        z_rec.push(r_in[0]);
        for &tw in extra_tmp {
            if z_rec.len() < 7 { z_rec.push(tw); }
        }
        let mut flipped_en: Vec<u16> = Vec::with_capacity(en.len());
        for &ew in en {
            if z_rec.len() < 7 {
                b.cx(g_flag, ew);
                flipped_en.push(ew);
                z_rec.push(ew);
            }
        }
        if let Some(msh) = max_sh_opt {
            if USE_HALFPP_S4REV { solve_single_t_odd_halfpp(b, &[g_flag], acc, &r_in[1..], msh, 7, &z_rec, all_wires); }
            else { solve_single_t_odd(b, &[g_flag], acc, &r_in[1..], is_top1, true, 7, &z_rec, all_wires); }
        } else {
            solve_single_t_odd(b, &[g_flag], acc, &r_in[1..], is_top1, true, 7, &z_rec, all_wires);
        }
        for &ew in &flipped_en { b.cx(g_flag, ew); }
        b.cx(g_flag, r_in[0]);

        b.mcx_dirty(&cc_0, g_flag, &p_f0);
    }
}

pub fn emit_mul_620_n131(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_mul_620_impl(r, y_in, clean, pass, bit0, false, false)
}

pub fn emit_mul_620_poison(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_mul_620_impl(r, y_in, clean, pass, bit0, true, false)
}

fn emit_mul_620_impl(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    omit_m1_phase_mutant: bool,
    omit_m4_phase_mutant: bool,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    let n = r.len();
    assert_eq!(n, 131);
    assert_eq!(y_in.len(), 256);
    assert_eq!(clean.len(), 127);
    assert_eq!(pass.len(), 106);
    let width = 620usize;
    {
        let mut lanes: Vec<u16> = Vec::with_capacity(width);
        lanes.extend_from_slice(r);
        lanes.extend_from_slice(y_in);
        lanes.extend_from_slice(clean);
        lanes.extend_from_slice(pass);
        lanes.sort_unstable();
        assert!(lanes.iter().copied().eq(0..width as u16), "emit_mul_620 requires bijection on 0..620");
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

    // ---- STAGE 1B: `M1_620_Hi` (`r >= 2^{125}`, 17-band `S7b^dagger` + `Hmr(k)`) ----
    let m1_rec = emit_m1_620_hi(&mut b, r, y_in, clean, d0_ctrl, &mut alloc_bit, &all_wires);
    mark_stage("S1B_M1_Hi", &mut b.rows, &mut prev_len);

    // ---- STAGES 1A + 2 + 3: `A-Lo` (`r < 2^{125}`, `n_lo = 125`, 1-control `ymask`) ----
    emit_mul_620_alo(&mut b, r, y_in, clean, pass, &mut alloc_bit, false, false, false, &prime, &all_wires);
    mark_stage("S1A_S2_S3_ALo", &mut b.rows, &mut prev_len);

    // ---- STAGE 4: Unified Repayment on `A-Hi U B` (`r >= 2^{125}`) ----
    let l_lo: Vec<u16> = r.to_vec();
    let mut y_div: Vec<u16> = y_in.to_vec();
    let mut r_lo: Vec<u16> = clean.to_vec();
    let div_start = b.rows.len();
    let [r_top, sign, l_top, hi] = divide_reduced_620_r256(&mut b, &l_lo, &mut y_div, &mut r_lo);
    let div_end = b.rows.len();
    let y_orig_248 = y_div;
    assert_eq!(y_orig_248.len(), 248);
    assert_eq!(r_lo.len(), n);
    // hi = [r[125..131] != 0]:
    {
        let p_hi = disjoint_pool(&all_wires, &[&l_lo[125..131], &[hi]]);
        b.x(hi);
        b.zero_test(&[], &l_lo[125..131], hi, &p_hi);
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
        }).expect("MUL_620 Walk1");
    }
    let walk1_end = b.rows.len();
    mark_stage("S4_Walk1_Fwd", &mut b.rows, &mut prev_len);

    let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect();
    let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect();
    let y_clean_117: &[u16] = &y_orig_248[131..248];
    let g_band = l_top;
    let mut m4_repay: Vec<M4RepayEntry> = Vec::new();

    // Helper: g-trick on `m_fin in 1..=6` using `g_band_w` (must be 0 on entry/exit!) and `r_reg[0]` (`0` on entry/exit!):
    let run_g_trick_m = |b: &mut Builder, m_fin: usize, g_w: u16, is_undo: bool| {
        let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_m4_band_pred(b, hi, &r_reg, pred_m, g_w, &all_wires);
        if m_fin == 1 {
            b.cx(g_w, l_lo[0]);
        } else {
            let y_ex_g = y_orig_248[124 + m_fin];
            let p_g = disjoint_pool(&all_wires, &[&l_lo[1..m_fin], &[g_w, r_reg[0], l_lo[0], y_ex_g]]);
            b.zero_test(&[g_w], &l_lo[1..m_fin], r_reg[0], &p_g);
            if !is_undo {
                b.cx(r_reg[0], l_lo[0]);
                b.x(r_reg[0]);
                mcswap(b, &[g_w, r_reg[0]], l_lo[0], y_ex_g, &all_wires);
                b.x(r_reg[0]);
            } else {
                b.x(r_reg[0]);
                mcswap(b, &[g_w, r_reg[0]], l_lo[0], y_ex_g, &all_wires);
                b.x(r_reg[0]);
                b.cx(r_reg[0], l_lo[0]);
            }
            b.zero_test(&[g_w], &l_lo[1..m_fin], r_reg[0], &p_g);
        }
        toggle_m4_band_pred(b, hi, &r_reg, pred_m, g_w, &all_wires);
    };

    // Free `l_lo[0]` on ALL `B1..B6a` ONCE before `S4_Fwd`!
    for m_fin in 1..=6usize {
        run_g_trick_m(&mut b, m_fin, g_band, false);
    }

    // ---- S4_Fwd: B1 -> B2 -> B3a -> B4a -> B5a ----
    for m_fin in 1..=5usize {
        let k_fin = n + 1 - m_fin; // 131..=127
        let mut y_save: Vec<u16> = Vec::with_capacity(k_fin - 8);
        y_save.extend_from_slice(y_clean_117);
        y_save.push(hi);
        y_save.extend_from_slice(&y_orig_248[125 + m_fin..131]);
        assert_eq!(y_save.len(), k_fin - 8);

        // (a) t == 0 (ODD r'): flip `r_reg[m_fin]` (`1 -> 0`) on `m_fin in 1..=4` -> `16` bands instead of `31`!
        let use_top1_wire = m_fin <= 4;
        let top_bits_t0 = if use_top1_wire { 4 - m_fin } else { 0 };
        let top_start_t0 = k_fin - 1 - top_bits_t0;
        for tv in 0..(1usize << top_bits_t0) {
            let pred = S3bBandPred { m_fin, t_mode: 0, top_bits: top_bits_t0, top_val: tv };
            toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi); // hi: 1 -> 0 (WILL HOLD u_pos[124], NOT restored!)
            b.cx(g_band, r_rev_hi[0]);
            if use_top1_wire { b.cx(g_band, r_reg[m_fin]); }
            for j in 0..top_bits_t0 {
                if (tv >> j) & 1 != 0 { b.cx(g_band, r_rev_hi[top_start_t0 + j]); }
            }
            let mut aux5: Vec<u16> = Vec::with_capacity(5);
            for j in 1..m_fin { aux5.push(r_reg[j]); }
            aux5.push(r_rev_hi[0]);
            if use_top1_wire { aux5.push(r_reg[m_fin]); }
            for j in 0..top_bits_t0 { aux5.push(r_rev_hi[top_start_t0 + j]); }
            assert_eq!(aux5.len(), 5);

            let mut rem: Vec<u16> = Vec::with_capacity(k_fin);
            rem.push(r_reg[0]); // rem[0] -> 0 after swap
            rem.push(l_lo[0]);  // rem[1] -> sign_W1 (KEPT!)
            rem.extend_from_slice(&aux5); // rem[2..7] -> u_pos[2..7] (erased!)
            rem.extend_from_slice(&y_save); // rem[7..k_fin-1] -> u_pos[7..k_fin-1] (KEPT!)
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
            for idx in 0..5usize {
                let mb = alloc_bit();
                b.cswap(g_band, r_reg[0], aux5[idx]);
                b.hmr(r_reg[0], mb);
                m4_repay.push(M4RepayEntry { pred, u_idx: 2 + idx, m_bit: mb });
            }
            for j in 0..top_bits_t0 {
                if (tv >> j) & 1 != 0 { b.cx(g_band, r_rev_hi[top_start_t0 + j]); }
            }
            if use_top1_wire { b.cx(g_band, r_reg[m_fin]); }
            b.cx(g_band, r_rev_hi[0]);
            toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        }

        // (b) t == 1 (`2 || r'`): flip `r_reg[m_fin]` (`1 -> 0`) on `m_fin in 1..=2` -> 1 band for ALL `m_fin`, `consume_1lsb` ONLY on `m_fin == 1`!
        {
            let w_h = k_fin - 1;
            let use_top1_t1 = m_fin <= 2;
            let consume_1lsb_t1 = m_fin == 1;
            let top_start_t1 = k_fin - 1;
            let pred = S3bBandPred { m_fin, t_mode: 1, top_bits: 0, top_val: 0 };
            toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            b.cx(g_band, l_rev_hi[0]);
            b.cx(g_band, r_rev_hi[1]);
            if use_top1_t1 { b.cx(g_band, r_reg[m_fin]); }

            let mut aux_p: Vec<u16> = Vec::with_capacity(8);
            for j in 1..m_fin { aux_p.push(r_reg[j]); }
            aux_p.push(l_rev_hi[0]);
            aux_p.push(r_rev_hi[0]);
            aux_p.push(r_rev_hi[1]);
            if use_top1_t1 { aux_p.push(r_reg[m_fin]); }

            let mut rem: Vec<u16> = Vec::with_capacity(w_h);
            rem.push(r_reg[0]); // rem[0]
            rem.push(l_lo[0]);  // rem[1] -> sign_W1
            rem.extend_from_slice(&aux_p[0..4]); // rem[2..6] -> u_pos[3..7]
            rem.extend_from_slice(&y_save);      // rem[6..w_h-1] -> u_pos[7..k_fin-1]
            if consume_1lsb_t1 { rem.push(l_rev_hi[1]); } else { rem.push(aux_p[4]); }
            assert_eq!(rem.len(), w_h);

            let r_mid = &r_rev_hi[2..top_start_t1];
            let eff_tb = 1usize;
            let eff_tv = 1usize;
            let en = [g_band];
            if consume_1lsb_t1 {
                horner_consume_1lsb_const_r_odd(&mut b, &en, &rem, &l_rev_hi[2..k_fin - 1], r_mid, eff_tb, eff_tv, &all_wires);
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
            let m_u2 = alloc_bit();
            b.cswap(g_band, rem[0], l_rev_hi[2]);
            b.hmr(rem[0], m_u2);
            b.cswap(g_band, rem[0], l_rev_hi[2]);
            m4_repay.push(M4RepayEntry { pred, u_idx: 2, m_bit: m_u2 });
            gt_const_r_half_odd(&mut b, &en, &rem, r_mid, eff_tb, eff_tv, l_rev_hi[2], &all_wires);
            complement_minus1_const_r_odd(&mut b, &[g_band, l_rev_hi[2]], &rem, r_mid, eff_tb, eff_tv, &all_wires);
            b.cswap(g_band, sign, l_rev_hi[2]);
            for j in 0..(w_h - 1) { b.cswap(g_band, rem[j], l_rev_hi[1 + j]); }
            if !consume_1lsb_t1 {
                let m_u1 = alloc_bit();
                b.hmr(r_reg[0], m_u1);
                m4_repay.push(M4RepayEntry { pred, u_idx: 1, m_bit: m_u1 });
            }
            for idx in 0..4usize {
                let mb = alloc_bit();
                b.cswap(g_band, r_reg[0], aux_p[idx]);
                b.hmr(r_reg[0], mb);
                m4_repay.push(M4RepayEntry { pred, u_idx: 3 + idx, m_bit: mb });
            }
            if use_top1_t1 { b.cx(g_band, r_reg[m_fin]); }
            b.cx(g_band, r_rev_hi[1]);
            b.cx(g_band, l_rev_hi[0]);
            toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        }

        // (c) t >= 2 (`4 | r'`):
        if m_fin == 1 {
            // B1 t == 2:
            {
                let pred = S3bBandPred { m_fin: 1, t_mode: 2, top_bits: 0, top_val: 0 };
                toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
                b.cx(g_band, hi);
                b.cx(g_band, l_rev_hi[0]);
                b.cx(g_band, r_rev_hi[2]);
                let aux3 = [l_rev_hi[0], r_rev_hi[0], r_rev_hi[1]];
                let mut rem: Vec<u16> = Vec::with_capacity(129);
                rem.push(r_reg[0]); // u_pos[2]
                rem.push(l_lo[0]);  // sign_W1
                rem.extend_from_slice(&aux3); // u_pos[4..7]
                rem.extend_from_slice(&y_save); // u_pos[7..130]
                rem.push(r_rev_hi[2]); // 0 after swap
                assert_eq!(rem.len(), 129);
                let r_mid = &r_rev_hi[3..130];
                let en = [g_band];
                horner_t2_const_r_odd(&mut b, &en, &rem, &l_rev_hi[2..130], l_rev_hi[1], r_mid, 1, 1, &all_wires);
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                let m_u3 = alloc_bit();
                b.cswap(g_band, rem[0], l_rev_hi[3]);
                b.hmr(rem[0], m_u3);
                b.cswap(g_band, rem[0], l_rev_hi[3]);
                m4_repay.push(M4RepayEntry { pred, u_idx: 3, m_bit: m_u3 });
                gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, l_rev_hi[3], &all_wires);
                {
                    b.x(rem[128]);
                    for i in 0..127 { b.cx(r_mid[i], rem[i]); }
                    let p_eq = disjoint_pool(&all_wires, &[&rem, &[g_band, l_rev_hi[1], l_rev_hi[3]]]);
                    b.zero_test(&[g_band, l_rev_hi[1], rem[128], rem[127]], &rem[0..127], l_rev_hi[3], &p_eq);
                    for i in 0..127 { b.cx(r_mid[i], rem[i]); }
                    b.x(rem[128]);
                }
                complement_minus1_const_r_odd(&mut b, &[g_band, l_rev_hi[3]], &rem, r_mid, 1, 1, &all_wires);
                b.ccx(g_band, l_rev_hi[3], l_rev_hi[1]);
                b.cswap(g_band, sign, l_rev_hi[3]);
                for j in 0..128 { b.cswap(g_band, rem[j], l_rev_hi[2 + j]); }
                let m_u2 = alloc_bit();
                b.hmr(r_reg[0], m_u2);
                m4_repay.push(M4RepayEntry { pred, u_idx: 2, m_bit: m_u2 });
                for idx in 0..3usize {
                    let mb = alloc_bit();
                    b.cswap(g_band, r_reg[0], aux3[idx]);
                    b.hmr(r_reg[0], mb);
                    m4_repay.push(M4RepayEntry { pred, u_idx: 4 + idx, m_bit: mb });
                }
                b.cx(g_band, r_rev_hi[2]);
                b.cx(g_band, l_rev_hi[0]);
                toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            }
            // B1 t >= 3:
            {
                let pred = S3bBandPred { m_fin: 1, t_mode: 3, top_bits: 0, top_val: 0 };
                toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
                b.cx(g_band, hi);
                b.cx(g_band, l_rev_hi[0]);
                let aux2 = [l_rev_hi[0], r_rev_hi[0]];
                let mut rem: Vec<u16> = Vec::with_capacity(128);
                rem.push(r_reg[0]); // u_pos[3]
                rem.push(l_lo[0]);  // sign_W1
                rem.extend_from_slice(&aux2); // u_pos[5..7]
                rem.extend_from_slice(&y_save); // u_pos[7..130]
                rem.push(r_rev_hi[1]); // 0 after swap
                assert_eq!(rem.len(), 128);
                let m_8 = &r_rev_hi[3..130];
                let en = [g_band];
                horner_even_eighth_top1_ctrl(&mut b, &en, &rem, &l_rev_hi[3..130], l_rev_hi[1], l_rev_hi[2], m_8, &prime, &all_wires);
                complement_minus1_top1(&mut b, &[g_band, sign], &rem, m_8, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                b.ccx(g_band, sign, l_rev_hi[2]);
                let m_u4 = alloc_bit();
                b.cswap(g_band, rem[0], l_rev_hi[4]);
                b.hmr(rem[0], m_u4);
                b.cswap(g_band, rem[0], l_rev_hi[4]);
                m4_repay.push(M4RepayEntry { pred, u_idx: 4, m_bit: m_u4 });
                xor_2x_plus_u1_ge_r4_top1(&mut b, &en, &rem, l_rev_hi[2], m_8, l_rev_hi[4], &all_wires);
                complement_minus1_top1(&mut b, &[g_band, l_rev_hi[4]], &rem, m_8, &all_wires);
                b.ccx(g_band, l_rev_hi[4], l_rev_hi[1]);
                b.ccx(g_band, l_rev_hi[4], l_rev_hi[2]);
                b.cswap(g_band, sign, l_rev_hi[4]);
                for j in 0..127 { b.cswap(g_band, rem[j], l_rev_hi[3 + j]); }
                let m_u3 = alloc_bit();
                b.hmr(r_reg[0], m_u3);
                m4_repay.push(M4RepayEntry { pred, u_idx: 3, m_bit: m_u3 });
                for idx in 0..2usize {
                    let mb = alloc_bit();
                    b.cswap(g_band, r_reg[0], aux2[idx]);
                    b.hmr(r_reg[0], mb);
                    m4_repay.push(M4RepayEntry { pred, u_idx: 5 + idx, m_bit: mb });
                }
                b.cx(g_band, l_rev_hi[0]);
                toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            }
        } else {
            // B2..B5a t >= 2:
            let pred = S3bBandPred { m_fin, t_mode: 4, top_bits: 0, top_val: 0 };
            let w_q = k_fin - 2;
            toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
            b.cx(g_band, hi);
            b.cx(g_band, l_rev_hi[0]);
            let mut aux_q: Vec<u16> = Vec::with_capacity(8);
            for j in 1..m_fin { aux_q.push(r_reg[j]); }
            aux_q.push(l_rev_hi[0]);
            aux_q.push(r_rev_hi[0]);
            aux_q.push(r_rev_hi[1]);
            let mut rem: Vec<u16> = Vec::with_capacity(w_q);
            rem.push(r_reg[0]); // u_pos[2]
            rem.push(l_lo[0]);  // sign_W1
            rem.extend_from_slice(&aux_q[0..3]); // u_pos[4..7]
            rem.extend_from_slice(&y_save);      // u_pos[7..k_fin-1]
            rem.push(aux_q[3]); // 0 after swap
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
            for idx in 0..3usize {
                let mb = alloc_bit();
                b.cswap(g_band, r_reg[0], aux_q[idx]);
                b.hmr(r_reg[0], mb);
                m4_repay.push(M4RepayEntry { pred, u_idx: 4 + idx, m_bit: mb });
            }
            b.cx(g_band, l_rev_hi[0]);
            toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        }
    }
    mark_stage("S4_Fwd_B1_to_B5a", &mut b.rows, &mut prev_len);

    // ---- S4_Fwd: B6a (`m_fin == 6, k_fin == 126`, 1-LSB consume) ----
    {
        let pred = S3bBandPred { m_fin: 6, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        b.cx(g_band, hi); // hi: 1 -> 0 (KEPT as u_pos[124]!)
        let mut c_b6a: Vec<u16> = Vec::with_capacity(125);
        c_b6a.push(r_reg[0]); // 0 after swap
        c_b6a.push(l_lo[0]);  // sign_W1
        c_b6a.extend_from_slice(&r_reg[1..6]); // u_pos[2..7]
        c_b6a.extend_from_slice(y_clean_117);  // u_pos[7..124]
        c_b6a.push(hi);       // u_pos[124]
        assert_eq!(c_b6a.len(), 125);
        let en = [g_band];
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b6a, &l_rev_hi[1..125], l_rev_hi[0], &r_rev_hi[0..125], &prime, &all_wires);
        let mut acc = c_b6a.clone();
        acc.push(l_rev_hi[0]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..125], &all_wires);
        let m_u1 = alloc_bit();
        b.cswap(g_band, acc[0], l_rev_hi[1]);
        b.hmr(acc[0], m_u1);
        b.cswap(g_band, acc[0], l_rev_hi[1]);
        m4_repay.push(M4RepayEntry { pred, u_idx: 1, m_bit: m_u1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..125], &en, &[l_rev_hi[1]]]);
        b.ccx(g_band, acc[125], l_rev_hi[1]);
        b.x(acc[125]);
        b.ttk_gt(&[g_band, acc[125], acc[124]], &acc[0..124], &r_rev_hi[1..125], l_rev_hi[1], &pool);
        b.x(acc[125]);
        negate_mod_0clean_top1(&mut b, &[g_band, l_rev_hi[1]], &acc, &r_rev_hi[0..125], &all_wires);
        b.cswap(g_band, sign, l_rev_hi[1]);
        for j in 0..125 { b.cswap(g_band, c_b6a[j], l_rev_hi[j]); }
        for idx in 0..5usize {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], r_reg[1 + idx]);
            b.hmr(r_reg[0], mb);
            m4_repay.push(M4RepayEntry { pred, u_idx: 2 + idx, m_bit: mb });
        }
        toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
    }

    // ---- S4_Fwd: B8+ (`m_fin >= 8, k_fin <= 124`, parks sign_W1 in `y_clean_117[116]`) ----
    // (Wait: `u_pos` has `<= 123` bits; `y_clean_117[0..116]` holds `u_pos[7..123]`, `y_clean_117[116]` holds `sign_W1`!
    //  So `u_pos[0..7]` (`7` bits max -> `r_reg[0], r_reg[2..8]`) are erased!)
    {
        let pred = S3bBandPred { m_fin: 8, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        // acc (124): [r_reg[0] (u_pos[0]), r_reg[2..8] (6 wires: u_pos[1..7]), y_clean_117[0..116] (u_pos[7..123]), y_clean_117[116] (0 after swap!)]
        let mut acc: Vec<u16> = Vec::with_capacity(124);
        acc.push(r_reg[0]);
        acc.extend_from_slice(&r_reg[2..8]);
        acc.extend_from_slice(&y_clean_117[0..116]);
        acc.push(y_clean_117[116]);
        assert_eq!(acc.len(), 124);
        let mask_bit = r_reg[1];
        let en = [g_band];
        horner_masked_ge4_0clean_ctrl(&mut b, &en, &acc, mask_bit, &l_rev_hi[0..123], &r_rev_hi[0..124], &prime, &all_wires);
        negate_mod_0clean(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..124], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..124], &en, &[mask_bit]]);
        b.ccx(g_band, acc[123], mask_bit);
        b.x(acc[123]);
        b.ttk_gt(&[g_band, acc[123]], &acc[0..123], &r_rev_hi[1..124], mask_bit, &pool);
        b.x(acc[123]);
        negate_mod_0clean(&mut b, &[g_band, mask_bit], &acc, &r_rev_hi[0..124], &all_wires);
        b.cswap(g_band, sign, mask_bit); // sign = sign_W2, mask_bit (r_reg[1]) = sign_W1!
        let m2 = acc[123]; // y_clean_117[116] === 0 since W_2 < r'/2 < 2^123!
        for j in 0..123usize {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..124], &[g_band, m2]]);
            b.cx(g_band, m2);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..124], m2, &p_z);
            mcswap(&mut b, &[g_band, m2], acc[j], l_rev_hi[j], &all_wires);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..124], m2, &p_z);
            b.cx(g_band, m2);
        }
        // Park `sign_W1` from `r_reg[1]` -> `y_clean_117[116]` (`m2 == 0`!), leaving `r_reg[1] = 0`!
        b.cswap(g_band, r_reg[1], y_clean_117[116]);
        // Erase `r_reg[0]` (u_pos[0]) and `r_reg[2..8]` (u_pos[1..7]):
        let mb0 = alloc_bit();
        b.hmr(r_reg[0], mb0);
        m4_repay.push(M4RepayEntry { pred, u_idx: 0, m_bit: mb0 });
        for idx in 0..6usize {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], r_reg[2 + idx]);
            b.hmr(r_reg[0], mb);
            m4_repay.push(M4RepayEntry { pred, u_idx: 1 + idx, m_bit: mb });
        }
        toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
    }

    // ---- S4_Fwd: B7a (`m_fin == 7, k_fin == 125`, RUNS LAST -> moves sign_W1 -> `r_reg[0]` -> `l_top`!) ----
    {
        let pred = S3bBandPred { m_fin: 7, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        let mut c_b7a: Vec<u16> = Vec::with_capacity(124);
        c_b7a.push(r_reg[0]); // 0 after swap
        c_b7a.push(r_reg[1]); // sign_W1
        c_b7a.extend_from_slice(&r_reg[2..7]); // u_pos[2..7]
        c_b7a.extend_from_slice(y_clean_117);  // u_pos[7..124]
        assert_eq!(c_b7a.len(), 124);
        let en = [g_band];
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b7a, &l_rev_hi[1..124], l_rev_hi[0], &r_rev_hi[0..124], &prime, &all_wires);
        let mut acc = c_b7a.clone();
        acc.push(l_rev_hi[0]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..124], &all_wires);
        let m_u1 = alloc_bit();
        b.cswap(g_band, acc[0], l_rev_hi[1]);
        b.hmr(acc[0], m_u1);
        b.cswap(g_band, acc[0], l_rev_hi[1]);
        m4_repay.push(M4RepayEntry { pred, u_idx: 1, m_bit: m_u1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..124], &en, &[l_rev_hi[1]]]);
        b.ccx(g_band, acc[124], l_rev_hi[1]);
        b.x(acc[124]);
        b.ttk_gt(&[g_band, acc[124], acc[123]], &acc[0..123], &r_rev_hi[1..124], l_rev_hi[1], &pool);
        b.x(acc[124]);
        negate_mod_0clean_top1(&mut b, &[g_band, l_rev_hi[1]], &acc, &r_rev_hi[0..124], &all_wires);
        b.cswap(g_band, sign, l_rev_hi[1]);
        for j in 0..124 { b.cswap(g_band, c_b7a[j], l_rev_hi[j]); }
        for idx in 0..5usize {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], r_reg[2 + idx]);
            b.hmr(r_reg[0], mb);
            m4_repay.push(M4RepayEntry { pred, u_idx: 2 + idx, m_bit: mb });
        }
        // Move `sign_W1` from `r_reg[1]` -> `r_reg[0]` (`0`!), restoring `r_reg[1..7] == 0^6`, then untoggle `g_band`!
        b.cswap(g_band, r_reg[0], r_reg[1]);
        toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g_band, &all_wires);
        // Now `l_top === 0` on ALL inputs and `r_reg[0] == sign_W1` ONLY on B7a (0 on all other inputs)!
        b.swap(r_reg[0], l_top);
    }

    // Move B8+'s `sign_W1` (`y_clean_117[116]`) -> `l_top` (controlled on `hi == 1 && r_reg[1..8] == 0^7`)!
    {
        let p_b8 = disjoint_pool(&all_wires, &[&r_reg[1..8], &[hi, r_reg[0]]]);
        b.zero_test(&[hi], &r_reg[1..8], r_reg[0], &p_b8);
        b.cswap(r_reg[0], y_clean_117[116], l_top);
        b.zero_test(&[hi], &r_reg[1..8], r_reg[0], &p_b8);
    }
    // Move B1..B6a's `sign_W1` (`l_lo[0]`) -> `l_top` (controlled on `r_reg[1..7] != 0`) and undo `g`-trick!
    {
        let p_16 = disjoint_pool(&all_wires, &[&r_reg[1..7], &[r_reg[0]]]);
        b.x(r_reg[0]);
        b.zero_test(&[], &r_reg[1..7], r_reg[0], &p_16);
        b.cswap(r_reg[0], l_lo[0], l_top);
        b.zero_test(&[], &r_reg[1..7], r_reg[0], &p_16);
        b.x(r_reg[0]);
        // Undo `g`-trick on `B1..B6a` using `r_reg[0]` (Wait: `run_g_trick_m` uses `g_w` AND `r_reg[0]`!
        // Here `l_top` holds `sign_W1`, so undo `g`-trick directly on `m_fin = 1..=6` using `sign`? NO: `sign` holds `sign_W2`!
        // Use `r_reg[0]` as `g_w` and a dirty-free `zero_test`? Wait: `m_fin = 2..=6` needs `g == 1` (`l_lo[1..m_fin] == 0`)!
        // Look: on `m_fin in 2..=6`, `r_reg[1..m_fin]` are ALL ZERO (`>= 1` clean zero wire!)!
        // So `r_reg[0]` holds `g_w`, and `r_reg[1]` holds `g == 1` (`zero_test(&[r_reg[0]], &l_lo[1..m_fin], r_reg[1])`)!!)
        for m_fin in (1..=6usize).rev() {
            let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
            toggle_m4_band_pred(&mut b, hi, &r_reg, pred_m, r_reg[0], &all_wires);
            if m_fin == 1 {
                b.cx(r_reg[0], l_lo[0]);
            } else {
                let y_ex_g = y_orig_248[124 + m_fin];
                let p_g = disjoint_pool(&all_wires, &[&l_lo[1..m_fin], &[r_reg[0], r_reg[1], l_lo[0], y_ex_g]]);
                b.zero_test(&[r_reg[0]], &l_lo[1..m_fin], r_reg[1], &p_g);
                b.x(r_reg[1]);
                mcswap(&mut b, &[r_reg[0], r_reg[1]], l_lo[0], y_ex_g, &all_wires);
                b.x(r_reg[1]);
                b.ccx(r_reg[0], r_reg[1], l_lo[0]);
                b.zero_test(&[r_reg[0]], &l_lo[1..m_fin], r_reg[1], &p_g);
            }
            toggle_m4_band_pred(&mut b, hi, &r_reg, pred_m, r_reg[0], &all_wires);
        }
    }
    mark_stage("S4_Fwd_B6a_B7a_B8", &mut b.rows, &mut prev_len);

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
        }).expect("MUL_620 Walk2");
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

    // Repay ALL `M1_620_Hi` phases (`m1_rec`) using clean `g_z = r_reg[n]` (`=== 0` on ALL inputs right here!) and `k_n = r_reg[0..n]`:
    if !omit_m1_phase_mutant {
        let g_z = r_reg[n];
        let k_n = &r_reg[0..n];
        // 1. m_k_lo[0..125] for each t_eff in 0..=4:
        for t_eff in 0..=4usize {
            let t_zeros = t_eff.min(4);
            for z in 0..t_zeros { b.x(l_lo[z]); }
            let mut pred = Vec::with_capacity(6);
            for z in 0..t_zeros { pred.push(l_lo[z]); }
            if t_eff < 4 { pred.push(l_lo[t_eff]); }
            let pool = disjoint_pool(&all_wires, &[&pred, &l_lo[125..131], &[g_z]]);
            b.mcx_dirty(&pred, g_z, &pool);
            b.zero_test(&pred, &l_lo[125..131], g_z, &pool);
            for j in 0..125usize {
                b.cz_via_dirty(g_z, k_n[j + t_eff], m1_rec.m_k_lo[j], d0_ctrl);
            }
            b.zero_test(&pred, &l_lo[125..131], g_z, &pool);
            b.mcx_dirty(&pred, g_z, &pool);
            for z in 0..t_zeros { b.x(l_lo[z]); }
        }
        // 2. hi_bits (grouped by M1BandSpec620):
        let mut idx = 0usize;
        while idx < m1_rec.hi_bits.len() {
            let spec = m1_rec.hi_bits[idx].0;
            toggle_m1_band_620(&mut b, &l_lo, spec, g_z, &all_wires);
            while idx < m1_rec.hi_bits.len() && m1_rec.hi_bits[idx].0 == spec {
                let (_, k_idx, mb) = m1_rec.hi_bits[idx];
                b.cz_via_dirty(g_z, k_n[k_idx], mb, d0_ctrl);
                idx += 1;
            }
            toggle_m1_band_620(&mut b, &l_lo, spec, g_z, &all_wires);
        }
    }

    // Reverse `S5.1` and `Walk #2`:
    let rev_s51: Vec<Row> = b.rows[s51_start..s51_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_s51);
    let rev_w2: Vec<Row> = b.rows[walk2_start..walk2_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_w2);
    mark_stage("S4_Walk2_Z_Rev", &mut b.rows, &mut prev_len);

    // ---- STAGE 4 REV (`S4_Rev`: B8+ -> Group A -> Group C(B2) -> Group D(B1) -> Group B(B3a4a)) ----
    // Move A-Lo's `sign_W1` (`hi == 0 && r_reg[1..7] == 0^6`) from `sign` -> `l_top` (`0` on A-Lo!),
    // deferring `b.swap(sign, l_top)` to the very end of `S4_Rev` so `sign === 0` globally on solved bands!
    {
        let z_alo = [hi, r_reg[1], r_reg[2], r_reg[3], r_reg[4], r_reg[5], r_reg[6]];
        let p_alo = disjoint_pool(&all_wires, &[&z_alo, &[r_reg[0], sign, l_top]]);
        b.zero_test(&[], &z_alo, r_reg[0], &p_alo);
        b.cswap(r_reg[0], sign, l_top);
        b.zero_test(&[], &z_alo, r_reg[0], &p_alo);
    }
    // Helper: repay recorded `m4_repay` entries for `m_fin` using `g_rep` (`=== 0` on entry/exit!):
    let repay_m_fin = |b: &mut Builder, m_fin: usize, g_rep: u16| {
        if omit_m4_phase_mutant { return; }
        let entries: Vec<&M4RepayEntry> = m4_repay.iter().filter(|e| e.pred.m_fin == m_fin).collect();
        let mut i = 0usize;
        while i < entries.len() {
            let pred = entries[i].pred;
            if m_fin == 8 {
                let e = entries[i];
                let hi_end = 130 - e.u_idx;
                for z in 1..8 { b.x(r_reg[z]); }
                let mut c_b8 = Vec::with_capacity(8);
                c_b8.push(hi);
                for z in 1..8 { c_b8.push(r_reg[z]); }
                let p_z = disjoint_pool(&all_wires, &[&c_b8, &r_reg[8..=hi_end], &[g_rep, l_rev_hi[e.u_idx], d0_ctrl]]);
                b.mcx_dirty(&c_b8, g_rep, &p_z);
                b.zero_test(&c_b8, &r_reg[8..=hi_end], g_rep, &p_z);
                b.cz_via_dirty(g_rep, l_rev_hi[e.u_idx], e.m_bit, d0_ctrl);
                b.zero_test(&c_b8, &r_reg[8..=hi_end], g_rep, &p_z);
                b.mcx_dirty(&c_b8, g_rep, &p_z);
                for z in 1..8 { b.x(r_reg[z]); }
                i += 1;
            } else {
                toggle_m4_band_pred(b, hi, &r_reg, pred, g_rep, &all_wires);
                while i < entries.len() && entries[i].pred == pred {
                    let e = entries[i];
                    b.cz_via_dirty(g_rep, l_rev_hi[e.u_idx], e.m_bit, d0_ctrl);
                    i += 1;
                }
                toggle_m4_band_pred(b, hi, &r_reg, pred, g_rep, &all_wires);
            }
        }
    };

    // 1. S4_Rev B8+ (`m_fin >= 8, k_fin <= 124`):
    //    - `B8-Big t >= 3` (`r' >= 128 && r_124[0..3] == 000`): tiny 15-step 4-bit pingpong!
    //    - `B8-Small` (`3 <= r' < 128 && r_odd >= 3`): tiny 10-bit solver!
    //    - `B8-Big t in {0, 1, 2}` (`r' >= 128 && r_124[0..3] != 000`): preps & aligns into `Group A (B5a+B6a+B7a+B8-Big)` (`k_tmp = 3`)!
    {
        let g8 = r_reg[0];
        let pred = S3bBandPred { m_fin: 8, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g8, &all_wires);
        let mut acc: Vec<u16> = Vec::with_capacity(124);
        acc.extend_from_slice(&r_reg[2..8]);
        acc.push(y_clean_117[116]);
        acc.extend_from_slice(&y_clean_117[0..116]);
        acc.push(r_reg[1]);
        assert_eq!(acc.len(), 124);
        let r_124 = &r_rev_hi[0..124];
        let m2 = acc[123];
        for j in 0..123usize {
            let p_z = disjoint_pool(&all_wires, &[&r_124[j + 1..124], &[g8, m2]]);
            b.cx(g8, m2);
            b.zero_test(&[g8], &r_124[j + 1..124], m2, &p_z);
            mcswap(&mut b, &[g8, m2], acc[j], l_rev_hi[j], &all_wires);
            b.zero_test(&[g8], &r_124[j + 1..124], m2, &p_z);
            b.cx(g8, m2);
        }
        negate_mod_0clean(&mut b, &[g8, sign], &acc, r_124, &all_wires);
        {
            let pool = disjoint_pool(&all_wires, &[&acc, &r_124[1..124], &[g8, sign]]);
            b.ccx(g8, acc[123], sign);
            b.x(acc[123]);
            b.ttk_gt(&[g8, acc[123]], &acc[0..123], &r_124[1..124], sign, &pool);
            b.x(acc[123]);
        }
        negate_mod_0clean(&mut b, &[g8, l_top], &acc, r_124, &all_wires);
        {
            let p_m = disjoint_pool(&all_wires, &[&acc[0..7]]);
            b.ttk_ctrl_add(&[], &acc[0..3], &acc[4..7], None, &p_m);
            b.ttk_ctrl_add(&[], &acc[0..2], &acc[5..7], None, &p_m);
            let pool = disjoint_pool(&all_wires, &[&acc[0..7], &r_124[0..7], &l_rev_hi[0..7], &[g8]]);
            for b_idx in 0..7usize {
                for z in 0..=b_idx { b.x(r_124[z]); }
                let mut cc = Vec::with_capacity(b_idx + 3);
                cc.push(g8);
                for z in 0..=b_idx { cc.push(r_124[z]); }
                cc.push(acc[b_idx]);
                b.mcx_dirty(&cc, l_rev_hi[b_idx], &pool);
                for z in 0..=b_idx { b.x(r_124[z]); }
            }
            b.ttk_ctrl_sub(&[], &acc[0..2], &acc[5..7], None, &p_m);
            b.ttk_ctrl_sub(&[], &acc[0..3], &acc[4..7], None, &p_m);
        }
        b.reverse(|b| horner_masked_ge4_0clean_ctrl(b, &[g8], &acc, sign, &l_rev_hi[0..123], r_124, &prime, &all_wires));

        // Case 2 (B8-Small): `3 <= r' < 128` && `r_odd >= 3`:
        {
            let p_sm = disjoint_pool(&all_wires, &[r_124, &[g8, sign]]);
            b.zero_test(&[g8], &r_124[7..124], sign, &p_sm);
            for t_p in 0..7usize {
                for z in 0..t_p { b.x(r_124[z]); }
                let mut pos_c = Vec::with_capacity(t_p + 2);
                pos_c.push(g8);
                for z in 0..=t_p { pos_c.push(r_124[z]); }
                b.zero_test(&pos_c, &r_124[t_p + 1..124], sign, &p_sm);
                for z in 0..t_p { b.x(r_124[z]); }
            }
            let en_sm = [g8, sign];
            let acc_10 = &acc[0..10];
            let r_10 = &r_124[0..10];
            let r_7 = &r_124[0..7];
            let z_sm = &acc[10..16];
            for s_t in 0..5usize {
                for z in 0..=s_t { b.x(r_10[z]); }
                let mut cc = Vec::with_capacity(s_t + 3);
                cc.push(g8);
                cc.push(sign);
                for z in 0..=s_t { cc.push(r_10[z]); }
                b.reverse(|b| double_mod_even_iron_safe(b, &cc, &acc_10[s_t + 1..], &r_10[s_t + 1..], None, acc_10[s_t], &all_wires));
                for z in 0..=s_t { b.x(r_10[z]); }
            }
            let add_unit_sm = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_add: bool| {
                for t in 0..6usize {
                    let lim = 1usize << (6 - t);
                    if s_cur >= lim { continue; }
                    for z in 0..t { b.x(r_10[z]); }
                    let mut cc = Vec::with_capacity(t + 3);
                    cc.push(g8);
                    cc.push(sign);
                    for z in 0..=t { cc.push(r_10[z]); }
                    if is_add {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_10[t..], None, false, &all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_10[t..], None, true, &all_wires);
                    } else {
                        b.reverse(|b| {
                            b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_10[t..], None, false, &all_wires));
                            super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_10[t..], None, true, &all_wires);
                        });
                    }
                    for z in 0..t { b.x(r_10[z]); }
                }
            };
            let pool_zsm = disjoint_pool(&all_wires, &[acc_10, r_10, z_sm, &en_sm]);
            for s in 1..=63usize {
                let odd_s = (s & 1) == 1;
                let mut va = VirtualAcc::new(acc_10);
                if odd_s {
                    add_unit_sm(&mut b, &va.cur, s, true);
                    for j in (0..256usize).rev() {
                        va.dbl(&mut b, &en_sm, r_10, None, &all_wires);
                        if matches!(j, 32 | 10 | 4 | 0) { add_unit_sm(&mut b, &va.cur, s, false); }
                        else if j == 6 { add_unit_sm(&mut b, &va.cur, s, true); }
                    }
                } else {
                    for j in 0..256usize {
                        if matches!(j, 0 | 4 | 10 | 32) { add_unit_sm(&mut b, &va.cur, s, false); }
                        else if j == 6 { add_unit_sm(&mut b, &va.cur, s, true); }
                        va.hlv(&mut b, &en_sm, r_10, None, &all_wires);
                    }
                    add_unit_sm(&mut b, &va.cur, s, true);
                }
                va.finish(&mut b, &en_sm, &all_wires);

                let bl = (usize::BITS - s.leading_zeros()) as usize;
                for t in 0..6usize {
                    let n_unk = 6 - t;
                    if s > (1usize << n_unk) - 1 || t + bl >= 7 { continue; }
                    for z in 0..t { b.x(r_10[z]); }
                    let mut cc = Vec::with_capacity(t + 3);
                    cc.push(g8);
                    cc.push(sign);
                    for z in 0..=t { cc.push(r_10[z]); }
                    let mut acc_and_rhi: Vec<u16> = Vec::with_capacity(10 + 7 - (t + bl));
                    acc_and_rhi.extend_from_slice(acc_10);
                    acc_and_rhi.extend_from_slice(&r_7[t + bl..7]);
                    for bit in 0..n_unk {
                        if (s >> bit) & 1 != 0 {
                            b.zero_test(&cc, acc_10, z_sm[t + bit], &pool_zsm);
                            b.zero_test(&cc, &acc_and_rhi, z_sm[t + bit], &pool_zsm);
                        }
                    }
                    for z in 0..t { b.x(r_10[z]); }
                }
            }
            let mut va_z = VirtualAcc::new(acc_10);
            let apply_bit_sm = |b: &mut Builder, cur_a: &[u16], b_idx: usize, is_add: bool| {
                for t in 0..(6 - b_idx) {
                    for z in 0..t { b.x(r_10[z]); }
                    let zb = z_sm[t + b_idx];
                    b.x(zb);
                    let mut cc = Vec::with_capacity(t + 4);
                    cc.push(g8);
                    cc.push(sign);
                    for z in 0..=t { cc.push(r_10[z]); }
                    cc.push(zb);
                    if is_add {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_10[t..], None, false, &all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_10[t..], None, true, &all_wires);
                    } else {
                        b.reverse(|b| {
                            b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_10[t..], None, false, &all_wires));
                            super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_10[t..], None, true, &all_wires);
                        });
                    }
                    b.x(zb);
                    for z in 0..t { b.x(r_10[z]); }
                }
            };
            for j in 0..(256 + 6) {
                if j < 6 { apply_bit_sm(&mut b, &va_z.cur, j, true); }
                if j >= 4 && j < 4 + 6 { apply_bit_sm(&mut b, &va_z.cur, j - 4, true); }
                if j >= 6 && j < 6 + 6 { apply_bit_sm(&mut b, &va_z.cur, j - 6, false); }
                if j >= 10 && j < 10 + 6 { apply_bit_sm(&mut b, &va_z.cur, j - 10, true); }
                if j >= 32 && j < 32 + 6 { apply_bit_sm(&mut b, &va_z.cur, j - 32, true); }
                if j >= 256 { apply_bit_sm(&mut b, &va_z.cur, j - 256, false); }
                if j < 256 + 5 { va_z.hlv(&mut b, &en_sm, r_10, None, &all_wires); }
            }
            for _ in 0..5 { va_z.dbl(&mut b, &en_sm, r_10, None, &all_wires); }
            va_z.finish(&mut b, &en_sm, &all_wires);
            let f_mv = acc_10[0];
            let f_hi = acc_10[1];
            for j in 0..6usize {
                let p_f = disjoint_pool(&all_wires, &[r_7, &[g8, sign, f_mv, f_hi, z_sm[j], l_rev_hi[j]]]);
                b.ccx(g8, sign, f_hi);
                b.zero_test(&[g8, sign], &r_7[j + 1..7], f_hi, &p_f);
                b.mcx_dirty(&[g8, sign, f_hi], f_mv, &p_f);
                b.zero_test(&[g8, sign, f_hi], &r_7[0..=j], f_mv, &p_f);
                mcswap(&mut b, &[g8, sign, f_mv], z_sm[j], l_rev_hi[j], &all_wires);
                b.zero_test(&[g8, sign, f_hi], &r_7[0..=j], f_mv, &p_f);
                b.mcx_dirty(&[g8, sign, f_hi], f_mv, &p_f);
                b.zero_test(&[g8, sign], &r_7[j + 1..7], f_hi, &p_f);
                b.ccx(g8, sign, f_hi);
            }
            for t_p in 0..7usize {
                for z in 0..t_p { b.x(r_124[z]); }
                let mut pos_c = Vec::with_capacity(t_p + 2);
                pos_c.push(g8);
                for z in 0..=t_p { pos_c.push(r_124[z]); }
                b.zero_test(&pos_c, &r_124[t_p + 1..124], sign, &p_sm);
                for z in 0..t_p { b.x(r_124[z]); }
            }
            b.zero_test(&[g8], &r_124[7..124], sign, &p_sm);
        }

        // Case 1 (ALL B8-Big `r' >= 128`, BOTH `t in 0..=2` AND `t >= 3`!):
        // Align into `[l_rev_hi[0..7], y_clean_117[0..117]]` so `Group A` (`solve_t3_merged` + `solve_t012_shared_127`) solves ALL of it!
        {
            let p_big = disjoint_pool(&all_wires, &[&r_124[7..124], &[g8, sign]]);
            b.cx(g8, sign);
            b.zero_test(&[g8], &r_124[7..124], sign, &p_big);
            for s_t in 0..7usize {
                for z in 0..=s_t { b.x(r_124[z]); }
                let mut cc = Vec::with_capacity(s_t + 3);
                cc.push(g8);
                cc.push(sign);
                for z in 0..=s_t { cc.push(r_124[z]); }
                b.reverse(|b| double_mod_even_iron_safe(b, &cc, &acc[s_t + 1..], &r_124[s_t + 1..], None, acc[s_t], &all_wires));
                for z in 0..=s_t { b.x(r_124[z]); }
            }
            // Flip `l_rev_hi[0]` (`1 -> 0`) on `t in {1, 2}` (`!r_124[0] && (r_124[1] || r_124[2])`), matching `prep_t012`:
            for t in 1..=2usize {
                for z in 0..t { b.x(r_124[z]); }
                let mut cc = Vec::with_capacity(t + 3);
                cc.push(g8);
                cc.push(sign);
                for z in 0..=t { cc.push(r_124[z]); }
                let p_l0 = disjoint_pool(&all_wires, &[&cc, &[l_rev_hi[0]]]);
                b.mcx_dirty(&cc, l_rev_hi[0], &p_l0);
                for z in 0..t { b.x(r_124[z]); }
            }
            // Swap `acc[j] <-> l_rev_hi[j]` iff `j >= v_2(r')` (`r_124[0..=j] != 0^{j+1}`), i.e., for ALL `t in 0..=6` swap `j in t..7`!
            for t in 0..7usize {
                for z in 0..t { b.x(r_124[z]); }
                let mut cc = Vec::with_capacity(t + 3);
                cc.push(g8);
                cc.push(sign);
                for z in 0..=t { cc.push(r_124[z]); }
                for j in t..7usize {
                    mcswap(&mut b, &cc, acc[j], l_rev_hi[j], &all_wires);
                }
                for z in 0..t { b.x(r_124[z]); }
            }
            mcswap(&mut b, &[g8, sign], r_reg[1], y_clean_117[116], &all_wires);
            b.zero_test(&[g8], &r_124[7..124], sign, &p_big);
            b.cx(g8, sign);
        }
        toggle_m4_band_pred(&mut b, hi, &r_reg, pred, g8, &all_wires);
    }
    mark_stage("S4_Rev_B8", &mut b.rows, &mut prev_len);

    // 2. S4_Rev MERGED 4-GROUP SCHEDULE (`B5a+B6a+B7a+B8-Big`, `B3a+B4a`, `B2`, `B1`)!
    let run_prep_m = |b: &mut Builder, m_fin: usize, base_c: &[u16], park_top_in_sign: bool, solve_t3_here: bool| {
        let k_fin = n + 1 - m_fin;
        let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
        let use_r0_flag = m_fin >= 2;
        if use_r0_flag {
            toggle_m4_band_pred(b, hi, &r_reg, pred_m, r_reg[0], &all_wires);
        }
        let en: Vec<u16> = if use_r0_flag {
            vec![r_reg[0]]
        } else {
            vec![r_reg[1]]
        };
        let mut y_save: Vec<u16> = Vec::with_capacity(k_fin - 8);
        y_save.extend_from_slice(y_clean_117);
        if m_fin <= 6 { y_save.push(hi); }
        if m_fin <= 5 { y_save.extend_from_slice(&y_orig_248[125 + m_fin..131]); }
        assert_eq!(y_save.len(), k_fin - 8);
        for j in 0..(k_fin - 8) {
            mcswap(b, &en, l_rev_hi[7 + j], y_save[j], &all_wires);
        }
        let acc_top = if use_r0_flag { r_reg[1] } else { r_reg[0] };
        let mut acc: Vec<u16> = Vec::with_capacity(k_fin);
        acc.extend_from_slice(&l_rev_hi[0..7]);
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

        prep_t012_and_solve_t3_m1_to_7(b, &en, &acc, &l_rev_hi[7..k_fin - 1], r_m, base_c, solve_t3_here, &prime, &all_wires);

        if park_top_in_sign {
            b.cswap(r_reg[0], r_reg[1], sign);
        }
        if use_r0_flag {
            toggle_m4_band_pred(b, hi, &r_reg, pred_m, r_reg[0], &all_wires);
        }
    };

    // ---- GROUP D (`B1`, `m_fin = 1`, `k_fin = 131`) â€” 1-control globally-zero `sign`! ----
    {
        let m_fin = 1usize;
        let k_fin = n + 1 - m_fin; // 131
        b.cx(r_reg[1], l_lo[0]);
        run_prep_m(&mut b, m_fin, &[sign, l_lo[0]], false, true);
        // Park B2..B7a's `sign_W2` into `r_reg[0]` (`!r_reg[1]` -> 0<->0 no-op on B8+ and A-Lo!):
        b.x(r_reg[1]);
        b.cswap(r_reg[1], sign, r_reg[0]);
        b.x(r_reg[1]);

        let en = [r_reg[1]];
        let mut acc: Vec<u16> = Vec::with_capacity(k_fin);
        acc.extend_from_slice(&l_rev_hi[0..7]);
        acc.extend_from_slice(y_clean_117);
        acc.push(hi);
        acc.extend_from_slice(&y_orig_248[126..131]);
        acc.push(r_reg[0]);
        let m_lo = &r_rev_hi[0..k_fin - 1];
        solve_t012_shared_127_global0(&mut b, &en, &acc, m_lo, true, sign, &[l_lo[0]], Some(0), &all_wires);

        b.cx(r_reg[1], hi);
        b.x(r_reg[1]);
        b.cswap(r_reg[1], sign, r_reg[0]);
        b.x(r_reg[1]);
        b.cx(r_reg[1], l_lo[0]);
        repay_m_fin(&mut b, m_fin, r_reg[0]);
    }
    mark_stage("S4_Rev_B1", &mut b.rows, &mut prev_len);

    // ---- GROUP BC (`B2 + B3a`, `m_fin in {2, 3}`, `k_fin = 130`, MERGED `t >= 3` + `t = 0, 1, 2`!) ----
    {
        let run_g_23 = |b: &mut Builder, is_undo: bool| {
            for m_fin in [3usize, 2] {
                let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
                toggle_m4_band_pred(b, hi, &r_reg, pred_m, r_reg[0], &all_wires);
                let y_ex_g = y_orig_248[124 + m_fin];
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
                toggle_m4_band_pred(b, hi, &r_reg, pred_m, r_reg[0], &all_wires);
            }
        };
        run_g_23(&mut b, false);
        for m_fin in [3usize, 2] {
            run_prep_m(&mut b, m_fin, &[sign, l_lo[0]], true, false);
        }
        let toggle_g23 = |b: &mut Builder| {
            for m_fin in [2usize, 3] {
                let pred = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
                toggle_m4_band_pred(b, hi, &r_reg, pred, r_reg[0], &all_wires);
            }
        };
        toggle_g23(&mut b);
        let g23 = r_reg[0];
        b.cswap(g23, sign, r_reg[1]);
        // On B3a (`g23 && !r_reg[2]`): park `y_orig_248[127]` in `l_lo[0]` and rotate `[y[127..131], r_reg[1]]` left by 1!
        b.x(r_reg[2]);
        mcswap(&mut b, &[g23, r_reg[2]], y_orig_248[127], l_lo[0], &all_wires);
        mcswap(&mut b, &[g23, r_reg[2]], y_orig_248[127], y_orig_248[128], &all_wires);
        mcswap(&mut b, &[g23, r_reg[2]], y_orig_248[128], y_orig_248[129], &all_wires);
        mcswap(&mut b, &[g23, r_reg[2]], y_orig_248[129], y_orig_248[130], &all_wires);
        mcswap(&mut b, &[g23, r_reg[2]], y_orig_248[130], r_reg[1], &all_wires);
        b.x(r_reg[2]);

        // Park B4a..B7a's `sign_W2` into `r_reg[3]` (`!g23 && !r_reg[1]` -> 0<->0 no-op on B8+ and A-Lo!):
        let toggle_park_b47 = |b: &mut Builder| {
            b.x(g23); b.x(r_reg[1]);
            mcswap(b, &[g23, r_reg[1]], sign, r_reg[3], &all_wires);
            b.x(r_reg[1]); b.x(g23);
        };
        toggle_park_b47(&mut b);

        let mut acc_130: Vec<u16> = Vec::with_capacity(130);
        acc_130.extend_from_slice(&l_rev_hi[0..7]);
        acc_130.extend_from_slice(y_clean_117);
        acc_130.push(hi);
        acc_130.extend_from_slice(&y_orig_248[127..131]);
        acc_130.push(r_reg[1]);
        let r_eff_130 = &r_rev_hi[0..130]; // r_reg[131..=2]: r_reg[2]=1 on B2, r_reg[2]=0 & r_reg[3]=1 on B3a!
        solve_t3_merged(&mut b, &[g23], &acc_130, r_eff_130, &[sign], true, &all_wires);
        solve_t012_shared_127_global0(&mut b, &[g23], &acc_130, r_eff_130, false, sign, &[], Some(1), &all_wires);

        toggle_park_b47(&mut b);

        b.cx(g23, hi);
        b.x(r_reg[2]);
        mcswap(&mut b, &[g23, r_reg[2]], y_orig_248[127], l_lo[0], &all_wires);
        b.x(r_reg[2]);
        toggle_g23(&mut b);

        run_g_23(&mut b, true);
        for m_fin in [3usize, 2] {
            repay_m_fin(&mut b, m_fin, r_reg[0]);
        }
    }
    mark_stage("S4_Rev_B2_B3a", &mut b.rows, &mut prev_len);

    // ---- GROUP A+: `B4a + B5a + B6a + B7a + ALL B8-Big` (runs LAST -> `sign === 0` GLOBALLY on 100% of inputs!) ----
    {
        for m_fin in [7usize, 6, 5, 4] {
            run_prep_m(&mut b, m_fin, &[sign, r_reg[3]], true, false);
        }
        let toggle_g48 = |b: &mut Builder| {
            let r_124 = &r_rev_hi[0..124];
            for z in 1..8 { b.x(r_reg[z]); }
            let mut c_b8: Vec<u16> = Vec::with_capacity(8);
            c_b8.push(hi);
            for z in 1..8 { c_b8.push(r_reg[z]); }
            {
                let p_big = disjoint_pool(&all_wires, &[&c_b8, &r_124[7..124], &[r_reg[0]]]);
                b.mcx_dirty(&c_b8, r_reg[0], &p_big);
                b.zero_test(&c_b8, &r_124[7..124], r_reg[0], &p_big);
            }
            for z in 1..8 { b.x(r_reg[z]); }
            for m_fin in [4usize, 5, 6, 7] {
                let pred = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
                toggle_m4_band_pred(b, hi, &r_reg, pred, r_reg[0], &all_wires);
            }
        };
        toggle_g48(&mut b);
        let g48 = r_reg[0];
        b.cswap(g48, sign, r_reg[1]);
        b.ccx(g48, r_reg[4], r_reg[2]); // r_reg[2] = [B4a], freeing r_reg[4] (=0 on B5a..B8-Big)!
        b.x(r_reg[2]);
        mcswap(&mut b, &[g48, r_reg[2]], y_orig_248[129], r_reg[4], &all_wires);
        // B5a (`g48 && !r_reg[2] && r_reg[5]`): rotate `[y[129](0), y[130](a125), r_reg[1](a126)]` left by 1:
        mcswap(&mut b, &[g48, r_reg[2], r_reg[5]], y_orig_248[129], y_orig_248[130], &all_wires);
        mcswap(&mut b, &[g48, r_reg[2], r_reg[5]], y_orig_248[130], r_reg[1], &all_wires);
        // B6a..B8-Big (`g48 && !r_reg[2] && !r_reg[5]`): park `y[130]` in `r_reg[3]` (=0 on B6a..B8-Big!):
        b.x(r_reg[5]);
        mcswap(&mut b, &[g48, r_reg[2], r_reg[5]], y_orig_248[130], r_reg[3], &all_wires);
        // B6a (`g48 && !r_reg[2] && !r_reg[5] && r_reg[6]`): move `r_reg[1](a125)` -> `y[129](0)`:
        mcswap(&mut b, &[g48, r_reg[2], r_reg[5], r_reg[6]], y_orig_248[129], r_reg[1], &all_wires);
        // B7a & B8-Big (`g48 && !r_reg[2] && !r_reg[5] && !r_reg[6]`): flip `hi: 1 -> 0` and swap `hi <-> r_reg[1]`:
        b.x(r_reg[6]);
        {
            let p_hi = disjoint_pool(&all_wires, &[&[g48, r_reg[2], r_reg[5], r_reg[6], hi]]);
            b.mcx_dirty(&[g48, r_reg[2], r_reg[5], r_reg[6]], hi, &p_hi);
        }
        mcswap(&mut b, &[g48, r_reg[2], r_reg[5], r_reg[6]], hi, r_reg[1], &all_wires);
        b.x(r_reg[6]);
        b.x(r_reg[5]);
        b.x(r_reg[2]);

        let mut acc_128: Vec<u16> = Vec::with_capacity(128);
        acc_128.extend_from_slice(&l_rev_hi[0..7]);
        acc_128.extend_from_slice(y_clean_117);
        acc_128.push(hi);
        acc_128.push(y_orig_248[129]);
        acc_128.push(y_orig_248[130]);
        acc_128.push(r_reg[1]);
        let mut r_eff_128: Vec<u16> = Vec::with_capacity(128);
        r_eff_128.extend_from_slice(&r_rev_hi[0..127]);
        r_eff_128.push(r_reg[2]);
        solve_t3_merged(&mut b, &[g48], &acc_128, &r_eff_128, &[sign], true, &all_wires);
        solve_t012_shared_127_global0(&mut b, &[g48], &acc_128, &r_eff_128, false, sign, &[], None, &all_wires);

        b.cx(g48, hi);
        b.x(r_reg[2]);
        b.x(r_reg[5]);
        mcswap(&mut b, &[g48, r_reg[2], r_reg[5]], y_orig_248[130], r_reg[3], &all_wires);
        b.x(r_reg[5]);
        mcswap(&mut b, &[g48, r_reg[2]], y_orig_248[129], r_reg[4], &all_wires);
        b.x(r_reg[2]);
        b.ccx(g48, r_reg[4], r_reg[2]);
        toggle_g48(&mut b);

        for m_fin in [8usize, 7, 6, 5, 4] {
            repay_m_fin(&mut b, m_fin, r_reg[0]);
        }
    }
    mark_stage("S4_Rev_B4a_to_B8", &mut b.rows, &mut prev_len);

    // Restore `sign = sign_W1`, `l_top = 0` unconditionally across ALL 100% of inputs (A-Lo and B1..B8)!
    b.swap(sign, l_top);

    // ---- Reverse `Walk #1`, clear `hi`, reverse `divide_reduced_620_r256`, clear private cl_bits! ----
    let rev_w1: Vec<Row> = b.rows[walk1_start..walk1_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_w1);
    {
        let p_hi = disjoint_pool(&all_wires, &[&l_lo[125..131], &[hi]]);
        b.zero_test(&[], &l_lo[125..131], hi, &p_hi);
        b.x(hi);
    }
    let rev_div: Vec<Row> = b.rows[div_start..div_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_div);
    for bt in bit0..next_bit {
        b.rows.push([4, bt, NONE, NONE]);
    }
    mark_stage("S4_Walk1_P0a_Rev", &mut b.rows, &mut prev_len);

    (b, sc, next_bit - bit0)
}

