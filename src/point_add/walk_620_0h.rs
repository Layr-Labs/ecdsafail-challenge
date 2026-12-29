// =================================================================================================
// `Q = 620` (`max_q <= 619`) ZERO-HELPER (`H = 0`) WALK LEVEL `k = 124` (`Asym-(125, 131)`)
// Included directly inside `walkpair_k5.rs` so it shares the private helper scope cleanly.
// =================================================================================================

/// Passenger-independent `Hmr` slots for `k = 124 (0h)` merged `h_diff = ov_t ^ s_bit` (8 slots indexed by `r[0..3]`).
pub const ASYM125_K124_0H_HDIFF_BASE: u16 = 63230; // 63230..=63237

/// Exact `compute_T_hat` at `k = 124` (`2` clean helpers `h0, h1` + clean `v_k`) with **ZERO `Hmr`s**:
/// leaves `h0 = 0`, `h1 = ov_t` (merged across `d = 0..6` and `d = 6..d_cap`), and `t_ext = T_hat_corr`!
fn emit_compute_t_hat_k124_no_hmr(e: &mut Emit, p: &WalkParams, d_cap: usize) {
    let k = p.v_lim - 1;
    assert_eq!(k, 124);
    let m = p.n - k; // 132
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    // At d = 0 (w = 4, sh_q = 1): sr + st + sh_q = (132 - 4) + (124 - 4) + 1 = 249, identical to `qhat_k127_d0_table`.
    let tbl_d0 = qhat_k127_d0_table(p);

    let end = d_cap.min(k - 1);
    assert!(end > 6 && end <= 20);
    let limit = 6usize;
    let bank = [&t_ext[..], &[h1]].concat();
    let pool = &p.p_lanes;
    let divide = |s: &mut Emit| {
        s.plain_enter_w3();
        toggle_en_bucket(s, r_reg[m - 1], t_big, 6, end - 1, h0, pool);
        s.plain_exit_w3();
        tight_window(s, h0, &bank, t_big, 6, end, pool);
        s.plain_enter_w3();
        toggle_en_bucket(s, r_reg[m - 1], t_big, 6, end - 1, h0, pool);
        s.plain_exit_w3();
    };
    let place = |s: &mut Emit, d: usize| {
        let j = k - d;
        let q = [&[r_reg[m - 1]][..], &t_big[j..k], &[h1]].concat();
        s.cswap(&[h0], q[0], h1, pool);
        for i in 1..d + 2 {
            s.cswap(&[h0], if i == d + 1 { q[0] } else { q[i] }, bank[k + 1 - i], pool);
        }
    };

    for d in 0..limit {
        let j = k - d;
        let w = d + 4;
        let sr = m - w;
        let st = j - w;
        let sh_q = w - 3;
        let p_hi = p.p_shr_u128(sr + st + sh_q);
        let r_lo = &r_reg[sr..m - 1];
        let t_lo = &t_big[st..j - 1];
        let t_hi = &t_small[st..j];

        let toggle_en_d = |e: &mut Emit| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, r_reg[m - 1]], t_big]);
            e.xs(&t_big[j..k]);
            let mut cc = Vec::with_capacity(d + 2);
            cc.push(r_reg[m - 1]);
            cc.push(t_big[j - 1]);
            cc.extend_from_slice(&t_big[j..k]);
            e.mcx_dirty(&cc, h0, &dpool_e);
            e.xs(&t_big[j..k]);
        };
        e.plain_enter_w3();
        toggle_en_d(e);
        e.plain_exit_w3();

        if d == 0 {
            e.cx(h0, r_reg[m - 1]);
            e.cx(h0, t_big[j - 1]);
            let mut addr10 = Vec::with_capacity(10);
            addr10.extend_from_slice(r_lo);
            addr10.extend_from_slice(t_lo);
            addr10.extend_from_slice(t_hi);
            let dpool_0 = make_dirty(&p.p_lanes, &[], &[&[h0, h1, v_k, r_reg[m - 1], t_big[j - 1]], &addr10]);
            gray_qrom_xor_ex(e, h0, &addr10, &[h1, r_reg[m - 1]], &tbl_d0, v_k, true, &[t_big[j - 1]], true, &dpool_0);
            e.cx(h0, t_big[j - 1]);
            let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1], p.sig_lane], &t_ext, t_big]);
            e.reverse(|sub| {
                sub.divmod_inplace_norm(&[h0], &t_ext, &t_big[..j - 1], &[h1], None, &dpool_dm);
            });
            let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1], p.sig_lane], &t_ext, &t_big[..j]]);
            e.cadd_cout(&[h0, r_reg[m - 1]], &t_big[..j], &t_ext[1..k + 1], h1, &dpool_add);
            e.ccx(h0, h1, r_reg[m - 1]);
            e.x(h1);
            e.cge_norm_div(&[h0, h1], &t_ext[1..k + 1], &t_big[..j - 1], r_reg[m - 1], &dpool_add);
            e.x(h1);
            e.cx(h0, r_reg[m - 1]);
        } else {
            e.cx(h0, r_reg[m - 1]);
            e.cx(h0, t_big[j - 1]);
            tail_quotient(
                e, p, h0, r_lo, t_lo, t_hi,
                &[&t_small[j..k], &[v_k]].concat(),
                t_big[j - 1],
                &[&[r_reg[m - 1]][..], &t_big[j..k], &[h1]].concat(),
                &p.p_lanes, p_hi,
            );
            e.cx(h0, t_big[j - 1]);
            let mut q_lo1 = Vec::with_capacity(d + 1);
            q_lo1.push(r_reg[m - 1]);
            q_lo1.extend_from_slice(&t_big[j..k]);
            let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, h1, p.sig_lane], &t_ext, t_big, &q_lo1]);
            e.reverse(|sub| {
                sub.divmod_with_leading_one(h0, &t_ext, &t_big[..j], &q_lo1, None, &dpool_dm);
            });
            e.cx(h0, r_reg[m - 1]);
            let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, t_big[j], p.sig_lane], &t_ext, &t_big[..j]]);
            e.cadd_cout(&[h0, h1], &t_big[..j], &t_ext[d + 1..k + 1], t_big[j], &dpool_add);
            e.ccx(h0, t_big[j], h1);
            e.x(t_big[j]);
            e.cge_norm_div(&[h0, t_big[j]], &t_ext[d + 1..k + 1], &t_big[..j - 1], h1, &dpool_add);
            e.x(t_big[j]);
            e.cswap(&[h0], t_big[j], h1, &dpool_add);
        }

        e.plain_enter_w3();
        toggle_en_d(e);
        e.plain_exit_w3();
    }

    for d in 6..end {
        let j = k - d;
        let w = d + 4;
        let sr = m - w;
        let st = j - w;
        let sh_q = w - 3;
        let p_hi = p.p_shr_u128(sr + st + sh_q);
        let r_lo = &r_reg[sr..m - 1];
        let t_lo = &t_big[st..j - 1];
        let t_hi = &t_small[st..j];

        let toggle_en_d = |e: &mut Emit| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, r_reg[m - 1]], t_big]);
            e.xs(&t_big[j..k]);
            let mut cc = Vec::with_capacity(d + 2);
            cc.push(r_reg[m - 1]);
            cc.push(t_big[j - 1]);
            cc.extend_from_slice(&t_big[j..k]);
            e.mcx_dirty(&cc, h0, &dpool_e);
            e.xs(&t_big[j..k]);
        };
        e.plain_enter_w3();
        toggle_en_d(e);
        e.plain_exit_w3();
        e.cx(h0, r_reg[m - 1]);
        e.cx(h0, t_big[j - 1]);
        tail_quotient(
            e, p, h0, r_lo, t_lo, t_hi,
            &[&t_small[j..k], &[v_k]].concat(),
            t_big[j - 1],
            &[&[r_reg[m - 1]][..], &t_big[j..k], &[h1]].concat(),
            pool, p_hi,
        );
        e.cx(h0, t_big[j - 1]);
        place(e, d);
        e.cx(h0, r_reg[m - 1]);
        e.plain_enter_w3();
        toggle_en_d(e);
        e.plain_exit_w3();
    }
    e.reverse(divide);
    csub_asym_dirty_mc(e, &[h1], t_big, &t_ext, pool);
}

/// Toggle `out ^= all(ctrl) & a_125[124] & [R_124 * a_125 > P]` when `r_top = r[131] == 1`.
/// - `j_r012 = Some(j)`: `cut = 93`, `z = [&t_big[93..124], &[zero_q], &r_reg[3..131]]` (len 160),
///   adding `(b0*a_125[96..] + b1*a_125[95..] + b2*a_125[94..])` into `z`.
/// - `j_r012 = None`: `cut = 96`, `z = [&t_big[96..124], &[zero_q], &r_reg[0..131]]` (len 160).
#[allow(clippy::too_many_arguments)]
fn toggle_prod_gt_p_k124(
    e: &mut Emit,
    ctrl: &[u16],
    r_reg: &[u16],
    t_big: &[u16],
    a_125: &[u16],
    j_r012: Option<usize>,
    zero_q: u16,
    out: u16,
    pool: &[u16],
) {
    assert_eq!(r_reg.len(), 132);
    assert_eq!(t_big.len(), 124);
    assert_eq!(a_125.len(), 125);
    let (cut, z): (usize, Vec<u16>) = if j_r012.is_some() {
        (93, [&t_big[93..124], &[zero_q], &r_reg[3..131]].concat())
    } else {
        (96, [&t_big[96..124], &[zero_q], &r_reg[0..131]].concat())
    };
    assert_eq!(z.len(), 160);
    let top = &z[z.len() - 125..]; // 125 bits: z[35..160]

    let fwd = |s: &mut Emit| {
        s.reverse(|u| decode_high(u, a_125, cut, &z, pool));
        if let Some(j) = j_r012 {
            if (j & 1) != 0 {
                cadd_asym_dirty_mc(s, &[], &a_125[96..125], &z, pool);
            }
            if (j & 2) != 0 {
                cadd_asym_dirty_mc(s, &[], &a_125[95..125], &z, pool);
            }
            if (j & 4) != 0 {
                cadd_asym_dirty_mc(s, &[], &a_125[94..125], &z, pool);
            }
        }
    };

    let use_plain = j_r012.is_some();
    if use_plain { e.bstore0(NONE - 1); }
    fwd(e);
    e.xs(top);
    if use_plain { e.bstore0(NONE - 1); }
    let mut c1 = ctrl.to_vec();
    if !c1.contains(&a_125[124]) {
        c1.push(a_125[124]);
    }
    e.mcx_dirty(&c1, out, pool);
    let mut c2 = c1.clone();
    c2.push(top[124]);
    e.mcx_dirty(&c2, out, pool);
    e.clt(&c2, &top[..124], &a_125[..124], out, pool);
    if use_plain { e.bstore0(NONE - 1); }
    e.xs(top);
    e.reverse(fwd);
    if use_plain { e.bstore0(NONE - 1); }
}

fn toggle_not_b_k124_0h(e: &mut Emit, r_reg: &[u16], t_big: &[u16], small: &[u16], out: u16, p_lanes: &[u16]) {
    let q_z = p_lanes[p_lanes.len() - 1];
    let t_bit = p_lanes[p_lanes.len() - 2];
    let pool = &p_lanes[..p_lanes.len() - 2];
    let r_top = r_reg[131];
    let a_125 = [small, &[r_top]].concat();
    for j in 0..2usize {
        if j == 1 { e.x(q_z); }
        toggle_prod_gt_p_k124(e, &[r_top], r_reg, t_big, &a_125, None, q_z, t_bit, pool);
        e.x(q_z);
        e.ccx(q_z, t_bit, out);
        e.x(q_z);
        toggle_prod_gt_p_k124(e, &[r_top], r_reg, t_big, &a_125, None, q_z, t_bit, pool);
        e.x(q_z);
        e.ccx(q_z, t_bit, out);
        e.x(q_z);
        if j == 1 { e.x(q_z); }
    }
}

fn emit_w1_k124_0h_stage1(e: &mut Emit, p: &WalkParams, d_cap: usize) {
    let k = 124usize;
    let m = 132usize;
    let r = &p.r_lanes[..m];
    let t = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let small = p.t_reg(k);
    let (a, b, c) = (r[0], r[1], r[2]);
    let pool = &p.p_lanes;

    let mut p_sec = p.clone();
    p_sec.h_lanes[0] = a;
    p_sec.h_lanes[1] = b;
    p_sec.v_lanes[k] = c;
    let ext_sec = [&small[..], &[c]].concat();
    let r_top = r[m - 1];
    let a_b124 = [&small[..], &[r_top]].concat();

    for j in 0..8usize {
        let rows = e.capture_plain_conj(|u| {
            emit_compute_t_hat_k124_no_hmr(u, &p_sec, d_cap);
            u.x(r_top);
            u.x(b);
            toggle_prod_gt_p_k124(u, &[b], r, t, &ext_sec, Some(j), r_top, a, pool);
            u.x(b);
            u.x(r_top);

            csub_asym_dirty_mc(u, &[a], t, &ext_sec, pool);

            u.cx(a, b);
            u.cx(b, a);
            u.plain_enter_w3();
            u.xs(&ext_sec[..k]);
            u.plain_exit_w3();
            u.clt(&[b, ext_sec[k]], &ext_sec[..k], t, a, pool);
            u.plain_enter_w3();
            u.xs(&ext_sec[..k]);
            u.plain_exit_w3();

            u.cx(r_top, c);
            toggle_prod_gt_p_k124(u, &[r_top], r, t, &a_b124, Some(j), a, c, pool);
        });
        sector3(e, a, b, c, v_k, j, &rows, true, Some(ASYM125_K124_0H_HDIFF_BASE + j as u16), pool);
    }
}

fn emit_w2_k124_0h_stage1(e: &mut Emit, p: &WalkParams, d_cap: usize, poison_drop_repay: bool) {
    let k = 124usize;
    let m = 132usize;
    let r = &p.r_lanes[..m];
    let t = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let small = p.t_reg(k);
    let (a, b, c) = (r[0], r[1], r[2]);
    let pool = &p.p_lanes;

    let mut p_sec = p.clone();
    p_sec.h_lanes[0] = a;
    p_sec.h_lanes[1] = b;
    p_sec.v_lanes[k] = c;
    let ext_sec = [&small[..], &[c]].concat();
    let r_top = r[m - 1];
    let a_b124 = [&small[..], &[r_top]].concat();

    let tbl_d0 = qhat_k127_d0_table(&p_sec);
    let mut tbl_diff_12 = vec![0u64; 4096];
    for q1_val in 0..3u64 {
        for idx in 0..1024usize {
            let a12 = idx | ((q1_val as usize) << 10);
            tbl_diff_12[a12] = u64::from(tbl_d0[idx] >= q1_val + 1);
        }
    }
    let end = d_cap.min(k - 1);
    assert!(end > 7 && end <= 20);

    for j in 0..8usize {
        let slot = ASYM125_K124_0H_HDIFF_BASE + j as u16;
        let rows = e.capture_plain_conj(|u| {
            u.cx(r_top, c);
            toggle_prod_gt_p_k124(u, &[r_top], r, t, &a_b124, Some(j), a, c, pool);

            {
                let fire = r[r.len() - 1];
                let bank = [&ext_sec[..], &[fire]].concat();
                u.plain_enter_w3();
                toggle_en_bucket(u, fire, t, 7, end - 1, a, pool);
                u.plain_exit_w3();
                let run = |s: &mut Emit| {
                    s.cx(a, fire);
                    tight_window(s, a, &bank, t, 7, end, pool);
                };
                u.bstore0(NONE - 1);
                run(u);
                u.bstore0(NONE - 1);
                for d in 7..end {
                    let jj = k - d;
                    let w = d + 4;
                    let flag = t[k - 1];
                    let top = t[jj - 1];
                    let arm = |s: &mut Emit| {
                        s.xs(&t[jj..k - 1]);
                        s.mcx_dirty(&[&[a][..], &t[jj - 1..k - 1]].concat(), flag, pool);
                        s.xs(&t[jj..k - 1]);
                        s.cx(flag, top);
                    };
                    u.bstore0(NONE - 1);
                    arm(u);
                    u.bstore0(NONE - 1);
                    let q: Vec<_> = bank[jj..].iter().rev().copied().collect();
                    residue_guarded(u, flag, b, &r[r.len() - w..r.len() - 1], &t[jj - w..jj - 1],
                                    &ext_sec[jj - w..jj], top, &q, 0, &t[jj..k - 1], pool, (1u128 << (2 * w - 1)) - 1, None, Some(a));
                    u.bstore0(NONE - 1);
                    u.reverse(arm);
                    u.bstore0(NONE - 1);
                }
                u.bstore0(NONE - 1);
                u.reverse(run);
                u.bstore0(NONE - 1);
                u.plain_enter_w3();
                toggle_en_bucket(u, fire, t, 7, end - 1, a, pool);
                u.plain_exit_w3();
            }
            for d in 0..7usize {
                let jj = k - d;
                let toggle_en_d = |s: &mut Emit| {
                    let dpool_e = make_dirty(pool, &[], &[&[a, b, r_top], t]);
                    s.xs(&t[jj..k]);
                    let mut cc = Vec::with_capacity(d + 2);
                    cc.push(r_top);
                    cc.push(t[jj - 1]);
                    cc.extend_from_slice(&t[jj..k]);
                    s.mcx_dirty(&cc, a, &dpool_e);
                    s.xs(&t[jj..k]);
                };
                u.plain_enter_w3();
                toggle_en_d(u);
                u.plain_exit_w3();
                let dpool_dm = make_dirty(pool, &[], &[&[a, b, r_top, p_sec.sig_lane], &ext_sec, t]);
                if d == 0 {
                    let u0 = |s: &mut Emit| {
                        s.cx(a, r_top);
                        s.cge_norm_div(&[a], &ext_sec[1..k + 1], &t[..k - 1], r_top, &dpool_dm);
                        s.csub_norm_div(&[a, r_top], &t[..k - 1], &ext_sec[1..k + 1], &dpool_dm);
                        s.cx(a, t[k - 1]);
                        s.cge_norm_div(&[a], &ext_sec, &t[..k - 1], t[k - 1], &dpool_dm);
                        s.csub_norm_div(&[a, t[k - 1]], &t[..k - 1], &ext_sec, &dpool_dm);
                        s.cswap(&[a], t[k - 1], c, &dpool_dm);
                    };
                    u.bstore0(NONE - 1);
                    u0(u);
                    u.bstore0(NONE - 1);

                    let mut addr12 = Vec::with_capacity(12);
                    addr12.extend_from_slice(&r[m - 4..m - 1]);
                    addr12.extend_from_slice(&t[k - 4..k - 1]);
                    addr12.extend_from_slice(&small[k - 4..k]);
                    addr12.push(c);
                    addr12.push(r_top);
                    let dpool_0 = make_dirty(pool, &[], &[&[a, b, t[k - 1]], &addr12]);
                    gray_qrom_xor_ex(u, a, &addr12, &[b], &tbl_diff_12, t[k - 1], true, &[], true, &dpool_0);

                    u.bstore0(NONE - 1);
                    u.reverse(u0);
                    u.bstore0(NONE - 1);
                } else {
                    let mut q_lo_d = Vec::with_capacity(d);
                    q_lo_d.push(r_top);
                    q_lo_d.extend_from_slice(&t[jj + 1..k]);
                    let ud = |s: &mut Emit| {
                        s.cx(a, r_top);
                        s.cge_norm_div(&[a], &ext_sec[d + 1..k + 1], &t[..jj - 1], t[jj], &dpool_dm);
                        s.csub_norm_div(&[a, t[jj]], &t[..jj - 1], &ext_sec[d + 1..k + 1], &dpool_dm);
                        s.cge_norm_div(&[a], &ext_sec[d..k + 1], &t[..jj - 1], r_top, &dpool_dm);
                        s.csub_norm_div(&[a, r_top], &t[..jj - 1], &ext_sec[d..k + 1], &dpool_dm);
                        s.cswap(&[a], r_top, c, &dpool_dm);
                        s.divmod_with_leading_one(a, &ext_sec[..k], &t[..jj], &q_lo_d, None, &dpool_dm);
                        s.cx(a, t[jj - 1]);
                    };
                    u.bstore0(NONE - 1);
                    ud(u);
                    u.bstore0(NONE - 1);

                    check_q_hat_gt_q1_2h(u, &p_sec, k, d, a, b, r, t, &small, c, pool);

                    u.bstore0(NONE - 1);
                    u.reverse(ud);
                    u.bstore0(NONE - 1);
                }
                u.plain_enter_w3();
                toggle_en_d(u);
                u.plain_exit_w3();
            }

            if !poison_drop_repay {
                u.z_c(b, slot);
            }

            u.plain_enter_w3();
            u.xs(&ext_sec[..k]);
            u.plain_exit_w3();
            u.clt(&[b, ext_sec[k]], &ext_sec[..k], t, a, pool);
            u.plain_enter_w3();
            u.xs(&ext_sec[..k]);
            u.plain_exit_w3();
            u.cx(b, a);
            u.cx(a, b);
            cadd_asym_dirty_mc(u, &[a], t, &ext_sec, pool);
            u.x(r_top);
            u.x(b);
            toggle_prod_gt_p_k124(u, &[b], r, t, &ext_sec, Some(j), r_top, a, pool);
            u.x(b);
            u.x(r_top);
            u.reverse(|sub| emit_compute_t_hat_k124_no_hmr(sub, &p_sec, d_cap));
        });
        sector3(e, a, b, c, v_k, j, &rows, false, Some(slot), pool);
        e.bstore0(slot);
    }
}

fn norm_pair_1bit_124(e: &mut Emit, a: &[u16], b: &[u16], f: u16, dpool: &[u16]) {
    assert_eq!(a.len(), 124);
    assert_eq!(b.len(), 124);
    assert!(dpool.len() >= 249, "norm_pair_1bit_124 requires >= 249 dirty wires, got {}", dpool.len());
    let mut pair = Vec::with_capacity(248);
    for i in 0..124 {
        pair.push(a[i]);
        pair.push(b[i]);
    }
    let (bank, work) = dpool.split_at(249);
    for j in (0..=6usize).rev() {
        let h = 2usize << j; // 128, 64, 32, 16, 8, 4, 2
        e.zero_test(&[], &pair[248 - h..248], f, dpool);
        e.crot_left(&[f], &pair, h, dpool);
        if h >= 64 {
            for m in 0..(248 / h) {
                e.zero_test(&[], &pair[..(m + 1) * h], f, dpool);
            }
        } else {
            let max_m = 248 / h;
            let len = max_m * h;
            let bk = &bank[..len + 1];
            let read = |s: &mut Emit| {
                for m in 1..=max_m {
                    s.cx(bk[m * h], f);
                }
            };
            read(e);
            zero_vector(e, &[], &pair[..len], bk, false, work);
            read(e);
            zero_vector(e, &[], &pair[..len], bk, false, work);
        }
    }
}

fn toggle_p_c3a_k124_0h(e: &mut Emit, p: &WalkParams, r: &[u16], t: &[u16], small: &[u16], v_k: u16, _ctz_cap: usize) {
    let q_f = p.p_lanes[p.p_lanes.len() - 1];
    let t_bit = p.p_lanes[p.p_lanes.len() - 2];
    let salt = &p.p_lanes[..11];
    let pool = &p.p_lanes[11..p.p_lanes.len() - 2]; // 225 wires
    let pool_norm = [pool, &r[..131]].concat(); // 356 wires >= 249
    let z = [salt, &[q_f, r[131]], &r[..131]].concat(); // 144 wires (n = 13, m = 131, cut = 111)

    let u_fwd = |s: &mut Emit| {
        s.cneg_mod(&[], t, pool);
        norm_pair_1bit_124(s, t, small, q_f, &pool_norm);
        s.reverse(|u| decode_high(u, small, 111, &z, pool));
    };
    let u_full = |s: &mut Emit| {
        u_fwd(s);
        // Toggle `t_bit` iff `d2[123] == 0 && (d2[..123] < z[21..144] || (d2[..123] == z[21..144] && z[11..21] != 0))`:
        s.x(t[123]);
        s.clt(&[t[123]], &t[..123], &z[21..144], t_bit, pool);
        for i in 0..123 {
            s.cx(t[i], z[21 + i]);
        }
        s.zero_test(&[t[123]], &z[21..144], t_bit, pool);
        s.zero_test(&[t[123]], &z[11..144], t_bit, pool);
        for i in 0..123 {
            s.cx(t[i], z[21 + i]);
        }
        s.x(t[123]);
        s.reverse(u_fwd);
    };
    let copy_vk = |s: &mut Emit| {
        s.x(r[131]);
        s.x(q_f);
        s.mcx_dirty(&[r[131], q_f, t_bit], v_k, pool);
        s.x(q_f);
        s.x(r[131]);
    };
    for j in 0..2usize {
        if j == 1 { e.x(q_f); }
        u_full(e);
        copy_vk(e);
        u_full(e);
        copy_vk(e);
        if j == 1 { e.x(q_f); }
    }
}

fn toggle_p_c3b_k124_0h(e: &mut Emit, p: &WalkParams, r: &[u16], t: &[u16], small: &[u16], v_k: u16, _ctz_cap: usize) {
    let q_f = p.p_lanes[p.p_lanes.len() - 1];
    let t_bit = p.p_lanes[p.p_lanes.len() - 2];
    let salt = &p.p_lanes[..10];
    let pool = &p.p_lanes[10..p.p_lanes.len() - 2]; // 226 wires
    let pool_norm = [pool, &r[..131]].concat(); // 357 wires >= 249
    let z = [salt, &[q_f, r[131]], &r[..131]].concat(); // 143 wires (n = 12, m = 131, cut = 112)

    let u_fwd = |s: &mut Emit| {
        s.sub_mod(t, small);
        s.cneg_mod(&[], small, pool);
        norm_pair_1bit_124(s, t, small, q_f, &pool_norm);
        s.x(q_f);
        s.reverse(|u| decode_high(u, small, 112, &z, pool));
    };
    let u_full = |s: &mut Emit| {
        u_fwd(s);
        s.cx(t[123], t_bit);
        s.x(t[123]);
        s.clt(&[t[123]], &z[20..143], &t[..123], t_bit, pool);
        s.x(t[123]);
        s.reverse(u_fwd);
    };
    let copy_vk = |s: &mut Emit| {
        s.x(r[131]);
        s.x(q_f);
        s.clt(&[r[131], q_f, small[123], t_bit], &t[1..124], &small[..123], v_k, pool);
        s.x(q_f);
        s.x(r[131]);
    };
    for j in 0..2usize {
        if j == 1 { e.x(q_f); }
        u_full(e);
        copy_vk(e);
        u_full(e);
        copy_vk(e);
        if j == 1 { e.x(q_f); }
    }
}

fn emit_w1_k124_0h_stage2(e: &mut Emit, p: &WalkParams, ctz_cap: usize) {
    let k = 124usize;
    let m = 132usize;
    let r = &p.r_lanes[..m];
    let t = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let small = p.t_reg(k);
    let pool = &p.p_lanes;

    toggle_not_b_k124_0h(e, r, t, &small, v_k, pool);

    tail_field(e, v_k, r, t, &small, pool, false, false, None);
    for j in 0..k {
        e.cswap(&[v_k], t[j], small[j], pool);
    }
    e.cx(v_k, p.sig_lane);

    {
        let en2 = [v_k, r[m - 1]];
        e.cadd_mod(&en2, t, &small, pool);
        let t2_full = [&small[..], &[r[m - 1]]].concat();
        branch1_0h_ex_rtop(e, p, &[v_k, r[m - 1], small[0]], &r[..131], t, &t2_full, pool, 0, 0, ctz_cap, false, false, true);
        e.reverse(|sub| {
            branch1_0h_ex_rtop(sub, p, &[v_k, r[m - 1], t[0]], &r[..131], &small, t, pool, 0, 1, ctz_cap, false, true, false);
        });
        for j in 0..k {
            e.cswap(&en2, t[j], small[j], pool);
        }
        e.ccx(v_k, r[m - 1], p.sig_lane);
    }

    toggle_p_c3a_k124_0h(e, p, r, t, &small, v_k, ctz_cap);
    e.cx(v_k, r[m - 1]);

    e.x(r[m - 1]);
    e.clt(&[r[m - 1]], t, &small, v_k, pool);
    e.x(r[m - 1]);

    e.cx(r[m - 1], v_k);
    {
        let ext_c2 = [&small[..], &[v_k]].concat();
        tail_field(e, v_k, r, t, &ext_c2, pool, false, false, None);
        for j in 0..k {
            e.cswap(&[v_k], t[j], small[j], pool);
        }
        e.cx(v_k, p.sig_lane);
    }
    {
        let en2 = [v_k, r[m - 1]];
        e.cadd_mod(&en2, t, &small, pool);
        let t_full = [t, &[v_k]].concat();
        let t2_full = [&small[..], &[r[m - 1]]].concat();
        branch1_0h_ex_rtop(e, p, &[v_k, r[m - 1], small[0]], &r[..131], t, &t2_full, pool, 0, 0, ctz_cap, false, true, true);
        e.reverse(|sub| {
            branch1_0h_ex_rtop(sub, p, &[v_k, r[m - 1], t[0]], &r[..131], &small, &t_full, pool, 0, 1, ctz_cap, false, true, false);
        });
        for j in 0..k {
            e.cswap(&en2, t[j], small[j], pool);
        }
        e.ccx(v_k, r[m - 1], p.sig_lane);
    }

    toggle_p_c3b_k124_0h(e, p, r, t, &small, v_k, ctz_cap);
}

/// Complete `Q = 620` `W1` level `k = 124 (0h)` (`max_q <= 619`).
pub fn emit_w1_k124_0h(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize) {
    assert!(matches!(p.width, 619 | 620) && p.v_lim == 125 && p.h_lanes[0] == NONE);
    emit_w1_k124_0h_stage1(e, p, d_cap);
    emit_w1_k124_0h_stage2(e, p, ctz_cap);
}

/// Complete `Q = 620` `W2` level `k = 124 (0h)` (`max_q <= 619`), exact inverse of `emit_w1_k124_0h`.
pub fn emit_w2_k124_0h_ex(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize, poison_drop_repay: bool) {
    assert!(matches!(p.width, 619 | 620) && p.v_lim == 125 && p.h_lanes[0] == NONE);
    e.reverse(|sub| emit_w1_k124_0h_stage2(sub, p, ctz_cap));
    emit_w2_k124_0h_stage1(e, p, d_cap, poison_drop_repay);
}

