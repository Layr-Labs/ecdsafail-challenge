// =================================================================================================
// `Q = 621` (`max_q <= 620`) ZERO-HELPER (`H = 0`) WALK LEVEL `k = 126` (`M1b`)
// Included directly inside `walkpair_k5.rs` so it shares the private helper scope cleanly.
// =================================================================================================

/// Passenger-independent `Hmr` slots for `k = 126 (0h)` merged `h_diff = ov_t ^ s_bit` (8 slots indexed by `r[0..3]`).
pub const ASYM127_K126_0H_HDIFF_BASE: u16 = 63230; // 63230..=63237

fn sector3_body(e: &mut Emit, a: u16, b: u16, c: u16, g: u16, rows: &[Row], slot: Option<u16>) {
    let mut plain = false;
    for &[op, x, y, z] in rows {
        if op == OP_BIT_STORE0 {
            if x == NONE - 1 {
                plain = !plain;
            }
            continue;
        }
        assert!(x != g && y != g && z != g, "sector3_body: row touches flag g={g}: [{op},{x},{y},{z}]");
        if plain {
            e.push([op, x, y, z]);
            continue;
        }
        match op {
            OP_X => e.cx(g, x),
            OP_CX => e.ccx(g, x, y),
            OP_CCX | OP_CZ => {
                let mut q = 256u16;
                while q == x || q == y || q == z || q == g || q == a || q == b || q == c {
                    q += 1;
                }
                for _ in 0..2 {
                    e.ccx(g, x, q);
                    if op == OP_CCX {
                        e.ccx(q, y, z);
                    } else {
                        e.cz_c(q, y, z);
                    }
                }
            }
            OP_HMR => e.hmr(x, slot.unwrap()),
            OP_Z => e.cz_c(g, x, slot.unwrap_or(y)),
            _ => panic!("unexpected sector3 op {op}"),
        }
    }
    assert!(!plain);
}

#[allow(clippy::too_many_arguments)]
fn sector3(
    e: &mut Emit,
    a: u16,
    b: u16,
    c: u16,
    g: u16,
    j: usize,
    rows: &[Row],
    read_b: bool,
    slot: Option<u16>,
    pool: &[u16],
) {
    let label = |s: &mut Emit| {
        if j & 1 != 0 { s.x(a); }
        if j & 2 != 0 { s.x(b); }
        if j & 4 != 0 { s.x(c); }
    };
    let flag = |s: &mut Emit| {
        s.x(a);
        s.x(b);
        s.x(c);
        s.mcx_dirty(&[a, b, c], g, pool);
        s.x(c);
        s.x(b);
        s.x(a);
    };
    label(e);
    flag(e);
    sector3_body(e, a, b, c, g, rows, slot);
    flag(e);
    if read_b {
        // Active sector: (a, b, c, g) = (0, y, 0, y) -> (0, 0, 0, y); inactive: g == 0 (no-op).
        e.x(a);
        e.x(c);
        e.mcx_dirty(&[a, c, g], b, pool);
        e.x(c);
        e.x(a);
    }
    label(e);
    if read_b {
        e.hmr(g, slot.unwrap());
    }
}

/// Exact `compute_T_hat` at `k = 126` (`2` clean helpers `h0, h1` + clean `v_k`) with **ZERO `Hmr`s**:
/// leaves `h0 = 0`, `h1 = ov_t` (merged across `d = 0..6` and `d = 6..d_cap`), and `t_ext = T_hat_corr`!
/// Because it is purely unitary (zero `Hmr`), its `W2` inverse is literally `e.reverse(...)`!
fn emit_compute_t_hat_k126_no_hmr(e: &mut Emit, p: &WalkParams, d_cap: usize) {
    let k = p.v_lim - 1;
    assert_eq!(k, 126);
    let m = p.n - k; // 130
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    let tbl_d0 = qhat_k127_d0_table(p);

    let end = d_cap.min(k - 1);
    assert!(end > 6 && end <= 20);
    let limit = 6usize;
    let bank = [&t_ext[..], &[h1]].concat();
    let pool = &p.p_lanes;
    let divide = |s: &mut Emit| {
        toggle_en_bucket(s, r_reg[m - 1], t_big, 6, end - 1, h0, pool);
        tight_window(s, h0, &bank, t_big, 6, end, pool);
        toggle_en_bucket(s, r_reg[m - 1], t_big, 6, end - 1, h0, pool);
    };
    let place = |s: &mut Emit, d: usize| {
        let j = k - d;
        let q = [&[r_reg[m - 1]][..], &t_big[j..k], &[h1]].concat();
        s.cswap(&[h0], q[0], h1, pool);
        for i in 1..d + 2 {
            s.cswap(&[h0], if i == d + 1 { q[0] } else { q[i] }, bank[k + 1 - i], pool);
        }
    };

    // d = 0..6: leaves `h1 = ov_0` (uncorrected `t_ext`), `h0 = 0`!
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
        toggle_en_d(e);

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

        toggle_en_d(e);
    }

    // d = 6..end: mutually exclusive from d = 0..6, so `h0 == 0` on `d < 6` (`h1 = ov_0` untouched!),
    // and on `d >= 6`, `h1` starts at `0` and receives `ov_1`!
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
        toggle_en_d(e);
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
        toggle_en_d(e);
    }
    e.reverse(divide);
    // Single merged overflow correction for ALL `d = 0..end` (since `t_big[j..k] == 0^d` on bucket `d`)!
    csub_asym_dirty_mc(e, &[h1], t_big, &t_ext, pool);
}

/// Toggle `out ^= all(ctrl) & a_127[126] & [R_126 * a_127 > P]` when `r_top = r[129] == 1` (and `all(ctrl)` implies `r_top == 1`).
/// - If `j_r012 = Some(j)`: `(r[0], r[1], r[2])` are compile-time constants `(j&1, (j>>1)&1, (j>>2)&1)` (inside `sector3`),
///   using `cut = 95`, `z = [&t_big[95..126], &[zero_q], &r_reg[3..129]]`, and adding `(b0*A[98..] + b1*A[97..] + b2*A[96..])` into `z`!
/// - If `j_r012 = None`: all of `r_reg[0..129]` are live, using `cut = 98`, `z = [&t_big[98..126], &[zero_q], &r_reg[0..129]]`!
/// `zero_q` MUST be `0` on active lanes (or negated via `x(zero_q)` if `zero_q == r_top`!).
#[allow(clippy::too_many_arguments)]
fn toggle_prod_gt_p_k126(
    e: &mut Emit,
    ctrl: &[u16],
    r_reg: &[u16],
    t_big: &[u16],
    a_127: &[u16],
    j_r012: Option<usize>,
    zero_q: u16,
    out: u16,
    pool: &[u16],
) {
    assert_eq!(r_reg.len(), 130);
    assert_eq!(t_big.len(), 126);
    assert_eq!(a_127.len(), 127);
    let (cut, z): (usize, Vec<u16>) = if j_r012.is_some() {
        (95, [&t_big[95..126], &[zero_q], &r_reg[3..129]].concat())
    } else {
        (98, [&t_big[98..126], &[zero_q], &r_reg[0..129]].concat())
    };
    assert_eq!(z.len(), 158);
    let top = &z[z.len() - 127..]; // 127 bits: z[31..158]

    let fwd = |s: &mut Emit| {
        s.reverse(|u| decode_high(u, a_127, cut, &z, pool));
        if let Some(j) = j_r012 {
            if (j & 1) != 0 {
                cadd_asym_dirty_mc(s, &[], &a_127[98..127], &z, pool);
            }
            if (j & 2) != 0 {
                cadd_asym_dirty_mc(s, &[], &a_127[97..127], &z, pool);
            }
            if (j & 4) != 0 {
                cadd_asym_dirty_mc(s, &[], &a_127[96..127], &z, pool);
            }
        }
    };

    let use_plain = j_r012.is_some();
    if use_plain { e.bstore0(NONE - 1); }
    fwd(e);
    e.xs(top);
    if use_plain { e.bstore0(NONE - 1); }
    let mut c1 = ctrl.to_vec();
    if !c1.contains(&a_127[126]) {
        c1.push(a_127[126]);
    }
    e.mcx_dirty(&c1, out, pool);
    let mut c2 = c1.clone();
    c2.push(top[126]);
    e.mcx_dirty(&c2, out, pool);
    e.clt(&c2, &top[..126], &a_127[..126], out, pool);
    if use_plain { e.bstore0(NONE - 1); }
    e.xs(top);
    e.reverse(fwd);
    if use_plain { e.bstore0(NONE - 1); }
}

/// Zero-ancilla `W_j` (`k = 1`, 2 sectors on dirty `q_z = p_lanes[236]`, `t_bit = p_lanes[235]`):
/// computes `out ^= r_top & [R_126 * (small[0..126] + 2^126) > P]` with **ZERO clean ancillas**!
fn toggle_not_b_k126_0h(e: &mut Emit, r_reg: &[u16], t_big: &[u16], small: &[u16], out: u16, p_lanes: &[u16]) {
    let q_z = p_lanes[p_lanes.len() - 1];
    let t_bit = p_lanes[p_lanes.len() - 2];
    let pool = &p_lanes[..p_lanes.len() - 2];
    let r_top = r_reg[129];
    let a_127 = [small, &[r_top]].concat();
    for j in 0..2usize {
        if j == 1 { e.x(q_z); }
        toggle_prod_gt_p_k126(e, &[r_top], r_reg, t_big, &a_127, None, q_z, t_bit, pool);
        e.x(q_z);
        e.ccx(q_z, t_bit, out);
        e.x(q_z);
        toggle_prod_gt_p_k126(e, &[r_top], r_reg, t_big, &a_127, None, q_z, t_bit, pool);
        e.x(q_z);
        e.ccx(q_z, t_bit, out);
        e.x(q_z);
        if j == 1 { e.x(q_z); }
    }
}

/// Stage 1 of `W1 k = 126 (0h)`: maps `(R_126, T_126, T_125, v_k = 0)` -> `(R_126, T_126, T_hat_signed[0..126], v_k = 0)`
/// while `Hmr`-erasing the single merged `h_diff = ov_t ^ s_bit` into `63230..=63237` (indexed by `r[0..3]`).
fn emit_w1_k126_0h_stage1(e: &mut Emit, p: &WalkParams, d_cap: usize) {
    let k = 126usize;
    let m = 130usize;
    let r = &p.r_lanes[..m];
    let t = &p.v_lanes[..k];
    let v_k = p.v_lanes[k]; // CLEAN |0> on entry AND exit!
    let small = p.t_reg(k);
    let (a, b, c) = (r[0], r[1], r[2]);
    let pool = &p.p_lanes;

    let mut p_sec = p.clone();
    p_sec.h_lanes[0] = a;
    p_sec.h_lanes[1] = b;
    p_sec.v_lanes[k] = c;
    let ext_sec = [&small[..], &[c]].concat();
    let r_top = r[m - 1];
    let a_b126 = [&small[..], &[r_top]].concat();

    for j in 0..8usize {
        let rows = e.capture_plain_conj(|u| {
            // 1A. Exact `compute_T_hat` (zero Hmr): leaves `a = 0, b = ov_t, c = T_hat_corr[126]`!
            emit_compute_t_hat_k126_no_hmr(u, &p_sec, d_cap);

            // 1B. `early_sign` into `a` ONLY when `b == 0` (`ov_t == 0` — since `ov_t & s_bit === 0`!)
            //     `zero_q` is `r_top` inverted (`x(r_top)` makes it `0` on `f1 == 1`), wait:
            //     `a` is target `out`, so pass `r_top` inverted via a clean bit?
            //     Even simpler: `a` is clean `0`, `zero_q` needs to be `0` when `f1 == 1` -> `u.x(r_top)`
            //     makes `r_top == 0` on `f1 == 1`! And `r_top` is NOT in `ctrl` when we gate on `[!b]`?
            //     Wait: on `f1 == 0`, `ext_sec[126] = c == 0`, so `tap` (gated on `ext_sec[126]`) is a NO-OP!
            //     So `u.x(r_top)` makes `r_top == 0` on `f1 == 1`, and `ctrl = &[!b]` works on BOTH `f1 == 0` and `f1 == 1`!
            u.x(r_top);
            u.x(b);
            toggle_prod_gt_p_k126(u, &[b], r, t, &ext_sec, Some(j), r_top, a, pool);
            u.x(b);
            u.x(r_top);

            // Subtract `T_old` from `ext_sec` controlled on `a = s_bit`:
            csub_asym_dirty_mc(u, &[a], t, &ext_sec, pool);

            // Merge `b = ov_t ^ s_bit = h_diff` (since `a & b == 0`), then uncompute `a = s_bit -> 0`!
            // Since `ov_t == 1 <=> h_diff == 1 && (T_hat_signed + T_old >= 2^127)`,
            // `cadd_cout` test: `s_bit = h_diff ^ ov_t` -> `cx(b, a)` sets `a = ov_t`,
            // then `cge` against `2^127 - T_old` (i.e. `add_cout(t, ext_sec)` overflow!) clears `a -> 0`!
            u.cx(a, b); // `b = h_diff`, `a = s_bit`
            u.cx(b, a); // `a = ov_t`
            // Check `T_hat_signed + T_old >= 2^127` controlled on `b = h_diff` -> flips `a` from `ov_t -> 0`:
            // Notice `T_hat_signed + T_old >= 2^127 <=> ext_sec[126] == 1 && (ext_sec[..126] + t[..126] >= 2^126)`
            // `<=> ext_sec[126] == 1 && (!ext_sec[..126]) < t[..126]`!
            u.xs(&ext_sec[..k]);
            u.clt(&[b, ext_sec[k]], &ext_sec[..k], t, a, pool);
            u.xs(&ext_sec[..k]);
            // Now `a == 0` CLEAN, `b == h_diff`, `ext_sec == T_hat_signed`!

            // 1C. Uncompute `c = T_hat_signed[126] -> 0` via exact `b = [R_126 * (small + 2^126) <= P]`!
            //     Since `a == 0` is CLEAN, use `a` as `zero_q`, `ctrl = &[r_top]`, `a_127 = [small, r_top]`!
            //     `toggle_prod_gt_p_k126` toggles `!b`, so also `cx(r_top, c)` gives `c ^= r_top ^ (r_top & !b) = r_top & b`!
            u.cx(r_top, c);
            toggle_prod_gt_p_k126(u, &[r_top], r, t, &a_b126, Some(j), a, c, pool);
            // Now `a == 0`, `b == h_diff`, `c == 0`!
        });
        sector3(e, a, b, c, v_k, j, &rows, true, Some(ASYM127_K126_0H_HDIFF_BASE + j as u16), pool);
    }
}

/// Exact `W2` inverse of `emit_w1_k126_0h_stage1`:
/// maps `(R_126, T_126, T_hat_signed[0..126], v_k = 0)` -> `(R_126, T_126, T_125, v_k = 0)`
/// and repays & clears `63230..=63237` (`h_diff[0..8]`).
fn emit_w2_k126_0h_stage1(e: &mut Emit, p: &WalkParams, d_cap: usize, poison_drop_repay: bool) {
    let k = 126usize;
    let m = 130usize;
    let r = &p.r_lanes[..m];
    let t = &p.v_lanes[..k];
    let v_k = p.v_lanes[k]; // CLEAN |0> on entry AND exit!
    let small = p.t_reg(k);
    let (a, b, c) = (r[0], r[1], r[2]);
    let pool = &p.p_lanes;

    let mut p_sec = p.clone();
    p_sec.h_lanes[0] = a;
    p_sec.h_lanes[1] = b;
    p_sec.v_lanes[k] = c;
    let ext_sec = [&small[..], &[c]].concat();
    let r_top = r[m - 1];
    let a_b126 = [&small[..], &[r_top]].concat();

    // Precompute `tbl_diff_12` for `d == 0` Step D (identical to `emit_w2_k127_2h_ex`):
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
        let slot = ASYM127_K126_0H_HDIFF_BASE + j as u16;
        let rows = e.capture_plain_conj(|u| {
            // 1. Recompute `c = T_hat_signed[126]` using clean `a == 0`!
            u.cx(r_top, c);
            toggle_prod_gt_p_k126(u, &[r_top], r, t, &a_b126, Some(j), a, c, pool);

            // 2. Compute `b = h_diff = [q_hat == q_1 + 1]` via stock Step D (`tail_difference` + `d = 0..7`)!
            //    Note: `tail_difference` and `d = 0..7` ONLY read `r[sr..m]` with `sr >= 107`, NEVER `r[0..3]`!
            {
                let fire = r[r.len() - 1];
                let bank = [&ext_sec[..], &[fire]].concat();
                toggle_en_bucket(u, fire, t, 7, end - 1, a, pool);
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
                toggle_en_bucket(u, fire, t, 7, end - 1, a, pool);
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
                toggle_en_d(u);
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
                toggle_en_d(u);
            }

            // 3. Repay `h_diff` phase for sector `j` (`Z_c(b, slot)`)!
            if !poison_drop_repay {
                u.z_c(b, slot);
            }

            // 4. Reverse `1B` + `1A` (`emit_compute_t_hat_k126_no_hmr`) -> restores `small = T_125`, `a = b = c = 0`!
            u.xs(&ext_sec[..k]);
            u.clt(&[b, ext_sec[k]], &ext_sec[..k], t, a, pool);
            u.xs(&ext_sec[..k]);
            u.cx(b, a); // `a = s_bit`
            u.cx(a, b); // `b = ov_t`
            cadd_asym_dirty_mc(u, &[a], t, &ext_sec, pool);
            u.x(r_top);
            u.x(b);
            toggle_prod_gt_p_k126(u, &[b], r, t, &ext_sec, Some(j), r_top, a, pool);
            u.x(b);
            u.x(r_top);
            u.reverse(|sub| emit_compute_t_hat_k126_no_hmr(sub, &p_sec, d_cap));
        });
        sector3(e, a, b, c, v_k, j, &rows, false, Some(slot), pool);
        e.bstore0(slot);
    }
}

/// Exact 1-clean-bit bit-by-bit common leading-zero normalization of two 126-bit coprime registers `(a, b)`
/// (where `(a[0], b[0]) != (0, 0)`): shifts `pair = interleave(a, b)` left by `clz(max(a, b))` using ONLY ONE
/// clean flag bit `f` (`0 -> 0` at every step `j = 6..=0`), with zero extra clean ancillas!
fn norm_pair_1bit_126(e: &mut Emit, a: &[u16], b: &[u16], f: u16, dpool: &[u16]) {
    assert_eq!(a.len(), 126);
    assert_eq!(b.len(), 126);
    assert!(dpool.len() >= 253, "norm_pair_1bit_126 requires >= 253 dirty wires, got {}", dpool.len());
    let mut pair = Vec::with_capacity(252);
    for i in 0..126 {
        pair.push(a[i]);
        pair.push(b[i]);
    }
    let (bank, work) = dpool.split_at(253);
    for j in (0..=6usize).rev() {
        let h = 2usize << j; // 128, 64, 32, 16, 8, 4, 2
        e.zero_test(&[], &pair[252 - h..252], f, dpool);
        e.crot_left(&[f], &pair, h, dpool);
        if h >= 64 {
            for m in 0..(252 / h) {
                e.zero_test(&[], &pair[..(m + 1) * h], f, dpool);
            }
        } else {
            let max_m = 252 / h;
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

/// Zero-ancilla `W_j` (`k = 1`, 2 sectors on `q_f = p_lanes[236]`, `t_bit = p_lanes[235]`):
/// toggles `v_k ^= (!r[129]) & P_C3a_exact(r[0..129], t[0..126], small[0..126])` (Step 2.4)!
/// Exact theorem on `{C1, C3a}` (`r[129] == 0`):
///   `C3a  <==>  R_prev < 2^130  <==>  R * small + 2^130 * t >= 2^256  <==>  R * small >= (2^126 - t) * 2^130`
/// with gap `>= 2^125 - c_p` (`4096` units at `cut = 113`). Normalized via `norm_pair_1bit_126` so `sm2[125] === 1`
/// whenever `d2[125] == 0`, guaranteeing `rem0 < sm2[113..126]` identically (0 false positives / 0 false negatives!).
fn toggle_p_c3a_k126_0h(e: &mut Emit, p: &WalkParams, r: &[u16], t: &[u16], small: &[u16], v_k: u16, _ctz_cap: usize) {
    let q_f = p.p_lanes[p.p_lanes.len() - 1];
    let t_bit = p.p_lanes[p.p_lanes.len() - 2];
    let salt = &p.p_lanes[..11];
    let pool = &p.p_lanes[11..p.p_lanes.len() - 2]; // 224 wires disjoint from salt, q_f, t_bit, r, t, small, v_k
    let pool_norm = [pool, &r[..129]].concat(); // 353 wires >= 252 for zero_test
    let z = [salt, &[q_f, r[129]], &r[..129]].concat(); // 142 wires (n = 13, m = 129, cut = 113)

    let u_fwd = |s: &mut Emit| {
        s.cneg_mod(&[], t, pool);
        norm_pair_1bit_126(s, t, small, q_f, &pool_norm);
        s.reverse(|u| decode_high(u, small, 113, &z, pool));
    };
    let u_full = |s: &mut Emit| {
        u_fwd(s);
        // Toggle `t_bit` iff `d2[125] == 0 && (d2[..125] < z[17..142] || (d2[..125] == z[17..142] && z[11..17] != 0))`:
        s.x(t[125]);
        s.clt(&[t[125]], &t[..125], &z[17..142], t_bit, pool);
        for i in 0..125 {
            s.cx(t[i], z[17 + i]);
        }
        s.zero_test(&[t[125]], &z[17..142], t_bit, pool);
        s.zero_test(&[t[125]], &z[11..142], t_bit, pool);
        for i in 0..125 {
            s.cx(t[i], z[17 + i]);
        }
        s.x(t[125]);
        s.reverse(u_fwd);
    };
    let copy_vk = |s: &mut Emit| {
        s.x(r[129]);
        s.x(q_f);
        s.mcx_dirty(&[r[129], q_f, t_bit], v_k, pool);
        s.x(q_f);
        s.x(r[129]);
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

/// Zero-ancilla `W_j` (`k = 1`, 2 sectors on `q_f = p_lanes[236]`, `t_bit = p_lanes[235]`):
/// toggles `v_k ^= (!r[129]) & h_cand & P_C3b_exact(r[0..129], t[0..126], small[0..126])` (Step 2.7)!
/// Exact theorem on `{C1, C3a, C3b, C2a}` (`r[129] == 0`):
///   `h_cand = small[125] & [t[1..126] < small[0..125]]` forces `q_1 === 1` on `C2a` and is `0` on all of `C1, C3a`;
///   on `h_cand == 1`, `C3b <==> R_prev + R_new < 2^130 <==> R * ((t - small) mod 2^126) < 2^130 * t`
/// with gap `>= 2^126 - c_p` (`4096` units at `cut = 114`). Normalized via `norm_pair_1bit_126` with `rem0 in [1024, 2047]`,
/// giving exact `P_C3b <==> t2[125] == 1 || z[16..141] < t2[..125]` (0 false positives / 0 false negatives!).
fn toggle_p_c3b_k126_0h(e: &mut Emit, p: &WalkParams, r: &[u16], t: &[u16], small: &[u16], v_k: u16, _ctz_cap: usize) {
    let q_f = p.p_lanes[p.p_lanes.len() - 1];
    let t_bit = p.p_lanes[p.p_lanes.len() - 2];
    let salt = &p.p_lanes[..10];
    let pool = &p.p_lanes[10..p.p_lanes.len() - 2]; // 225 wires
    let pool_norm = [pool, &r[..129]].concat(); // 354 wires >= 252 for zero_test
    let z = [salt, &[q_f, r[129]], &r[..129]].concat(); // 141 wires (n = 12, m = 129, cut = 114)

    let u_fwd = |s: &mut Emit| {
        s.sub_mod(t, small);
        s.cneg_mod(&[], small, pool);
        norm_pair_1bit_126(s, t, small, q_f, &pool_norm);
        s.x(q_f); // sets z[10] = 1, z[11] = r[129] = 0 -> rem0 in [1024, 2047]!
        s.reverse(|u| decode_high(u, small, 114, &z, pool));
    };
    let u_full = |s: &mut Emit| {
        u_fwd(s);
        s.cx(t[125], t_bit);
        s.x(t[125]);
        s.clt(&[t[125]], &z[16..141], &t[..125], t_bit, pool);
        s.x(t[125]);
        s.reverse(u_fwd);
    };
    let copy_vk = |s: &mut Emit| {
        s.x(r[129]);
        s.x(q_f);
        s.clt(&[r[129], q_f, small[125], t_bit], &t[1..126], &small[..125], v_k, pool);
        s.x(q_f);
        s.x(r[129]);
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

/// Purely unitary, ZERO-`Hmr`, ZERO-helper Stage 2 of `W1 k = 126 (0h)`:
/// maps `(R_126, T_126, T_hat_signed[0..126], v_k = 0, sig)` -> `(R_127[0..129], T_127[0..127], t_final[0..127], sig')`!
/// `W2 k = 126 (0h)` Stage 2 is literally `e.reverse(|sub| emit_w1_k126_0h_stage2(sub, p, ctz_cap))`!
fn emit_w1_k126_0h_stage2(e: &mut Emit, p: &WalkParams, ctz_cap: usize) {
    let k = 126usize;
    let m = 130usize;
    let r = &p.r_lanes[..m];
    let t = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let small = p.t_reg(k);
    let pool = &p.p_lanes;

    // Step 2.1: Compute `v_k = f1 & !b` (`C3` = `(1, 1)`, `C2` = `(0, 1)`, `C1` = `(0, 0)`)!
    toggle_not_b_k126_0h(e, r, t, &small, v_k, pool);

    // Step 2.2: Full 130-bit Step 3 on `C3` (`v_k == 1`, `ext = small[0..126]`):
    // leaves `C3a = (1, 0)`, `C3b = (1, 1)`, `C2 = (0, 1)`, `C1 = (0, 0)`.
    tail_field(e, v_k, r, t, &small, pool, false, false, None);
    for j in 0..k {
        e.cswap(&[v_k], t[j], small[j], pool);
    }
    e.cx(v_k, p.sig_lane);

    // Step 2.3: Exact 129-bit Step 4 on `C3b` (`[v_k == 1, r[129] == 1]`):
    // `R_new[129] === 1` (`r_top_is_one = true` in Branch 1) and `R_127[129] === 0` (`r_top_is_one = false` in Branch 2)!
    {
        let en2 = [v_k, r[m - 1]];
        e.cadd_mod(&en2, t, &small, pool);
        let t2_full = [&small[..], &[r[m - 1]]].concat();
        branch1_0h_ex_rtop(e, p, &[v_k, r[m - 1], small[0]], &r[..129], t, &t2_full, pool, 0, 0, ctz_cap, false, false, true);
        e.reverse(|sub| {
            branch1_0h_ex_rtop(sub, p, &[v_k, r[m - 1], t[0]], &r[..129], &small, t, pool, 0, 1, ctz_cap, false, true, false);
        });
        for j in 0..k {
            e.cswap(&en2, t[j], small[j], pool);
        }
        e.ccx(v_k, r[m - 1], p.sig_lane);
    }

    // Step 2.4: Clear `v_k: 1 -> 0` on `C3a` via `P_C3a` (`C1, C3a -> (0, 0)`, `C3b -> (1, 1)`, `C2 -> (0, 1)`):
    toggle_p_c3a_k126_0h(e, p, r, t, &small, v_k, ctz_cap);

    // Step 2.5: `C3b` is the ONLY state with `v_k == 1` -> `CX(v_k, r[129])` moves `C3b: (1, 1) -> (1, 0)`!
    e.cx(v_k, r[m - 1]);

    // Step 2.5b: On `{r[129] == 0}` = `{C1, C3a, C3b}`, `t < small` holds IFF `C3b`!
    // One single `clt` clears `v_k: 1 -> 0` on `C3b`, making `v_k === 0` GLOBALLY CLEAN on ALL 5 cases!
    e.x(r[m - 1]);
    e.clt(&[r[m - 1]], t, &small, v_k, pool);
    e.x(r[m - 1]);

    // Step 2.6: Now `v_k === 0` globally clean and `r[129] === 1` UNIQUELY on `C2`!
    // Copy `r[129] -> v_k` and run full 130-bit Step 3 + exact 129-bit Step 4 on `C2`!
    e.cx(r[m - 1], v_k);
    {
        let ext_c2 = [&small[..], &[v_k]].concat();
        tail_field(e, v_k, r, t, &ext_c2, pool, false, false, None);
        for j in 0..k {
            e.cswap(&[v_k], t[j], small[j], pool);
        }
        e.cx(v_k, p.sig_lane);
    }
    // Step 4 on `C2b` (`[v_k == 1, r[129] == 1]`): leaves `C2b` at `(v_k, r[129]) = (1, 1)` = `(T_127[126], t_final[126])`!
    {
        let en2 = [v_k, r[m - 1]];
        e.cadd_mod(&en2, t, &small, pool);
        let t_full = [t, &[v_k]].concat();
        let t2_full = [&small[..], &[r[m - 1]]].concat();
        branch1_0h_ex_rtop(e, p, &[v_k, r[m - 1], small[0]], &r[..129], t, &t2_full, pool, 0, 0, ctz_cap, false, true, true);
        e.reverse(|sub| {
            branch1_0h_ex_rtop(sub, p, &[v_k, r[m - 1], t[0]], &r[..129], &small, &t_full, pool, 0, 1, ctz_cap, false, true, false);
        });
        for j in 0..k {
            e.cswap(&en2, t[j], small[j], pool);
        }
        e.ccx(v_k, r[m - 1], p.sig_lane);
    }

    // Step 2.7: Restore `v_k: 0 -> 1` on `C3b` ONLY via exact `P_C3b_exact` (`C2a` has `P_f2 == 0`, `C1/C3a` have `h_cand == 0`)!
    toggle_p_c3b_k126_0h(e, p, r, t, &small, v_k, ctz_cap);
}

/// Complete `Q = 621` `W1` level `k = 126 (0h)` (`max_q <= 620`).
pub fn emit_w1_k126_0h(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize) {
    assert_eq!((p.width, p.v_lim, p.h_lanes[0]), (621, 127, NONE));
    emit_w1_k126_0h_stage1(e, p, d_cap);
    emit_w1_k126_0h_stage2(e, p, ctz_cap);
}

/// Complete `Q = 621` `W2` level `k = 126 (0h)` (`max_q <= 620`), exact inverse of `emit_w1_k126_0h`.
pub fn emit_w2_k126_0h_ex(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize, poison_drop_repay: bool) {
    assert_eq!((p.width, p.v_lim, p.h_lanes[0]), (621, 127, NONE));
    e.reverse(|sub| emit_w1_k126_0h_stage2(sub, p, ctz_cap));
    emit_w2_k126_0h_stage1(e, p, d_cap, poison_drop_repay);
}

/// Complete `Q = 621` `W1` walk (`k = 0..=126`, ending BEFORE `Hmr(t_final)`).
pub fn emit_w1_asym127_walk_621_no_tfin_hmr(e: &mut Emit, cfg: WalkConfig) {
    let p_body = asym127_level_params_621(5);
    let p_0h = asym127_level_params_621(0);
    emit_w1_asym127_k125_621(e, cfg);
    emit_w1_k126_0h(e, &p_0h, cfg.d_cap_c_for(&p_body, 126), cfg.ctz_for(&p_body, 126));
}

/// Complete `Q = 621` `W1` walk (`k = 0..=126` + 127-bit `t_final` Hmr erasure into `62552..=62678`).
pub fn emit_w1_asym127_walk_621(e: &mut Emit, cfg: WalkConfig) {
    let p_0h = asym127_level_params_621(0);
    emit_w1_asym127_walk_621_no_tfin_hmr(e, cfg);
    let t_fin = p_0h.t_reg(127);
    for j in 0..127usize {
        e.hmr(t_fin[j], 62552 + j as u16);
    }
}

/// Complete `Q = 621` `W2` walk body (`k = 126..=0`, starting AFTER `t_final` reconstruction & repayment).
pub fn emit_w2_asym127_walk_body_621_no_tfin_repay_ex(e: &mut Emit, cfg: WalkConfig, poison_drop_k126_repay: bool) {
    let p_body = asym127_level_params_621(5);
    let p_0h = asym127_level_params_621(0);
    emit_w2_k126_0h_ex(e, &p_0h, cfg.d_cap_c_for(&p_body, 126), cfg.ctz_for(&p_body, 126), poison_drop_k126_repay);
    emit_w2_asym127_k125_621_ex(e, cfg, false);
}

