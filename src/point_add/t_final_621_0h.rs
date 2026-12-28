// =================================================================================================
// `Q = 621` (`max_q <= 620`) ZERO-HELPER (`H = 0`) `t_final` RECOVERY (`M1c`)
// Included directly inside `walkpair_k5.rs` so it shares the private helper scope cleanly.
// =================================================================================================

/// Classical bit slots for Regime 2 (`t_big[126] == 1`) `t_fin[0]` & `t_fin[1]` erasures (4 sectors each).
pub const ASYM127_TFINAL_0H_R2_T0_BASE: u16 = 63240; // 63240..=63243
pub const ASYM127_TFINAL_0H_R2_T1_BASE: u16 = 63244; // 63244..=63247

/// Relay `s_cap` override for `Q = 621` `t_final` (`RELAY_S_CAP = 26`, 0/288,768 GK shift tail).
pub const Q621_TFINAL_RELAY_SCAP: Option<usize> = Some(26);

// (cout || dst126) <- dst126 + src125 (where implicit top bit src[125] === 0).
fn add_cout_const_msb0(e: &mut Emit, src125: &[u16], dst126: &[u16], cout: u16, d: &[u16]) {
    let l = src125.len();
    assert_eq!(dst126.len(), l + 1);
    e.add_cout(src125, &dst126[..l], dst126[l]);
    e.x(dst126[l]);
    e.clt(&[dst126[l]], &dst126[..l], src125, cout, d);
    e.x(dst126[l]);
}

// (cout || dst126) <- dst126 + (src125 + 2^125) (where implicit top bit src[125] === 1).
fn add_cout_const_msb1(e: &mut Emit, src125: &[u16], dst126: &[u16], cout: u16, d: &[u16]) {
    let l = src125.len();
    assert_eq!(dst126.len(), l + 1);
    // `add_cout` computes `dst[..l] += src125` and `dst[l] <- dst_old ^ c_lo`.
    // Then `cout ^= dst_new ^ (!dst_new & c_lo) == (dst_old | c_lo)`, and `dst[l]` stays flipped (`1 ^ dst_old ^ c_lo`)!
    e.add_cout(src125, &dst126[..l], dst126[l]);
    e.cx(dst126[l], cout);
    e.x(dst126[l]);
    e.clt(&[dst126[l]], &dst126[..l], src125, cout, d);
}

// `scaled_run` specialized for Regime 2 (`n = 127`, `w_lo = w[0..126]`, implicit `w[126] === 1`).
fn scaled_run_const_w_msb(e: &mut Emit, x: &[u16], w_lo: &[u16], q: u16, count: usize, low: Option<&[u16]>, d: &[u16]) {
    let a_lo = &w_lo[1..]; // 125 bits; full `a` is `[a_lo, CONST_1]` (126 bits)
    let nx = x.len();      // 127
    assert_eq!(nx, 127);
    assert_eq!(w_lo.len(), 126);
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

// `scaled_slice` specialized for Regime 2 (`n = 127`, `w_lo = w[0..126]`, implicit `w[126] === 1`).
fn scaled_slice_const_w_msb(e: &mut Emit, x: &[u16], w_lo: &[u16], u: &[u16], upper: bool, f: u16, d: &[u16]) {
    let n = x.len();
    assert_eq!(n, 127);
    assert_eq!(w_lo.len(), 126);
    let lo = if upper { &x[31..n - 33] } else { &x[31..95] };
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
    e.cge(&[x[126]], &x[..126], w_lo, f, d);
    csub_asym_dirty_mc(e, &[f], w_lo, x, d);
    e.cx(f, x[126]);
    borrow(e, false);
}

// `scaled_poly` specialized for Regime 2 (`n = 127`, `w_lo = w[0..126]`, implicit `w[126] === 1`).
fn scaled_poly_const_w_msb(e: &mut Emit, x: &[u16], w_lo: &[u16], u: &[u16], q: u16, d: &[u16]) {
    let n = x.len();
    assert_eq!(n, 127);
    assert_eq!(w_lo.len(), 126);
    for i in 64..n {
        e.cx(u[i], x[i - 33]);
    }
    let mut prev = 320usize;
    for (k, j, neg) in [
        (0, 256, false), (64, 32, true), (64, 10, true), (64, 6, false),
        (64, 4, true), (64, 0, true), (0, 32, true), (0, 10, true),
        (0, 6, false), (0, 4, true), (0, 0, true),
    ] {
        scaled_run_const_w_msb(e, x, w_lo, q, prev - (k + j), None, d);
        let term = |s: &mut Emit| scaled_slice_const_w_msb(s, x, w_lo, u, k == 64, q, d);
        if neg { e.reverse(term); } else { term(e); }
        prev = k + j;
    }
    let low = |s: &mut Emit| {
        for i in (0..30).rev() {
            s.cadd_const_u64(&[u[i]], &u[i + 1..31], ((1u64 << 30) - 489) & ((1u64 << (30 - i)) - 1), d);
        }
    };
    low(e);
    e.reverse(|s| scaled_run_const_w_msb(s, x, w_lo, q, 31, Some(&u[..31]), d));
    e.reverse(low);
}

/// Multi-Hmr variant of `sector_body`: maps `OP_HMR(x, idx)` -> `e.hmr(x, hmr_slots[idx])`.
fn sector_body_multi_hmr(e: &mut Emit, a: u16, b: u16, g: u16, rows: &[Row], hmr_slots: &[u16]) {
    let mut plain = false;
    for &[op, x, y, z] in rows {
        if op == OP_BIT_STORE0 {
            if x == NONE - 1 { plain = !plain; }
            continue;
        }
        assert!(x != g && y != g && z != g, "sector_body_multi_hmr: touches flag g={g}");
        if plain {
            e.push([op, x, y, z]);
            continue;
        }
        match op {
            OP_X => e.cx(g, x),
            OP_CX => e.ccx(g, x, y),
            OP_CCX | OP_CZ => {
                let mut q = 256u16;
                while q == x || q == y || q == z || q == g || q == a || q == b { q += 1; }
                for _ in 0..2 {
                    e.ccx(g, x, q);
                    if op == OP_CCX { e.ccx(q, y, z); } else { e.cz_c(q, y, z); }
                }
            }
            OP_HMR => e.hmr(x, hmr_slots[y as usize]),
            OP_Z => e.cz_c(g, x, hmr_slots[y as usize]),
            _ => panic!("unexpected sector_body_multi_hmr op {op}"),
        }
    }
    assert!(!plain);
}

/// Zero-ancilla multi-controlled `Z_c(all(ctrls), slot)` using a single dirty wire `tmp`:
/// applies phase `(-1)^{bit(slot) * all(ctrls)}` leaving `tmp` and all controls unchanged.
fn emit_zc_mc_dirty(e: &mut Emit, ctrls: &[u16], slot: u16, tmp: u16, dpool: &[u16]) {
    e.z_c(tmp, slot);
    e.mcx_dirty(ctrls, tmp, dpool);
    e.z_c(tmp, slot);
    e.mcx_dirty(ctrls, tmp, dpool);
}

/// `add_at_58` variant for `m_virt` where `m_virt[0]` is NOT read and `mt = m_virt[n-1]` gates the odd/top condition.
fn add_at_58_mt(e: &mut Emit, m_virt: &[u16], d_lo: &[u16], h1: u16, h0: u16, dp_rest: &[u16]) {
    let mt = m_virt[m_virt.len() - 1];
    let upper = &d_lo[58..];
    e.cinc_dirty(&[mt], upper, dp_rest);
    e.zero_test(&[mt], upper, h1, dp_rest);
    e.zero_test(&[mt], upper, h0, dp_rest);
    e.zero_test(&[mt, h1], upper, h0, dp_rest);
    reduce_odd(e, m_virt, d_lo, h1, h0, dp_rest);
    e.zero_test(&[mt], upper, h0, dp_rest);
    e.zero_test(&[mt, h1], upper, h0, dp_rest);
}

/// `slice_odd` specialized for constant `bit === 1` (`start = 0`), avoiding duplicate control with `mt`.
fn slice_odd_const1(e: &mut Emit, a: &[u16], d: &[u16], h: u16, m: &[u16], q: u16, pool: &[u16]) {
    let hi = &d[a.len()..];
    let mt = m[m.len() - 1];
    let (pad, p) = pool.split_at(hi.len());
    let full = [a, pad].concat();
    e.reverse(|v| v.cadd_cout_sel2(&[], mt, pad, hi, h, q, p));
    e.cadd_cout_sel2(&[], mt, &full, d, h, q, p);
    reduce_odd(e, m, d, h, q, pool);
    e.xs(hi);
    let tap = |s: &mut Emit, last: &[u16]| {
        let c = [hi, last].concat();
        let n = c.len();
        let d_t = &pool[..n - 1];
        for pass in 0..2 {
            if pass == 0 {
                s.cx(c[0], d_t[0]);
                s.mcx_dirty(&[c[0], mt, h], d_t[0], &pool[n..]);
            }
            for i in 1..n - 1 { s.ccx(d_t[i - 1], c[i], d_t[i]); }
            s.ccx(d_t[n - 2], c[n - 1], q);
            for i in (1..n - 1).rev() { s.ccx(d_t[i - 1], c[i], d_t[i]); }
            if pass == 0 {
                s.mcx_dirty(&[c[0], mt, h], d_t[0], &pool[n..]);
                s.cx(c[0], d_t[0]);
            }
        }
    };
    let k = a.len() - 1;
    let chain = |s: &mut Emit| {
        s.xs(&d[..=k]);
        for i in 1..=k { s.cx(a[i], d[i]); }
        for i in (1..k).rev() { s.cx(a[i], a[i + 1]); }
        for i in 0..k { s.ccx(d[i], a[i], a[i + 1]); }
    };
    tap(e, &a[k..]);
    chain(e);
    tap(e, &[d[k], a[k]]);
    e.reverse(chain);
    e.xs(hi);
}

/// `reduce_r_sh0` for `n = 127, r_reg.len() = 129`, using implicit `V[0] === 1` and `V[126] === 1` (gated on `m_top`).
/// NEVER reads `t_big[0]` or `t_big[126]`, reading only `v_mid = &t_big[1..126]` (125 bits)!
fn reduce_r_sh0_odd_msb1(
    e: &mut Emit,
    r_reg: &[u16],
    v_mid: &[u16],
    m_top: u16,
    h0: u16,
    dp: &[u16],
) {
    assert_eq!(r_reg.len(), 129);
    assert_eq!(v_mid.len(), 125);
    let n = 127usize;
    let extra = 2usize;
    for s in (0..=extra).rev() {
        let scr = if s == extra { h0 } else { r_reg[n + s] };
        let hi = r_reg[n - 1 + s];
        let x_lo = r_reg[s];
        let x_mid = &r_reg[s + 1..n - 1 + s]; // 125 bits
        // `[x_lo, x_mid] >= [1, v_mid]` iff `(x_lo == 1 && x_mid >= v_mid) || (x_lo == 0 && v_mid < x_mid)`:
        e.cge(&[m_top, hi, x_lo], x_mid, v_mid, scr, dp);
        e.x(x_lo);
        e.clt(&[m_top, hi, x_lo], v_mid, x_mid, scr, dp);
        e.x(x_lo);
        // Subtract `[1, v_mid, 1]` from `r_reg[s..n + s]` controlled on `[m_top, scr]`:
        e.cdec_dirty(&[m_top, scr], &r_reg[s..n + s], dp);
        csub_asym_dirty_mc(e, &[m_top, scr], v_mid, &r_reg[s + 1..n + s], dp);
        e.ccx(m_top, scr, hi);
    }
}

/// `add_mod_full` specialized for Regime 2 `V` odd (`n = 127, n_r = 129, sh === 0`):
/// `m_virt = [dummy_unused, t_big[1..126], mt]` — NEVER reads `m_virt[0]` (`t_big[0]`)!
/// `t_vec` has length 127: `t_vec[2..127] = T_top` (`t_vec[0]` and `t_vec[1]` are NEVER read!).
/// If `t1_is_one` is true, injects constant `b_1 = 1` at bit position `1`; otherwise `b_1 = 0`.
/// Forward computes `(D_0 + P - R * T_known) mod V`; reverse computes `(D_0 - P + R * T_known) mod V`.
#[allow(clippy::too_many_arguments)]
fn add_mod_full_sh0_n127_mt(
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
    assert_eq!(r_reg.len(), 129);
    assert_eq!(m_virt.len(), 127);
    assert_eq!(t_vec.len(), 127);
    assert_eq!(d_lo.len(), 126);
    let mt = m_virt[126];
    let mut base_pool = Vec::with_capacity(dp_add.len() + 99 + 97);
    base_pool.extend_from_slice(dp_add);
    base_pool.extend_from_slice(&r_reg[..99]);
    base_pool.extend_from_slice(&t_vec[2..99]);
    let dp_1 = make_dirty(&base_pool, &[], &[&[h0, h1, mt], d_lo, m_virt]);

    e.reverse(|s| odd_run(s, d_lo, h1, m_virt, h0, dp_add, 198));
    add_at_58_mt(e, m_virt, d_lo, h1, h0, dp_add);
    e.reverse(|sub| terminal_high_product(sub, r_reg, t_vec, m_virt, d_lo, h1, h0, dp_add));
    for p_idx in (0..198usize).rev() {
        if p_idx > 130 { continue; }
        if p_idx == 130 {
            odd_run(e, d_lo, h1, m_virt, h0, dp_add, 68);
        } else {
            single_odd(e, d_lo, h1, m_virt, h0, dp_add);
        }
        if p_idx == 32 || p_idx == 10 || p_idx == 4 || p_idx == 0 {
            e.reverse(|sub| unit_odd(sub, &[], d_lo, h1, m_virt, h0, &dp_1));
        } else if p_idx == 6 {
            unit_odd(e, &[], d_lo, h1, m_virt, h0, &dp_1);
        }
        if (101..=130).contains(&p_idx) {
            let j = p_idx - 2; // j in 99..=128
            e.reverse(|s| slice_odd(s, r_reg[j], 0, &t_vec[2..99], d_lo, h1, m_virt, h0, dp_add));
        }
        if t1_is_one {
            if (100..=129).contains(&p_idx) {
                let j = p_idx - 1; // j in 99..=128: term r_reg[j] * 1 * 2^{j+1}
                e.reverse(|sub| unit_odd(sub, &[r_reg[j]], d_lo, h1, m_virt, h0, &dp_1));
            }
            if p_idx == 1 {
                e.reverse(|s| slice_odd_const1(s, &r_reg[..99], d_lo, h1, m_virt, h0, dp_add));
            }
        }
        if (2..=126).contains(&p_idx) {
            e.reverse(|s| slice_odd(s, t_vec[p_idx], 0, &r_reg[..99], d_lo, h1, m_virt, h0, dp_add));
        }
    }
}

/// `add_mod_full` specialized for Regime 2 `2 || V` (`v_half_virt = [t_big[1..126], g_2divv]`, `n = 126, n_r = 129, sh === 0`):
/// Forward computes `(D_0 + P - R * (T_top + 1)) mod V' = (D_0 + b_1 * (2 * R mod V')) mod V'`.
/// Uses `v_half_virt[0]` (`t_big[1] === 1` on `2 || V`) as implicit `b_0 = 1`, so `t_out[0]` is NEVER read!
#[allow(clippy::too_many_arguments)]
fn add_mod_full_sh0_2divv(
    e: &mut Emit,
    r_reg: &[u16],
    v_half_virt: &[u16],
    t_vec: &[u16],
    d_lo: &[u16],
    h0: u16,
    h1: u16,
    dp_add: &[u16],
) {
    assert_eq!(r_reg.len(), 129);
    assert_eq!(v_half_virt.len(), 126);
    assert_eq!(t_vec.len(), 127);
    assert_eq!(d_lo.len(), 125);
    let mut base_pool = Vec::with_capacity(dp_add.len() + 99 + 97);
    base_pool.extend_from_slice(dp_add);
    base_pool.extend_from_slice(&r_reg[..99]);
    base_pool.extend_from_slice(&t_vec[2..99]);
    let dp_1 = make_dirty(&base_pool, &[], &[&[h0, h1, v_half_virt[125]], d_lo, v_half_virt]);

    e.reverse(|s| odd_run(s, d_lo, h1, v_half_virt, h0, dp_add, 198));
    add_at_58(e, v_half_virt, d_lo, h1, h0, dp_add);
    e.reverse(|sub| terminal_high_product_ex(sub, r_reg, &t_vec[..126], v_half_virt, d_lo, h1, h0, dp_add, Some(t_vec[126])));
    for p_idx in (0..198usize).rev() {
        if p_idx > 130 { continue; }
        if p_idx == 130 {
            odd_run(e, d_lo, h1, v_half_virt, h0, dp_add, 68);
        } else {
            single_odd(e, d_lo, h1, v_half_virt, h0, dp_add);
        }
        if p_idx == 32 || p_idx == 10 || p_idx == 4 || p_idx == 0 {
            e.reverse(|sub| unit_odd(sub, &[], d_lo, h1, v_half_virt, h0, &dp_1));
        } else if p_idx == 6 {
            unit_odd(e, &[], d_lo, h1, v_half_virt, h0, &dp_1);
        }
        if (101..=130).contains(&p_idx) {
            let j = p_idx - 2; // j in 99..=128
            e.reverse(|s| slice_odd(s, r_reg[j], 0, &t_vec[2..99], d_lo, h1, v_half_virt, h0, dp_add));
        }
        if (99..=128).contains(&p_idx) {
            e.reverse(|sub| unit_odd(sub, &[r_reg[p_idx]], d_lo, h1, v_half_virt, h0, &dp_1));
        }
        if (2..=126).contains(&p_idx) {
            e.reverse(|s| slice_odd(s, t_vec[p_idx], 0, &r_reg[..99], d_lo, h1, v_half_virt, h0, dp_add));
        }
        if p_idx == 0 {
            e.reverse(|s| slice_odd(s, v_half_virt[0], 0, &r_reg[..99], d_lo, h1, v_half_virt, h0, dp_add));
        }
    }
}

/// Zero-ancilla in-place modular doubling: maps `r in [0, m)` to `(2 * r) mod m` for odd `m` (`m[0] === 1`).
fn double_mod_odd_inplace(e: &mut Emit, r: &[u16], m: &[u16], dp: &[u16]) {
    let n = r.len();
    assert_eq!(m.len(), n);
    e.crot_left(&[], r, 1, dp);
    // For r_orig < m < 2^n, whenever top = r[0] == 1 we strictly have r[1..n] < m[1..n],
    // so uncontrolled `clt(m[1..n] < r[1..n] -> r[0])` sets r[0] = [2 * r_orig >= m] with ZERO ctrl/tgt collision!
    e.clt(&[], &m[1..n], &r[1..n], r[0], dp);
    e.csub_mod(&[r[0]], &m[1..n], &r[1..n], dp);
    e.cdec_dirty(&[r[0]], &r[1..n], dp);
}

/// Exact reversible modular step `d127 <- (d127 - r0) mod V` for odd `V = 2 * v_hi + 1` (`v_hi` = 126 bits),
/// leaving borrow `w = [d_orig < r0]` in clean `|0>` scratch `w` (uncomputed by `reverse(step_mod_sh0_keep_w)`).
fn step_mod_sh0_keep_w(e: &mut Emit, d127: &[u16], r0: &[u16], v_mid: &[u16], w: u16, dp: &[u16]) {
    assert_eq!(d127.len(), 127);
    assert_eq!(r0.len(), 127);
    assert_eq!(v_mid.len(), 125);
    e.sub_mod(r0, d127);
    e.xs(d127);
    e.clt(&[], d127, r0, w, dp);
    e.xs(d127);
    e.cinc_dirty(&[w], d127, dp);
    // Add `v_hi = [v_mid, CONST_1]` into `d127[1..127]` (note `cadd_asym_dirty_mc` / `cadd_mod` with carry into d127[126]):
    e.reverse(|s| csub_asym_dirty_mc(s, &[w], v_mid, &d127[1..127], dp));
    e.cx(w, d127[126]);
}

/// Exact reversible modular step `d127 <- (d127 - r0) mod V` for odd `V = [1, v_mid, 1]` (`v_mid` = 125 bits),
/// using clean `|0>` scratch `w` (returned clean `|0>` on exit!). NEVER reads `t_big[0]` or `t_big[126]` or `g`!
fn step_mod_sh0_w(e: &mut Emit, d127: &[u16], r0: &[u16], v_mid: &[u16], w: u16, dp: &[u16]) {
    step_mod_sh0_keep_w(e, d127, r0, v_mid, w, dp);
    // Uncompute w = [d_next + r0 >= V] (with implicit V[0] === 1 and V[126] === 1):
    e.add_mod(r0, d127);
    e.clt(&[], d127, r0, w, dp);
    e.cge(&[d127[126], d127[0]], &d127[1..126], v_mid, w, dp);
    e.x(d127[0]);
    e.clt(&[d127[126], d127[0]], v_mid, &d127[1..126], w, dp);
    e.x(d127[0]);
    e.sub_mod(r0, d127);
}

// In-place helpers for 6-bit linear-mask readout `X(D)` (implicit `V[0] === 1`, `V[126] === 1`, `v_mid` = 125 bits!).
fn step_b_dt_hi(e: &mut Emit, d0: u16, d_hi: &[u16], r_odd: u16, r_hi: &[u16], v_mid: &[u16], dp: &[u16]) {
    assert_eq!(v_mid.len(), 125);
    e.cadd_mod(&[d0], r_hi, d_hi, dp);
    e.cinc_dirty(&[d0, r_odd], d_hi, dp);
    e.x(r_odd);
    csub_asym_dirty_mc(e, &[d0, r_odd], v_mid, d_hi, dp);
    e.ccx(d0, r_odd, d_hi[125]);
    e.x(r_odd);
}

fn step_d_ue_hi(e: &mut Emit, r_odd: u16, r_hi: &[u16], v_mid: &[u16], dp: &[u16]) {
    assert_eq!(v_mid.len(), 125);
    for &q in r_hi { e.cx(r_odd, q); }
    e.cinc_dirty(&[r_odd], r_hi, dp);
    e.reverse(|s| csub_asym_dirty_mc(s, &[r_odd], v_mid, r_hi, dp));
    e.cx(r_odd, r_hi[125]);
}

fn step_e_dh_hi2(e: &mut Emit, d_hi: &[u16], r_odd: u16, r_hi: &[u16], v_mid: &[u16], dp: &[u16]) {
    let x1 = d_hi[0];
    e.cadd_mod(&[x1], &r_hi[..125], &d_hi[1..126], dp);
    e.cinc_dirty(&[x1, r_odd], &d_hi[1..126], dp);
    e.x(r_odd);
    e.csub_mod(&[x1, r_odd], v_mid, &d_hi[1..126], dp);
    e.x(r_odd);
}

/// Exact zero-ancilla O(N log N) in-place multiplication `x <- 3*x mod 2^n` using dirty scratch `dp`.
/// Identity for `x = x_lo + 2^m x_hi` and arbitrary dirty `d` (width `m`):
///   1) `x_hi <- 3*x_hi mod 2^{n-m}`
///   2) `w = d || x_hi`: `w += x_lo`; `w += 2*x_lo`  =>  `w = d + 3*x_lo + 2^m*(3*x_hi) mod 2^n`
///   3) `x_lo <- r = 3*x_lo mod 2^m`
///   4) `w -= r`  =>  `d` restored verbatim, `x_hi = 3*x_hi + floor(3*x_lo / 2^m) mod 2^{n-m}`!
fn mul3_mod2n_dirty(e: &mut Emit, x: &[u16], dp: &[u16]) {
    let n = x.len();
    if n <= 8 {
        for i in (0..n.saturating_sub(1)).rev() {
            e.cinc_dirty(&[x[i]], &x[i + 1..n], dp);
        }
        return;
    }
    let m = n / 2;
    let (x_lo, x_hi) = x.split_at(m);
    assert!(dp.len() >= m + 1 + (n - m) + 4, "mul3_mod2n_dirty: dp={} too small for n={}", dp.len(), n);
    let d = &dp[..m];
    let rest = &dp[m + 1..];
    mul3_mod2n_dirty(e, x_hi, dp);
    let mut w = Vec::with_capacity(n);
    w.extend_from_slice(d);
    w.extend_from_slice(x_hi);
    cadd_asym_dirty_mc(e, &[], x_lo, &w, &dp[m..]);
    cadd_asym_dirty_mc(e, &[], x_lo, &w[1..], &dp[m..]);
    mul3_mod2n_dirty(e, x_lo, rest);
    csub_asym_dirty_mc(e, &[], x_lo, &w, &dp[m..]);
}

/// `step_f_usum_hi` with implicit `V[0] === 1` and `V[126] === 1` (`v_mid = t_big[1..126]`, len 125).
fn step_f_usum_hi_odd(e: &mut Emit, r_odd: u16, r_hi: &[u16], v_mid: &[u16], dp: &[u16]) {
    assert_eq!(v_mid.len(), 125);
    mul3_mod2n_dirty(e, r_hi, dp);
    e.xs(r_hi);
    e.cinc_dirty(&[], r_hi, dp);
    // If r_odd == 0: add `V[0..126] = 2 * v_mid + 1`:
    e.x(r_odd);
    e.cinc_dirty(&[r_odd], r_hi, dp);
    e.cadd_mod(&[r_odd], v_mid, &r_hi[1..126], dp);
    e.x(r_odd);
    // If r_odd == 1: add `v_hi - 1 = [v_mid, 1] - 1`:
    e.reverse(|s| csub_asym_dirty_mc(s, &[r_odd], v_mid, r_hi, dp));
    e.cx(r_odd, r_hi[125]);
    e.cdec_dirty(&[r_odd], r_hi, dp);
}

/// Evaluates `dst ^= all(ctrls) & X_j(d127, r0, V)` (`V = 2 * v_hi + 1`) for `j in 0..6`, restoring `(d127, r0)`.
fn eval_x_bit_sh0(
    e: &mut Emit,
    j: usize,
    ctrls: &[u16],
    d127: &[u16],
    r0: &[u16],
    v_hi: &[u16],
    dst: u16,
    dp: &[u16],
) {
    let d0 = d127[0];
    let d_hi = &d127[1..127];
    let r_odd = r0[0];
    let r_hi = &r0[1..127];
    match j {
        0 => {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(d0);
            e.mcx_dirty(&cc, dst, dp);
        }
        1 => {
            step_b_dt_hi(e, d0, d_hi, r_odd, r_hi, v_hi, dp);
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(d_hi[0]);
            e.mcx_dirty(&cc, dst, dp);
            e.reverse(|s| step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_hi, dp));
        }
        2 => {
            step_b_dt_hi(e, d0, d_hi, r_odd, r_hi, v_hi, dp);
            step_d_ue_hi(e, r_odd, r_hi, v_hi, dp);
            xor_first_one_dirty(e, ctrls, r_hi, d_hi, dst, dp);
            e.reverse(|s| step_d_ue_hi(s, r_odd, r_hi, v_hi, dp));
            e.reverse(|s| step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_hi, dp));
        }
        3 => {
            step_b_dt_hi(e, d0, d_hi, r_odd, r_hi, v_hi, dp);
            step_d_ue_hi(e, r_odd, r_hi, v_hi, dp);
            xor_first_one_dirty(e, ctrls, &r_hi[..125], &d_hi[1..126], dst, dp);
            e.reverse(|s| step_d_ue_hi(s, r_odd, r_hi, v_hi, dp));
            e.reverse(|s| step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_hi, dp));
        }
        4 => {
            step_b_dt_hi(e, d0, d_hi, r_odd, r_hi, v_hi, dp);
            step_e_dh_hi2(e, d_hi, r_odd, r_hi, v_hi, dp);
            step_d_ue_hi(e, r_odd, r_hi, v_hi, dp);
            xor_first_one_dirty(e, ctrls, &r_hi[1..126], &d_hi[1..126], dst, dp);
            e.reverse(|s| step_d_ue_hi(s, r_odd, r_hi, v_hi, dp));
            e.reverse(|s| step_e_dh_hi2(s, d_hi, r_odd, r_hi, v_hi, dp));
            e.reverse(|s| step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_hi, dp));
        }
        5 => {
            step_f_usum_hi_odd(e, r_odd, r_hi, v_hi, dp);
            xor_first_one_dirty(e, ctrls, r_hi, d_hi, dst, dp);
            e.reverse(|s| step_f_usum_hi_odd(s, r_odd, r_hi, v_hi, dp));
        }
        _ => unreachable!(),
    }
}

/// Evaluates `dst ^= en & (l6 . X(d127, r0, V))` (`V = 2 * v_hi + 1`) in a single fused pass over `X_0, X_1, X_2, X_3, X_5`.
/// Note: `alpha_1[4] === 0` identically across all inputs, so `X_4` cancels identically between Pass 1 and Pass 2 and is omitted!
fn eval_dot_l_x_sh0(
    e: &mut Emit,
    en: u16,
    l6: &[u16],
    d127: &[u16],
    r0: &[u16],
    v_hi: &[u16],
    dst: u16,
    dp: &[u16],
) {
    assert_eq!(l6.len(), 6);
    let d0 = d127[0];
    let d_hi = &d127[1..127];
    let r_odd = r0[0];
    let r_hi = &r0[1..127];

    e.mcx_dirty(&[en, l6[0], d0], dst, dp);
    step_f_usum_hi_odd(e, r_odd, r_hi, v_hi, dp);
    xor_first_one_dirty(e, &[en, l6[5]], r_hi, d_hi, dst, dp);
    e.reverse(|s| step_f_usum_hi_odd(s, r_odd, r_hi, v_hi, dp));
    step_b_dt_hi(e, d0, d_hi, r_odd, r_hi, v_hi, dp);
    e.mcx_dirty(&[en, l6[1], d_hi[0]], dst, dp);
    step_d_ue_hi(e, r_odd, r_hi, v_hi, dp);
    xor_first_one_dirty(e, &[en, l6[2]], r_hi, d_hi, dst, dp);
    xor_first_one_dirty(e, &[en, l6[3]], &r_hi[..125], &d_hi[1..126], dst, dp);
    e.reverse(|s| step_d_ue_hi(s, r_odd, r_hi, v_hi, dp));
    e.reverse(|s| step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_hi, dp));
}

const E_LIST_2BIT: [(usize, usize); 13] = [
    (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 1), (2, 2), (2, 3), (2, 4), (2, 5),
    (3, 2), (3, 3), (3, 4),
];

// Exact 11-group cost-sorted Möbius ANF table for `alpha_1` ONLY (320 Gray steps, ZERO `X_4` calls,
// predicates ordered cheapest -> bit 0; verified 10,000/10,000 in `test_anf_a1_only.py`).
const ANF_GROUPS_A1_ONLY: &[(i8, &[u8], &[(u8, u8)])] = &[
    // A1_G1_000_001_010
    (-1, &[0, 1, 2, 5, 13], &[(0, 3), (1, 3), (2, 0), (2, 3), (3, 0), (3, 3), (4, 0), (5, 0), (8, 2), (9, 2), (10, 2), (11, 2), (28, 0), (29, 0), (30, 0), (31, 0)]),
    // A1_G2_001_e33
    (-1, &[0, 1, 2, 14], &[(12, 0), (13, 0), (14, 0), (15, 0)]),
    // A1_G3_100_a
    (-1, &[0, 1, 2, 4, 5], &[(1, 2), (1, 3), (3, 2), (3, 3), (5, 2), (5, 3), (7, 2), (7, 3), (9, 0), (11, 0), (13, 0), (15, 0), (17, 0), (17, 2), (19, 0), (19, 2), (21, 0), (21, 2), (23, 0), (23, 2), (25, 0), (27, 0), (29, 0), (31, 0)]),
    // A1_G4_100_b
    (-1, &[0, 1, 2, 4, 10], &[(17, 2), (19, 2), (21, 2), (23, 2), (25, 0), (27, 0), (29, 0), (31, 0)]),
    // A1_G5_101_ke0_a
    (0, &[0, 1, 2, 4, 7], &[(5, 2), (5, 5), (7, 2), (7, 5), (13, 0), (15, 0), (21, 0), (21, 2), (23, 0), (23, 2), (29, 0), (31, 0)]),
    // A1_G6_101_ke0_b
    (0, &[0, 1, 2, 4, 12], &[(21, 2), (23, 2), (29, 0), (31, 0)]),
    // A1_G7_101_ke1_a
    (1, &[0, 1, 2, 7, 13], &[(5, 2), (5, 5), (7, 2), (7, 5), (13, 0), (15, 0), (21, 5), (23, 5), (29, 0), (31, 0)]),
    // A1_G8_110_011_111_ke0_a
    (0, &[0, 1, 3, 2, 12], &[(3, 1), (3, 5), (7, 0), (11, 5), (19, 1), (23, 0), (26, 0), (27, 0), (27, 1), (31, 0)]),
    // A1_G9_110_011_ke0_b
    (0, &[0, 1, 2, 8, 7], &[(6, 0), (6, 5), (7, 0), (7, 5), (19, 0), (22, 1), (23, 0), (23, 1), (30, 0), (31, 0)]),
    // A1_G10_111_110_011_ke1
    (1, &[0, 1, 3, 2, 8], &[(3, 1), (7, 0), (10, 0), (10, 1), (11, 0), (11, 1), (26, 0), (27, 0)]),
    // A1_G11_101_ke1_e12
    (1, &[0, 1, 2, 4], &[(13, 0), (15, 0)]),
];

/// Exact involution XORing `alpha_1[0..6]` (linear mask for bit `b_1`) into dirty `l1[0..6]`.
/// Uses `h0` (`a`) for `reduce_r_sh0_odd_msb1` and `w_scr` (`t_big[0]`) for `step_mod_sh0_{w,keep_w}`,
/// and `v_hi = [t_big[1..126], g]` (`g === 1` on active sector).
#[allow(clippy::too_many_arguments)]
fn xor_alpha1_into_l_sh0(
    e: &mut Emit,
    r_reg: &[u16],
    v_mid: &[u16],
    v_hi: &[u16],
    g: u16,
    d127: &[u16],
    h0: u16,
    w_scr: u16,
    l1: &[u16],
    m5: &[u16],
    dp_work: &[u16],
) {
    assert_eq!(l1.len(), 6);
    assert_eq!(m5.len(), 5);
    let r0 = &r_reg[0..127];

    let _ = (v_hi, w_scr);
    reduce_r_sh0_odd_msb1(e, r_reg, v_mid, g, h0, dp_work);
    // Flip `g`: on active states (`g == 1`), `g` is now CLEAN |0> and NEVER read by v_mid helpers,
    // so `g` serves cleanly as `w_scr` disjoint from `h0` (which holds `q[2]` during the Gray loop)!
    e.x(g);

    // 2-block 3-colored fusion over `ANF_GROUPS_A1_ONLY`:
    //   Block 1 (`[0, 1, 2, A, B]`): `A = {4, 13, 3, 14}`, `B = {5, 10, 7, 12}` -> covers G1,G2,G3,G4,G5,G6,G7,G8,G11!
    //   Block 2 (`[0, 1, 2, C, 8]`): `C = {3, 7}`, `8` -> covers G9,G10!
    // Cuts 11 separate 5-bit Gray loops (168 p0, 84 p1, 42 p2, 42 expensive preds) down to 2 fused loops!
    assert!(dp_work.len() >= 142);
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
    let d0 = d127[0];
    let d_hi = &d127[1..127];
    let r_odd = r0[0];
    let r_hi = &r0[1..127];

    let toggle_012 = |s: &mut Emit, idx: usize, dst: u16| {
        if idx == 0 {
            s.cx(r0[0], dst);
            s.clt(&[], d127, r0, dst, dp_in);
        } else {
            for _ in 0..(idx - 1) {
                step_mod_sh0_w(s, d127, r0, v_mid, g, dp_in);
            }
            step_mod_sh0_keep_w(s, d127, r0, v_mid, g, dp_in);
            s.cx(r0[0], dst);
            s.clt(&[], d127, r0, dst, dp_in);
            s.reverse(|v| step_mod_sh0_keep_w(v, d127, r0, v_mid, g, dp_in));
            for _ in 0..(idx - 1) {
                s.reverse(|v| step_mod_sh0_w(v, d127, r0, v_mid, g, dp_in));
            }
        }
    };

    // Fused Color A = {3:(1,1), 4:(1,2), 13:(3,2), 14:(3,3)} -> [m_a3, m_a4, m_a13, m_a14] in ONE c=0..3 pass!
    let toggle_color_a = |s: &mut Emit| {
        // c = 0: X_1 -> m_a3, X_2 -> (m_a4, m_a13), X_3 -> m_a14
        step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        s.cx(d_hi[0], m_a3);
        step_d_ue_hi(s, r_odd, r_hi, v_mid, dp_in);
        s.cx(m_a4, m_a13);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_a4, dp_in);
        s.cx(m_a4, m_a13);
        xor_first_one_dirty(s, &[], &r_hi[..125], &d_hi[1..126], m_a14, dp_in);
        s.reverse(|v| step_d_ue_hi(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        // c = 0 -> 1
        step_mod_sh0_w(s, d127, r0, v_mid, g, dp_in);
        // c = 1: X_1 -> m_a3, X_2 -> m_a4
        step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        s.cx(d_hi[0], m_a3);
        step_d_ue_hi(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_a4, dp_in);
        s.reverse(|v| step_d_ue_hi(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        // c = 1 -> 2 -> 3
        step_mod_sh0_w(s, d127, r0, v_mid, g, dp_in);
        step_mod_sh0_keep_w(s, d127, r0, v_mid, g, dp_in);
        // c = 3: X_2 -> m_a13, X_3 -> m_a14
        step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        step_d_ue_hi(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_a13, dp_in);
        xor_first_one_dirty(s, &[], &r_hi[..125], &d_hi[1..126], m_a14, dp_in);
        s.reverse(|v| step_d_ue_hi(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        // Unwind c = 3 -> 2 -> 1 -> 0
        s.reverse(|v| step_mod_sh0_keep_w(v, d127, r0, v_mid, g, dp_in));
        s.reverse(|v| step_mod_sh0_w(v, d127, r0, v_mid, g, dp_in));
        s.reverse(|v| step_mod_sh0_w(v, d127, r0, v_mid, g, dp_in));
    };

    // Fused Color B = {5:(1,3), 10:(2,3), 7:(1,5), 12:(2,5)} -> [m_b5, m_b10, m_b7, m_b12] in ONE c=0..2 pass!
    let toggle_color_b = |s: &mut Emit| {
        // c = 0: X_5 -> (m_b7, m_b12), X_3 -> (m_b5, m_b10)
        step_f_usum_hi_odd(s, r_odd, r_hi, v_mid, dp_in);
        s.cx(m_b7, m_b12);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_b7, dp_in);
        s.cx(m_b7, m_b12);
        s.reverse(|v| step_f_usum_hi_odd(v, r_odd, r_hi, v_mid, dp_in));
        step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        step_d_ue_hi(s, r_odd, r_hi, v_mid, dp_in);
        s.cx(m_b5, m_b10);
        xor_first_one_dirty(s, &[], &r_hi[..125], &d_hi[1..126], m_b5, dp_in);
        s.cx(m_b5, m_b10);
        s.reverse(|v| step_d_ue_hi(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        // c = 0 -> 1
        step_mod_sh0_w(s, d127, r0, v_mid, g, dp_in);
        // c = 1: X_5 -> m_b7, X_3 -> m_b5
        step_f_usum_hi_odd(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_b7, dp_in);
        s.reverse(|v| step_f_usum_hi_odd(v, r_odd, r_hi, v_mid, dp_in));
        step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        step_d_ue_hi(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], &r_hi[..125], &d_hi[1..126], m_b5, dp_in);
        s.reverse(|v| step_d_ue_hi(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        // c = 1 -> 2
        step_mod_sh0_keep_w(s, d127, r0, v_mid, g, dp_in);
        // c = 2: X_5 -> m_b12, X_3 -> m_b10
        step_f_usum_hi_odd(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_b12, dp_in);
        s.reverse(|v| step_f_usum_hi_odd(v, r_odd, r_hi, v_mid, dp_in));
        step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        step_d_ue_hi(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], &r_hi[..125], &d_hi[1..126], m_b10, dp_in);
        s.reverse(|v| step_d_ue_hi(v, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_b_dt_hi(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        // Unwind c = 2 -> 1 -> 0
        s.reverse(|v| step_mod_sh0_keep_w(v, d127, r0, v_mid, g, dp_in));
        s.reverse(|v| step_mod_sh0_w(v, d127, r0, v_mid, g, dp_in));
    };

    // Fused Color C = {3:(1,1), 7:(1,5)} -> [m_a3, m_b7] in ONE c=0..1 pass!
    let toggle_color_c = |s: &mut Emit| {
        step_f_usum_hi_odd(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_b7, dp_in);
        s.reverse(|v| step_f_usum_hi_odd(v, r_odd, r_hi, v_mid, dp_in));
        step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        s.cx(d_hi[0], m_a3);
        s.reverse(|v| step_b_dt_hi(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        step_mod_sh0_keep_w(s, d127, r0, v_mid, g, dp_in);
        step_f_usum_hi_odd(s, r_odd, r_hi, v_mid, dp_in);
        xor_first_one_dirty(s, &[], r_hi, d_hi, m_b7, dp_in);
        s.reverse(|v| step_f_usum_hi_odd(v, r_odd, r_hi, v_mid, dp_in));
        step_b_dt_hi(s, d0, d_hi, r_odd, r_hi, v_mid, dp_in);
        s.cx(d_hi[0], m_a3);
        s.reverse(|v| step_b_dt_hi(v, d0, d_hi, r_odd, r_hi, v_mid, dp_in));
        s.reverse(|v| step_mod_sh0_keep_w(v, d127, r0, v_mid, g, dp_in));
    };

    // Predicate 8 = (2, 1) -> m_a4 (reused cleanly in Block 2!)
    let toggle_pred8 = |s: &mut Emit, dst: u16| {
        eval_x_bit_sh0(s, 1, &[], d127, r0, v_mid, dst, dp_in);
        step_mod_sh0_w(s, d127, r0, v_mid, g, dp_in);
        step_mod_sh0_keep_w(s, d127, r0, v_mid, g, dp_in);
        eval_x_bit_sh0(s, 1, &[], d127, r0, v_mid, dst, dp_in);
        s.reverse(|v| step_mod_sh0_keep_w(v, d127, r0, v_mid, g, dp_in));
        s.reverse(|v| step_mod_sh0_w(v, d127, r0, v_mid, g, dp_in));
    };

    let swap_bits = |mt: u8, b1: u8, b2: u8| -> u8 {
        let v1 = (mt >> b1) & 1;
        let v2 = (mt >> b2) & 1;
        if v1 == v2 { mt } else { mt ^ (1u8 << b1) ^ (1u8 << b2) }
    };

    // Build flattened term tables `(ke_mode, remapped_mt, ob, [w0, w1, w2, w3, w4])` for Block 1 & Block 2.
    let mut blk1: Vec<(i8, u8, u8, [u16; 5])> = Vec::new();
    let mut blk2: Vec<(i8, u8, u8, [u16; 5])> = Vec::new();
    for (gi, &(ke_mode, _pc, terms)) in ANF_GROUPS_A1_ONLY.iter().enumerate() {
        for &(mt, ob) in terms {
            match gi {
                0 => blk1.push((ke_mode, swap_bits(mt, 3, 4), ob, [m0, m1, m2, m_a13, m_b5])), // G1: [0,1,2,5,13]
                1 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a14, m_b5])),                  // G2: [0,1,2,14]
                2 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a4, m_b5])),                   // G3: [0,1,2,4,5]
                3 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a4, m_b10])),                  // G4: [0,1,2,4,10]
                4 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a4, m_b7])),                   // G5: [0,1,2,4,7]
                5 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a4, m_b12])),                  // G6: [0,1,2,4,12]
                6 => blk1.push((ke_mode, swap_bits(mt, 3, 4), ob, [m0, m1, m2, m_a13, m_b7])), // G7: [0,1,2,7,13]
                7 => blk1.push((ke_mode, swap_bits(mt, 2, 3), ob, [m0, m1, m2, m_a3, m_b12])), // G8: [0,1,3,2,12]
                8 => blk2.push((ke_mode, swap_bits(mt, 3, 4), ob, [m0, m1, m2, m_b7, m_a4])),  // G9: [0,1,2,8,7]
                9 => blk2.push((ke_mode, swap_bits(mt, 2, 3), ob, [m0, m1, m2, m_a3, m_a4])),  // G10: [0,1,3,2,8]
                10 => blk1.push((ke_mode, mt, ob, [m0, m1, m2, m_a4, m_b5])),                  // G11: [0,1,2,4]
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

    // Block 1: ONE 32-step Gray loop over [0, 1, 2, ColorA, ColorB]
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

    // Block 2: ONE 32-step Gray loop over [0, 1, 2, ColorC, pred8]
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
    e.reverse(|s| reduce_r_sh0_odd_msb1(s, r_reg, v_mid, g, h0, dp_work));
}

/// Zero-sector 1-bit `b_0` parity branch for Regime 2 `V` odd (`t1_is_one` selects `b_1 == 1` vs `b_1 == 0`).
/// `g_en` (`t_out[0]`) is `1` ONLY on the active branch (`Regime 2 && V odd && b_1 == t1_is_one`), `0` on ALL other states!
/// Leases `h0 = t_big[0]` and `h1 = t_big[126]` (flipped on `g_en`), writing `b_0` directly into `dst = t_out[126]`.
#[allow(clippy::too_many_arguments)]
fn recover_r2_odd_b0_branch(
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
    let v_mid = &t_big[1..126];
    let h0 = t_big[0];
    let h1 = t_big[126];
    let d_lo = &dpool[0..126];
    let dp_add = &dpool[126..234]; // 108 wires, disjoint from loan = 234, dummy = 235
    let loan = dpool[234];
    let dummy = dpool[235];
    let mut m_virt = Vec::with_capacity(127);
    m_virt.push(dummy);
    m_virt.extend_from_slice(v_mid);
    m_virt.push(g_en);
    let mut d127 = Vec::with_capacity(127);
    d127.extend_from_slice(d_lo);
    d127.push(h1);
    let mut dp_ctz = Vec::with_capacity(dp_add.len() + t_out_mid.len());
    dp_ctz.extend_from_slice(dp_add);
    dp_ctz.extend_from_slice(t_out_mid);

    // Lease `t_big[0]` and `t_big[126]` as clean |0> `(h0, h1)` on `g_en == 1`:
    e.cx(g_en, h0);
    e.cx(g_en, h1);

    let toggle_c_wrap = |s: &mut Emit, out_w: u16| {
        reduce_r_sh0_odd_msb1(s, r_reg, v_mid, g_en, h0, dp_add);
        s.add_mod(&r_reg[..127], &d127);
        s.clt(&[], &d127, &r_reg[..127], out_w, dp_add);
        // `d127 >= [1, v_mid, 1]` iff `d127[126] == 1 && [d127[0..126]] >= [1, v_mid]`:
        s.cge(&[d127[126], d127[0]], &d127[1..126], v_mid, out_w, dp_add);
        s.x(d127[0]);
        s.clt(&[d127[126], d127[0]], v_mid, &d127[1..126], out_w, dp_add);
        s.x(d127[0]);
        s.sub_mod(&r_reg[..127], &d127);
        s.reverse(|v| reduce_r_sh0_odd_msb1(v, r_reg, v_mid, g_en, h0, dp_add));
    };
    let xor_ctz = |s: &mut Emit, cw_opt: Option<u16>, out_w: u16| {
        reduce_r_sh0_odd_msb1(s, r_reg, v_mid, g_en, h0, dp_add);
        match cw_opt {
            None => {
                xor_first_one_dirty(s, &[g_en], &r_reg[..127], &d127, out_w, &dp_ctz);
            }
            Some(cw) => {
                s.x(cw);
                xor_first_one_dirty(s, &[g_en, cw], &r_reg[..127], &d127, out_w, &dp_ctz);
                s.x(cw);
                // XOR `V = [1, v_mid, 1]` into `r_reg[..127]`:
                s.x(r_reg[0]);
                for i in 1..126 { s.cx(t_big[i], r_reg[i]); }
                s.x(r_reg[126]);
                xor_first_one_dirty(s, &[g_en, cw], &r_reg[..127], &d127, out_w, &dp_ctz);
                s.x(r_reg[126]);
                for i in 1..126 { s.cx(t_big[i], r_reg[i]); }
                s.x(r_reg[0]);
            }
        }
        s.reverse(|v| reduce_r_sh0_odd_msb1(v, r_reg, v_mid, g_en, h0, dp_add));
    };

    add_mod_full_sh0_n127_mt(e, r_reg, &m_virt, t_vec, t1_is_one, d_lo, h0, h1, dp_add);
    xor_ctz(e, None, dst);
    xor_ctz(e, Some(loan), dst);
    e.reverse(|s| add_mod_full_sh0_n127_mt(s, r_reg, &m_virt, t_vec, t1_is_one, d_lo, h0, h1, dp_add));
    toggle_c_wrap(e, loan);
    add_mod_full_sh0_n127_mt(e, r_reg, &m_virt, t_vec, t1_is_one, d_lo, h0, h1, dp_add);
    xor_ctz(e, Some(loan), dst);
    e.reverse(|s| add_mod_full_sh0_n127_mt(s, r_reg, &m_virt, t_vec, t1_is_one, d_lo, h0, h1, dp_add));
    xor_ctz(e, Some(loan), dst);
    toggle_c_wrap(e, loan);
    xor_ctz(e, Some(loan), dst);
    xor_ctz(e, None, dst);

    // Restore `t_big[0]` and `t_big[126]`:
    e.cx(g_en, h1);
    e.cx(g_en, h0);
}

/// Zero-helper (`H = 0`) `Q = 621` `t_final` recovery for `Asym-(127, 129)` (`max_q <= 620`).
/// Entry: `r_reg[0..129] = R`, `t_big[0..127] = V`, `t_out[0..127] = 0^127` (clean!), `dpool[0..237] = lam`.
/// Exit:  `r_reg = R`, `t_big = V`, `t_out[0..127] = T_final`, `dpool = lam`, ALL classical bits repaid & cleared.
#[allow(clippy::too_many_arguments)]
pub fn emit_t_final_asym127_0h_ex(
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
    emit_t_final_asym127_0h_core(e, r_reg, t_big, t_out, dpool, b_t0, b_cwrap, poison_r1, poison_r2, &mut |_, _| {});
}

#[allow(clippy::too_many_arguments)]
pub fn emit_t_final_asym127_0h_staged_diag(
    r_reg: &[u16],
    t_big: &[u16],
    t_out: &[u16],
    dpool: &[u16],
    b_t0: u16,
    b_cwrap: u16,
) -> Vec<(&'static str, Vec<Row>)> {
    let mut e = Emit::buffered(621);
    let mut out = Vec::new();
    emit_t_final_asym127_0h_core(&mut e, r_reg, t_big, t_out, dpool, b_t0, b_cwrap, false, false, &mut |name, em| {
        out.push((name, em.ops_count()));
    });
    let all = e.into_rows();
    let mut res = Vec::new();
    let mut start = 0usize;
    for (name, end) in out {
        res.push((name, all[start..end].to_vec()));
        start = end;
    }
    res
}

/// 2-sector Regime 1 (`t_big[126] == 0`, `n = 126, extra = 3, sh_max = 27`) Phase A + Phase B.
/// Uses `b_r1 = t_big[126]` (`=== 0` on Regime 1!) and `g = t_out[126]` (`<- !a && !t_big[126]`),
/// cutting Phase B from 4 sectors -> 2 sectors (`-50%` raw ops) and only touching 2 Hmr slots `[b_t0, 63226]`!
#[allow(clippy::too_many_arguments)]
fn emit_t_final_r1_phase_ab_2sec(
    e: &mut Emit,
    r_reg: &[u16],
    t_big_full: &[u16],
    t_out_full: &[u16],
    dpool: &[u16],
    b_t0: u16,
    scap_override: Option<usize>,
) {
    let n = 126usize;
    let n_r = r_reg.len();
    assert_eq!(n_r, 129);
    assert_eq!(t_big_full.len(), 127);
    assert_eq!(t_out_full.len(), 127);
    assert_eq!(dpool.len(), 237);
    let t_big = &t_big_full[..126];
    let t_out = &t_out_full[..126];
    let b_r1 = t_big_full[126]; // `=== 0` on Regime 1!
    let g = t_out_full[126];
    let r_lo = &r_reg[..n];
    let r_hi = &r_reg[n..];
    let a = dpool[235];
    let dp234 = &dpool[..234];
    let slots = [b_t0, 63226];
    let extra = 3usize;
    let sh_max = 27usize;

    // Phase A: Direct 1x divmod + sh-loop gated on `!b_r1` (`t_big[126] == 0`).
    {
        let qw = 31usize;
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

    // Phase B: 2 sectors (`ja in 0..2`) with `L_top = a`, `R_top = b_r1 = t_big[126]`.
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
        .expect("emit_t_final_r1_2sec: relay_2n1_canonical fwd 126 1c");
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

#[allow(clippy::too_many_arguments)]
fn emit_t_final_asym127_0h_core(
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
    assert_eq!(r_reg.len(), 129);
    assert_eq!(t_big.len(), 127);
    assert_eq!(t_out.len(), 127);
    assert_eq!(dpool.len(), 237);

    let g = t_out[126];
    let a = dpool[235];
    let b = dpool[236];
    let dp234 = &dpool[..234];
    let r_lo = &r_reg[..127];
    let r_hi = &r_reg[127..129];

    // =========================================================================
    // STEP 2a (RUNS FIRST while `t_out[0..127] === 0^127` globally!):
    // Regime 1 (`t_big[126] == 0`, `n = 126, extra = 3, sh_max = 27`) Phase A + Phase B in 2 SECTORS!
    // Leaves `t_out[0] === 0` AND `t_out[126] === 0` globally, and `t_out[0..127] === 0^127` on Regime 2!
    // =========================================================================
    emit_t_final_r1_phase_ab_2sec(
        e,
        r_reg,
        t_big,
        t_out,
        dpool,
        b_t0,
        Q621_TFINAL_RELAY_SCAP,
    );
    mark("2A_R1_PhaseAB", e);

    // =========================================================================
    // STEP 1: Regime 2 (`t_big[126] == 1`, `n = 127, sh === 0`) Phase A + Phase B
    // Every gate of 1A is controlled on `t_big[126]` (no-op on Regime 1!); 1B has `t_out[0] === 0` globally!
    // =========================================================================
    {
        reduce_r_sh0(e, 127, r_reg, t_big, t_big[126], t_out[11], dpool);
        e.cswap(&[t_big[126]], t_out[11], r_reg[127], dpool);
        e.cswap(&[t_big[126]], r_reg[127], r_reg[128], dpool);
    }
    mark("1A_R2_PhaseA", e);
    {
        let n = 127usize;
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
            relay::set_relay_s_cap_override(Q621_TFINAL_RELAY_SCAP);
            let _r_res = relay::emit_2n1_canonical(&rel_cfg_fwd, &[g as i32], |kind, x, y, t| match kind {
                0 => s.x(t),
                1 => s.cx(y, t),
                _ => s.ccx(x, y, t),
            })
            .expect("emit_t_final_0h: relay_2n1_canonical fwd 127 1c");
            relay::set_relay_s_cap_override(None);
            let _ = _r_res;
        });

        let mut l_u16 = t_big.to_vec(); l_u16.push(a);
        let mut r_u16 = r_lo.to_vec(); r_u16.push(b);
        let u_lsb: Vec<u16> = (1..=n).rev().map(|j| l_u16[j]).collect();
        let w_lsb: Vec<u16> = (1..=n).rev().map(|j| r_u16[j]).collect();
        assert_eq!(w_lsb[126], r_reg[1]);
        let mut x_127: Vec<u16> = t_out[..126].to_vec();
        x_127.push(r_reg[1]);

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
            scaled_poly_const_w_msb(u, &x_127, &w_lsb[..126], &u_lsb, en_even, dp234);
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
                s.mcx_dirty(&[a, b, t_big[126]], g, dp234);
                s.x(a); s.x(b);
            };
            let hmr_slots = [
                ASYM127_TFINAL_0H_R2_T0_BASE + j as u16,
                ASYM127_TFINAL_0H_R2_T1_BASE + j as u16,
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

    // =========================================================================
    // STEP 2b (RUNS RIGHT AFTER `1B_R2_PhaseB` while `t_out[126] === 0` globally!):
    // Regime 1 (`t_big[126] == 0`) Phase C in 2 SECTORS (`[a, t_big[126]]`) with 1-ctrl `sector_body`!
    // Leaves Regime 1 100% finished (`t_out[0..126] = T_final[0..126]`, `t_out[126] = 0`) and Regime 2 untouched!
    // =========================================================================
    {
        let slots = [b_t0, 63226];
        let rows_all = e.capture(|u| {
            final_pair_part2(u, r_reg, &t_big[..126], &t_out[..126], [a, t_big[126]], &dpool[..235], b_t0, b_cwrap, poison_r1);
        });
        for ja in 0..2usize {
            if ja == 1 { e.x(a); }
            let flag = |s: &mut Emit| {
                s.x(a); s.x(t_big[126]);
                s.ccx(a, t_big[126], g);
                s.x(t_big[126]); s.x(a);
            };
            flag(e);
            sector_body(e, a, t_big[126], g, ja, &rows_all, Some(slots[ja]));
            flag(e);
            if ja == 1 { e.x(a); }
        }
        for slot in slots { e.bstore0(slot); }
    }
    mark("2B_R1_PhaseC", e);

    // =========================================================================
    // STEP 3: Regime 2 (`t_big[126] == 1`) Phase C — recover (b_0, b_1) + permute + repay `63240..=63247`
    // =========================================================================
    let mut t_vec = Vec::with_capacity(127);
    t_vec.push(t_out[0]); // unused by add_mod_full_sh0_*
    t_vec.push(t_out[0]); // unused by add_mod_full_sh0_*
    t_vec.extend_from_slice(&t_out[2..126]);
    t_vec.push(t_out[1]); // parked T_final[126]

    // --- Step 3A.3: `V` odd `b_1` -> `t_out[0]` (ZERO SECTORS = 1x! Leases `t_big[0]` as h0/w_scr & `t_big[126]` as h1!) ---
    {
        let v_mid = &t_big[1..126];
        let d_lo = &dpool[0..126];
        let dp_add = &dpool[126..224]; // 98 wires, disjoint from m5 = 224..229, l1 = 229..235, a = 235, b = 236
        let m5 = &dpool[224..229];
        let l1 = &dpool[229..235];
        let dummy = b;
        let mut m_virt = Vec::with_capacity(127);
        m_virt.push(dummy);
        m_virt.extend_from_slice(v_mid);
        m_virt.push(g);
        let mut v_hi = Vec::with_capacity(126);
        v_hi.extend_from_slice(v_mid);
        v_hi.push(g);
        let mut d127 = Vec::with_capacity(127);
        d127.extend_from_slice(d_lo);
        d127.push(t_big[126]);
        let mut dp_work = Vec::with_capacity(dp_add.len() + 124);
        dp_work.extend_from_slice(dp_add);
        dp_work.extend_from_slice(&t_out[2..126]);

        let eval_dot_full = |s: &mut Emit| {
            reduce_r_sh0_odd_msb1(s, r_reg, v_mid, g, t_big[0], &dp_work);
            eval_dot_l_x_sh0(s, g, l1, &d127, &r_reg[0..127], v_mid, t_out[0], &dp_work);
            s.reverse(|v| reduce_r_sh0_odd_msb1(v, r_reg, v_mid, g, t_big[0], &dp_work));
        };

        e.ccx(t_big[126], t_big[0], g);
        // Lease `t_big[0]` (h0 & w_scr, disjoint in time!) and `t_big[126]` (h1) as clean |0> on `g == 1`:
        e.cx(g, t_big[0]);
        e.cx(g, t_big[126]);

        // Pass 1 (dirty L_1): D_new = (D_0 - c * r_0) mod V via `reverse(add_mod_full_sh0_n127_mt)`!
        e.reverse(|s| add_mod_full_sh0_n127_mt(s, r_reg, &m_virt, &t_vec, false, d_lo, t_big[0], t_big[126], dp_add));
        eval_dot_full(e);
        add_mod_full_sh0_n127_mt(e, r_reg, &m_virt, &t_vec, false, d_lo, t_big[0], t_big[126], dp_add);
        eval_dot_full(e);
        // Toggle L_1 <- L_1 ^ alpha_1:
        xor_alpha1_into_l_sh0(e, r_reg, v_mid, &v_hi, g, &d127, t_big[0], t_big[0], l1, m5, &dp_work);
        // Pass 2 (L_1 ^ alpha_1):
        e.reverse(|s| add_mod_full_sh0_n127_mt(s, r_reg, &m_virt, &t_vec, false, d_lo, t_big[0], t_big[126], dp_add));
        eval_dot_full(e);
        add_mod_full_sh0_n127_mt(e, r_reg, &m_virt, &t_vec, false, d_lo, t_big[0], t_big[126], dp_add);
        eval_dot_full(e);
        // Restore L_1:
        xor_alpha1_into_l_sh0(e, r_reg, v_mid, &v_hi, g, &d127, t_big[0], t_big[0], l1, m5, &dp_work);

        e.cx(g, t_big[126]);
        e.cx(g, t_big[0]);
        e.ccx(t_big[126], t_big[0], g);
    }
    mark("3A3_R2_odd_b1", e);

    // --- Step 3A.2: `2 || V` (`t_big[126]==1, t_big[0]==0, t_big[1]==1`) => `b_1` -> `t_out[0]` (ZERO SECTORS = 1x!) ---
    // Runs BEFORE 3B.2 while `t_out[126] === 0` globally! Uses `h0 = t_big[0]` (=== 0 on 2 || V!) & leased `h1 = t_big[126]`.
    {
        let d_lo = &dpool[0..125];
        let dp_add = &dpool[125..234]; // 109 wires, disjoint from loan = 234
        let loan = dpool[234];
        let h0 = t_big[0];
        let h1 = t_big[126];
        let mut v_half_virt = Vec::with_capacity(126);
        v_half_virt.extend_from_slice(&t_big[1..126]);
        v_half_virt.push(t_out[126]);
        let mut d126 = Vec::with_capacity(126);
        d126.extend_from_slice(d_lo);
        d126.push(h1);
        let mut dp_ctz = Vec::with_capacity(dp_add.len() + 124);
        dp_ctz.extend_from_slice(dp_add);
        dp_ctz.extend_from_slice(&t_out[2..126]);

        let toggle_c_wrap_2divv = |s: &mut Emit, dst: u16| {
            reduce_r_sh0(s, 126, r_reg, &v_half_virt, t_out[126], h0, dp_add);
            double_mod_odd_inplace(s, &r_reg[..126], &v_half_virt, dp_add);
            s.add_mod(&r_reg[..126], &d126);
            s.clt(&[], &d126, &r_reg[..126], dst, dp_add);
            s.cge(&[], &d126, &v_half_virt, dst, dp_add);
            s.sub_mod(&r_reg[..126], &d126);
            s.reverse(|v| double_mod_odd_inplace(v, &r_reg[..126], &v_half_virt, dp_add));
            s.reverse(|v| reduce_r_sh0(v, 126, r_reg, &v_half_virt, t_out[126], h0, dp_add));
        };
        let xor_ctz_2divv = |s: &mut Emit, cw_opt: Option<u16>, dst: u16| {
            reduce_r_sh0(s, 126, r_reg, &v_half_virt, t_out[126], h0, dp_add);
            double_mod_odd_inplace(s, &r_reg[..126], &v_half_virt, dp_add);
            match cw_opt {
                None => {
                    xor_first_one_dirty(s, &[t_out[126]], &r_reg[..126], &d126, dst, &dp_ctz);
                }
                Some(cw) => {
                    s.x(cw);
                    xor_first_one_dirty(s, &[t_out[126], cw], &r_reg[..126], &d126, dst, &dp_ctz);
                    s.x(cw);
                    for i in 0..126 { s.cx(v_half_virt[i], r_reg[i]); }
                    xor_first_one_dirty(s, &[t_out[126], cw], &r_reg[..126], &d126, dst, &dp_ctz);
                    for i in 0..126 { s.cx(v_half_virt[i], r_reg[i]); }
                }
            }
            s.reverse(|v| double_mod_odd_inplace(v, &r_reg[..126], &v_half_virt, dp_add));
            s.reverse(|v| reduce_r_sh0(v, 126, r_reg, &v_half_virt, t_out[126], h0, dp_add));
        };

        e.x(t_big[0]);
        e.mcx_dirty(&[t_big[126], t_big[0], t_big[1]], t_out[126], dp234);
        e.x(t_big[0]);
        e.cx(t_out[126], t_big[126]); // Lease `h1 = t_big[126]` -> |0> strictly on `2 || V`!

        add_mod_full_sh0_2divv(e, r_reg, &v_half_virt, &t_vec, d_lo, h0, h1, dp_add);
        xor_ctz_2divv(e, None, t_out[0]);
        xor_ctz_2divv(e, Some(loan), t_out[0]);
        e.reverse(|s| add_mod_full_sh0_2divv(s, r_reg, &v_half_virt, &t_vec, d_lo, h0, h1, dp_add));
        toggle_c_wrap_2divv(e, loan);
        add_mod_full_sh0_2divv(e, r_reg, &v_half_virt, &t_vec, d_lo, h0, h1, dp_add);
        xor_ctz_2divv(e, Some(loan), t_out[0]);
        e.reverse(|s| add_mod_full_sh0_2divv(s, r_reg, &v_half_virt, &t_vec, d_lo, h0, h1, dp_add));
        xor_ctz_2divv(e, Some(loan), t_out[0]);
        toggle_c_wrap_2divv(e, loan);
        xor_ctz_2divv(e, Some(loan), t_out[0]);
        xor_ctz_2divv(e, None, t_out[0]);

        e.cx(t_out[126], t_big[126]);
        e.x(t_big[0]);
        e.mcx_dirty(&[t_big[126], t_big[0], t_big[1]], t_out[126], dp234);
        e.x(t_big[0]);
    }
    mark("3A2_R2_2divV", e);

    // --- Step 3A.1: `4 | V` (`t_big[126]==1, t_big[0]==0, t_big[1]==0`) => `b_1 = 1 ^ r_reg[1]` -> `t_out[0]` ---
    {
        e.x(t_big[0]);
        e.x(t_big[1]);
        e.x(r_reg[1]);
        e.mcx_dirty(&[t_big[126], t_big[0], t_big[1], r_reg[1]], t_out[0], dpool);
        e.x(r_reg[1]);
        e.x(t_big[1]);
        e.x(t_big[0]);
    }

    // --- Step 3B.2: `V` odd `b_0` -> `t_out[126]` (Branch A + Branch B, ZERO SECTORS = 1x each!) ---
    // Temporarily park `t_out[0]` into `t_out[126]` on EVERY state where `!(t_big[126] && t_big[0])`
    // (Regime 1 AND Regime 2 `V` even), leaving `t_out[0] === 0` (g_en == 0 -> dst untouched!) on all those states!
    e.cswap(&[], t_out[0], t_out[126], dpool);
    e.cswap(&[t_big[126], t_big[0]], t_out[0], t_out[126], dpool);
    recover_r2_odd_b0_branch(e, r_reg, t_big, &t_vec, &t_out[2..126], dpool, t_out[0], t_out[126], true);
    mark("3B2_R2_odd_b0_A", e);
    e.ccx(t_big[126], t_big[0], t_out[0]); // Now `t_out[0] === 1` IFF `(Regime 2 && V odd && b_1 == 0)`!
    recover_r2_odd_b0_branch(e, r_reg, t_big, &t_vec, &t_out[2..126], dpool, t_out[0], t_out[126], false);
    e.ccx(t_big[126], t_big[0], t_out[0]); // Restore `t_out[0] = b_1` on Regime 2 `V` odd, `0` elsewhere!
    e.cswap(&[t_big[126], t_big[0]], t_out[0], t_out[126], dpool);
    e.cswap(&[], t_out[0], t_out[126], dpool);
    mark("3B2_R2_odd_b0_B", e);

    // --- Step 3B.1: `V` even (`t_big[126]==1, t_big[0]==0`) => `b_0 === 1` -> `t_out[126]` ---
    {
        e.x(t_big[0]);
        e.ccx(t_big[126], t_big[0], t_out[126]);
        e.x(t_big[0]);
    }

    // --- Step 3C: Permute Regime 2 `(b_1, T_final[126], b_0)` -> `(b_0, b_1, T_final[126])` and repay `63240..=63247` ---
    e.cswap(&[t_big[126]], t_out[0], t_out[1], dpool);
    e.cswap(&[t_big[126]], t_out[0], t_out[126], dpool);

    for j in 0..4usize {
        let label = |s: &mut Emit| { if j & 1 != 0 { s.x(a); } if j & 2 != 0 { s.x(b); } };
        label(e);
        e.x(a); e.x(b);
        if !poison_r2 {
            emit_zc_mc_dirty(e, &[a, b, t_big[126], t_out[0]], ASYM127_TFINAL_0H_R2_T0_BASE + j as u16, dpool[0], &dpool[1..235]);
            emit_zc_mc_dirty(e, &[a, b, t_big[126], t_out[1]], ASYM127_TFINAL_0H_R2_T1_BASE + j as u16, dpool[0], &dpool[1..235]);
        }
        e.x(b); e.x(a);
        label(e);
    }
    for j in 0..4usize {
        e.bstore0(ASYM127_TFINAL_0H_R2_T0_BASE + j as u16);
        e.bstore0(ASYM127_TFINAL_0H_R2_T1_BASE + j as u16);
    }
    mark("3C_R2_PermRepay", e);
}

/// Full `Q = 621` (`max_q <= 620`) `W2`/`W4` core: `emit_t_final_asym127_0h_ex` + `emit_w2_asym127_walk_body_621_ex`.
pub fn emit_w2_asym127_full_core_621(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_asym127_full_core_621_ex(e, cfg, false, false, false)
}

pub fn emit_w2_asym127_full_core_621_ex(
    e: &mut Emit,
    cfg: WalkConfig,
    poison_r1: bool,
    poison_r2: bool,
    poison_walk: bool,
) {
    let p_0h = asym127_level_params_621(0);
    let t_fin = p_0h.t_reg(127);
    emit_t_final_asym127_0h_ex(
        e,
        &p_0h.r_lanes[..129],
        &p_0h.v_lanes,
        &t_fin,
        &p_0h.p_lanes,
        SYM128_TFINAL_T0_BIT,
        p_0h.scratch_bit,
        poison_r1,
        poison_r2,
    );
    for j in 0..127usize {
        if !poison_walk {
            e.z_c(t_fin[j], 62552 + j as u16);
        }
        e.bstore0(62552 + j as u16);
    }
    emit_w2_asym127_walk_body_621_no_tfin_repay_ex(e, cfg, false);
}

/// `Q = 621` (`max_q <= 620`, `e = 19`, `Asym-(127, 129)`) `W1` right after `Patch(0)` exit.
pub fn emit_w1_asym127_e19_621(e: &mut Emit, cfg: WalkConfig) {
    let w256: Vec<u16> = (256..512).collect();
    let carries15: Vec<u16> = (532..547).collect();
    let tmp15: Vec<u16> = (516..531).collect();
    uncompute_patch0_carries_977(e, &w256, &carries15, &tmp15);
    for &(q, b) in &W1_ENTRY_HMR_E19_626 {
        e.hmr(q, b);
    }
    let v0 = asym127_level_params_621(5).v_lanes[0];
    e.x(v0);
    emit_w1_asym127_walk_621(e, cfg);
}

/// `Q = 621` (`max_q <= 620`, `Asym-(127, 129)`) `W2` from pre-erased `(r_1[0..129], |v_1|[0..127], sig_1, lam[0..237])`.
pub fn emit_w2_asym127_e19_621_from_erased(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_asym127_full_core_621(e, cfg);
    let v0 = asym127_level_params_621(5).v_lanes[0];
    e.x(v0);
}

/// `Q = 621` (`max_q <= 620`, `Asym-(127, 129)`) `W3` from clean `(z_diff, lam[0..237])` (`493..621 == 0`).
pub fn emit_w3_asym127_e19_621_from_erased(e: &mut Emit, cfg: WalkConfig) {
    let v0 = asym127_level_params_621(5).v_lanes[0];
    e.x(v0);
    emit_w1_asym127_walk_621(e, cfg);
}

/// `Q = 621` (`max_q <= 620`, `Asym-(127, 129)`) `W4` from pre-erased `(r_3[0..129], |v_3|[0..127], sig_3, m[0..237])`.
pub fn emit_w4_asym127_e19_621_from_erased(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_asym127_full_core_621(e, cfg);
    let v0 = asym127_level_params_621(5).v_lanes[0];
    e.x(v0);
}
