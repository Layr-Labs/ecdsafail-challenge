// =========================================================================
// 12. `Q = 619` `I10_619` (`MUL_619` `n = 131, C = 126, D = 5, pass = 106, n_lo = 124, k_shift = 9, k_er = 8`)
//     + `Q = 619` `I2_619` & `I10_619` STOCK-SIMULATOR CERTIFICATION TESTS
// Included inside `div_p0b_620.rs` right after `mul_p0b_619_i2.rs`.
// =========================================================================

/// Shared `t = 0, 1, 2` Half-PP solver for `G3 = B6a + B7a + B8a + B9-Big` (`k_er = 8`, `r' >= 2^{m_cut}`, `z_4` = 4 clean wires!):
/// Enters with `g_flag` = 1-control (`=== 0` on `t >= 3` and outside `G3`),
/// `acc[0] == 0` on `t in {1, 2}`, `acc[1] == u_pos[1]` on `t == 2`, `acc[t..w] = -u_t * 2^{-256} * P (mod r_odd)`.
/// Uses `s_jump = 8` (`k_jump = 2`) -> ONE shared `s = 9..255` Half-PP loop (`s = 9..127` shared `t=0,1,2` via `VirtualAccBoundedT(3)`,
/// `s = 128..255` odd-only `t=0`), then `fast_echo_inv_halfpp` (`e_0 = 4, e_1 = 3, e_2 = 3` -> `58 * L` total)!
#[allow(clippy::too_many_arguments)]
fn solve_t012_shared_g3_halfpp_619(
    b: &mut Builder,
    g_flag: u16,
    acc: &[u16],
    r_in: &[u16],
    m_cut: usize,
    z_4: &[u16],
    all_wires: &[u16],
) {
    assert_eq!(z_4.len(), 4);
    assert_eq!(r_in.len(), acc.len());
    let m_sh = m_cut - 2;
    let l0 = 256 - m_sh;
    assert!(l0 > 32 && m_sh >= 10);
    let en = [g_flag];

    // 0. Park `acc[1]` (`u_pos[1]` on `t == 2`) into `z_4[3]` so `acc[0..t] === 0^t` for ALL `t in {0, 1, 2}`!
    {
        b.x(r_in[0]); b.x(r_in[1]);
        mcswap(b, &[g_flag, r_in[0], r_in[1], r_in[2]], acc[1], z_4[3], all_wires);
        b.x(r_in[0]); b.x(r_in[1]);
    }

    // 1. Entry rescale ONCE (`m_sh` doublings: `-u * 2^{-256} * P -> -u * 2^{-l0} * P` for ALL `t in {0, 1, 2}`!):
    {
        let mut va_e = VirtualAccBoundedT::new(acc, 3);
        for _ in 0..m_sh {
            va_e.dbl(b, &en, r_in, all_wires);
        }
        va_e.finish(b, &en, all_wires);
    }

    let add_unit_012 = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_add: bool| {
        for t in 0..3usize {
            if s_cur >= (1usize << (8 - t)) { continue; }
            for z in 0..t { b.x(r_in[z]); }
            let mut cc = Vec::with_capacity(2 + t);
            cc.push(g_flag);
            for z in 0..=t { cc.push(r_in[z]); }
            if is_add {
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
    let add_2m_012 = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_sub: bool| {
        for t in 0..3usize {
            if s_cur >= (1usize << (8 - t)) { continue; }
            for z in 0..t { b.x(r_in[z]); }
            let mut cc = Vec::with_capacity(2 + t);
            cc.push(g_flag);
            for z in 0..=t { cc.push(r_in[z]); }
            let mt = m_sh;
            if is_sub {
                b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t..], &r_in[t + 1..], true, mt, all_wires));
            } else {
                add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t..], &r_in[t + 1..], true, mt, all_wires);
            }
            for z in 0..t { b.x(r_in[z]); }
        }
    };

    // 2. Fast `s_jump = 8` (`k_jump = 2`: `s = 0 -> s = 8` in `2 * L` instead of `8 * L`!),
    //    then shared ping-pong `s = 9..=255`:
    //    - `t = 0` (`n_unk = 8, e_bits = 4`): records `u_0[4..8]` -> `z_4[0..4]`
    //    - `t = 1` (`n_unk = 7, e_bits = 3`): records `u_1[3..7]` -> `z_4[0..4]`
    //    - `t = 2` (`n_unk = 6, e_bits = 3`): records `u_2[3..6]` -> `z_4[0..3]` (`z_4[3]` holds `u_pos[1]`!)
    let pool_z = disjoint_pool(all_wires, &[acc, &r_in[..3], z_4, &en]);
    {
        let mut va_j = VirtualAccBoundedT::new(acc, 3);
        va_j.hlv(b, &en, r_in, all_wires);
        va_j.hlv(b, &en, r_in, all_wires);
        add_2m_012(b, &va_j.cur, 1, false);
        for j in (0..l0).rev() {
            va_j.dbl(b, &en, r_in, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { add_unit_012(b, &va_j.cur, 1, false); }
            else if j == 6 { add_unit_012(b, &va_j.cur, 1, true); }
        }
        for j in 0..l0 {
            if matches!(j, 0 | 4 | 10 | 32) { add_unit_012(b, &va_j.cur, 2, false); }
            else if j == 6 { add_unit_012(b, &va_j.cur, 2, true); }
            va_j.hlv(b, &en, r_in, all_wires);
        }
        add_2m_012(b, &va_j.cur, 2, false);
        va_j.dbl(b, &en, r_in, all_wires);
        va_j.dbl(b, &en, r_in, all_wires);
        va_j.finish(b, &en, all_wires);
        // At `s = 8`: `t = 1` and `t = 2` record bit 0 (`z_4[0]`), `t = 0` (`e_b = 4`) does not!
        for t in 1..3usize {
            for z in 0..t { b.x(r_in[z]); }
            let mut cc = Vec::with_capacity(2 + t);
            cc.push(g_flag);
            for z in 0..=t { cc.push(r_in[z]); }
            b.zero_test(&cc, acc, z_4[0], &pool_z);
            for z in 0..t { b.x(r_in[z]); }
        }
    }
    {
        let mut va = VirtualAccBoundedT::new(acc, 3);
        for s in 9..=127usize {
            let odd_s = (s & 1) == 1;
            if odd_s {
                add_2m_012(b, &va.cur, s, false);
                for j in (0..l0).rev() {
                    va.dbl(b, &en, r_in, all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) { add_unit_012(b, &va.cur, s, false); }
                    else if j == 6 { add_unit_012(b, &va.cur, s, true); }
                }
            } else {
                for j in 0..l0 {
                    if matches!(j, 0 | 4 | 10 | 32) { add_unit_012(b, &va.cur, s, false); }
                    else if j == 6 { add_unit_012(b, &va.cur, s, true); }
                    va.hlv(b, &en, r_in, all_wires);
                }
                add_2m_012(b, &va.cur, s, false);
            }
            for t in 0..3usize {
                let (n_unk, e_b, n_rec) = match t {
                    0 => (8usize, 4usize, 4usize),
                    1 => (7usize, 3usize, 4usize),
                    _ => (6usize, 3usize, 3usize),
                };
                if s > (1usize << n_unk) - 1 { continue; }
                for z in 0..t { b.x(r_in[z]); }
                let mut cc = Vec::with_capacity(2 + t);
                cc.push(g_flag);
                for z in 0..=t { cc.push(r_in[z]); }
                for bit in 0..n_rec {
                    if (s >> (bit + e_b)) & 1 != 0 {
                        b.zero_test(&cc, &va.cur, z_4[bit], &pool_z);
                    }
                }
                for z in 0..t { b.x(r_in[z]); }
            }
        }
        va.finish(b, &en, all_wires);
    }
    {
        let cc0 = [g_flag, r_in[0]];
        let r_t0 = &r_in[1..];
        let mut va0 = VirtualAcc::new(acc);
        for s in 128..=255usize {
            let odd_s = (s & 1) == 1;
            if odd_s {
                add_2pow_m_mod_r_odd_0clean(b, &cc0, &va0.cur, r_t0, true, m_sh, all_wires);
                for j in (0..l0).rev() {
                    va0.dbl_odd(b, &cc0, r_in, None, false, all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) { va0.sub1_odd(b, &cc0, r_in, all_wires); }
                    else if j == 6 { va0.add1_odd(b, &cc0, r_in, all_wires); }
                }
            } else {
                for j in 0..l0 {
                    if matches!(j, 0 | 4 | 10 | 32) { va0.sub1_odd(b, &cc0, r_in, all_wires); }
                    else if j == 6 { va0.add1_odd(b, &cc0, r_in, all_wires); }
                    va0.hlv_odd(b, &cc0, r_in, None, false, all_wires);
                }
                add_2pow_m_mod_r_odd_0clean(b, &cc0, &va0.cur, r_t0, true, m_sh, all_wires);
            }
            for bit in 0..4usize {
                if (s >> (bit + 4)) & 1 != 0 {
                    b.zero_test(&cc0, &va0.cur, z_4[bit], &pool_z);
                }
            }
        }
        va0.finish(b, &cc0, all_wires);
    }

    // 3. Step 2: subtract `(s_max(t) - (u_hi << e_b)) * 2^{-l0} * P` in `l0 + 8` halvings -> leaves `-u_lo * 2^{-l0} * P`!
    {
        let mut va_z = VirtualAccBoundedT::new(acc, 3);
        let apply_b_unit = |b: &mut Builder, cur_a: &[u16], b_idx: usize, is_add: bool| {
            for t in 0..3usize {
                let (n_unk, e_b) = match t { 0 => (8usize, 4usize), 1 => (7, 3), _ => (6, 3) };
                if b_idx >= n_unk { continue; }
                for z in 0..t { b.x(r_in[z]); }
                let mut cc = Vec::with_capacity(3 + t);
                cc.push(g_flag);
                for z in 0..=t { cc.push(r_in[z]); }
                let zb_opt = if b_idx >= e_b { Some(z_4[b_idx - e_b]) } else { None };
                if let Some(zb) = zb_opt { b.x(zb); cc.push(zb); }
                if is_add {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, true, all_wires);
                } else {
                    b.reverse(|b| {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, false, all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_in[t..], None, true, all_wires);
                    });
                }
                if let Some(zb) = zb_opt { b.x(zb); }
                for z in 0..t { b.x(r_in[z]); }
            }
        };
        let apply_b_sub2m = |b: &mut Builder, cur_a: &[u16], b_idx: usize| {
            for t in 0..3usize {
                let (n_unk, e_b) = match t { 0 => (8usize, 4usize), 1 => (7, 3), _ => (6, 3) };
                if b_idx >= n_unk { continue; }
                for z in 0..t { b.x(r_in[z]); }
                let mut cc = Vec::with_capacity(3 + t);
                cc.push(g_flag);
                for z in 0..=t { cc.push(r_in[z]); }
                let zb_opt = if b_idx >= e_b { Some(z_4[b_idx - e_b]) } else { None };
                if let Some(zb) = zb_opt { b.x(zb); cc.push(zb); }
                b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t..], &r_in[t..], false, m_sh, all_wires));
                if let Some(zb) = zb_opt { b.x(zb); }
                for z in 0..t { b.x(r_in[z]); }
            }
        };
        for j in 0..(l0 + 8) {
            if j < 8 { apply_b_unit(b, &va_z.cur, j, true); }
            if j >= 4 && j < 12 { apply_b_unit(b, &va_z.cur, j - 4, true); }
            if j >= 6 && j < 14 { apply_b_unit(b, &va_z.cur, j - 6, false); }
            if j >= 10 && j < 18 { apply_b_unit(b, &va_z.cur, j - 10, true); }
            if j >= 32 && j < 40 { apply_b_unit(b, &va_z.cur, j - 32, true); }
            if j >= l0 { apply_b_sub2m(b, &va_z.cur, j - l0); }
            if j < l0 + 7 { va_z.hlv(b, &en, r_in, all_wires); }
        }
        // `4` doublings (instead of `7`) directly rescales `m_sh -> m_sh - 3` (`55 -> 52`) for shared XOR `fast_echo`!
        for _ in 0..4 { va_z.dbl(b, &en, r_in, all_wires); }
        va_z.finish(b, &en, all_wires);
    }

    // 4. Shared split-step `fast_echo` for `t = 0 (e=4), t = 1 (e=3), t = 2 (e=3)` (`28 * L` total vs `58 * L`!)
    //    + swap `z_4` into `acc` + restore `acc[0] = 1` on `t in {1, 2}` and `acc[1]` on `t = 2`!
    shared_fast_echo_inv_halfpp_bounded_t(b, g_flag, acc, r_in, m_sh - 3, &[4, 3, 3], false, all_wires);
    {
        let cc0 = [g_flag, r_in[0]];
        for i in 0..4usize { mcswap(b, &cc0, z_4[i], acc[4 + i], all_wires); }
    }
    {
        b.x(r_in[0]);
        let cc1 = [g_flag, r_in[0], r_in[1]];
        for i in 0..4usize { mcswap(b, &cc1, z_4[i], acc[4 + i], all_wires); }
        let p_a0 = disjoint_pool(all_wires, &[&cc1, &[acc[0]]]);
        b.mcx_dirty(&cc1, acc[0], &p_a0);
        b.x(r_in[0]);
    }
    {
        b.x(r_in[0]); b.x(r_in[1]);
        let cc2 = [g_flag, r_in[0], r_in[1], r_in[2]];
        for i in 0..3usize { mcswap(b, &cc2, z_4[i], acc[5 + i], all_wires); }
        mcswap(b, &cc2, z_4[3], acc[1], all_wires); // restore u_pos[1] -> acc[1]!
        let p_a0 = disjoint_pool(all_wires, &[&cc2, &[acc[0]]]);
        b.mcx_dirty(&cc2, acc[0], &p_a0);
        b.x(r_in[0]); b.x(r_in[1]);
    }
}

/// Merged 1-control `t in 3..8` (`t_8 in 0..5`) Half-PP solver using `z_4` (`e = 1` uniform across all `t_8`!):
/// Enters with `g_flag == 1` iff `(B1 || B2) && r_in[0..3] == 000 && r_in[3..8] != 00000`, `z_4 = [r_in[0..3], acc[0]^1]`.
#[allow(clippy::too_many_arguments)]
fn solve_t3_merged_z4_halfpp_619(
    b: &mut Builder,
    g_flag: u16,
    acc_8: &[u16],
    r_8: &[u16],
    m_cut: usize,
    z_4: &[u16],
    all_wires: &[u16],
) {
    assert_eq!(z_4.len(), 4);
    assert_eq!(r_8.len(), acc_8.len());
    let l0 = 256 - m_cut;
    assert!(l0 > 40 && m_cut >= 10 && m_cut + 1 < acc_8.len());
    let en = [g_flag];

    // 0. Park `t_8` parity bits `acc_8[0..t_8]` into `z_4[0..t_8]` so `acc_8[0..t_8] === 0` for ALL `t_8 in 0..5`:
    for b_idx in 0..4usize {
        for z in 0..=b_idx { b.x(r_8[z]); }
        let mut cc = Vec::with_capacity(2 + b_idx);
        cc.push(g_flag);
        for z in 0..=b_idx { cc.push(r_8[z]); }
        mcswap(b, &cc, acc_8[b_idx], z_4[b_idx], all_wires);
        for z in 0..=b_idx { b.x(r_8[z]); }
    }

    // 1. Entry rescale ONCE (`m_cut` doublings):
    {
        let mut va_e = VirtualAccBoundedT::new(acc_8, 5);
        for _ in 0..m_cut { va_e.dbl(b, &en, r_8, all_wires); }
        va_e.finish(b, &en, all_wires);
    }

    let add_unit_5 = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_add: bool| {
        for t in 0..5usize {
            if s_cur >= (1usize << (5 - t)) { continue; }
            for z in 0..t { b.x(r_8[z]); }
            let mut cc = Vec::with_capacity(2 + t);
            cc.push(g_flag);
            for z in 0..=t { cc.push(r_8[z]); }
            if is_add {
                b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, false, all_wires));
                super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, true, all_wires);
            } else {
                b.reverse(|b| {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, true, all_wires);
                });
            }
            for z in 0..t { b.x(r_8[z]); }
        }
    };
    let add_2m_5 = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_sub: bool| {
        for t in 0..5usize {
            if s_cur >= (1usize << (5 - t)) { continue; }
            for z in 0..t { b.x(r_8[z]); }
            let mut cc = Vec::with_capacity(2 + t);
            cc.push(g_flag);
            for z in 0..=t { cc.push(r_8[z]); }
            if is_sub {
                b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t..], &r_8[t..], false, m_cut, all_wires));
            } else {
                add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t..], &r_8[t..], false, m_cut, all_wires);
            }
            for z in 0..t { b.x(r_8[z]); }
        }
    };

    // 2. Shared ping-pong `s = 1..=31` (`s = 1..15` `BT5`, `s = 16..31` odd-only `VirtualAccConst`), recording `u[1..5-t]` -> `z_4[t..4]`:
    let pool_z = disjoint_pool(all_wires, &[acc_8, &r_8[..5], z_4, &en]);
    for s in 1..=31usize {
        let odd_s = (s & 1) == 1;
        if s <= 15 {
            let mut va = VirtualAccBoundedT::new(acc_8, 5);
            if odd_s {
                add_2m_5(b, &va.cur, s, false);
                for j in (0..l0).rev() {
                    va.dbl(b, &en, r_8, all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) { add_unit_5(b, &va.cur, s, false); }
                    else if j == 6 { add_unit_5(b, &va.cur, s, true); }
                }
            } else {
                for j in 0..l0 {
                    if matches!(j, 0 | 4 | 10 | 32) { add_unit_5(b, &va.cur, s, false); }
                    else if j == 6 { add_unit_5(b, &va.cur, s, true); }
                    va.hlv(b, &en, r_8, all_wires);
                }
                add_2m_5(b, &va.cur, s, false);
            }
            va.finish(b, &en, all_wires);
        } else {
            let cc0 = [g_flag, r_8[0]];
            let r_odd0 = &r_8[1..];
            let mut va = VirtualAccConst::new(acc_8);
            if odd_s {
                add_2pow_m_mod_r_odd_0clean(b, &cc0, &va.cur, r_odd0, true, m_cut, all_wires);
                for j in (0..l0).rev() {
                    va.dbl(b, &cc0, r_odd0, 0, 0, None, false, all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) { va.sub1(b, &cc0, r_odd0, 0, 0, all_wires); }
                    else if j == 6 { va.add1(b, &cc0, r_odd0, 0, 0, all_wires); }
                }
            } else {
                for j in 0..l0 {
                    if matches!(j, 0 | 4 | 10 | 32) { va.sub1(b, &cc0, r_odd0, 0, 0, all_wires); }
                    else if j == 6 { va.add1(b, &cc0, r_odd0, 0, 0, all_wires); }
                    va.hlv(b, &cc0, r_odd0, 0, 0, None, false, all_wires);
                }
                add_2pow_m_mod_r_odd_0clean(b, &cc0, &va.cur, r_odd0, true, m_cut, all_wires);
            }
            va.finish(b, &cc0, all_wires);
        }
        if s >= 2 {
            for t in 0..4usize {
                let n_unk = 5 - t;
                if s > (1usize << n_unk) - 1 { continue; }
                for z in 0..t { b.x(r_8[z]); }
                let mut cc = Vec::with_capacity(2 + t);
                cc.push(g_flag);
                for z in 0..=t { cc.push(r_8[z]); }
                for bit in 0..(n_unk - 1) {
                    if (s >> (bit + 1)) & 1 != 0 {
                        b.zero_test(&cc, acc_8, z_4[t + bit], &pool_z);
                    }
                }
                for z in 0..t { b.x(r_8[z]); }
            }
        }
    }

    // 3. Step 2: subtract `(s_max(t) - (u_hi << 1)) * P` in `l0 + 5` halvings + `4` doublings -> `-u_lo * 2^{-l0} * P`!
    {
        let mut va_z = VirtualAccBoundedT::new(acc_8, 5);
        let apply_b_unit = |b: &mut Builder, cur_a: &[u16], b_idx: usize, is_add: bool| {
            for t in 0..5usize {
                if b_idx >= 5 - t { continue; }
                for z in 0..t { b.x(r_8[z]); }
                let mut cc = Vec::with_capacity(3 + t);
                cc.push(g_flag);
                for z in 0..=t { cc.push(r_8[z]); }
                let zb_opt = if b_idx >= 1 { Some(z_4[t + b_idx - 1]) } else { None };
                if let Some(zb) = zb_opt { b.x(zb); cc.push(zb); }
                if is_add {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, true, all_wires);
                } else {
                    b.reverse(|b| {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, false, all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_8[t..], None, true, all_wires);
                    });
                }
                if let Some(zb) = zb_opt { b.x(zb); }
                for z in 0..t { b.x(r_8[z]); }
            }
        };
        let apply_b_sub2m = |b: &mut Builder, cur_a: &[u16], b_idx: usize| {
            for t in 0..5usize {
                if b_idx >= 5 - t { continue; }
                for z in 0..t { b.x(r_8[z]); }
                let mut cc = Vec::with_capacity(3 + t);
                cc.push(g_flag);
                for z in 0..=t { cc.push(r_8[z]); }
                let zb_opt = if b_idx >= 1 { Some(z_4[t + b_idx - 1]) } else { None };
                if let Some(zb) = zb_opt { b.x(zb); cc.push(zb); }
                b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t..], &r_8[t..], false, m_cut, all_wires));
                if let Some(zb) = zb_opt { b.x(zb); }
                for z in 0..t { b.x(r_8[z]); }
            }
        };
        for j in 0..(l0 + 5) {
            if j < 5 { apply_b_unit(b, &va_z.cur, j, true); }
            if j >= 4 && j < 9 { apply_b_unit(b, &va_z.cur, j - 4, true); }
            if j >= 6 && j < 11 { apply_b_unit(b, &va_z.cur, j - 6, false); }
            if j >= 10 && j < 15 { apply_b_unit(b, &va_z.cur, j - 10, true); }
            if j >= 32 && j < 37 { apply_b_unit(b, &va_z.cur, j - 32, true); }
            if j >= l0 { apply_b_sub2m(b, &va_z.cur, j - l0); }
            if j < l0 + 4 { va_z.hlv(b, &en, r_8, all_wires); }
        }
        for _ in 0..4 { va_z.dbl(b, &en, r_8, all_wires); }
        va_z.finish(b, &en, all_wires);
    }

    // 4. Uniform `e = 1` shared unscale (`0` loop pairs!) -> `acc_8[t_8] = u_lo`, then restore `z_4` -> `acc_8`:
    shared_fast_echo_inv_halfpp_bounded_t(b, g_flag, acc_8, r_8, m_cut, &[1, 1, 1, 1, 1], false, all_wires);
    for t in 0..5usize {
        for z in 0..t { b.x(r_8[z]); }
        let mut cc = Vec::with_capacity(2 + t);
        cc.push(g_flag);
        for z in 0..=t { cc.push(r_8[z]); }
        for b_idx in 0..4usize {
            let dst = if b_idx < t { acc_8[b_idx] } else { acc_8[b_idx + 1] };
            mcswap(b, &cc, z_4[b_idx], dst, all_wires);
        }
        for z in 0..t { b.x(r_8[z]); }
    }
}

fn m1_band_specs_619_n131() -> Vec<M1BandSpec620> {
    let mut v = Vec::with_capacity(32);
    // t = 0 (22 bands: hi_zero=3:1, hi_zero=2:1, hi_zero=1:4, hi_zero=0:16)
    v.push(M1BandSpec620 { t_shift: 0, hi_zero_bits: 3, top_bits: 0, top_val: 0 });
    v.push(M1BandSpec620 { t_shift: 0, hi_zero_bits: 2, top_bits: 1, top_val: 1 });
    for tv in 4..8 { v.push(M1BandSpec620 { t_shift: 0, hi_zero_bits: 1, top_bits: 3, top_val: tv }); }
    for tv in 16..32 { v.push(M1BandSpec620 { t_shift: 0, hi_zero_bits: 0, top_bits: 5, top_val: tv }); }
    // t = 1 (6 bands: hi_zero=2:1, hi_zero=1:1, hi_zero=0:4)
    v.push(M1BandSpec620 { t_shift: 1, hi_zero_bits: 2, top_bits: 0, top_val: 0 });
    v.push(M1BandSpec620 { t_shift: 1, hi_zero_bits: 1, top_bits: 1, top_val: 1 });
    for tv in 4..8 { v.push(M1BandSpec620 { t_shift: 1, hi_zero_bits: 0, top_bits: 3, top_val: tv }); }
    // t = 2 (2 bands: hi_zero=1:1, hi_zero=0:1)
    v.push(M1BandSpec620 { t_shift: 2, hi_zero_bits: 1, top_bits: 0, top_val: 0 });
    v.push(M1BandSpec620 { t_shift: 2, hi_zero_bits: 0, top_bits: 1, top_val: 1 });
    // t = 3 (1 band), t >= 4 (`16 | r`, 1 band)
    v.push(M1BandSpec620 { t_shift: 3, hi_zero_bits: 0, top_bits: 0, top_val: 0 });
    v.push(M1BandSpec620 { t_shift: 4, hi_zero_bits: 0, top_bits: 0, top_val: 0 });
    v
}

fn toggle_m1_band_619_n131(b: &mut Builder, r_w: &[u16], spec: M1BandSpec620, tgt: u16, all_wires: &[u16]) {
    let n = r_w.len();
    debug_assert_eq!(n, 131);
    let n_eff = n - spec.hi_zero_bits;
    let top_start = n_eff - spec.top_bits;
    let need_ge124 = spec.top_bits == 0;
    let t_zeros = spec.t_shift.min(4);
    for z in 0..t_zeros { b.x(r_w[z]); }
    for j in 0..spec.top_bits {
        if (spec.top_val >> j) & 1 == 0 { b.x(r_w[top_start + j]); }
    }
    for j in n_eff..n { b.x(r_w[j]); }

    let mut pred = Vec::with_capacity(14);
    for z in 0..t_zeros { pred.push(r_w[z]); }
    if spec.t_shift < 4 { pred.push(r_w[spec.t_shift]); }
    for j in 0..spec.top_bits { pred.push(r_w[top_start + j]); }
    for j in n_eff..n { pred.push(r_w[j]); }

    if !need_ge124 {
        let pool = disjoint_pool(all_wires, &[&pred, &[tgt]]);
        b.mcx_dirty(&pred, tgt, &pool);
    } else {
        let pool = disjoint_pool(all_wires, &[&pred, &r_w[124..n_eff], &[tgt]]);
        b.mcx_dirty(&pred, tgt, &pool);
        b.zero_test(&pred, &r_w[124..n_eff], tgt, &pool);
    }

    for j in n_eff..n { b.x(r_w[j]); }
    for j in 0..spec.top_bits {
        if (spec.top_val >> j) & 1 == 0 { b.x(r_w[top_start + j]); }
    }
    for z in 0..t_zeros { b.x(r_w[z]); }
}

fn emit_m1_619_hi_n131<F: FnMut() -> u16>(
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
    assert_eq!(clean.len(), 126);
    let g_band = clean[0];
    let mut hi_bits: Vec<(M1BandSpec620, usize, u16)> = Vec::new();
    let c_u128 = 0x1_0000_03d1u128;

    for spec in m1_band_specs_619_n131() {
        if spec.t_shift < 4 {
            let n_eff = n - spec.hi_zero_bits;
            let top_start = n_eff - spec.top_bits;
            let w_eff = n_eff - spec.t_shift;
            toggle_m1_band_619_n131(b, r_w, spec, g_band, all_wires);
            b.cx(g_band, r_w[spec.t_shift]);
            if spec.top_val > 0 {
                for j in 0..spec.top_bits {
                    if (spec.top_val >> j) & 1 != 0 {
                        b.cx(g_band, r_w[top_start + j]);
                    }
                }
            }
            let r_mid = &r_w[spec.t_shift + 1..top_start];
            let mut b_w: Vec<u16> = Vec::with_capacity(w_eff - 125);
            b_w.push(r_w[spec.t_shift]);
            for j in 0..spec.top_bits {
                if 125 + b_w.len() < w_eff { b_w.push(r_w[top_start + j]); }
            }
            for j in n_eff..n {
                if 125 + b_w.len() < w_eff { b_w.push(r_w[j]); }
            }
            for z in 0..spec.t_shift {
                if 125 + b_w.len() < w_eff { b_w.push(r_w[z]); }
            }
            assert_eq!(125 + b_w.len(), w_eff);
            let mut rem: Vec<u16> = Vec::with_capacity(w_eff);
            rem.extend_from_slice(&clean[1..126]);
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

            let m124 = alloc_bit();
            b.hmr(clean[125], m124);
            hi_bits.push((spec, 124 + spec.t_shift, m124));
            for (idx, &bw) in b_w.iter().enumerate() {
                let mb = alloc_bit();
                b.cswap(g_band, clean[125], bw);
                b.hmr(clean[125], mb);
                hi_bits.push((spec, 125 + idx + spec.t_shift, mb));
            }

            if spec.top_val > 0 {
                for j in 0..spec.top_bits {
                    if (spec.top_val >> j) & 1 != 0 {
                        b.cx(g_band, r_w[top_start + j]);
                    }
                }
            }
            b.cx(g_band, r_w[spec.t_shift]);
            toggle_m1_band_619_n131(b, r_w, spec, g_band, all_wires);
        } else {
            // 16 | r && r >= 2^{124}: `rem` = `clean[1..126]` (125) + `[r[0], r[1]]` (2) = 127!
            toggle_m1_band_619_n131(b, r_w, spec, g_band, all_wires);
            let r_16 = &r_w[4..n]; // 127 wires
            let mut rem: Vec<u16> = Vec::with_capacity(127);
            rem.extend_from_slice(&clean[1..126]);
            rem.push(r_w[0]);
            rem.push(r_w[1]);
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

            let m128 = alloc_bit();
            b.hmr(clean[125], m128);
            hi_bits.push((spec, 128, m128));
            let m129 = alloc_bit();
            b.cswap(g_band, clean[125], r_w[0]);
            b.hmr(clean[125], m129);
            hi_bits.push((spec, 129, m129));
            let m130 = alloc_bit();
            b.cswap(g_band, clean[125], r_w[1]);
            b.hmr(clean[125], m130);
            hi_bits.push((spec, 130, m130));

            toggle_m1_band_619_n131(b, r_w, spec, g_band, all_wires);
        }
    }

    let mut m_k_lo: Vec<u16> = Vec::with_capacity(124);
    for j in 0..124usize {
        let mb = alloc_bit();
        b.hmr(clean[1 + j], mb);
        m_k_lo.push(mb);
    }
    M1Receipt620 { m_k_lo, hi_bits }
}

pub fn emit_mul_619_n131(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_mul_619_n131_impl(r, y_in, clean, pass, bit0, false, false)
}

pub fn emit_mul_619_n131_poison(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> (Builder, Vec<(&'static str, usize, usize)>, u16) {
    emit_mul_619_n131_impl(r, y_in, clean, pass, bit0, true, false)
}

fn emit_mul_619_n131_impl(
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
    assert_eq!(clean.len(), 126);
    assert_eq!(pass.len(), 106);
    let width = 619usize;
    let n_lo = 124usize;
    let k_shift = 9usize;
    let k_er = 8usize;
    {
        let mut lanes: Vec<u16> = Vec::with_capacity(width);
        lanes.extend_from_slice(r);
        lanes.extend_from_slice(y_in);
        lanes.extend_from_slice(clean);
        lanes.extend_from_slice(pass);
        lanes.sort_unstable();
        assert!(lanes.iter().copied().eq(0..width as u16), "emit_mul_619_n131 requires bijection on 0..619");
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

    // ---- STAGE 1B: `M1_619_Hi_n131` (`r >= 2^{124}`, 32 bands) ----
    let m1_rec = emit_m1_619_hi_n131(&mut b, r, y_in, clean, d0_ctrl, &mut alloc_bit, &all_wires);
    mark_stage("S1B_M1_Hi", &mut b.rows, &mut prev_len);

    // ---- STAGES 1A + 2 + 3: `A-Lo` (`512 <= r < 2^{124}`, `n_lo = 124`, 1-control `ymask`) ----
    emit_mul_619_alo_gen(&mut b, r, y_in, clean, pass, n_lo, &mut alloc_bit, false, false, false, &prime, &all_wires);
    mark_stage("S1A_S2_S3_ALo", &mut b.rows, &mut prev_len);

    // ---- STAGE 4: Unified Repayment on `A-Hi U B` (`r >= 2^{124}`) ----
    let l_lo: Vec<u16> = r.to_vec();
    let mut y_div: Vec<u16> = y_in.to_vec();
    let mut r_lo: Vec<u16> = clean.to_vec();
    let div_start = b.rows.len();
    let [r_top, sign, l_top, hi] = divide_reduced_619(&mut b, &l_lo, &mut y_div, &mut r_lo, k_shift);
    let div_end = b.rows.len();
    let y_orig_247 = y_div;
    assert_eq!(y_orig_247.len(), 247);
    assert_eq!(r_lo.len(), n);
    {
        let p_hi = disjoint_pool(&all_wires, &[&l_lo[124..131], &[hi]]);
        b.x(hi);
        b.zero_test(&[], &l_lo[124..131], hi, &p_hi);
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
        }).expect("I10_619 Walk1");
    }
    let walk1_end = b.rows.len();
    mark_stage("S4_Walk1_Fwd", &mut b.rows, &mut prev_len);

    let r_rev_hi: Vec<u16> = (0..n).map(|i| r_reg[n - i]).collect();
    let l_rev_hi: Vec<u16> = (0..n).map(|i| l_lo[n - 1 - i]).collect();
    let y_clean_115: &[u16] = &y_orig_247[132..247];
    let g_band = l_top;
    let mut m4_repay: Vec<M4RepayEntry> = Vec::new();

    let toggle_pred = |b: &mut Builder, pred: S3bBandPred, tgt: u16| {
        toggle_m4_band_pred_619(b, n, 8, 9, hi, &r_reg, pred, tgt, &all_wires);
    };

    // Free `l_lo[0]` on `B1..B7a` ONCE before `S4_Fwd`!
    for m_fin in 1..=7usize {
        let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_pred(&mut b, pred_m, g_band);
        if m_fin == 1 {
            b.cx(g_band, l_lo[0]);
        } else {
            let y_ex_g = y_orig_247[124 + m_fin];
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

    // ---- S4_Fwd: B1..B6a ----
    for m_fin in 1..=6usize {
        let k_fin = n + 1 - m_fin; // 131..=126
        let mut y_save: Vec<u16> = Vec::with_capacity(k_fin - 9);
        y_save.extend_from_slice(y_clean_115);
        y_save.push(hi);
        y_save.extend_from_slice(&y_orig_247[125 + m_fin..132]);
        assert_eq!(y_save.len(), k_fin - 9);

        // (a) t == 0 (odd r'): 1 SINGLE Top-1 band per `m_fin` using `horner_consume_k_lsb_top1_odd` (`k = 5, 4, 3, 2, 1, 1`)!
        {
            let k_lsb = if m_fin <= 5 { 6 - m_fin } else { 1 };
            let use_top1_wire = m_fin <= 5;
            let pred = S3bBandPred { m_fin, t_mode: 0, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, pred, g_band);
            b.cx(g_band, hi);
            b.cx(g_band, r_rev_hi[0]);
            if use_top1_wire { b.cx(g_band, r_reg[m_fin]); }

            let n_aux = 7 - k_lsb;
            let mut aux: Vec<u16> = Vec::with_capacity(n_aux);
            for j in 1..m_fin { aux.push(r_reg[j]); }
            aux.push(r_rev_hi[0]);
            if use_top1_wire { aux.push(r_reg[m_fin]); }
            assert_eq!(aux.len(), n_aux);

            let split_y = k_fin - 8 - k_lsb; // y_save.len() - (k_lsb - 1)
            let mut rem: Vec<u16> = Vec::with_capacity(k_fin);
            rem.extend_from_slice(&y_save[split_y..]);        // 0 .. k_lsb - 1
            rem.push(r_reg[0]);                               // k_lsb - 1 (0 after swap)
            rem.push(l_lo[0]);                                // k_lsb     (sign_W1)
            rem.extend_from_slice(&aux);                      // k_lsb + 1 .. 8 (u_pos[k_lsb+1..8])
            rem.extend_from_slice(&y_save[0..split_y]);       // 8 .. k_fin - k_lsb
            rem.extend_from_slice(&l_rev_hi[0..k_lsb]);       // k_fin - k_lsb .. k_fin (consumed u_pos[0..k_lsb])
            assert_eq!(rem.len(), k_fin);

            let r_mid = &r_rev_hi[1..k_fin - 1];
            let en = [g_band];
            horner_consume_k_lsb_top1_odd(&mut b, &en, &rem, &l_rev_hi[k_lsb..k_fin - 1], r_mid, k_lsb, &all_wires);
            negate_mod_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
            let m_uk = alloc_bit();
            b.cswap(g_band, rem[k_lsb - 1], l_rev_hi[k_lsb]);
            b.hmr(rem[k_lsb - 1], m_uk);
            b.cswap(g_band, rem[k_lsb - 1], l_rev_hi[k_lsb]);
            m4_repay.push(M4RepayEntry { pred, u_idx: k_lsb, m_bit: m_uk });
            gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, l_rev_hi[k_lsb], &all_wires);
            negate_mod_const_r_odd(&mut b, &[g_band, l_rev_hi[k_lsb]], &rem, r_mid, 1, 1, &all_wires);
            b.cswap(g_band, sign, l_rev_hi[k_lsb]);
            for j in (k_fin - k_lsb)..(k_fin - 1) { b.cswap(g_band, rem[j], l_rev_hi[j]); }
            for j in 0..(k_fin - k_lsb) { b.cswap(g_band, rem[j], l_rev_hi[j]); }
            for idx in 0..n_aux {
                let mb = alloc_bit();
                b.cswap(g_band, r_reg[0], aux[idx]);
                b.hmr(r_reg[0], mb);
                m4_repay.push(M4RepayEntry { pred, u_idx: k_lsb + 1 + idx, m_bit: mb });
            }
            if use_top1_wire { b.cx(g_band, r_reg[m_fin]); }
            b.cx(g_band, r_rev_hi[0]);
            toggle_pred(&mut b, pred, g_band);
        }

        // (b) t == 1 (`2 || r'`): `m=1: 2 bands (consume_1lsb); m=2: 1 band (consume_1lsb); m=3..6: 1 band (horner_t1)`!
        {
            let w_h = k_fin - 1;
            let consume_1lsb_t1 = m_fin <= 2;
            let use_top1_t1 = m_fin <= 3;
            let top_bits_t1 = if m_fin == 1 { 1usize } else { 0usize };
            let top_start_t1 = k_fin - 1 - top_bits_t1;
            for tv in 0..(1usize << top_bits_t1) {
                let pred = S3bBandPred { m_fin, t_mode: 1, top_bits: top_bits_t1, top_val: tv };
                toggle_pred(&mut b, pred, g_band);
                b.cx(g_band, hi);
                b.cx(g_band, l_rev_hi[0]);
                b.cx(g_band, r_rev_hi[1]);
                if use_top1_t1 { b.cx(g_band, r_reg[m_fin]); }
                for j in 0..top_bits_t1 {
                    if (tv >> j) & 1 != 0 { b.cx(g_band, r_rev_hi[top_start_t1 + j]); }
                }

                let mut aux_p: Vec<u16> = Vec::with_capacity(9);
                for j in 1..m_fin { aux_p.push(r_reg[j]); }
                aux_p.push(l_rev_hi[0]);
                aux_p.push(r_rev_hi[0]);
                aux_p.push(r_rev_hi[1]);
                if use_top1_t1 { aux_p.push(r_reg[m_fin]); }
                for j in 0..top_bits_t1 { aux_p.push(r_rev_hi[top_start_t1 + j]); }

                let mut rem: Vec<u16> = Vec::with_capacity(w_h);
                rem.push(r_reg[0]); // u_pos[1] (or 0 after swap when consume_1lsb)
                rem.push(l_lo[0]);  // sign_W1
                rem.extend_from_slice(&aux_p[0..5]); // u_pos[3..8]
                rem.extend_from_slice(&y_save);      // u_pos[8..k_fin-1]
                if consume_1lsb_t1 { rem.push(l_rev_hi[1]); } else { rem.push(aux_p[5]); }
                assert_eq!(rem.len(), w_h);

                let r_mid = &r_rev_hi[2..top_start_t1];
                let eff_tb = top_bits_t1 + 1;
                let eff_tv = tv | (1usize << top_bits_t1);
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
                for idx in 0..5usize {
                    let mb = alloc_bit();
                    b.cswap(g_band, r_reg[0], aux_p[idx]);
                    b.hmr(r_reg[0], mb);
                    m4_repay.push(M4RepayEntry { pred, u_idx: 3 + idx, m_bit: mb });
                }
                for j in 0..top_bits_t1 {
                    if (tv >> j) & 1 != 0 { b.cx(g_band, r_rev_hi[top_start_t1 + j]); }
                }
                if use_top1_t1 { b.cx(g_band, r_reg[m_fin]); }
                b.cx(g_band, r_rev_hi[1]);
                b.cx(g_band, l_rev_hi[0]);
                toggle_pred(&mut b, pred, g_band);
            }
        }

        // (c) t >= 2 (`4 | r'`): `m=1, 2` split into `t == 2` + `t >= 3`; `m=3..6` unified `t >= 2`!
        if m_fin <= 2 {
            // t == 2:
            {
                let w_2 = k_fin - 2; // 129 or 128
                let pred = S3bBandPred { m_fin, t_mode: 2, top_bits: 0, top_val: 0 };
                toggle_pred(&mut b, pred, g_band);
                b.cx(g_band, hi);
                b.cx(g_band, l_rev_hi[0]);
                b.cx(g_band, r_rev_hi[2]);
                if m_fin == 1 { b.cx(g_band, r_reg[1]); }
                let mut aux_2: Vec<u16> = Vec::with_capacity(5);
                if m_fin == 2 { aux_2.push(r_reg[1]); }
                aux_2.push(l_rev_hi[0]);
                aux_2.push(r_rev_hi[0]);
                aux_2.push(r_rev_hi[1]);
                aux_2.push(r_rev_hi[2]);
                if m_fin == 1 { aux_2.push(r_reg[1]); }
                assert_eq!(aux_2.len(), 5);

                let mut rem: Vec<u16> = Vec::with_capacity(w_2);
                rem.push(r_reg[0]); // u_pos[2]
                rem.push(l_lo[0]);  // sign_W1
                rem.extend_from_slice(&aux_2[0..4]); // u_pos[4..8]
                rem.extend_from_slice(&y_save);      // u_pos[8..k_fin-1]
                rem.push(aux_2[4]); // 0 after swap
                assert_eq!(rem.len(), w_2);
                let r_mid = &r_rev_hi[3..k_fin - 1];
                let en = [g_band];
                horner_t2_const_r_odd(&mut b, &en, &rem, &l_rev_hi[2..k_fin - 1], l_rev_hi[1], r_mid, 1, 1, &all_wires);
                complement_minus1_const_r_odd(&mut b, &[g_band, sign], &rem, r_mid, 1, 1, &all_wires);
                b.ccx(g_band, sign, l_rev_hi[1]);
                let m_u3 = alloc_bit();
                b.cswap(g_band, rem[0], l_rev_hi[3]);
                b.hmr(rem[0], m_u3);
                b.cswap(g_band, rem[0], l_rev_hi[3]);
                m4_repay.push(M4RepayEntry { pred, u_idx: 3, m_bit: m_u3 });
                gt_const_r_half_odd(&mut b, &en, &rem, r_mid, 1, 1, l_rev_hi[3], &all_wires);
                {
                    let n_mid = r_mid.len();
                    b.x(rem[w_2 - 1]);
                    for i in 0..n_mid { b.cx(r_mid[i], rem[i]); }
                    let p_eq = disjoint_pool(&all_wires, &[&rem, &[g_band, l_rev_hi[1], l_rev_hi[3]]]);
                    b.zero_test(&[g_band, l_rev_hi[1], rem[w_2 - 1], rem[w_2 - 2]], &rem[0..n_mid], l_rev_hi[3], &p_eq);
                    for i in 0..n_mid { b.cx(r_mid[i], rem[i]); }
                    b.x(rem[w_2 - 1]);
                }
                complement_minus1_const_r_odd(&mut b, &[g_band, l_rev_hi[3]], &rem, r_mid, 1, 1, &all_wires);
                b.ccx(g_band, l_rev_hi[3], l_rev_hi[1]);
                b.cswap(g_band, sign, l_rev_hi[3]);
                for j in 0..(w_2 - 1) { b.cswap(g_band, rem[j], l_rev_hi[2 + j]); }
                let m_u2 = alloc_bit();
                b.hmr(r_reg[0], m_u2);
                m4_repay.push(M4RepayEntry { pred, u_idx: 2, m_bit: m_u2 });
                for idx in 0..4usize {
                    let mb = alloc_bit();
                    b.cswap(g_band, r_reg[0], aux_2[idx]);
                    b.hmr(r_reg[0], mb);
                    m4_repay.push(M4RepayEntry { pred, u_idx: 4 + idx, m_bit: mb });
                }
                if m_fin == 1 { b.cx(g_band, r_reg[1]); }
                b.cx(g_band, r_rev_hi[2]);
                b.cx(g_band, l_rev_hi[0]);
                toggle_pred(&mut b, pred, g_band);
            }
            // t >= 3:
            {
                let w_3 = k_fin - 3; // 128 or 127
                let pred = S3bBandPred { m_fin, t_mode: 3, top_bits: 0, top_val: 0 };
                toggle_pred(&mut b, pred, g_band);
                b.cx(g_band, hi);
                b.cx(g_band, l_rev_hi[0]);
                let mut aux_3: Vec<u16> = Vec::with_capacity(4);
                if m_fin == 2 { aux_3.push(r_reg[1]); }
                aux_3.push(l_rev_hi[0]);
                aux_3.push(r_rev_hi[0]);
                aux_3.push(r_rev_hi[1]);
                if m_fin == 1 { aux_3.push(r_rev_hi[2]); }
                assert_eq!(aux_3.len(), 4);

                let mut rem: Vec<u16> = Vec::with_capacity(w_3);
                rem.push(r_reg[0]); // u_pos[3]
                rem.push(l_lo[0]);  // sign_W1
                rem.extend_from_slice(&aux_3[0..3]); // u_pos[5..8]
                rem.extend_from_slice(&y_save);      // u_pos[8..k_fin-1]
                rem.push(aux_3[3]); // 0 after swap
                assert_eq!(rem.len(), w_3);
                let m_8 = &r_rev_hi[3..k_fin - 1];
                let en = [g_band];
                horner_even_eighth_top1_ctrl(&mut b, &en, &rem, &l_rev_hi[3..k_fin - 1], l_rev_hi[1], l_rev_hi[2], m_8, &prime, &all_wires);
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
                for j in 0..(w_3 - 1) { b.cswap(g_band, rem[j], l_rev_hi[3 + j]); }
                let m_u3 = alloc_bit();
                b.hmr(r_reg[0], m_u3);
                m4_repay.push(M4RepayEntry { pred, u_idx: 3, m_bit: m_u3 });
                for idx in 0..3usize {
                    let mb = alloc_bit();
                    b.cswap(g_band, r_reg[0], aux_3[idx]);
                    b.hmr(r_reg[0], mb);
                    m4_repay.push(M4RepayEntry { pred, u_idx: 5 + idx, m_bit: mb });
                }
                b.cx(g_band, l_rev_hi[0]);
                toggle_pred(&mut b, pred, g_band);
            }
        } else {
            // B3a..B6a t >= 2:
            let w_q = k_fin - 2;
            let pred = S3bBandPred { m_fin, t_mode: 4, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, pred, g_band);
            b.cx(g_band, hi);
            b.cx(g_band, l_rev_hi[0]);
            let mut aux_q: Vec<u16> = Vec::with_capacity(9);
            for j in 1..m_fin { aux_q.push(r_reg[j]); }
            aux_q.push(l_rev_hi[0]);
            aux_q.push(r_rev_hi[0]);
            aux_q.push(r_rev_hi[1]);
            let mut rem: Vec<u16> = Vec::with_capacity(w_q);
            rem.push(r_reg[0]); // u_pos[2]
            rem.push(l_lo[0]);  // sign_W1
            rem.extend_from_slice(&aux_q[0..4]); // u_pos[4..8]
            rem.extend_from_slice(&y_save);      // u_pos[8..k_fin-1]
            rem.push(aux_q[4]); // 0 after swap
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
            for idx in 0..4usize {
                let mb = alloc_bit();
                b.cswap(g_band, r_reg[0], aux_q[idx]);
                b.hmr(r_reg[0], mb);
                m4_repay.push(M4RepayEntry { pred, u_idx: 4 + idx, m_bit: mb });
            }
            b.cx(g_band, l_rev_hi[0]);
            toggle_pred(&mut b, pred, g_band);
        }
    }
    mark_stage("S4_Fwd_B1_to_B6a", &mut b.rows, &mut prev_len);

    // ---- S4_Fwd: B7a (`m_fin == 7, k_fin == 125`, 1-LSB consume) ----
    {
        let pred = S3bBandPred { m_fin: 7, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_pred(&mut b, pred, g_band);
        b.cx(g_band, hi);
        let mut c_b7a: Vec<u16> = Vec::with_capacity(124);
        c_b7a.push(r_reg[0]); // 0 after swap
        c_b7a.push(l_lo[0]);  // sign_W1
        c_b7a.extend_from_slice(&r_reg[1..7]); // u_pos[2..8]
        c_b7a.extend_from_slice(y_clean_115);  // u_pos[8..123]
        c_b7a.push(hi);       // u_pos[123]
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
        for idx in 0..6usize {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], r_reg[1 + idx]);
            b.hmr(r_reg[0], mb);
            m4_repay.push(M4RepayEntry { pred, u_idx: 2 + idx, m_bit: mb });
        }
        toggle_pred(&mut b, pred, g_band);
    }

    // ---- S4_Fwd: B9+ (`m_fin >= 9, k_fin <= 123`) ----
    {
        let pred = S3bBandPred { m_fin: 9, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_pred(&mut b, pred, g_band);
        let mut acc: Vec<u16> = Vec::with_capacity(123);
        acc.push(r_reg[0]); // u_pos[0]
        acc.extend_from_slice(&r_reg[2..9]); // u_pos[1..8]
        acc.extend_from_slice(&y_clean_115[0..114]); // u_pos[8..122]
        acc.push(y_clean_115[114]); // 0 after swap
        assert_eq!(acc.len(), 123);
        let mask_bit = r_reg[1];
        let en = [g_band];
        horner_masked_ge4_0clean_ctrl(&mut b, &en, &acc, mask_bit, &l_rev_hi[0..122], &r_rev_hi[0..123], &prime, &all_wires);
        negate_mod_0clean(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..123], &all_wires);
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..123], &en, &[mask_bit]]);
        b.ccx(g_band, acc[122], mask_bit);
        b.x(acc[122]);
        b.ttk_gt(&[g_band, acc[122]], &acc[0..122], &r_rev_hi[1..123], mask_bit, &pool);
        b.x(acc[122]);
        negate_mod_0clean(&mut b, &[g_band, mask_bit], &acc, &r_rev_hi[0..123], &all_wires);
        b.cswap(g_band, sign, mask_bit);
        let m2 = acc[122];
        for j in 0..122usize {
            let p_z = disjoint_pool(&all_wires, &[&r_rev_hi[j + 1..123], &[g_band, m2]]);
            b.cx(g_band, m2);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..123], m2, &p_z);
            mcswap(&mut b, &[g_band, m2], acc[j], l_rev_hi[j], &all_wires);
            b.zero_test(&[g_band], &r_rev_hi[j + 1..123], m2, &p_z);
            b.cx(g_band, m2);
        }
        b.cswap(g_band, r_reg[1], y_clean_115[114]);
        let mb0 = alloc_bit();
        b.hmr(r_reg[0], mb0);
        m4_repay.push(M4RepayEntry { pred, u_idx: 0, m_bit: mb0 });
        for idx in 0..7usize {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], r_reg[2 + idx]);
            b.hmr(r_reg[0], mb);
            m4_repay.push(M4RepayEntry { pred, u_idx: 1 + idx, m_bit: mb });
        }
        toggle_pred(&mut b, pred, g_band);
    }

    // ---- S4_Fwd: B8a (`m_fin == 8, k_fin == 124`, runs LAST -> moves sign_W1 to l_top!) ----
    {
        let pred = S3bBandPred { m_fin: 8, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_pred(&mut b, pred, g_band);
        let mut c_b8a: Vec<u16> = Vec::with_capacity(123);
        c_b8a.push(r_reg[0]); // 0 after swap
        c_b8a.push(r_reg[1]); // sign_W1
        c_b8a.extend_from_slice(&r_reg[2..8]); // u_pos[2..8]
        c_b8a.extend_from_slice(y_clean_115);  // u_pos[8..123]
        assert_eq!(c_b8a.len(), 123);
        let en = [g_band];
        horner_consume_lsb_top1_ctrl(&mut b, &en, &c_b8a, &l_rev_hi[1..123], l_rev_hi[0], &r_rev_hi[0..123], &prime, &all_wires);
        let mut acc = c_b8a.clone();
        acc.push(l_rev_hi[0]);
        negate_mod_0clean_top1(&mut b, &[g_band, sign], &acc, &r_rev_hi[0..123], &all_wires);
        let m_u1 = alloc_bit();
        b.cswap(g_band, acc[0], l_rev_hi[1]);
        b.hmr(acc[0], m_u1);
        b.cswap(g_band, acc[0], l_rev_hi[1]);
        m4_repay.push(M4RepayEntry { pred, u_idx: 1, m_bit: m_u1 });
        let pool = disjoint_pool(&all_wires, &[&acc, &r_rev_hi[1..123], &en, &[l_rev_hi[1]]]);
        b.ccx(g_band, acc[123], l_rev_hi[1]);
        b.x(acc[123]);
        b.ttk_gt(&[g_band, acc[123], acc[122]], &acc[0..122], &r_rev_hi[1..123], l_rev_hi[1], &pool);
        b.x(acc[123]);
        negate_mod_0clean_top1(&mut b, &[g_band, l_rev_hi[1]], &acc, &r_rev_hi[0..123], &all_wires);
        b.cswap(g_band, sign, l_rev_hi[1]);
        for j in 0..123 { b.cswap(g_band, c_b8a[j], l_rev_hi[j]); }
        for idx in 0..6usize {
            let mb = alloc_bit();
            b.cswap(g_band, r_reg[0], r_reg[2 + idx]);
            b.hmr(r_reg[0], mb);
            m4_repay.push(M4RepayEntry { pred, u_idx: 2 + idx, m_bit: mb });
        }
        b.cswap(g_band, r_reg[0], r_reg[1]);
        toggle_pred(&mut b, pred, g_band);
        b.swap(r_reg[0], l_top);
    }

    // Move B9+ sign_W1 -> `l_top`, B1..B7a sign_W1 -> `l_top`, undo g-trick!
    {
        let p_b9 = disjoint_pool(&all_wires, &[&r_reg[1..9], &[hi, r_reg[0]]]);
        b.zero_test(&[hi], &r_reg[1..9], r_reg[0], &p_b9);
        b.cswap(r_reg[0], y_clean_115[114], l_top);
        b.zero_test(&[hi], &r_reg[1..9], r_reg[0], &p_b9);
    }
    {
        let p_17 = disjoint_pool(&all_wires, &[&r_reg[1..8], &[r_reg[0]]]);
        b.x(r_reg[0]);
        b.zero_test(&[], &r_reg[1..8], r_reg[0], &p_17);
        b.cswap(r_reg[0], l_lo[0], l_top);
        b.zero_test(&[], &r_reg[1..8], r_reg[0], &p_17);
        b.x(r_reg[0]);
        for m_fin in (1..=7usize).rev() {
            let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, pred_m, r_reg[0]);
            if m_fin == 1 {
                b.cx(r_reg[0], l_lo[0]);
            } else {
                let y_ex_g = y_orig_247[124 + m_fin];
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
    mark_stage("S4_Fwd_B7a_B8a_B9", &mut b.rows, &mut prev_len);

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
        }).expect("I10_619 Walk2");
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
        for t_eff in 0..=4usize {
            let t_zeros = t_eff.min(4);
            for z in 0..t_zeros { b.x(l_lo[z]); }
            let mut pred = Vec::with_capacity(6);
            for z in 0..t_zeros { pred.push(l_lo[z]); }
            if t_eff < 4 { pred.push(l_lo[t_eff]); }
            let pool = disjoint_pool(&all_wires, &[&pred, &l_lo[124..131], &[g_z]]);
            b.mcx_dirty(&pred, g_z, &pool);
            b.zero_test(&pred, &l_lo[124..131], g_z, &pool);
            for j in 0..124usize {
                b.cz_via_dirty(g_z, k_n[j + t_eff], m1_rec.m_k_lo[j], d0_ctrl);
            }
            b.zero_test(&pred, &l_lo[124..131], g_z, &pool);
            b.mcx_dirty(&pred, g_z, &pool);
            for z in 0..t_zeros { b.x(l_lo[z]); }
        }
        let mut idx = 0usize;
        while idx < m1_rec.hi_bits.len() {
            let spec = m1_rec.hi_bits[idx].0;
            toggle_m1_band_619_n131(&mut b, &l_lo, spec, g_z, &all_wires);
            while idx < m1_rec.hi_bits.len() && m1_rec.hi_bits[idx].0 == spec {
                let (_, k_idx, mb) = m1_rec.hi_bits[idx];
                b.cz_via_dirty(g_z, k_n[k_idx], mb, d0_ctrl);
                idx += 1;
            }
            toggle_m1_band_619_n131(&mut b, &l_lo, spec, g_z, &all_wires);
        }
    }

    let rev_s51: Vec<Row> = b.rows[s51_start..s51_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_s51);
    let rev_w2: Vec<Row> = b.rows[walk2_start..walk2_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_w2);
    mark_stage("S4_Walk2_Z_Rev", &mut b.rows, &mut prev_len);

    // ---- STAGE 4 REV (`S4_Rev`: B9+ -> G1(B1) -> G2(B2+B3a) -> G3(B4a+B5a+B6a) -> G4(B7a+B8a+B9-Big)) ----
    {
        let z_alo = [hi, r_reg[1], r_reg[2], r_reg[3], r_reg[4], r_reg[5], r_reg[6], r_reg[7]];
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
            if m_fin == 9 {
                let e = entries[i];
                let hi_end = 130 - e.u_idx;
                for z in 1..9 { b.x(r_reg[z]); }
                let mut c_b9 = Vec::with_capacity(9);
                c_b9.push(hi);
                for z in 1..9 { c_b9.push(r_reg[z]); }
                let p_z = disjoint_pool(&all_wires, &[&c_b9, &r_reg[9..=hi_end], &[g_rep, l_rev_hi[e.u_idx], d0_ctrl]]);
                b.mcx_dirty(&c_b9, g_rep, &p_z);
                b.zero_test(&c_b9, &r_reg[9..=hi_end], g_rep, &p_z);
                b.cz_via_dirty(g_rep, l_rev_hi[e.u_idx], e.m_bit, d0_ctrl);
                b.zero_test(&c_b9, &r_reg[9..=hi_end], g_rep, &p_z);
                b.mcx_dirty(&c_b9, g_rep, &p_z);
                for z in 1..9 { b.x(r_reg[z]); }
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

    // 1. S4_Rev B9+ (`m_fin >= 9, k_fin <= 123`):
    //    - B9-Tiny (`3 <= r' < 256`, `r_odd >= 3`): `11`-bit `acc_11`, `7` bits (`s = 1..127`)
    //    - B9-Med (`256 <= r' < 2^{57}`): `solve_small_cached_pr(w_sm = 57, k_bits = 8)` (`~1.0M` raw!)
    //    - B9-Big (`r' >= 2^{57}`): aligned into Group 4 (`B7a + B8a + B9-Big`, `L = 199`)!
    {
        let g9 = r_reg[0];
        let pred = S3bBandPred { m_fin: 9, t_mode: 5, top_bits: 0, top_val: 0 };
        toggle_pred(&mut b, pred, g9);
        let mut acc: Vec<u16> = Vec::with_capacity(123);
        acc.extend_from_slice(&r_reg[2..9]); // 7 wires
        acc.push(y_clean_115[114]);          // 1 wire -> acc[0..8]
        acc.extend_from_slice(&y_clean_115[0..114]); // acc[8..122]
        acc.push(r_reg[1]);                  // acc[122]
        assert_eq!(acc.len(), 123);
        let r_123 = &r_rev_hi[0..123];
        let m2 = acc[122];
        for j in 0..122usize {
            let p_z = disjoint_pool(&all_wires, &[&r_123[j + 1..123], &[g9, m2]]);
            b.cx(g9, m2);
            b.zero_test(&[g9], &r_123[j + 1..123], m2, &p_z);
            mcswap(&mut b, &[g9, m2], acc[j], l_rev_hi[j], &all_wires);
            b.zero_test(&[g9], &r_123[j + 1..123], m2, &p_z);
            b.cx(g9, m2);
        }
        negate_mod_0clean(&mut b, &[g9, sign], &acc, r_123, &all_wires);
        {
            let pool = disjoint_pool(&all_wires, &[&acc, &r_123[1..123], &[g9, sign]]);
            b.ccx(g9, acc[122], sign);
            b.x(acc[122]);
            b.ttk_gt(&[g9, acc[122]], &acc[0..122], &r_123[1..123], sign, &pool);
            b.x(acc[122]);
        }
        negate_mod_0clean(&mut b, &[g9, l_top], &acc, r_123, &all_wires);
        // Extract parity bits `u_pos[0..8]` using `C^{-1} mod 256 = 49 = 1 + 16 + 32`!
        {
            let p_m = disjoint_pool(&all_wires, &[&acc[0..8]]);
            b.ttk_ctrl_add(&[], &acc[0..4], &acc[4..8], None, &p_m);
            b.ttk_ctrl_add(&[], &acc[0..3], &acc[5..8], None, &p_m);
            let pool = disjoint_pool(&all_wires, &[&acc[0..8], &r_123[0..8], &l_rev_hi[0..8], &[g9]]);
            for b_idx in 0..8usize {
                for z in 0..=b_idx { b.x(r_123[z]); }
                let mut cc = Vec::with_capacity(b_idx + 3);
                cc.push(g9);
                for z in 0..=b_idx { cc.push(r_123[z]); }
                cc.push(acc[b_idx]);
                b.mcx_dirty(&cc, l_rev_hi[b_idx], &pool);
                for z in 0..=b_idx { b.x(r_123[z]); }
            }
            b.ttk_ctrl_sub(&[], &acc[0..3], &acc[5..8], None, &p_m);
            b.ttk_ctrl_sub(&[], &acc[0..4], &acc[4..8], None, &p_m);
        }
        b.reverse(|b| horner_masked_ge4_0clean_ctrl(b, &[g9], &acc, sign, &l_rev_hi[0..122], r_123, &prime, &all_wires));

        // Case 2a (B9-Tiny): `3 <= r' < 256 && r_odd >= 3` (`r_123[8..123] == 0`):
        {
            let p_sm = disjoint_pool(&all_wires, &[r_123, &[g9, sign]]);
            b.zero_test(&[g9], &r_123[8..123], sign, &p_sm);
            for t_p in 0..8usize {
                for z in 0..t_p { b.x(r_123[z]); }
                let mut pos_c = Vec::with_capacity(t_p + 2);
                pos_c.push(g9);
                for z in 0..=t_p { pos_c.push(r_123[z]); }
                b.zero_test(&pos_c, &r_123[t_p + 1..123], sign, &p_sm);
                for z in 0..t_p { b.x(r_123[z]); }
            }
            let en_sm = [g9, sign];
            let acc_11 = &acc[0..11];
            let r_11 = &r_123[0..11];
            let r_8 = &r_123[0..8];
            let z_sm = &acc[11..18]; // 7 bits!
            for s_t in 0..6usize {
                for z in 0..=s_t { b.x(r_11[z]); }
                let mut cc = Vec::with_capacity(s_t + 3);
                cc.push(g9); cc.push(sign);
                for z in 0..=s_t { cc.push(r_11[z]); }
                b.reverse(|b| double_mod_even_iron_safe(b, &cc, &acc_11[s_t + 1..], &r_11[s_t + 1..], None, acc_11[s_t], &all_wires));
                for z in 0..=s_t { b.x(r_11[z]); }
            }
            let add_unit_sm = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_add: bool| {
                for t in 0..7usize {
                    if s_cur >= (1usize << (7 - t)) { continue; }
                    for z in 0..t { b.x(r_11[z]); }
                    let mut cc = Vec::with_capacity(t + 3);
                    cc.push(g9); cc.push(sign);
                    for z in 0..=t { cc.push(r_11[z]); }
                    if is_add {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_11[t..], None, false, &all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_11[t..], None, true, &all_wires);
                    } else {
                        b.reverse(|b| {
                            b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_11[t..], None, false, &all_wires));
                            super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_11[t..], None, true, &all_wires);
                        });
                    }
                    for z in 0..t { b.x(r_11[z]); }
                }
            };
            let pool_zsm = disjoint_pool(&all_wires, &[acc_11, r_11, z_sm, &en_sm]);
            for s in 1..=127usize {
                let odd_s = (s & 1) == 1;
                let mut va = VirtualAccBoundedT::new(acc_11, 7);
                if odd_s {
                    add_unit_sm(&mut b, &va.cur, s, true);
                    for j in (0..256usize).rev() {
                        va.dbl(&mut b, &en_sm, r_11, &all_wires);
                        if matches!(j, 32 | 10 | 4 | 0) { add_unit_sm(&mut b, &va.cur, s, false); }
                        else if j == 6 { add_unit_sm(&mut b, &va.cur, s, true); }
                    }
                } else {
                    for j in 0..256usize {
                        if matches!(j, 0 | 4 | 10 | 32) { add_unit_sm(&mut b, &va.cur, s, false); }
                        else if j == 6 { add_unit_sm(&mut b, &va.cur, s, true); }
                        va.hlv(&mut b, &en_sm, r_11, &all_wires);
                    }
                    add_unit_sm(&mut b, &va.cur, s, true);
                }
                va.finish(&mut b, &en_sm, &all_wires);

                let bl = (usize::BITS - s.leading_zeros()) as usize;
                for t in 0..7usize {
                    let n_unk = 7 - t;
                    if s > (1usize << n_unk) - 1 || t + bl >= 8 { continue; }
                    for z in 0..t { b.x(r_11[z]); }
                    let mut cc = Vec::with_capacity(t + 3);
                    cc.push(g9); cc.push(sign);
                    for z in 0..=t { cc.push(r_11[z]); }
                    let mut acc_and_rhi: Vec<u16> = Vec::with_capacity(11 + 8 - (t + bl));
                    acc_and_rhi.extend_from_slice(acc_11);
                    acc_and_rhi.extend_from_slice(&r_8[t + bl..8]);
                    for bit in 0..n_unk {
                        if (s >> bit) & 1 != 0 {
                            b.zero_test(&cc, acc_11, z_sm[t + bit], &pool_zsm);
                            b.zero_test(&cc, &acc_and_rhi, z_sm[t + bit], &pool_zsm);
                        }
                    }
                    for z in 0..t { b.x(r_11[z]); }
                }
            }
            let mut va_z = VirtualAcc::new(acc_11);
            let apply_bit_sm = |b: &mut Builder, cur_a: &[u16], b_idx: usize, is_add: bool| {
                for t in 0..(7 - b_idx) {
                    for z in 0..t { b.x(r_11[z]); }
                    let zb = z_sm[t + b_idx];
                    b.x(zb);
                    let mut cc = Vec::with_capacity(t + 4);
                    cc.push(g9); cc.push(sign);
                    for z in 0..=t { cc.push(r_11[z]); }
                    cc.push(zb);
                    if is_add {
                        b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_11[t..], None, false, &all_wires));
                        super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_11[t..], None, true, &all_wires);
                    } else {
                        b.reverse(|b| {
                            b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_11[t..], None, false, &all_wires));
                            super::div_622::double_mod_odd_only_0clean_norot(b, &cc, &cur_a[t..], &r_11[t..], None, true, &all_wires);
                        });
                    }
                    b.x(zb);
                    for z in 0..t { b.x(r_11[z]); }
                }
            };
            for j in 0..(256 + 7) {
                if j < 7 { apply_bit_sm(&mut b, &va_z.cur, j, true); }
                if j >= 4 && j < 11 { apply_bit_sm(&mut b, &va_z.cur, j - 4, true); }
                if j >= 6 && j < 13 { apply_bit_sm(&mut b, &va_z.cur, j - 6, false); }
                if j >= 10 && j < 17 { apply_bit_sm(&mut b, &va_z.cur, j - 10, true); }
                if j >= 32 && j < 39 { apply_bit_sm(&mut b, &va_z.cur, j - 32, true); }
                if j >= 256 { apply_bit_sm(&mut b, &va_z.cur, j - 256, false); }
                if j < 256 + 6 { va_z.hlv(&mut b, &en_sm, r_11, None, &all_wires); }
            }
            for _ in 0..6 { va_z.dbl(&mut b, &en_sm, r_11, None, &all_wires); }
            va_z.finish(&mut b, &en_sm, &all_wires);
            let f_mv = acc_11[0];
            let f_hi = acc_11[1];
            for j in 0..7usize {
                let p_f = disjoint_pool(&all_wires, &[r_8, &[g9, sign, f_mv, f_hi, z_sm[j], l_rev_hi[j]]]);
                b.ccx(g9, sign, f_hi);
                b.zero_test(&[g9, sign], &r_8[j + 1..8], f_hi, &p_f);
                b.mcx_dirty(&[g9, sign, f_hi], f_mv, &p_f);
                b.zero_test(&[g9, sign, f_hi], &r_8[0..=j], f_mv, &p_f);
                mcswap(&mut b, &[g9, sign, f_mv], z_sm[j], l_rev_hi[j], &all_wires);
                b.zero_test(&[g9, sign, f_hi], &r_8[0..=j], f_mv, &p_f);
                b.mcx_dirty(&[g9, sign, f_hi], f_mv, &p_f);
                b.zero_test(&[g9, sign], &r_8[j + 1..8], f_hi, &p_f);
                b.ccx(g9, sign, f_hi);
            }
            for t_p in 0..8usize {
                for z in 0..t_p { b.x(r_123[z]); }
                let mut pos_c = Vec::with_capacity(t_p + 2);
                pos_c.push(g9);
                for z in 0..=t_p { pos_c.push(r_123[z]); }
                b.zero_test(&pos_c, &r_123[t_p + 1..123], sign, &p_sm);
                for z in 0..t_p { b.x(r_123[z]); }
            }
            b.zero_test(&[g9], &r_123[8..123], sign, &p_sm);
        }

        // Case 2b (B9-Med): `256 <= r' < 2^{57}` (`r_123[57..123] == 0 && r_123[8..57] != 0`):
        // Uses `solve_small_cached_pr(w_sm = 57, k_bits = 8)`: `p_r = acc[57..114]`, `z_dst = acc[114..122]`, `c_ov = acc[122]`!
        {
            let p_med = disjoint_pool(&all_wires, &[&r_123[8..123], &[g9, sign]]);
            b.zero_test(&[g9], &r_123[57..123], sign, &p_med);
            b.zero_test(&[g9], &r_123[8..123], sign, &p_med);
            let en_m = [g9, sign];
            let acc_57 = &acc[0..57];
            let r_57 = &r_123[0..57];
            let p_r = &acc[57..114];
            let z_dst = &acc[114..122];
            let c_ov = acc[122];
            for s_t in 0..8usize {
                for z in 0..=s_t { b.x(r_57[z]); }
                let mut cc = Vec::with_capacity(s_t + 3);
                cc.push(g9); cc.push(sign);
                for z in 0..=s_t { cc.push(r_57[z]); }
                b.reverse(|b| double_mod_even_iron_safe(b, &cc, &acc_57[s_t + 1..], &r_57[s_t + 1..], None, acc_57[s_t], &all_wires));
                for z in 0..=s_t { b.x(r_57[z]); }
            }
            solve_small_cached_pr(&mut b, &en_m, acc_57, r_57, p_r, z_dst, c_ov, 8, &all_wires);
            for t in 0..8usize {
                for z in 0..t { b.x(r_57[z]); }
                let mut cc = Vec::with_capacity(t + 3);
                cc.push(g9); cc.push(sign);
                for z in 0..=t { cc.push(r_57[z]); }
                for j in t..8usize {
                    mcswap(&mut b, &cc, z_dst[j], l_rev_hi[j], &all_wires);
                }
                for z in 0..t { b.x(r_57[z]); }
            }
            b.zero_test(&[g9], &r_123[8..123], sign, &p_med);
            b.zero_test(&[g9], &r_123[57..123], sign, &p_med);
        }

        // Case 1 (B9-Big): `r' >= 2^{57}` (`r_123[57..123] != 0`) -> align into Group 4 (`B7a + B8a + B9-Big`)!
        {
            let p_big = disjoint_pool(&all_wires, &[&r_123[57..123], &[g9, sign]]);
            b.cx(g9, sign);
            b.zero_test(&[g9], &r_123[57..123], sign, &p_big);
            for s_t in 0..8usize {
                for z in 0..=s_t { b.x(r_123[z]); }
                let mut cc = Vec::with_capacity(s_t + 3);
                cc.push(g9); cc.push(sign);
                for z in 0..=s_t { cc.push(r_123[z]); }
                b.reverse(|b| double_mod_even_iron_safe(b, &cc, &acc[s_t + 1..], &r_123[s_t + 1..], None, acc[s_t], &all_wires));
                for z in 0..=s_t { b.x(r_123[z]); }
            }
            for t in 1..=2usize {
                for z in 0..t { b.x(r_123[z]); }
                let mut cc = Vec::with_capacity(t + 3);
                cc.push(g9); cc.push(sign);
                for z in 0..=t { cc.push(r_123[z]); }
                let p_l0 = disjoint_pool(&all_wires, &[&cc, &[l_rev_hi[0]]]);
                b.mcx_dirty(&cc, l_rev_hi[0], &p_l0);
                for z in 0..t { b.x(r_123[z]); }
            }
            for t in 0..8usize {
                for z in 0..t { b.x(r_123[z]); }
                let mut cc = Vec::with_capacity(t + 3);
                cc.push(g9); cc.push(sign);
                for z in 0..=t { cc.push(r_123[z]); }
                for j in t..8usize {
                    mcswap(&mut b, &cc, acc[j], l_rev_hi[j], &all_wires);
                }
                for z in 0..t { b.x(r_123[z]); }
            }
            mcswap(&mut b, &[g9, sign], r_reg[1], y_clean_115[114], &all_wires);
            b.zero_test(&[g9], &r_123[57..123], sign, &p_big);
            b.cx(g9, sign);
        }
        toggle_pred(&mut b, pred, g9);
    }
    mark_stage("S4_Rev_B9", &mut b.rows, &mut prev_len);

    // Helper: `run_prep_m` for `m_fin in 1..=8`:
    let run_prep_m = |b: &mut Builder, m_fin: usize, base_c: &[u16], park_top_in_sign: bool, solve_t3_here: bool| {
        let k_fin = n + 1 - m_fin;
        let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
        let use_r0_flag = m_fin >= 2;
        if use_r0_flag { toggle_pred(b, pred_m, r_reg[0]); }
        let en: Vec<u16> = if use_r0_flag { vec![r_reg[0]] } else { vec![r_reg[1]] };
        let mut y_save: Vec<u16> = Vec::with_capacity(k_fin - 9);
        y_save.extend_from_slice(y_clean_115);
        if m_fin <= 7 { y_save.push(hi); }
        if m_fin <= 6 { y_save.extend_from_slice(&y_orig_247[125 + m_fin..132]); }
        assert_eq!(y_save.len(), k_fin - 9);
        for j in 0..(k_fin - 9) {
            mcswap(b, &en, l_rev_hi[8 + j], y_save[j], &all_wires);
        }
        let acc_top = if use_r0_flag { r_reg[1] } else { r_reg[0] };
        let mut acc: Vec<u16> = Vec::with_capacity(k_fin);
        acc.extend_from_slice(&l_rev_hi[0..8]);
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
        prep_t012_and_t3_619(b, &en, &acc, &l_rev_hi[8..k_fin - 1], r_m, base_c, k_er, solve_t3_here, &prime, &all_wires);
        if park_top_in_sign { b.cswap(r_reg[0], r_reg[1], sign); }
        if use_r0_flag { toggle_pred(b, pred_m, r_reg[0]); }
    };

    // Helper: g-trick on arbitrary slice of `m_fin` (for `B2..B6a`):
    let run_g_slice = |b: &mut Builder, ms: &[usize], is_undo: bool| {
        for &m_fin in ms {
            let pred_m = S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 };
            toggle_pred(b, pred_m, r_reg[0]);
            let y_ex_g = y_orig_247[124 + m_fin];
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

    // ---- GROUP 1 (`G1 = B1 + B2`, `m_fin in {1, 2}, k_fin = 131`, merged `t in 3..8` + `t == 2` + split-step `t in {0, 1}`) ----
    {
        // 1a. B1 prep -> park B1's `acc_B1[130]` (`r_reg[0]`) into `sign` (`r_reg[0] === 0` globally!):
        b.cx(r_reg[1], l_lo[0]);
        run_prep_m(&mut b, 1, &[sign, l_lo[0]], false, false);
        b.cswap(r_reg[1], r_reg[0], sign);

        // 1b. B2 g-trick + prep:
        run_g_slice(&mut b, &[2], false);
        run_prep_m(&mut b, 2, &[sign, l_lo[0]], true, false);

        // 1c. Align B2 into `acc_131 = [l_rev[0..8], y_clean_115, hi, y_orig_247[126..132], sign]`!
        {
            let pred_b2 = S3bBandPred { m_fin: 2, t_mode: 5, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, pred_b2, r_reg[0]);
            let g2 = r_reg[0];
            mcswap(&mut b, &[g2], y_orig_247[126], l_lo[0], &all_wires);
            mcswap(&mut b, &[g2], y_orig_247[126], y_orig_247[127], &all_wires);
            mcswap(&mut b, &[g2], y_orig_247[127], y_orig_247[128], &all_wires);
            mcswap(&mut b, &[g2], y_orig_247[128], y_orig_247[129], &all_wires);
            mcswap(&mut b, &[g2], y_orig_247[129], y_orig_247[130], &all_wires);
            mcswap(&mut b, &[g2], y_orig_247[130], y_orig_247[131], &all_wires);
            mcswap(&mut b, &[g2], y_orig_247[131], sign, &all_wires);
            toggle_pred(&mut b, pred_b2, r_reg[0]);
        }

        let mut acc_131: Vec<u16> = Vec::with_capacity(131);
        acc_131.extend_from_slice(&l_rev_hi[0..8]);
        acc_131.extend_from_slice(y_clean_115);
        acc_131.push(hi);
        acc_131.extend_from_slice(&y_orig_247[126..132]);
        acc_131.push(sign);
        let r_eff_131 = &r_rev_hi[0..131];

        // 1c'. Merged `t in 3..8` on `B1 + B2` (`1`-ctrl `g12_t3 = r_reg[0]`, `z_4` uniform `e = 1` -> ~15M raw vs ~30M!):
        {
            let toggle_g12_t3 = |b: &mut Builder| {
                let p1_3 = S3bBandPred { m_fin: 1, t_mode: 3, top_bits: 0, top_val: 0 };
                let p2_3 = S3bBandPred { m_fin: 2, t_mode: 3, top_bits: 0, top_val: 0 };
                toggle_pred(b, p1_3, r_reg[0]);
                toggle_pred(b, p2_3, r_reg[0]);
                // Exclude `t >= 8` (`r_eff_131[0..8] == 0^8`, already 100% solved by `prep_t012_and_t3_619`!):
                let p_ex = disjoint_pool(&all_wires, &[&r_eff_131[0..8], &[r_reg[1], r_reg[2], r_reg[0]]]);
                b.zero_test(&[r_reg[1]], &r_eff_131[0..8], r_reg[0], &p_ex);
                b.x(r_reg[1]);
                b.zero_test(&[r_reg[1], r_reg[2]], &r_eff_131[0..8], r_reg[0], &p_ex);
                b.x(r_reg[1]);
            };
            toggle_g12_t3(&mut b);
            let g12_t3 = r_reg[0];
            b.cx(g12_t3, acc_131[0]); // acc_131[0] == 1 -> 0 on t >= 3!
            let z_4 = [r_eff_131[0], r_eff_131[1], r_eff_131[2], acc_131[0]];
            solve_t3_merged_z4_halfpp_619(&mut b, g12_t3, &acc_131[3..], &r_eff_131[3..], 121, &z_4, &all_wires);
            b.cx(g12_t3, acc_131[0]);
            toggle_g12_t3(&mut b);
        }

        // 1d. Merged `t == 2` on `B1 + B2` (`1`-ctrl `g12_t2 = r_reg[0]`, `n_rec = 4, e_bits = 2` -> ~13M raw!):
        {
            let p1_2 = S3bBandPred { m_fin: 1, t_mode: 2, top_bits: 0, top_val: 0 };
            let p2_2 = S3bBandPred { m_fin: 2, t_mode: 2, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, p1_2, r_reg[0]);
            toggle_pred(&mut b, p2_2, r_reg[0]);
            let g12_t2 = r_reg[0];
            b.cx(g12_t2, r_eff_131[2]);
            let z_rec = [acc_131[0], r_eff_131[0], r_eff_131[1], r_eff_131[2]];
            solve_single_t_odd_halfpp_gen(&mut b, &[g12_t2], &acc_131[2..], &r_eff_131[3..], HalfPpOddMode::ConstM(127), 6, &z_rec, &all_wires);
            b.cx(g12_t2, r_eff_131[2]);
            b.cx(g12_t2, acc_131[0]);
            toggle_pred(&mut b, p2_2, r_reg[0]);
            toggle_pred(&mut b, p1_2, r_reg[0]);
        }

        // 1e-i. Merged `t == 1` on `B1 + B2` (`1`-ctrl `g12_t1 = r_reg[0]`, `n_unk=7, n_rec=3, e_bits=4` -> 17.9k sweeps!):
        {
            let p1_1 = S3bBandPred { m_fin: 1, t_mode: 1, top_bits: 0, top_val: 0 };
            let p2_1 = S3bBandPred { m_fin: 2, t_mode: 1, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, p1_1, r_reg[0]);
            toggle_pred(&mut b, p2_1, r_reg[0]);
            let g12_t1 = r_reg[0];
            b.cx(g12_t1, r_eff_131[1]);
            let z_rec = [acc_131[0], r_eff_131[0], r_eff_131[1]];
            solve_single_t_odd_halfpp_gen(&mut b, &[g12_t1], &acc_131[1..], &r_eff_131[2..], HalfPpOddMode::ConstM(128), 7, &z_rec, &all_wires);
            b.cx(g12_t1, r_eff_131[1]);
            b.cx(g12_t1, acc_131[0]);
            toggle_pred(&mut b, p2_1, r_reg[0]);
            toggle_pred(&mut b, p1_1, r_reg[0]);
        }

        // 1e-ii. Merged `t == 0` on `B1 + B2` (`1`-ctrl `g12_t0 = r_reg[0]`, `n_unk=8, n_rec=1, e_bits=7` -> 48.1k sweeps!):
        {
            let p1_0 = S3bBandPred { m_fin: 1, t_mode: 0, top_bits: 0, top_val: 0 };
            let p2_0 = S3bBandPred { m_fin: 2, t_mode: 0, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, p1_0, r_reg[0]);
            toggle_pred(&mut b, p2_0, r_reg[0]);
            let g12_t0 = r_reg[0];
            b.cx(g12_t0, r_eff_131[0]);
            let z_rec = [r_eff_131[0]];
            solve_single_t_odd_halfpp_gen(&mut b, &[g12_t0], &acc_131, &r_eff_131[1..], HalfPpOddMode::ConstM(129), 8, &z_rec, &all_wires);
            b.cx(g12_t0, r_eff_131[0]);
            toggle_pred(&mut b, p2_0, r_reg[0]);
            toggle_pred(&mut b, p1_0, r_reg[0]);
        }

        // 1f. Restore `hi`, un-park `B2`'s `y_orig[126]`, undo g-trick, repay `B2` & `B1`!
        b.cx(r_reg[1], hi);
        {
            let pred_b2 = S3bBandPred { m_fin: 2, t_mode: 5, top_bits: 0, top_val: 0 };
            toggle_pred(&mut b, pred_b2, r_reg[0]);
            b.cx(r_reg[0], hi);
            mcswap(&mut b, &[r_reg[0]], y_orig_247[126], l_lo[0], &all_wires);
            toggle_pred(&mut b, pred_b2, r_reg[0]);
        }
        run_g_slice(&mut b, &[2], true);
        b.cx(r_reg[1], l_lo[0]);
        for m_fin in [2usize, 1] { repay_m_fin(&mut b, m_fin, r_reg[0]); }
    }
    mark_stage("S4_Rev_G1_B1_B2", &mut b.rows, &mut prev_len);

    // ---- GROUP 2 (`G2 = B3a + B4a + B5a`, `m_fin in {3, 4, 5}, k_fin = 129`, `ConstM(126)`) ----
    {
        run_g_slice(&mut b, &[5, 4, 3], false);
        for m_fin in [5usize, 4, 3] { run_prep_m(&mut b, m_fin, &[sign, l_lo[0]], true, false); }
        let toggle_g35 = |b: &mut Builder| {
            for m_fin in [3usize, 4, 5] { toggle_pred(b, S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 }, r_reg[0]); }
        };
        toggle_g35(&mut b);
        let g35 = r_reg[0];
        b.cswap(g35, sign, r_reg[1]);
        b.ccx(g35, r_reg[3], r_reg[2]); // r_reg[2] = [B3a] = r_eff_129[128], freeing r_reg[3] (=0 on B4a, B5a)!
        b.x(r_reg[2]);
        // On B4a & B5a (`g35 && !r_reg[2]`): park `y_orig[128]` into `r_reg[3]`:
        mcswap(&mut b, &[g35, r_reg[2]], y_orig_247[128], r_reg[3], &all_wires);
        // On B4a (`g35 && !r_reg[2] && r_reg[4]`): shift `[y[128](0), y[129..132], r_reg[1]]` left by 1:
        mcswap(&mut b, &[g35, r_reg[2], r_reg[4]], y_orig_247[128], y_orig_247[129], &all_wires);
        mcswap(&mut b, &[g35, r_reg[2], r_reg[4]], y_orig_247[129], y_orig_247[130], &all_wires);
        mcswap(&mut b, &[g35, r_reg[2], r_reg[4]], y_orig_247[130], y_orig_247[131], &all_wires);
        mcswap(&mut b, &[g35, r_reg[2], r_reg[4]], y_orig_247[131], r_reg[1], &all_wires);
        // On B5a (`g35 && !r_reg[2] && !r_reg[4]`): park `y[129]` into `l_lo[0]`, shift `[y[130], y[131], r_reg[1]]` left by 2:
        b.x(r_reg[4]);
        mcswap(&mut b, &[g35, r_reg[2], r_reg[4]], y_orig_247[129], l_lo[0], &all_wires);
        mcswap(&mut b, &[g35, r_reg[2], r_reg[4]], y_orig_247[128], y_orig_247[130], &all_wires);
        mcswap(&mut b, &[g35, r_reg[2], r_reg[4]], y_orig_247[129], y_orig_247[131], &all_wires);
        mcswap(&mut b, &[g35, r_reg[2], r_reg[4]], y_orig_247[130], r_reg[1], &all_wires);
        b.x(r_reg[4]);
        b.x(r_reg[2]);

        // Park `B6a..B8a`'s `sign_W2` into `r_reg[4]` (`!g35 && !r_reg[1] && !r_reg[2] && !r_reg[3]` -> `sign === 0` globally!):
        let toggle_park_b68 = |b: &mut Builder| {
            b.x(g35); b.x(r_reg[1]); b.x(r_reg[2]); b.x(r_reg[3]);
            mcswap(b, &[g35, r_reg[1], r_reg[2], r_reg[3]], sign, r_reg[4], &all_wires);
            b.x(r_reg[3]); b.x(r_reg[2]); b.x(r_reg[1]); b.x(g35);
        };
        toggle_park_b68(&mut b);

        let mut acc_129: Vec<u16> = Vec::with_capacity(129);
        acc_129.extend_from_slice(&l_rev_hi[0..8]);
        acc_129.extend_from_slice(y_clean_115);
        acc_129.push(hi);
        acc_129.extend_from_slice(&y_orig_247[128..132]);
        acc_129.push(r_reg[1]);
        let mut r_eff_129: Vec<u16> = Vec::with_capacity(129);
        r_eff_129.extend_from_slice(&r_rev_hi[0..128]);
        r_eff_129.push(r_reg[2]);
        solve_t3_merged_halfpp_619(&mut b, &[g35], &acc_129, &r_eff_129, k_er, 126, sign, None, &all_wires);
        solve_t012_halfpp_619(&mut b, &[g35], &acc_129, &r_eff_129, k_er, HalfPpOddMode::ConstM(126), sign, &[], &all_wires);

        toggle_park_b68(&mut b);
        b.cx(g35, hi);
        b.x(r_reg[2]);
        b.x(r_reg[4]);
        mcswap(&mut b, &[g35, r_reg[2], r_reg[4]], y_orig_247[129], l_lo[0], &all_wires);
        b.x(r_reg[4]);
        mcswap(&mut b, &[g35, r_reg[2]], y_orig_247[128], r_reg[3], &all_wires);
        b.x(r_reg[2]);
        b.ccx(g35, r_reg[3], r_reg[2]);
        toggle_g35(&mut b);
        run_g_slice(&mut b, &[5, 4, 3], true);
        for m_fin in [5usize, 4, 3] { repay_m_fin(&mut b, m_fin, r_reg[0]); }
    }
    mark_stage("S4_Rev_G2_B3a_B5a", &mut b.rows, &mut prev_len);

    // ---- GROUP 3 (`G3 = B6a + B7a + B8a + B9-Big`, `k_fin = 126`, `r' >= 2^{57}`, SHARED `t=0,1,2` w/ `z_4`, `s_jump = 8`!) ----
    {
        for m_fin in [8usize, 7, 6] { run_prep_m(&mut b, m_fin, &[sign, r_reg[3]], true, false); }
        let toggle_g69 = |b: &mut Builder| {
            let r_123 = &r_rev_hi[0..123];
            for z in 1..9 { b.x(r_reg[z]); }
            let mut c_b9: Vec<u16> = Vec::with_capacity(9);
            c_b9.push(hi);
            for z in 1..9 { c_b9.push(r_reg[z]); }
            {
                let p_big = disjoint_pool(&all_wires, &[&c_b9, &r_123[57..123], &[r_reg[0]]]);
                b.mcx_dirty(&c_b9, r_reg[0], &p_big);
                b.zero_test(&c_b9, &r_123[57..123], r_reg[0], &p_big);
            }
            for z in 1..9 { b.x(r_reg[z]); }
            for m_fin in [6usize, 7, 8] { toggle_pred(b, S3bBandPred { m_fin, t_mode: 5, top_bits: 0, top_val: 0 }, r_reg[0]); }
        };
        toggle_g69(&mut b);
        let g69 = r_reg[0];
        b.cswap(g69, sign, r_reg[1]);
        // On B7a, B8a, B9-Big (`g69 && !r_reg[6]`): park dirty `y_orig[131]` into `r_reg[5]`!
        b.x(r_reg[6]);
        mcswap(&mut b, &[g69, r_reg[6]], y_orig_247[131], r_reg[5], &all_wires);
        // On B7a (`g69 && !r_reg[6] && r_reg[7]`): move `r_reg[1]` -> `y_orig[131]`:
        mcswap(&mut b, &[g69, r_reg[6], r_reg[7]], y_orig_247[131], r_reg[1], &all_wires);
        // On B8a & B9-Big (`g69 && !r_reg[6] && !r_reg[7]`): flip `hi: 1 -> 0` and swap `hi <-> r_reg[1]`:
        b.x(r_reg[7]);
        {
            let p_hi = disjoint_pool(&all_wires, &[&[g69, r_reg[6], r_reg[7], hi]]);
            b.mcx_dirty(&[g69, r_reg[6], r_reg[7]], hi, &p_hi);
        }
        mcswap(&mut b, &[g69, r_reg[6], r_reg[7]], hi, r_reg[1], &all_wires);
        b.x(r_reg[7]);
        b.x(r_reg[6]);

        let mut acc_126: Vec<u16> = Vec::with_capacity(126);
        acc_126.extend_from_slice(&l_rev_hi[0..8]);
        acc_126.extend_from_slice(y_clean_115);
        acc_126.push(hi);
        acc_126.push(y_orig_247[131]);
        acc_126.push(r_reg[1]);
        let r_eff_126 = &r_rev_hi[0..126]; // r_reg[131..=6], leaving r_reg[2..5] (3 wires) + g69 = `z_4` FREE!
        solve_t3_merged_halfpp_619(&mut b, &[g69], &acc_126, r_eff_126, k_er, 57, sign, None, &all_wires);
        {
            let p_s = disjoint_pool(&all_wires, &[&r_eff_126[0..3], &[g69, sign]]);
            b.cx(g69, sign);
            b.zero_test(&[g69], &r_eff_126[0..3], sign, &p_s);
            b.cx(sign, g69);
            let z_4 = [g69, r_reg[2], r_reg[3], r_reg[4]];
            solve_t012_shared_g3_halfpp_619(&mut b, sign, &acc_126, r_eff_126, 57, &z_4, &all_wires);
            b.cx(sign, g69);
            b.zero_test(&[g69], &r_eff_126[0..3], sign, &p_s);
            b.cx(g69, sign);
        }

        b.cx(g69, hi);
        b.x(r_reg[6]);
        mcswap(&mut b, &[g69, r_reg[6]], y_orig_247[131], r_reg[5], &all_wires);
        b.x(r_reg[6]);
        toggle_g69(&mut b);
        for m_fin in [9usize, 8, 7, 6] { repay_m_fin(&mut b, m_fin, r_reg[0]); }
    }
    mark_stage("S4_Rev_G3_B6a_B9", &mut b.rows, &mut prev_len);

    b.swap(sign, l_top);

    let rev_w1: Vec<Row> = b.rows[walk1_start..walk1_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_w1);
    {
        let p_hi = disjoint_pool(&all_wires, &[&l_lo[124..131], &[hi]]);
        b.zero_test(&[], &l_lo[124..131], hi, &p_hi);
        b.x(hi);
    }
    let rev_div: Vec<Row> = b.rows[div_start..div_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_div);
    for bt in bit0..next_bit { b.rows.push([4, bt, NONE, NONE]); }
    mark_stage("S4_Walk1_P0a_Rev", &mut b.rows, &mut prev_len);

    (b, sc, next_bit - bit0)
}

#[cfg(test)]
mod tests_mul_619 {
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

    fn eval_mul_619_batch(
        rows: &[Row],
        n: usize,
        c_len: usize,
        n_lo: usize,
        k_shift: usize,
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
        let r_min = U256::from(1u64) << k_shift;
        let r_mask = (U256::from(1u64) << n) - U256::from(1u64);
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
                        0 => { rv = (U256::from(1u64) << (n - 16)) + U256::from(1u64); } // deep A-Lo (16-bit shift < RELAY_S_CAP=26 on Walk1)
                        1 => { rv = (U256::from(1u64) << (n_lo - 8)) + U256::from(3u64); } // A-Lo 8-bit shift
                        2 => { rv = top_alo - U256::from(1u64); } // exact top of A-Lo!
                        3 => { rv = top_alo + U256::from(2u64); } // exact bottom of A-Hi (r_lo >= 2 upstream invariant)
                        4 => { rv = top_alo + U256::from(3u64); } // odd bottom of A-Hi
                        5..=11 => { rv &= top_alo - U256::from(1u64); } // A-Lo random
                        12..=15 => { rv = (rv & (top_alo - U256::from(1u64))) | top_alo; } // lowest Hi band
                        16..=19 => { rv = (rv & ((top_alo << 1) - U256::from(1u64))) | (top_alo << 1); }
                        20..=23 => { rv = (rv & ((top_bit >> 3) - U256::from(1u64))) | (top_bit >> 3); }
                        24..=27 => { rv = (rv & ((top_bit >> 2) - U256::from(1u64))) | (top_bit >> 2); }
                        28..=31 => { rv = (rv & ((top_bit >> 1) - U256::from(1u64))) | (top_bit >> 1); }
                        32 => { rv = top_bit + U256::from(15u64); } // B1 t=0
                        33 => { rv = top_bit + U256::from(18u64); } // B1 t=1
                        34 => { rv = top_bit + U256::from(20u64); } // B1 t=2
                        35 => { rv = top_bit + U256::from(24u64); } // B1 t=3
                        36 => { rv = top_bit + U256::from(32u64); } // B1 t=5
                        37 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(11u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 g=2 t=0
                        38 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(10u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 g=2 t=1
                        39 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(12u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 g=2 t=2
                        40 => { rv = U256::from(2u64) * ((top_bit >> 1) + U256::from(16u64)); yv = (yv / U256::from(2u64)) * U256::from(2u64); } // B2 g=2 t>=3
                        41 => { rv = U256::from(5u64) * ((top_bit >> 2) + U256::from(23u64)); yv = (yv / U256::from(5u64)) * U256::from(5u64); } // B3a g=5 t=0
                        42 => { rv = U256::from(9u64) * ((top_bit >> 3) + U256::from(30u64)); yv = (yv / U256::from(9u64)) * U256::from(9u64); } // B4a g=9 t=1
                        43 => { rv = U256::from(17u64) * ((top_bit >> 4) + U256::from(28u64)); yv = (yv / U256::from(17u64)) * U256::from(17u64); } // B5a g=17 t=2
                        44 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(37u64)); yv = (yv / U256::from(33u64)) * U256::from(33u64); } // B6a g=33 t=0
                        45 => { rv = U256::from(33u64) * ((top_bit >> 5) + U256::from(38u64)); yv = (yv / U256::from(33u64)) * U256::from(33u64); } // B6a g=33 t=1
                        46 => { rv = U256::from(65u64) * ((top_bit >> 6) + U256::from(44u64)); yv = (yv / U256::from(65u64)) * U256::from(65u64); } // B7a g=65 t=2
                        47 => { rv = U256::from(65u64) * ((top_bit >> 6) + U256::from(48u64)); yv = (yv / U256::from(65u64)) * U256::from(65u64); } // B7a g=65 t>=3
                        48 => { rv = U256::from(129u64) * ((top_bit >> 7) + U256::from(43u64)); yv = (yv / U256::from(129u64)) * U256::from(129u64); } // B8a g=129 t=0
                        49 => { rv = U256::from(257u64) * ((top_bit >> 8) + U256::from(46u64)); yv = (yv / U256::from(257u64)) * U256::from(257u64); } // B9-Big t=1
                        50 => { rv = U256::from(257u64) * ((top_bit >> 8) + U256::from(44u64)); yv = (yv / U256::from(257u64)) * U256::from(257u64); } // B9-Big t=2
                        51 => {
                            let rp = (U256::from(1u64) << 56) - U256::from(1u64);
                            let g = ((top_bit / rp) + U256::from(1u64)) | U256::from(1u64);
                            rv = g * rp; yv = (yv / g) * g;
                        }
                        52 => {
                            let rp = (U256::from(1u64) << 57) - U256::from(1u64);
                            let g = ((top_bit / rp) + U256::from(1u64)) | U256::from(1u64);
                            rv = g * rp; yv = (yv / g) * g;
                        }
                        53 => {
                            let rp = (U256::from(1u64) << 57) + U256::from(1u64);
                            let g = ((top_bit / rp) + U256::from(1u64)) | U256::from(1u64);
                            rv = g * rp; yv = (yv / g) * g;
                        }
                        54 => {
                            let rp = U256::from(301u64); // B9-Med / B6-Med odd
                            let g = ((top_bit / rp) + U256::from(1u64)) | U256::from(1u64);
                            rv = g * rp; yv = (yv / g) * g;
                        }
                        55 => {
                            let rp = U256::from(384u64); // B9-Med t=7
                            let g = ((top_bit / rp) + U256::from(1u64)) | U256::from(1u64);
                            rv = g * rp; yv = (yv / g) * g;
                        }
                        56 => { rv = top_bit + U256::from(12345u64); yv = ((yv >> 1usize) / rv) * rv; } // r'=1
                        57 => { rv = top_bit + U256::from(12346u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 1usize); } // r'=2
                        58 => { rv = top_bit + U256::from(12348u64); yv = ((yv >> 1usize) / rv) * rv + (rv >> 2usize); } // r'=4
                        59 => { rv = U256::from(3u64) * ((top_bit / U256::from(3u64)) + U256::from(7u64)); yv = ((yv >> 1usize) / rv) * rv + (rv / U256::from(3u64)); } // r'=3
                        60 => { rv = r_mask; } // max odd r = 2^n - 1!
                        _ => { rv |= top_bit; }
                    }
                }
                let r_relay_min = U256::from(1u64) << (n - 18);
                let _ = r_min;
                if rv >= r_relay_min && rv <= r_mask && yv < p - U256::from(3u64) * rv && yv >= rv * c_secp {
                    if (rv & (top_alo - U256::from(1u64))) < U256::from(2u64) { continue; }
                    if rv >= top_bit && (rv - top_bit) < U256::from(2u64) { continue; }
                    if (yv % rv).is_zero() && yv.bit(255) { continue; }
                    let y_in = mul_mod_p(yv, inv_mod_p(rv));
                    break (rv, y_in, yv);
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
                if vb < 24 { eprintln!("  [MUL619 n={n}] lane={lane:2} r={:#x} r_ok={} y_ok={} ph={}", exp_r[lane], got_r == exp_r[lane], got_y == exp_out[lane], (sim.phase >> lane) & 1); }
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
    fn test_mul_619_n124_cert() {
        let (n, c_len, n_lo, k_shift) = (124usize, 122usize, 120usize, 6usize);
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + c_len) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + c_len) as u16..619u16).collect();

        let (mut b, sc, n_cl) = emit_mul_619_n124(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty I2_619");
        eprintln!("[M] MUL_619_N124(I2) BUILD: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl}", cs.ops, cs.ccx, cs.hmr);
        for &(name, ops, ccx) in &sc {
            eprintln!("    stage {name:20}: ops={ops:10} ccx={ccx:9}");
        }
        assert!(max_q <= 618, "I2_619 max_q={max_q} > 618!");
        let (vb, rb, anc, pd, ph) = eval_mul_619_batch(&b.rows, n, c_len, n_lo, k_shift, b"mul619-n124-clean-v1", true);
        eprintln!("[M] MUL_619_N124(I2) 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={vb}/64 r_bad={rb} anc={anc} pd={pd} ph={ph}", cs.ops, cs.ccx, cs.hmr);
        assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "I2_619 64-shot FAILED!");
        b.x(y_w[0]);
        let (vvb, _, _, _, _) = eval_mul_619_batch(&b.rows, n, c_len, n_lo, k_shift, b"mul619-n124-valpoison", true);
        b.rows.pop();
        eprintln!("[M] MUL_619_N124(I2) VALUE-POISON: val_bad={vvb}/64");
        assert_eq!(vvb, 64);
        let (post_ops, post_ccx, post_max_q) = run_post619_stats(&b.rows);
        eprintln!("[M] MUL_619_N124(I2) POST619: post_ops={post_ops} post_ccx={post_ccx} post_max_q={post_max_q}");
        assert!(post_max_q <= 618);
        drop(b);

        let (bp, _, _) = emit_mul_619_n124_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let (pvb, prb, panc, ppd, pph) = eval_mul_619_batch(&bp.rows, n, c_len, n_lo, k_shift, b"mul619-n124-m1poison", true);
        eprintln!("[M] MUL_619_N124(I2) PHASE-POISON(m1): val_bad={pvb} ph={pph}/64");
        assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
        assert!(pph > 0);
        drop(bp);

        let (bp4, _, _) = emit_mul_619_n124_impl(&r_w, &y_w, &clean_w, &pass_w, 60_000, false, true);
        let (p4vb, p4rb, p4anc, p4pd, p4ph) = eval_mul_619_batch(&bp4.rows, n, c_len, n_lo, k_shift, b"mul619-n124-m4poison", true);
        eprintln!("[M] MUL_619_N124(I2) PHASE-POISON(m4): val_bad={p4vb} ph={p4ph}/64");
        assert_eq!((p4vb, p4rb, p4anc, p4pd), (0, 0, 0, 0));
        assert!(p4ph > 0);
    }

    #[test]
    fn test_mul_619_n131_cert() {
        let (n, c_len, n_lo, k_shift) = (131usize, 126usize, 124usize, 9usize);
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + c_len) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + c_len) as u16..619u16).collect();

        let (mut b, sc, n_cl) = emit_mul_619_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty I10_619");
        eprintln!("[M] MUL_619_N131(I10) BUILD: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl}", cs.ops, cs.ccx, cs.hmr);
        for &(name, ops, ccx) in &sc {
            eprintln!("    stage {name:20}: ops={ops:10} ccx={ccx:9}");
        }
        assert!(max_q <= 618, "I10_619 max_q={max_q} > 618!");
        let (vb, rb, anc, pd, ph) = eval_mul_619_batch(&b.rows, n, c_len, n_lo, k_shift, b"mul619-n131-clean-v1", true);
        eprintln!("[M] MUL_619_N131(I10) 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} val_bad={vb}/64 r_bad={rb} anc={anc} pd={pd} ph={ph}", cs.ops, cs.ccx, cs.hmr);
        assert_eq!((vb, rb, anc, pd, ph), (0, 0, 0, 0, 0), "I10_619 64-shot FAILED!");
        b.x(y_w[0]);
        let (vvb, _, _, _, _) = eval_mul_619_batch(&b.rows, n, c_len, n_lo, k_shift, b"mul619-n131-valpoison", true);
        b.rows.pop();
        eprintln!("[M] MUL_619_N131(I10) VALUE-POISON: val_bad={vvb}/64");
        assert_eq!(vvb, 64);
        let (post_ops, post_ccx, post_max_q) = run_post619_stats(&b.rows);
        eprintln!("[M] MUL_619_N131(I10) POST619: post_ops={post_ops} post_ccx={post_ccx} post_max_q={post_max_q}");
        assert!(post_max_q <= 618);
        drop(b);

        let (bp, _, _) = emit_mul_619_n131_poison(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let (pvb, prb, panc, ppd, pph) = eval_mul_619_batch(&bp.rows, n, c_len, n_lo, k_shift, b"mul619-n131-m1poison", true);
        eprintln!("[M] MUL_619_N131(I10) PHASE-POISON(m1): val_bad={pvb} ph={pph}/64");
        assert_eq!((pvb, prb, panc, ppd), (0, 0, 0, 0));
        assert!(pph > 0);
        drop(bp);

        let (bp4, _, _) = emit_mul_619_n131_impl(&r_w, &y_w, &clean_w, &pass_w, 60_000, false, true);
        let (p4vb, p4rb, p4anc, p4pd, p4ph) = eval_mul_619_batch(&bp4.rows, n, c_len, n_lo, k_shift, b"mul619-n131-m4poison", true);
        eprintln!("[M] MUL_619_N131(I10) PHASE-POISON(m4): val_bad={p4vb} ph={p4ph}/64");
        assert_eq!((p4vb, p4rb, p4anc, p4pd), (0, 0, 0, 0));
        assert!(p4ph > 0);
    }

    #[test]
    fn test_mul_619_n124_4096() {
        let (n, c_len, n_lo, k_shift) = (124usize, 122usize, 120usize, 6usize);
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + c_len) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + c_len) as u16..619u16).collect();

        let (b, _, n_cl) = emit_mul_619_n124(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty I2_619");
        assert!(max_q <= 618);
        let rows_ref: &[Row] = &b.rows;
        let results: Vec<(usize, usize, usize, usize, usize)> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..8usize).map(|tid| {
                s.spawn(move || {
                    let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0usize, 0, 0, 0, 0);
                    for batch in (tid * 8)..((tid + 1) * 8) {
                        let seed = format!("mul619-n124-4096-b{batch:02}");
                        let (vb, rb, anc, pd, ph) = eval_mul_619_batch(rows_ref, n, c_len, n_lo, k_shift, seed.as_bytes(), batch < 4);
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
        eprintln!("[M] MUL_619_N124(I2) 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl} val_bad={tvb}/4096 r_bad={trb} anc={tanc} pd={tpd} ph={tph}", cs.ops, cs.ccx, cs.hmr);
        assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0));
    }

    #[test]
    fn test_mul_619_n131_4096() {
        let (n, c_len, n_lo, k_shift) = (131usize, 126usize, 124usize, 9usize);
        let r_w: Vec<u16> = (0..n as u16).collect();
        let y_w: Vec<u16> = (n as u16..(n + 256) as u16).collect();
        let clean_w: Vec<u16> = ((n + 256) as u16..(n + 256 + c_len) as u16).collect();
        let pass_w: Vec<u16> = ((n + 256 + c_len) as u16..619u16).collect();

        let (b, _, n_cl) = emit_mul_619_n131(&r_w, &y_w, &clean_w, &pass_w, 60_000);
        let cs = cuts::piece_stats(&b.rows);
        let max_q = cs.max_q.expect("non-empty I10_619");
        assert!(max_q <= 618);
        let rows_ref: &[Row] = &b.rows;
        let results: Vec<(usize, usize, usize, usize, usize)> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..8usize).map(|tid| {
                s.spawn(move || {
                    let (mut tvb, mut trb, mut tanc, mut tpd, mut tph) = (0usize, 0, 0, 0, 0);
                    for batch in (tid * 8)..((tid + 1) * 8) {
                        let seed = format!("mul619-n131-4096-b{batch:02}");
                        let (vb, rb, anc, pd, ph) = eval_mul_619_batch(rows_ref, n, c_len, n_lo, k_shift, seed.as_bytes(), batch < 4);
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
        eprintln!("[M] MUL_619_N131(I10) 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} cl_bits={n_cl} val_bad={tvb}/4096 r_bad={trb} anc={tanc} pd={tpd} ph={tph}", cs.ops, cs.ccx, cs.hmr);
        assert_eq!((tvb, trb, tanc, tpd, tph), (0, 0, 0, 0, 0));
    }
}
