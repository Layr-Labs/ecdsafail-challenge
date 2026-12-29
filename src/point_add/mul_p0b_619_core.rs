// =========================================================================
// 10. `Q = 619` SHARED BIG-4 PRIMITIVES (`divide_reduced_619`,
//     `add_2pow_m_mod_r_odd_0clean`, `fast_echo_inv_halfpp`,
//     `solve_single_t_odd_halfpp_gen`, `run_shared_pingpong_halfpp_gen`,
//     `solve_small_cached_pr_62`)
// Included inside `div_p0b_620.rs` right after `mul_p0b_620_step4.rs`.
// =========================================================================

/// Generalized `divide_reduced_619`: exact `k_shift` zero-gate shifts for `C = n - D`, `k_shift = D + 4`, `r >= 2^{k_shift}`!
/// Pops 4 clean wires `[r_top, sign, l_top, hi]` from `hi` (`len C`), shifts `k_shift` bits from `lo` (`len 256`)
/// into `hi` (`len n`), and reduces `lo` (`len 256 - k_shift`) to `floor(Y / r)` and `hi` (`len n`) to `Y mod r`.
pub(super) fn divide_reduced_619(
    b: &mut Builder,
    div: &[u16],
    lo: &mut Vec<u16>,
    hi: &mut Vec<u16>,
    k_shift: usize,
) -> [u16; 4] {
    let n = div.len();
    let steps = lo.len();
    assert!(k_shift >= 4 && n > k_shift + 4 && steps >= n);
    assert_eq!(hi.len() + k_shift, n + 4, "divide_reduced_619 requires hi.len() + k_shift == n + 4");
    let flags = hi.clone();
    let flag = |b: &mut Builder, j: usize| {
        let t = flags[n - j];
        b.cx(div[j], t);
        if j + 1 < n {
            let h = flags[n - 1 - j];
            b.cx(h, t);
            b.ccx(div[j], h, t);
        }
    };
    for j in (k_shift + 1..n).rev() {
        flag(b, j);
    }
    let f3 = hi.pop().unwrap();
    let f2 = hi.pop().unwrap();
    let f1 = hi.pop().unwrap();
    let mut clean = hi.pop().unwrap();
    assert_eq!(hi.len(), n - k_shift);
    for _ in 0..k_shift {
        hi.insert(0, lo.pop().unwrap());
    }
    assert_eq!(hi.len(), n);
    assert_eq!(lo.len(), steps - k_shift);

    for j in (k_shift + 1)..=steps {
        let high = hi.pop().unwrap();
        hi.insert(0, lo.pop().unwrap());
        if j < n {
            let mut d = div[..j].to_vec();
            d.push(high);
            reduce_624(b, &d, &hi[..=j], clean);
            flag(b, j);
            b.x(clean);
        } else {
            reduce_624(b, div, hi, high);
            b.x(high);
            b.swap(high, clean);
        }
        lo.insert(0, clean);
        clean = high;
    }
    [clean, f1, f2, f3]
}

/// Exact 0-clean-wire `cur <- (cur + 2^{m_cut}) mod r_odd` for ANY `1 <= m_cut < cur.len()` and ANY odd `r_odd > 2^{m_cut}`
/// (`0 <= cur < r_odd`, exact identity when `cc` is inactive!).
/// - `use_const_lsb1 == false`: `r_t` has len `w` (`r_odd = r_t`, explicit `r_t[0] == 1`).
/// - `use_const_lsb1 == true`: `r_t` has len `w - 1` (`r_odd = 1 + 2 * r_t`, implicit LSB `1`, `tb = 0, tv = 0`).
#[allow(clippy::too_many_arguments)]
fn add_2pow_m_mod_r_odd_0clean(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r_t: &[u16],
    use_const_lsb1: bool,
    m_cut: usize,
    all_wires: &[u16],
) {
    let w = cur.len();
    assert!(1 <= m_cut && m_cut < w);
    if use_const_lsb1 {
        assert_eq!(r_t.len() + 1, w);
    } else {
        assert_eq!(r_t.len(), w);
    }
    let pool_d = disjoint_pool(all_wires, &[cc, cur, r_t]);
    assert!(pool_d.len() >= 12);
    let d = pool_d[0];
    let p_rest = &pool_d[1..];
    let mut cc_d = Vec::with_capacity(cc.len() + 1);
    cc_d.extend_from_slice(cc);
    cc_d.push(d);

    // Step 0: cur <- (cur + 2^{m_cut}) mod 2^w
    {
        let p_hi = disjoint_pool(all_wires, &[cc, &cur[m_cut..w]]);
        b.inc_dirty(cc, &cur[m_cut..w], None, &p_hi);
    }

    // Helper: d ^= cc & ([cur[m_cut..w] == 0] ^ [cur >= r_odd])
    let toggle_p1 = |b: &mut Builder| {
        b.zero_test(cc, &cur[m_cut..w], d, p_rest);
        b.mcx_dirty(cc, d, p_rest);
        if !use_const_lsb1 {
            b.ttk_lt(cc, cur, r_t, d, p_rest);
        } else {
            let mut cc_c0 = Vec::with_capacity(cc.len() + 1);
            cc_c0.extend_from_slice(cc);
            cc_c0.push(cur[0]);
            b.ttk_lt(&cc_c0, &cur[1..w], r_t, d, p_rest);
            b.x(cur[0]);
            b.mcx_dirty(&cc_c0, d, p_rest);
            b.ttk_lt(&cc_c0, r_t, &cur[1..w], d, p_rest);
            b.x(cur[0]);
        }
    };

    // Helper: controlled complement of slice `qs` on `c_g`:
    let flip_slice = |b: &mut Builder, c_g: &[u16], qs: &[u16]| {
        if c_g.len() == 1 {
            for &q in qs { b.cx(c_g[0], q); }
        } else if c_g.len() == 2 {
            for &q in qs { b.ccx(c_g[0], c_g[1], q); }
        } else {
            let d2 = p_rest[0];
            let p2 = &p_rest[1..];
            b.mcx_dirty(c_g, d2, p2);
            for &q in qs { b.cx(d2, q); }
            b.mcx_dirty(c_g, d2, p2);
            for &q in qs { b.cx(d2, q); }
        }
    };

    // Stage 1: G(z) = (!z + r_odd + 2^{m_cut}) mod 2^w (exact involution preserving P_1 on ALL z!)
    let apply_g = |b: &mut Builder, c_g: &[u16]| {
        flip_slice(b, c_g, cur);
        if !use_const_lsb1 {
            b.ttk_ctrl_add(c_g, r_t, cur, None, p_rest);
        } else {
            ctrl_add_const_r_odd(b, c_g, cur, r_t, 0, 0, None, all_wires);
        }
        b.inc_dirty(c_g, &cur[m_cut..w], None, p_rest);
    };
    toggle_p1(b);
    apply_g(b, &cc_d);
    toggle_p1(b);
    apply_g(b, &cc_d);

    // Stage 2: H(z): flip cur[0..m_cut] controlled on cur[m_cut..w] == 0
    b.zero_test(cc, &cur[m_cut..w], d, p_rest);
    flip_slice(b, &cc_d, &cur[0..m_cut]);
    b.zero_test(cc, &cur[m_cut..w], d, p_rest);
    flip_slice(b, &cc_d, &cur[0..m_cut]);
}

/// Mode for `HalfPP` odd-only operations (`add_2m` + `L` step width):
#[derive(Clone, Copy, PartialEq, Eq)]
enum HalfPpOddMode {
    /// `B1` (`r_odd = 2^{w-1} + 1 + 2*r_t`, `m_cut = w - 1`, `L = 256 - (w - 1)`).
    Top1,
    /// `B2+B3a` (`r_odd = 1 + 2*r_t`, `r_t[w-2] == 1` on B2 (`m=w-1, L=l0`) or `0` on B3a (`m=w-2, L=l0+1`)).
    Sh1,
    /// General fixed `m_cut` (`1 <= m_cut < w`, `r_odd = 1 + 2*r_t > 2^{m_cut}`, `L = 256 - m_cut`, `tb = 0, tv = 0`).
    ConstM(usize),
}

fn halfpp_add_2m(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r_t: &[u16],
    mode: HalfPpOddMode,
    all_wires: &[u16],
) {
    match mode {
        HalfPpOddMode::Top1 => add_2m_top1_const_r_odd(b, cc, cur, r_t, all_wires),
        HalfPpOddMode::Sh1 => add_2m_sh1_const_r_odd(b, cc, cur, r_t, all_wires),
        HalfPpOddMode::ConstM(m_cut) => add_2pow_m_mod_r_odd_0clean(b, cc, cur, r_t, true, m_cut, all_wires),
    }
}

fn halfpp_sub_2m(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r_t: &[u16],
    mode: HalfPpOddMode,
    all_wires: &[u16],
) {
    b.reverse(|b| halfpp_add_2m(b, cc, cur, r_t, mode, all_wires));
}

/// Wave 5 Lever W5.1/W5.2/W5.3: Zero-`add1/sub1` `complement_minus1` + `fast_negate`
/// alternating-sign `const_one` Half-PP across all 5 Half-PP engines (`I2, I4, I10, I12`),
/// plus `I10 G1` `k>=32` odd-only split and `I4 S7b.1` NAF.
/// Wave 6.1 Lever: `3W` `r_w`-borrowing cached-`P_r` raising Half-PP `m_cut` (`62->84` in I4, `58->80` in I10)!
/// Wave 6.2 Lever: 6-MCX direct `u * C` builder inside 1-bit `echo_2neg` primitives (`r_eff >= 2^{33} > C`)!
/// Wave 6.3 Lever: S7 `-(C+1)` 5-term fuse + `div16` 5-term NAF + `horner_s7` `Comp` replacement!
pub const LEVER_BIG4_S7_COMP_FUSE: bool = true;
pub static BIG4_S7_COMP_FUSE_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
pub static DEV_BIG4_S7_COMP_FUSE_BREAK: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[inline]
pub fn big4_s7_comp_fuse_enabled() -> bool {
    if !big4_halfpp_620_enabled() { return false; }
    match BIG4_S7_COMP_FUSE_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    match std::env::var("DEV_BIG4_S7_COMP_FUSE").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => LEVER_BIG4_S7_COMP_FUSE,
    }
}

#[inline]
pub fn big4_s7_comp_fuse_break() -> u8 {
    let r = DEV_BIG4_S7_COMP_FUSE_BREAK.load(std::sync::atomic::Ordering::Relaxed);
    if r != 0 { return r; }
    std::env::var("DEV_BIG4_S7_COMP_FUSE_BREAK").ok().and_then(|s| s.trim().parse().ok()).unwrap_or(0)
}

pub const LEVER_BIG4_ECHO_6MCX: bool = true;
pub static BIG4_ECHO_6MCX_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
pub static DEV_BIG4_ECHO_6MCX_BREAK: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[inline]
pub fn big4_echo_6mcx_enabled() -> bool {
    if !big4_halfpp_620_enabled() { return false; }
    match BIG4_ECHO_6MCX_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    match std::env::var("DEV_BIG4_ECHO_6MCX").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => LEVER_BIG4_ECHO_6MCX,
    }
}

#[inline]
pub fn big4_echo_6mcx_break() -> u8 {
    let r = DEV_BIG4_ECHO_6MCX_BREAK.load(std::sync::atomic::Ordering::Relaxed);
    if r != 0 { return r; }
    std::env::var("DEV_BIG4_ECHO_6MCX_BREAK").ok().and_then(|s| s.trim().parse().ok()).unwrap_or(0)
}

pub const LEVER_BIG4_3W_CACHED_PR: bool = true;
pub static BIG4_3W_CACHED_PR_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
pub static DEV_BIG4_3W_CACHED_PR_BREAK: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[inline]
pub fn big4_3w_cached_pr_enabled() -> bool {
    if !big4_halfpp_620_enabled() { return false; }
    match BIG4_3W_CACHED_PR_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    match std::env::var("DEV_BIG4_3W_CACHED_PR").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => LEVER_BIG4_3W_CACHED_PR,
    }
}

#[inline]
pub fn big4_3w_cached_pr_break() -> u8 {
    let r = DEV_BIG4_3W_CACHED_PR_BREAK.load(std::sync::atomic::Ordering::Relaxed);
    if r != 0 { return r; }
    std::env::var("DEV_BIG4_3W_CACHED_PR_BREAK").ok().and_then(|s| s.trim().parse().ok()).unwrap_or(0)
}

pub const LEVER_BIG4_HALFPP_CONST1: bool = true;
/// Runtime override (`0` = env/default, `1` = force OFF reproducing Wave 4 exact, `2` = force ON).
pub static BIG4_HALFPP_CONST1_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
/// Numbered break controls (inert in empty env):
///   1 = drop bit j==9 from C in single-t const_one step_fwd/step_rev
///   2 = omit pre-flip of cur[t] for t>=1 in double_mod_bounded_t_norot_ex
///   3 = omit final complement/negate in shared alternating-sign loop
///   4 = wrong t==1 7-bit unscale mask in G1 k>=32 odd-only split
///   5 = wrong sign on 2^6 NAF term in I4 S7b.1
pub static DEV_BIG4_HALFPP_CONST1_BREAK: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[inline]
pub fn big4_halfpp_const1_enabled() -> bool {
    if !big4_halfpp_620_enabled() {
        return false;
    }
    match BIG4_HALFPP_CONST1_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    match std::env::var("DEV_BIG4_HALFPP_CONST1").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => LEVER_BIG4_HALFPP_CONST1,
    }
}

pub const LEVER_BIG4_S6A_TOP1: bool = true;
#[inline]
pub fn big4_s6a_top1_enabled() -> bool {
    if let Ok(v) = std::env::var("DEV_BIG4_S6A_TOP1") {
        let v = v.trim();
        if v == "0" || v.eq_ignore_ascii_case("false") { return false; }
        if v == "1" || v.eq_ignore_ascii_case("true") { return true; }
    }
    LEVER_BIG4_S6A_TOP1
}
#[inline]
pub fn big4_s6a_top1_break() -> u8 {
    std::env::var("DEV_BIG4_S6A_TOP1_BREAK").ok().and_then(|s| s.trim().parse::<u8>().ok()).unwrap_or(0)
}

pub const LEVER_BIG4_S3B_S4FWD_TOP1: bool = true;
#[inline]
pub fn big4_s3b_s4fwd_top1_enabled() -> bool {
    if let Ok(v) = std::env::var("DEV_BIG4_S3B_S4FWD_TOP1") {
        let v = v.trim();
        if v == "0" || v.eq_ignore_ascii_case("false") { return false; }
        if v == "1" || v.eq_ignore_ascii_case("true") { return true; }
    }
    LEVER_BIG4_S3B_S4FWD_TOP1
}
#[inline]
pub fn big4_s3b_s4fwd_top1_break() -> u8 {
    std::env::var("DEV_BIG4_S3B_S4FWD_TOP1_BREAK").ok().and_then(|s| s.trim().parse::<u8>().ok()).unwrap_or(0)
}

pub const LEVER_BIG4_G2_UNIFIED: bool = true;
#[inline]
pub fn big4_g2_unified_enabled() -> bool {
    if let Ok(v) = std::env::var("DEV_BIG4_G2_UNIFIED") {
        let v = v.trim();
        if v == "0" || v.eq_ignore_ascii_case("false") { return false; }
        if v == "1" || v.eq_ignore_ascii_case("true") { return true; }
    }
    LEVER_BIG4_G2_UNIFIED
}
#[inline]
pub fn big4_g2_unified_break() -> u8 {
    std::env::var("DEV_BIG4_G2_UNIFIED_BREAK").ok().and_then(|s| s.trim().parse::<u8>().ok()).unwrap_or(0)
}

pub const LEVER_BIG4_S6B_T123_SHARED: bool = true;

#[inline]
pub fn big4_s6b_t123_shared_enabled() -> bool {
    if let Ok(v) = std::env::var("DEV_BIG4_S6B_T123_SHARED") {
        let v = v.trim();
        if v == "0" || v.eq_ignore_ascii_case("false") {
            return false;
        }
        if v == "1" || v.eq_ignore_ascii_case("true") {
            return true;
        }
    }
    LEVER_BIG4_S6B_T123_SHARED
}

#[inline]
pub fn big4_s6b_t123_shared_break() -> u8 {
    std::env::var("DEV_BIG4_S6B_T123_BREAK")
        .ok()
        .and_then(|s| s.trim().parse::<u8>().ok())
        .unwrap_or(0)
}

#[inline]
pub fn big4_halfpp_const1_break() -> u8 {
    let r = DEV_BIG4_HALFPP_CONST1_BREAK.load(std::sync::atomic::Ordering::Relaxed);
    if r != 0 { return r; }
    std::env::var("DEV_BIG4_HALFPP_CONST1_BREAK").ok().and_then(|s| s.trim().parse().ok()).unwrap_or(0)
}

#[inline]
fn secp_c_pos_bit(j: usize, drop_bit9: bool) -> bool {
    if drop_bit9 && j == 9 { return false; }
    matches!(j, 32 | 9 | 8 | 7 | 6 | 4 | 0)
}

#[inline]
fn secp_c_even_bit(j: usize, drop_bit9: bool) -> bool {
    if drop_bit9 && j == 9 { return false; }
    matches!(j, 32 | 9 | 8 | 7 | 6 | 4)
}

/// Fast 0-clean modular negation `rem <- (-rem) mod r_eff` for `0 <= rem < r_eff` (odd `r_eff`):
/// Uses `complement_minus1` (`r_eff - 1 - rem`) + `add1` (`~3.5k` ops vs `~12k-17k` for dirty-d `negate_mod_const_r_odd`!).
fn fast_negate_mod_const_r_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    r_mid: &[u16],
    top_bits: usize,
    top_val: usize,
    all_wires: &[u16],
) {
    complement_minus1_const_r_odd(b, ctrls, rem, r_mid, top_bits, top_val, all_wires);
    b.reverse(|b| double_mod_const_r_odd_norot(b, ctrls, rem, r_mid, top_bits, top_val, None, false, false, all_wires));
    double_mod_const_r_odd_norot(b, ctrls, rem, r_mid, top_bits, top_val, None, true, false, all_wires);
}

/// Fast `r - 2^t - cur` simultaneously for ALL `0 <= t < k_max` (`r[0..t]=0, r[t]=1, cur[0..t]=0, 0 <= cur < r`):
/// Valid ONLY when `t < k_max` is guaranteed (e.g. G1 `k_max=2`, G3 `k_max=3`). Costs ~1.4k ops!
fn complement_minus2t_bounded_t(
    b: &mut Builder,
    ctrls: &[u16],
    cur: &[u16],
    r: &[u16],
    k_max: usize,
    all_wires: &[u16],
) {
    let pool = disjoint_pool(all_wires, &[ctrls, cur, r]);
    if ctrls.len() == 1 {
        for &q in cur { b.cx(ctrls[0], q); }
    } else {
        let d = pool[0];
        let p_rest = &pool[1..];
        b.mcx_dirty(ctrls, d, p_rest);
        for &q in cur { b.cx(d, q); }
        b.mcx_dirty(ctrls, d, p_rest);
        for &q in cur { b.cx(d, q); }
    }
    for j in 0..(k_max - 1) {
        for z in 0..=j { b.x(r[z]); }
        let mut cc_j = Vec::with_capacity(ctrls.len() + j + 1);
        cc_j.extend_from_slice(ctrls);
        for z in 0..=j { cc_j.push(r[z]); }
        b.mcx_dirty(&cc_j, cur[j], &pool);
        for z in 0..=j { b.x(r[z]); }
    }
    b.ttk_ctrl_add(ctrls, r, cur, None, &pool);
}

/// Fast `(-cur) mod r` simultaneously for ALL `0 <= t < k_max` (`t < k_max` guaranteed): ~3.8k ops vs ~12k!
fn fast_negate_bounded_t(
    b: &mut Builder,
    ctrls: &[u16],
    cur: &[u16],
    r: &[u16],
    k_max: usize,
    all_wires: &[u16],
) {
    complement_minus2t_bounded_t(b, ctrls, cur, r, k_max, all_wires);
    b.reverse(|b| double_mod_bounded_t_norot_ex(b, ctrls, cur, r, k_max, 0, all_wires));
    double_mod_bounded_t_norot_ex(b, ctrls, cur, r, k_max, k_max, all_wires);
}

/// Fast `2 * (2^{e_bits} - 1) * L` inverse-echo (EXACTLY 2.0x faster than `echo_odd_single_halfpp`!):
/// Maps `acc_t = -u_lo * 2^{-L} * P (mod r_odd)` (`u_lo in 0..2^{e_bits}`, `e_bits in 1..=6`)
/// -> `acc_t[0..e_bits] = u_lo, acc_t[e_bits..] = 0` (`0` clean wires, 1 reused dirty wire `d`!).
#[allow(clippy::too_many_arguments)]

pub const LEVER_BIG4_HALFPP_XOR_STEP2: bool = true;
#[inline]
pub fn big4_halfpp_xor_step2_enabled() -> bool {
    if let Ok(v) = std::env::var("DEV_BIG4_HALFPP_XOR_STEP2") {
        let v = v.trim();
        if v == "0" || v.eq_ignore_ascii_case("false") { return false; }
        if v == "1" || v.eq_ignore_ascii_case("true") { return true; }
    }
    LEVER_BIG4_HALFPP_XOR_STEP2
}
#[inline]
pub fn big4_halfpp_xor_step2_break() -> u8 {
    std::env::var("DEV_BIG4_HALFPP_XOR_STEP2_BREAK").ok().and_then(|s| s.trim().parse::<u8>().ok()).unwrap_or(0)
}

#[inline]
fn secp_2c_pos_bit(j: usize) -> bool {
    // 2 * C = 2 * (2^32 + 977) = 2^33 + 1954 = 2^33 + 2^10 + 2^9 + 2^8 + 2^7 + 2^5 + 2^1
    let drop_b10 = big4_halfpp_xor_step2_break() == 1;
    matches!(j, 1 | 5 | 7 | 8 | 9 | 33) || (!drop_b10 && j == 10)
}

/// Exact 0-clean `cur <- (cur + 2^{m_cut}) mod r_odd` for BOTH `tb=0,tv=0` (`r_odd = 2*r_t + 1`)
/// and `tb=1,tv=1` (`r_odd = 2^{w-1} + 2*r_t + 1`), whenever `1 <= m_cut < w` and `2^{m_cut} < r_odd`!
#[allow(clippy::too_many_arguments)]
fn add_2pow_m_const_r_odd_0clean(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r_t: &[u16],
    tb: usize,
    tv: usize,
    m_cut: usize,
    all_wires: &[u16],
) {
    if tb == 0 {
        add_2pow_m_mod_r_odd_0clean(b, cc, cur, r_t, true, m_cut, all_wires);
        return;
    }
    assert!(tb == 1 && tv == 1);
    let w = cur.len();
    assert!(1 <= m_cut && m_cut < w - 1);
    assert_eq!(r_t.len() + 2, w);
    let pool_d = disjoint_pool(all_wires, &[cc, cur, r_t]);
    assert!(pool_d.len() >= 12);
    let d = pool_d[0];
    let p_rest = &pool_d[1..];
    let mut cc_d = Vec::with_capacity(cc.len() + 1);
    cc_d.extend_from_slice(cc);
    cc_d.push(d);

    {
        let p_hi = disjoint_pool(all_wires, &[cc, &cur[m_cut..w]]);
        b.inc_dirty(cc, &cur[m_cut..w], None, &p_hi);
    }

    let toggle_p1 = |b: &mut Builder| {
        b.zero_test(cc, &cur[m_cut..w], d, p_rest);
        // XOR `[cur >= r_odd]`: since `r_odd = 2^{w-1} + 2*r_t + 1`, fires iff `cur[w-1] == 1` and `cur[0..w-1] >= 2*r_t + 1`!
        let mut cc_hi_c0 = Vec::with_capacity(cc.len() + 2);
        cc_hi_c0.extend_from_slice(cc);
        cc_hi_c0.push(cur[w - 1]);
        cc_hi_c0.push(cur[0]);
        b.mcx_dirty(&cc_hi_c0, d, p_rest);
        b.ttk_lt(&cc_hi_c0, &cur[1..w - 1], r_t, d, p_rest);
        b.x(cur[0]);
        b.ttk_lt(&cc_hi_c0, r_t, &cur[1..w - 1], d, p_rest);
        b.x(cur[0]);
    };

    let flip_slice = |b: &mut Builder, c_g: &[u16], qs: &[u16]| {
        if c_g.len() == 1 {
            for &q in qs { b.cx(c_g[0], q); }
        } else if c_g.len() == 2 {
            for &q in qs { b.ccx(c_g[0], c_g[1], q); }
        } else {
            let d2 = p_rest[0];
            let p2 = &p_rest[1..];
            b.mcx_dirty(c_g, d2, p2);
            for &q in qs { b.cx(d2, q); }
            b.mcx_dirty(c_g, d2, p2);
            for &q in qs { b.cx(d2, q); }
        }
    };

    let apply_g = |b: &mut Builder, c_g: &[u16]| {
        flip_slice(b, c_g, cur);
        ctrl_add_const_r_odd(b, c_g, cur, r_t, 1, 1, None, all_wires);
        b.inc_dirty(c_g, &cur[m_cut..w], None, p_rest);
    };
    toggle_p1(b);
    apply_g(b, &cc_d);
    toggle_p1(b);
    apply_g(b, &cc_d);

    b.zero_test(cc, &cur[m_cut..w], d, p_rest);
    flip_slice(b, &cc_d, &cur[0..m_cut]);
    b.zero_test(cc, &cur[m_cut..w], d, p_rest);
    flip_slice(b, &cc_d, &cur[0..m_cut]);
}

/// Wave 9.1 `fast_echo_inv_halfpp` v2 (`e_bits in 2..=8`, `Top1` or `ConstM(m_orig)` with `m_orig >= e_bits + 34`):
/// Uses `m_eff = m_orig - e_bits` so `v * 2^{m_eff} < r_odd` -> 4-Toffoli `inject_v_xor` + fused `step_2` (`2*C` in `va.hlv`)!
#[allow(clippy::too_many_arguments)]
fn fast_echo_inv_halfpp_xor_step2(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    tb: usize,
    tv: usize,
    m_orig: usize,
    e_bits: usize,
    all_wires: &[u16],
) {
    let w = acc_t.len();
    assert!((2..=8).contains(&e_bits));
    assert_eq!(r_t.len() + 1 + tb, w);
    assert!(m_orig >= e_bits + 34 && m_orig <= w - 1);
    let m_eff = m_orig - e_bits;
    let l0_eff = 256 - m_eff;
    let n_tot = 1usize << e_bits;
    let m_ev = n_tot - 2;

    let pool_d = disjoint_pool(all_wires, &[acc_t, r_t, cc]);
    assert!(pool_d.len() >= 12);
    let d = pool_d[0];
    let p_z = &pool_d[1..];
    let mut cc_d = Vec::with_capacity(cc.len() + 1);
    cc_d.extend_from_slice(cc);
    cc_d.push(d);

    let mut va = VirtualAccConst::new(acc_t);
    // 0. Shift `-u_lo * 2^{-l0} * P` -> `-u_lo * 2^{-l0_eff} * P` (`e_bits` halvings):
    for _ in 0..e_bits {
        va.hlv(b, cc, r_t, tb, tv, None, false, all_wires);
    }

    // Fused `step_2`: `x -> x + 2 * 2^{m_eff} - 2 * C * 2^{-l0_eff} = x + 2 * 2^{-l0_eff} * P`!
    let step_2 = |b: &mut Builder, va: &mut VirtualAccConst| {
        add_2pow_m_const_r_odd_0clean(b, cc, &va.cur, r_t, tb, tv, m_eff + 1, all_wires);
        for _ in 0..l0_eff {
            va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
        }
        for j in 0..l0_eff {
            va.hlv(b, cc, r_t, tb, tv, None, secp_2c_pos_bit(j), all_wires);
        }
    };

    // 4-Toffoli `inject_v_xor`: swaps `0 <-> v * 2^{m_eff}` (`0 < v < 2^{e_bits}`, guaranteed `< r_odd`!):
    let inject_v_xor = |b: &mut Builder, cur: &[u16], v: usize| {
        let p_x = disjoint_pool(all_wires, &[&cur[m_eff..m_eff + e_bits], cc, &[d]]);
        let xv = |b: &mut Builder, c_j: &[u16]| {
            for bit in 0..e_bits {
                if (v >> bit) & 1 != 0 {
                    b.mcx_dirty(c_j, cur[m_eff + bit], &p_x);
                }
            }
        };
        b.zero_test(cc, cur, d, p_z);
        xv(b, &cc_d);
        b.zero_test(cc, cur, d, p_z);
        xv(b, cc);
        b.zero_test(cc, cur, d, p_z);
        xv(b, cc);
        xv(b, &cc_d);
        b.zero_test(cc, cur, d, p_z);
    };

    // Subtract `coeff * 2^{m_eff}` (`0 < coeff < 2^{e_bits}`, each set bit `m_eff + bit < m_orig`!):
    let sub_coeff_2meff = |b: &mut Builder, cur: &[u16], coeff: usize| {
        for bit in 0..e_bits {
            if (coeff >> bit) & 1 != 0 {
                b.reverse(|b| add_2pow_m_const_r_odd_0clean(b, cc, cur, r_t, tb, tv, m_eff + bit, all_wires));
            }
        }
    };

    // PASS A: even `u_lo = 2, 4, ..., m_ev`:
    for k in 1..(n_tot / 2) {
        step_2(b, &mut va);
        inject_v_xor(b, &va.cur, 2 * k);
    }

    // SHIFT A -> B: subtract `(m_ev - 1) * 2^{-l0_eff} * P = (m_ev - 1) * 2^{m_eff} - (m_ev - 1) * C * 2^{-l0_eff}`:
    {
        let coeff = m_ev - 1;
        let n_b = (usize::BITS - coeff.leading_zeros()) as usize;
        sub_coeff_2meff(b, &va.cur, coeff);
        for _ in 0..l0_eff { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
        let apply_b_unit = |b: &mut Builder, va: &mut VirtualAccConst, bit_idx: usize, unit_add: bool| {
            if (coeff >> bit_idx) & 1 != 0 {
                if unit_add { va.add1(b, cc, r_t, tb, tv, all_wires); }
                else { va.sub1(b, cc, r_t, tb, tv, all_wires); }
            }
        };
        let tot_c = 33 + n_b;
        for j in 0..tot_c {
            if j < n_b { apply_b_unit(b, &mut va, j, true); }
            if j >= 4 && j < 4 + n_b { apply_b_unit(b, &mut va, j - 4, true); }
            if j >= 6 && j < 6 + n_b { apply_b_unit(b, &mut va, j - 6, false); }
            if j >= 10 && j < 10 + n_b { apply_b_unit(b, &mut va, j - 10, true); }
            if j >= 32 && j < 32 + n_b { apply_b_unit(b, &mut va, j - 32, true); }
            if j < tot_c - 1 { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
        }
        for _ in 0..(tot_c - 1) { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
        for _ in 0..l0_eff { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
    }

    // PASS B: odd `u_lo = 1, 3, ..., n_tot - 1`:
    inject_v_xor(b, &va.cur, 1);
    for k in 1..(n_tot / 2) {
        step_2(b, &mut va);
        inject_v_xor(b, &va.cur, 2 * k + 1);
    }

    // FINAL UNSCALE: `acc = (n_tot - 1) * 2^{-l0_eff} * P + u_lo * C * 2^{-l0_eff}`:
    sub_coeff_2meff(b, &va.cur, n_tot - 1);
    fast_negate_mod_const_r_odd(b, cc, &va.cur, r_t, tb, tv, all_wires);
    for _ in 0..l0_eff {
        va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
    }
    va.finish(b, cc, all_wires);

    // Exact inverse of `v -> v * C` (for `0 <= v < 2^{e_bits} <= 256`, `v * 977 < 2^18`):
    let lo_w = if e_bits == 8 { 18usize } else { 17usize };
    for &sh in &[9usize, 8, 7, 6, 4] {
        ctrl_asym_sub_0clean(b, cc, &acc_t[32..32 + e_bits], &acc_t[0..lo_w], sh, None, all_wires);
    }
    {
        let p_c = disjoint_pool(all_wires, &[&acc_t[0..32 + e_bits], cc]);
        for j in 0..e_bits {
            let mut c_j = Vec::with_capacity(cc.len() + 1);
            c_j.extend_from_slice(cc);
            c_j.push(acc_t[j]);
            b.mcx_dirty(&c_j, acc_t[32 + j], &p_c);
        }
        for j in 0..e_bits {
            b.mcx_dirty(cc, acc_t[j], &p_c);
        }
    }
}

fn fast_echo_inv_halfpp(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    mode: HalfPpOddMode,
    e_bits: usize,
    all_wires: &[u16],
) {
    if e_bits == 0 {
        return;
    }
    if big4_halfpp_xor_step2_enabled() && e_bits >= 2 && e_bits <= 8 {
        match mode {
            HalfPpOddMode::Top1 if acc_t.len() >= e_bits + 35 => {
                fast_echo_inv_halfpp_xor_step2(b, cc, acc_t, r_t, 1, 1, acc_t.len() - 1, e_bits, all_wires);
                return;
            }
            HalfPpOddMode::ConstM(m_cut) if m_cut >= e_bits + 34 => {
                fast_echo_inv_halfpp_xor_step2(b, cc, acc_t, r_t, 0, 0, m_cut, e_bits, all_wires);
                return;
            }
            _ => {}
        }
    }
    assert!(e_bits <= 7, "fast_echo_inv_halfpp supports e_bits <= 7 (u_lo * 977 < 2^17)");
    let w = acc_t.len();
    let (tb, tv, l0, max_sh) = match mode {
        HalfPpOddMode::Top1 => (1usize, 1usize, 256 - (w - 1), 0usize),
        HalfPpOddMode::Sh1 => (0usize, 0usize, 256 - (w - 1), 1usize),
        HalfPpOddMode::ConstM(m_cut) => (0usize, 0usize, 256 - m_cut, 0usize),
    };
    assert_eq!(r_t.len() + 1 + tb, w);
    let n_tot = 1usize << e_bits; // 2, 4, 8, 16, 32, 64
    let m_ev = n_tot - 2;         // 0, 2, 6, 14, 30, 62 (always even!)

    let pool_d = disjoint_pool(all_wires, &[acc_t, r_t, cc]);
    assert!(pool_d.len() >= 12);
    let d = pool_d[0];
    let p_z = &pool_d[1..];
    let mut cc_d = Vec::with_capacity(cc.len() + 1);
    cc_d.extend_from_slice(cc);
    cc_d.push(d);

    let use_c1 = big4_halfpp_const1_enabled();
    let drop_b9 = big4_halfpp_const1_break() == 1;
    let step_fwd = |b: &mut Builder, va: &mut VirtualAccConst| {
        if use_c1 {
            // Exact `x -> +(2^L * x + P)` via `Comp(2^L * (-x - 2^m) + (C - 1))`!
            fast_negate_mod_const_r_odd(b, cc, &va.cur, r_t, tb, tv, all_wires);
            halfpp_sub_2m(b, cc, &va.cur, r_t, mode, all_wires);
            if max_sh == 1 {
                cond_dbl_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires);
            }
            for j in (0..l0).rev() {
                va.dbl(b, cc, r_t, tb, tv, None, secp_c_even_bit(j, drop_b9), all_wires);
            }
            complement_minus1_const_r_odd(b, cc, &va.cur, r_t, tb, tv, all_wires);
        } else {
            halfpp_add_2m(b, cc, &va.cur, r_t, mode, all_wires);
            if max_sh == 1 {
                cond_dbl_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires);
            }
            for j in (0..l0).rev() {
                va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
                if matches!(j, 32 | 10 | 4 | 0) { va.sub1(b, cc, r_t, tb, tv, all_wires); }
                else if j == 6 { va.add1(b, cc, r_t, tb, tv, all_wires); }
            }
        }
    };
    let step_rev = |b: &mut Builder, va: &mut VirtualAccConst| {
        if use_c1 {
            for j in 0..l0 {
                va.hlv(b, cc, r_t, tb, tv, None, secp_c_pos_bit(j, drop_b9), all_wires);
            }
            if max_sh == 1 {
                cond_hlv_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires);
            }
            halfpp_add_2m(b, cc, &va.cur, r_t, mode, all_wires);
        } else {
            for j in 0..l0 {
                if matches!(j, 0 | 4 | 10 | 32) { va.sub1(b, cc, r_t, tb, tv, all_wires); }
                else if j == 6 { va.add1(b, cc, r_t, tb, tv, all_wires); }
                va.hlv(b, cc, r_t, tb, tv, None, false, all_wires);
            }
            if max_sh == 1 {
                cond_hlv_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires);
            }
            halfpp_add_2m(b, cc, &va.cur, r_t, mode, all_wires);
        }
    };

    // Helper: `cur <- cur + v * 2^m (mod r_odd)` (or `- v * 2^m` if `is_sub`), costs `<= 2 * msb` steps!
    let add_v_2m = |b: &mut Builder, c_j: &[u16], cur: &[u16], v: usize, is_sub: bool| {
        if v == 0 { return; }
        let msb = 31 - (v as u32).leading_zeros() as usize;
        let mut va_v = VirtualAccConst::new(cur);
        for _ in 0..=msb { va_v.hlv(b, c_j, r_t, tb, tv, None, false, all_wires); }
        for bp in (0..=msb).rev() {
            va_v.dbl(b, c_j, r_t, tb, tv, None, false, all_wires);
            if (v >> bp) & 1 != 0 {
                if is_sub { halfpp_sub_2m(b, c_j, &va_v.cur, r_t, mode, all_wires); }
                else { halfpp_add_2m(b, c_j, &va_v.cur, r_t, mode, all_wires); }
            }
        }
        va_v.finish(b, c_j, all_wires);
    };

    // Helper: 8-line dirty sandwich swapping `0 <-> +v * 2^m (mod r_odd)` using `zero_test` + 1 dirty wire `d`!
    let inject_v = |b: &mut Builder, cur: &[u16], v: usize| {
        let jv = |b: &mut Builder, c_j: &[u16]| {
            negate_mod_const_r_odd(b, c_j, cur, r_t, tb, tv, all_wires);
            add_v_2m(b, c_j, cur, v, false);
        };
        b.zero_test(cc, cur, d, p_z);
        jv(b, &cc_d);
        b.zero_test(cc, cur, d, p_z);
        jv(b, cc);
        b.zero_test(cc, cur, d, p_z);
        jv(b, cc);
        jv(b, &cc_d);
        b.zero_test(cc, cur, d, p_z);
    };

    // Helper: `cur <- cur - coeff * 2^{-L} * P (mod r_odd)` (or `+ coeff * 2^{-L} * P` if `is_add`):
    // Uses `coeff * 2^{-L} * P = coeff * 2^m - coeff * C * 2^{-L}`:
    //   1. `cur <- cur +/- coeff * 2^m` (`<= 12` ops)
    //   2. `cur <- 2^L * cur` (`l0` (+1 on B3a) doublings)
    //   3. `cur <- cur -/+ coeff * C` (`33 + n_b` halvings + `32 + n_b` doublings)
    //   4. `cur <- 2^{-L} * cur` (`l0` (+1 on B3a) halvings)!
    let add_or_sub_coeff_p = |b: &mut Builder, va: &mut VirtualAccConst, coeff: usize, is_add: bool| {
        if coeff == 0 { return; }
        let n_b = (usize::BITS - coeff.leading_zeros()) as usize;
        // 1. Add `+coeff * 2^m` if `is_add`, else `-coeff * 2^m`:
        add_v_2m(b, cc, &va.cur, coeff, !is_add);
        // 2. Multiply by `2^L`:
        for _ in 0..l0 { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
        if max_sh == 1 { cond_dbl_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires); }
        // 3. Add `+coeff * C` if `!is_add` (for `-coeff * P = -coeff * 2^m + coeff * C * 2^{-L}`), else `-coeff * C`:
        let apply_b_unit = |b: &mut Builder, va: &mut VirtualAccConst, bit_idx: usize, unit_add: bool| {
            if (coeff >> bit_idx) & 1 != 0 {
                let eff_add = if is_add { !unit_add } else { unit_add };
                if eff_add { va.add1(b, cc, r_t, tb, tv, all_wires); }
                else { va.sub1(b, cc, r_t, tb, tv, all_wires); }
            }
        };
        let tot_c = 33 + n_b;
        for j in 0..tot_c {
            if j < n_b { apply_b_unit(b, va, j, true); }
            if j >= 4 && j < 4 + n_b { apply_b_unit(b, va, j - 4, true); }
            if j >= 6 && j < 6 + n_b { apply_b_unit(b, va, j - 6, false); }
            if j >= 10 && j < 10 + n_b { apply_b_unit(b, va, j - 10, true); }
            if j >= 32 && j < 32 + n_b { apply_b_unit(b, va, j - 32, true); }
            if j < tot_c - 1 {
                va.hlv(b, cc, r_t, tb, tv, None, false, all_wires);
            }
        }
        for _ in 0..(tot_c - 1) {
            va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
        }
        // 4. Divide by `2^L`:
        if max_sh == 1 { cond_hlv_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires); }
        for _ in 0..l0 { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
    };

    let mut va = VirtualAccConst::new(acc_t);

    // PASS A: EVEN u_lo = 2, 4, ..., m_ev (u_lo = 0 untouched -> ends at m_ev * 2^{-L} * P)
    for k in 1..(n_tot / 2) {
        step_fwd(b, &mut va);
        step_rev(b, &mut va);
        inject_v(b, &va.cur, 2 * k);
    }

    // SHIFT A -> B: subtract (m_ev - 1) * 2^{-L} * P (or add +1 * 2^{-L} * P when e_bits == 1!)
    if e_bits == 1 {
        add_or_sub_coeff_p(b, &mut va, 1, true);
    } else {
        add_or_sub_coeff_p(b, &mut va, m_ev - 1, false);
    }

    // PASS B: ODD u_lo = 1, 3, ..., n_tot - 1
    inject_v(b, &va.cur, 1);
    for k in 1..(n_tot / 2) {
        step_fwd(b, &mut va);
        step_rev(b, &mut va);
        inject_v(b, &va.cur, 2 * k + 1);
    }

    // FINAL UNSCALE: acc = (n_tot - 1) * 2^{-L} * P + u_lo * C * 2^{-L}
    //   -> sub (n_tot - 1) * 2^m -> -(n_tot - 1 - u_lo) * C * 2^{-L}
    //   -> negate -> +(n_tot - 1 - u_lo) * C * 2^{-L}
    //   -> * 2^L -> +(n_tot - 1 - u_lo) * C -> un-mul C -> (n_tot - 1) ^ u_lo -> flip e_bits -> u_lo!
    add_v_2m(b, cc, &va.cur, n_tot - 1, true);
    negate_mod_const_r_odd(b, cc, &va.cur, r_t, tb, tv, all_wires);
    for _ in 0..l0 {
        va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
    }
    if max_sh == 1 {
        cond_dbl_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires);
    }
    va.finish(b, cc, all_wires);

    // Exact inverse of `v -> v * C` (for `0 <= v < 2^{e_bits} <= 128`, `v * 977 < 2^{17}`):
    for &sh in &[9usize, 8, 7, 6, 4] {
        ctrl_asym_sub_0clean(b, cc, &acc_t[32..32 + e_bits], &acc_t[0..17], sh, None, all_wires);
    }
    {
        let p_c = disjoint_pool(all_wires, &[&acc_t[0..39], cc]);
        for j in 0..e_bits {
            let mut c_j = Vec::with_capacity(cc.len() + 1);
            c_j.extend_from_slice(cc);
            c_j.push(acc_t[j]);
            b.mcx_dirty(&c_j, acc_t[32 + j], &p_c);
        }
        // Flip low `e_bits` bits (`(n_tot - 1) ^ u_lo -> u_lo`) controlled on `cc`:
        for j in 0..e_bits {
            b.mcx_dirty(cc, acc_t[j], &p_c);
        }
    }
}

/// Generalized Half-PP odd-only single-`t` solver (`n_unk <= 8`, uses `fast_echo_inv_halfpp`!).
/// Enters with `acc_t = -u * 2^{-256} * P (mod r_odd)` (`u in 0..2^{n_unk}`),
/// exits with `acc_t[0..n_unk] = u, acc_t[n_unk..] = 0`, `z_rec` restored to `0`!
#[allow(clippy::too_many_arguments)]
fn solve_single_t_odd_halfpp_gen(
    b: &mut Builder,
    cc: &[u16],
    acc_t: &[u16],
    r_t: &[u16],
    mode: HalfPpOddMode,
    n_unk: usize,
    z_rec: &[u16],
    all_wires: &[u16],
) {
    let w = acc_t.len();
    let (tb, tv, l0, max_sh, m_shared) = match mode {
        HalfPpOddMode::Top1 => (1usize, 1usize, 256 - (w - 1), 0usize, w - 1),
        HalfPpOddMode::Sh1 => (0usize, 0usize, 256 - (w - 1), 1usize, w - 2),
        HalfPpOddMode::ConstM(m_cut) => (0usize, 0usize, 256 - m_cut, 0usize, m_cut),
    };
    assert_eq!(r_t.len() + 1 + tb, w);
    let n_rec = z_rec.len();
    assert!(n_rec >= 1 && n_rec <= n_unk && n_unk <= 8);
    let e_bits = n_unk - n_rec;
    assert!(e_bits <= 7, "e_bits={e_bits} > 7");
    let s_max = (1usize << n_unk) - 1;
    let pool_z = disjoint_pool(all_wires, &[acc_t, z_rec, cc]);

    let mut va = VirtualAccConst::new(acc_t);
    // Entry rescale ONCE: -u * 2^{-256} * P -> -u * 2^{-L} * P (m doublings):
    for _ in 0..m_shared {
        va.dbl(b, cc, r_t, tb, tv, None, false, all_wires);
    }
    if max_sh == 1 {
        cond_dbl_b2_or_b3(b, cc, &va.cur, r_t, false, all_wires);
    }

    let use_c1 = big4_halfpp_const1_enabled();
    let drop_b9 = big4_halfpp_const1_break() == 1;
    let step_fwd_even_comp = |b: &mut Builder, va: &mut VirtualAccConst| {
        // Maps `x -> Comp(2^L * (x - 2^m) + (C - 1)) = -2^L * x + P` (~1.4k overhead, ZERO add1/sub1!)
        halfpp_sub_2m(b, cc, &va.cur, r_t, mode, all_wires);
        if max_sh == 1 {
            cond_dbl_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires);
        }
        for j in (0..l0).rev() {
            va.dbl(b, cc, r_t, tb, tv, None, secp_c_even_bit(j, drop_b9), all_wires);
        }
        complement_minus1_const_r_odd(b, cc, &va.cur, r_t, tb, tv, all_wires);
    };
    let step_rev_full_c1 = |b: &mut Builder, va: &mut VirtualAccConst| {
        // Maps `y -> 2^{-L} * (y - C) + 2^m = 2^{-L} * (y + P)` (0 overhead!)
        for j in 0..l0 {
            va.hlv(b, cc, r_t, tb, tv, None, secp_c_pos_bit(j, drop_b9), all_wires);
        }
        if max_sh == 1 {
            cond_hlv_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires);
        }
        halfpp_add_2m(b, cc, &va.cur, r_t, mode, all_wires);
    };
    let step_fwd_c = |b: &mut Builder, va: &mut VirtualAccConst| {
        halfpp_add_2m(b, cc, &va.cur, r_t, mode, all_wires);
        if max_sh == 1 {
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
        if max_sh == 1 {
            cond_hlv_b2_or_b3(b, cc, &va.cur, r_t, true, all_wires);
        }
        halfpp_add_2m(b, cc, &va.cur, r_t, mode, all_wires);
    };

    let s_start = if e_bits >= 1 {
        let s_jump = 1usize << e_bits;
        let k_jump = e_bits - 1;
        for _ in 0..k_jump { va.hlv(b, cc, r_t, tb, tv, None, false, all_wires); }
        if use_c1 {
            fast_negate_mod_const_r_odd(b, cc, &va.cur, r_t, tb, tv, all_wires);
            step_fwd_even_comp(b, &mut va);
            step_rev_full_c1(b, &mut va);
        } else {
            step_fwd_c(b, &mut va);
            step_rev_c(b, &mut va);
        }
        for _ in 0..k_jump { va.dbl(b, cc, r_t, tb, tv, None, false, all_wires); }
        b.zero_test(cc, &va.cur, z_rec[0], &pool_z);
        s_jump + 1
    } else {
        1usize
    };
    if use_c1 {
        // Odd s: `step_fwd_even_comp` gives `-(u-s)*P` directly (~1.4k)!
        // Even s: `step_rev_full_c1` gives `-(u-s)*2^{-L}*P` -> zero_test -> `fast_negate` (~3.6k)!
        // Ends at odd `s_max`: `-(u - s_max)*P = +(s_max - u)*P`!
        fast_negate_mod_const_r_odd(b, cc, &va.cur, r_t, tb, tv, all_wires);
        for s in s_start..=s_max {
            let odd_s = (s & 1) == 1;
            if odd_s { step_fwd_even_comp(b, &mut va); } else { step_rev_full_c1(b, &mut va); }
            for bit in 0..n_rec {
                if (s >> (bit + e_bits)) & 1 != 0 {
                    b.zero_test(cc, &va.cur, z_rec[bit], &pool_z);
                }
            }
            if !odd_s {
                fast_negate_mod_const_r_odd(b, cc, &va.cur, r_t, tb, tv, all_wires);
            }
        }
    } else {
        for s in s_start..=s_max {
            if (s & 1) == 1 { step_fwd_c(b, &mut va); } else { step_rev_c(b, &mut va); }
            for bit in 0..n_rec {
                if (s >> (bit + e_bits)) & 1 != 0 {
                    b.zero_test(cc, &va.cur, z_rec[bit], &pool_z);
                }
            }
        }
    }

    // Step 2: subtract M * P (`M = s_max - (u_hi << e_bits)`) in `l0 + max_sh + n_unk` halvings -> `-u_lo * 2^{-L} * P`!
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
            halfpp_sub_2m(b, &c_b, &va.cur, r_t, mode, all_wires);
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
        fast_echo_inv_halfpp(b, cc, acc_t, r_t, mode, e_bits, all_wires);
    }
    for i in 0..n_rec {
        mcswap(b, cc, z_rec[i], acc_t[e_bits + i], all_wires);
    }
}

/// Fast `1.85x` bounded-`t` modular doubling (`t = v2(r) < k_max` OR `a == 0`, with `a[0..t] === 0^t`):
/// Replaces general `double_mod_even_iron_safe` (`~3,900` ops) with `1` `gated_reduce` + `k_max - 1` MCXs (`~2,100` ops)!
fn double_mod_bounded_t_norot_ex(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r: &[u16],
    k_max: usize,
    const_one_k: usize,
    all_wires: &[u16],
) {
    let w = cur.len();
    debug_assert!(w >= 4 && r.len() == w && k_max >= 1 && k_max < w && const_one_k <= k_max);
    let pool = disjoint_pool(all_wires, &[cur, r, cc]);
    if const_one_k == 0 {
        gated_reduce_const_top_cin(b, &r[1..w], 0, 0, &cur[1..w], cur[0], cc, CarryIn620::Wire(r[0]), &pool);
        b.mcx_dirty(cc, cur[0], &pool);
        for t in 1..k_max {
            for z in 0..t { b.x(r[z]); }
            let mut cc_t = Vec::with_capacity(cc.len() + t + 2);
            cc_t.extend_from_slice(cc);
            for z in 0..=t { cc_t.push(r[z]); }
            cc_t.push(cur[t]);
            b.mcx_dirty(&cc_t, cur[0], &pool);
            for z in 0..t { b.x(r[z]); }
        }
        return;
    }
    let skip_preflip = big4_halfpp_const1_break() == 2;
    if !skip_preflip {
        for t in 1..const_one_k {
            for z in 0..t { b.x(r[z]); }
            let mut cc_t = Vec::with_capacity(cc.len() + t + 1);
            cc_t.extend_from_slice(cc);
            for z in 0..=t { cc_t.push(r[z]); }
            b.mcx_dirty(&cc_t, cur[t], &pool);
            for z in 0..t { b.x(r[z]); }
        }
    }
    gated_reduce_const_top_cin(b, &r[1..w], 0, 0, &cur[1..w], cur[0], cc, CarryIn620::Zero, &pool);
    b.mcx_dirty(cc, cur[0], &pool);
    {
        let mut cc_0 = Vec::with_capacity(cc.len() + 1);
        cc_0.extend_from_slice(cc);
        cc_0.push(r[0]);
        b.mcx_dirty(&cc_0, cur[0], &pool);
    }
    for t in 1..k_max {
        for z in 0..t { b.x(r[z]); }
        if t < const_one_k { b.x(cur[t]); }
        let mut cc_t = Vec::with_capacity(cc.len() + t + 2);
        cc_t.extend_from_slice(cc);
        for z in 0..=t { cc_t.push(r[z]); }
        cc_t.push(cur[t]);
        b.mcx_dirty(&cc_t, cur[0], &pool);
        if t < const_one_k { b.x(cur[t]); }
        for z in 0..t { b.x(r[z]); }
    }
}

fn double_mod_bounded_t_norot(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r: &[u16],
    k_max: usize,
    all_wires: &[u16],
) {
    double_mod_bounded_t_norot_ex(b, cc, cur, r, k_max, 0, all_wires);
}

/// Zero-rotation virtual accumulator using `double_mod_bounded_t_norot` (`1.85x` faster than `VirtualAcc` for `t < k_max`!).
/// Exact qubit-`q` bounded-`t` modular doubling (`cur <- (2 * cur + q * 2^t) mod r`) using 1 clean wire `c_tmp = 0`:
/// Identical to `const_one_k = 0` when `q == 0` and `const_one_k = k_max` when `q == 1` (`c_tmp` restored to 0!).
#[allow(clippy::too_many_arguments)]
fn double_mod_bounded_t_norot_q(
    b: &mut Builder,
    cc: &[u16],
    cur: &[u16],
    r: &[u16],
    k_max: usize,
    q: u16,
    c_tmp: u16,
    all_wires: &[u16],
) {
    let w = cur.len();
    debug_assert!(w >= 4 && r.len() == w && k_max >= 1 && k_max < w);
    let pool = disjoint_pool(all_wires, &[cur, r, cc, &[q, c_tmp]]);
    b.x(q);
    b.ccx(r[0], q, c_tmp);
    b.x(q);
    for t in 1..k_max {
        for z in 0..t { b.x(r[z]); }
        let mut cc_t = Vec::with_capacity(cc.len() + t + 2);
        cc_t.extend_from_slice(cc);
        for z in 0..=t { cc_t.push(r[z]); }
        cc_t.push(q);
        b.mcx_dirty(&cc_t, cur[t], &pool);
        for z in 0..t { b.x(r[z]); }
    }
    gated_reduce_const_top_cin(b, &r[1..w], 0, 0, &cur[1..w], cur[0], cc, CarryIn620::Wire(c_tmp), &pool);
    b.x(q);
    b.ccx(r[0], q, c_tmp);
    b.x(q);
    b.mcx_dirty(cc, cur[0], &pool);
    {
        let mut cc_0q = Vec::with_capacity(cc.len() + 2);
        cc_0q.extend_from_slice(cc);
        cc_0q.push(r[0]);
        cc_0q.push(q);
        b.mcx_dirty(&cc_0q, cur[0], &pool);
    }
    for t in 1..k_max {
        for z in 0..t { b.x(r[z]); }
        b.cx(q, cur[t]);
        let mut cc_t = Vec::with_capacity(cc.len() + t + 2);
        cc_t.extend_from_slice(cc);
        for z in 0..=t { cc_t.push(r[z]); }
        cc_t.push(cur[t]);
        b.mcx_dirty(&cc_t, cur[0], &pool);
        b.cx(q, cur[t]);
        for z in 0..t { b.x(r[z]); }
    }
}

struct VirtualAccBoundedT<'a> {
    orig: &'a [u16],
    cur: Vec<u16>,
    net_sh: isize,
    k_max: usize,
}

impl<'a> VirtualAccBoundedT<'a> {
    fn new(a: &'a [u16], k_max: usize) -> Self {
        Self { orig: a, cur: a.to_vec(), net_sh: 0, k_max }
    }
    fn dbl(&mut self, b: &mut Builder, cc: &[u16], r: &[u16], all: &[u16]) {
        self.dbl_ex(b, cc, r, 0, all);
    }
    fn hlv(&mut self, b: &mut Builder, cc: &[u16], r: &[u16], all: &[u16]) {
        self.hlv_ex(b, cc, r, 0, all);
    }
    fn dbl_ex(&mut self, b: &mut Builder, cc: &[u16], r: &[u16], const_one_k: usize, all: &[u16]) {
        self.cur.rotate_right(1);
        self.net_sh += 1;
        double_mod_bounded_t_norot_ex(b, cc, &self.cur, r, self.k_max, const_one_k, all);
    }
    fn dbl_q(&mut self, b: &mut Builder, cc: &[u16], r: &[u16], q: u16, c_tmp: u16, all: &[u16]) {
        self.cur.rotate_right(1);
        self.net_sh += 1;
        double_mod_bounded_t_norot_q(b, cc, &self.cur, r, self.k_max, q, c_tmp, all);
    }
    fn hlv_q(&mut self, b: &mut Builder, cc: &[u16], r: &[u16], q: u16, c_tmp: u16, all: &[u16]) {
        b.reverse(|b| double_mod_bounded_t_norot_q(b, cc, &self.cur, r, self.k_max, q, c_tmp, all));
        self.cur.rotate_left(1);
        self.net_sh -= 1;
    }
    fn hlv_ex(&mut self, b: &mut Builder, cc: &[u16], r: &[u16], const_one_k: usize, all: &[u16]) {
        b.reverse(|b| double_mod_bounded_t_norot_ex(b, cc, &self.cur, r, self.k_max, const_one_k, all));
        self.cur.rotate_left(1);
        self.net_sh -= 1;
    }
    fn finish(self, b: &mut Builder, guard: &[u16], all: &[u16]) {
        let w = self.orig.len() as isize;
        let rem = self.net_sh.rem_euclid(w) as usize;
        if rem != 0 {
            let pool = disjoint_pool(all, &[self.orig, guard]);
            b.rot_left(guard, self.orig, rem, &pool);
        }
    }
}

/// Generalized shared multi-`t` Half-PP solver on `(acc, r_in)` (`r_in >= 2^{m_cut + k_bits - 1}`, so `r_odd > 2^{m_cut}` for ALL `t < k_bits`!):
/// Enters with `acc[0..t] == 0`, `acc[t..w] = -u_t * 2^{-256} * P (mod r_in[t..w])`, `z_dst` clean `0` (`len = k_bits`).
/// Exits with `acc === 0`, `z_dst[t..k_bits] = u_t` (`z_dst[0..t]` untouched = `0`!)!
/// Works for `1 <= k_bits <= 8` (`is_top1 = false` or `true`, note `is_top1` requires `k_bits == 1` or `m_cut` fits `r_odd`!),
/// sharing `s = 1..2^{k_bits - 1} - 1` across ALL `t`, and running odd-only `r_in[0] == 1` for `s = 2^{k_bits - 1}..2^{k_bits} - 1`!
#[allow(clippy::too_many_arguments)]
fn run_shared_pingpong_halfpp_gen(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    r_in: &[u16],
    is_top1: bool,
    k_bits: usize,
    m_cut: usize,
    z_dst: &[u16],
    all_wires: &[u16],
) {
    assert!((1..=8).contains(&k_bits) && z_dst.len() == k_bits);
    assert_eq!(r_in.len(), if is_top1 { acc.len() - 1 } else { acc.len() });
    assert!(m_cut >= 1 && m_cut + k_bits <= acc.len());
    assert!(!is_top1 || k_bits == 1, "is_top1 shared Half-PP only valid for k_bits == 1; pass full r_in with is_top1 = false");
    let l0 = 256 - m_cut;
    assert!(l0 > 32);
    let s_max = (1usize << k_bits) - 1;
    let s_shared_end = if k_bits >= 2 { (1usize << (k_bits - 1)) - 1 } else { 0 };

    // Entry rescale ONCE: -u * 2^{-256} * P -> -u * 2^{-l0} * P (`m_cut` doublings!):
    if is_top1 {
        let mut va_e = VirtualAcc::new(acc);
        for _ in 0..m_cut { va_e.dbl_top1(b, ctrls, r_in, None, all_wires); }
        va_e.finish(b, ctrls, all_wires);
    } else {
        let mut va_e = VirtualAccBoundedT::new(acc, k_bits);
        for _ in 0..m_cut { va_e.dbl(b, ctrls, r_in, all_wires); }
        va_e.finish(b, ctrls, all_wires);
    }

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

    let add_2m_slices = |b: &mut Builder, cur_a: &[u16], s_cur: usize, is_sub: bool| {
        for t in 0..k_bits {
            let lim = 1usize << (k_bits - t);
            if s_cur >= lim { continue; }
            for z in 0..t { b.x(r_in[z]); }
            let mut cc = Vec::with_capacity(ctrls.len() + t + 1);
            cc.extend_from_slice(ctrls);
            for z in 0..=t { cc.push(r_in[z]); }
            let mt = m_cut;
            if is_top1 {
                assert_eq!(mt, cur_a.len() - t - 1);
                if is_sub {
                    b.reverse(|b| add_2m_top1_const_r_odd(b, &cc, &cur_a[t..], &r_in[t + 1..], all_wires));
                } else {
                    add_2m_top1_const_r_odd(b, &cc, &cur_a[t..], &r_in[t + 1..], all_wires);
                }
            } else if is_sub {
                b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t..], &r_in[t..], false, mt, all_wires));
            } else {
                add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t..], &r_in[t..], false, mt, all_wires);
            }
            for z in 0..t { b.x(r_in[z]); }
        }
    };

    let use_c1 = big4_halfpp_const1_enabled() && !is_top1;
    let brk_c1 = big4_halfpp_const1_break();
    let pool_z = disjoint_pool(all_wires, &[acc, &r_in[..k_bits], z_dst, ctrls]);
    if use_c1 {
        negate_mod_0clean(b, ctrls, acc, r_in, all_wires);
    }
    for s in 1..=s_max {
        let odd_s = (s & 1) == 1;
        if s <= s_shared_end {
            if is_top1 {
                let mut va = VirtualAcc::new(acc);
                if odd_s {
                    add_2m_slices(b, &va.cur, s, false);
                    for j in (0..l0).rev() {
                        va.dbl_top1(b, ctrls, r_in, None, all_wires);
                        if matches!(j, 32 | 10 | 4 | 0) { add_unit_slices(b, &va.cur, s, false); }
                        else if j == 6 { add_unit_slices(b, &va.cur, s, true); }
                    }
                } else {
                    for j in 0..l0 {
                        if matches!(j, 0 | 4 | 10 | 32) { add_unit_slices(b, &va.cur, s, false); }
                        else if j == 6 { add_unit_slices(b, &va.cur, s, true); }
                        va.hlv_top1(b, ctrls, r_in, None, all_wires);
                    }
                    add_2m_slices(b, &va.cur, s, false);
                }
                va.finish(b, ctrls, all_wires);
            } else if use_c1 {
                let mut k_act = 0usize;
                while k_act < k_bits && s < (1usize << (k_bits - k_act)) { k_act += 1; }
                let mut va = VirtualAccBoundedT::new(acc, k_bits);
                if odd_s {
                    add_2m_slices(b, &va.cur, s, true);
                    for j in (0..l0).rev() {
                        let c1k = if secp_c_pos_bit(j, false) { k_act } else { 0 };
                        va.dbl_ex(b, ctrls, r_in, c1k, all_wires);
                    }
                } else {
                    for j in 0..l0 {
                        let c1k = if secp_c_pos_bit(j, false) { k_act } else { 0 };
                        va.hlv_ex(b, ctrls, r_in, c1k, all_wires);
                    }
                    add_2m_slices(b, &va.cur, s, false);
                }
                va.finish(b, ctrls, all_wires);
            } else {
                let mut va = VirtualAccBoundedT::new(acc, k_bits);
                if odd_s {
                    add_2m_slices(b, &va.cur, s, false);
                    for j in (0..l0).rev() {
                        va.dbl(b, ctrls, r_in, all_wires);
                        if matches!(j, 32 | 10 | 4 | 0) { add_unit_slices(b, &va.cur, s, false); }
                        else if j == 6 { add_unit_slices(b, &va.cur, s, true); }
                    }
                } else {
                    for j in 0..l0 {
                        if matches!(j, 0 | 4 | 10 | 32) { add_unit_slices(b, &va.cur, s, false); }
                        else if j == 6 { add_unit_slices(b, &va.cur, s, true); }
                        va.hlv(b, ctrls, r_in, all_wires);
                    }
                    add_2m_slices(b, &va.cur, s, false);
                }
                va.finish(b, ctrls, all_wires);
            }
        } else {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(r_in[0]);
            if use_c1 {
                let mut va = VirtualAccConst::new(acc);
                if odd_s {
                    b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &cc, &va.cur, r_in, false, m_cut, all_wires));
                    for j in (0..l0).rev() {
                        va.dbl(b, &cc, &r_in[1..], 0, 0, None, secp_c_even_bit(j, false), all_wires);
                    }
                    va.finish(b, &cc, all_wires);
                    if !(brk_c1 == 3 && s == s_max) {
                        complement_minus1_const_r_odd(b, &cc, acc, &r_in[1..], 0, 0, all_wires);
                    }
                } else {
                    for j in 0..l0 {
                        va.hlv(b, &cc, &r_in[1..], 0, 0, None, secp_c_pos_bit(j, false), all_wires);
                    }
                    add_2pow_m_mod_r_odd_0clean(b, &cc, &va.cur, r_in, false, m_cut, all_wires);
                    va.finish(b, &cc, all_wires);
                }
            } else {
                let mut va = VirtualAcc::new(acc);
                if odd_s {
                    if is_top1 { add_2m_top1_const_r_odd(b, &cc, &va.cur, &r_in[1..], all_wires); }
                    else { add_2pow_m_mod_r_odd_0clean(b, &cc, &va.cur, r_in, false, m_cut, all_wires); }
                    for j in (0..l0).rev() {
                        if is_top1 { va.dbl_odd_top1(b, &cc, r_in, None, false, all_wires); }
                        else { va.dbl_odd(b, &cc, r_in, None, false, all_wires); }
                        if matches!(j, 32 | 10 | 4 | 0) {
                            if is_top1 { va.sub1_odd_top1(b, &cc, r_in, all_wires); } else { va.sub1_odd(b, &cc, r_in, all_wires); }
                        } else if j == 6 {
                            if is_top1 { va.add1_odd_top1(b, &cc, r_in, all_wires); } else { va.add1_odd(b, &cc, r_in, all_wires); }
                        }
                    }
                } else {
                    for j in 0..l0 {
                        if matches!(j, 0 | 4 | 10 | 32) {
                            if is_top1 { va.sub1_odd_top1(b, &cc, r_in, all_wires); } else { va.sub1_odd(b, &cc, r_in, all_wires); }
                        } else if j == 6 {
                            if is_top1 { va.add1_odd_top1(b, &cc, r_in, all_wires); } else { va.add1_odd(b, &cc, r_in, all_wires); }
                        }
                        if is_top1 { va.hlv_odd_top1(b, &cc, r_in, None, false, all_wires); }
                        else { va.hlv_odd(b, &cc, r_in, None, false, all_wires); }
                    }
                    if is_top1 { add_2m_top1_const_r_odd(b, &cc, &va.cur, &r_in[1..], all_wires); }
                    else { add_2pow_m_mod_r_odd_0clean(b, &cc, &va.cur, r_in, false, m_cut, all_wires); }
                }
                va.finish(b, &cc, all_wires);
            }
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
        if use_c1 {
            if s <= s_shared_end {
                negate_mod_0clean(b, ctrls, acc, r_in, all_wires);
            } else if !odd_s {
                let mut cc = Vec::with_capacity(ctrls.len() + 1);
                cc.extend_from_slice(ctrls);
                cc.push(r_in[0]);
                fast_negate_mod_const_r_odd(b, &cc, acc, &r_in[1..], 0, 0, all_wires);
            }
        }
    }

    // Step 2: zero out `acc = (s_max - u_t) * 2^{-l0} * P` in `l0 + k_bits` halvings!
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
    let apply_bit_sub2m = |b: &mut Builder, cur_a: &[u16], b_idx: usize| {
        for t in 0..(k_bits - b_idx) {
            for z in 0..t { b.x(r_in[z]); }
            let zb = z_dst[t + b_idx];
            b.x(zb);
            let mut cc = Vec::with_capacity(ctrls.len() + t + 2);
            cc.extend_from_slice(ctrls);
            for z in 0..=t { cc.push(r_in[z]); }
            cc.push(zb);
            let mt = m_cut;
            if is_top1 {
                b.reverse(|b| add_2m_top1_const_r_odd(b, &cc, &cur_a[t..], &r_in[t + 1..], all_wires));
            } else {
                b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &cc, &cur_a[t..], &r_in[t..], false, mt, all_wires));
            }
            b.x(zb);
            for z in 0..t { b.x(r_in[z]); }
        }
    };
    if is_top1 {
        let mut va_z = VirtualAcc::new(acc);
        for j in 0..(l0 + k_bits) {
            if j < k_bits { apply_bit_m(b, &va_z.cur, j, true); }
            if j >= 4 && j < 4 + k_bits { apply_bit_m(b, &va_z.cur, j - 4, true); }
            if j >= 6 && j < 6 + k_bits { apply_bit_m(b, &va_z.cur, j - 6, false); }
            if j >= 10 && j < 10 + k_bits { apply_bit_m(b, &va_z.cur, j - 10, true); }
            if j >= 32 && j < 32 + k_bits { apply_bit_m(b, &va_z.cur, j - 32, true); }
            if j >= l0 { apply_bit_sub2m(b, &va_z.cur, j - l0); }
            if j < l0 + k_bits - 1 { va_z.hlv_top1(b, ctrls, r_in, None, all_wires); }
        }
        va_z.finish(b, ctrls, all_wires);
    } else {
        let mut va_z = VirtualAccBoundedT::new(acc, k_bits);
        for j in 0..(l0 + k_bits) {
            if j < k_bits { apply_bit_m(b, &va_z.cur, j, true); }
            if j >= 4 && j < 4 + k_bits { apply_bit_m(b, &va_z.cur, j - 4, true); }
            if j >= 6 && j < 6 + k_bits { apply_bit_m(b, &va_z.cur, j - 6, false); }
            if j >= 10 && j < 10 + k_bits { apply_bit_m(b, &va_z.cur, j - 10, true); }
            if j >= 32 && j < 32 + k_bits { apply_bit_m(b, &va_z.cur, j - 32, true); }
            if j >= l0 { apply_bit_sub2m(b, &va_z.cur, j - l0); }
            if j < l0 + k_bits - 1 { va_z.hlv(b, ctrls, r_in, all_wires); }
        }
        va_z.finish(b, ctrls, all_wires);
    }
}

/// Exact 1-clean-wire modular add: `acc <- (acc + addend) mod r_m` (`0 <= acc, addend < r_m < 2^w`, `c_ov === 0` on entry/exit!).
fn add_mod_1clean_gen(
    b: &mut Builder,
    cc: &[u16],
    acc: &[u16],
    addend: &[u16],
    r_m: &[u16],
    c_ov: u16,
    all_wires: &[u16],
) {
    let w = acc.len();
    assert_eq!(addend.len(), w);
    assert_eq!(r_m.len(), w);
    let pool = disjoint_pool(all_wires, &[cc, acc, addend, r_m, &[c_ov]]);
    let mut cc_ov = Vec::with_capacity(cc.len() + 1);
    cc_ov.extend_from_slice(cc);
    cc_ov.push(c_ov);

    b.ttk_ctrl_add(cc, addend, acc, Some(c_ov), &pool);
    b.mcx_dirty(cc, c_ov, &pool);
    b.ttk_lt(cc, acc, r_m, c_ov, &pool);
    // Now `c_ov == cc & [acc_old + addend >= r_m]` EXACTLY!
    b.ttk_ctrl_sub(&cc_ov, r_m, acc, None, &pool);
    // Now `acc == (acc_old + addend) mod r_m`, and `[acc < addend]` iff overflow occurred!
    b.ttk_lt(cc, acc, addend, c_ov, &pool);
}

fn sub_mod_1clean_gen(
    b: &mut Builder,
    cc: &[u16],
    acc: &[u16],
    addend: &[u16],
    r_m: &[u16],
    c_ov: u16,
    all_wires: &[u16],
) {
    b.reverse(|b| add_mod_1clean_gen(b, cc, acc, addend, r_m, c_ov, all_wires));
}

/// Ultra-fast (`~1.0M` raw!) cached-`P_r` solver for `2^{k_bits} <= r' < 2^w_sm` (`w_sm = 62` or `66`, `k_bits <= 9`):
/// Enters with `acc_sm[0..w_sm]` holding `2^t * (-u_t * 2^{-256} * P mod r_odd)` (`acc_sm[0..t] == 0`),
/// `p_r[0..w_sm]` CLEAN `0`, `z_dst[0..k_bits]` CLEAN `0`, `c_ov` CLEAN `0`!
/// Exits with `acc_sm === 0`, `p_r === 0`, `c_ov === 0`, `z_dst[t..k_bits] = u_t`!
#[allow(clippy::too_many_arguments)]
fn solve_small_cached_pr(
    b: &mut Builder,
    cc: &[u16],
    acc_sm: &[u16],
    r_sm: &[u16],
    p_r: &[u16],
    z_dst: &[u16],
    c_ov: u16,
    k_bits: usize,
    all_wires: &[u16],
) {
    let w_sm = acc_sm.len();
    assert_eq!(r_sm.len(), w_sm);
    assert_eq!(p_r.len(), w_sm);
    assert_eq!(z_dst.len(), k_bits);
    assert!(k_bits >= 1 && k_bits <= 9 && w_sm > k_bits + 2);
    let s_max = (1usize << k_bits) - 1;

    // Step 1: Build `p_r = 2^t * (2^{-256} * P mod r_odd)` = `2^t * (1 - C * 2^{-256}) mod r_sm`!
    //   Start with `p_r = 2^t * C mod r_sm` (33 doublings from 0, injecting `2^t` at bits 32, 10, -6, 4, 0):
    let add_or_sub_2t = |b: &mut Builder, cur_p: &[u16], is_add: bool| {
        for t in 0..k_bits {
            for z in 0..t { b.x(r_sm[z]); }
            let mut c_t = Vec::with_capacity(cc.len() + t + 1);
            c_t.extend_from_slice(cc);
            for z in 0..=t { c_t.push(r_sm[z]); }
            if is_add {
                b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &c_t, &cur_p[t..], &r_sm[t..], None, false, all_wires));
                super::div_622::double_mod_odd_only_0clean_norot(b, &c_t, &cur_p[t..], &r_sm[t..], None, true, all_wires);
            } else {
                b.reverse(|b| {
                    b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &c_t, &cur_p[t..], &r_sm[t..], None, false, all_wires));
                    super::div_622::double_mod_odd_only_0clean_norot(b, &c_t, &cur_p[t..], &r_sm[t..], None, true, all_wires);
                });
            }
            for z in 0..t { b.x(r_sm[z]); }
        }
    };
    let build_pr_start = b.rows.len();
    {
        let mut va_p = VirtualAcc::new(p_r);
        for j in (0..=32usize).rev() {
            if j < 32 { va_p.dbl(b, cc, r_sm, None, all_wires); }
            if matches!(j, 32 | 10 | 4 | 0) { add_or_sub_2t(b, &va_p.cur, true); }
            else if j == 6 { add_or_sub_2t(b, &va_p.cur, false); }
        }
        for _ in 0..256 {
            va_p.hlv(b, cc, r_sm, None, all_wires);
        }
        negate_mod_0clean(b, cc, &va_p.cur, r_sm, all_wires);
        add_or_sub_2t(b, &va_p.cur, true);
        va_p.finish(b, cc, all_wires);
    }
    let build_pr_end = b.rows.len();

    // Step 2: `for s in 1..=s_max`: 1 single `w_sm`-bit modular add `acc_sm += p_r (mod r_sm)` + record `u_t`!
    let pool_z = disjoint_pool(all_wires, &[acc_sm, &r_sm[..k_bits], z_dst, cc]);
    for s in 1..=s_max {
        add_mod_1clean_gen(b, cc, acc_sm, p_r, r_sm, c_ov, all_wires);
        for t in 0..k_bits {
            let n_unk = k_bits - t;
            if s > (1usize << n_unk) - 1 { continue; }
            for z in 0..t { b.x(r_sm[z]); }
            let mut c_t = Vec::with_capacity(cc.len() + t + 1);
            c_t.extend_from_slice(cc);
            for z in 0..=t { c_t.push(r_sm[z]); }
            for bit in 0..n_unk {
                if (s >> bit) & 1 != 0 {
                    b.zero_test(&c_t, acc_sm, z_dst[t + bit], &pool_z);
                }
            }
            for z in 0..t { b.x(r_sm[z]); }
        }
    }

    // Step 3: Now `acc_sm = (s_max - u_t) * p_r (mod r_sm)` for ALL `t in 0..k_bits`!
    //   Subtract `(s_max - u_t) * p_r` in `k_bits` modular subtractions (`bit = 0..k_bits`, doubling `p_r` each bit)!
    //   Bit `b_idx` of `(s_max - u_t)` is:
    //     - `1` unconditionally when `b_idx >= k_bits - t` (i.e. `r_sm[0..(k_bits - b_idx)] == 0`),
    //     - `!z_dst[t + b_idx]` when `t < k_bits - b_idx`!
    //   Equivalently: for each `t in 0..k_bits`:
    //     - if `t + b_idx < k_bits`: subtract `p_r` when `cc && (v2(r_sm) == t) && !z_dst[t + b_idx]`,
    //     - if `t + b_idx >= k_bits`: subtract `p_r` when `cc && (v2(r_sm) == t)`!
    //   Compute `c_ov = [sub_bit == 1]` into `c_ov`? Wait: `sub_mod_1clean_gen` needs `c_ov === 0`!
    //   So just call `sub_mod_1clean_gen` directly for each `t` (at most `k_bits * (k_bits + 1) / 2 ~ 36` `w_sm`-bit subs = ~0.04M ops!!)!
    let mut va_p = VirtualAcc::new(p_r);
    for b_idx in 0..k_bits {
        for t in 0..k_bits {
            for z in 0..t { b.x(r_sm[z]); }
            if t + b_idx < k_bits {
                let zb = z_dst[t + b_idx];
                b.x(zb);
                let mut c_t = Vec::with_capacity(cc.len() + t + 2);
                c_t.extend_from_slice(cc);
                for z in 0..=t { c_t.push(r_sm[z]); }
                c_t.push(zb);
                sub_mod_1clean_gen(b, &c_t, &acc_sm[t..], &va_p.cur[t..], &r_sm[t..], c_ov, all_wires);
                b.x(zb);
            } else {
                let mut c_t = Vec::with_capacity(cc.len() + t + 1);
                c_t.extend_from_slice(cc);
                for z in 0..=t { c_t.push(r_sm[z]); }
                sub_mod_1clean_gen(b, &c_t, &acc_sm[t..], &va_p.cur[t..], &r_sm[t..], c_ov, all_wires);
            }
            for z in 0..t { b.x(r_sm[z]); }
        }
        if b_idx + 1 < k_bits {
            va_p.dbl(b, cc, r_sm, None, all_wires);
        }
    }
    for _ in 0..(k_bits - 1) {
        va_p.hlv(b, cc, r_sm, None, all_wires);
    }
    va_p.finish(b, cc, all_wires);

    // Step 4: Uncompute `p_r -> 0`!
    let rev_pr: Vec<Row> = b.rows[build_pr_start..build_pr_end].iter().rev().copied().collect();
    b.rows.extend_from_slice(&rev_pr);
}

/// Multi-LSB-consuming Horner (`k in 1..=5`) on odd Top-1 `r_odd = 1 + 2*r_mid + 2^{w-1}` (`w = rem.len()`):
/// `rem` enters with `rem[0..w-k] === 0`, `rem[w-k..w] == u_lo` (`k` bits); `u_hi` has len `w - 1 - k`.
/// Computes `rem <- (-P * (2^k * u_hi + u_lo)) mod r_odd` in 1 single Top-1 band!
#[allow(clippy::too_many_arguments)]

/// Computes `rem <- (-P * (2^k * u_hi + u_lo)) mod r_odd` in 1 single Top-1 band for `u_hi.len() > w - 1` (e.g. 256-bit `Z_k`)!
/// Entry: `rem[0..k] = u_lo`, `rem[k..w] = 0`, `w = 2 + r_mid.len()`, `1 <= k <= 6`.
#[allow(clippy::too_many_arguments)]
pub fn horner_consume_k_lsb_top1_odd_256(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    u_hi: &[u16],
    r_mid: &[u16],
    k: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    assert!((1..=8).contains(&k));
    assert_eq!(w, 2 + r_mid.len());
    assert!(u_hi.len() > w - 1);
    assert!(can_fast_horner_620(w, u_hi.len(), 1, 1));
    if k == 1 {
        echo_2neg256_p_1bit_const_r_odd(b, ctrls, rem, r_mid, 1, 1, all_wires);
        let mut va = VirtualAccConst::new(rem);
        for _ in 0..(u_hi.len() - (w - 1) + 1) {
            va.hlv(b, ctrls, r_mid, 1, 1, None, false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
    } else {
        b.reverse(|b| fast_echo_inv_halfpp(b, ctrls, rem, r_mid, HalfPpOddMode::Top1, k, all_wires));
        negate_mod_const_r_odd(b, ctrls, rem, r_mid, 1, 1, all_wires);
        let mut va = VirtualAccConst::new(rem);
        for _ in 0..(u_hi.len() + k) {
            va.hlv(b, ctrls, r_mid, 1, 1, None, false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
    }
    horner_s7_const_r_odd_fast_ex(b, ctrls, rem, u_hi, 0, r_mid, 1, 1, all_wires, false, 0, None);
    let mut va = VirtualAccConst::new(rem);
    for _ in 0..k { va.dbl(b, ctrls, r_mid, 1, 1, None, false, all_wires); }
    va.finish(b, ctrls, all_wires);
}

/// Computes `rem <- (-P * (2^L * u_hi + u_lo)) mod r_odd` in 1 single Top-1 band (`2 <= k <= 6`, `L = w - 1 - k`)!
/// Entry: `rem[0..w-k] = 0`, `rem[w-k..w] = u_hi` (`k` MSBs), `u_lo` has len `L = w - 1 - k`.
#[allow(clippy::too_many_arguments)]
pub fn horner_consume_k_msb_top1_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    u_lo: &[u16],
    r_mid: &[u16],
    k: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    assert!((2..=6).contains(&k));
    assert_eq!(w, 2 + r_mid.len());
    assert_eq!(u_lo.len(), w - 1 - k);
    for j in 0..k { mcswap(b, ctrls, rem[j], rem[w - k + j], all_wires); }
    b.reverse(|b| fast_echo_inv_halfpp(b, ctrls, rem, r_mid, HalfPpOddMode::Top1, k, all_wires));
    negate_mod_const_r_odd(b, ctrls, rem, r_mid, 1, 1, all_wires);
    assert!(can_fast_horner_620(w, u_lo.len(), 1, 1));
    {
        let mut va = VirtualAccConst::new(rem);
        for _ in 0..k { va.hlv(b, ctrls, r_mid, 1, 1, None, false, all_wires); }
        va.finish(b, ctrls, all_wires);
    }
    horner_s7_const_r_odd_fast_ex(b, ctrls, rem, u_lo, 0, r_mid, 1, 1, all_wires, false, 0, None);
}

fn horner_consume_k_lsb_top1_odd(
    b: &mut Builder,
    ctrls: &[u16],
    rem: &[u16],
    u_hi: &[u16],
    r_mid: &[u16],
    k: usize,
    all_wires: &[u16],
) {
    let w = rem.len();
    assert!((1..=6).contains(&k));
    assert_eq!(w, 2 + r_mid.len());
    assert_eq!(u_hi.len(), w - 1 - k);
    if k == 1 {
        horner_consume_1lsb_const_r_odd(b, ctrls, rem, u_hi, r_mid, 1, 1, all_wires);
        return;
    }
    for j in 0..k {
        mcswap(b, ctrls, rem[j], rem[w - k + j], all_wires);
    }
    // `b.reverse(fast_echo_inv_halfpp)` maps `u_lo -> -u_lo * 2^{-L} * P (mod r_odd)` (`L = 256 - (w - 1)`):
    b.reverse(|b| fast_echo_inv_halfpp(b, ctrls, rem, r_mid, HalfPpOddMode::Top1, k, all_wires));
    // Negate -> `+u_lo * 2^{-L} * P`, then halve `(w - 1) + k` -> `+u_lo * 2^{-256 - k} * P`:
    negate_mod_const_r_odd(b, ctrls, rem, r_mid, 1, 1, all_wires);
    let fast = can_fast_horner_620(w, u_hi.len(), 1, 1);
    assert!(fast, "horner_consume_k_lsb_top1_odd expects fast Horner");
    {
        let mut va = VirtualAccConst::new(rem);
        for _ in 0..((w - 1) + k) {
            va.hlv(b, ctrls, r_mid, 1, 1, None, false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
    }
    // `horner_s7_const_r_odd_fast_ex(..., rem_is_zero=false)` maps `A -> -2^{256} * A - P * u_hi = -P * (u_hi + u_lo * 2^{-k})`:
    horner_s7_const_r_odd_fast_ex(b, ctrls, rem, u_hi, 0, r_mid, 1, 1, all_wires, false, 0, None);
    // Double `k` times -> `-P * (2^k * u_hi + u_lo)`:
    {
        let mut va = VirtualAccConst::new(rem);
        for _ in 0..k {
            va.dbl(b, ctrls, r_mid, 1, 1, None, false, all_wires);
        }
        va.finish(b, ctrls, all_wires);
    }
}

/// 1-control, 0-clean-wire shared `t in {0, 1}` fast inverse-echo (`m_sh = 120, l0 = 136`, `r_in >= 2^{129}`!):
/// Enters with `g12 == 1` iff `(r_in[0] == 1 || r_in[1] == 1)` (`t in {0, 1}`),
/// `acc[0..w] = -u_0 * 2^{-256} * P mod r_in` (`t = 0`, `u_0 in 0..256`),
/// `acc[0] = 0, acc[1..w] = -u_1 * 2^{-256} * P mod (r_in/2)` (`t = 1`, `u_1 in 0..128`).
/// Exits with `acc[0..8] = u_pos[0..8]` (including `acc[0] = 1` on `t = 1`!) and `acc[8..w] = 0`!
/// Uses `v * 2^{m_sh} < 2^{m_sh + 8} < r_odd` -> 4-Toffoli XOR `inject_v` (`0.3M` total vs `50M`!)!
#[allow(clippy::too_many_arguments)]
fn shared_fast_echo_inv_halfpp_t01(
    b: &mut Builder,
    g12: u16,
    acc: &[u16],
    r_in: &[u16],
    m_sh: usize,
    all_wires: &[u16],
) {
    let w = acc.len();
    assert!(w >= m_sh + 10 && r_in.len() == w && m_sh >= 10);
    let l0 = 256 - m_sh;
    assert!(l0 > 40);
    let en = [g12];

    let pool_d = disjoint_pool(all_wires, &[acc, r_in, &en]);
    assert!(pool_d.len() >= 12);
    let d = pool_d[0];
    let p_z = &pool_d[1..];

    // 0. Entry rescale ONCE: -u_t * 2^{-256} * P -> -u_t * 2^{-l0} * P (`m_sh` doublings, 1-ctrl `&[g12]`!):
    {
        let mut va_e = VirtualAccBoundedT::new(acc, 2);
        for _ in 0..m_sh {
            va_e.dbl(b, &en, r_in, all_wires);
        }
        va_e.finish(b, &en, all_wires);
    }

    let add_unit_01 = |b: &mut Builder, cur_a: &[u16], is_add: bool| {
        // t = 0 (`r_in[0] == 1`)
        let cc0 = [g12, r_in[0]];
        if is_add {
            b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc0, cur_a, r_in, None, false, all_wires));
            super::div_622::double_mod_odd_only_0clean_norot(b, &cc0, cur_a, r_in, None, true, all_wires);
        } else {
            b.reverse(|b| {
                b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc0, cur_a, r_in, None, false, all_wires));
                super::div_622::double_mod_odd_only_0clean_norot(b, &cc0, cur_a, r_in, None, true, all_wires);
            });
        }
        // t = 1 (`!r_in[0]`, since `g12 == 1` guarantees `t in {0, 1}`!)
        b.x(r_in[0]);
        if is_add {
            b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc0, &cur_a[1..], &r_in[1..], None, false, all_wires));
            super::div_622::double_mod_odd_only_0clean_norot(b, &cc0, &cur_a[1..], &r_in[1..], None, true, all_wires);
        } else {
            b.reverse(|b| {
                b.reverse(|b| super::div_622::double_mod_odd_only_0clean_norot(b, &cc0, &cur_a[1..], &r_in[1..], None, false, all_wires));
                super::div_622::double_mod_odd_only_0clean_norot(b, &cc0, &cur_a[1..], &r_in[1..], None, true, all_wires);
            });
        }
        b.x(r_in[0]);
    };

    let add_2m_01 = |b: &mut Builder, cur_a: &[u16], is_sub: bool| {
        let cc0 = [g12, r_in[0]];
        if is_sub {
            b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &cc0, cur_a, r_in, false, m_sh, all_wires));
        } else {
            add_2pow_m_mod_r_odd_0clean(b, &cc0, cur_a, r_in, false, m_sh, all_wires);
        }
        b.x(r_in[0]);
        if is_sub {
            b.reverse(|b| add_2pow_m_mod_r_odd_0clean(b, &cc0, &cur_a[1..], &r_in[1..], false, m_sh, all_wires));
        } else {
            add_2pow_m_mod_r_odd_0clean(b, &cc0, &cur_a[1..], &r_in[1..], false, m_sh, all_wires);
        }
        b.x(r_in[0]);
    };

    let step_fwd = |b: &mut Builder, va: &mut VirtualAccBoundedT| {
        add_2m_01(b, &va.cur, false);
        for j in (0..l0).rev() {
            va.dbl(b, &en, r_in, all_wires);
            if matches!(j, 32 | 10 | 4 | 0) { add_unit_01(b, &va.cur, false); }
            else if j == 6 { add_unit_01(b, &va.cur, true); }
        }
    };
    let step_rev = |b: &mut Builder, va: &mut VirtualAccBoundedT| {
        for j in 0..l0 {
            if matches!(j, 0 | 4 | 10 | 32) { add_unit_01(b, &va.cur, false); }
            else if j == 6 { add_unit_01(b, &va.cur, true); }
            va.hlv(b, &en, r_in, all_wires);
        }
        add_2m_01(b, &va.cur, false);
    };

    // Exact 8-line bitwise-XOR `0 <-> v * 2^{m_sh}` transposition (`v * 2^{m_sh} < 2^{m_sh + 8} < r_odd`!):
    let inject_v_xor = |b: &mut Builder, cur_a: &[u16], v: usize, include_t1: bool| {
        let p_x = disjoint_pool(all_wires, &[&cur_a[m_sh..m_sh + 9], &[g12, r_in[0], d]]);
        let cc0 = [g12, r_in[0]];
        let cc0d = [g12, r_in[0], d];
        let xv0 = |b: &mut Builder, c_j: &[u16]| {
            for bit in 0..8usize {
                if (v >> bit) & 1 != 0 { b.mcx_dirty(c_j, cur_a[m_sh + bit], &p_x); }
            }
        };
        b.zero_test(&cc0, cur_a, d, p_z);
        xv0(b, &cc0d);
        b.zero_test(&cc0, cur_a, d, p_z);
        xv0(b, &cc0);
        b.zero_test(&cc0, cur_a, d, p_z);
        xv0(b, &cc0);
        xv0(b, &cc0d);
        b.zero_test(&cc0, cur_a, d, p_z);

        if include_t1 {
            b.x(r_in[0]);
            let xv1 = |b: &mut Builder, c_j: &[u16]| {
                for bit in 0..8usize {
                    if (v >> bit) & 1 != 0 { b.mcx_dirty(c_j, cur_a[1 + m_sh + bit], &p_x); }
                }
            };
            b.zero_test(&cc0, cur_a, d, p_z);
            xv1(b, &cc0d);
            b.zero_test(&cc0, cur_a, d, p_z);
            xv1(b, &cc0);
            b.zero_test(&cc0, cur_a, d, p_z);
            xv1(b, &cc0);
            xv1(b, &cc0d);
            b.zero_test(&cc0, cur_a, d, p_z);
            b.x(r_in[0]);
        }
    };

    let add_v_2m_01 = |b: &mut Builder, cur_a: &[u16], v: usize, is_sub: bool| {
        if v == 0 { return; }
        let msb = 31 - (v as u32).leading_zeros() as usize;
        let mut va_v = VirtualAccBoundedT::new(cur_a, 2);
        for _ in 0..=msb { va_v.hlv(b, &en, r_in, all_wires); }
        for bp in (0..=msb).rev() {
            va_v.dbl(b, &en, r_in, all_wires);
            if (v >> bp) & 1 != 0 { add_2m_01(b, &va_v.cur, is_sub); }
        }
        va_v.finish(b, &en, all_wires);
    };

    let mut va = VirtualAccBoundedT::new(acc, 2);

    // PASS A: EVEN u = 2, 4, ..., 254 (`t = 1` active for `k < 64`, `t = 0` active for all `k = 1..128`!)
    for k in 1..128usize {
        step_fwd(b, &mut va);
        step_rev(b, &mut va);
        inject_v_xor(b, &va.cur, 2 * k, k < 64);
    }

    // SHIFT A -> B: subtract `253 * 2^{-l0} * P` (`= 253 * 2^{m_sh} - 253 * C * 2^{-l0}`):
    {
        let coeff = 253usize;
        let n_b = 8usize;
        add_v_2m_01(b, &va.cur, coeff, true);
        for _ in 0..l0 { va.dbl(b, &en, r_in, all_wires); }
        let tot_c = 33 + n_b;
        for j in 0..tot_c {
            if j < n_b && ((coeff >> j) & 1 != 0) { add_unit_01(b, &va.cur, true); }
            if j >= 4 && j < 4 + n_b && ((coeff >> (j - 4)) & 1 != 0) { add_unit_01(b, &va.cur, true); }
            if j >= 6 && j < 6 + n_b && ((coeff >> (j - 6)) & 1 != 0) { add_unit_01(b, &va.cur, false); }
            if j >= 10 && j < 10 + n_b && ((coeff >> (j - 10)) & 1 != 0) { add_unit_01(b, &va.cur, true); }
            if j >= 32 && j < 32 + n_b && ((coeff >> (j - 32)) & 1 != 0) { add_unit_01(b, &va.cur, true); }
            if j < tot_c - 1 { va.hlv(b, &en, r_in, all_wires); }
        }
        for _ in 0..(tot_c - 1) { va.dbl(b, &en, r_in, all_wires); }
        for _ in 0..l0 { va.hlv(b, &en, r_in, all_wires); }
    }

    // PASS B: ODD u = 1, 3, ..., 255 (`t = 1` active for `k < 64`, `t = 0` active for all!)
    inject_v_xor(b, &va.cur, 1, true);
    for k in 1..128usize {
        step_fwd(b, &mut va);
        step_rev(b, &mut va);
        inject_v_xor(b, &va.cur, 2 * k + 1, k < 64);
    }

    // FINAL UNSCALE: `acc = 255 * 2^{-l0} * P + u_t * C * 2^{-l0}` -> `+(255 - u_t) * C`:
    add_v_2m_01(b, &va.cur, 255, true);
    negate_mod_0clean(b, &en, &va.cur, r_in, all_wires);
    for _ in 0..l0 { va.dbl(b, &en, r_in, all_wires); }
    va.finish(b, &en, all_wires);

    // Exact un-mul of `C` (`v < 256 => v * 977 < 2^{18}`):
    // (a) t == 0 (`acc[0..40]`):
    {
        let cc0 = [g12, r_in[0]];
        for &sh in &[9usize, 8, 7, 6, 4] {
            ctrl_asym_sub_0clean(b, &cc0, &acc[32..40], &acc[0..18], sh, None, all_wires);
        }
        let p_c = disjoint_pool(all_wires, &[&acc[0..40], &cc0]);
        for j in 0..8usize {
            b.mcx_dirty(&[g12, r_in[0], acc[j]], acc[32 + j], &p_c);
        }
        for j in 0..8usize {
            b.mcx_dirty(&cc0, acc[j], &p_c);
        }
    }
    // (b) t == 1 (`acc[1..41]` + restore `acc[0] = 1`!):
    {
        b.x(r_in[0]);
        let cc1 = [g12, r_in[0]];
        for &sh in &[9usize, 8, 7, 6, 4] {
            ctrl_asym_sub_0clean(b, &cc1, &acc[33..41], &acc[1..19], sh, None, all_wires);
        }
        let p_c = disjoint_pool(all_wires, &[&acc[0..41], &cc1]);
        for j in 0..8usize {
            b.mcx_dirty(&[g12, r_in[0], acc[1 + j]], acc[33 + j], &p_c);
        }
        for j in 0..8usize {
            b.mcx_dirty(&cc1, acc[1 + j], &p_c);
        }
        b.mcx_dirty(&cc1, acc[0], &p_c);
        b.x(r_in[0]);
    }
}

#[cfg(test)]
mod tests_619_core {
    use super::*;
    use crate::point_add::row_to_op;
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::{U256, U512};
    use sha3::{
        digest::{ExtendableOutput, Update},
        Shake256,
    };

    fn p_secp() -> U256 {
        U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap()
    }

    #[test]
    fn test_mul_619_core_primitives() {
        let p = p_secp();
        let all_wires: Vec<u16> = (0..619u16).collect();
        let mut rng_s = 0xD1B54A32D192ED03u64;
        let mut nxt = || -> u64 {
            rng_s ^= rng_s << 13;
            rng_s ^= rng_s >> 7;
            rng_s ^= rng_s << 17;
            rng_s
        };
        let inv2_mod = |x: U256, r: U256| -> U256 {
            if !x.bit(0) { x >> 1usize } else {
                let s = U512::from(x) + U512::from(r);
                U256::from_limbs((s >> 1usize).into_limbs()[0..4].try_into().unwrap())
            }
        };
        let pow2neg256_p_u = |u: U256, r: U256| -> U256 {
            let prod = u.widening_mul(p);
            let mut x = U256::from_limbs((prod % U512::from(r)).into_limbs()[0..4].try_into().unwrap());
            for _ in 0..256 { x = inv2_mod(x, r); }
            x
        };

        // 1. Test `add_2pow_m_mod_r_odd_0clean` (both `use_const_lsb1 = false` and `true`, various `m_cut`!):
        for &(w, m_cut, const_lsb1) in &[(128usize, 125usize, true), (125, 62, false), (125, 62, true), (124, 121, true)] {
            let en = 0u16;
            let cur: Vec<u16> = (1..1 + w as u16).collect();
            let r_w: Vec<u16> = (140..140 + w as u16).collect();
            let r_t = if const_lsb1 { &r_w[1..w] } else { &r_w[0..w] };
            let mut b = Builder::new();
            b.opt627 = true;
            add_2pow_m_mod_r_odd_0clean(&mut b, &[en], &cur, r_t, const_lsb1, m_cut, &all_wires);
            let mut hs = Shake256::default();
            hs.update(b"test-add2m");
            let mut xof = hs.finalize_xof();
            let mut sim = Simulator::new(619, 65536, &mut xof);
            for q in 300..619usize { sim.qubits[q] = nxt(); }
            let init_dirty: Vec<u64> = sim.qubits[300..619].to_vec();
            let mut exp_cur = [U256::ZERO; 64];
            let pow2m = U256::from(1u64) << m_cut;
            for lane in 0..64usize {
                let on = lane < 52;
                if on { sim.qubits[en as usize] |= 1u64 << lane; }
                let mut rv = (U256::from(1u64) << (m_cut + (lane % (w - m_cut)))) | U256::from(1u64);
                for i in 1..(m_cut + (lane % (w - m_cut))) { if (nxt() & 1) != 0 { rv.set_bit(i, true); } }
                if lane == 0 { rv = pow2m + U256::from(1u64); }
                if lane == 1 { rv = (U256::from(1u64) << w) - U256::from(1u64); }
                for i in 0..w { if rv.bit(i) { sim.qubits[r_w[i] as usize] |= 1u64 << lane; } }
                let mut xv = U256::ZERO;
                for i in 0..w { if (nxt() & 1) != 0 { xv.set_bit(i, true); } }
                xv %= rv;
                if lane == 2 { xv = U256::ZERO; }
                if lane == 3 { xv = rv - U256::from(1u64); }
                if lane == 4 { xv = rv - pow2m; }
                if lane == 5 { xv = rv - pow2m - U256::from(1u64); }
                for i in 0..w { if xv.bit(i) { sim.qubits[cur[i] as usize] |= 1u64 << lane; } }
                exp_cur[lane] = if on {
                    let s = U512::from(xv) + U512::from(pow2m);
                    let r5 = U512::from(rv);
                    let res = if s >= r5 { s - r5 } else { s };
                    U256::from_limbs(res.into_limbs()[0..4].try_into().unwrap())
                } else { xv };
            }
            let mut st = SimExecState::new();
            let ops: Vec<_> = b.rows.iter().map(|&r| row_to_op(r)).collect();
            sim.apply_chunk(&mut st, ops.iter());
            let mut bad = 0usize;
            for lane in 0..64usize {
                let mut got = U256::ZERO;
                for i in 0..w { if (sim.qubits[cur[i] as usize] >> lane) & 1 != 0 { got.set_bit(i, true); } }
                if got != exp_cur[lane] { bad += 1; }
            }
            let dbad = (0..319).filter(|&i| sim.qubits[300 + i] != init_dirty[i]).count();
            eprintln!("[M] add_2pow_m w={w} m={m_cut} lsb1={const_lsb1}: ops={} bad={bad}/64 dirty={dbad} ph={}", b.rows.len(), sim.phase.count_ones());
            assert_eq!((bad, dbad, sim.phase.count_ones()), (0, 0, 0));
        }

        // 2. Test `solve_single_t_odd_halfpp_gen` (with `fast_echo_inv_halfpp`) on ALL modes & `e_bits = 0, 1, 2, 5, 6`!
        let cases = [
            (131usize, HalfPpOddMode::Top1, 8usize, 3usize),           // B1 t=0 (e_bits=5)
            (130usize, HalfPpOddMode::Sh1, 8usize, 2usize),            // B2+B3a t=0 (e_bits=6)
            (128usize, HalfPpOddMode::ConstM(125), 8usize, 3usize),    // B4a..B6a t=0 (e_bits=5)
            (125usize, HalfPpOddMode::ConstM(62), 8usize, 6usize),     // G4 t=0 (e_bits=2)
            (124usize, HalfPpOddMode::ConstM(61), 7usize, 6usize),     // G4 t=1 (e_bits=1)
        ];
        for &(w, mode, n_unk, n_rec) in &cases {
            let en = 0u16;
            let acc: Vec<u16> = (1..1 + w as u16).collect();
            let r_w: Vec<u16> = (140..140 + w as u16).collect();
            let z_rec: Vec<u16> = (280..280 + n_rec as u16).collect();
            let r_t = match mode {
                HalfPpOddMode::Top1 => &r_w[1..w - 1],
                _ => &r_w[1..w],
            };
            let mut b = Builder::new();
            b.opt627 = true;
            solve_single_t_odd_halfpp_gen(&mut b, &[en], &acc, r_t, mode, n_unk, &z_rec, &all_wires);
            let mut hs = Shake256::default();
            hs.update(b"test-halfpp-gen");
            let mut xof = hs.finalize_xof();
            let mut sim = Simulator::new(619, 65536, &mut xof);
            for q in 300..619usize { sim.qubits[q] = nxt(); }
            let init_dirty: Vec<u64> = sim.qubits[300..619].to_vec();
            let mut exp_acc = [U256::ZERO; 64];
            for lane in 0..64usize {
                let on = lane < 56;
                if on { sim.qubits[en as usize] |= 1u64 << lane; }
                let msb_pos = match mode {
                    HalfPpOddMode::Top1 => w - 1,
                    HalfPpOddMode::Sh1 => if lane % 2 == 0 { w - 1 } else { w - 2 },
                    HalfPpOddMode::ConstM(mc) => mc + (lane % (w - mc)),
                };
                let mut rv = (U256::from(1u64) << msb_pos) | U256::from(1u64);
                for i in 1..msb_pos { if (nxt() & 1) != 0 { rv.set_bit(i, true); } }
                for i in 0..w { if rv.bit(i) { sim.qubits[r_w[i] as usize] |= 1u64 << lane; } }
                if !on {
                    let mut xv = U256::ZERO;
                    for i in 0..w { if (nxt() & 1) != 0 { xv.set_bit(i, true); sim.qubits[acc[i] as usize] |= 1u64 << lane; } }
                    exp_acc[lane] = xv;
                } else {
                    // Explicitly cover u = 0, 1, 2, 3, 2^e-2, 2^e-1, 2^e, 2^{n_unk}-1 + random!
                    let mask = (1u64 << n_unk) - 1;
                    let e_b = n_unk - n_rec;
                    let u = match lane {
                        0 => 0,
                        1 => 1,
                        2 => 2,
                        3 => 3,
                        4 => (1u64 << e_b) - 1,
                        5 => 1u64 << e_b,
                        6 => (1u64 << e_b) + 1,
                        7 => mask - 1,
                        8 => mask,
                        _ => nxt() & mask,
                    };
                    let mut a = pow2neg256_p_u(U256::from(u), rv);
                    if !a.is_zero() { a = rv - a; }
                    for i in 0..w { if a.bit(i) { sim.qubits[acc[i] as usize] |= 1u64 << lane; } }
                    exp_acc[lane] = U256::from(u);
                }
            }
            let mut st = SimExecState::new();
            let mut buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                buf.clear();
                for &r in chunk { buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, buf.iter());
            }
            let mut bad = 0usize;
            for lane in 0..64usize {
                let mut got = U256::ZERO;
                for i in 0..w { if (sim.qubits[acc[i] as usize] >> lane) & 1 != 0 { got.set_bit(i, true); } }
                let z_nz = z_rec.iter().any(|&q| (sim.qubits[q as usize] >> lane) & 1 != 0);
                if got != exp_acc[lane] || z_nz {
                    bad += 1;
                    if bad <= 6 {
                        eprintln!("  BAD lane={lane} exp={:#x} got={:#x} z_nz={z_nz}", exp_acc[lane], got);
                    }
                }
            }
            let dbad = (0..319).filter(|&i| sim.qubits[300 + i] != init_dirty[i]).count();
            eprintln!("[M] solve_halfpp_gen w={w} n_unk={n_unk} n_rec={n_rec} e={}: ops={} bad={bad}/64 dirty={dbad} ph={}", n_unk - n_rec, b.rows.len(), sim.phase.count_ones());
            assert_eq!((bad, dbad, sim.phase.count_ones()), (0, 0, 0));
        }

        // 3. Test `run_shared_pingpong_halfpp_gen` (`k_bits = 5, m_cut = 54` for `r' >= 2^{58}` AND `k_bits = 8, m_cut = 55` for `r' >= 2^{62}`!):
        for &(w, k_bits, m_min) in &[(122usize, 5usize, 58usize), (125usize, 8usize, 62usize)] {
            let m_cut = m_min - (k_bits - 1);
            let en = 0u16;
            let acc: Vec<u16> = (1..1 + w as u16).collect();
            let r_w: Vec<u16> = (140..140 + w as u16).collect();
            let z_dst: Vec<u16> = (280..280 + k_bits as u16).collect();
            let mut b = Builder::new();
            b.opt627 = true;
            run_shared_pingpong_halfpp_gen(&mut b, &[en], &acc, &r_w, false, k_bits, m_cut, &z_dst, &all_wires);
            let mut hs = Shake256::default();
            hs.update(b"test-shared-halfpp");
            let mut xof = hs.finalize_xof();
            let mut sim = Simulator::new(619, 65536, &mut xof);
            for q in 300..619usize { sim.qubits[q] = nxt(); }
            let init_dirty: Vec<u64> = sim.qubits[300..619].to_vec();
            let mut exp_z = [0u64; 64];
            for lane in 0..64usize {
                let on = lane < 56;
                if on { sim.qubits[en as usize] |= 1u64 << lane; }
                let t = lane % (k_bits + 1);
                let msb_pos = m_min + (lane % (w - m_min));
                let mut rv = (U256::from(1u64) << msb_pos) | (U256::from(1u64) << t);
                for i in (t + 1)..msb_pos { if (nxt() & 1) != 0 { rv.set_bit(i, true); } }
                for i in 0..w { if rv.bit(i) { sim.qubits[r_w[i] as usize] |= 1u64 << lane; } }
                if on && t < k_bits {
                    let n_u = k_bits - t;
                    let u_t = nxt() & ((1u64 << n_u) - 1);
                    let r_odd = rv >> t;
                    let mut a = pow2neg256_p_u(U256::from(u_t), r_odd);
                    if !a.is_zero() { a = r_odd - a; }
                    let a_sh = a << t;
                    for i in 0..w { if a_sh.bit(i) { sim.qubits[acc[i] as usize] |= 1u64 << lane; } }
                    exp_z[lane] = u_t << t;
                }
            }
            let mut st = SimExecState::new();
            let mut buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                buf.clear();
                for &r in chunk { buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, buf.iter());
            }
            let mut bad = 0usize;
            for lane in 0..64usize {
                let a_nz = acc.iter().any(|&q| (sim.qubits[q as usize] >> lane) & 1 != 0);
                let mut gz = 0u64;
                for i in 0..k_bits { if (sim.qubits[z_dst[i] as usize] >> lane) & 1 != 0 { gz |= 1u64 << i; } }
                if a_nz || gz != exp_z[lane] { bad += 1; }
            }
            let dbad = (0..319).filter(|&i| sim.qubits[300 + i] != init_dirty[i]).count();
            eprintln!("[M] shared_halfpp_gen w={w} k={k_bits} m={m_cut}: ops={} bad={bad}/64 dirty={dbad} ph={}", b.rows.len(), sim.phase.count_ones());
            assert_eq!((bad, dbad, sim.phase.count_ones()), (0, 0, 0));
        }

        // 4. Test `solve_small_cached_pr` (`w_sm = 62, k_bits = 8` for `256 <= r' < 2^{62}`)!
        {
            let w_sm = 62usize;
            let k_bits = 8usize;
            let en = 0u16;
            let acc_sm: Vec<u16> = (1..1 + w_sm as u16).collect();
            let r_sm: Vec<u16> = (70..70 + w_sm as u16).collect();
            let p_r: Vec<u16> = (140..140 + w_sm as u16).collect();
            let z_dst: Vec<u16> = (210..210 + k_bits as u16).collect();
            let c_ov = 220u16;
            let mut b = Builder::new();
            b.opt627 = true;
            solve_small_cached_pr(&mut b, &[en], &acc_sm, &r_sm, &p_r, &z_dst, c_ov, k_bits, &all_wires);
            let mut hs = Shake256::default();
            hs.update(b"test-cached-pr");
            let mut xof = hs.finalize_xof();
            let mut sim = Simulator::new(619, 65536, &mut xof);
            for q in 300..619usize { sim.qubits[q] = nxt(); }
            let init_dirty: Vec<u64> = sim.qubits[300..619].to_vec();
            let mut exp_z = [0u64; 64];
            for lane in 0..64usize {
                let on = lane < 56;
                if on { sim.qubits[en as usize] |= 1u64 << lane; }
                let t = lane % 9;
                let msb_pos = 8 + (lane % (w_sm - 8));
                let mut rv = (U256::from(1u64) << msb_pos) | (U256::from(1u64) << t.min(msb_pos));
                for i in (t + 1)..msb_pos { if (nxt() & 1) != 0 { rv.set_bit(i, true); } }
                if lane == 0 { rv = U256::from(256u64 + 1u64); }
                if lane == 1 { rv = U256::from(256u64 + 2u64); }
                if lane == 2 { rv = U256::from(384u64); } // 128 * 3 (t=7!)
                if lane == 3 { rv = (U256::from(1u64) << 62) - U256::from(1u64); }
                let real_t = rv.as_limbs()[0].trailing_zeros() as usize;
                for i in 0..w_sm { if rv.bit(i) { sim.qubits[r_sm[i] as usize] |= 1u64 << lane; } }
                if on && real_t < k_bits {
                    let n_u = k_bits - real_t;
                    let u_t = nxt() & ((1u64 << n_u) - 1);
                    let r_odd = rv >> real_t;
                    let mut a = pow2neg256_p_u(U256::from(u_t), r_odd);
                    if !a.is_zero() { a = r_odd - a; }
                    let a_sh = a << real_t;
                    for i in 0..w_sm { if a_sh.bit(i) { sim.qubits[acc_sm[i] as usize] |= 1u64 << lane; } }
                    exp_z[lane] = u_t << real_t;
                }
            }
            let mut st = SimExecState::new();
            let mut buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                buf.clear();
                for &r in chunk { buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, buf.iter());
            }
            let mut bad = 0usize;
            for lane in 0..64usize {
                let a_nz = acc_sm.iter().any(|&q| (sim.qubits[q as usize] >> lane) & 1 != 0);
                let p_nz = p_r.iter().any(|&q| (sim.qubits[q as usize] >> lane) & 1 != 0);
                let c_nz = (sim.qubits[c_ov as usize] >> lane) & 1 != 0;
                let mut gz = 0u64;
                for i in 0..k_bits { if (sim.qubits[z_dst[i] as usize] >> lane) & 1 != 0 { gz |= 1u64 << i; } }
                if a_nz || p_nz || c_nz || gz != exp_z[lane] {
                    bad += 1;
                    if bad <= 6 {
                        eprintln!("  PR_BAD lane={lane} a_nz={a_nz} p_nz={p_nz} c_nz={c_nz} exp={:#x} got={:#x}", exp_z[lane], gz);
                    }
                }
            }
            let dbad = (0..319).filter(|&i| sim.qubits[300 + i] != init_dirty[i]).count();
            eprintln!("[M] solve_small_cached_pr w={w_sm} k={k_bits}: ops={} bad={bad}/64 dirty={dbad} ph={}", b.rows.len(), sim.phase.count_ones());
            assert_eq!((bad, dbad, sim.phase.count_ones()), (0, 0, 0));
        }
    }

    #[test]
    fn test_mul_619_core_new_prims() {
        let p = p_secp();
        let all_wires: Vec<u16> = (0..619u16).collect();
        let mut rng_s = 0xA1B2C3D4E5F60718u64;
        let mut nxt = || -> u64 {
            rng_s ^= rng_s << 13;
            rng_s ^= rng_s >> 7;
            rng_s ^= rng_s << 17;
            rng_s
        };
        let inv2_mod = |x: U256, r: U256| -> U256 {
            if !x.bit(0) { x >> 1usize } else {
                let s = U512::from(x) + U512::from(r);
                U256::from_limbs((s >> 1usize).into_limbs()[0..4].try_into().unwrap())
            }
        };
        let pow2neg256_p_u = |u: U256, r: U256| -> U256 {
            let prod = u.widening_mul(p);
            let mut x = U256::from_limbs((prod % U512::from(r)).into_limbs()[0..4].try_into().unwrap());
            for _ in 0..256 { x = inv2_mod(x, r); }
            x
        };

        // A. Test `horner_consume_k_lsb_top1_odd` for k = 2, 3, 4, 5!
        for &(w, k) in &[(128usize, 2usize), (129, 3), (130, 4), (131, 5)] {
            let en = 0u16;
            let rem: Vec<u16> = (1..1 + w as u16).collect();
            let u_hi: Vec<u16> = (140..140 + (w - 1 - k) as u16).collect();
            let r_mid: Vec<u16> = (280..280 + (w - 2) as u16).collect();
            let mut b = Builder::new();
            b.opt627 = true;
            horner_consume_k_lsb_top1_odd(&mut b, &[en], &rem, &u_hi, &r_mid, k, &all_wires);
            let mut hs = Shake256::default();
            hs.update(b"test-consume-k");
            let mut xof = hs.finalize_xof();
            let mut sim = Simulator::new(619, 65536, &mut xof);
            for q in 420..619usize { sim.qubits[q] = nxt(); }
            let init_dirty: Vec<u64> = sim.qubits[420..619].to_vec();
            let mut exp_rem = [U256::ZERO; 64];
            for lane in 0..64usize {
                let on = lane < 56;
                if on { sim.qubits[en as usize] |= 1u64 << lane; }
                let mut rv = (U256::from(1u64) << (w - 1)) | U256::from(1u64);
                for i in 0..(w - 2) {
                    if (nxt() & 1) != 0 {
                        rv.set_bit(1 + i, true);
                        sim.qubits[r_mid[i] as usize] |= 1u64 << lane;
                    }
                }
                let mut u_pos = U256::ZERO;
                for i in 0..(w - 1) { if (nxt() & 1) != 0 { u_pos.set_bit(i, true); } }
                if lane == 0 { u_pos = U256::ZERO; }
                if lane == 1 { u_pos = U256::from(1u64); }
                if lane == 2 { u_pos = U256::from((1u64 << k) - 1); }
                if lane == 3 { u_pos = (U256::from(1u64) << (w - 1)) - U256::from(1u64); }
                for j in 0..k { if u_pos.bit(j) { sim.qubits[rem[w - k + j] as usize] |= 1u64 << lane; } }
                for j in 0..(w - 1 - k) { if u_pos.bit(k + j) { sim.qubits[u_hi[j] as usize] |= 1u64 << lane; } }
                exp_rem[lane] = if on {
                    let prod = u_pos.widening_mul(p);
                    let m = U256::from_limbs((prod % U512::from(rv)).into_limbs()[0..4].try_into().unwrap());
                    if m.is_zero() { U256::ZERO } else { rv - m }
                } else {
                    (u_pos & ((U256::from(1u64) << k) - U256::from(1u64))) << (w - k)
                };
            }
            let mut st = SimExecState::new();
            let mut buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                buf.clear();
                for &r in chunk { buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, buf.iter());
            }
            let mut bad = 0usize;
            for lane in 0..64usize {
                let mut got = U256::ZERO;
                for i in 0..w { if (sim.qubits[rem[i] as usize] >> lane) & 1 != 0 { got.set_bit(i, true); } }
                if got != exp_rem[lane] {
                    bad += 1;
                    if bad <= 4 { eprintln!("  CK_BAD k={k} lane={lane} exp={:#x} got={:#x}", exp_rem[lane], got); }
                }
            }
            let dbad = (0..199).filter(|&i| sim.qubits[420 + i] != init_dirty[i]).count();
            eprintln!("[M] horner_consume_k_lsb_top1_odd w={w} k={k}: ops={} bad={bad}/64 dirty={dbad} ph={}", b.rows.len(), sim.phase.count_ones());
            assert_eq!((bad, dbad, sim.phase.count_ones()), (0, 0, 0));
        }

        // B. Test `shared_fast_echo_inv_halfpp_t01` (`w = 131, m_sh = 120`, covering B1 & B2, t = 0 & t = 1, all corner u!)
        {
            let w = 131usize;
            let m_sh = 120usize;
            let g12 = 0u16;
            let acc: Vec<u16> = (1..1 + w as u16).collect();
            let r_w: Vec<u16> = (140..140 + w as u16).collect();
            let mut b = Builder::new();
            b.opt627 = true;
            shared_fast_echo_inv_halfpp_t01(&mut b, g12, &acc, &r_w, m_sh, &all_wires);
            let mut hs = Shake256::default();
            hs.update(b"test-shared-echo-t01");
            let mut xof = hs.finalize_xof();
            let mut sim = Simulator::new(619, 65536, &mut xof);
            for q in 300..619usize { sim.qubits[q] = nxt(); }
            let init_dirty: Vec<u64> = sim.qubits[300..619].to_vec();
            let mut exp_acc = [U256::ZERO; 64];
            for lane in 0..64usize {
                let on = lane < 56;
                if on { sim.qubits[g12 as usize] |= 1u64 << lane; }
                let is_b1 = (lane & 1) == 0;
                let t = if lane < 28 { 0usize } else { 1usize };
                let msb_pos = if is_b1 { 130usize } else { 129usize };
                let mut rv = (U256::from(1u64) << msb_pos) | (U256::from(1u64) << t);
                for i in (t + 1)..msb_pos { if (nxt() & 1) != 0 { rv.set_bit(i, true); } }
                for i in 0..w { if rv.bit(i) { sim.qubits[r_w[i] as usize] |= 1u64 << lane; } }
                if !on {
                    let mut xv = U256::ZERO;
                    for i in 0..w { if (nxt() & 1) != 0 { xv.set_bit(i, true); sim.qubits[acc[i] as usize] |= 1u64 << lane; } }
                    exp_acc[lane] = xv;
                } else if t == 0 {
                    let u = match lane {
                        0 => 0, 1 => 1, 2 => 2, 3 => 3, 4 => 126, 5 => 127, 6 => 128, 7 => 129, 8 => 254, 9 => 255,
                        _ => nxt() & 255,
                    };
                    let mut a = pow2neg256_p_u(U256::from(u), rv);
                    if !a.is_zero() { a = rv - a; }
                    for i in 0..w { if a.bit(i) { sim.qubits[acc[i] as usize] |= 1u64 << lane; } }
                    exp_acc[lane] = U256::from(u);
                } else {
                    let u1 = match lane {
                        28 => 0, 29 => 1, 30 => 2, 31 => 3, 32 => 63, 33 => 64, 34 => 126, 35 => 127,
                        _ => nxt() & 127,
                    };
                    let r_odd = rv >> 1usize;
                    let mut a = pow2neg256_p_u(U256::from(u1), r_odd);
                    if !a.is_zero() { a = r_odd - a; }
                    let a_sh = a << 1usize;
                    for i in 0..w { if a_sh.bit(i) { sim.qubits[acc[i] as usize] |= 1u64 << lane; } }
                    exp_acc[lane] = U256::from((u1 << 1) | 1);
                }
            }
            let mut st = SimExecState::new();
            let mut buf = Vec::with_capacity(65536);
            for chunk in b.rows.chunks(65536) {
                buf.clear();
                for &r in chunk { buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, buf.iter());
            }
            let mut bad = 0usize;
            for lane in 0..64usize {
                let mut got = U256::ZERO;
                for i in 0..w { if (sim.qubits[acc[i] as usize] >> lane) & 1 != 0 { got.set_bit(i, true); } }
                if got != exp_acc[lane] {
                    bad += 1;
                    if bad <= 6 { eprintln!("  T01_BAD lane={lane} exp={:#x} got={:#x}", exp_acc[lane], got); }
                }
            }
            let dbad = (0..319).filter(|&i| sim.qubits[300 + i] != init_dirty[i]).count();
            eprintln!("[M] shared_fast_echo_inv_halfpp_t01 w={w} m={m_sh}: ops={} bad={bad}/64 dirty={dbad} ph={}", b.rows.len(), sim.phase.count_ones());
            assert_eq!((bad, dbad, sim.phase.count_ones()), (0, 0, 0));
        }
    }
}
