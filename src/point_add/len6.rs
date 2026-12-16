//! Standalone `I-4` `6+6` length-register primitives (`LA_delta[6] + diff[6]`) for independent
//! cross-checking against `046cfc2d`'s `9+9` (`LA[9] + LB[9]`).
//!
//! Built cleanly on allowed BitWonka 29c85603 (`046cfc2df99e59b98adbb042ffdf2f631e6a56ea`)
//! matching `notes/runs/20261209-t1a5-790/INTERFACES.md`.

use super::arith::{and_dirty, dec, inc, inc_dirty};
use super::bezout_trunc::{add_mod, ctrl_add_mod};
use super::builder::B;
use super::greedyfrog::{and_into, zero_into};
use crate::circuit::QubitId;

/// Exact 6-bit DONE test: `out ^= [la_delta == (-env) mod 64]`.
/// Only emitted when `env <= 31` (`s >= first_z0_slot`); classically `0` (`0 T`) earlier!
/// Cost: `5 T` with `4` clean ancillas (`<= 790 Q` at slot boundary), or `16 T` with `dirty`.
pub fn z0_test_6(b: &mut B, la_delta: &[QubitId], env: u16, out: QubitId, dirty: &[QubitId], clean_ok: bool) {
    assert_eq!(la_delta.len(), 6);
    if env > 31 {
        return; // Classically 0 on all active shots in [-32, +31]!
    }
    let target = ((64 - (env % 64)) % 64) as usize;
    let lits: Vec<(QubitId, bool)> = (0..6).map(|i| (la_delta[i], ((target >> i) & 1) == 0)).collect();
    if clean_ok {
        and_into(b, &lits, out);
    } else {
        and_dirty(b, &lits, out, dirty);
    }
}

/// Optimized `t[0..6] += s[0..3]` (or `-=` when `sub == true`) mod 64 using ONLY `2` clean ancillas (`c0, a0`)!
/// Exact cost = **`7 T`** (`2 Q` ancillas), vs `18 T` (`7 Q`) for `046cfc2d`'s 9-bit `sub_small`,
/// and vs `12 T` (`4 Q`) for naive zero-padded 6-bit Cuccaro!
pub fn add_sub_6_by_3(b: &mut B, t: &[QubitId], s: &[QubitId], sub: bool, c0: QubitId, a0: QubitId) {
    assert_eq!(t.len(), 6);
    assert_eq!(s.len(), 3);
    if sub {
        for &q in t {
            b.x(q);
        }
    }
    // Bits 0..3: bit 0 Gidney and_c into c0 (1 T up, 0 T down), bits 1..2 Cuccaro MAJ leaving c3 on s[2]!
    b.and_c(t[0], s[0], c0);
    // i = 1
    b.cx(s[1], t[1]);
    b.cx(s[1], c0);
    b.ccx(c0, t[1], s[1]);
    // i = 2
    b.cx(s[2], t[2]);
    b.cx(s[2], s[1]);
    b.ccx(s[1], t[2], s[2]);
    // Bits 3..6: controlled 3-bit increment by c3 = s[2] using 1 clean ancilla a0 (2 T)!
    b.and_c(s[2], t[3], a0);
    b.ccx(a0, t[4], t[5]);
    b.cx(a0, t[4]);
    b.and_u(s[2], t[3], a0);
    b.cx(s[2], t[3]);
    // Down pass on bits 2..0 (Cuccaro UMA + Gidney AndU)
    b.ccx(s[1], t[2], s[2]);
    b.cx(s[2], s[1]);
    b.cx(s[1], t[2]);
    b.ccx(c0, t[1], s[1]);
    b.cx(s[1], c0);
    b.cx(c0, t[1]);
    b.and_u(t[0], s[0], c0);
    b.cx(s[0], t[0]);
    if sub {
        for &q in t {
            b.x(q);
        }
    }
}

/// Unconditional `la_delta += d_env` (or `-= d_env` when `sub == true`) for compile-time `d_env ∈ {0, 1, 2}`:
/// - `d_env == 0`: **`0 T`**, `0` ancillas
/// - `d_env == 1`: **`4 T`**, `3` clean ancillas (6-bit +1)
/// - `d_env == 2`: **`3 T`**, `2` clean ancillas (5-bit +1 on `la_delta[1..6]`)
pub fn shift_env_6(b: &mut B, la_delta: &[QubitId], d_env: u16, sub: bool) {
    assert_eq!(la_delta.len(), 6);
    assert!(d_env <= 2);
    if d_env == 0 {
        return;
    }
    let slice = if d_env == 1 { &la_delta[0..6] } else { &la_delta[1..6] };
    if sub {
        for &q in slice {
            b.x(q);
        }
    }
    let w = slice.len(); // 6 or 5
    let anc = b.alloc_n(w - 3); // 3 for w=6, 2 for w=5
    b.and_c(slice[0], slice[1], anc[0]);
    for i in 1..anc.len() {
        b.and_c(anc[i - 1], slice[i + 1], anc[i]);
    }
    b.ccx(anc[anc.len() - 1], slice[w - 2], slice[w - 1]);
    for i in (1..anc.len()).rev() {
        b.cx(anc[i], slice[i + 2]);
        b.and_u(anc[i - 1], slice[i + 1], anc[i]);
    }
    b.cx(anc[0], slice[2]);
    b.and_u(slice[0], slice[1], anc[0]);
    b.cx(slice[0], slice[1]);
    b.x(slice[0]);
    b.free_n(&anc);
    if sub {
        for &q in slice {
            b.x(q);
        }
    }
}

/// 1-ancilla `t[0..6] += s[0..3]` (or `-=` when `sub == true`) mod 64 using ONLY `1` clean ancilla `c0` + `dirty`!
/// Exact cost = `10 T` (`1 Q` ancilla -> `786 + 1 = 787 Q` exact at `cap = 787`!).
pub fn add_sub_6_by_3_1anc(
    b: &mut B,
    t: &[QubitId],
    s: &[QubitId],
    sub: bool,
    c0: QubitId,
    dirty: &[QubitId],
) {
    assert_eq!(t.len(), 6);
    assert_eq!(s.len(), 3);
    if sub {
        for &q in t {
            b.x(q);
        }
    }
    b.and_c(t[0], s[0], c0);
    b.cx(s[1], t[1]);
    b.cx(s[1], c0);
    b.ccx(c0, t[1], s[1]);
    b.cx(s[2], t[2]);
    b.cx(s[2], s[1]);
    b.ccx(s[1], t[2], s[2]);
    // Bits 3..6: controlled 3-bit increment by c3 = s[2] using 0 clean ancillas (5 T)!
    and_dirty(b, &[(s[2], false), (t[3], false), (t[4], false)], t[5], dirty);
    b.ccx(s[2], t[3], t[4]);
    b.cx(s[2], t[3]);
    // Down pass on bits 2..0
    b.ccx(s[1], t[2], s[2]);
    b.cx(s[2], s[1]);
    b.cx(s[1], t[2]);
    b.ccx(c0, t[1], s[1]);
    b.cx(s[1], c0);
    b.cx(c0, t[1]);
    b.and_u(t[0], s[0], c0);
    b.cx(s[0], t[0]);
    if sub {
        for &q in t {
            b.x(q);
        }
    }
}

/// Cap-aware controlled 6-bit increment (`sub == false`) / decrement (`sub == true`):
/// - `clean_anc >= 4`: `5 T` (`4`-ancilla Gidney chain — saves `-23 T` vs `inc_dirty` at `cap = 788`!)
/// - `clean_anc == 3`: `9 T` (`3`-ancilla prefix + 3-bit dirty tail)
/// - `clean_anc < 3`: `inc_dirty` (`0` clean ancillas)
pub fn inc_dec_6_capped(
    b: &mut B,
    ctrl: QubitId,
    bits: &[QubitId],
    sub: bool,
    clean_anc: usize,
    dirty: &[QubitId],
) {
    assert_eq!(bits.len(), 6);
    if clean_anc >= 5 {
        let anc = b.alloc_n(5);
        if sub {
            dec(b, ctrl, bits, &anc);
        } else {
            inc(b, ctrl, bits, &anc);
        }
        b.free_n(&anc);
    } else if clean_anc == 4 {
        let anc = b.alloc_n(4);
        if sub {
            for &q in &bits[..5] {
                b.x(q);
            }
        }
        b.and_c(ctrl, bits[0], anc[0]);
        b.and_c(anc[0], bits[1], anc[1]);
        b.and_c(anc[1], bits[2], anc[2]);
        b.and_c(anc[2], bits[3], anc[3]);
        b.ccx(anc[3], bits[4], bits[5]);
        b.cx(anc[3], bits[4]);
        b.and_u(anc[2], bits[3], anc[3]);
        b.cx(anc[2], bits[3]);
        b.and_u(anc[1], bits[2], anc[2]);
        b.cx(anc[1], bits[2]);
        b.and_u(anc[0], bits[1], anc[1]);
        b.cx(anc[0], bits[1]);
        b.and_u(ctrl, bits[0], anc[0]);
        b.cx(ctrl, bits[0]);
        if sub {
            for &q in &bits[..5] {
                b.x(q);
            }
        }
        b.free_n(&anc);
    } else if clean_anc == 3 {
        let anc = b.alloc_n(3);
        if sub {
            for &q in &bits[..5] {
                b.x(q);
            }
        }
        b.and_c(ctrl, bits[0], anc[0]);
        b.and_c(anc[0], bits[1], anc[1]);
        b.and_c(anc[1], bits[2], anc[2]);
        and_dirty(b, &[(anc[2], false), (bits[3], false), (bits[4], false)], bits[5], dirty);
        b.ccx(anc[2], bits[3], bits[4]);
        b.cx(anc[2], bits[3]);
        b.and_u(anc[1], bits[2], anc[2]);
        b.cx(anc[1], bits[2]);
        b.and_u(anc[0], bits[1], anc[1]);
        b.cx(anc[0], bits[1]);
        b.and_u(ctrl, bits[0], anc[0]);
        b.cx(ctrl, bits[0]);
        if sub {
            for &q in &bits[..5] {
                b.x(q);
            }
        }
        b.free_n(&anc);
    } else {
        if sub {
            for &q in bits {
                b.x(q);
            }
        }
        inc_dirty(b, ctrl, bits, dirty);
        if sub {
            for &q in bits {
                b.x(q);
            }
        }
    }
}

/// `f.drot` length update: `la_delta -= d; diff -= d` (controlled on 1-bit `d`).
/// Cost: `10 T` with `>= 4` clean ancillas, `18 T` with `3`, or `56 T` with `< 3` (`dirty`).
pub fn drot_update_6(
    b: &mut B,
    d: QubitId,
    la_delta: &[QubitId],
    diff: &[QubitId],
    inverse: bool,
    clean_anc: usize,
    dirty: &[QubitId],
) {
    inc_dec_6_capped(b, d, la_delta, !inverse, clean_anc, dirty);
    inc_dec_6_capped(b, d, diff, !inverse, clean_anc, dirty);
}

/// Cap-aware `renorm_update_6`: uses `2` ancillas (`14 T`) if `cap - b.live >= 2`,
/// or `1` ancilla (`20 T`) if `cap - b.live == 1` (`cap = 787`!).
pub fn renorm_update_6_capped(
    b: &mut B,
    la_delta: &[QubitId],
    diff: &[QubitId],
    r: &[QubitId],
    d_env: u16,
    inverse: bool,
    cap: u64,
    dirty: &[QubitId],
) {
    if cap.saturating_sub(b.live) >= 2 {
        renorm_update_6(b, la_delta, diff, r, d_env, inverse);
    } else {
        assert_eq!(d_env, 0, "1-ancilla renorm_update_6_capped expects d_env == 0 (shifted separately)");
        let c0 = b.alloc();
        add_sub_6_by_3_1anc(b, la_delta, r, !inverse, c0, dirty);
        add_sub_6_by_3_1anc(b, diff, r, !inverse, c0, dirty);
        b.free(c0);
    }
}

/// `f.renorm` / `i.unrenorm` length update with `dEnv` fold:
/// - Forward:  unconditional `la_delta += d_env`, then `la_delta -= r; diff -= r` (`r === 0` on `DONE`!).
/// - Inverse:  `la_delta += r; diff += r`, then unconditional `la_delta -= d_env`.
/// Exact cost: `14 T` + `0..4 T` (`d_env`) = **`14..18 T`** (`<= 3` clean ancillas),
/// beating `046cfc2d`'s single 9-bit `sub_small` (`18 T`, `7` ancillas)!
pub fn renorm_update_6(
    b: &mut B,
    la_delta: &[QubitId],
    diff: &[QubitId],
    r: &[QubitId],
    d_env: u16,
    inverse: bool,
) {
    if !inverse {
        shift_env_6(b, la_delta, d_env, false);
        let c0 = b.alloc();
        let a0 = b.alloc();
        add_sub_6_by_3(b, la_delta, r, true, c0, a0);
        add_sub_6_by_3(b, diff, r, true, c0, a0);
        b.free_n(&[a0, c0]);
    } else {
        let c0 = b.alloc();
        let a0 = b.alloc();
        add_sub_6_by_3(b, la_delta, r, false, c0, a0);
        add_sub_6_by_3(b, diff, r, false, c0, a0);
        b.free_n(&[a0, c0]);
        shift_env_6(b, la_delta, d_env, true);
    }
}

/// Controlled swap involution on `(la_delta, diff)`:
/// `(la_delta, diff) |-> (la_delta - diff, -diff)` controlled on `sw`.
/// Exact involution: applying twice restores `(la_delta, diff)` identically!
/// Cost: `ctrl_add_mod(6b, pool)` (`14 T` @ `p=2`, `11 T` @ `p=5`, `16 T` @ `p=0`) + `inc(sw, diff)` (`5 T`)
/// = **`16..21 T`**!
pub fn swap_update_6(
    b: &mut B,
    sw: QubitId,
    la_delta: &[QubitId],
    diff: &[QubitId],
    pool_size: usize,
    dirty: &[QubitId],
) {
    let pool = b.alloc_n(pool_size.min(5));
    ctrl_add_mod(b, sw, la_delta, diff, true, &pool);
    // Controlled two's-complement negate `diff = -diff` = (flip diff on sw) + (inc diff by sw)!
    for &q in diff {
        b.cx(sw, q);
    }
    if pool.len() >= 5 {
        inc(b, sw, diff, &pool[..5]);
        b.free_n(&pool);
    } else {
        let avail = pool.len();
        b.free_n(&pool);
        inc_dec_6_capped(b, sw, diff, false, avail, dirty);
    }
}

/// `f.swap` / `i.swerase` length-compare half (`lt` and `eq` only; excludes top-28 value compare):
/// - `lt = diff[5]` (**`0 T, 0 Q`**! vs `046cfc2d` 9b `lt_into` `18 T` + `lt_phase` MBU `9 T`!)
/// - `eq = [diff == 0]` (**`5 T`** compute + `~2.5 T` MBU erase = **`~7.5 T`**, vs `046cfc2d` 9b `eq` `8 + 4 = 12 T`!)
pub fn swap_cmp_lengths_6(
    b: &mut B,
    diff: &[QubitId],
    lt_out: QubitId,
    eq_out: QubitId,
) {
    assert_eq!(diff.len(), 6);
    b.cx(diff[5], lt_out);
    zero_into(b, diff, eq_out);
}

/// In-place `LB_delta` transform: `la_delta -= diff` (`sub = true`) / restore `la_delta += diff` (`sub = false`).
/// Cost: `5 T` (`pool=5`), `8 T` (`pool=2`), `10 T` (`pool=0` Takahashi!).
pub fn toggle_lb_delta(b: &mut B, la_delta: &[QubitId], diff: &[QubitId], to_lb: bool, pool_size: usize) {
    let pool = b.alloc_n(pool_size.min(5));
    add_mod(b, la_delta, diff, to_lb, &pool);
    b.free_n(&pool);
}

/// Standalone `6`-bit incremental one-hot decoder over all 64 lanes `j = 0..64` toggling `f ^= [v == j]`,
/// comparing 4 clean-ancilla budgets (`p_clean = 5` [stock `mask.rs`], `p_clean = 3`, `p_clean = 2`
/// [`1` retained 4-bit prefix + `1` shared `sc.t`], and `p_clean = 0` [`and_dirty`])!
pub fn decode_64_lanes_benchmark(
    b: &mut B,
    v: &[QubitId],
    f: QubitId,
    sc_t: QubitId,
    p_prefix: usize, // number of retained prefix qubits ABOVE sc_t (0, 1, 2, or 5)
    dirty: &[QubitId],
) {
    assert_eq!(v.len(), 6);
    match p_prefix {
        5 => {
            // Exact `mask.rs` retained 5-prefix incremental decoder (needs 5 clean prefix qubits!)
            let pre = b.alloc_n(5);
            super::mask::onehot_scan(b, v, &pre, 0, 64, 0, |b, _j, o| {
                b.cx(o, f);
            });
            b.free_n(&pre);
        }
        2 => {
            // 2 retained prefix qubits (p0 = [v5..4], p1 = p0 & [v3..2]) + shared sc_t (3 clean total!)
            // Fits in 790 Q during Fwd / i.value / Zero-fs Late i.cof!
            let p0 = b.alloc();
            let p1 = b.alloc();
            for hi2 in 0..4usize {
                // Compute p0 = [v[5..=4] == hi2]
                let n5 = ((hi2 >> 1) & 1) == 0;
                let n4 = (hi2 & 1) == 0;
                if n5 { b.x(v[5]); }
                if n4 { b.x(v[4]); }
                b.and_c(v[5], v[4], p0);
                if n4 { b.x(v[4]); }
                if n5 { b.x(v[5]); }
                for mid2 in 0..4usize {
                    let n3 = ((mid2 >> 1) & 1) == 0;
                    let n2 = (mid2 & 1) == 0;
                    if n3 { b.x(v[3]); }
                    if n2 { b.x(v[2]); }
                    b.and_c(p0, v[3], sc_t);
                    b.and_c(sc_t, v[2], p1);
                    b.and_u(p0, v[3], sc_t);
                    if n2 { b.x(v[2]); }
                    if n3 { b.x(v[3]); }
                    // 4 lanes with sc_t strictly freed between every lane (honest for real masked ladder cells!)
                    for lo2 in 0..4usize {
                        let n1 = ((lo2 >> 1) & 1) == 0;
                        let n0 = (lo2 & 1) == 0;
                        if n1 { b.x(v[1]); }
                        if n0 { b.x(v[0]); }
                        b.and_c(p1, v[1], sc_t);
                        b.ccx(sc_t, v[0], f);
                        b.and_u(p1, v[1], sc_t);
                        if n0 { b.x(v[0]); }
                        if n1 { b.x(v[1]); }
                    }
                    // Uncompute p1
                    if n3 { b.x(v[3]); }
                    if n2 { b.x(v[2]); }
                    b.and_c(p0, v[3], sc_t);
                    b.and_u(sc_t, v[2], p1);
                    b.and_u(p0, v[3], sc_t);
                    if n2 { b.x(v[2]); }
                    if n3 { b.x(v[3]); }
                }
                if n5 { b.x(v[5]); }
                if n4 { b.x(v[4]); }
                b.and_u(v[5], v[4], p0);
                if n4 { b.x(v[4]); }
                if n5 { b.x(v[5]); }
            }
            b.free_n(&[p1, p0]);
        }
        1 => {
            // 1 retained 4-bit prefix p0 = [v[5..=2] == hi4] + shared sc_t (ONLY 2 clean qubits total!)
            // Fits in 790 Q even in Carried-fs Late i.cof!
            let p0 = b.alloc();
            for hi4 in 0..16usize {
                let set_p0 = |b: &mut B| {
                    let n5 = ((hi4 >> 3) & 1) == 0;
                    let n4 = ((hi4 >> 2) & 1) == 0;
                    let n3 = ((hi4 >> 1) & 1) == 0;
                    let n2 = (hi4 & 1) == 0;
                    if n5 { b.x(v[5]); }
                    if n4 { b.x(v[4]); }
                    b.and_c(v[5], v[4], sc_t);
                    if n4 { b.x(v[4]); }
                    if n5 { b.x(v[5]); }
                    and_dirty(b, &[(sc_t, false), (v[3], n3), (v[2], n2)], p0, dirty);
                    if n5 { b.x(v[5]); }
                    if n4 { b.x(v[4]); }
                    b.and_u(v[5], v[4], sc_t);
                    if n4 { b.x(v[4]); }
                    if n5 { b.x(v[5]); }
                };
                set_p0(b);
                for lo2 in 0..4usize {
                    let n1 = ((lo2 >> 1) & 1) == 0;
                    let n0 = (lo2 & 1) == 0;
                    if n1 { b.x(v[1]); }
                    if n0 { b.x(v[0]); }
                    b.and_c(p0, v[1], sc_t);
                    b.ccx(sc_t, v[0], f);
                    b.and_u(p0, v[1], sc_t);
                    if n0 { b.x(v[0]); }
                    if n1 { b.x(v[1]); }
                }
                set_p0(b);
            }
            b.free(p0);
        }
        0 => {
            // 0 retained prefix qubits (only shared sc_t or pure dirty Barenco)
            for j in 0..64usize {
                let lits: Vec<(QubitId, bool)> = (0..6).map(|i| (v[i], ((j >> i) & 1) == 0)).collect();
                and_dirty(b, &lits, f, dirty);
            }
        }
        _ => panic!("p_prefix in {{0, 1, 2, 5}}"),
    }
}
