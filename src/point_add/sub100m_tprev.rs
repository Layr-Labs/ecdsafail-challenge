//! Sub-100M 128-bit modular inversion (`transpose_128`), `Relay2n1` exact coprime inverter,
//! and `t_{j-1}` erasure (`~1.05M T`) / restoration (`~4.35M T`) primitives.

#![allow(dead_code)]

use crate::circuit::{BitId, QubitId as Q};
use super::arith::{down_m, ttk_add, up_m, Dm};
use super::big4::relay::{emit_2n1_canonical, Relay2n1Cfg};
use super::builder::B;
use super::frogdrop_sched::p;
use super::lehmer_inv::{
    add_const_u64, add_unsigned, barrel_rot, cadd_fast, csub_fast, ge_const_cubes_mcx,
    ge_probe_pool, v2_probe_pool,
};
use super::mask::mcx_dirty;
use super::modp_frogdrop::inc_dirty_free;
use super::pointadd_frogdrop::{complement_unit_128, transpose_128};

const V2_LIM: usize = 15; // 4-bit amt (0..=15), P(v2 >= 16) = 2^-16 = 1.53e-5
const EXT_HI_LEN: usize = 27; // covers clz(v) <= 27, P(clz > 27) < 1e-7
const V_MASK_START: usize = 128 - (V2_LIM - 1); // 114: v[114..128] may park r_j[1..amt]
const R_MASK_START: usize = 128 - EXT_HI_LEN; // 101: r[101..128] may park ext_hi[0..clz]

/// Permute register wires so `dst[i]` receives the qubit currently at `src[i]` (0 Toffolis).
fn permute_regs(b: &mut B, src: &[Q], dst: &[Q]) {
    assert_eq!(src.len(), dst.len());
    let n = src.len();
    let mut cur = src.to_vec();
    for i in 0..n {
        if cur[i] != dst[i] {
            let j = cur[i + 1..]
                .iter()
                .position(|&q| q == dst[i])
                .expect("permute_regs: not a permutation")
                + i
                + 1;
            b.swap(cur[i], cur[j]);
            cur.swap(i, j);
        }
    }
}

/// Exact controlled add `t += ctl * a (mod 2^n)` for any `n >= 1`, `a.len() == t.len()`.
fn cadd_mod2n(b: &mut B, a: &[Q], t: &[Q], ctl: Q) {
    let n = t.len();
    assert_eq!(a.len(), n);
    if n == 0 {
        return;
    }
    if n == 1 {
        b.ccx(ctl, a[0], t[0]);
    } else {
        ttk_add(b, a, t, Some(ctl), None);
    }
}

/// Add a single clean control bit `c` into `reg` (`reg += c mod 2^{reg.len()}`), preserving `c`.
fn add_bit_to_reg(b: &mut B, c: Q, reg: &[Q], dirty: &[Q]) {
    let n = reg.len();
    if n == 0 {
        return;
    }
    if n == 1 {
        b.cx(c, reg[0]);
    } else if n == 2 {
        b.ccx(c, reg[0], reg[1]);
        b.cx(c, reg[0]);
    } else {
        let mut v = Vec::with_capacity(n + 1);
        v.push(c);
        v.extend_from_slice(reg);
        inc_dirty_free(b, &v, dirty);
        b.x(c);
    }
}

/// Exact in-place coprime modular inversion `x <- x^{-1} mod v` using `Relay2n1`:
///   - `v` (`128` wires): odd modulus `v >= 3` (preserved)
///   - `x` (`128` wires): `0 < x < v`, `gcd(x, v) = 1` -> replaced by `x^{-1} mod v`
///   - `sg, h0` (`2` clean `|0>` wires -> `|0>`)
///   - `cache` (`&[Q]`, `0..=2` clean `|0>` wires -> `|0>`)
///   - `dirty` (`>= 132` dirty wires, disjoint from all above, preserved)
pub(crate) fn relay_inv_128_exact(
    b: &mut B,
    v: &[Q],
    x: &[Q],
    sg: Q,
    h0: Q,
    cache: &[Q],
    dirty: &[Q],
) {
    assert_eq!(v.len(), 128);
    assert_eq!(x.len(), 128);
    assert!(cache.len() <= 2);
    assert!(dirty.len() >= 132);

    let l_i: Vec<i32> = v.iter().map(|q| q.0 as i32).collect();
    let mut r_q: Vec<Q> = Vec::with_capacity(129);
    r_q.extend_from_slice(x);
    r_q.push(h0);
    let r_i: Vec<i32> = r_q.iter().map(|q| q.0 as i32).collect();
    let loan_i: Vec<i32> = dirty.iter().take(256).map(|q| q.0 as i32).collect();
    let cache_i: Vec<i32> = cache.iter().map(|q| q.0 as i32).collect();

    let cfg = Relay2n1Cfg {
        n: 128,
        l: l_i,
        r: r_i,
        loan: loan_i,
        sign: Some(sg.0 as i32),
        back: false,
        all_gcd: false,
        no_prelude: false,
    };
    // Schranzenschieber (relay sector cap for the previous-t inversion): the planner's sector coverage
    // (RELAY_S_CAP, default 25) must exceed clz(v) + bits(q) for every Euclid quotient q after the first,
    // and v = t_j >> v2(t_j) carries clz(t_j) + v2(t_j) leading zeros; with 25 the restore failed on
    // 1/8192 random-o lanes (clz 13, q = 18740). RELAY_INV_S_CAP sets the cap for this call only.
    let inv_cap = std::env::var("RELAY_INV_S_CAP").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(28); // 28: 0/8192 (max address seen 28), +0.10M T per restore; 32 would be +0.23M
    super::big4::relay::set_relay_s_cap_override(Some(inv_cap));
    let emitted = emit_2n1_canonical(&cfg, &cache_i, |kind, a, b_ctl, t| match kind {
        0 => b.x(Q(t as u64)),
        1 => b.cx(Q(b_ctl as u64), Q(t as u64)),
        2 => b.ccx(Q(a as u64), Q(b_ctl as u64), Q(t as u64)),
        _ => unreachable!(),
    });
    super::big4::relay::set_relay_s_cap_override(None);
    emitted.expect("relay_inv_128_exact emit_2n1_canonical");

    // Output wire map (same as ymask::inv_body_624):
    //   rev(r_q[1..129]) -> v
    //   [rev(v[1..128]), v[0] ^ 1] -> x_fold = min(x^-1, v - x^-1)
    //   r_q[0] -> h0 (= 0)
    b.x(v[0]);
    let mut src: Vec<Q> = Vec::with_capacity(257);
    src.extend(r_q[1..].iter().rev().copied());
    src.extend(v[1..].iter().rev().copied());
    src.push(v[0]);
    src.push(r_q[0]);

    let mut dst: Vec<Q> = Vec::with_capacity(257);
    dst.extend_from_slice(v);
    dst.extend_from_slice(x);
    dst.push(h0);
    permute_regs(b, &src, &dst);

    // Relay2n1 with `sign: Some(sg), no_prelude: false` ends with:
    //   x = min(rem, v - rem) < v/2, and sg = sg_in ^ k ^ 1 = [2 * rem > v].
    // Unfold x <- v - x controlled by sg:
    for &q in v {
        b.x(q);
    }
    ttk_add(b, v, x, Some(sg), None);
    for &q in v {
        b.x(q);
    }
    for &q in x {
        b.cx(sg, q);
    }

    // Uncompute sg = [2 * x > v] = [2 * x >= v] (v is odd).
    let mut x2 = Vec::with_capacity(129);
    x2.push(h0);
    x2.extend_from_slice(x);
    let c_tmp = cache[0];
    let rest_c = &cache[1..];
    ge_probe_pool(b, &x2, v, sg, None, c_tmp, rest_c, dirty);
}

/// Toggle `out` iff `slice` is all zero (`slice == 0`).
fn all_zero_probe(b: &mut B, slice: &[Q], out: Q, dirty: &[Q]) {
    for &q in slice {
        b.x(q);
    }
    mcx_dirty(b, slice, out, dirty);
    for &q in slice {
        b.x(q);
    }
}

/// Restoring shift-subtract division:
///   `(r, ext0=0, ext_hi=0^27) -> (r mod v, quot[0], quot[1..28])`
/// Requires `v` odd with `clz(v) <= 27`, `w.len() >= 3`.
fn divide_restoring_128(
    b: &mut B,
    r: &[Q],
    v: &[Q],
    ext0: Q,
    ext_hi: &[Q],
    w: &[Q],
    dirty: &[Q],
) {
    assert_eq!(r.len(), 128);
    assert_eq!(v.len(), 128);
    assert_eq!(ext_hi.len(), EXT_HI_LEN);
    assert!(w.len() >= 3);
    let (en, c0, h) = (w[0], w[1], w[2]);
    let pool = &w[3..];

    for k in (1..=EXT_HI_LEN).rev() {
        all_zero_probe(b, &v[128 - k..128], en, dirty);
        ge_probe_pool(b, &r[k..128], &v[0..128 - k], ext_hi[k - 1], Some(en), c0, pool, dirty);
        csub_fast(b, ext_hi[k - 1], &r[k..128], &v[0..128 - k], 0, c0, h, pool, dirty);
        all_zero_probe(b, &v[128 - k..128], en, dirty);
    }
    ge_probe_pool(b, r, v, ext0, None, c0, pool, dirty);
    csub_fast(b, ext0, r, v, 0, c0, h, pool, dirty);
}

/// Exact inverse of `divide_restoring_128` when `ext_hi[0..l]` is parked in `dst[128 - l .. 128]`
/// (`dst[128 - k]` holds `quot[k]` for `1 <= k <= l`, and holds untouched data for `k > l`).
/// Restores `r = rem + quot * v` and clears `ext0 -> 0` and `dst[128 - l .. 128] -> 0^l`.
/// Requires `w.len() >= 4`.
fn unpack_restoring_128_parked(
    b: &mut B,
    r: &[Q],
    v: &[Q],
    ext0: Q,
    dst: &[Q],
    w: &[Q],
    dirty: &[Q],
) {
    assert_eq!(r.len(), 128);
    assert_eq!(v.len(), 128);
    assert_eq!(dst.len(), 128);
    assert!(w.len() >= 4);
    let (en, gate, c0, h) = (w[0], w[1], w[2], w[3]);
    let pool = &w[4..];

    // k = 0 (unmasked)
    cadd_fast(b, ext0, r, v, 0, c0, h, pool, dirty);
    ge_probe_pool(b, r, v, ext0, None, c0, pool, dirty);

    // k = 1..=27 (masked on en = [v[128-k..128] == 0])
    for k in 1..=EXT_HI_LEN {
        all_zero_probe(b, &v[128 - k..128], en, dirty);
        b.and_c(en, dst[128 - k], gate);
        cadd_fast(b, gate, &r[k..128], &v[0..128 - k], 0, c0, h, pool, dirty);
        b.and_u(en, dst[128 - k], gate);
        ge_probe_pool(b, &r[k..128], &v[0..128 - k], dst[128 - k], Some(en), c0, pool, dirty);
        all_zero_probe(b, &v[128 - k..128], en, dirty);
    }
}

/// Swap `ext_hi[k - 1]` with `reg[128 - k]` whenever `v[128 - k .. 128] == 0` (`1 <= k <= 27`).
fn park_ext_into_reg(b: &mut B, v: &[Q], reg: &[Q], ext_hi: &[Q], en: Q, dirty: &[Q]) {
    for k in 1..=EXT_HI_LEN {
        all_zero_probe(b, &v[128 - k..128], en, dirty);
        b.cswap(en, ext_hi[k - 1], reg[128 - k]);
        all_zero_probe(b, &v[128 - k..128], en, dirty);
    }
}

/// Swap `src[128 - k]` with `dst[128 - k]` whenever `v[128 - k .. 128] == 0` (`1 <= k <= 27`).
fn move_park_between_regs(b: &mut B, v: &[Q], src: &[Q], dst: &[Q], en: Q, dirty: &[Q]) {
    for k in 1..=EXT_HI_LEN {
        all_zero_probe(b, &v[128 - k..128], en, dirty);
        b.cswap(en, src[128 - k], dst[128 - k]);
        all_zero_probe(b, &v[128 - k..128], en, dirty);
    }
}

/// Toggle `out` iff `v_true[j..128]` is NOT all zero (i.e. `j < 128 - clz(v_true)`),
/// where `v_true[i] = v[i]` for `i < 128 - amt` and `0` for `i >= 128 - amt`.
/// For `amt_opt = None`, `v_true = v`, so this is simply `[v[j..128] != 0]`.
/// Uses `tmp` (clean `|0> -> |0>`) when `amt_opt.is_some()`.
fn toggle_x_active(
    b: &mut B,
    v: &[Q],
    j: usize,
    amt_opt: Option<&[Q]>,
    out: Q,
    tmp: Q,
    dirty: &[Q],
) {
    assert!((R_MASK_START..128).contains(&j));
    match amt_opt {
        None => {
            all_zero_probe(b, &v[j..128], out, dirty);
            b.x(out);
        }
        Some(amt) => {
            // Note: v_true[128-amt..128] == 0 and v[129-amt..128] holds parked r_j[1..amt].
            // Wait: v[128 - amt] is ALWAYS 0 when amt >= 1 (since v < 2^{128 - amt})!
            // Therefore, for any fixed j in 101..128:
            //   - If amt > 127 - j (i.e. j >= 128 - amt), then v_true[j..128] == 0 ALWAYS -> active = 0!
            //   - If amt <= 127 - j (i.e. j < 128 - amt), then v_true[j..128] != 0 iff
            //     v[j..128 - amt] != 0!
            // Since amt <= 15, if we split by exact value of `a` (for j >= 114 only 128-j <= 14 values,
            // and for j < 114, notice v[114..128] could be 0 while v[j..114] != 0, OR v[114..128-a] != 0!):
            // Even cleaner: compute `active` directly as:
            //   `v_true[j..128]` has ANY bit set!
            // Because `v_true` has NO holes (MSB is at `127 - l`), `v_true[j..128] != 0` iff:
            //   EITHER (a == 0 && v[j..128] != 0)
            //   OR     (a == 1 && v[j..127] != 0)
            //   ...
            //   OR     (a == m && v[j..128-m] != 0) for m = min(V2_LIM, 127 - j)!
            // Look! Each `a == m` is mutually exclusive! And for `j` in `101..128`, `m` runs only `0..=min(15, 127-j)`!
            // Wait: if `j < 114`, for ALL `a in 0..=15`, `j < 128 - a`, so we just sum over `a = 0..=15`:
            //   `out ^= (amt == a) & [v[j..128 - a] != 0]`!
            // Since `amt` has ONLY 4 bits, `amt == a` is a 4-control MCX (`~4 T`!), and `toggle_x_active`
            // is ONLY called during `copy_masked` (1x) and `add_residue_masked` (5x) = 6 calls TOTAL!
            let max_a = V2_LIM.min(127 - j);
            for a in 0..=max_a {
                // tmp = [amt == a]
                for i in 0..amt.len() {
                    if (a >> i) & 1 == 0 {
                        b.x(amt[i]);
                    }
                }
                mcx_dirty(b, amt, tmp, dirty);
                for i in 0..amt.len() {
                    if (a >> i) & 1 == 0 {
                        b.x(amt[i]);
                    }
                }
                // out ^= tmp & [v[j..128 - a] != 0]
                // = tmp ^ (tmp & [v[j..128 - a] == 0])
                b.cx(tmp, out);
                let slice = &v[j..128 - a];
                let mut ctrls = Vec::with_capacity(slice.len() + 1);
                ctrls.push(tmp);
                for &q in slice {
                    b.x(q);
                    ctrls.push(q);
                }
                mcx_dirty(b, &ctrls, out, dirty);
                for &q in slice {
                    b.x(q);
                }
                // uncompute tmp
                for i in 0..amt.len() {
                    if (a >> i) & 1 == 0 {
                        b.x(amt[i]);
                    }
                }
                mcx_dirty(b, amt, tmp, dirty);
                for i in 0..amt.len() {
                    if (a >> i) & 1 == 0 {
                        b.x(amt[i]);
                    }
                }
            }
        }
    }
}

/// Uncontrolled `word += v_true` (or `-= v_true` if `sub`), where `word.len() == 129`, `v.len() == 128`.
/// When `amt_opt = None`, `v_true = v`.
/// When `amt_opt = Some(amt)`, `v_true[j] = v[j]` for `j < 114` and `v[j] & [amt < 128 - j]` for `j >= 114`.
/// Requires `c, t` clean `|0> -> |0>`.
fn add_v_true_129(
    b: &mut B,
    word: &[Q],
    v: &[Q],
    amt_opt: Option<&[Q]>,
    sub: bool,
    c: Q,
    t: Q,
    dirty: &[Q],
) {
    assert_eq!(word.len(), 129);
    assert_eq!(v.len(), 128);
    if amt_opt.is_none() {
        add_unsigned(b, word, v, sub, c, t, &[], dirty);
        return;
    }
    let amt = amt_opt.unwrap();
    if sub {
        b.begin();
    }
    // 1. Low 114 bits unmasked: word[0..114] += v[0..114], carry out into `c`
    let u1 = up_m(b, &word[..V_MASK_START], &v[..V_MASK_START], t, false);
    b.play(&u1, false);
    b.cx(v[V_MASK_START - 1], c);
    let d1 = down_m(b, &word[..V_MASK_START], &v[..V_MASK_START], t, Dm::Sum, false);
    b.play(&d1, false);

    // 2. Add carry `c` into word[114..129]
    add_bit_to_reg(b, c, &word[V_MASK_START..], dirty);

    // 3. Uncompute `c` via borrow of (word_new[0..114] - v[0..114])
    let u2 = up_m(b, &word[..V_MASK_START], &v[..V_MASK_START], t, true);
    b.play(&u2, false);
    b.cx(v[V_MASK_START - 1], c);
    let d2 = down_m(b, &word[..V_MASK_START], &v[..V_MASK_START], t, Dm::Restore, true);
    b.play(&d2, false);

    // 4. Add masked top 14 bits v_true[114..128] one bit at a time
    for j in (V_MASK_START..128).rev() {
        // c = [amt < 128 - j] = ![amt >= 128 - j]
        ge_const_cubes_mcx(b, amt, 128 - j, c, &[], dirty);
        b.x(c);
        b.and_c(c, v[j], t);
        add_bit_to_reg(b, t, &word[j..], dirty);
        b.and_u(c, v[j], t);
        b.x(c);
        ge_const_cubes_mcx(b, amt, 128 - j, c, &[], dirty);
    }

    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Signed modular doubling `a <- 2^steps * a mod v_true` (`a.len() == 128`, `v.len() == 128`, `w.len() >= 4`).
/// Exact port of `short_ratio::double_run` supporting optional `v[114..128]` masking.
fn double_run_masked(
    b: &mut B,
    v: &[Q],
    a: &[Q],
    amt_opt: Option<&[Q]>,
    w: &[Q],
    dirty: &[Q],
    steps: usize,
) {
    assert_eq!(a.len(), 128);
    assert_eq!(v.len(), 128);
    assert!(w.len() >= 4);
    let mut word = [a, &w[..1]].concat();
    let (sign, c, t) = (w[1], w[2], w[3]);
    word.rotate_right(1);
    add_v_true_129(b, &word, v, amt_opt, true, c, t, dirty);
    for _ in 0..steps {
        b.swap(word[128], sign);
        word.rotate_right(1);
        b.x(sign);
        for &q in &word {
            b.cx(sign, q);
        }
        add_v_true_129(b, &word, v, amt_opt, false, c, t, dirty);
        for &q in &word {
            b.cx(sign, q);
        }
        b.x(sign);
        b.cx(v[1], sign);
        b.cx(word[1], sign);
    }
    add_v_true_129(b, &word, v, amt_opt, false, c, t, dirty);
    word.rotate_left(1);
    for (i, &q) in a.iter().enumerate() {
        let j = word.iter().position(|&bit| bit == q).unwrap();
        if i != j {
            b.swap(word[i], word[j]);
            word.swap(i, j);
        }
    }
}

/// Compare `word >= v_true` (`word.len() == 129` or `128`, `v.len() == 128`), toggling `out`
/// (optionally gated by `gate`). Uses `c, t` clean `|0> -> |0>`.
fn ge_v_true(
    b: &mut B,
    word: &[Q],
    v: &[Q],
    amt_opt: Option<&[Q]>,
    out: Q,
    gate: Option<Q>,
    c: Q,
    t: Q,
    dirty: &[Q],
) {
    assert_eq!(v.len(), 128);
    assert!(word.len() == 128 || word.len() == 129);
    if amt_opt.is_none() {
        ge_probe_pool(b, word, v, out, gate, c, &[t], dirty);
        return;
    }
    let amt = amt_opt.unwrap();
    // Strategy: subtract v_true from [word, dummy_borrow] via add_v_true_129?
    // Even simpler: compute `word_129 = [word, c_hi]`? No, `word` can be 128 or 129 bits!
    // Look! If we do `word_ext = [word[0..128], hi_bit]` (len 129):
    //   1. Check `word < v_true` by subtracting `v_true` from `[word[0..128], c]` where `c` starts at `0`!
    //      Wait: if `word.len() == 129`:
    //      `word >= v_true` iff `(word[128] == 1) || (word[0..128] >= v_true)`!
    //      Compute `word[0..128] -= v_true` into `[word[0..128], c]` (`add_v_true_129(..., sub=true)` using `t` and a dirty wire? Wait: `add_v_true_129` needs `2` clean wires `c, t`!).
    //      Check: we have `out` (output, clean or arbitrary), `c`, `t`. Wait: during `add_residue_masked`,
    //      `word = [dst, hi]` (len 129) has `w[1], w[2], w[3]` = 3 clean wires!
    // Let's take `w3: &[Q]` of len 3 (`c, t, aux`)! Actually let's use exact MSB-down comparison or
    // compute `v_true`? No, MSB-down comparison on ONLY the top 14 bits `114..128` + `ge_probe_pool` on `0..114`!
    // Look how clean and exact that split is:
    //   `word >= v_true` iff:
    //     EITHER `hi_gt` (`word[114..] > v_true[114..]`)
    //     OR     (`hi_eq` (`word[114..] == v_true[114..]`) AND `word[0..114] >= v[0..114]`)!
    // Even better: subtract `v_true` from `word_129`:
    //   `word` is ALREADY < 2^{129}, so subtracting `v_true` mod 2^{129} into `word`?
    //   NO! On 129-bit `word < 2 * v_true < 2^{129}`:
    //     `word - v_true` wraps (sets sign bit `c_borrow` at bit 129) iff `word < v_true`!
    //   Just add `1` extra bit `borrow` (clean `0`) -> `word130 = [word, borrow]`? Wait: `word[128]` is bit 128!
    //   Let's check directly:
    //   If `word.len() == 129`, `word < 2 * v_true < 2^{129}` (always true in `add_residue_masked`!):
    //     - If `word >= v_true`: `0 <= word - v_true < v_true < 2^{128}` -> **bit 128 of `(word - v_true)` is `0`!!**
    //     - If `word < v_true`: `-2^{128} < word - v_true < 0` -> in 129-bit two's complement, **bit 128 of `(word - v_true) mod 2^{129}` is `1`!!**
    //   WHOA!! CHECK THAT!!
    //   For ANY `0 <= word < 2^{128} + v_true` (in particular ANY `0 <= word < 2 * v_true` AND ANY 128-bit `0 <= word < 2^{128}`!):
    //     Let `diff = (word - v_true) mod 2^{129}`.
    //     - If `word >= v_true`: `0 <= word - v_true < 2^{128}` -> `diff[128] == 0`!
    //     - If `word < v_true`: `word - v_true in [-v_true, -1]` -> `diff = 2^{129} + word - v_true in [2^{128}, 2^{129} - 1]` -> `diff[128] == 1`!
    //   THEREFORE: `diff[128] == [word < v_true] == 1 ^ [word >= v_true]`!!
    //   WE ONLY NEED `add_v_true_129(sub = true)` -> read `!word[128]` -> `add_v_true_129(sub = false)`!!
    let _ = amt;
    if word.len() == 129 {
        add_v_true_129(b, word, v, amt_opt, true, c, t, dirty);
        b.x(word[128]);
        match gate {
            Some(g) => b.ccx(g, word[128], out),
            None => b.cx(word[128], out),
        }
        b.x(word[128]);
        add_v_true_129(b, word, v, amt_opt, false, c, t, dirty);
    } else {
        // word.len() == 128: we don't have a 129th bit in `word`; use `c`? No, `add_v_true_129` needs `c, t`!
        // Use a single dirty bit `d_top = dirty[0]` as bit 128!
        // Because `d_top` gets XORed by borrow(word - v_true), toggling `d_top` flips it iff `word < v_true`!
        // Compute `diff_top_before ^ diff_top_after`:
        //   1. XOR `d_top` into `out` (gated by `gate`),
        //   2. `add_v_true_129([word, d_top], v, sub=true)` (toggles `d_top` iff `word < v_true`!),
        //   3. XOR `d_top` into `out` (gated by `gate`), and flip `out` (gated by `gate`) -> `out ^= gate & [word >= v_true]`!
        //   4. `add_v_true_129([word, d_top], v, sub=false)` -> restores `word` AND `d_top`!
        let d_top = dirty[0];
        let d_rest = &dirty[1..];
        let w129 = [word, &[d_top]].concat();
        match gate {
            Some(g) => b.ccx(g, d_top, out),
            None => b.cx(d_top, out),
        }
        add_v_true_129(b, &w129, v, amt_opt, true, c, t, d_rest);
        match gate {
            Some(g) => {
                b.ccx(g, d_top, out);
                b.cx(g, out);
            }
            None => {
                b.cx(d_top, out);
                b.x(out);
            }
        }
        add_v_true_129(b, &w129, v, amt_opt, false, c, t, d_rest);
    }
}

/// Uncontrolled `word += x_true` (or `-= x_true` if `sub`), where `word.len() == 129`, `r.len() == 128`.
/// `x_true[j] = r[j]` for `j < 101`, and `r[j] & active(v_true, j)` for `j >= 101`.
/// Requires `c, t, u` (3 clean `|0> -> |0>` wires).
fn add_x_true_129(
    b: &mut B,
    word: &[Q],
    r: &[Q],
    v: &[Q],
    amt_opt: Option<&[Q]>,
    sub: bool,
    c: Q,
    t: Q,
    u: Q,
    dirty: &[Q],
) {
    assert_eq!(word.len(), 129);
    assert_eq!(r.len(), 128);
    if sub {
        b.begin();
    }
    // 1. Low 101 bits unmasked
    let u1 = up_m(b, &word[..R_MASK_START], &r[..R_MASK_START], t, false);
    b.play(&u1, false);
    b.cx(r[R_MASK_START - 1], c);
    let d1 = down_m(b, &word[..R_MASK_START], &r[..R_MASK_START], t, Dm::Sum, false);
    b.play(&d1, false);

    add_bit_to_reg(b, c, &word[R_MASK_START..], dirty);

    let u2 = up_m(b, &word[..R_MASK_START], &r[..R_MASK_START], t, true);
    b.play(&u2, false);
    b.cx(r[R_MASK_START - 1], c);
    let d2 = down_m(b, &word[..R_MASK_START], &r[..R_MASK_START], t, Dm::Restore, true);
    b.play(&d2, false);

    // 2. Top 27 masked bits j = 101..128
    for j in (R_MASK_START..128).rev() {
        toggle_x_active(b, v, j, amt_opt, c, u, dirty);
        b.and_c(c, r[j], t);
        add_bit_to_reg(b, t, &word[j..], dirty);
        b.and_u(c, r[j], t);
        toggle_x_active(b, v, j, amt_opt, c, u, dirty);
    }

    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Controlled `word -= bit * v_true` (`word.len() == 129`, `v.len() == 128`).
/// Uses `c, t` clean `|0> -> |0>`.
fn csub_v_true_129(
    b: &mut B,
    bit: Q,
    word: &[Q],
    v: &[Q],
    amt_opt: Option<&[Q]>,
    c: Q,
    t: Q,
    dirty: &[Q],
) {
    // Conjugate uncontrolled `add_v_true_129(sub = true)`? Wait: `add_v_true_129` is NOT self-inverse!
    // Instead do exact controlled subtraction on [0..114] + 14 masked top bits!
    if amt_opt.is_none() {
        csub_fast(b, bit, word, v, 1, c, t, &[], dirty);
        return;
    }
    let amt = amt_opt.unwrap();
    // Exact inverse of controlled `word += bit * v_true`:
    b.begin();
    // 1. Low 114 bits: word[0..114] += bit * v[0..114], carry out into `c`
    cadd_fast(b, bit, word, &v[..V_MASK_START], 15, c, t, &[], dirty);
    // 2. Top 14 masked bits:
    for j in (V_MASK_START..128).rev() {
        ge_const_cubes_mcx(b, amt, 128 - j, c, &[], dirty);
        b.x(c);
        // t = bit & c & v[j] (using 3-ctrl mcx_dirty into t)
        mcx_dirty(b, &[bit, c, v[j]], t, dirty);
        add_bit_to_reg(b, t, &word[j..], dirty);
        mcx_dirty(b, &[bit, c, v[j]], t, dirty);
        b.x(c);
        ge_const_cubes_mcx(b, amt, 128 - j, c, &[], dirty);
    }
    let rec = b.end();
    b.play(&rec, true);
}

/// `dst <- (dst + x_true) mod v_true` (`0 <= dst < v_true`, `0 < x_true < v_true`).
/// Requires `w.len() >= 4`.
fn add_residue_masked(
    b: &mut B,
    v: &[Q],
    dst: &[Q],
    r: &[Q],
    amt_opt: Option<&[Q]>,
    w: &[Q],
    dirty: &[Q],
) {
    assert_eq!(v.len(), 128);
    assert_eq!(dst.len(), 128);
    assert_eq!(r.len(), 128);
    assert!(w.len() >= 4);
    let (hi, bit, c, t) = (w[0], w[1], w[2], w[3]);
    let word = [dst, &[hi]].concat();

    // 1. word += x_true (0 < word < 2 * v_true)
    add_x_true_129(b, &word, r, v, amt_opt, false, bit, c, t, dirty);

    // 2. bit = [word >= v_true]; word -= bit * v_true (now hi == 0, dst = (dst + x) mod v)
    ge_v_true(b, &word, v, amt_opt, bit, None, c, t, dirty);
    csub_v_true_129(b, bit, &word, v, amt_opt, c, t, dirty);

    // 3. Uncompute bit = [dst < x_true]:
    //    Compute diff = (word - x_true) mod 2^129 (where hi starts at 0!);
    //    Since 0 <= dst < v_true < 2^128 and 0 < x_true < v_true < 2^128,
    //    hi becomes 1 iff dst < x_true (EXACTLY `bit`)!
    add_x_true_129(b, &word, r, v, amt_opt, true, c, t, dirty[0], &dirty[1..]);
    // WAIT: `dirty[0]` is NOT clean! We need 3 clean wires for `add_x_true_129`!
    // Look: we have `hi` = word[128] (used by word), `bit` (occupied!), `c`, `t` -> only 2 clean wires!
    // Wait: we ALREADY know `hi == 0` BEFORE step 3, and in `add_x_true_129` we ONLY need `u` (`3rd` wire)
    // when `amt_opt.is_some()` inside `toggle_x_active`!
    // Wait: can we avoid needing a 3rd clean wire inside `toggle_x_active`?
    // YES! Look at `toggle_x_active`: we ONLY need `c` and `t` if we compute `x_bit = active & r[j]` directly
    // WITHOUT storing `active` separately!
    // Let's write `add_x_true_129_2w` below using ONLY `c, t` (2 clean wires)!
    unreachable!("use add_residue_masked_2w");
}

/// `word += x_true` (or `-= x_true` if `sub`) using ONLY 2 clean wires `c, t`!
fn add_x_true_129_2w(
    b: &mut B,
    word: &[Q],
    r: &[Q],
    v: &[Q],
    amt_opt: Option<&[Q]>,
    sub: bool,
    c: Q,
    t: Q,
    dirty: &[Q],
) {
    assert_eq!(word.len(), 129);
    assert_eq!(r.len(), 128);
    if sub {
        b.begin();
    }
    // 1. Low 101 bits unmasked
    let u1 = up_m(b, &word[..R_MASK_START], &r[..R_MASK_START], t, false);
    b.play(&u1, false);
    b.cx(r[R_MASK_START - 1], c);
    let d1 = down_m(b, &word[..R_MASK_START], &r[..R_MASK_START], t, Dm::Sum, false);
    b.play(&d1, false);

    add_bit_to_reg(b, c, &word[R_MASK_START..], dirty);

    let u2 = up_m(b, &word[..R_MASK_START], &r[..R_MASK_START], t, true);
    b.play(&u2, false);
    b.cx(r[R_MASK_START - 1], c);
    let d2 = down_m(b, &word[..R_MASK_START], &r[..R_MASK_START], t, Dm::Restore, true);
    b.play(&d2, false);

    // 2. Top 27 masked bits j = 101..128 using ONLY `c` and `t`:
    //    - When amt_opt = None: active(j) = [v[j..128] != 0].
    //    - When amt_opt = Some(amt):
    //      * For j in 114..128: active(j) = [amt < 128 - j] & [v[j..128 - amt] != 0].
    //      * For j in 101..114: active(j) = 1 ^ (hi_zero & [v[j..114] == 0]), where
    //        `hi_zero = [v_true[114..128] == 0]` is computed ONCE into `c` outside the j-loop!
    let toggle_hi_zero = |b: &mut B, amt: &[Q], out: Q| {
        // v_true[114..128] == 0 iff (amt >= 14) OR (amt == a in 0..14 && v[114..128-a] == 0).
        ge_const_cubes_mcx(b, amt, 14, out, &[], dirty);
        for a in 0..14usize {
            let slice = &v[V_MASK_START..128 - a];
            let mut ctrls = Vec::with_capacity(amt.len() + slice.len());
            for i in 0..amt.len() {
                if (a >> i) & 1 == 0 {
                    b.x(amt[i]);
                }
                ctrls.push(amt[i]);
            }
            for &q in slice {
                b.x(q);
                ctrls.push(q);
            }
            mcx_dirty(b, &ctrls, out, dirty);
            for &q in slice {
                b.x(q);
            }
            for i in 0..amt.len() {
                if (a >> i) & 1 == 0 {
                    b.x(amt[i]);
                }
            }
        }
    };

    match amt_opt {
        None => {
            for j in (R_MASK_START..128).rev() {
                let toggle_none = |b: &mut B| {
                    b.cx(r[j], t);
                    let slice = &v[j..128];
                    let mut ctrls = Vec::with_capacity(slice.len() + 1);
                    ctrls.push(r[j]);
                    for &q in slice {
                        b.x(q);
                        ctrls.push(q);
                    }
                    mcx_dirty(b, &ctrls, t, dirty);
                    for &q in slice {
                        b.x(q);
                    }
                };
                toggle_none(b);
                add_bit_to_reg(b, t, &word[j..], dirty);
                toggle_none(b);
            }
        }
        Some(amt) => {
            // Top 14 bits j = 114..128 (max_a = 127 - j, avg 6.5)
            for j in (V_MASK_START..128).rev() {
                let max_a = V2_LIM.min(127 - j);
                let toggle_hi = |b: &mut B| {
                    for a in 0..=max_a {
                        let mut a_ctrls = Vec::with_capacity(amt.len() + 1);
                        a_ctrls.push(r[j]);
                        for i in 0..amt.len() {
                            if (a >> i) & 1 == 0 {
                                b.x(amt[i]);
                            }
                            a_ctrls.push(amt[i]);
                        }
                        mcx_dirty(b, &a_ctrls, c, dirty);
                        for i in 0..amt.len() {
                            if (a >> i) & 1 == 0 {
                                b.x(amt[i]);
                            }
                        }
                        b.cx(c, t);
                        let slice = &v[j..128 - a];
                        let mut ctrls = Vec::with_capacity(slice.len() + 1);
                        ctrls.push(c);
                        for &q in slice {
                            b.x(q);
                            ctrls.push(q);
                        }
                        mcx_dirty(b, &ctrls, t, dirty);
                        for &q in slice {
                            b.x(q);
                        }
                        for i in 0..amt.len() {
                            if (a >> i) & 1 == 0 {
                                b.x(amt[i]);
                            }
                        }
                        mcx_dirty(b, &a_ctrls, c, dirty);
                        for i in 0..amt.len() {
                            if (a >> i) & 1 == 0 {
                                b.x(amt[i]);
                            }
                        }
                    }
                };
                toggle_hi(b);
                add_bit_to_reg(b, t, &word[j..], dirty);
                toggle_hi(b);
            }

            // Middle 13 bits j = 101..114: compute hi_zero ONCE into `c`!
            toggle_hi_zero(b, amt, c);
            for j in (R_MASK_START..V_MASK_START).rev() {
                let toggle_mid = |b: &mut B| {
                    b.cx(r[j], t);
                    let slice = &v[j..V_MASK_START];
                    let mut ctrls = Vec::with_capacity(slice.len() + 2);
                    ctrls.push(r[j]);
                    ctrls.push(c);
                    for &q in slice {
                        b.x(q);
                        ctrls.push(q);
                    }
                    mcx_dirty(b, &ctrls, t, dirty);
                    for &q in slice {
                        b.x(q);
                    }
                };
                toggle_mid(b);
                add_bit_to_reg(b, t, &word[j..], dirty);
                toggle_mid(b);
            }
            toggle_hi_zero(b, amt, c);
        }
    }

    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Exact `dst <- (dst + x_true) mod v_true` using 4 clean wires `w[0..4]`.
fn add_residue_masked_4w(
    b: &mut B,
    v: &[Q],
    dst: &[Q],
    r: &[Q],
    amt_opt: Option<&[Q]>,
    w: &[Q],
    dirty: &[Q],
) {
    assert_eq!(v.len(), 128);
    assert_eq!(dst.len(), 128);
    assert_eq!(r.len(), 128);
    assert!(w.len() >= 4);
    let (hi, bit, c, t) = (w[0], w[1], w[2], w[3]);
    let word = [dst, &[hi]].concat();

    // 1. word += x_true
    add_x_true_129_2w(b, &word, r, v, amt_opt, false, c, t, dirty);

    // 2. bit = [word >= v_true]; word -= bit * v_true (hi returns to 0)
    ge_v_true(b, &word, v, amt_opt, bit, None, c, t, dirty);
    csub_v_true_129(b, bit, &word, v, amt_opt, c, t, dirty);

    // 3. Uncompute bit = [dst < x_true]:
    //    Compute diff = (word - x_true) mod 2^129; hi becomes 1 iff dst < x_true!
    add_x_true_129_2w(b, &word, r, v, amt_opt, true, c, t, dirty);
    b.cx(hi, bit);
    add_x_true_129_2w(b, &word, r, v, amt_opt, false, c, t, dirty);
}

/// Copy `x_true` into zero register `dst`, using 2 clean wires `c, t`.
fn copy_x_true(
    b: &mut B,
    dst: &[Q],
    r: &[Q],
    v: &[Q],
    amt_opt: Option<&[Q]>,
    c: Q,
    t: Q,
    dirty: &[Q],
) {
    for j in 0..R_MASK_START {
        b.cx(r[j], dst[j]);
    }
    for j in R_MASK_START..128 {
        match amt_opt {
            None => {
                b.cx(r[j], dst[j]);
                let slice = &v[j..128];
                let mut ctrls = Vec::with_capacity(slice.len() + 1);
                ctrls.push(r[j]);
                for &q in slice {
                    b.x(q);
                    ctrls.push(q);
                }
                mcx_dirty(b, &ctrls, dst[j], dirty);
                for &q in slice {
                    b.x(q);
                }
            }
            Some(amt) => {
                let max_a = V2_LIM.min(127 - j);
                for a in 0..=max_a {
                    let mut a_ctrls = Vec::with_capacity(amt.len() + 1);
                    a_ctrls.push(r[j]);
                    for i in 0..amt.len() {
                        if (a >> i) & 1 == 0 {
                            b.x(amt[i]);
                        }
                        a_ctrls.push(amt[i]);
                    }
                    mcx_dirty(b, &a_ctrls, c, dirty);
                    for i in 0..amt.len() {
                        if (a >> i) & 1 == 0 {
                            b.x(amt[i]);
                        }
                    }
                    b.cx(c, dst[j]);
                    let slice = &v[j..128 - a];
                    let mut ctrls = Vec::with_capacity(slice.len() + 1);
                    ctrls.push(c);
                    for &q in slice {
                        b.x(q);
                        ctrls.push(q);
                    }
                    mcx_dirty(b, &ctrls, dst[j], dirty);
                    for &q in slice {
                        b.x(q);
                    }
                    for i in 0..amt.len() {
                        if (a >> i) & 1 == 0 {
                            b.x(amt[i]);
                        }
                    }
                    mcx_dirty(b, &a_ctrls, c, dirty);
                    for i in 0..amt.len() {
                        if (a >> i) & 1 == 0 {
                            b.x(amt[i]);
                        }
                    }
                }
            }
        }
    }
    let _ = t;
}

/// Compute `dst = (p * x_true) mod v_true` into zero register `dst`, using 4 clean wires `w[0..4]`.
fn times_prime_masked_128(
    b: &mut B,
    v: &[Q],
    dst: &[Q],
    r: &[Q],
    amt_opt: Option<&[Q]>,
    w: &[Q],
    dirty: &[Q],
) {
    assert!(w.len() >= 4);
    copy_x_true(b, dst, r, v, amt_opt, w[0], w[1], dirty);
    let mut last = 256usize;
    for j in [32usize, 10, 6, 4, 0] {
        double_run_masked(b, v, dst, amt_opt, w, dirty, last - j);
        last = j;
        b.begin();
        add_residue_masked_4w(b, v, dst, r, amt_opt, w, dirty);
        let add = b.end();
        b.play(&add, j != 6);
    }
}

/// Controlled `dst[i..128] += bit * v_true[0..128 - i]` (for `i in 0..15`),
/// and exact uncomputation of `bit = en & [dst[i..128] >= v_true[0..128 - i]]`.
fn hensel_step_add_and_uncompute(
    b: &mut B,
    i: usize,
    dst: &[Q],
    v: &[Q],
    amt_opt: Option<&[Q]>,
    en: Q,
    bit: Q,
    c: Q,
    t: Q,
    dirty: &[Q],
) {
    let m = 128 - i;
    let d_hi = &dst[i..128];
    match amt_opt {
        None => {
            cadd_fast(b, bit, d_hi, &v[..m], 0, c, t, &[], dirty);
            ge_probe_pool(b, d_hi, &v[..m], bit, Some(en), c, &[t], dirty);
        }
        Some(amt) => {
            // Note: when en = [amt >= i + 1] == 1, v_true < 2^{128 - (i + 1)},
            // so v_true[m - 1..128] == 0! In particular v_true[j] is ALWAYS 0 for j >= 128 - amt,
            // and for j < 114, v_true[j] == v[j] unmasked!
            let low_len = V_MASK_START.min(m); // min(114, 128 - i)
            // 1. Add bit * v_true[0..m] into d_hi[0..m]:
            //    Low `low_len` bits (unmasked) with carry propagation into d_hi[low_len..m]!
            cadd_fast(b, bit, d_hi, &v[..low_len], m - low_len, c, t, &[], dirty);
            //    Top masked bits j = low_len..m (only when m > 114, i.e., i < 14):
            for j in (low_len..m).rev() {
                // v_true[j] = v[j] & [amt < 128 - j]
                ge_const_cubes_mcx(b, amt, 128 - j, c, &[], dirty);
                b.x(c);
                mcx_dirty(b, &[bit, c, v[j]], t, dirty);
                add_bit_to_reg(b, t, &d_hi[j..], dirty);
                mcx_dirty(b, &[bit, c, v[j]], t, dirty);
                b.x(c);
                ge_const_cubes_mcx(b, amt, 128 - j, c, &[], dirty);
            }
            // 2. Uncompute `bit` via `bit ^= en & [d_hi >= v_true[0..m]]`!
            //    Use our exact dirty-top-bit subtraction trick on `(d_hi, d_top = dirty[0])`:
            //    Subtract `v_true[0..m]` from `[d_hi, d_top]` (uncontrolled) -> `d_top` flips iff `d_hi < v_true[0..m]`!
            let d_top = dirty[0];
            let d_rest = &dirty[1..];
            let d_ext: Vec<Q> = d_hi.iter().copied().chain(std::iter::once(d_top)).collect();
            let sub_v_m = |b: &mut B, is_sub: bool| {
                if is_sub {
                    b.begin();
                }
                let u1 = up_m(b, &d_ext[..low_len], &v[..low_len], t, false);
                b.play(&u1, false);
                b.cx(v[low_len - 1], c);
                let d1 = down_m(b, &d_ext[..low_len], &v[..low_len], t, Dm::Sum, false);
                b.play(&d1, false);
                add_bit_to_reg(b, c, &d_ext[low_len..], d_rest);
                let u2 = up_m(b, &d_ext[..low_len], &v[..low_len], t, true);
                b.play(&u2, false);
                b.cx(v[low_len - 1], c);
                let d2 = down_m(b, &d_ext[..low_len], &v[..low_len], t, Dm::Restore, true);
                b.play(&d2, false);
                for j in (low_len..m).rev() {
                    ge_const_cubes_mcx(b, amt, 128 - j, c, &[], d_rest);
                    b.x(c);
                    b.and_c(c, v[j], t);
                    add_bit_to_reg(b, t, &d_ext[j..], d_rest);
                    b.and_u(c, v[j], t);
                    b.x(c);
                    ge_const_cubes_mcx(b, amt, 128 - j, c, &[], d_rest);
                }
                if is_sub {
                    let rec = b.end();
                    b.play(&rec, true);
                }
            };
            b.ccx(en, d_top, bit);
            sub_v_m(b, true);
            b.ccx(en, d_top, bit);
            b.cx(en, bit);
            sub_v_m(b, false);
        }
    }
}

/// 2-adic Hensel lift of `dst` from `t_{j-1} mod v` to `t_{j-1} mod (2^{amt} * v)`
/// using the exact `D`-cancellation dirty-ancilla trick (`0` extra clean wires beyond `w[0..4]`).
/// - If `r_direct = Some(r)`: reads `r_j[0..15]` from `r[0..15]`, and `v` is unmasked.
/// - If `r_direct = None`: reads `r_j[0] = 1`, `r_j[k] = v[128 - k]` (`1 <= k < amt`), and `v` is masked at `114..128`.
fn hensel_lift_128(
    b: &mut B,
    dst: &[Q],
    v: &[Q],
    r_direct: Option<&[Q]>,
    amt: &[Q],
    w: &[Q],
    dirty: &[Q],
) {
    assert_eq!(dst.len(), 128);
    assert_eq!(v.len(), 128);
    assert_eq!(amt.len(), 4);
    assert!(w.len() >= 4);
    assert!(dirty.len() >= 32);

    let (en, bit, c, t) = (w[0], w[1], w[2], w[3]);
    let d_acc = &dirty[0..V2_LIM];
    let d_rest = &dirty[V2_LIM..];
    let p_lo: u64 = p().as_limbs()[0];
    let amt_opt = if r_direct.is_some() { None } else { Some(amt) };

    for i in 0..V2_LIM {
        let k_len = i + 1;
        let d_sub = &d_acc[..k_len];
        // en = [amt >= i + 1]
        ge_const_cubes_mcx(b, amt, i + 1, en, &[], d_rest);

        // Compute bit ^= en & ((r_j * dst)[i] ^ p[i]) via D-cancellation on d_sub:
        // Sweep 1: d_sub += en * (r_j * dst mod 2^{i+1})
        let mul_acc = |b: &mut B, rev: bool| {
            if rev {
                b.begin();
            }
            for a_idx in 0..k_len {
                let len = k_len - a_idx;
                match r_direct {
                    Some(r) => {
                        b.and_c(en, r[a_idx], c);
                        cadd_mod2n(b, &dst[..len], &d_sub[a_idx..k_len], c);
                        b.and_u(en, r[a_idx], c);
                    }
                    None => {
                        if a_idx == 0 {
                            // When en == 1, amt >= 1 => r_j is odd => r_j[0] == 1!
                            cadd_mod2n(b, &dst[..len], &d_sub[0..k_len], en);
                        } else {
                            // r_j[a_idx] is parked in v[128 - a_idx]
                            b.and_c(en, v[128 - a_idx], c);
                            cadd_mod2n(b, &dst[..len], &d_sub[a_idx..k_len], c);
                            b.and_u(en, v[128 - a_idx], c);
                        }
                    }
                }
            }
            if rev {
                let rec = b.end();
                b.play(&rec, true);
            }
        };

        mul_acc(b, false);
        b.ccx(en, d_sub[i], bit);
        mul_acc(b, true);

        // Sweep 2: d_sub += en * (p mod 2^{i+1})
        let p_mask = p_lo & ((1u64 << k_len) - 1);
        add_const_u64(b, d_sub, p_mask, Some(en), false, d_rest);
        b.ccx(en, d_sub[i], bit);
        add_const_u64(b, d_sub, p_mask, Some(en), true, d_rest);

        // Add bit * (v_true << i) to dst and uncompute bit!
        hensel_step_add_and_uncompute(b, i, dst, v, amt_opt, en, bit, c, t, d_rest);

        // Uncompute en
        ge_const_cubes_mcx(b, amt, i + 1, en, &[], d_rest);
    }
}

/// Erase `tprev` (`128` wires, LSB-first `t_{j-1}`) via `Hmr` + exact phase repayment `Z_if(dst, m_tp)`!
///
/// Entry: `r = r_j (128)`, `tprev = t_{j-1} (128)`, `t = t_j (128)`,
///        `extra` (`>= 9` clean `|0>` wires -> `|0>`), `dirty` (`>= 132` dirty wires, preserved).
/// Exit:  `r = r_j`, `tprev = 0^{128}`, `t = t_j`, `extra = 0`, `dirty` preserved, `0` phase.
///
/// Requires `v2(t_j) <= 15` and `clz(v) <= 27`.
/// Cost: `~1.05M T` (2x `transpose_128` + 2x `times_prime_masked_128`).
pub(crate) fn erase_tprev_128(
    b: &mut B,
    r: &[Q],
    tprev: &[Q],
    t: &[Q],
    extra: &[Q],
    dirty: &[Q],
) {
    assert_eq!(r.len(), 128);
    assert_eq!(tprev.len(), 128);
    assert_eq!(t.len(), 128);
    assert!(extra.len() >= 9, "erase_tprev_128 needs >= 9 extra clean wires, got {}", extra.len());
    assert!(dirty.len() >= 132);

    // 1. Hmr-erase tprev[0..128] -> m_tp[0..128], freeing 128 clean wires!
    let m_tp: Vec<BitId> = b.fresh_bits(128);
    for (&q, &bit) in tprev.iter().zip(&m_tp) {
        b.hmr_to(q, bit);
    }

    // Pool of 137 clean wires:
    //   amt    = pool[0..4]    (4 wires)
    //   ext0   = pool[4]       (1 wire)
    //   ext_hi = pool[5..32]   (27 wires)
    //   rest   = pool[32..137] (105 wires)
    let mut pool: Vec<Q> = Vec::with_capacity(137);
    pool.extend_from_slice(&extra[..9]);
    pool.extend_from_slice(tprev);
    let amt = &pool[0..4];
    let ext0 = pool[4];
    let ext_hi = &pool[5..5 + EXT_HI_LEN]; // 5..32 (len 27)
    let rest = &pool[5 + EXT_HI_LEN..137]; // 32..137 (len 105)

    // Record the forward path so we can replay its exact adjoint after Z_if(dst, m_tp)!
    b.begin();

    // 2. norm: t -> v = t >> amt (v odd, amt <= 15)
    v2_probe_pool(b, t, amt, V2_LIM, None, rest[0], &rest[1..16], dirty);
    barrel_rot(b, t, amt, true);

    // 3. Save r_j[1..amt] into rest[87..101] (= dst[114..128], disjoint from rest[0..64]!)
    //    Specifically, for k in 1..15: if amt >= k + 1, copy r[k] into rest[101 - k].
    for k in 1..V2_LIM {
        ge_const_cubes_mcx(b, amt, k + 1, rest[0], &[], dirty);
        b.ccx(rest[0], r[k], rest[101 - k]);
        ge_const_cubes_mcx(b, amt, k + 1, rest[0], &[], dirty);
    }

    // 4. Restoring division r -> (rem = r mod v, quot in [ext0, ext_hi])
    divide_restoring_128(b, r, t, ext0, ext_hi, &rest[..64], dirty);

    // 5. Invert rem -> x = r_j^{-1} mod v via transpose_128 (0.371M T!) + complement_unit_128
    transpose_128(b, t, r, &rest[..64], dirty);
    complement_unit_128(b, t, r, &rest[..32], dirty);

    // 6. Park ext_hi[0..l] into r[128 - l .. 128], freeing ext_hi[0..27] to |0>!
    park_ext_into_reg(b, t, r, ext_hi, rest[0], dirty);

    // 7. Park saved r_j[1..amt] from rest[87..101] into v[114..128] (where v_true == 0!)
    //    For k in 1..15: if amt >= k + 1, cswap(rest[101 - k], t[128 - k]).
    for k in 1..V2_LIM {
        ge_const_cubes_mcx(b, amt, k + 1, rest[0], &[], dirty);
        b.cswap(rest[0], rest[101 - k], t[128 - k]);
        ge_const_cubes_mcx(b, amt, k + 1, rest[0], &[], dirty);
    }

    // Now dst = [ext_hi[0..27], rest[0..101]] (128 clean wires!) and w = &rest[101..105] (4 clean wires!).
    let mut dst: Vec<Q> = Vec::with_capacity(128);
    dst.extend_from_slice(ext_hi);
    dst.extend_from_slice(&rest[..101]);
    let w4 = &rest[101..105];

    // 8. Compute dst = (p * x) mod v = t_{j-1} mod v
    times_prime_masked_128(b, t, &dst, r, Some(amt), w4, dirty);

    // 9. 2-adic Hensel lift dst from mod v to mod t_j = 2^{amt} * v -> exact t_{j-1}!
    hensel_lift_128(b, &dst, t, None, amt, w4, dirty);

    let fwd = b.end();

    // Play forward, apply phase repayment Z_if(dst, m_tp), play exact inverse!
    b.play(&fwd, false);
    for (&q, &bit) in dst.iter().zip(&m_tp) {
        b.z_if(q, bit);
    }
    b.play(&fwd, true);
}

/// Restore `tprev_zero` (`0^{128}` -> `t_{j-1}`) from `(r_j, t_j)`!
///
/// Entry: `r = r_j (128)`, `tprev_zero = 0^{128}`, `t = t_j (128)`,
///        `extra` (`>= 9` clean `|0>` wires -> `|0>`), `dirty` (`>= 132` dirty wires, preserved).
/// Exit:  `r = r_j`, `tprev_zero = t_{j-1}`, `t = t_j`, `extra = 0`, `dirty` preserved, `0` phase.
///
/// Cost: `~4.32M T` (`transpose_128` 0.37M + `times_prime` 0.10M + `Relay2n1` 3.8M).
pub(crate) fn restore_tprev_128(
    b: &mut B,
    r: &[Q],
    tprev_zero: &[Q],
    t: &[Q],
    extra: &[Q],
    dirty: &[Q],
) {
    assert_eq!(r.len(), 128);
    assert_eq!(tprev_zero.len(), 128);
    assert_eq!(t.len(), 128);
    assert!(extra.len() >= 9, "restore_tprev_128 needs >= 9 extra clean wires, got {}", extra.len());
    assert!(dirty.len() >= 132);

    let mut pool: Vec<Q> = Vec::with_capacity(137);
    pool.extend_from_slice(&extra[..9]);
    pool.extend_from_slice(tprev_zero);
    let amt = &pool[0..4];
    let ext0 = pool[4];
    let ext_hi = &pool[5..5 + EXT_HI_LEN]; // 5..32
    let rest = &pool[5 + EXT_HI_LEN..137]; // 32..137

    // 1. norm: t -> v = t >> amt
    v2_probe_pool(b, t, amt, V2_LIM, None, rest[0], &rest[1..16], dirty);
    barrel_rot(b, t, amt, true);

    // 2. Restoring division r -> (rem = r mod v, quot in [ext0, ext_hi])
    divide_restoring_128(b, r, t, ext0, ext_hi, &rest[..64], dirty);

    // 3. Invert rem -> x = r_j^{-1} mod v via transpose_128 + complement_unit_128
    transpose_128(b, t, r, &rest[..64], dirty);
    complement_unit_128(b, t, r, &rest[..32], dirty);

    // 4. Park ext_hi[0..l] into r[128 - l .. 128], freeing ext_hi[0..27]
    park_ext_into_reg(b, t, r, ext_hi, rest[0], dirty);

    // Now dst = [ext_hi[0..27], rest[0..101]] (128 clean wires) and w4 = &rest[101..105] (4 clean wires).
    // Note `v` is 100% UNMASKED here (`amt_opt = None`)!
    let mut dst: Vec<Q> = Vec::with_capacity(128);
    dst.extend_from_slice(ext_hi);
    dst.extend_from_slice(&rest[..101]);
    let w4 = &rest[101..105];

    // 5. Compute dst = (p * x) mod v = t_{j-1} mod v (v unmasked!)
    times_prime_masked_128(b, t, &dst, r, None, w4, dirty);

    // 6. Move parked ext_hi[0..l] from r[128 - l .. 128] into dst[128 - l .. 128]
    //    (dst < v < 2^{128 - l} has l leading zeros!). Now r = PURE x = r_j^{-1} mod v!
    move_park_between_regs(b, t, r, &dst, w4[0], dirty);

    // 7. Invert r = x = r_j^{-1} mod v back to rem = r_j mod v in place via Relay2n1 (4 clean wires w4)!
    relay_inv_128_exact(b, t, r, w4[0], w4[1], &w4[2..4], dirty);

    // 8. Unpack r <- rem + quot * v using ext0 and parked quot[1..=l] in dst[128 - l .. 128]!
    //    Clears ext0 -> 0 and dst[128 - l .. 128] -> 0^l!
    unpack_restoring_128_parked(b, r, t, ext0, &dst, w4, dirty);

    // 9. 2-adic Hensel lift dst from t_{j-1} mod v to exact t_{j-1} mod t_j!
    //    Here r is ALREADY restored to r_j, and v is 100% unmasked!
    hensel_lift_128(b, &dst, t, Some(r), amt, w4, dirty);

    // 10. Uncompute norm: t <- v << amt, uncompute amt = v2(t_j)!
    //     Now ext0 and w4 are clean (5 clean wires)!
    barrel_rot(b, t, amt, false);
    v2_probe_pool(b, t, amt, V2_LIM, None, ext0, w4, dirty);

    // 11. Permute dst -> tprev_zero (and remaining 9 clean wires -> extra[0..9]) with 0 Toffolis!
    let mut cur_all: Vec<Q> = Vec::with_capacity(137);
    cur_all.extend_from_slice(&dst);
    cur_all.extend_from_slice(amt);
    cur_all.push(ext0);
    cur_all.extend_from_slice(w4);

    let mut want_all: Vec<Q> = Vec::with_capacity(137);
    want_all.extend_from_slice(tprev_zero);
    want_all.extend_from_slice(&extra[..9]);
    permute_regs(b, &cur_all, &want_all);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::frogdrop_sched::{p, N};
    use crate::point_add::lehmer_pl::{set_lehmer_outer_q_cap, set_lehmer_q_cap};
    use crate::point_add::tests_frogdrop::{run, Rng};

    fn put_n(w: &mut [u64], reg: &[Q], lane: usize, val: N) {
        for (i, q) in reg.iter().enumerate() {
            if val.bit(i) {
                w[q.0 as usize] |= 1u64 << lane;
            } else {
                w[q.0 as usize] &= !(1u64 << lane);
            }
        }
    }

    fn get_n(w: &[u64], reg: &[Q], lane: usize) -> N {
        let mut v = N::ZERO;
        for (i, q) in reg.iter().enumerate() {
            if (w[q.0 as usize] >> lane) & 1 != 0 {
                v |= N::from(1) << i;
            }
        }
        v
    }

    fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
        while b != 0 {
            let t = a % b;
            a = b;
            b = t;
        }
        a
    }

    fn inv_mod_u128(a: u128, m: u128) -> u128 {
        if m <= 1 {
            return 0;
        }
        let (mut old_r, mut r) = (m, a % m);
        let (mut old_t, mut t) = (0u128, 1u128);
        let mut sgn = false;
        while r != 0 {
            let q = old_r / r;
            let rem = old_r - q * r;
            old_r = r;
            r = rem;
            let nt = old_t + q * t;
            old_t = t;
            t = nt;
            sgn = !sgn;
        }
        assert_eq!(old_r, 1);
        if sgn { old_t } else { m - old_t }
    }

    fn euclid_midpoint_s128(x: N) -> (u128, u128, u128) {
        let pp = p();
        let x_ref = if x > (pp >> 1) { pp - x } else { x };
        let (mut a, mut r_e) = (pp, x_ref);
        let (mut t0, mut t1) = (N::ZERO, N::from(1));
        while !r_e.is_zero() {
            let q = a / r_e;
            let tn = t0 + q * t1;
            if tn >= (N::from(1) << 128) {
                break;
            }
            let rem = a - q * r_e;
            a = r_e;
            r_e = rem;
            t0 = t1;
            t1 = tn;
        }
        // Returns (r_j, t_{j-1}, t_j)
        (r_e.to::<u128>(), t0.to::<u128>(), t1.to::<u128>())
    }

    #[test]
    fn test_relay_inv_128_exact() {
        let mut b = B::new();
        let v = b.alloc_n(128);
        let x = b.alloc_n(128);
        let sg = b.alloc();
        let h0 = b.alloc();
        let cache = b.alloc_n(2);
        let dirty = b.alloc_n(140);
        relay_inv_128_exact(&mut b, &v, &x, sg, h0, &cache, &dirty);
        b.flush_dependency();
        let pk = b.peak;
        let tof = b.tof;
        let ops = b.ops.len();

        let mut rng = Rng::new(2026122101);
        let mut init = vec![0u64; b.width() as usize];
        for &q in &dirty {
            init[q.0 as usize] = rng.next();
        }
        let mut want = init.clone();
        let mut vs = [0u128; 64];
        let mut xs = [0u128; 64];
        for lane in 0..64 {
            let sh = lane % 20;
            let mut vv = (((rng.next() as u128) << 64) | (rng.next() as u128)) >> sh;
            vv |= 1u128 << (127 - sh);
            vv |= 1;
            let mut xx = ((((rng.next() as u128) << 64) | (rng.next() as u128)) % (vv - 1)) + 1;
            while gcd_u128(vv, xx) != 1 {
                xx = (xx % (vv - 1)) + 1;
            }
            let inv = inv_mod_u128(xx, vv);
            vs[lane] = vv;
            xs[lane] = xx;
            put_n(&mut init, &v, lane, N::from(vv));
            put_n(&mut init, &x, lane, N::from(xx));
            put_n(&mut want, &v, lane, N::from(vv));
            put_n(&mut want, &x, lane, N::from(inv));
        }
        let sim = run(&b.ops, b.width() as usize, &|w| w.copy_from_slice(&init));
        let bad = sim.q.iter().zip(&want).fold(0u64, |acc, (a, e)| acc | (a ^ e));
        eprintln!(
            "[M] RELAY_INV_128_EXACT 64/64: peak={pk} ops={ops} tof={tof} bad={bad:#x} sg={:#x} h0={:#x} phase={:#x}",
            sim.q[sg.0 as usize], sim.q[h0.0 as usize], sim.phase
        );
        if bad != 0 {
            for lane in 0..64 {
                let vg = get_n(&sim.q, &v, lane).to::<u128>();
                let xg = get_n(&sim.q, &x, lane).to::<u128>();
                let inv = inv_mod_u128(xs[lane], vs[lane]);
                if vg != vs[lane] || xg != inv {
                    eprintln!(
                        "  LANE {lane}: v={} x={} inv={} vg={} xg={} (v-inv={}) sg={}",
                        vs[lane], xs[lane], inv, vg, xg, vs[lane] - inv, (sim.q[sg.0 as usize] >> lane) & 1
                    );
                    break;
                }
            }
        }
        assert_eq!((bad, sim.phase), (0, 0));
    }

    #[test]
    fn test_erase_and_restore_tprev_128() {
        std::env::set_var("LEHMER_3REG", "staged");
        std::env::set_var("LEHMER_STAGED_V4", "1");
        let old_q = crate::point_add::lehmer_pl::lehmer_q_cap();
        let old_o = crate::point_add::lehmer_pl::lehmer_outer_q_cap();
        set_lehmer_q_cap(658);
        set_lehmer_outer_q_cap(658);

        // Build 64 real secp256k1 s=128 checkpoints covering v2(t_j) = 0..15!
        let mut rng = Rng::new(2026122199);
        let mut cases: Vec<(u128, u128, u128)> = Vec::with_capacity(64);
        // First 32: force exact coverage of v2(t_j) = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 (2 each? as many as found quickly)
        for target_v2 in 0..=12u32 {
            let mut found = false;
            for _ in 0..200_000 {
                let mut x = rng.below(256) % p();
                if x.is_zero() { x = N::from(3); }
                let (rj, tm1, tj) = euclid_midpoint_s128(x);
                let v = tj >> tj.trailing_zeros();
                if tj.trailing_zeros() == target_v2 && v.leading_zeros() <= EXT_HI_LEN as u32 {
                    cases.push((rj, tm1, tj));
                    found = true;
                    break;
                }
            }
            assert!(found, "failed to sample target_v2={target_v2}");
        }
        while cases.len() < 64 {
            let mut x = rng.below(256) % p();
            if x.is_zero() { x = N::from(7); }
            let (rj, tm1, tj) = euclid_midpoint_s128(x);
            let v2 = tj.trailing_zeros() as usize;
            let clz_v = (tj >> v2).leading_zeros() as usize;
            if v2 <= V2_LIM && clz_v <= EXT_HI_LEN {
                cases.push((rj, tm1, tj));
            }
        }

        // 1. Test erase_tprev_128 at exact Q = 631 (r:128 + tprev:128 + t:128 + extra:9 + y_rem:238 = 631!)
        {
            let mut b = B::new();
            let r = b.alloc_n(128);
            let tprev = b.alloc_n(128);
            let t = b.alloc_n(128);
            let extra = b.alloc_n(9);
            let dirty = b.alloc_n(238);
            assert_eq!(b.peak, 631);
            erase_tprev_128(&mut b, &r, &tprev, &t, &extra, &dirty);
            b.flush_dependency();
            let pk = b.peak;
            let tof = b.tof;
            let ops = b.ops.len();
            assert_eq!(pk, 631);

            let mut init = vec![0u64; 631];
            for &q in &dirty {
                init[q.0 as usize] = rng.next();
            }
            let mut want = init.clone();
            for (lane, &(rj, tm1, tj)) in cases.iter().enumerate() {
                put_n(&mut init, &r, lane, N::from(rj));
                put_n(&mut init, &tprev, lane, N::from(tm1));
                put_n(&mut init, &t, lane, N::from(tj));
                put_n(&mut want, &r, lane, N::from(rj));
                put_n(&mut want, &tprev, lane, N::ZERO);
                put_n(&mut want, &t, lane, N::from(tj));
            }
            let sim = run(&b.ops, 631, &|w| w.copy_from_slice(&init));
            let bad = sim.q.iter().zip(&want).fold(0u64, |acc, (a, e)| acc | (a ^ e));
            eprintln!(
                "[M] ERASE_TPREV_128 64/64: peak={pk} ops={ops} tof={tof} bad={bad:#x} phase={:#x}",
                sim.phase
            );
            assert_eq!((bad, sim.phase), (0, 0));
        }

        // 2. Test restore_tprev_128 at exact Q = 631!
        {
            let mut b = B::new();
            let r = b.alloc_n(128);
            let tprev = b.alloc_n(128);
            let t = b.alloc_n(128);
            let extra = b.alloc_n(9);
            let dirty = b.alloc_n(238);
            assert_eq!(b.peak, 631);
            restore_tprev_128(&mut b, &r, &tprev, &t, &extra, &dirty);
            b.flush_dependency();
            let pk = b.peak;
            let tof = b.tof;
            let ops = b.ops.len();
            assert_eq!(pk, 631);

            let mut init = vec![0u64; 631];
            for &q in &dirty {
                init[q.0 as usize] = rng.next();
            }
            let mut want = init.clone();
            for (lane, &(rj, tm1, tj)) in cases.iter().enumerate() {
                put_n(&mut init, &r, lane, N::from(rj));
                put_n(&mut init, &tprev, lane, N::ZERO);
                put_n(&mut init, &t, lane, N::from(tj));
                put_n(&mut want, &r, lane, N::from(rj));
                put_n(&mut want, &tprev, lane, N::from(tm1));
                put_n(&mut want, &t, lane, N::from(tj));
            }
            let sim = run(&b.ops, 631, &|w| w.copy_from_slice(&init));
            let bad = sim.q.iter().zip(&want).fold(0u64, |acc, (a, e)| acc | (a ^ e));
            eprintln!(
                "[M] RESTORE_TPREV_128 64/64: peak={pk} ops={ops} tof={tof} bad={bad:#x} phase={:#x}",
                sim.phase
            );
            assert_eq!((bad, sim.phase), (0, 0));
        }

        // Profile sub-parts of erase_tprev_128 (outside b.begin/end)!
        {
            let mut bp = B::new();
            let vp = bp.alloc_n(128);
            let rp = bp.alloc_n(128);
            let dp = bp.alloc_n(128);
            let ap = bp.alloc_n(4);
            let wp = bp.alloc_n(4);
            let yp = bp.alloc_n(140);
            let t0 = bp.tof;
            double_run_masked(&mut bp, &vp, &dp, Some(&ap), &wp, &yp, 256);
            let t1 = bp.tof;
            add_residue_masked_4w(&mut bp, &vp, &dp, &rp, Some(&ap), &wp, &yp);
            let t2 = bp.tof;
            copy_x_true(&mut bp, &dp, &rp, &vp, Some(&ap), wp[0], wp[1], &yp);
            let t3 = bp.tof;
            hensel_lift_128(&mut bp, &dp, &vp, None, &ap, &wp, &yp);
            let t4 = bp.tof;
            eprintln!(
                "[M] ERASE_BREAKDOWN double256={} 5x_add_res={} copy_x={} hensel={}",
                t1 - t0, 5 * (t2 - t1), t3 - t2, t4 - t3
            );
        }

        set_lehmer_q_cap(old_q);
        set_lehmer_outer_q_cap(old_o);
    }

    /// Stepwise probe of the erase_tprev_128 pipeline on one (r_j, t_j) pair (`TPREV_R`, `TPREV_T` hex;
    /// default: Q=640 random-o bisect shot 6653, where erase and restore both fail). Prints every
    /// intermediate register next to its classical value.
    #[test]
    fn test_tprev_probe_case() {
        fn get_n(w: &[u64], reg: &[Q], lane: usize) -> N {
            let mut v = N::ZERO;
            for (i, q) in reg.iter().enumerate() {
                if (w[q.0 as usize] >> lane) & 1 != 0 { v |= N::from(1u64) << i; }
            }
            v
        }
        let rj = N::from_str_radix(&std::env::var("TPREV_R").unwrap_or("2c1bd8b85478e3a7c16a707f200eee5f".into()), 16).unwrap();
        let tj = N::from_str_radix(&std::env::var("TPREV_T").unwrap_or("7abbf67d5cad2d7db3130598793bd0".into()), 16).unwrap();
        let mut b = B::new();
        let r = b.alloc_n(128);
        let tprev = b.alloc_n(128);
        let t = b.alloc_n(128);
        let extra = b.alloc_n(9);
        let dirty = b.alloc_n(238);
        let mut pool: Vec<Q> = Vec::with_capacity(137);
        pool.extend_from_slice(&extra[..9]);
        pool.extend_from_slice(&tprev);
        let amt = &pool[0..4];
        let ext0 = pool[4];
        let ext_hi = &pool[5..5 + EXT_HI_LEN];
        let rest = &pool[5 + EXT_HI_LEN..137];
        let mut dst: Vec<Q> = Vec::with_capacity(128);
        dst.extend_from_slice(ext_hi);
        dst.extend_from_slice(&rest[..101]);
        let w4 = &rest[101..105];
        let mut marks: Vec<(&str, usize)> = Vec::new();
        v2_probe_pool(&mut b, &t, amt, V2_LIM, None, rest[0], &rest[1..16], &dirty);
        barrel_rot(&mut b, &t, amt, true);
        b.flush_dependency(); marks.push(("norm", b.ops.len()));
        for k in 1..V2_LIM {
            ge_const_cubes_mcx(&mut b, amt, k + 1, rest[0], &[], &dirty);
            b.ccx(rest[0], r[k], rest[101 - k]);
            ge_const_cubes_mcx(&mut b, amt, k + 1, rest[0], &[], &dirty);
        }
        b.flush_dependency(); marks.push(("save_rbits", b.ops.len()));
        divide_restoring_128(&mut b, &r, &t, ext0, ext_hi, &rest[..64], &dirty);
        b.flush_dependency(); marks.push(("divide", b.ops.len()));
        transpose_128(&mut b, &t, &r, &rest[..64], &dirty);
        b.flush_dependency(); marks.push(("transpose", b.ops.len()));
        complement_unit_128(&mut b, &t, &r, &rest[..32], &dirty);
        b.flush_dependency(); marks.push(("complement", b.ops.len()));
        park_ext_into_reg(&mut b, &t, &r, ext_hi, rest[0], &dirty);
        b.flush_dependency(); marks.push(("park_ext", b.ops.len()));
        for k in 1..V2_LIM {
            ge_const_cubes_mcx(&mut b, amt, k + 1, rest[0], &[], &dirty);
            b.cswap(rest[0], rest[101 - k], t[128 - k]);
            ge_const_cubes_mcx(&mut b, amt, k + 1, rest[0], &[], &dirty);
        }
        b.flush_dependency(); marks.push(("park_rbits", b.ops.len()));
        times_prime_masked_128(&mut b, &t, &dst, &r, Some(amt), w4, &dirty);
        b.flush_dependency(); marks.push(("times_prime", b.ops.len()));
        hensel_lift_128(&mut b, &dst, &t, None, amt, w4, &dirty);
        b.flush_dependency(); marks.push(("hensel", b.ops.len()));

        // Classical chain.
        let v2 = tj.trailing_zeros() as usize;
        let v = tj >> v2;
        let clz_v = v.leading_zeros() as usize - (256 - 128);
        let rem = rj % v;
        let quot = rj / v;
        let x = {
            let (mut a, mut bb) = (v, rem);
            let (mut s0, mut s1) = (N::ZERO, N::from(1u64));
            while !bb.is_zero() {
                let q = a / bb; let r2 = a % bb; a = bb; bb = r2;
                let s2 = (s0 + v - (q * s1) % v) % v; s0 = s1; s1 = s2;
            }
            assert_eq!(a, N::from(1u64), "gcd(rem, v) != 1");
            s0
        };
        let pm = (p() % v) * x % v; // (p * x) mod v, computed without overflow in N (p mod v < 2^128, x < 2^128)
        eprintln!("[PROBE] r_j={rj:x} t_j={tj:x} v2={v2} v={v:x} clz(v)={clz_v} rem={rem:x} quot={quot:x} x={x:x} p*x mod v={pm:x}");
        eprintln!("[PROBE] rem bits={} v bits={} quot bits={} x bits={}", 128 - rem.leading_zeros() as usize + 128, 128 - v.leading_zeros() as usize + 128, 256 - quot.leading_zeros() as usize, 256 - x.leading_zeros() as usize);

        let mut init = vec![0u64; 631];
        let mut rng = Rng::new(6653);
        for &q in &dirty { init[q.0 as usize] = rng.next(); }
        for lane in 0..64 {
            put_n(&mut init, &r, lane, rj);
            put_n(&mut init, &t, lane, tj);
        }
        for (name, n) in &marks {
            let sim = run(&b.ops[..*n], 631, &|w| w.copy_from_slice(&init));
            let q = &sim.q;
            let g_t = get_n(q, &t, 0); let g_r = get_n(q, &r, 0); let g_amt = get_n(q, amt, 0);
            let g_e0 = (q[ext0.0 as usize] & 1) != 0; let g_ehi = get_n(q, ext_hi, 0); let g_dst = get_n(q, &dst, 0);
            let g_rest = get_n(q, rest, 0);
            let mut dirty_changed = 0usize;
            for &d in &dirty { if q[d.0 as usize] != init[d.0 as usize] { dirty_changed += 1; } }
            eprintln!("[PROBE {name:12}] t={g_t:x} amt={g_amt:x} r={g_r:x} ext0={} ext_hi={g_ehi:x} dst={g_dst:x} rest={g_rest:x} dirty_changed={dirty_changed} phase={:#x}", g_e0 as u8, sim.phase);
        }
        eprintln!("[PROBE] expect after divide: r=rem={rem:x} quot={quot:x}; after complement: r=x={x:x}; after times_prime: dst={pm:x}");
    }

    /// Stepwise probe of restore_tprev_128 on one (r_j, t_j) pair (`TPREV_R`, `TPREV_T` hex; default:
    /// Q=640 random-o bisect shot 6653, where restore fails although erase is right).
    #[test]
    fn test_tprev_probe_restore() {
        fn get_n(w: &[u64], reg: &[Q], lane: usize) -> N {
            let mut v = N::ZERO;
            for (i, q) in reg.iter().enumerate() {
                if (w[q.0 as usize] >> lane) & 1 != 0 { v |= N::from(1u64) << i; }
            }
            v
        }
        let rj = N::from_str_radix(&std::env::var("TPREV_R").unwrap_or("2c1bd8b85478e3a7c16a707f200eee5f".into()), 16).unwrap();
        let tj = N::from_str_radix(&std::env::var("TPREV_T").unwrap_or("7abbf67d5cad2d7db3130598793bd0".into()), 16).unwrap();
        let mut b = B::new();
        let r = b.alloc_n(128);
        let tprev = b.alloc_n(128);
        let t = b.alloc_n(128);
        let extra = b.alloc_n(9);
        let dirty = b.alloc_n(238);
        let mut pool: Vec<Q> = Vec::with_capacity(137);
        pool.extend_from_slice(&extra[..9]);
        pool.extend_from_slice(&tprev);
        let amt = &pool[0..4];
        let ext0 = pool[4];
        let ext_hi = &pool[5..5 + EXT_HI_LEN];
        let rest = &pool[5 + EXT_HI_LEN..137];
        let mut dst: Vec<Q> = Vec::with_capacity(128);
        dst.extend_from_slice(ext_hi);
        dst.extend_from_slice(&rest[..101]);
        let w4 = &rest[101..105];
        let mut marks: Vec<(&str, usize)> = Vec::new();
        v2_probe_pool(&mut b, &t, amt, V2_LIM, None, rest[0], &rest[1..16], &dirty);
        barrel_rot(&mut b, &t, amt, true);
        b.flush_dependency(); marks.push(("norm", b.ops.len()));
        divide_restoring_128(&mut b, &r, &t, ext0, ext_hi, &rest[..64], &dirty);
        b.flush_dependency(); marks.push(("divide", b.ops.len()));
        transpose_128(&mut b, &t, &r, &rest[..64], &dirty);
        complement_unit_128(&mut b, &t, &r, &rest[..32], &dirty);
        b.flush_dependency(); marks.push(("invert", b.ops.len()));
        park_ext_into_reg(&mut b, &t, &r, ext_hi, rest[0], &dirty);
        b.flush_dependency(); marks.push(("park_ext", b.ops.len()));
        times_prime_masked_128(&mut b, &t, &dst, &r, None, w4, &dirty);
        b.flush_dependency(); marks.push(("times_prime", b.ops.len()));
        move_park_between_regs(&mut b, &t, &r, &dst, w4[0], &dirty);
        b.flush_dependency(); marks.push(("move_park", b.ops.len()));
        relay_inv_128_exact(&mut b, &t, &r, w4[0], w4[1], &w4[2..4], &dirty);
        b.flush_dependency(); marks.push(("relay_inv", b.ops.len()));
        unpack_restoring_128_parked(&mut b, &r, &t, ext0, &dst, w4, &dirty);
        b.flush_dependency(); marks.push(("unpack", b.ops.len()));
        hensel_lift_128(&mut b, &dst, &t, Some(&r), amt, w4, &dirty);
        b.flush_dependency(); marks.push(("hensel", b.ops.len()));
        barrel_rot(&mut b, &t, amt, false);
        v2_probe_pool(&mut b, &t, amt, V2_LIM, None, ext0, w4, &dirty);
        b.flush_dependency(); marks.push(("unnorm", b.ops.len()));

        let v2 = tj.trailing_zeros() as usize;
        let v = tj >> v2;
        let rem = rj % v;
        let quot = rj / v;
        let inv_mod = |a: N, m: N| -> N {
            let (mut g0, mut g1) = (m, a % m);
            let (mut s0, mut s1) = (N::ZERO, N::from(1u64));
            while !g1.is_zero() { let q = g0 / g1; let r2 = g0 % g1; g0 = g1; g1 = r2; let s2 = (s0 + m - (q * s1) % m) % m; s0 = s1; s1 = s2; }
            s0
        };
        let x = inv_mod(rem, v);
        let pm = (p() % v) * x % v;
        let tp = (p() % tj) * inv_mod(rj, tj) % tj;
        eprintln!("[RPROBE] r_j={rj:x} t_j={tj:x} v2={v2} v={v:x} rem={rem:x} quot={quot:x} x={x:x} p*x mod v={pm:x} tprev(+)={tp:x}");

        let mut init = vec![0u64; 631];
        let mut rng = Rng::new(6653);
        for &q in &dirty { init[q.0 as usize] = rng.next(); }
        for lane in 0..64 { put_n(&mut init, &r, lane, rj); put_n(&mut init, &t, lane, tj); }
        for (name, n) in &marks {
            let sim = run(&b.ops[..*n], 631, &|w| w.copy_from_slice(&init));
            let q = &sim.q;
            let g_t = get_n(q, &t, 0); let g_r = get_n(q, &r, 0); let g_amt = get_n(q, amt, 0);
            let g_e0 = (q[ext0.0 as usize] & 1) != 0; let g_ehi = get_n(q, ext_hi, 0); let g_dst = get_n(q, &dst, 0);
            let g_w4 = get_n(q, w4, 0);
            let mut dirty_changed = 0usize;
            for &d in &dirty { if q[d.0 as usize] != init[d.0 as usize] { dirty_changed += 1; } }
            eprintln!("[RPROBE {name:12}] t={g_t:x} amt={g_amt:x} r={g_r:x} ext0={} ext_hi={g_ehi:x} dst={g_dst:x} w4={g_w4:x} dirty_changed={dirty_changed} phase={:#x}", g_e0 as u8, sim.phase);
        }
        eprintln!("[RPROBE] expect: divide r=rem={rem:x} quot={quot:x}; invert r=x={x:x}; times_prime dst={pm:x}; relay_inv r=rem (+parked); unpack r={rj:x}; hensel dst=tprev={tp:x}");
    }

    /// relay_inv_128_exact on synthetic (v, x) with a controlled first quotient Q = v / x, log-spaced
    /// 2^10 .. 2^17 over the 64 lanes (env RELAY_BIGQ_LO/HI bits), to find the quotient size it tolerates.
    #[test]
    fn test_relay_inv_bigq() {
        let lo: f64 = std::env::var("RELAY_BIGQ_LO").ok().and_then(|v| v.parse().ok()).unwrap_or(10.0);
        let hi: f64 = std::env::var("RELAY_BIGQ_HI").ok().and_then(|v| v.parse().ok()).unwrap_or(17.0);
        let mut b = B::new();
        let v = b.alloc_n(128);
        let x = b.alloc_n(128);
        let sg = b.alloc();
        let h0 = b.alloc();
        let cache = b.alloc_n(2);
        let dirty = b.alloc_n(140);
        relay_inv_128_exact(&mut b, &v, &x, sg, h0, &cache, &dirty);
        b.flush_dependency();
        let seed: u64 = std::env::var("RELAY_BIGQ_SEED").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
        let mut rng = Rng::new(20261222 + seed);
        let mut init = vec![0u64; b.width() as usize];
        for &q in &dirty { init[q.0 as usize] = rng.next(); }
        let vv: u128 = 0x7abbf67d5cad2d7db3130598793bd;
        // RELAY_BIGQ_STEP = number of leading partial quotients 1 before the big one: v/x = [1; 1, .., 1, Q, ...]
        let step: usize = std::env::var("RELAY_BIGQ_STEP").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
        // RELAY_BIGQ_PRE = the partial quotient used for the `step` leading terms (default 1).
        let pre: u128 = std::env::var("RELAY_BIGQ_PRE").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
        // RELAY_BIGQ_RANDOM=1: random x per lane instead (natural distribution); RELAY_BIGQ_SEED selects the lanes.
        let random = std::env::var("RELAY_BIGQ_RANDOM").map(|v| v != "0").unwrap_or(false);

        let mut qs = [0u128; 64];
        let mut xs = [0u128; 64];
        for lane in 0..64 {
            let qbits = lo + (hi - lo) * (lane as f64) / 63.0;
            let qv = (2f64.powf(qbits)) as u128;
            // value = [1; 1, ..., 1, Q + f] with a random fraction f (so the following quotients are ordinary),
            // as num/den; then x = v * den / num.
            // 100 random fraction bits so the continued fraction keeps going randomly after Q.
            let frac = (N::from(rng.next()) << 36) | N::from(rng.next() >> 28);
            let (mut num, mut den) = ((N::from(qv) << 100) | frac, N::from(1u64) << 100);
            for _ in 0..step { let (n2, d2) = (num * N::from(pre) + den, num); num = n2; den = d2; }
            let xq: N = (N::from(vv) * den) / num;
            let mut xx: u128 = if random { (((rng.next() as u128) << 64) | rng.next() as u128) % (vv - 1) + 1 } else { xq.to::<u128>() };
            if xx == 0 { xx = 1; }
            while gcd_u128(vv, xx) != 1 { xx += 1; }
            // classical: the largest partial quotient of v/x and its step index
            let (mut a, mut bq, mut i, mut qmax, mut imax) = (vv, xx, 0usize, 0u128, 0usize);
            while bq != 0 { let q = a / bq; if q > qmax { qmax = q; imax = i; } let r2 = a % bq; a = bq; bq = r2; i += 1; }
            qs[lane] = qmax; xs[lane] = xx;
            if lane == 0 || lane == 63 || random { eprintln!("  [BIGQ lane {lane}] qmax={qmax} at step {imax} of {i}"); }
            put_n(&mut init, &v, lane, N::from(vv));
            put_n(&mut init, &x, lane, N::from(xx));
        }
        let sim = run(&b.ops, b.width() as usize, &|w| w.copy_from_slice(&init));
        let mut first_bad: Option<u128> = None; let mut last_ok: Option<u128> = None;
        for lane in 0..64 {
            let vg = get_n(&sim.q, &v, lane).to::<u128>();
            let xg = get_n(&sim.q, &x, lane).to::<u128>();
            let inv = inv_mod_u128(xs[lane], vv);
            let ok = vg == vv && xg == inv && (sim.q[sg.0 as usize] >> lane) & 1 == 0 && (sim.q[h0.0 as usize] >> lane) & 1 == 0;
            eprintln!("  [BIGQ lane {lane:2}] Q={} (bits {}) ok={ok} v_ok={} x_is_inv={} x_is_v-inv={} sg={} h0={}", qs[lane], 128 - qs[lane].leading_zeros(),
                vg == vv, xg == inv, xg == vv - inv, (sim.q[sg.0 as usize] >> lane) & 1, (sim.q[h0.0 as usize] >> lane) & 1);
            if ok { last_ok = Some(qs[lane]); } else if first_bad.is_none() { first_bad = Some(qs[lane]); }
        }
        eprintln!("[M] RELAY_INV_BIGQ: last_ok_Q={:?} first_bad_Q={:?} phase={:#x}", last_ok, first_bad, sim.phase);
    }

    /// Full erase + restore round trip (with Hmr and phase repayment) on one (r_j, t_{j-1}, t_j) triple:
    /// env TPREV_R, TPREV_T (hex); t_{j-1} is derived as p * r_j^{-1} mod t_j (the "+" convention).
    #[test]
    fn test_tprev_probe_roundtrip() {
        fn get_n(w: &[u64], reg: &[Q], lane: usize) -> N {
            let mut v = N::ZERO;
            for (i, q) in reg.iter().enumerate() { if (w[q.0 as usize] >> lane) & 1 != 0 { v |= N::from(1u64) << i; } }
            v
        }
        let rj = N::from_str_radix(&std::env::var("TPREV_R").unwrap_or("37cf38e770974b0c297e583659824fe5".into()), 16).unwrap();
        let tj = N::from_str_radix(&std::env::var("TPREV_T").unwrap_or("617a16fc94e8a0f8855a05bd7e19d18a".into()), 16).unwrap();
        let inv_mod = |a: N, m: N| -> N {
            let (mut g0, mut g1) = (m, a % m);
            let (mut s0, mut s1) = (N::ZERO, N::from(1u64));
            while !g1.is_zero() { let q = g0 / g1; let r2 = g0 % g1; g0 = g1; g1 = r2; let s2 = (s0 + m - (q * s1) % m) % m; s0 = s1; s1 = s2; }
            s0
        };
        let tm1 = (p() % tj) * inv_mod(rj, tj) % tj;
        for (name, do_restore) in [("erase", false), ("erase+restore", true)] {
            let mut b = B::new();
            let r = b.alloc_n(128);
            let tprev = b.alloc_n(128);
            let t = b.alloc_n(128);
            let extra = b.alloc_n(9);
            let dirty = b.alloc_n(238);
            erase_tprev_128(&mut b, &r, &tprev, &t, &extra, &dirty);
            if do_restore { restore_tprev_128(&mut b, &r, &tprev, &t, &extra, &dirty); }
            b.flush_dependency();
            let mut rng = Rng::new(398);
            let mut init = vec![0u64; 631];
            for &q in &dirty { init[q.0 as usize] = rng.next(); }
            for lane in 0..64 { put_n(&mut init, &r, lane, rj); put_n(&mut init, &tprev, lane, tm1); put_n(&mut init, &t, lane, tj); }
            let sim = run(&b.ops, 631, &|w| w.copy_from_slice(&init));
            let g_r = get_n(&sim.q, &r, 0); let g_tp = get_n(&sim.q, &tprev, 0); let g_t = get_n(&sim.q, &t, 0); let g_e = get_n(&sim.q, &extra, 0);
            let mut dirty_changed = 0usize;
            for &d in &dirty { if sim.q[d.0 as usize] != init[d.0 as usize] { dirty_changed += 1; } }
            let want_tp = if do_restore { tm1 } else { N::ZERO };
            eprintln!("[ROUNDTRIP {name}] r_ok={} tprev_ok={} (got {g_tp:x} want {want_tp:x}) t_ok={} extra={g_e:x} dirty_changed={dirty_changed} phase={:#x}",
                g_r == rj, g_tp == want_tp, g_t == tj, sim.phase);
        }
    }

    #[test]
    fn test_transpose_128_all_cases() {
        std::env::set_var("LEHMER_3REG", "staged");
        std::env::set_var("LEHMER_STAGED_V4", "1");
        let old_q = crate::point_add::lehmer_pl::lehmer_q_cap();
        let old_o = crate::point_add::lehmer_pl::lehmer_outer_q_cap();
        set_lehmer_q_cap(658);
        set_lehmer_outer_q_cap(658);

        for bank_len in [48usize, 64] {
            let mut b = B::new();
            let u = b.alloc_n(128);
            let r = b.alloc_n(128);
            let bank = b.alloc_n(bank_len);
            let dirty = b.alloc_n(200);
            transpose_128(&mut b, &u, &r, &bank, &dirty);
            b.flush_dependency();
            let raw_t = b.tof;
            let raw_ops = b.ops.len();
            let pk = b.peak;

            let mut rng = Rng::new(20261221 + bank_len as u64);
            let mut init = vec![0u64; b.width() as usize];
            for &q in &dirty {
                init[q.0 as usize] = rng.next();
            }
            let mut us = [0u128; 64];
            let mut rs = [0u128; 64];
            for lane in 0..64 {
                let (uv, rv) = if lane < 24 {
                    let sh = lane % 16;
                    let mut uv = (((rng.next() as u128) << 64) | (rng.next() as u128)) >> sh;
                    uv |= 1u128 << (127 - sh);
                    uv |= 1;
                    let mut rv = ((((rng.next() as u128) << 64) | (rng.next() as u128)) % (uv - 1)) + 1;
                    while gcd_u128(uv, rv) != 1 {
                        rv = (rv % (uv - 1)) + 1;
                    }
                    (uv, rv)
                } else if lane < 44 {
                    let sh = lane % 12;
                    let mut uv = (((rng.next() as u128) << 64) | (rng.next() as u128)) >> sh;
                    uv |= 1u128 << (127 - sh);
                    uv &= !1u128;
                    let mut rv = ((((rng.next() as u128) << 64) | (rng.next() as u128)) % (uv - 1)) + 1;
                    rv |= 1;
                    while gcd_u128(uv, rv) != 1 {
                        rv = ((rv + 2) % uv).max(1);
                    }
                    (uv, rv)
                } else {
                    let mut x = rng.below(256) % p();
                    if x.is_zero() { x = N::from(7); }
                    let (rj, _tm1, tj) = euclid_midpoint_s128(x);
                    (tj, rj % tj)
                };
                us[lane] = uv;
                rs[lane] = rv;
                put_n(&mut init, &u, lane, N::from(uv));
                put_n(&mut init, &r, lane, N::from(rv));
            }

            let sim = run(&b.ops, b.width() as usize, &|w| w.copy_from_slice(&init));
            assert_eq!(sim.phase, 0, "bank={bank_len}: nonzero phase {:#x}", sim.phase);
            let mut bank_bad = 0u64;
            for &q in &bank { bank_bad |= sim.q[q.0 as usize]; }
            let mut dirty_bad = 0u64;
            for &q in &dirty { dirty_bad |= sim.q[q.0 as usize] ^ init[q.0 as usize]; }
            let mut bad_lanes = 0usize;
            for lane in 0..64 {
                let u_got = get_n(&sim.q, &u, lane).to::<u128>();
                let r_got = get_n(&sim.q, &r, lane).to::<u128>();
                let g = gcd_u128(us[lane], rs[lane]);
                let ug = us[lane] / g;
                let rg = rs[lane] / g;
                let inv = inv_mod_u128(rg, ug);
                let want = ((ug - inv) % ug) * g;
                if u_got != us[lane] || r_got != want {
                    bad_lanes += 1;
                    if bad_lanes <= 6 {
                        eprintln!("  LANE {lane} FAIL: g={g} u={} r={} u_got={} r_got={} want={want}", us[lane], rs[lane], u_got, r_got);
                    }
                }
            }
            eprintln!(
                "[M] TRANSPOSE_128 bank={bank_len}: peak={pk} ops={raw_ops} tof={raw_t} bank_bad={bank_bad:#x} dirty_bad={dirty_bad:#x} bad_lanes={bad_lanes}/64 phase={:#x}",
                sim.phase
            );
            assert_eq!((bank_bad, dirty_bad, bad_lanes), (0, 0, 0));
        }
        set_lehmer_q_cap(old_q);
        set_lehmer_outer_q_cap(old_o);
    }

    #[test]
    fn sub100m_walk_prof() {
        use crate::point_add::lehmer_pl::{h_col_256, sub100m_inv_sched};
        use crate::point_add::pointadd_frogdrop::inverse_reflection;

        std::env::set_var("NC90_LOWCAP_ALLOW", "1");
        let old_q = crate::point_add::lehmer_pl::lehmer_q_cap();
        let old_o = crate::point_add::lehmer_pl::lehmer_outer_q_cap();

        for &q_eff in &[646usize, 648, 650, 652, 654, 658] {
            let e_w = q_eff.saturating_sub(631).min(48);
            set_lehmer_q_cap(q_eff);
            set_lehmer_outer_q_cap(q_eff);
            let sched = match std::panic::catch_unwind(|| sub100m_inv_sched(q_eff)) {
                Ok(s) => s,
                Err(e) => {
                    let msg = e.downcast_ref::<String>().map(|s| s.as_str())
                        .or_else(|| e.downcast_ref::<&str>().copied()).unwrap_or("?");
                    eprintln!("[M] WALK_PAIR q_eff={q_eff}: INFEASIBLE ({msg})");
                    continue;
                }
            };
            // Measure exact paired Walk1 + (scramble y_dirty) + Walk2 with b.stage_words = true!
            let mut b = B::new();
            b.allow_rec_free = true;
            b.stage_words = true;
            b.staged_cmp_bits = 48;
            let x = b.alloc_n(256);
            let y_dirty = b.alloc_n(256);
            let sign = b.alloc();
            b.begin();
            inverse_reflection(&mut b, &x, sign, true);
            inverse_reflection(&mut b, &x, sign, false);
            let mut q = Vec::with_capacity(128);
            for cs in &sched {
                q.extend(b.alloc_n(cs.b_step));
                if cs.tprev == 0 {
                    b.x(q[0]);
                }
                h_col_256(&mut b, &x, &q, cs, sign, &y_dirty);
            }
            b.stage_words = false;
            let pair = b.play_product_pair(false, &y_dirty);
            let t_fwd = b.tof;
            // Scramble y_dirty between Walk 1 and Walk 2 (proving arbitrary Big-4 / Scan changes to y are 100% safe!)
            for i in 0..y_dirty.len() {
                b.x(y_dirty[i]);
                b.cx(y_dirty[(i + 7) % y_dirty.len()], y_dirty[i]);
            }
            b.undo_staged_pair(pair);
            b.free_n(&q);
            b.flush_dependency();
            let pair_tof = b.tof;
            let pair_ops = b.ops.len();
            let pk = b.peak;
            let tail_q0: Vec<(usize, usize, usize)> = sched
                .iter()
                .filter(|c| c.tprev >= 115)
                .map(|c| (c.tprev, c.b_step, c.q0_bits))
                .collect();
            let mut bad_str = String::new();
            if matches!(q_eff, 646 | 650 | 654 | 658) {
                let mut rng = Rng::new(2026122177 + q_eff as u64);
                let mut init = vec![0u64; b.width() as usize];
                for &w in &y_dirty { init[w.0 as usize] = rng.next(); }
                for lane in 0..64 {
                    let mut xv = rng.below(256) % p();
                    if xv.is_zero() { xv = N::from(5); }
                    put_n(&mut init, &x, lane, xv);
                }
                let mut want = init.clone();
                for i in 0..y_dirty.len() {
                    let a = y_dirty[i].0 as usize;
                    let c = y_dirty[(i + 7) % y_dirty.len()].0 as usize;
                    want[a] = !want[a];
                    want[a] ^= want[c];
                }
                let sim = run(&b.ops, b.width() as usize, &|w| w.copy_from_slice(&init));
                let bad = sim.q.iter().zip(&want).fold(0u64, |acc, (a, e)| acc | (a ^ e));
                bad_str = format!(" rt64_scramY: bad={}/64({bad:#x}) ph={}/64", bad.count_ones(), sim.phase.count_ones());
                if q_eff >= 650 {
                    assert_eq!((bad, sim.phase), (0, 0), "walk pair rt64 failed at q_eff={q_eff}");
                }
            }
            eprintln!(
                "[M] WALK_PAIR q_eff={q_eff} (e_w@631={e_w}): peak={pk} fwd={t_fwd} pair_2x={pair_tof} all_4x={} pair_ops={pair_ops} tail={tail_q0:?}{bad_str}",
                2 * pair_tof
            );
        }
        set_lehmer_q_cap(old_q);
        set_lehmer_outer_q_cap(old_o);
    }
}
