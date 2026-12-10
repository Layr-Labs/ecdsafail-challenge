//! Low-pool (`pool.len() <= 1`) Edge-Slot `Δ`-bit Bézout Kernel & Canonical `c_which` Toggle.
//!
//! Standalone drop-in helper module for `bezout_trunc.rs` (zero conflict with `PART S` inverse
//! assembly files; invokes directly when `pool.len() < 2`, eliminating the `pool.len() >= 2`
//! panic at `bezout_trunc.rs:1355` on `786 Q` `L2` `remat` [`pool = 1`] and `785 Q` [`pool = 0`]).
//!
//! ## Algorithms (all `0` extra qubit allocations: `b.peak == b_live_entry` exact)
//! 1. **Part 1 (`mul_mod`, `pool ∈ {0, 1}`): Reverse-`j` Free-Clean-Prefix Engine.**
//!    Because `tmp[0..Δ] === |0>^Δ` on entry, looping `j = Δ - 1` down to `1` keeps `tmp[0..j]`
//!    clean (`|0>^j`) for `m_valid`, `vb`, `ge6_clean3`/`eq6_fast`, and pooled `ctrl_add_mod`.
//!    At `j = 0`, `tmp[0]` is still `|0>`, so bit-0 addition has zero carry into `tmp[1]`.
//! 2. **`sub_from_p_lo_gen` (`Δ ∈ 2..=32`, `0` clean ancillas):**
//!    Uses exact identity `p_lo(Δ) + 1 ≡ -976 ≡ 2^6 - 2^4 - 2^{10} (mod 2^Δ)` (`0 T` for `Δ <= 6`,
//!    `1 T` for `Δ = 7`, and `0`-clean dirty-pair `ttk_add_0anc` incrementers for `Δ >= 8`).
//! 3. **Part 2 (`div_2adic`) at `pool = 1`: Wavefront `eff_d[k]` Schedule.**
//!    Caches `p0 = eff_d[k]` in `pool[0]` and greedily picks the `k` maximizing cascading ready
//!    `(bit, k)` decrements (tie-breaking to larger `k` so `k = 1` cascades `3+` bits in one load),
//!    cutting `eff_d[k]` evaluations `2.5×–3.0×` vs naive `(bit, k)` iteration (`~3×–4×` faster than
//!    `0`-clean `[B4]`, bringing `786 Q` `L2` `D = 5` `pool = 1` down to `~1.0k–1.3k T/slot`!).
//! 4. **Part 2 (`div_2adic`) at `pool = 0`: `ctz`-Opt `ge_const_dirty_opt` + `bit_always_valid`.**
//!    Drops trailing zeros of `thresh` and `64 - thresh` before generating `and_dirty_safe` cubes
//!    and fast-paths classically valid leading bits `1..=k_val_max` via `0`-ancilla TTK.
//! 5. **Exact `d_inject: Option<QubitId>` support (BOTH Late `L2` AND Early `E0`):**
//!    - Late (`early == false`): injects `d` at `LA_drot == k` (`u == k + 32 - env`) on `A`
//!      (`c_which == 1` in Part 1, `c_which == 0` in Part 2; NEVER reads `X_core[0]`).
//!    - Early (`early == true`): XOR-cancels wrapped `X_core[0] ^= d` at `k = 256 - LA_drot`
//!      (`u == 288 - env - k`) on `t_B` (`c_which == 1` in Part 1, `c_which == 0` in Part 2),
//!      tightening `bit_always_valid` to `env + k <= 224` when `d_inject.is_some()`.

use super::arith::{and_dirty, cswap_regs};
use super::bezout_trunc::{add_mod, ctrl_add_mod, ge6_clean3, ttk_add_0anc, ttk_ctrl_add_0anc};
use super::builder::B;
use super::mask::ge_const;
use crate::circuit::QubitId;

// ============================================================================
// Low-level 0-clean / low-pool safe primitives (0 allocations, arbitrary dirty)
// ============================================================================

/// Safe `and_dirty` supporting arbitrary literal counts with `dirty.len() >= 5`
/// (zero overhead when `dirty.len() + 2 >= lits.len()`).
fn and_dirty_safe(b: &mut B, lits: &[(QubitId, bool)], tgt: QubitId, dirty: &[QubitId]) {
    if lits.is_empty() {
        b.x(tgt);
        return;
    }
    if lits.len() == 1 {
        let (q, neg) = lits[0];
        if neg { b.x(q); }
        b.cx(q, tgt);
        if neg { b.x(q); }
        return;
    }
    if lits.len() == 2 {
        let (q0, n0) = lits[0];
        let (q1, n1) = lits[1];
        if n0 { b.x(q0); }
        if n1 { b.x(q1); }
        b.ccx(q0, q1, tgt);
        if n1 { b.x(q1); }
        if n0 { b.x(q0); }
        return;
    }
    if dirty.len() + 2 >= lits.len() {
        and_dirty(b, lits, tgt, dirty);
        return;
    }
    assert!(dirty.len() >= 5, "and_dirty_safe needs >= 5 dirty lanes");
    // Barenco Lemma 7.3 dirty split on `c = dirty[0]`, `rest = &dirty[1..]`.
    let c = dirty[0];
    let rest = &dirty[1..];
    let k = (lits.len() - rest.len() - 1).max(2).min(lits.len() - 2);
    let head = &lits[..k];
    let mut tail = Vec::with_capacity(1 + lits.len() - k);
    tail.push((c, false));
    tail.extend_from_slice(&lits[k..]);
    and_dirty_safe(b, head, c, rest);
    and_dirty_safe(b, &tail, tgt, rest);
    and_dirty_safe(b, head, c, rest);
    and_dirty_safe(b, &tail, tgt, rest);
}

#[inline]
fn and_dirty_cost(l: usize) -> usize {
    match l {
        0 | 1 => 0,
        2 => 1,
        _ => 4 * (l - 2),
    }
}

/// Exact Toffoli cost of `ge_dirty_cubes_tz` on `n`-bit `v >= kk` (`1 <= kk < 2^n`) gated by `g_len` lits.
fn ge_dirty_cost_tz(n: usize, kk: usize, g_len: usize) -> usize {
    let tz = (kk.trailing_zeros() as usize).min(n);
    let m = n - tz;
    let km = kk >> tz;
    let mut tot = 0usize;
    for i in (0..m).rev() {
        if (km >> i) & 1 == 0 {
            tot += and_dirty_cost(g_len + (m - 1 - i) + 1);
        }
    }
    tot += and_dirty_cost(g_len + m);
    tot
}

/// Emit `out ^= AND(gate) & [v >= kk]` (`1 <= kk < 2^n`), dropping trailing zero bits of `kk`.
fn ge_dirty_cubes_tz(
    b: &mut B,
    v: &[QubitId],
    kk: usize,
    out: QubitId,
    gate: &[(QubitId, bool)],
    dirty: &[QubitId],
) {
    let n = v.len();
    let tz = (kk.trailing_zeros() as usize).min(n);
    let vs = &v[tz..n];
    let m = vs.len();
    let km = kk >> tz;
    let eq = |j: usize| (vs[j], ((km >> j) & 1) == 0);
    for i in (0..m).rev() {
        if (km >> i) & 1 == 0 {
            let mut lits = Vec::with_capacity(gate.len() + (m - i));
            lits.extend_from_slice(gate);
            for j in (i + 1)..m {
                lits.push(eq(j));
            }
            lits.push((vs[i], false));
            and_dirty_safe(b, &lits, out, dirty);
        }
    }
    let mut lits = Vec::with_capacity(gate.len() + m);
    lits.extend_from_slice(gate);
    for j in 0..m {
        lits.push(eq(j));
    }
    and_dirty_safe(b, &lits, out, dirty);
}

/// Optimal `0`-clean gated comparison `out ^= AND(gate) & [v >= k]` on `n`-bit unsigned `v`,
/// automatically exploiting trailing-zero reduction AND complement `1 ^ [~v >= 2^n - k]`.
pub(crate) fn ge_const_dirty_opt_tz(
    b: &mut B,
    v: &[QubitId],
    k: isize,
    out: QubitId,
    gate: &[(QubitId, bool)],
    dirty: &[QubitId],
) {
    let n = v.len();
    let maxv = 1isize << n;
    if k >= maxv {
        return;
    }
    if k <= 0 {
        and_dirty_safe(b, gate, out, dirty);
        return;
    }
    let kk = k as usize;
    let k_comp = (maxv as usize) - kk;
    let c_direct = ge_dirty_cost_tz(n, kk, gate.len());
    let c_comp = and_dirty_cost(gate.len()) + ge_dirty_cost_tz(n, k_comp, gate.len());
    if c_comp < c_direct {
        and_dirty_safe(b, gate, out, dirty);
        for &q in v {
            b.x(q);
        }
        ge_dirty_cubes_tz(b, v, k_comp, out, gate, dirty);
        for &q in v {
            b.x(q);
        }
    } else {
        ge_dirty_cubes_tz(b, v, kk, out, gate, dirty);
    }
}

/// Fast `out ^= [u >= thresh]` on 6-bit unsigned `u` using `aux` clean scratch (`0` allocations).
fn ge6_fast(b: &mut B, u: &[QubitId], thresh: isize, out: QubitId, aux: &[QubitId], dirty: &[QubitId]) {
    if thresh <= 0 {
        b.x(out);
        return;
    }
    if thresh >= 64 {
        return;
    }
    let kk = thresh as usize;
    // Direct trailing-zero fast-paths beat even ge6_clean3 when tz >= 4!
    let tz = kk.trailing_zeros() as usize;
    if tz == 5 {
        // [u >= 32] === u[5] (0 T!)
        b.cx(u[5], out);
        return;
    }
    if tz == 4 {
        // [u >= 16] = u[4] | u[5]; [u >= 48] = u[4] & u[5] (1 T!)
        if kk == 48 {
            b.ccx(u[4], u[5], out);
        } else {
            b.x(u[4]);
            b.x(u[5]);
            b.ccx(u[4], u[5], out);
            b.x(u[5]);
            b.x(u[4]);
            b.x(out);
        }
        return;
    }
    if aux.len() >= 5 {
        ge_const(b, u, thresh, out, &aux[..5]);
    } else if aux.len() >= 3 {
        ge6_clean3(b, u, kk, out, &aux[..3]);
    } else {
        ge_const_dirty_opt_tz(b, u, thresh, out, &[], dirty);
    }
}

/// Fast `out ^= [u == target]` on 6-bit unsigned `u` using `aux` clean scratch (`0` allocations).
fn eq6_fast(b: &mut B, u: &[QubitId], target: usize, out: QubitId, aux: &[QubitId], dirty: &[QubitId]) {
    assert!(target < 64);
    let lits: [(QubitId, bool); 6] = std::array::from_fn(|i| (u[i], ((target >> i) & 1) == 0));
    if aux.len() >= 4 {
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_c(lits[0].0, lits[1].0, aux[0]);
        b.and_c(aux[0], lits[2].0, aux[1]);
        b.and_c(aux[1], lits[3].0, aux[2]);
        b.and_c(aux[2], lits[4].0, aux[3]);
        b.ccx(aux[3], lits[5].0, out);
        b.and_u(aux[2], lits[4].0, aux[3]);
        b.and_u(aux[1], lits[3].0, aux[2]);
        b.and_u(aux[0], lits[2].0, aux[1]);
        b.and_u(lits[0].0, lits[1].0, aux[0]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
    } else if aux.len() >= 2 {
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_c(lits[0].0, lits[1].0, aux[0]);
        b.and_c(aux[0], lits[2].0, aux[1]);
        and_dirty_safe(
            b,
            &[(aux[1], false), (lits[3].0, false), (lits[4].0, false), (lits[5].0, false)],
            out,
            dirty,
        );
        b.and_u(aux[0], lits[2].0, aux[1]);
        b.and_u(lits[0].0, lits[1].0, aux[0]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
    } else if aux.len() == 1 {
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_c(lits[0].0, lits[1].0, aux[0]);
        and_dirty_safe(
            b,
            &[
                (aux[0], false),
                (lits[2].0, false),
                (lits[3].0, false),
                (lits[4].0, false),
                (lits[5].0, false),
            ],
            out,
            dirty,
        );
        b.and_u(lits[0].0, lits[1].0, aux[0]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
    } else {
        and_dirty_safe(b, &lits, out, dirty);
    }
}

/// Fast `out ^= AND(extra) & [u == target]` using `aux` clean scratch (`0` allocations).
fn eq6_gated_fast(
    b: &mut B,
    u: &[QubitId],
    target: usize,
    extra: &[(QubitId, bool)],
    out: QubitId,
    aux: &[QubitId],
    dirty: &[QubitId],
) {
    assert!(target < 64);
    let mut all = Vec::with_capacity(extra.len() + 6);
    all.extend_from_slice(extra);
    for i in 0..6 {
        all.push((u[i], ((target >> i) & 1) == 0));
    }
    let k = all.len();
    if aux.is_empty() || k <= 2 {
        and_dirty_safe(b, &all, out, dirty);
        return;
    }
    let n_pre = aux.len().min(k - 2);
    for &(q, ng) in &all { if ng { b.x(q); } }
    b.and_c(all[0].0, all[1].0, aux[0]);
    for i in 1..n_pre {
        b.and_c(aux[i - 1], all[i + 1].0, aux[i]);
    }
    let rem_start = n_pre + 1;
    let mut tail = Vec::with_capacity(1 + (k - rem_start));
    tail.push((aux[n_pre - 1], false));
    for &(q, _) in &all[rem_start..] {
        tail.push((q, false));
    }
    and_dirty_safe(b, &tail, out, dirty);
    for i in (1..n_pre).rev() {
        b.and_u(aux[i - 1], all[i + 1].0, aux[i]);
    }
    b.and_u(all[0].0, all[1].0, aux[0]);
    for &(q, ng) in &all { if ng { b.x(q); } }
}

/// Unconditional `dst -= 1 (mod 2^w)` using `0` clean ancillas and `w` borrowed dirty wires (`4*(w-1)` T).
/// Exact identity: `(dst + g) + (~g) = dst + g + (2^w - 1 - g) ≡ dst - 1 (mod 2^w)`!
fn dec_uncond_0clean(b: &mut B, dst: &[QubitId], dirty: &[QubitId]) {
    let w = dst.len();
    match w {
        0 => {}
        1 => b.x(dst[0]),
        2 => {
            b.x(dst[0]);
            b.cx(dst[0], dst[1]);
        }
        3 => {
            for &q in dst { b.x(q); }
            b.ccx(dst[0], dst[1], dst[2]);
            b.cx(dst[0], dst[1]);
            b.x(dst[0]);
            for &q in dst { b.x(q); }
        }
        _ => {
            assert!(dirty.len() >= w, "dec_uncond_0clean(w={w}) needs >= {w} dirty wires");
            let g = &dirty[..w];
            ttk_add_0anc(b, dst, g);
            for &q in g { b.x(q); }
            ttk_add_0anc(b, dst, g);
            for &q in g { b.x(q); }
        }
    }
}

/// Unconditional `dst += 1 (mod 2^w)` using `0` clean ancillas (`4*(w-1)` T for `w >= 4`, `0..1 T` for `w <= 3`).
fn inc_uncond_0clean(b: &mut B, dst: &[QubitId], dirty: &[QubitId]) {
    for &q in dst { b.x(q); }
    dec_uncond_0clean(b, dst, dirty);
    for &q in dst { b.x(q); }
}

/// Generalized `tmp[0..Δ] <- (p_lo(Δ) - tmp[0..Δ]) mod 2^Δ` for ALL `Δ ∈ 2..=32` with `0` clean ancillas.
/// Uses exact secp256k1 identity: `p_lo(Δ) + 1 ≡ -976 ≡ 2^6 - 2^4 - 2^{10} (mod 2^Δ)`.
pub fn sub_from_p_lo_gen(b: &mut B, tmp: &[QubitId], dirty: &[QubitId]) {
    let d = tmp.len();
    assert!((2..=32).contains(&d), "sub_from_p_lo_gen supports 2..=32, got {d}");
    for &q in tmp {
        b.x(q);
    }
    match d {
        2..=4 => {}
        5 => {
            b.x(tmp[4]);
        }
        6 => {
            b.cx(tmp[4], tmp[5]);
            b.x(tmp[4]);
            b.x(tmp[5]);
        }
        7 => {
            // +48 = +64 - 16 on tmp[4..7] = +4 - 1 mod 8
            b.x(tmp[6]);
            dec_uncond_0clean(b, &tmp[4..7], dirty);
        }
        _ => {
            // -976 = +2^6 - 2^4 - 2^10 (exact mod 2^d for all d <= 32!)
            if d > 10 {
                dec_uncond_0clean(b, &tmp[10..d], dirty);
            }
            inc_uncond_0clean(b, &tmp[6..d], dirty);
            dec_uncond_0clean(b, &tmp[4..d], dirty);
        }
    }
}

/// 2-controlled decrement `dst[0..w] -= (a & b_ctrl) ? 1 : 0 (mod 2^w)` with `0` clean ancillas.
/// Direct `and_dirty_safe` for `w <= 4` (`1 / 5 / 13 / 25 T`); borrowed-dirty TTK pair (`8w - 4 T`) for `w >= 5`.
fn ctrl2_dec_0clean(b: &mut B, a: QubitId, b_ctrl: QubitId, dst: &[QubitId], dirty: &[QubitId]) {
    let w = dst.len();
    match w {
        0 => {}
        1 => b.ccx(a, b_ctrl, dst[0]),
        2 => {
            and_dirty_safe(b, &[(a, false), (b_ctrl, false), (dst[0], true)], dst[1], dirty);
            b.ccx(a, b_ctrl, dst[0]);
        }
        3 => {
            and_dirty_safe(
                b,
                &[(a, false), (b_ctrl, false), (dst[0], true), (dst[1], true)],
                dst[2],
                dirty,
            );
            and_dirty_safe(b, &[(a, false), (b_ctrl, false), (dst[0], true)], dst[1], dirty);
            b.ccx(a, b_ctrl, dst[0]);
        }
        4 => {
            and_dirty_safe(
                b,
                &[(a, false), (b_ctrl, false), (dst[0], true), (dst[1], true), (dst[2], true)],
                dst[3],
                dirty,
            );
            and_dirty_safe(
                b,
                &[(a, false), (b_ctrl, false), (dst[0], true), (dst[1], true)],
                dst[2],
                dirty,
            );
            and_dirty_safe(b, &[(a, false), (b_ctrl, false), (dst[0], true)], dst[1], dirty);
            b.ccx(a, b_ctrl, dst[0]);
        }
        _ => {
            assert!(dirty.len() >= w, "ctrl2_dec_0clean(w={w}) needs >= {w} dirty wires");
            let g = &dirty[..w];
            // dst -= f <=> flip(dst); dst += f; flip(dst).
            // Exact dirty-pair controlled increment: (dst^f + g)^f - (g^f) === dst + f (mod 2^w)!
            for &q in dst { b.x(q); }
            for &q in dst { b.ccx(a, b_ctrl, q); }
            ttk_add_0anc(b, dst, g);
            for &q in dst { b.ccx(a, b_ctrl, q); }
            for &q in g { b.ccx(a, b_ctrl, q); }
            add_mod(b, dst, g, true, &[]);
            for &q in g { b.ccx(a, b_ctrl, q); }
            for &q in dst { b.x(q); }
        }
    }
}

/// Classical validity predicate: true iff `eff[k] === raw[k]` on ALL in-envelope shots
/// (no masking, no virtual-B override, and no `d_inject` override possible).
#[inline]
fn bit_always_valid_ex(early: bool, env: u16, k: usize, has_d_inject: bool) -> bool {
    if early {
        if has_d_inject {
            // t_k = 289 - env - k; need t_k - 1 >= 64 <=> env + k <= 224!
            (env as usize) + k <= 224
        } else {
            // t_k >= 64 <=> env + k <= 225
            (env as usize) + k <= 225
        }
    } else {
        // t_k = k + 33 - env; need t_k <= -1 <=> env >= k + 34 (makes t_k - 1 <= -2 as well!)
        (env as usize) >= k + 34
    }
}

/// Toggle `tgt ^= AND(extra) & eff[k]` with `0` clean ancillas (`aux` optional clean scratch).
/// `u` holds 6-bit unsigned `(L - env + 32) mod 64`.
/// - `is_y_lit`: literal selecting `Y` (`B` in Late, `t_A` in Early):
///     Part 1 (`other = w_y`): `(c_which, true)` (`c_which == 0`).
///     Part 2 (`odd_d = w_x`): `(c_which, false)` (`c_which == 1`).
/// - `is_x_lit`: negation of `is_y_lit`, selecting `X` (`A` in Late, `t_B` in Early).
#[allow(clippy::too_many_arguments)]
fn toggle_eff_bit_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    k: usize,
    u: &[QubitId],
    is_y_lit: (QubitId, bool),
    raw_bit: QubitId,
    d_inject: Option<QubitId>,
    extra: &[(QubitId, bool)],
    tgt: QubitId,
    aux: &[QubitId],
    dirty: &[QubitId],
) {
    let is_x_lit = (is_y_lit.0, !is_y_lit.1);
    if bit_always_valid_ex(early, env, k, d_inject.is_some()) {
        let mut lits = Vec::with_capacity(extra.len() + 1);
        lits.extend_from_slice(extra);
        lits.push((raw_bit, false));
        and_dirty_safe(b, &lits, tgt, dirty);
        return;
    }

    if !early {
        let tk = (k as isize) + 33 - (env as isize);
        // 1) raw_bit & [u >= tk]
        let mut gate_raw = Vec::with_capacity(extra.len() + 1);
        gate_raw.extend_from_slice(extra);
        gate_raw.push((raw_bit, false));
        ge_const_dirty_opt_tz(b, u, tk, tgt, &gate_raw, dirty);

        // 2) Virtual-B: !raw_bit & is_B & [u == tk]
        if (0..64).contains(&tk) {
            let mut gate_vb = Vec::with_capacity(extra.len() + 2);
            gate_vb.extend_from_slice(extra);
            gate_vb.push(is_y_lit);
            gate_vb.push((raw_bit, true));
            eq6_gated_fast(b, u, tk as usize, &gate_vb, tgt, aux, dirty);
        }

        // 3) True-d inject on A: d & is_A & [u == tk - 1]
        if let Some(dq) = d_inject {
            let td = tk - 1;
            if (0..64).contains(&td) {
                let mut gate_d = Vec::with_capacity(extra.len() + 2);
                gate_d.extend_from_slice(extra);
                gate_d.push(is_x_lit);
                gate_d.push((dq, false));
                eq6_gated_fast(b, u, td as usize, &gate_d, tgt, aux, dirty);
            }
        }
    } else {
        let tk = 289isize - (env as isize) - (k as isize);
        // 1) raw_bit & [u < tk] = raw_bit ^ (raw_bit & [u >= tk])
        let mut gate_raw = Vec::with_capacity(extra.len() + 1);
        gate_raw.extend_from_slice(extra);
        gate_raw.push((raw_bit, false));
        if tk <= 0 {
            // [u < tk] === 0 always!
        } else if tk >= 64 {
            and_dirty_safe(b, &gate_raw, tgt, dirty);
        } else {
            and_dirty_safe(b, &gate_raw, tgt, dirty);
            ge_const_dirty_opt_tz(b, u, tk, tgt, &gate_raw, dirty);
        }

        // 2) Early d_inject (cancels X_core[0] ^= d at k = 256 - LA_drot <=> u == tk - 1)
        if let Some(dq) = d_inject {
            let td = tk - 1;
            if (0..64).contains(&td) {
                let mut gate_d = Vec::with_capacity(extra.len() + 2);
                gate_d.extend_from_slice(extra);
                gate_d.push(is_x_lit);
                gate_d.push((dq, false));
                eq6_gated_fast(b, u, td as usize, &gate_d, tgt, aux, dirty);
            }
        }
    }
}

/// Toggle `vb ^= eff[k]` assuming `m_valid` ALREADY holds `[u >= tk]` (Late) or `[u < tk]` (Early).
#[allow(clippy::too_many_arguments)]
fn toggle_eff_from_mvalid(
    b: &mut B,
    early: bool,
    env: u16,
    k: usize,
    u: &[QubitId],
    m_valid: QubitId,
    is_y_lit: (QubitId, bool),
    raw_bit: QubitId,
    d_inject: Option<QubitId>,
    vb: QubitId,
    aux: &[QubitId],
    dirty: &[QubitId],
    uncompute: bool,
) {
    let is_x_lit = (is_y_lit.0, !is_y_lit.1);
    let apply_extras = |b: &mut B| {
        if !early {
            let tk = (k as isize) + 33 - (env as isize);
            if (0..64).contains(&tk) {
                eq6_gated_fast(b, u, tk as usize, &[is_y_lit, (raw_bit, true)], vb, aux, dirty);
            }
            if let Some(dq) = d_inject {
                let td = tk - 1;
                if (0..64).contains(&td) {
                    eq6_gated_fast(b, u, td as usize, &[is_x_lit, (dq, false)], vb, aux, dirty);
                }
            }
        } else if let Some(dq) = d_inject {
            let td = 288isize - (env as isize) - (k as isize);
            if (0..64).contains(&td) {
                eq6_gated_fast(b, u, td as usize, &[is_x_lit, (dq, false)], vb, aux, dirty);
            }
        }
    };
    if !uncompute {
        b.and_c(m_valid, raw_bit, vb);
        apply_extras(b);
    } else {
        apply_extras(b);
        b.and_u(m_valid, raw_bit, vb);
    }
}

// ============================================================================
// Public Drop-In API: `bezout_kernel_edge_lowpool` (`pool.len() <= 1`)
// ============================================================================

/// Edge-slot `Δ`-bit Bézout kernel supporting `pool.len() == 0` and `pool.len() == 1` (`0` allocations).
///
/// Exact signature & register contract matching `bezout_trunc::bezout_kernel_edge_ex`:
/// - `la_delta`: holds signed 6-bit `LB_delta` on entry AND is restored identically on exit.
/// - `w_x`, `w_y`: post-`cswap_regs(c_which, wxd, wyd)` raw funnel slices (`w_x` = odd divisor, `w_y` = other).
/// - `tmp`: starts `|0>^delta`, exits holding `(p_lo(delta) - ext * eff_v) * eff_d^{-1} mod 2^delta`.
/// - `pool`: `0` or `1` clean ancillas (restored `|0>` on exit; `pool.len() >= 2` also supported).
/// - `dirty`: borrowed dirty lanes (recommend `>= 16`; `>= max(6, delta)` required; restored bit-exact).
/// - `d_inject`: `Some(d)` for Late `L2` `remat` (or Early `E0` `remat` after `i.value`), `None` otherwise.
#[allow(clippy::too_many_arguments)]
pub fn bezout_kernel_edge_lowpool(
    b: &mut B,
    delta: usize,
    early: bool,
    env: u16,
    la_delta: &[QubitId],
    diff: &[QubitId],
    c_which: QubitId,
    ext: &[QubitId],
    w_x: &[QubitId],
    w_y: &[QubitId],
    tmp: &[QubitId],
    pool: &[QubitId],
    dirty: &[QubitId],
    d_inject: Option<QubitId>,
) {
    assert!((2..=32).contains(&delta), "delta={delta} out of range 2..=32");
    assert_eq!(la_delta.len(), 6);
    assert_eq!(diff.len(), 6);
    assert_eq!(ext.len(), delta);
    assert_eq!(w_x.len(), delta);
    assert_eq!(w_y.len(), delta);
    assert_eq!(tmp.len(), delta);
    assert!(dirty.len() >= delta.max(6), "bezout_kernel_edge_lowpool needs >= max(6, delta) dirty wires");

    // ---- PART 1: Reverse-j Free-Clean-Prefix `mul_mod`: tmp = ext * eff_v mod 2^delta ----
    // On entry, tmp[0..delta] === |0>^delta! Borrow tmp as carry pool for entry ctrl_add_mod!
    ctrl_add_mod(b, c_which, la_delta, diff, false, tmp);
    let is_y_p1 = (c_which, true); // other == Y iff c_which == 0

    let all_p1_valid = (0..delta).all(|j| bit_always_valid_ex(early, env, j, d_inject.is_some()));
    if all_p1_valid {
        // Fast path: zero masking needed on any bit of eff_v!
        for i in 0..delta {
            b.ccx(w_y[0], ext[i], tmp[i]);
        }
        for j in 1..delta {
            ctrl_add_mod(b, w_y[j], &tmp[j..delta], &ext[0..delta - j], false, pool);
        }
    } else {
        b.x(la_delta[5]); // unsigned u = (L - env + 32) mod 64

        // Determine loop range using persistent m_valid + clean vb from {pool, tmp[0..j]}:
        // - pool.len() >= 1: m_valid = pool[0], vb = tmp[0], scratch = [tmp[1..j], pool[1..]] -> covers j = delta-1 down to 1!
        // - pool.len() == 0: m_valid = tmp[0], vb = tmp[1], scratch = tmp[2..j] -> covers j = delta-1 down to 2; then j = 1 via tmp[0]!
        let j_stop = if !pool.is_empty() { 1usize } else { 2usize };

        if delta - 1 >= j_stop {
            let m_valid = if !pool.is_empty() { pool[0] } else { tmp[0] };
            let vb = if !pool.is_empty() { tmp[0] } else { tmp[1] };

            // Build initial scratch slice for ge6_fast at j = delta - 1 (vb is ALSO |0> here!)
            let mut init_scr: Vec<QubitId> = Vec::with_capacity(delta + pool.len());
            init_scr.push(vb);
            if !pool.is_empty() {
                init_scr.extend_from_slice(&tmp[1..delta - 1]);
                init_scr.extend_from_slice(&pool[1..]);
            } else {
                init_scr.extend_from_slice(&tmp[2..delta - 1]);
            }

            if !early {
                let t_hi = ((delta - 1) as isize) + 33 - (env as isize);
                ge6_fast(b, la_delta, t_hi, m_valid, &init_scr, dirty);
            } else {
                let t_hi = 289isize - (env as isize) - ((delta - 1) as isize);
                b.x(m_valid);
                ge6_fast(b, la_delta, t_hi, m_valid, &init_scr, dirty);
            }

            for j in (j_stop..delta).rev() {
                let mut scr: Vec<QubitId> = Vec::with_capacity(j + pool.len());
                if !pool.is_empty() {
                    scr.extend_from_slice(&tmp[1..j]);
                    scr.extend_from_slice(&pool[1..]);
                } else {
                    scr.extend_from_slice(&tmp[2..j]);
                }

                if bit_always_valid_ex(early, env, j, d_inject.is_some()) {
                    // Classical fast-path: w_y[j] directly, skipping vb compute/uncompute!
                    let mut add_scr = Vec::with_capacity(scr.len() + 1);
                    add_scr.push(vb);
                    add_scr.extend_from_slice(&scr);
                    ctrl_add_mod(b, w_y[j], &tmp[j..delta], &ext[0..delta - j], false, &add_scr);
                } else {
                    toggle_eff_from_mvalid(
                        b, early, env, j, la_delta, m_valid, is_y_p1, w_y[j], d_inject, vb, &scr, dirty, false,
                    );
                    ctrl_add_mod(b, vb, &tmp[j..delta], &ext[0..delta - j], false, &scr);
                    toggle_eff_from_mvalid(
                        b, early, env, j, la_delta, m_valid, is_y_p1, w_y[j], d_inject, vb, &scr, dirty, true,
                    );
                }

                // Step m_valid from j down to j - 1 (vb is now |0>, include it in eq6 scratch!)
                if j > j_stop {
                    let mut eq_scr = Vec::with_capacity(scr.len() + 1);
                    eq_scr.push(vb);
                    eq_scr.extend_from_slice(&scr);
                    let eq_t = if !early {
                        (j as isize) + 32 - (env as isize) // t_{j-1} = (j-1)+33-env
                    } else {
                        289isize - (env as isize) - (j as isize) // t_j = 289-env-j
                    };
                    if (0..64).contains(&eq_t) {
                        eq6_fast(b, la_delta, eq_t as usize, m_valid, &eq_scr, dirty);
                    }
                }
            }

            // Uncompute m_valid at j_stop (vb and scr[..j_stop] are |0>!)
            let mut end_scr: Vec<QubitId> = Vec::with_capacity(j_stop + pool.len());
            end_scr.push(vb);
            if !pool.is_empty() {
                end_scr.extend_from_slice(&tmp[1..j_stop]);
                end_scr.extend_from_slice(&pool[1..]);
            } else {
                end_scr.extend_from_slice(&tmp[2..j_stop]);
            }
            if !early {
                let t_lo = (j_stop as isize) + 33 - (env as isize);
                ge6_fast(b, la_delta, t_lo, m_valid, &end_scr, dirty);
            } else {
                let t_lo = 289isize - (env as isize) - (j_stop as isize);
                ge6_fast(b, la_delta, t_lo, m_valid, &end_scr, dirty);
                b.x(m_valid);
            }
        }

        // If pool.len() == 0, handle j = 1 now while tmp[0] is STILL |0>!
        if pool.is_empty() && delta >= 2 {
            if bit_always_valid_ex(early, env, 1, d_inject.is_some()) {
                ctrl_add_mod(b, w_y[1], &tmp[1..delta], &ext[0..delta - 1], false, &tmp[0..1]);
            } else {
                toggle_eff_bit_0clean(
                    b, early, env, 1, la_delta, is_y_p1, w_y[1], d_inject, &[], tmp[0], &[], dirty,
                );
                ttk_ctrl_add_0anc(b, tmp[0], &tmp[1..delta], &ext[0..delta - 1]);
                toggle_eff_bit_0clean(
                    b, early, env, 1, la_delta, is_y_p1, w_y[1], d_inject, &[], tmp[0], &[], dirty,
                );
            }
        }

        // j = 0: tmp[0] is STILL |0> -> adding eff_v[0] * ext[0] into tmp[0] produces ZERO carry!
        // Match Part 2 `b0_valid` identically (`early && d_inject.is_none()`): keeps `tmp[0] === |0>`
        // unconditionally on ALL 2^N states incl. Early E0 OOE (`u_other >= 289 - env`)!
        if bit_always_valid_ex(early, env, 0, d_inject.is_some()) || (early && d_inject.is_none()) {
            ctrl_add_mod(b, w_y[0], &tmp[1..delta], &ext[1..delta], false, &[tmp[0]]);
            b.ccx(w_y[0], ext[0], tmp[0]);
        } else if !pool.is_empty() {
            let vb = pool[0];
            let mut aux0 = Vec::with_capacity(pool.len());
            aux0.push(tmp[0]);
            aux0.extend_from_slice(&pool[1..]);
            toggle_eff_bit_0clean(
                b, early, env, 0, la_delta, is_y_p1, w_y[0], d_inject, &[], vb, &aux0, dirty,
            );
            ctrl_add_mod(b, vb, &tmp[1..delta], &ext[1..delta], false, &aux0);
            b.ccx(vb, ext[0], tmp[0]);
            // Note: tmp[0] is no longer |0>, use only pool[1..] as aux for uncompute!
            toggle_eff_bit_0clean(
                b, early, env, 0, la_delta, is_y_p1, w_y[0], d_inject, &[], vb, &pool[1..], dirty,
            );
        } else {
            // 0-clean j = 0: set tmp[0] = eff_v[0], add into tmp[1..delta], then gate tmp[0] by ext[0]!
            toggle_eff_bit_0clean(
                b, early, env, 0, la_delta, is_y_p1, w_y[0], d_inject, &[], tmp[0], &[], dirty,
            );
            ttk_ctrl_add_0anc(b, tmp[0], &tmp[1..delta], &ext[1..delta]);
            toggle_eff_bit_0clean(
                b, early, env, 0, la_delta, is_y_p1, w_y[0], d_inject, &[(ext[0], true)], tmp[0], &[], dirty,
            );
        }

        b.x(la_delta[5]);
    }

    // tmp <- (p_lo(delta) - tmp) mod 2^delta
    sub_from_p_lo_gen(b, tmp, dirty);
    ctrl_add_mod(b, c_which, la_delta, diff, true, pool);

    // ---- PART 2: Hensel `div_2adic`: tmp = tmp * eff_d^{-1} mod 2^delta ----
    b.x(c_which);
    ctrl_add_mod(b, c_which, la_delta, diff, false, pool);
    b.x(c_which);
    let is_y_p2 = (c_which, false); // odd_d == Y iff c_which == 1

    let k_val_max = (1..delta)
        .take_while(|&k| bit_always_valid_ex(early, env, k, d_inject.is_some()))
        .count();

    if k_val_max == delta - 1 {
        for bit in 0..delta - 1 {
            ctrl_add_mod(b, tmp[bit], &tmp[bit + 1..delta], &w_x[1..delta - bit], true, pool);
        }
    } else {
        // ENGINE A (`pool.len() >= 1`) OR ENGINE B-TMP0 (`pool.len() == 0` with `tmp[0]` bit-0 release!):
        // When `pool.is_empty()`: execute `bit = 0` at `pool = 0`, then erase `tmp[0] === 1 ^ (ext[0] & eff_v[0])`
        // to `|0>` (`1 T` on E0 & Late env>=34; ~60 T on Late env<=33), giving `p0 = tmp[0]` (1 FULL CLEAN WIRE!)
        // for ALL remaining `bit = 1..delta - 1` via Wavefront Engine A, then restore `tmp[0]`!
        let mut done = vec![vec![false; delta]; delta];
        let use_tmp0_pool = pool.is_empty();

        let b0_valid = bit_always_valid_ex(early, env, 0, d_inject.is_some()) || (early && d_inject.is_none());
        let toggle_tmp0 = |b: &mut B| {
            b.x(tmp[0]);
            if b0_valid {
                b.ccx(ext[0], w_y[0], tmp[0]);
            } else {
                // Switch la_delta: L_odd -> LB_delta -> L_other
                b.x(c_which);
                ctrl_add_mod(b, c_which, la_delta, diff, true, &[]);
                b.x(c_which);
                ctrl_add_mod(b, c_which, la_delta, diff, false, &[]);
                b.x(la_delta[5]);
                toggle_eff_bit_0clean(
                    b, early, env, 0, la_delta, is_y_p1, w_y[0], d_inject,
                    &[(ext[0], false)], tmp[0], &[], dirty,
                );
                b.x(la_delta[5]);
                // Switch la_delta back: L_other -> LB_delta -> L_odd
                ctrl_add_mod(b, c_which, la_delta, diff, true, &[]);
                b.x(c_which);
                ctrl_add_mod(b, c_which, la_delta, diff, false, &[]);
                b.x(c_which);
            }
        };

        if use_tmp0_pool {
            // Execute ONLY bit = 0 at pool = 0 (never modifies tmp[0])!
            // Fast path when bit_always_valid(0) (ALL Early E0 & Late env>=34):
            //   1) Drain k = 1..=k_val_max while tmp[0] holds q_0 = 1 ^ (ext[0] & w_y[0])
            //   2) Erase tmp[0] -> |0> (1 T!), then for each masked k = k_val_max+1..delta:
            //      load p0 = tmp[0] = q_0 & eff_d[k] ONCE, run 1-controlled dec_dirty(p0, tmp[k..delta]) (4w-5 T!), unload p0!
            //   3) tmp[0] is ALREADY |0> entering Wavefront Engine A for bit = 1..delta - 1!
            let bit = 0usize;
            let k_max = delta - 1;
            if k_val_max > 0 {
                for k in 1..=k_val_max {
                    ctrl2_dec_0clean(b, tmp[bit], w_x[k], &tmp[bit + k..delta], dirty);
                }
            }
            if b0_valid {
                // Erase tmp[0] -> |0> in 1 T!
                toggle_tmp0(b);
                let p0 = tmp[0];
                b.x(la_delta[5]);
                for k in (k_val_max + 1)..=k_max {
                    if k == k_max {
                        // Top bit only (1-shot XOR, no load/unload of p0!)
                        toggle_eff_bit_0clean(
                            b, early, env, k, la_delta, is_y_p2, w_x[k], d_inject,
                            &[], tmp[delta - 1], &[p0], dirty,
                        );
                        toggle_eff_bit_0clean(
                            b, early, env, k, la_delta, is_y_p2, w_x[k], d_inject,
                            &[(ext[0], false), (w_y[0], false)], tmp[delta - 1], &[p0], dirty,
                        );
                    } else {
                        // Load p0 = (1 ^ (ext[0] & w_y[0])) & eff_d[k] directly!
                        toggle_eff_bit_0clean(
                            b, early, env, k, la_delta, is_y_p2, w_x[k], d_inject, &[], p0, &[], dirty,
                        );
                        toggle_eff_bit_0clean(
                            b, early, env, k, la_delta, is_y_p2, w_x[k], d_inject,
                            &[(ext[0], false), (w_y[0], false)], p0, &[], dirty,
                        );
                        super::len6::dec_dirty(b, p0, &tmp[k..delta], dirty);
                        toggle_eff_bit_0clean(
                            b, early, env, k, la_delta, is_y_p2, w_x[k], d_inject,
                            &[(ext[0], false), (w_y[0], false)], p0, &[], dirty,
                        );
                        toggle_eff_bit_0clean(
                            b, early, env, k, la_delta, is_y_p2, w_x[k], d_inject, &[], p0, &[], dirty,
                        );
                    }
                }
                b.x(la_delta[5]);
                for k in 1..delta {
                    done[0][k] = true;
                }
            } else {
                b.x(la_delta[5]);
                for k in (k_val_max + 1)..=k_max {
                    let t_slice = &tmp[bit + k..delta];
                    let w = t_slice.len();
                    for &q in t_slice {
                        b.x(q);
                    }
                    for hi in (0..w).rev() {
                        let mut extra = Vec::with_capacity(1 + hi);
                        extra.push((tmp[bit], false));
                        for &q in &t_slice[..hi] {
                            extra.push((q, false));
                        }
                        toggle_eff_bit_0clean(
                            b, early, env, k, la_delta, is_y_p2, w_x[k], d_inject, &extra, t_slice[hi], &[], dirty,
                        );
                    }
                    for &q in t_slice {
                        b.x(q);
                    }
                }
                b.x(la_delta[5]);
                for k in 1..delta {
                    done[0][k] = true;
                }
                // Erase tmp[0] -> |0> so tmp[0] serves as clean p0 for bit = 1..delta - 1!
                toggle_tmp0(b);
            }
        }

        let eff_pool_arr = [tmp[0]];
        let eff_pool: &[QubitId] = if use_tmp0_pool { &eff_pool_arr } else { pool };
        let p0 = eff_pool[0];
        let aux_p2 = &eff_pool[1..];
        let bit_start = if use_tmp0_pool { 1usize } else { 0usize };
        b.x(la_delta[5]);

        let is_ready = |bit: usize, done: &[Vec<bool>]| -> bool {
            for i in 0..bit {
                for k in 1..=(bit - i) {
                    if !done[i][k] {
                        return false;
                    }
                }
            }
            true
        };

        loop {
            // 1) Drain any ready classically-valid contiguous prefix k = 1..=k_val_max (0 p0 load!)
            let mut progressed = false;
            if k_val_max > 0 {
                for bit in bit_start..delta - 1 {
                    if !is_ready(bit, &done) {
                        continue;
                    }
                    let k_hi = k_val_max.min(delta - 1 - bit);
                    if (1..=k_hi).all(|k| !done[bit][k]) {
                        if bit + k_hi == delta - 1 {
                            ctrl_add_mod(b, tmp[bit], &tmp[bit + 1..delta], &w_x[1..1 + k_hi], true, eff_pool);
                        } else {
                            for k in 1..=k_hi {
                                ctrl2_dec_0clean(b, tmp[bit], w_x[k], &tmp[bit + k..delta], dirty);
                            }
                        }
                        for k in 1..=k_hi {
                            done[bit][k] = true;
                        }
                        progressed = true;
                    }
                }
            }
            if progressed {
                continue;
            }

            // 2) Check if any undone pairs remain; count how many pairs each candidate k would execute!
            let mut best_k: Option<usize> = None;
            let mut best_score: usize = 0;
            let mut best_only_top = true;

            for k in 1..delta {
                let mut sim_done = done.clone();
                let mut count = 0usize;
                let mut only_top = true;
                loop {
                    let mut step = false;
                    for bit in bit_start..(delta - k) {
                        if !sim_done[bit][k] && is_ready(bit, &sim_done) {
                            sim_done[bit][k] = true;
                            count += 1;
                            if bit + k < delta - 1 {
                                only_top = false;
                            }
                            step = true;
                        }
                    }
                    if !step {
                        break;
                    }
                }
                if count == 0 {
                    continue;
                }
                let better = match best_k {
                    None => true,
                    Some(bk) => {
                        if best_only_top && !only_top {
                            true
                        } else if !best_only_top && only_top {
                            false
                        } else if count != best_score {
                            count > best_score
                        } else {
                            k > bk
                        }
                    }
                };
                if better {
                    best_k = Some(k);
                    best_score = count;
                    best_only_top = only_top;
                }
            }

            let Some(k) = best_k else {
                break;
            };

            if best_only_top && best_score == 1 {
                let bit = delta - 1 - k;
                toggle_eff_bit_0clean(
                    b, early, env, k, la_delta, is_y_p2, w_x[k], d_inject,
                    &[(tmp[bit], false)], tmp[delta - 1], eff_pool, dirty,
                );
                done[bit][k] = true;
                continue;
            }

            toggle_eff_bit_0clean(
                b, early, env, k, la_delta, is_y_p2, w_x[k], d_inject, &[], p0, aux_p2, dirty,
            );
            loop {
                let mut step = false;
                for bit in bit_start..(delta - k) {
                    if !done[bit][k] && is_ready(bit, &done) {
                        ctrl2_dec_0clean(b, tmp[bit], p0, &tmp[bit + k..delta], dirty);
                        done[bit][k] = true;
                        step = true;
                    }
                }
                if !step {
                    break;
                }
            }
            toggle_eff_bit_0clean(
                b, early, env, k, la_delta, is_y_p2, w_x[k], d_inject, &[], p0, aux_p2, dirty,
            );
        }

        b.x(la_delta[5]);

        if use_tmp0_pool {
            // Restore tmp[0] back to 1 ^ (ext[0] & eff_v[0])!
            toggle_tmp0(b);
        }
    }

    // Restore `la_delta` back to `LB_delta` identically!
    b.x(c_which);
    ctrl_add_mod(b, c_which, la_delta, diff, true, pool);
    b.x(c_which);
}

// ============================================================================
// Public Drop-In API: `toggle_canonical_c_which_lowpool` (`pool.len() <= 1`)
// ============================================================================

/// Low-pool (`pool.len() ∈ {0, 1}`) canonical `c_which` toggle on the REAL `(la_delta, diff)` ring
/// (no separate `u_lb` register; `la_delta` holds `LB_delta` on entry AND is restored on exit).
///
/// Matches `bezout_trunc::toggle_canonical_c_which` identically for ALL `early`, `env`, `par_sym`,
/// including Late edge `env <= 33` (`LA == 0` and `LB == 1` virtual-`B`) with `0` extra allocations!
#[allow(clippy::too_many_arguments)]
pub fn toggle_canonical_c_which_lowpool(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta on entry & exit
    diff: &[QubitId],
    w_x0: QubitId,
    w_y0: QubitId,
    c_which: QubitId,
    par_sym: Option<QubitId>,
    pool: &[QubitId], // pool.len() in {0, 1} (or >= 2)
    dirty: &[QubitId],
) {
    assert_eq!(la_delta.len(), 6);
    assert_eq!(diff.len(), 6);
    assert!(dirty.len() >= 8, "toggle_canonical_c_which_lowpool needs >= 8 dirty wires");

    let Some(par_q) = par_sym else {
        // Plain canonical c_which: Early !w_x0, Late eff_b0
        if early {
            b.x(c_which);
            b.cx(w_x0, c_which);
        } else {
            b.cx(w_y0, c_which);
            if env <= 33 {
                let target = (33 - env) as usize;
                b.x(la_delta[5]);
                eq6_gated_fast(b, la_delta, target, &[(w_y0, true)], c_which, pool, dirty);
                b.x(la_delta[5]);
            }
        }
        return;
    };

    if early || env >= 34 {
        // Both Early AND Late bulk (env >= 34): (!w_x0) ^ (w_x0 & w_y0 & par_q)
        b.x(c_which);
        b.cx(w_x0, c_which);
        if !pool.is_empty() {
            b.and_c(w_x0, w_y0, pool[0]);
            b.ccx(pool[0], par_q, c_which);
            b.and_u(w_x0, w_y0, pool[0]);
        } else {
            and_dirty_safe(b, &[(w_x0, false), (w_y0, false), (par_q, false)], c_which, dirty);
        }
        return;
    }

    // Late edge (env <= 33), par-symmetric:
    //   eff_a0 = w_x0 & [LA != 0] = w_x0 ^ (w_x0 & [LA == 0])   (where LA==0 <=> u_la == 32-env)
    //   eff_b0 = w_y0 ^ (!w_y0 & [LB == 1])                     (where LB==1 <=> u_lb == 33-env)
    //   c_which ^= (!eff_a0) ^ (eff_a0 & eff_b0 & par_q)
    //            = 1 ^ eff_a0 ^ (eff_a0 & eff_b0 & par_q)
    let t_lb1 = (33 - env) as usize;
    let t_la0 = 32usize.saturating_sub(env as usize); // only used when env <= 32

    if !pool.is_empty() {
        // FAST `pool = 1` path: materialize clean `eb0 = pool[0]` while `la_delta == LB_delta`,
        // switch `la_delta` to `LA_delta`, apply `1 ^ ea0 ^ (ea0 & eb0 & par_q)` cleanly, switch back & uncompute `eb0`!
        let eb0 = pool[0];
        let rest_pool = &pool[1..];
        b.cx(w_y0, eb0);
        b.x(la_delta[5]);
        eq6_gated_fast(b, la_delta, t_lb1, &[(w_y0, true)], eb0, rest_pool, dirty);
        b.x(la_delta[5]);

        add_mod(b, la_delta, diff, false, rest_pool); // la_delta is now LA_delta!
        b.x(la_delta[5]);
        // c_which ^= 1 ^ ea0 ^ (ea0 & eb0 & par_q)
        b.x(c_which);
        b.cx(w_x0, c_which);
        if env <= 32 {
            eq6_gated_fast(b, la_delta, t_la0, &[(w_x0, false)], c_which, rest_pool, dirty);
        }
        and_dirty_safe(b, &[(w_x0, false), (eb0, false), (par_q, false)], c_which, dirty);
        if env <= 32 {
            eq6_gated_fast(
                b, la_delta, t_la0, &[(w_x0, false), (eb0, false), (par_q, false)], c_which, rest_pool, dirty,
            );
        }
        b.x(la_delta[5]);
        add_mod(b, la_delta, diff, true, rest_pool); // restore LB_delta!

        b.x(la_delta[5]);
        eq6_gated_fast(b, la_delta, t_lb1, &[(w_y0, true)], eb0, rest_pool, dirty);
        b.x(la_delta[5]);
        b.cx(w_y0, eb0);
    } else {
        // EXACT `pool = 0` path: dirty-conjugate `eb0` on `d0 = dirty[0]` using real `(la_delta, diff)`!
        let d0 = dirty[0];
        let d_rest = &dirty[1..];

        let toggle_eb0_into_d0 = |b: &mut B| {
            // Assumes la_delta == LB_delta!
            b.cx(w_y0, d0);
            b.x(la_delta[5]);
            eq6_gated_fast(b, la_delta, t_lb1, &[(w_y0, true)], d0, &[], d_rest);
            b.x(la_delta[5]);
        };
        let apply_ea0_d0_par = |b: &mut B| {
            // Assumes la_delta == LA_delta (with la_delta[5] X-flipped -> u_la)!
            and_dirty_safe(b, &[(w_x0, false), (d0, false), (par_q, false)], c_which, d_rest);
            if env <= 32 {
                eq6_gated_fast(
                    b, la_delta, t_la0, &[(w_x0, false), (d0, false), (par_q, false)], c_which, &[], d_rest,
                );
            }
        };

        // 1) Toggle d0 ^= eb0 while la_delta == LB_delta
        toggle_eb0_into_d0(b);
        // 2) Switch la_delta -> LA_delta: apply (1 ^ ea0) + (ea0 & (d0_init ^ eb0) & par_q)
        add_mod(b, la_delta, diff, false, &[]);
        b.x(la_delta[5]);
        b.x(c_which);
        b.cx(w_x0, c_which);
        if env <= 32 {
            eq6_gated_fast(b, la_delta, t_la0, &[(w_x0, false)], c_which, &[], d_rest);
        }
        apply_ea0_d0_par(b);
        b.x(la_delta[5]);
        // 3) Switch back to LB_delta: restore d0 -> d0_init
        add_mod(b, la_delta, diff, true, &[]);
        toggle_eb0_into_d0(b);
        // 4) Switch to LA_delta: cancel (ea0 & d0_init & par_q), then restore LB_delta!
        add_mod(b, la_delta, diff, false, &[]);
        b.x(la_delta[5]);
        apply_ea0_d0_par(b);
        b.x(la_delta[5]);
        add_mod(b, la_delta, diff, true, &[]);
    }
}

// ============================================================================
// REAL RUST `Simulator` VERIFICATION SUITE (VALUES + PHASE + ARBITRARY DIRTY + REAL WALKS)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{BitId, Op, NO_BIT};
    use crate::point_add::bezout_trunc::{core_funnel_slice, funnel_shift_down};
    use crate::point_add::layout3_seam::p_lo;
    use crate::point_add::t1a5_s03::T1A5_ENV_OPT_267;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
    }

    fn max_bit_id(ops: &[Op]) -> usize {
        let mut mx = 1usize;
        for op in ops {
            if op.c_target != NO_BIT {
                mx = mx.max(op.c_target.0 as usize + 1);
            }
            if op.c_condition != NO_BIT {
                mx = mx.max(op.c_condition.0 as usize + 1);
            }
        }
        mx
    }

    fn set_bit_shot<R: sha3::digest::XofReader>(sim: &mut Simulator<'_, R>, q: QubitId, v: u64, shot: usize) {
        let mask = 1u64 << shot;
        if (v & 1) == 1 {
            sim.qubits[q.0 as usize] |= mask;
        } else {
            sim.qubits[q.0 as usize] &= !mask;
        }
    }

    fn get_bit_shot<R: sha3::digest::XofReader>(sim: &Simulator<'_, R>, q: QubitId, shot: usize) -> u64 {
        (sim.qubits[q.0 as usize] >> shot) & 1
    }

    fn set_reg_shot<R: sha3::digest::XofReader>(sim: &mut Simulator<'_, R>, reg: &[QubitId], v: u64, shot: usize) {
        for (i, &q) in reg.iter().enumerate() {
            set_bit_shot(sim, q, (v >> i) & 1, shot);
        }
    }

    fn get_reg_shot<R: sha3::digest::XofReader>(sim: &Simulator<'_, R>, reg: &[QubitId], shot: usize) -> u64 {
        let mut v = 0u64;
        for (i, &q) in reg.iter().enumerate() {
            v |= get_bit_shot(sim, q, shot) << i;
        }
        v
    }

    fn modinv_pow2(a: u64, d: usize) -> u64 {
        assert_eq!(a & 1, 1, "modinv_pow2 requires odd a");
        let mask = (1u64 << d) - 1;
        let mut x = 1u64;
        for _ in 0..6 {
            x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x))) & mask;
        }
        assert_eq!((a.wrapping_mul(x)) & mask, 1);
        x
    }

    #[test]
    fn test_sub_from_p_lo_gen_exact() {
        let mut rng = Rng(0xA11CE_20261210);
        for d in 2..=16usize {
            let mut b = B::new();
            let tmp = b.alloc_n(d);
            let dirty = b.alloc_n(16);
            let live_entry = b.live;
            sub_from_p_lo_gen(&mut b, &tmp, &dirty);
            assert_eq!(b.peak, live_entry, "sub_from_p_lo_gen allocated clean wires at d={d}");

            let mut h = sha3::Shake256::default();
            h.update(b"t10y-lowpool-sub-plo-");
            h.update(&d.to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(b.width() as usize, max_bit_id(&b.ops), &mut xof);
            let mask = (1u64 << d) - 1;
            let pv = p_lo(d);
            let mut exp = [0u64; 64];
            let mut d_init = [0u64; 64];
            for shot in 0..64 {
                let tv = rng.next() & mask;
                let dv = rng.next() & 0xFFFF;
                set_reg_shot(&mut sim, &tmp, tv, shot);
                set_reg_shot(&mut sim, &dirty, dv, shot);
                exp[shot] = pv.wrapping_sub(tv) & mask;
                d_init[shot] = dv;
            }
            sim.apply_iter(b.ops.iter());
            assert_eq!(sim.phase, 0, "phase error in sub_from_p_lo_gen d={d}");
            for shot in 0..64 {
                assert_eq!(get_reg_shot(&sim, &tmp, shot), exp[shot], "d={d} shot={shot}");
                assert_eq!(get_reg_shot(&sim, &dirty, shot), d_init[shot], "dirty corrupted d={d}");
            }
        }
    }

    #[test]
    fn test_ge6_dirty_opt_tz_exhaustive() {
        let mut rng = Rng(0x6E67_20261210);
        for thresh in [-2isize, 0, 1, 2, 4, 7, 8, 15, 16, 24, 31, 32, 33, 40, 48, 56, 62, 63, 64, 66] {
            for g_len in 0..=2usize {
                let mut b = B::new();
                let u = b.alloc_n(6);
                let g = b.alloc_n(g_len);
                let out = b.alloc();
                let dirty = b.alloc_n(16);
                let live_entry = b.live;
                let glits: Vec<(QubitId, bool)> = g.iter().enumerate().map(|(i, &q)| (q, i == 1)).collect();
                ge_const_dirty_opt_tz(&mut b, &u, thresh, out, &glits, &dirty);
                assert_eq!(b.peak, live_entry);

                let mut h = sha3::Shake256::default();
                h.update(b"t10y-lowpool-ge6-");
                h.update(&thresh.to_le_bytes());
                h.update(&g_len.to_le_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(b.width() as usize, max_bit_id(&b.ops), &mut xof);
                let mut exp_out = [0u64; 64];
                let mut d_init = [0u64; 64];
                for u_val in 0..64usize {
                    let gv = rng.next() & ((1u64 << g_len) - 1);
                    let oi = rng.next() & 1;
                    let dv = rng.next() & 0xFFFF;
                    set_reg_shot(&mut sim, &u, u_val as u64, u_val);
                    set_reg_shot(&mut sim, &g, gv, u_val);
                    set_bit_shot(&mut sim, out, oi, u_val);
                    set_reg_shot(&mut sim, &dirty, dv, u_val);
                    let g_ok = match g_len {
                        0 => true,
                        1 => (gv & 1) == 1,
                        2 => (gv & 1) == 1 && ((gv >> 1) & 1) == 0,
                        _ => unreachable!(),
                    };
                    let cond = g_ok && (u_val as isize >= thresh);
                    exp_out[u_val] = oi ^ u64::from(cond);
                    d_init[u_val] = dv;
                }
                sim.apply_iter(b.ops.iter());
                assert_eq!(sim.phase, 0);
                for shot in 0..64 {
                    assert_eq!(get_bit_shot(&sim, out, shot), exp_out[shot], "thresh={thresh} g={g_len} u={shot}");
                    assert_eq!(get_reg_shot(&sim, &dirty, shot), d_init[shot]);
                }
            }
        }
    }

    /// Run real-Simulator check (values + phase + Hmr-repay round-trip + arbitrary dirty + 0-alloc)
    /// for one `(delta, early, env, pool_n, use_d_inject)` configuration. Returns exact static Toffoli.
    fn verify_kernel_config(
        delta: usize,
        early: bool,
        env: u16,
        pool_n: usize,
        use_d_inject: bool,
        n_batches: usize,
    ) -> u64 {
        let mut b = B::new();
        let la_delta = b.alloc_n(6);
        let diff = b.alloc_n(6);
        let c_which = b.alloc();
        let ext = b.alloc_n(delta);
        let w_x = b.alloc_n(delta);
        let w_y = b.alloc_n(delta);
        let tmp = b.alloc_n(delta);
        let pool = b.alloc_n(pool_n);
        let dirty = b.alloc_n(16);
        let d_q = if use_d_inject { Some(b.alloc()) } else { None };
        let live_entry = b.live;

        let t0 = b.tof;
        bezout_kernel_edge_lowpool(
            &mut b, delta, early, env, &la_delta, &diff, c_which, &ext, &w_x, &w_y, &tmp, &pool, &dirty, d_q,
        );
        let kernel_tof = b.tof - t0;
        assert_eq!(
            b.peak, live_entry,
            "ALLOC VIOLATION d={delta} early={early} env={env} pool={pool_n} d_inj={use_d_inject}: peak {} > {}",
            b.peak, live_entry
        );

        // Also build a round-trip Hmr(tmp) -> m_drop + re-run kernel + z_if(tmp, m_drop) phase test!
        let mut b_rt = B::new();
        let rt_la = b_rt.alloc_n(6);
        let rt_df = b_rt.alloc_n(6);
        let rt_cw = b_rt.alloc();
        let rt_ext = b_rt.alloc_n(delta);
        let rt_wx = b_rt.alloc_n(delta);
        let rt_wy = b_rt.alloc_n(delta);
        let rt_tmp = b_rt.alloc_n(delta);
        let rt_pool = b_rt.alloc_n(pool_n);
        let rt_dirty = b_rt.alloc_n(16);
        let rt_dq = if use_d_inject { Some(b_rt.alloc()) } else { None };
        bezout_kernel_edge_lowpool(
            &mut b_rt, delta, early, env, &rt_la, &rt_df, rt_cw, &rt_ext, &rt_wx, &rt_wy, &rt_tmp, &rt_pool, &rt_dirty, rt_dq,
        );
        let m_drop: Vec<BitId> = b_rt.fresh_bits(delta);
        for j in 0..delta {
            b_rt.hmr_to(rt_tmp[j], m_drop[j]);
        }
        bezout_kernel_edge_lowpool(
            &mut b_rt, delta, early, env, &rt_la, &rt_df, rt_cw, &rt_ext, &rt_wx, &rt_wy, &rt_tmp, &rt_pool, &rt_dirty, rt_dq,
        );
        for j in 0..delta {
            b_rt.z_if(rt_tmp[j], m_drop[j]);
        }

        let mask = (1u64 << delta) - 1;
        let pv = p_lo(delta);
        let mut rng = Rng(
            0xBE20_0001
                ^ ((delta as u64) << 24)
                ^ ((env as u64) << 8)
                ^ ((pool_n as u64) << 4)
                ^ (u64::from(early) << 1)
                ^ u64::from(use_d_inject),
        );

        for batch in 0..n_batches {
            let mut h = sha3::Shake256::default();
            h.update(b"t10y-lowpool-edge-sim-");
            h.update(&delta.to_le_bytes());
            h.update(&env.to_le_bytes());
            h.update(&pool_n.to_le_bytes());
            h.update(&batch.to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(b.width() as usize, max_bit_id(&b.ops), &mut xof);

            let mut h2 = sha3::Shake256::default();
            h2.update(b"t10y-lowpool-edge-rt-");
            h2.update(&delta.to_le_bytes());
            h2.update(&env.to_le_bytes());
            h2.update(&batch.to_le_bytes());
            let mut xof2 = h2.finalize_xof();
            let mut sim_rt = Simulator::new(b_rt.width() as usize, max_bit_id(&b_rt.ops), &mut xof2);

            let mut exp_tmp = [0u64; 64];
            let mut init_lb_d = [0u64; 64];
            let mut init_diff = [0u64; 64];
            let mut init_cw = [0u64; 64];
            let mut init_ext = [0u64; 64];
            let mut init_wx = [0u64; 64];
            let mut init_wy = [0u64; 64];
            let mut init_dirty = [0u64; 64];
            let mut init_d = [0u64; 64];

            for shot in 0..64 {
                // Deliberately stress boundary lengths: DONE (LA=0, LB=1), LA=1..D, LB=1..D, LA==env+31!
                let (la, lb) = if !early {
                    let lo_l = (env as isize - 32).max(0) as usize;
                    let hi_l = (env as usize + 31).min(256);
                    let la = if shot == 0 && lo_l == 0 {
                        0
                    } else if shot <= delta && lo_l <= shot && shot <= hi_l {
                        shot
                    } else {
                        lo_l + (rng.next() as usize % (hi_l - lo_l + 1))
                    };
                    let lb_lo = lo_l.max(1);
                    let lb = if shot == 0 && lb_lo == 1 {
                        1
                    } else if shot >= 1 && shot <= delta && lb_lo <= shot && shot <= hi_l {
                        shot
                    } else {
                        lb_lo + (rng.next() as usize % (hi_l - lb_lo + 1))
                    };
                    (la, lb)
                } else {
                    let lo_l = (env as isize - 32).max(1) as usize;
                    let hi_l = (env as usize + 31).min(256);
                    let la = if shot < delta && 256 - shot >= lo_l && 256 - shot <= hi_l {
                        256 - shot
                    } else {
                        lo_l + (rng.next() as usize % (hi_l - lo_l + 1))
                    };
                    let lb = lo_l + (rng.next() as usize % (hi_l - lo_l + 1));
                    (la, lb)
                };

                // Compute effective A/B (or tB/tA) from raw packed bits wxd, wyd BEFORE cswap_regs(cw, wxd, wyd)
                let mut wxd_raw = rng.next() & mask;
                let mut wyd_raw = rng.next() & mask;
                let d_val = if use_d_inject {
                    if !early && la == 0 { 0 } else { rng.next() & 1 }
                } else {
                    0
                };

                let (eff_x, eff_y) = if !early {
                    let mut ea = if la >= delta { wxd_raw } else { wxd_raw & ((1u64 << la) - 1) };
                    if use_d_inject && la < delta {
                        ea |= d_val << la;
                    }
                    let eb = if lb - 1 >= delta {
                        wyd_raw
                    } else {
                        (wyd_raw & ((1u64 << (lb - 1)) - 1)) | (1u64 << (lb - 1))
                    };
                    (ea, eb)
                } else {
                    let w_x_v = (257usize.saturating_sub(la)).min(delta);
                    let w_y_v = (257usize.saturating_sub(lb)).min(delta);
                    let mut etb = if w_x_v >= delta { wxd_raw } else { wxd_raw & ((1u64 << w_x_v) - 1) };
                    if use_d_inject && 256 >= la && (256 - la) < delta {
                        etb ^= d_val << (256 - la);
                    }
                    let eta = if w_y_v >= delta { wyd_raw } else { wyd_raw & ((1u64 << w_y_v) - 1) };
                    (etb, eta)
                };

                // Ensure at least one of (eff_x, eff_y) is odd so gcd=1 contract holds!
                let (eff_x, eff_y) = if (eff_x & 1) == 0 && (eff_y & 1) == 0 {
                    if !early {
                        // Force B odd (or A odd if LA>=1)
                        if lb >= 2 {
                            wyd_raw |= 1;
                            (eff_x, eff_y | 1)
                        } else {
                            unreachable!("LB=1 already has eff_y=1 odd");
                        }
                    } else {
                        wxd_raw ^= 1;
                        (eff_x ^ 1, eff_y)
                    }
                } else {
                    (eff_x, eff_y)
                };

                // Pick valid c_which so odd_d is odd (post-cswap_regs(cw, wxd, wyd): w_x = odd_d, w_y = other):
                // cw=0 => w_x=wxd (X), w_y=wyd (Y); cw=1 => w_x=wyd (Y), w_y=wxd (X)!
                let cw = if (eff_x & 1) == 1 && (eff_y & 1) == 1 {
                    rng.next() & 1
                } else if (eff_y & 1) == 1 {
                    1
                } else {
                    0
                };
                let (wx_post, wy_post, odd_d, other_v) = if cw == 0 {
                    (wxd_raw, wyd_raw, eff_x, eff_y)
                } else {
                    (wyd_raw, wxd_raw, eff_y, eff_x)
                };
                assert_eq!(odd_d & 1, 1);

                let ext_v = rng.next() & mask;
                let lb_d = ((lb as isize - env as isize).rem_euclid(64)) as u64;
                let df = ((la as isize - lb as isize).rem_euclid(64)) as u64;
                let dirty_v = rng.next() & 0xFFFF;
                let want = pv.wrapping_sub(ext_v.wrapping_mul(other_v)).wrapping_mul(modinv_pow2(odd_d, delta)) & mask;

                exp_tmp[shot] = want;
                init_lb_d[shot] = lb_d;
                init_diff[shot] = df;
                init_cw[shot] = cw;
                init_ext[shot] = ext_v;
                init_wx[shot] = wx_post;
                init_wy[shot] = wy_post;
                init_dirty[shot] = dirty_v;
                init_d[shot] = d_val;

                for (s, la_r, df_r, cw_q, ex_r, wx_r, wy_r, dr_r, dq_o) in [
                    (&mut sim, &la_delta, &diff, c_which, &ext, &w_x, &w_y, &dirty, d_q),
                    (&mut sim_rt, &rt_la, &rt_df, rt_cw, &rt_ext, &rt_wx, &rt_wy, &rt_dirty, rt_dq),
                ] {
                    set_reg_shot(s, la_r, lb_d, shot);
                    set_reg_shot(s, df_r, df, shot);
                    set_bit_shot(s, cw_q, cw, shot);
                    set_reg_shot(s, ex_r, ext_v, shot);
                    set_reg_shot(s, wx_r, wx_post, shot);
                    set_reg_shot(s, wy_r, wy_post, shot);
                    set_reg_shot(s, dr_r, dirty_v, shot);
                    if let Some(dq) = dq_o {
                        set_bit_shot(s, dq, d_val, shot);
                    }
                }
            }

            sim.apply_iter(b.ops.iter());
            assert_eq!(
                sim.phase, 0,
                "NONZERO PHASE d={delta} early={early} env={env} pool={pool_n} d_inj={use_d_inject}"
            );
            sim_rt.apply_iter(b_rt.ops.iter());
            assert_eq!(
                sim_rt.phase, 0,
                "NONZERO HMR-REPAY PHASE d={delta} early={early} env={env} pool={pool_n} d_inj={use_d_inject}"
            );

            for shot in 0..64 {
                assert_eq!(
                    get_reg_shot(&sim, &tmp, shot),
                    exp_tmp[shot],
                    "VALUE MISMATCH d={delta} early={early} env={env} pool={pool_n} d_inj={use_d_inject} batch={batch} shot={shot}"
                );
                assert_eq!(get_reg_shot(&sim_rt, &rt_tmp, shot), exp_tmp[shot]);
                assert_eq!(get_reg_shot(&sim, &la_delta, shot), init_lb_d[shot], "la_delta corrupted");
                assert_eq!(get_reg_shot(&sim, &diff, shot), init_diff[shot], "diff corrupted");
                assert_eq!(get_bit_shot(&sim, c_which, shot), init_cw[shot], "c_which corrupted");
                assert_eq!(get_reg_shot(&sim, &ext, shot), init_ext[shot], "ext corrupted");
                assert_eq!(get_reg_shot(&sim, &w_x, shot), init_wx[shot], "w_x corrupted");
                assert_eq!(get_reg_shot(&sim, &w_y, shot), init_wy[shot], "w_y corrupted");
                assert_eq!(get_reg_shot(&sim, &pool, shot), 0, "pool not restored to |0>");
                assert_eq!(get_reg_shot(&sim, &dirty, shot), init_dirty[shot], "dirty corrupted!");
                if let Some(dq) = d_q {
                    assert_eq!(get_bit_shot(&sim, dq, shot), init_d[shot], "d_inject corrupted");
                }
            }
        }

        kernel_tof
    }

    #[test]
    fn test_late_l2_edge_lowpool_d5_d6_d7_values_phase_dirty() {
        println!("\n=== REAL-SIMULATOR LATE L2 EDGE KERNEL VERIFICATION (D=5..7, pool=0..1, d_inject=None/Some) ===");
        let test_envs: [u16; 12] = [0, 4, 8, 13, 19, 28, 32, 33, 36, 37, 38, 39];
        for delta in [5usize, 6, 7] {
            for pool_n in [1usize, 0] {
                for use_d in [false, true] {
                    // Verify ALL stress envs including first edge slots s=204 (env=37) & s=203 (env=39)!
                    for &env in &test_envs {
                        if env < 33 + delta as u16 {
                            let _ = verify_kernel_config(delta, false, env, pool_n, use_d, 4);
                        }
                    }
                    // Also compute exact S03 L2 edge band average T/slot (all s >= 128 where env < 33 + delta)
                    let mut band_sum = 0u64;
                    let mut band_cnt = 0usize;
                    let mut s230_t = 0u64;
                    for s in 128..267 {
                        let env = T1A5_ENV_OPT_267[s];
                        if env < 33 + delta as u16 {
                            let mut b = B::new();
                            let la_d = b.alloc_n(6);
                            let df = b.alloc_n(6);
                            let cw = b.alloc();
                            let ext = b.alloc_n(delta);
                            let wx = b.alloc_n(delta);
                            let wy = b.alloc_n(delta);
                            let tmp = b.alloc_n(delta);
                            let pl = b.alloc_n(pool_n);
                            let dr = b.alloc_n(16);
                            let dq = if use_d { Some(b.alloc()) } else { None };
                            let t0 = b.tof;
                            bezout_kernel_edge_lowpool(
                                &mut b, delta, false, env, &la_d, &df, cw, &ext, &wx, &wy, &tmp, &pl, &dr, dq,
                            );
                            let dt = b.tof - t0;
                            band_sum += dt;
                            band_cnt += 1;
                            if s == 230 {
                                s230_t = dt;
                            }
                        }
                    }
                    println!(
                        "  Late L2 D={delta} pool={pool_n} d_inj={:<5} | s230(env=19)={:5} T | S03 L2 ({:2} slots): avg {:6.1} T/slot, 1x={:6.1}k/div, 0.5x remat(2x)={:6.1}k",
                        use_d,
                        s230_t,
                        band_cnt,
                        band_sum as f64 / band_cnt as f64,
                        band_sum as f64 / 1000.0,
                        band_sum as f64 / 1000.0,
                    );
                }
            }
        }
    }

    #[test]
    fn test_early_e0_edge_lowpool_d12_d13_values_phase_dirty() {
        println!("\n=== REAL-SIMULATOR EARLY E0 EDGE KERNEL VERIFICATION (D=12..13, pool=0..1, d_inject=None/Some) ===");
        let test_envs: [u16; 7] = [256, 254, 248, 224, 218, 214, 213];
        for delta in [12usize, 13] {
            for pool_n in [1usize, 0] {
                for use_d in [false, true] {
                    for &env in &test_envs {
                        let _ = verify_kernel_config(delta, true, env, pool_n, use_d, 2);
                    }
                    let mut band_sum = 0u64;
                    let mut band_cnt = 0usize;
                    let mut s10_t = 0u64;
                    let mut s30_t = 0u64;
                    for s in 1..36 {
                        let env = T1A5_ENV_OPT_267[s];
                        let mut b = B::new();
                        let la_d = b.alloc_n(6);
                        let df = b.alloc_n(6);
                        let cw = b.alloc();
                        let ext = b.alloc_n(delta);
                        let wx = b.alloc_n(delta);
                        let wy = b.alloc_n(delta);
                        let tmp = b.alloc_n(delta);
                        let pl = b.alloc_n(pool_n);
                        let dr = b.alloc_n(16);
                        let dq = if use_d { Some(b.alloc()) } else { None };
                        let t0 = b.tof;
                        bezout_kernel_edge_lowpool(
                            &mut b, delta, true, env, &la_d, &df, cw, &ext, &wx, &wy, &tmp, &pl, &dr, dq,
                        );
                        let dt = b.tof - t0;
                        band_sum += dt;
                        band_cnt += 1;
                        if s == 10 { s10_t = dt; }
                        if s == 30 { s30_t = dt; }
                    }
                    println!(
                        "  Early E0 D={delta:2} pool={pool_n} d_inj={:<5} | s10={:5} T s30={:5} T | E0 ({band_cnt} slots): avg {:7.1} T/slot, 1x={:6.1}k/div",
                        use_d, s10_t, s30_t, band_sum as f64 / band_cnt as f64, band_sum as f64 / 1000.0,
                    );
                }
            }
        }
    }

    #[test]
    fn test_toggle_canonical_c_which_lowpool_exact() {
        println!("\n=== REAL-SIMULATOR toggle_canonical_c_which_lowpool VERIFICATION (REAL la_delta+diff, pool=0..1) ===");
        let mut rng = Rng(0xC0DE_20261210);
        for &(early, env) in &[(false, 0u16), (false, 19), (false, 32), (false, 33), (false, 34), (true, 245)] {
            for pool_n in [1usize, 0] {
                for use_par in [false, true] {
                    let mut b = B::new();
                    let la_delta = b.alloc_n(6);
                    let diff = b.alloc_n(6);
                    let wx0 = b.alloc();
                    let wy0 = b.alloc();
                    let cw = b.alloc();
                    let par_q = if use_par { Some(b.alloc()) } else { None };
                    let pool = b.alloc_n(pool_n);
                    let dirty = b.alloc_n(12);
                    let live_entry = b.live;
                    let t0 = b.tof;
                    toggle_canonical_c_which_lowpool(
                        &mut b, early, env, &la_delta, &diff, wx0, wy0, cw, par_q, &pool, &dirty,
                    );
                    let dt = b.tof - t0;
                    assert_eq!(b.peak, live_entry);

                    let mut h = sha3::Shake256::default();
                    h.update(b"t10y-lowpool-cw-");
                    h.update(&env.to_le_bytes());
                    h.update(&pool_n.to_le_bytes());
                    let mut xof = h.finalize_xof();
                    let mut sim = Simulator::new(b.width() as usize, max_bit_id(&b.ops), &mut xof);

                    let mut exp_cw = [0u64; 64];
                    let mut init_lb = [0u64; 64];
                    let mut init_df = [0u64; 64];
                    let mut init_dr = [0u64; 64];

                    for shot in 0..64 {
                        let lo_l = (env as isize - 32).max(0) as usize;
                        let hi_l = (env as usize + 31).min(256);
                        let la = if !early && shot < 8 && lo_l == 0 {
                            0
                        } else {
                            lo_l + (rng.next() as usize % (hi_l - lo_l + 1))
                        };
                        let lb_lo = lo_l.max(1);
                        let lb = if !early && (shot % 8 == 1) && lb_lo == 1 {
                            1
                        } else {
                            lb_lo + (rng.next() as usize % (hi_l - lb_lo + 1))
                        };
                        let lb_d = ((lb as isize - env as isize).rem_euclid(64)) as u64;
                        let df = ((la as isize - lb as isize).rem_euclid(64)) as u64;
                        let x0 = rng.next() & 1;
                        let y0 = rng.next() & 1;
                        let ci = rng.next() & 1;
                        let pv = rng.next() & 1;
                        let dr = rng.next() & 0xFFF;

                        set_reg_shot(&mut sim, &la_delta, lb_d, shot);
                        set_reg_shot(&mut sim, &diff, df, shot);
                        set_bit_shot(&mut sim, wx0, x0, shot);
                        set_bit_shot(&mut sim, wy0, y0, shot);
                        set_bit_shot(&mut sim, cw, ci, shot);
                        if let Some(pq) = par_q {
                            set_bit_shot(&mut sim, pq, pv, shot);
                        }
                        set_reg_shot(&mut sim, &dirty, dr, shot);

                        let want = if use_par {
                            if early {
                                (1 ^ x0) ^ (x0 & y0 & pv)
                            } else {
                                let ea0 = if la >= 1 { x0 } else { 0 };
                                let eb0 = if lb >= 2 { y0 } else { 1 };
                                (1 ^ ea0) ^ (ea0 & eb0 & pv)
                            }
                        } else if early {
                            1 ^ x0
                        } else {
                            if lb >= 2 { y0 } else { 1 }
                        };
                        exp_cw[shot] = ci ^ want;
                        init_lb[shot] = lb_d;
                        init_df[shot] = df;
                        init_dr[shot] = dr;
                    }

                    sim.apply_iter(b.ops.iter());
                    assert_eq!(sim.phase, 0);
                    for shot in 0..64 {
                        assert_eq!(get_bit_shot(&sim, cw, shot), exp_cw[shot]);
                        assert_eq!(get_reg_shot(&sim, &la_delta, shot), init_lb[shot]);
                        assert_eq!(get_reg_shot(&sim, &diff, shot), init_df[shot]);
                        assert_eq!(get_reg_shot(&sim, &pool, shot), 0);
                        assert_eq!(get_reg_shot(&sim, &dirty, shot), init_dr[shot]);
                    }
                    if !early && env == 19 && use_par {
                        println!("  Late edge env=19 par=Some pool={pool_n}: static_T = {dt} T (0 errs, 0 phase, 0 dirty)");
                    }
                }
            }
        }
    }

    /// End-to-end REAL packed-ring funnel + `bezout_kernel_edge_lowpool` test on actual `L2` `remat`
    /// states (including wrapped `X_core[0] ^= a1 & d`, `DONE`, `s_fin`, `LB == 1`, and random `dy`).
    #[test]
    fn test_real_packed_ring_l2_remat_funnel_simulator() {
        println!("\n=== REAL PACKED-RING FUNNEL + bezout_kernel_edge_lowpool END-TO-END SIMULATOR TEST ===");
        let mut rng = Rng(0x5EC9_20261210);
        for delta in [5usize, 6, 7] {
            let w_x = 257 - delta;
            let w_y = 256 - delta;
            let mask = (1u64 << delta) - 1;
            let pv = p_lo(delta);
            for &(s, pool_n) in &[(203usize, 1usize), (204, 1), (205, 1), (230, 1), (255, 1), (203, 0), (204, 0), (230, 0), (260, 0)] {
                let env = T1A5_ENV_OPT_267[s];
                if env >= 33 + delta as u16 {
                    continue;
                }
                let mut b = B::new();
                let x_core = b.alloc_n(w_x);
                let y_core = b.alloc_n(w_y);
                let ext = b.alloc_n(delta);
                let tmp = b.alloc_n(delta);
                let la_delta = b.alloc_n(6);
                let diff = b.alloc_n(6);
                let cw = b.alloc();
                let d_q = b.alloc();
                let pool = b.alloc_n(pool_n);
                let dirty = b.alloc_n(16);
                let live_entry = b.live;

                // Exact materialize_ex_repay Late funnel + kernel + un-funnel sequence!
                let (wx_slice, _) = core_funnel_slice(&x_core, delta, false, env);
                let (wy_slice, _) = core_funnel_slice(&y_core, delta, false, env);
                b.begin();
                for i in 0..5 { b.x(la_delta[i]); }
                funnel_shift_down(&mut b, &wx_slice, &la_delta, delta);
                for i in 0..5 { b.x(la_delta[i]); }
                let fx_rec = b.end();
                b.play(&fx_rec, false);

                add_mod(&mut b, &la_delta, &diff, true, &pool);

                b.begin();
                for i in 0..5 { b.x(la_delta[i]); }
                funnel_shift_down(&mut b, &wy_slice, &la_delta, delta);
                for i in 0..5 { b.x(la_delta[i]); }
                let fy_rec = b.end();
                b.play(&fy_rec, false);

                let wxd = &wx_slice[..delta];
                let wyd = &wy_slice[..delta];
                cswap_regs(&mut b, cw, wxd, wyd);
                bezout_kernel_edge_lowpool(
                    &mut b, delta, false, env, &la_delta, &diff, cw, &ext, wxd, wyd, &tmp, &pool, &dirty, Some(d_q),
                );
                cswap_regs(&mut b, cw, wxd, wyd);

                b.play(&fy_rec, true);
                add_mod(&mut b, &la_delta, &diff, false, &pool);
                b.play(&fx_rec, true);

                assert_eq!(b.peak, live_entry, "peak overflow in full packed-ring L2 remat!");

                let mut h = sha3::Shake256::default();
                h.update(b"t10y-lowpool-packed-l2-");
                h.update(&delta.to_le_bytes());
                h.update(&s.to_le_bytes());
                h.update(&pool_n.to_le_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(b.width() as usize, max_bit_id(&b.ops), &mut xof);

                let mut exp_tmp = [0u64; 64];
                let mut x_snap = vec![[0u64; 64]; w_x];
                let mut y_snap = vec![[0u64; 64]; w_y];
                let mut dr_snap = [0u64; 64];

                for shot in 0..64 {
                    // Build valid Late packed ring (A_old in A_drot frame WITH X_core[0] ^= d, B in y_core,
                    // random cofactor bits in lower lanes, testing DONE, LB=1, LA_drot < delta, d=1!)
                    let lo_l = (env as isize - 32).max(0) as usize;
                    let hi_l = (env as usize + 31).min(63);
                    let la_drot = if shot == 0 && lo_l == 0 {
                        0
                    } else if shot <= delta && lo_l <= shot && shot <= hi_l {
                        shot
                    } else {
                        lo_l + (rng.next() as usize % (hi_l - lo_l + 1))
                    };
                    let lb_lo = lo_l.max(1);
                    let lb = if shot == 0 && lb_lo == 1 {
                        1
                    } else if shot >= 1 && shot <= delta && lb_lo <= shot && shot <= hi_l {
                        shot
                    } else {
                        lb_lo + (rng.next() as usize % (hi_l - lb_lo + 1))
                    };
                    let d_val = if la_drot == 0 { 0 } else { rng.next() & 1 };
                    let a_low_mask = if la_drot >= 64 { u64::MAX } else { (1u64 << la_drot) - 1 };
                    let mut a_old = (rng.next() & a_low_mask) | (d_val << la_drot);
                    let mut b_val = (rng.next() & ((1u64 << (lb - 1)) - 1)) | (1u64 << (lb - 1));
                    if (a_old & 1) == 0 && (b_val & 1) == 0 {
                        b_val |= 1;
                    }
                    // Ensure a_old is consistent with la_drot and d_val:
                    if la_drot == 0 {
                        a_old = 0;
                    }
                    let cw_v = if (a_old & 1) == 1 && (b_val & 1) == 1 {
                        rng.next() & 1
                    } else if (b_val & 1) == 1 {
                        1
                    } else {
                        0
                    };
                    let ext_v = rng.next() & mask;
                    let (odd_d, other_v) = if cw_v == 1 {
                        (b_val & mask, a_old & mask)
                    } else {
                        (a_old & mask, b_val & mask)
                    };
                    exp_tmp[shot] = pv.wrapping_sub(ext_v.wrapping_mul(other_v)).wrapping_mul(modinv_pow2(odd_d, delta)) & mask;

                    // Fill x_core and y_core with random garbage cofactor bits + exact A_old (A_drot frame) + B!
                    let mut xc = vec![0u64; w_x];
                    let mut yc = vec![0u64; w_y];
                    for i in 0..w_x { xc[i] = rng.next() & 1; }
                    for i in 0..w_y { yc[i] = rng.next() & 1; }
                    for k in 0..la_drot {
                        xc[w_x - la_drot + k] = (a_old >> k) & 1;
                    }
                    if d_val == 1 {
                        xc[0] ^= 1; // Simulate i.value's wrapped X_core[0] ^= d (AND random non-zero X_core[0] when d=0!)
                    }
                    for k in 0..(lb - 1) {
                        yc[w_x - lb + k] = (b_val >> k) & 1;
                    }
                    for i in 0..w_x {
                        x_snap[i][shot] = xc[i];
                        set_bit_shot(&mut sim, x_core[i], xc[i], shot);
                    }
                    for i in 0..w_y {
                        y_snap[i][shot] = yc[i];
                        set_bit_shot(&mut sim, y_core[i], yc[i], shot);
                    }
                    set_reg_shot(&mut sim, &ext, ext_v, shot);
                    set_reg_shot(&mut sim, &la_delta, ((la_drot as isize - env as isize).rem_euclid(64)) as u64, shot);
                    set_reg_shot(&mut sim, &diff, ((la_drot as isize - lb as isize).rem_euclid(64)) as u64, shot);
                    set_bit_shot(&mut sim, cw, cw_v, shot);
                    set_bit_shot(&mut sim, d_q, d_val, shot);
                    let dr = rng.next() & 0xFFFF;
                    dr_snap[shot] = dr;
                    set_reg_shot(&mut sim, &dirty, dr, shot);
                }

                sim.apply_iter(b.ops.iter());
                assert_eq!(sim.phase, 0, "NONZERO PHASE in packed-ring L2 remat d={delta} s={s} pool={pool_n}");
                for shot in 0..64 {
                    assert_eq!(get_reg_shot(&sim, &tmp, shot), exp_tmp[shot], "d={delta} s={s} pool={pool_n} shot={shot}");
                    assert_eq!(get_reg_shot(&sim, &pool, shot), 0);
                    assert_eq!(get_reg_shot(&sim, &dirty, shot), dr_snap[shot]);
                    for i in 0..w_x {
                        assert_eq!(get_bit_shot(&sim, x_core[i], shot), x_snap[i][shot], "x_core[{i}] corrupted");
                    }
                    for i in 0..w_y {
                        assert_eq!(get_bit_shot(&sim, y_core[i], shot), y_snap[i][shot], "y_core[{i}] corrupted");
                    }
                }
                println!("  Packed-ring L2 remat D={delta} s={s} (env={env:2}) pool={pool_n}: 64/64 PASS (0 val/phase/ring/dirty errs, total_T={} T)", b.tof);
            }
        }
    }

    fn count_tof(ops: &[Op]) -> u64 {
        ops.iter()
            .filter(|op| {
                matches!(
                    op.kind,
                    crate::circuit::OperationType::CCX | crate::circuit::OperationType::CCZ
                )
            })
            .count() as u64
    }

    fn run_postpasses(mut ops: Vec<Op>) -> Vec<Op> {
        let _ = crate::point_add::cancel_adjacent_ccx(&mut ops);
        for _ in 1..=16 {
            let prev = ops.len();
            ops = crate::point_add::truth_simplify::simplify_products(ops);
            if ops.len() == prev {
                break;
            }
        }
        ops = crate::point_add::classical_wide::simplify_products(ops);
        ops = crate::point_add::cond_pass::run_with(ops, "mfsur");
        ops = crate::point_add::frontier_rewrite::apply(ops);
        ops = crate::point_add::lease_pass::run(ops);
        ops
    }

    /// Verify small deltas (D=2,3,4), minimal dirty slice (dirty.len() == max(6, delta)),
    /// AND full production post-passes (value + phase + zero extra qubits!) at D=5,6,7 pool=0,1.
    #[test]
    fn test_postpasses_and_small_deltas_min_dirty_simulator() {
        println!("\n=== POST-PASS EQUIVALENCE (RAW vs POST) & SMALL-DELTA / MIN-DIRTY SIMULATOR CHECK ===");
        // 1. Small deltas D=2,3,4 with minimal dirty.len() == max(6, delta)
        for delta in [2usize, 3, 4] {
            for pool_n in [1usize, 0] {
                for use_d in [false, true] {
                    let _ = verify_kernel_config(delta, false, 19, pool_n, use_d, 2);
                    let _ = verify_kernel_config(delta, true, 248, pool_n, use_d, 2);
                }
            }
        }
        // Minimal dirty slice dirty.len() == max(6, delta) check at D=5,6,7
        let mut rng = Rng(0xD127_20261210);
        for delta in [5usize, 6, 7] {
            for pool_n in [1usize, 0] {
                let mut b = B::new();
                let la_d = b.alloc_n(6);
                let df = b.alloc_n(6);
                let cw = b.alloc();
                let ext = b.alloc_n(delta);
                let wx = b.alloc_n(delta);
                let wy = b.alloc_n(delta);
                let tmp = b.alloc_n(delta);
                let pl = b.alloc_n(pool_n);
                let dr = b.alloc_n(delta.max(6)); // MINIMAL dirty length!
                let dq = b.alloc();
                // Mark non-zero input registers so truth_simplify / classical_wide treat them as unknown
                // (while keeping tmp and pl known-|0>, matching real circuit entry!).
                let mut inputs = Vec::new();
                inputs.extend_from_slice(&la_d);
                inputs.extend_from_slice(&df);
                inputs.push(cw);
                inputs.extend_from_slice(&ext);
                inputs.extend_from_slice(&wx);
                inputs.extend_from_slice(&wy);
                inputs.extend_from_slice(&dr);
                inputs.push(dq);
                b.declare_qubits(0, &inputs);
                let live_entry = b.live;
                bezout_kernel_edge_lowpool(
                    &mut b, delta, false, 19, &la_d, &df, cw, &ext, &wx, &wy, &tmp, &pl, &dr, Some(dq),
                );
                assert_eq!(b.peak, live_entry);
                let raw_t = count_tof(&b.ops);
                let post_ops = run_postpasses(b.ops.clone());
                let post_t = count_tof(&post_ops);
                let mut post_max_q = 0u64;
                for op in &post_ops {
                    for q in [op.q_target, op.q_control1, op.q_control2] {
                        if q != crate::circuit::NO_QUBIT {
                            post_max_q = post_max_q.max(q.0 + 1);
                        }
                    }
                }
                assert!(post_max_q <= b.width(), "post-pass allocated extra qubit: {} > {}", post_max_q, b.width());

                let mut h1 = sha3::Shake256::default();
                h1.update(b"t10y-lowpool-pp-raw-");
                h1.update(&delta.to_le_bytes());
                h1.update(&pool_n.to_le_bytes());
                let mut xof1 = h1.finalize_xof();
                let mut sim_raw = Simulator::new(b.width() as usize, max_bit_id(&b.ops), &mut xof1);

                let mut h2 = sha3::Shake256::default();
                h2.update(b"t10y-lowpool-pp-post-");
                h2.update(&delta.to_le_bytes());
                h2.update(&pool_n.to_le_bytes());
                let mut xof2 = h2.finalize_xof();
                let mut sim_post = Simulator::new(b.width() as usize, max_bit_id(&post_ops), &mut xof2);

                let mask = (1u64 << delta) - 1;
                let pv = p_lo(delta);
                let mut exp = [0u64; 64];
                let mut dr_init = [0u64; 64];
                for shot in 0..64 {
                    let la = (shot % (delta + 3)).min(50);
                    let lb = 1 + (shot % (delta + 2));
                    let dv = if la == 0 { 0 } else { rng.next() & 1 };
                    let wxd_r = rng.next() & mask;
                    let mut wyd_r = rng.next() & mask;
                    let mut ea = if la >= delta { wxd_r } else { wxd_r & ((1u64 << la) - 1) };
                    if la < delta { ea |= dv << la; }
                    let eb = if lb - 1 >= delta { wyd_r } else { (wyd_r & ((1u64 << (lb - 1)) - 1)) | (1u64 << (lb - 1)) };
                    let eb = if (ea & 1) == 0 && (eb & 1) == 0 { wyd_r |= 1; eb | 1 } else { eb };
                    let cw_v = if (ea & 1) == 1 && (eb & 1) == 1 {
                        (shot as u64) & 1
                    } else if (eb & 1) == 1 {
                        1
                    } else {
                        0
                    };
                    let (wx_p, wy_p, od, ov) = if cw_v == 1 { (wyd_r, wxd_r, eb, ea) } else { (wxd_r, wyd_r, ea, eb) };
                    let ex_v = rng.next() & mask;
                    exp[shot] = pv.wrapping_sub(ex_v.wrapping_mul(ov)).wrapping_mul(modinv_pow2(od, delta)) & mask;
                    let lb_d = ((lb as isize - 19).rem_euclid(64)) as u64;
                    let df_v = ((la as isize - lb as isize).rem_euclid(64)) as u64;
                    let drv = rng.next() & ((1u64 << dr.len()) - 1);
                    dr_init[shot] = drv;
                    for s in [&mut sim_raw, &mut sim_post] {
                        set_reg_shot(s, &la_d, lb_d, shot);
                        set_reg_shot(s, &df, df_v, shot);
                        set_bit_shot(s, cw, cw_v, shot);
                        set_reg_shot(s, &ext, ex_v, shot);
                        set_reg_shot(s, &wx, wx_p, shot);
                        set_reg_shot(s, &wy, wy_p, shot);
                        set_reg_shot(s, &dr, drv, shot);
                        set_bit_shot(s, dq, dv, shot);
                    }
                }
                sim_raw.apply_iter(b.ops.iter());
                sim_post.apply_iter(post_ops.iter());
                assert_eq!(sim_raw.phase, 0);
                assert_eq!(sim_post.phase, 0);
                for shot in 0..64 {
                    assert_eq!(get_reg_shot(&sim_raw, &tmp, shot), exp[shot]);
                    assert_eq!(get_reg_shot(&sim_post, &tmp, shot), exp[shot]);
                    assert_eq!(get_reg_shot(&sim_post, &dr, shot), dr_init[shot]);
                    assert_eq!(get_reg_shot(&sim_post, &pl, shot), 0);
                }
                println!(
                    "  Late s230(env=19) D={delta} pool={pool_n} min_dirty={}: RAW={raw_t:4} T -> POST={post_t:4} T (64/64 exact value+phase PASS!)",
                    dr.len()
                );
            }
        }
    }

    /// Generate 64 REAL 256-bit secp256k1 walks (own SHAKE-256 non-gate seed, exact 1-shift stall)
    /// and verify ALL 63/64 real S03 L2 edge slots on the REAL Rust Simulator with packed ring,
    /// i.value X_core[0]^=a1&d wrap, Hmr(tmp) -> z_if phase repayment, and arbitrary dirty wires!
    #[test]
    fn test_real_secp256k1_256bit_walks_all_l2_edge_slots_simulator() {
        use ruint::aliases::U256;
        use sha3::digest::XofReader;

        println!("\n=== 64 REAL 256-BIT secp256k1 WALKS x ALL S03 L2 EDGE SLOTS ON REAL RUST SIMULATOR ===");
        let secp_p: U256 = U256::from_str_radix(
            "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
            16,
        )
        .unwrap();
        let half_p = secp_p >> 1;

        #[derive(Clone, Copy)]
        struct WalkState {
            a_old: U256,
            b: U256,
            ta_old: U256,
            tb: U256,
            la_pre: usize,
            lb: usize,
            a1: u64,
            d: u64,
            la_drot: usize,
            par: u64,
        }

        // Generate 64 real 256-bit secp256k1 walks (exact 1-shift stall, t1a5_fwd_halfwalk.rs:2880!)
        let mut h = sha3::Shake256::default();
        h.update(b"t10y-lowpool-secp256k1-64walks-20261210-own");
        let mut xof = h.finalize_xof();
        let mut walks: Vec<Vec<WalkState>> = Vec::with_capacity(64);

        while walks.len() < 64 {
            let mut buf = [0u8; 32];
            xof.read(&mut buf);
            let mut x = U256::from_le_bytes(buf);
            if x.is_zero() || x >= secp_p {
                continue;
            }
            if x > half_p {
                x = secp_p - x;
            }
            let mut a = secp_p;
            let mut b = x;
            let mut ta = U256::ZERO;
            let mut tb = U256::from(1u64);
            let mut la: usize = 256;
            let mut lb: usize = b.bit_len();
            let mut par: u64 = 0;
            let mut tr = Vec::with_capacity(267);
            let mut in_env = true;
            for s in 0..267usize {
                let env = T1A5_ENV_OPT_267[s] as isize;
                if la == 0 {
                    tr.push(WalkState { a_old: a, b, ta_old: ta, tb, la_pre: 0, lb, a1: 0, d: 0, la_drot: 0, par });
                    continue;
                }
                let a1 = u64::from(a.bit(la - 1));
                let (d, la_drot, a_new, ta_new, la_post) = if a1 == 1 {
                    let sh_raw = la as isize - lb as isize;
                    let d = if sh_raw >= 0 {
                        u64::from((b << (sh_raw as usize)) > a)
                    } else {
                        1
                    };
                    let la_d = la - d as usize;
                    let sh = la_d - lb;
                    let an = a - (b << sh);
                    let tan = ta + (tb << sh);
                    let r = if an.is_zero() {
                        la_d.min(5)
                    } else {
                        (la_d - an.bit_len()).min(5)
                    };
                    (d, la_d, an, tan, la_d - r)
                } else {
                    (0, la, a, ta, la - 1)
                };
                if la_drot as isize - env < -32 || la_drot as isize - env > 31
                    || lb as isize - env < -32 || lb as isize - env > 31
                {
                    in_env = false;
                }
                tr.push(WalkState { a_old: a, b, ta_old: ta, tb, la_pre: la, lb, a1, d, la_drot, par });
                let sw = la_post > 0 && a_new.bit(la_post - 1) && (la_post < lb || (la_post == lb && a_new < b));
                if sw {
                    a = b;
                    b = a_new;
                    ta = tb;
                    tb = ta_new;
                    la = lb;
                    lb = la_post;
                    par ^= 1;
                } else {
                    a = a_new;
                    ta = ta_new;
                    la = la_post;
                }
            }
            if in_env && tr[266].la_pre == 0 {
                walks.push(tr);
            }
        }

        // Verify ALL S03 L2 edge slots on the REAL Rust Simulator across ALL 6 (D, pool) pairs
        // AND BOTH d_inject=Some(d_q) (post-i.value A_drot frame) & d_inject=None (pre-i.value A_pre frame),
        // with BOTH single-pass phase==0 + full state restoration AND doubled Hmr->z_if phase==0!
        let mut rng = Rng(0x256B_20261210);
        for &(delta, pool_n) in &[(5usize, 1usize), (5, 0), (6, 1), (6, 0), (7, 1), (7, 0)] {
            for use_d_inject in [true, false] {
                let w_x = 257 - delta;
                let w_y = 256 - delta;
                let mask = (1u64 << delta) - 1;
                let mut slot_cnt = 0usize;
                let mut total_t = 0u64;
                let mut stalls_hit = 0usize;
                let mut done_hit = 0usize;
                let mut b2_d1_hit = 0usize;

                for s in 128..267usize {
                    let env = T1A5_ENV_OPT_267[s];
                    if env >= 33 + delta as u16 {
                        continue;
                    }
                    slot_cnt += 1;

                    let build_circuit = |doubled_hmr: bool| {
                        let mut b = B::new();
                        let x_core = b.alloc_n(w_x);
                        let y_core = b.alloc_n(w_y);
                        let ext = b.alloc_n(delta);
                        let tmp = b.alloc_n(delta);
                        let la_delta = b.alloc_n(6);
                        let diff = b.alloc_n(6);
                        let cw = b.alloc();
                        let d_q = if use_d_inject { Some(b.alloc()) } else { None };
                        let pool = b.alloc_n(pool_n);
                        let dirty = b.alloc_n(16);
                        let live_entry = b.live;

                        let emit_remat = |b: &mut B| {
                            let (wx_slice, _) = core_funnel_slice(&x_core, delta, false, env);
                            let (wy_slice, _) = core_funnel_slice(&y_core, delta, false, env);
                            b.begin();
                            for i in 0..5 { b.x(la_delta[i]); }
                            funnel_shift_down(b, &wx_slice, &la_delta, delta);
                            for i in 0..5 { b.x(la_delta[i]); }
                            let fx_rec = b.end();
                            b.play(&fx_rec, false);

                            add_mod(b, &la_delta, &diff, true, &pool);

                            b.begin();
                            for i in 0..5 { b.x(la_delta[i]); }
                            funnel_shift_down(b, &wy_slice, &la_delta, delta);
                            for i in 0..5 { b.x(la_delta[i]); }
                            let fy_rec = b.end();
                            b.play(&fy_rec, false);

                            let wxd = &wx_slice[..delta];
                            let wyd = &wy_slice[..delta];
                            cswap_regs(b, cw, wxd, wyd);
                            bezout_kernel_edge_lowpool(
                                b, delta, false, env, &la_delta, &diff, cw, &ext, wxd, wyd, &tmp, &pool, &dirty, d_q,
                            );
                            cswap_regs(b, cw, wxd, wyd);

                            b.play(&fy_rec, true);
                            add_mod(b, &la_delta, &diff, false, &pool);
                            b.play(&fx_rec, true);
                        };

                        let t0 = b.tof;
                        emit_remat(&mut b);
                        let single_t = b.tof - t0;
                        assert_eq!(b.peak, live_entry);

                        if doubled_hmr {
                            let m_drop = b.fresh_bits(delta);
                            for j in 0..delta {
                                b.hmr_to(tmp[j], m_drop[j]);
                            }
                            emit_remat(&mut b);
                            for j in 0..delta {
                                b.z_if(tmp[j], m_drop[j]);
                            }
                        }
                        (b, single_t, x_core, y_core, ext, tmp, la_delta, diff, cw, d_q, pool, dirty)
                    };

                    let (b_one, single_t, x1, y1, ext1, tmp1, la1, df1, cw1, dq1, pl1, dr1) = build_circuit(false);
                    let (b_rt, _, x2, y2, ext2, tmp2, la2, df2, cw2, dq2, pl2, dr2) = build_circuit(true);
                    total_t += single_t;

                    let mut hs1 = sha3::Shake256::default();
                    hs1.update(b"t10y-lowpool-realwalk-single-");
                    hs1.update(&delta.to_le_bytes());
                    hs1.update(&s.to_le_bytes());
                    hs1.update(&pool_n.to_le_bytes());
                    hs1.update(&[u8::from(use_d_inject)]);
                    let mut sxof1 = hs1.finalize_xof();
                    let mut sim1 = Simulator::new(b_one.width() as usize, max_bit_id(&b_one.ops), &mut sxof1);

                    let mut hs2 = sha3::Shake256::default();
                    hs2.update(b"t10y-lowpool-realwalk-sim-");
                    hs2.update(&delta.to_le_bytes());
                    hs2.update(&s.to_le_bytes());
                    hs2.update(&pool_n.to_le_bytes());
                    hs2.update(&[u8::from(use_d_inject)]);
                    let mut sxof2 = hs2.finalize_xof();
                    let mut sim2 = Simulator::new(b_rt.width() as usize, max_bit_id(&b_rt.ops), &mut sxof2);

                    let mut exp_drop = [0u64; 64];
                    let mut dr_init = [0u64; 64];
                    let mut ext_init = [0u64; 64];
                    let mut la_init = [0u64; 64];
                    let mut df_init = [0u64; 64];
                    let mut cw_init = [0u64; 64];
                    let mut dq_init = [0u64; 64];
                    let mut xc_snap = vec![[0u64; 64]; w_x];
                    let mut yc_snap = vec![[0u64; 64]; w_y];

                    for (shot, tr) in walks.iter().enumerate() {
                        let st = tr[s];
                        if st.la_pre == 0 {
                            done_hit += 1;
                        } else if st.a1 == 0 {
                            stalls_hit += 1;
                        }
                        if st.d == 1 && st.la_drot < delta {
                            b2_d1_hit += 1;
                        }
                        let a0 = u64::from(st.a_old.bit(0));
                        let b0 = u64::from(st.b.bit(0));
                        let cw_v = (1 ^ a0) ^ (a0 & b0 & st.par);
                        let ta_lo = st.ta_old.as_limbs()[0] & mask;
                        let tb_lo = st.tb.as_limbs()[0] & mask;
                        let (ext_v, drop_v) = if cw_v == 1 { (tb_lo, ta_lo) } else { (ta_lo, tb_lo) };
                        exp_drop[shot] = drop_v;

                        let la_frame = if use_d_inject { st.la_drot } else { st.la_pre };
                        let mut xc = vec![0u64; w_x];
                        let mut yc = vec![0u64; w_y];
                        for k in 0..la_frame {
                            xc[w_x - la_frame + k] = u64::from(st.a_old.bit(k));
                        }
                        for k in 0..st.lb.saturating_sub(1) {
                            yc[w_x - st.lb + k] = u64::from(st.b.bit(k));
                        }
                        for k in delta..(257usize.saturating_sub(la_frame)) {
                            let idx = (w_x - 1 - la_frame) as isize - (k - delta) as isize;
                            if idx >= 0 && (idx as usize) < w_x {
                                xc[idx as usize] = u64::from(st.tb.bit(k));
                            }
                        }
                        for k in delta..(257usize.saturating_sub(st.lb)) {
                            let idx = (w_x - 1 - st.lb) as isize - (k - delta) as isize;
                            if idx >= 0 && (idx as usize) < w_y {
                                yc[idx as usize] = u64::from(st.ta_old.bit(k));
                            }
                        }
                        if use_d_inject && st.a1 == 1 && st.d == 1 {
                            xc[0] ^= 1;
                        }
                        let la_d_v = ((la_frame as isize - env as isize).rem_euclid(64)) as u64;
                        let df_v = ((la_frame as isize - st.lb as isize).rem_euclid(64)) as u64;
                        let drv = rng.next() & 0xFFFF;

                        ext_init[shot] = ext_v;
                        la_init[shot] = la_d_v;
                        df_init[shot] = df_v;
                        cw_init[shot] = cw_v;
                        dq_init[shot] = st.d;
                        dr_init[shot] = drv;
                        for i in 0..w_x { xc_snap[i][shot] = xc[i]; }
                        for i in 0..w_y { yc_snap[i][shot] = yc[i]; }

                        for (sim, xr, yr, exr, lar, dfr, cwr, dqr, drr) in [
                            (&mut sim1, &x1, &y1, &ext1, &la1, &df1, cw1, dq1, &dr1),
                            (&mut sim2, &x2, &y2, &ext2, &la2, &df2, cw2, dq2, &dr2),
                        ] {
                            for i in 0..w_x { set_bit_shot(sim, xr[i], xc[i], shot); }
                            for i in 0..w_y { set_bit_shot(sim, yr[i], yc[i], shot); }
                            set_reg_shot(sim, exr, ext_v, shot);
                            set_reg_shot(sim, lar, la_d_v, shot);
                            set_reg_shot(sim, dfr, df_v, shot);
                            set_bit_shot(sim, cwr, cw_v, shot);
                            if let Some(dq) = dqr {
                                set_bit_shot(sim, dq, st.d, shot);
                            }
                            set_reg_shot(sim, drr, drv, shot);
                        }
                    }

                    // Single-pass check: catches ANY deterministic (-1)^f phase error + full restoration!
                    sim1.apply_iter(b_one.ops.iter());
                    assert_eq!(
                        sim1.phase, 0,
                        "SINGLE-PASS PHASE ERROR on real 256-bit walk D={delta} pool={pool_n} d_inj={use_d_inject} s={s}"
                    );
                    // Doubled Hmr->z_if check: verifies X-basis measurement repayment!
                    sim2.apply_iter(b_rt.ops.iter());
                    assert_eq!(
                        sim2.phase, 0,
                        "HMR-REPAY PHASE ERROR on real 256-bit walk D={delta} pool={pool_n} d_inj={use_d_inject} s={s}"
                    );
                    for shot in 0..64 {
                        assert_eq!(get_reg_shot(&sim1, &tmp1, shot), exp_drop[shot], "SINGLE VALUE ERR D={delta} p={pool_n} d_inj={use_d_inject} s={s} shot={shot}");
                        assert_eq!(get_reg_shot(&sim2, &tmp2, shot), exp_drop[shot], "RT VALUE ERR D={delta} p={pool_n} d_inj={use_d_inject} s={s} shot={shot}");
                        for (sim, xr, yr, exr, lar, dfr, cwr, dqr, plr, drr) in [
                            (&sim1, &x1, &y1, &ext1, &la1, &df1, cw1, dq1, &pl1, &dr1),
                            (&sim2, &x2, &y2, &ext2, &la2, &df2, cw2, dq2, &pl2, &dr2),
                        ] {
                            assert_eq!(get_reg_shot(sim, exr, shot), ext_init[shot], "ext corrupted");
                            assert_eq!(get_reg_shot(sim, lar, shot), la_init[shot], "la_delta corrupted");
                            assert_eq!(get_reg_shot(sim, dfr, shot), df_init[shot], "diff corrupted");
                            assert_eq!(get_bit_shot(sim, cwr, shot), cw_init[shot], "c_which corrupted");
                            if let Some(dq) = dqr {
                                assert_eq!(get_bit_shot(sim, dq, shot), dq_init[shot], "d_q corrupted");
                            }
                            assert_eq!(get_reg_shot(sim, drr, shot), dr_init[shot], "dirty corrupted");
                            assert_eq!(get_reg_shot(sim, plr, shot), 0, "pool corrupted");
                            for i in 0..w_x {
                                assert_eq!(get_bit_shot(sim, xr[i], shot), xc_snap[i][shot], "x_core[{i}] corrupted");
                            }
                            for i in 0..w_y {
                                assert_eq!(get_bit_shot(sim, yr[i], shot), yc_snap[i][shot], "y_core[{i}] corrupted");
                            }
                        }
                    }
                }
                println!(
                    "  REAL 64x secp256k1 walks D={delta} pool={pool_n} d_inj={use_d_inject:<5}: {slot_cnt} L2 slots ({} slot-shots, DONE={done_hit}, stalls={stalls_hit}, B2_d1={b2_d1_hit}) 100% PASS (single+Hmr phase=0, full state restored; avg={:.1} T/slot)!",
                    slot_cnt * 64,
                    total_t as f64 / slot_cnt as f64
                );
            }
        }
    }

    #[test]
    fn test_break_a1_early_e0_ooe_and_break_d1_p_lo_13_to_16() {
        // Regression test #1 (Break A1): Early E0 OOE states (`u_other >= 289 - env`, `ext[0] = w_y[0] = 1`)
        // must produce bit-identical `tmp[0..delta]` across `pool = 0` & `pool = 1` (RAW + POST-PASS),
        // zero phase error, AND leave `tmp[0] === |0>` & `cw === |0>` on exit of `materialize_ex_repay_part_s_z1`!
        let mut rng = 0xA1D1_7840_20261210u64;
        let mut next = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        for &(delta, env) in &[(12usize, 256u16), (13, 256), (13, 245), (13, 226)] {
            let mask = (1u64 << delta) - 1;
            let p_lo_val = crate::point_add::layout3_seam::p_lo(delta);

            // Build pool=0 and pool=1 circuits on identical qubit layout for direct bit-for-bit comparison
            let build_k = |pool_n: usize| {
                let mut b = B::new();
                let la_delta = b.alloc_n(6);
                let diff = b.alloc_n(6);
                let cw = b.alloc();
                let ext = b.alloc_n(delta);
                let w_x = b.alloc_n(delta);
                let w_y = b.alloc_n(delta);
                let tmp = b.alloc_n(delta);
                let dirty = b.alloc_n(delta.max(6));
                let pool = b.alloc_n(pool_n);
                let mut ins = Vec::new();
                ins.extend_from_slice(&la_delta);
                ins.extend_from_slice(&diff);
                ins.push(cw);
                ins.extend_from_slice(&ext);
                ins.extend_from_slice(&w_x);
                ins.extend_from_slice(&w_y);
                ins.extend_from_slice(&dirty);
                b.declare_qubits(0, &ins);
                bezout_kernel_edge_lowpool(
                    &mut b, delta, true, env, &la_delta, &diff, cw, &ext, &w_x, &w_y, &tmp, &pool, &dirty, None,
                );
                let nq = b.peak as usize;
                (b.ops, nq, la_delta, diff, cw, ext, w_x, w_y, tmp, dirty, pool)
            };

            let (ops0, nq0, la0, df0, cw0, ex0, wx0, wy0, tm0, dr0, pl0) = build_k(0);
            let (ops1, nq1, la1, df1, cw1, ex1, wx1, wy1, tm1, dr1, pl1) = build_k(1);
            // Also run full 6-stage POST-PASS on ops0 at (13, 245)
            let ops0_post = if delta == 13 && env == 245 {
                let mut o = ops0.clone();
                let _ = crate::point_add::cancel_adjacent_ccx(&mut o);
                for _ in 0..16 {
                    let prev = o.len();
                    o = crate::point_add::truth_simplify::simplify_products(o);
                    if o.len() == prev { break; }
                }
                o = crate::point_add::classical_wide::simplify_products(o);
                o = crate::point_add::cond_pass::run_with(o, "mfsur");
                o = crate::point_add::frontier_rewrite::apply(o);
                o = crate::point_add::lease_pass::run(o);
                o
            } else {
                ops0.clone()
            };

            let mut h0 = sha3::Shake256::default(); h0.update(format!("a1-0-{delta}-{env}").as_bytes());
            let mut h1 = sha3::Shake256::default(); h1.update(format!("a1-1-{delta}-{env}").as_bytes());
            let mut x0 = h0.finalize_xof();
            let mut x1 = h1.finalize_xof();
            let mut sim0 = Simulator::new(nq0 + 4, 256, &mut x0);
            let mut sim1 = Simulator::new(nq1 + 4, 256, &mut x1);

            let t0 = (289isize - env as isize).max(0) as u64; // OOE threshold u_other >= t0!
            for shot in 0..64 {
                // Force u_other >= t0 (Early E0 OOE!) AND ext[0] = w_y[0] = 1 on ALL 64 shots!
                let u_other = t0 + ((shot as u64) % (64 - t0));
                let l_other_delta = u_other ^ 32;
                let cw_v = (shot as u64) & 1;
                let df_v = (next() & 0x3f) as u64;
                // Part 1 entry sets la_delta = LB_delta - cw*diff = L_other:
                // if cw == 0: LB_delta == L_other; if cw == 1: LB_delta - diff == L_other => LB_delta = L_other + diff
                let lb_d = if cw_v == 0 { l_other_delta } else { (l_other_delta + df_v) & 0x3f };
                let ext_v = (next() & mask) | 1; // ext[0] = 1
                let wx_v = (next() & mask) | 1;  // odd_d[0] = 1
                let wy_v = (next() & mask) | 1;  // w_y[0] = 1 (triggers Break A1 pre-fix!)
                let dr_v = next() & ((1u64 << delta.max(6)) - 1);
                for (sim, la, df, cw, ex, wx, wy, dr) in [
                    (&mut sim0, &la0, &df0, cw0, &ex0, &wx0, &wy0, &dr0),
                    (&mut sim1, &la1, &df1, cw1, &ex1, &wx1, &wy1, &dr1),
                ] {
                    set_reg_shot(sim, la, lb_d, shot);
                    set_reg_shot(sim, df, df_v, shot);
                    set_bit_shot(sim, cw, cw_v, shot);
                    set_reg_shot(sim, ex, ext_v, shot);
                    set_reg_shot(sim, wx, wx_v, shot);
                    set_reg_shot(sim, wy, wy_v, shot);
                    set_reg_shot(sim, dr, dr_v, shot);
                }
            }
            sim0.apply_iter(ops0_post.iter());
            sim1.apply_iter(ops1.iter());
            assert_eq!(sim0.phase, 0, "Break A1 pool=0 phase err d={delta} env={env}");
            assert_eq!(sim1.phase, 0, "Break A1 pool=1 phase err d={delta} env={env}");
            for shot in 0..64 {
                let v0 = get_reg_shot(&sim0, &tm0, shot);
                let v1 = get_reg_shot(&sim1, &tm1, shot);
                assert_eq!(v0, v1, "Break A1 pool=0 != pool=1 on Early E0 OOE d={delta} env={env} shot={shot}: {v0:#x} vs {v1:#x}");
                assert_eq!(get_reg_shot(&sim0, &pl0, shot), 0);
                assert_eq!(get_reg_shot(&sim1, &pl1, shot), 0);
                // Confirm bit 0 == 1 ^ (1 & 1) == 0 on ALL 64 OOE shots (matches z1_sym_erase_compressed_tmp0_0clean!)
                assert_eq!(v0 & 1, 0, "Break A1 tmp[0] != 0 on ext0=wy0=1 OOE shot={shot}");
            }

            // Also verify `materialize_ex_repay_part_s_z1` leaves tmp[0]===|0> & cw===|0> on Early E0 OOE!
            if delta == 13 && env == 245 {
                let mut b = B::new();
                let x_core = b.alloc_n(257 - delta);
                let y_core = b.alloc_n(256 - delta);
                let ext = b.alloc_n(delta);
                let tmp = b.alloc_n(delta);
                let la_delta = b.alloc_n(6);
                let diff = b.alloc_n(6);
                let par = b.alloc();
                let cw = b.alloc();
                let dy = b.alloc_n(256);
                let _a1 = b.alloc();
                assert_eq!(b.live, 784);
                let bz = crate::point_add::bezout_trunc::BzWires {
                    x_core: &x_core, y_core: &y_core, ext: &ext, tmp: &tmp,
                    la_delta: &la_delta, diff: &diff, c_which: cw, dirty: &dy[..16],
                    early: true, env, cap: 784,
                };
                crate::point_add::bezout_trunc::materialize_ex_repay_part_s_z1(&mut b, &bz, None, par, None, None);
                assert_eq!(b.peak, 784);
                let mut hz = sha3::Shake256::default(); hz.update(b"a1-matz1-ooe");
                let mut xz = hz.finalize_xof();
                let mut simz = Simulator::new(784, 32, &mut xz);
                for shot in 0..64 {
                    // Craft OOE LA_delta, LB_delta across ALL 4 (raw_x0, raw_y0) x par combinations!
                    let u_la = t0 + ((shot as u64) % (64 - t0));
                    let u_lb = t0 + (((shot as u64) + 3) % (64 - t0));
                    let la_d = u_la ^ 32;
                    let lb_d = u_lb ^ 32;
                    let df_d = (la_d.wrapping_sub(lb_d)) & 0x3f;
                    set_reg_shot(&mut simz, &la_delta, la_d, shot);
                    set_reg_shot(&mut simz, &diff, df_d, shot);
                    let par_v = ((shot >> 2) & 1) as u64;
                    set_bit_shot(&mut simz, par, par_v, shot);
                    // Put arbitrary bits in x_core, y_core, ext (with ext[0]=1) and set canonical cw!
                    for &q in x_core.iter().chain(y_core.iter()).chain(dy.iter()) {
                        set_bit_shot(&mut simz, q, next() & 1, shot);
                    }
                    set_reg_shot(&mut simz, &ext, (next() & mask) | 1, shot);
                    // Read exact wire landing at index 0 of `funnel_shift_down(slice, u, delta)` (works even when u >= slice.len()!):
                    let funnel_q0 = |slice: &[QubitId], u: u64| -> QubitId {
                        let mut arr: Vec<QubitId> = slice.to_vec();
                        for k in (0..6).rev() {
                            if ((u >> k) & 1) != 0 {
                                let stride = 1usize << k;
                                let lim = (delta + stride - 1).min(arr.len().saturating_sub(stride));
                                for j in 0..lim {
                                    arr.swap(j, j + stride);
                                }
                            }
                        }
                        arr[0]
                    };
                    let (wx_s, _) = crate::point_add::bezout_trunc::core_funnel_slice(&x_core, delta, true, env);
                    let (wy_s, _) = crate::point_add::bezout_trunc::core_funnel_slice(&y_core, delta, true, env);
                    let rx0 = get_bit_shot(&simz, funnel_q0(&wx_s, la_d ^ 32), shot);
                    let ry0 = get_bit_shot(&simz, funnel_q0(&wy_s, lb_d ^ 32), shot);
                    let cw_can = (rx0 ^ 1) ^ (rx0 & ry0 & par_v);
                    set_bit_shot(&mut simz, cw, cw_can, shot);
                }
                simz.apply_iter(b.ops.iter());
                assert_eq!(simz.phase, 0, "Break A1 mat_z1 OOE phase err");
                for shot in 0..64 {
                    assert_eq!(get_bit_shot(&simz, tmp[0], shot), 0, "Break A1 mat_z1 OOE tmp[0] LEAK shot={shot}!");
                    assert_eq!(get_bit_shot(&simz, cw, shot), 0, "Break A1 mat_z1 OOE cw LEAK shot={shot}!");
                }
            }
            let _ = p_lo_val;
        }
        println!("  [PASS] Break A1 regression: Early E0 OOE (d=12,13; env=256,245,226) pool=0==pool=1 + mat_z1 0 ancilla leak (64/64 RAW+POST)!");

        // Regression test #2 (Break D1): `sub_from_p_lo`, `bezout_kernel_bulk` (direct-sub & sub_from_p_lo),
        // and `bezout_kernel_edge_ex` (pool=2 direct-sub & pool=d-6) exact for d=13..=16 (bit 12 = 1 in p_lo)!
        for delta in 13usize..=16 {
            let mask = (1u64 << delta) - 1;
            let p_lo_val = crate::point_add::layout3_seam::p_lo(delta);
            assert_eq!((p_lo_val >> 12) & 1, 1, "p_lo({delta}) must have bit 12 == 1");

            // (a) sub_from_p_lo at pool=0 and pool=d-5
            for pool_n in [0usize, delta - 5] {
                let mut b = B::new();
                let tmp = b.alloc_n(delta);
                let pool = b.alloc_n(pool_n);
                let dirty = b.alloc_n(delta);
                crate::point_add::bezout_trunc::sub_from_p_lo(&mut b, &tmp, &pool, &dirty);
                let mut h = sha3::Shake256::default(); h.update(format!("d1-sub-{delta}-{pool_n}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(b.peak as usize + 2, 16, &mut xof);
                let mut init_v = [0u64; 64];
                for shot in 0..64 {
                    init_v[shot] = next() & mask;
                    set_reg_shot(&mut sim, &tmp, init_v[shot], shot);
                    set_reg_shot(&mut sim, &dirty, next() & mask, shot);
                }
                sim.apply_iter(b.ops.iter());
                assert_eq!(sim.phase, 0);
                for shot in 0..64 {
                    let want = p_lo_val.wrapping_sub(init_v[shot]) & mask;
                    assert_eq!(get_reg_shot(&sim, &tmp, shot), want, "sub_from_p_lo d={delta} pool={pool_n} shot={shot}");
                }
            }

            // (b) bezout_kernel_bulk at pool=0 (direct_sub) and pool=delta-6 (sub_from_p_lo)
            for pool_n in [0usize, delta - 6] {
                let mut b = B::new();
                let u = b.alloc_n(delta);
                let v = b.alloc_n(delta);
                let odd_d = b.alloc_n(delta);
                let tmp = b.alloc_n(delta);
                let pool = b.alloc_n(pool_n);
                let dirty = b.alloc_n(delta);
                crate::point_add::bezout_trunc::bezout_kernel_bulk(&mut b, &u, &v, &odd_d, &tmp, &pool, &dirty);
                let mut h = sha3::Shake256::default(); h.update(format!("d1-bulk-{delta}-{pool_n}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(b.peak as usize + 2, 16, &mut xof);
                let mut want_v = [0u64; 64];
                for shot in 0..64 {
                    let uv = next() & mask;
                    let vv = next() & mask;
                    let dv = (next() & mask) | 1;
                    set_reg_shot(&mut sim, &u, uv, shot);
                    set_reg_shot(&mut sim, &v, vv, shot);
                    set_reg_shot(&mut sim, &odd_d, dv, shot);
                    set_reg_shot(&mut sim, &dirty, next() & mask, shot);
                    let rhs = p_lo_val.wrapping_sub(uv.wrapping_mul(vv)) & mask;
                    let mut inv = 1u64;
                    for _ in 0..5 { inv = inv.wrapping_mul(2u64.wrapping_sub(dv.wrapping_mul(inv))); }
                    want_v[shot] = rhs.wrapping_mul(inv) & mask;
                }
                sim.apply_iter(b.ops.iter());
                assert_eq!(sim.phase, 0);
                for shot in 0..64 {
                    assert_eq!(get_reg_shot(&sim, &tmp, shot), want_v[shot], "bezout_kernel_bulk d={delta} pool={pool_n} shot={shot}");
                }
            }

            // (c) bezout_kernel_edge_ex at pool=2 (direct_sub, non-lowpool path!)
            {
                let env = 200u16; // bulk-safe Early env for d=13..16 (env + d <= 216 <= 225)
                let mut b = B::new();
                let la_delta = b.alloc_n(6);
                let diff = b.alloc_n(6);
                let cw = b.alloc();
                let ext = b.alloc_n(delta);
                let w_x = b.alloc_n(delta);
                let w_y = b.alloc_n(delta);
                let tmp = b.alloc_n(delta);
                let pool = b.alloc_n(2);
                let dirty = b.alloc_n(delta);
                crate::point_add::bezout_trunc::bezout_kernel_edge_ex(
                    &mut b, delta, true, env, &la_delta, &diff, cw, &ext, &w_x, &w_y, &tmp, &pool, &dirty, None,
                );
                let mut h = sha3::Shake256::default(); h.update(format!("d1-edge-{delta}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(b.peak as usize + 2, 16, &mut xof);
                let mut want_v = [0u64; 64];
                for shot in 0..64 {
                    let uv = next() & mask;
                    let vv = next() & mask;
                    let dv = (next() & mask) | 1;
                    set_reg_shot(&mut sim, &la_delta, next() & 0x3f, shot);
                    set_reg_shot(&mut sim, &diff, next() & 0x3f, shot);
                    set_bit_shot(&mut sim, cw, (shot & 1) as u64, shot);
                    set_reg_shot(&mut sim, &ext, uv, shot);
                    set_reg_shot(&mut sim, &w_x, dv, shot);
                    set_reg_shot(&mut sim, &w_y, vv, shot);
                    set_reg_shot(&mut sim, &dirty, next() & mask, shot);
                    let rhs = p_lo_val.wrapping_sub(uv.wrapping_mul(vv)) & mask;
                    let mut inv = 1u64;
                    for _ in 0..5 { inv = inv.wrapping_mul(2u64.wrapping_sub(dv.wrapping_mul(inv))); }
                    want_v[shot] = rhs.wrapping_mul(inv) & mask;
                }
                sim.apply_iter(b.ops.iter());
                assert_eq!(sim.phase, 0);
                for shot in 0..64 {
                    assert_eq!(get_reg_shot(&sim, &tmp, shot), want_v[shot], "bezout_kernel_edge_ex pool=2 d={delta} shot={shot}");
                }
            }
        }
        println!("  [PASS] Break D1 regression: sub_from_p_lo + bezout_kernel_bulk + bezout_kernel_edge_ex(pool=2) exact for d=13..=16 (bit 12=1)!");
    }
}
