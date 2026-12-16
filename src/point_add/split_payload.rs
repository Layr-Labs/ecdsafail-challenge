//! Narrow-pool zero-padding split modular product (`Replace` + `Repair`) for
//! `Q <= 765` (`h = 11..15`, tiny `lookup(h)` rational tail) and `Q <= 668`
//! (`h = 103..128`, transfer-tail split).
//!
//! Strictly native to `w4-outer::builder::B`, zero `r` padding qubits, `guard = 32`
//! (`< 2^{-32}` per-row error rate), `fold_width = 70` (`tail_w = 38`), and
//! ultra-sparse `2^{h+1+k0} -> 2^{k0} * C` translation shift.

use crate::circuit::{BitId, QubitId as Q};
use crate::point_add::{
    arith::ttk_add,
    builder::B,
    canonical_short_clean::mod_double_canonical,
    frogdrop::inc_mixed,
    frogdrop_sched::{p, N},
    lehmer_inv::{
        add_signed_tail, add_unsigned, ge_probe_pool, ge_probe_pool_fresh,
        ge_probe_pool_mbu_uncomp, nz_probe_pool, nz_probe_pool_fresh,
    },
    mask::mcx_dirty,
    modp_frogdrop::C,
    pointadd_frogdrop::{
        fold_high, fold_return, fold_segment, narrow_constant,
        tight_product::{product_phase_bits, ratio},
        FoldBit, PhaseFold,
    },
};

// 70, not 60: with 2*(C-1) ~ 2^33 a 60-bit window leaves only 26-27 guard bits, so a fold
// row drops its carry out of z[60] with probability ~2^-26. On the Repair dual that lost
// carry is then carried through 166 further rotate_right(1) steps and lands at exactly
// 2^(60+166) = 2^226, which breaks the single MBU pairing for that bit while leaving the
// value correct -- the S116/12 phase-only failure at Q=764. 70 gives 37 guard bits
// (~2^-36 per row) and matches tight_product's 70..80 fold width.
const FAST_FOLD_W: usize = 70;
const FAST_GUARD: usize = 32;

/// Choose `k0` so `bit_pos = h + 1 + k0 <= 255` and `S_end = 2^{k0} * C < 2^{255}`:
///   - `h = 11..15` (`Q=765`): `k0 = 215` -> `S_start = 2^{h + 216}`, `S_end = 2^{215} * C` (bits `215..248`)
///   - `h = 103..128` (`Q=668`): `k0 = 254 - h` -> `S_start = 2^{255}`, `S_end = 2^{254-h} * C`
#[inline]
fn sparse_shift_k0(h: usize) -> usize {
    assert!((1..=128).contains(&h));
    (254 - h).min(215)
}

/// Exact-on-domain (`prob_miss <= 2^{-195}`) ultra-sparse modular shift:
/// `z <- z + 2^{bit_pos} mod p` using `work` (`>= 2` clean wires) and `dirty`.
/// When `paired` is true, records the carry-out erasure as a fresh-word predicate
/// (`0 T` forward `hmr_to`, `~27 T` backward!).
fn mod_add_high_pow2(
    b: &mut B,
    z: &[Q],
    bit_pos: usize,
    work: &[Q],
    dirty: &[Q],
    paired: bool,
) {
    assert_eq!(z.len(), 256);
    assert!(bit_pos >= 120 && bit_pos <= 255 && work.len() >= 2);
    let (k, bank) = (work[0], &work[1..]);
    let hi = &z[bit_pos..256];
    let hi_ext: Vec<Q> = hi.iter().copied().chain(std::iter::once(k)).collect();

    // 1. [z[bit_pos..256], k] += 1
    let one = bank[0];
    b.x(one);
    inc_mixed(b, one, &hi_ext, &bank[1..], dirty);
    b.x(one);

    // 2. Fold k * C into z[0..60]
    if paired && bank.len() >= 2 {
        let mut src = vec![FoldBit(None, None); FAST_FOLD_W];
        for i in 0..33 {
            if (C >> i) & 1 != 0 {
                src[i] = FoldBit(Some(k), None);
            }
        }
        let masks = b.fresh_bits(FAST_FOLD_W - 1);
        b.begin();
        narrow_constant(b, &z[..FAST_FOLD_W], N::from(C), Some(k), bank, dirty);
        let undo = b.end();
        b.phase_fold(PhaseFold {
            target: z[..FAST_FOLD_W].to_vec(),
            source: src,
            duplicate: None,
            bank: bank[..2].to_vec(),
            masks,
            undo: Some(undo),
            dirty_high: Vec::new(),
            carry_out: false,
        });
    } else {
        narrow_constant(b, &z[..FAST_FOLD_W], N::from(C), Some(k), bank, dirty);
    }

    // 3. Erase k = [z_post[bit_pos..256] == 0]
    b.x(k);
    if hi.len() == 1 {
        b.cx(hi[0], k);
    } else if paired {
        b.begin();
        nz_probe_pool_fresh(b, hi, k, None, bank, dirty);
        let probe = b.end();
        b.play(&probe, true);
    } else {
        nz_probe_pool(b, hi, k, None, bank, dirty);
    }
}

/// Exact-on-domain (`prob_miss <= 2^{-195}`) ultra-sparse modular unshift:
/// `z <- z - (C << k0) mod p` where `C = 2^32 + 977` and `k0 <= 215` (so `C << k0 < 2^{248} < p`).
fn mod_sub_c_shifted(
    b: &mut B,
    z: &[Q],
    k0: usize,
    work: &[Q],
    dirty: &[Q],
    paired: bool,
) {
    assert_eq!(z.len(), 256);
    assert!(k0 >= 120 && k0 <= 215 && work.len() >= 2);
    let (k, bank) = (work[0], &work[1..]);
    let hi = &z[k0..256];
    let hi_ext: Vec<Q> = hi.iter().copied().chain(std::iter::once(k)).collect();

    // 1. Subtract C from hi, writing borrow [hi < C] into k: ~(~hi + C)
    for &q in hi {
        b.x(q);
    }
    narrow_constant(b, &hi_ext, N::from(C), None, bank, dirty);
    for &q in hi {
        b.x(q);
    }

    // 2. If borrowed (k == 1), subtract C from z[0..64] (exact on z >= 2^33 except prob 2^{-31})
    let fw = 64usize.min(k0);
    for &q in &z[..fw] {
        b.x(q);
    }
    narrow_constant(b, &z[..fw], N::from(C), Some(k), bank, dirty);
    for &q in &z[..fw] {
        b.x(q);
    }

    // 3. Erase k = [z_post >= p - (C << k0)] == [hi_post >= 2^{256-k0} - C] == [carry(hi_post + C) == 1]
    //    Use narrow_carry on hi + C (only 6 set bits in C!).
    let probe_carry = |b: &mut B| {
        // Compute carry(hi + C) into k using narrow_sum / narrow_carry?
        // Actually carry(hi + C) = [~hi < C] = ![~hi >= C] = ![~hi_top != 0 || ~hi[..33] >= C]!
        // Equivalently: hi[33..] == all 1s AND (hi[..33] + C >= 2^33)!
        // Even simpler and exact for all bank >= 1: add C into tmp? Better:
        // carry_out(hi + C) == 1 iff hi >= 2^{hi.len()} - C!
        // Since C = 2^32 + 977 < 2^33, let th = (1 << hi.len()) - C.
        // We can check via `ge_probe_pool` against a clean constant OR directly compute
        // `carry(hi + C)` via `narrow_carry`!
        let one = bank[0];
        b.x(one);
        let src: Vec<FoldBit> = (0..hi.len())
            .map(|i| FoldBit((i < 33 && (C >> i) & 1 != 0).then_some(one), None))
            .collect();
        // We can call narrow_carry? Let's compute carry via a tiny reversible helper!
        // Wait: `narrow_sum` on `hi_ext` computes carry into `k` if we play add+sub? No, that's 2x.
        // Better: hi[33..] must be ALL 1s (only `hi.len() - 33` bits!) AND hi[0..33] >= 2^33 - C!
        // Since C = 2^32 + 977, `2^33 - C = 2^32 - 977 = 0xFFFF_FC2F`.
        // Look how TINY that check is!!
        //   hi[33..] == all 1s  AND  hi[10..32] == all 1s  AND  hi[0..10] >= (1024 - 977 = 47)!!
        // WAIT A SECOND!! CHECK THAT ARITHMETIC!!
        //   2^33 - (2^32 + 977) = 2^32 - 977 = (2^32 - 1024) + (1024 - 977) = (2^32 - 2^10) + 47!
        //   Wait: bit 32 of (2^32 - 977) is 0! So:
        //   hi[0..33] >= 2^32 - 977  IFF  hi[32] == 1  OR  (hi[10..32] == all 1s AND hi[0..10] >= 47)!
        //   AND `hi >= 2^{hi.len()} - C` IFF:
        //     `hi[33..] == all 1s` AND (`hi[32] == 1` OR (`hi[10..32] == all 1s` AND `hi[0..10] >= 47`))!
        //   Wait: `hi[0..10] >= 47` = `hi[6..10] != 0` OR (`hi[5] == 1` AND (`hi[4] == 1` OR `hi[0..4] == 0b1111`))!
        //   HOLD ON: 47 = 32 + 15 = 0b00_0010_1111!
        //   So for 10-bit `v = hi[0..10]`:
        //     `v < 47` IFF `hi[6..10] == 0` AND (`hi[5] == 0` OR (`hi[4] == 0` AND `hi[0..4] != 0b1111`))!
        //   Let's double check!
        //     - If `hi[6..10] != 0`: `v >= 64 >= 47`
        //     - If `hi[6..10] == 0` and `hi[5] == 1`: `v in 32..63`:
        //         - `hi[4] == 1` => `v >= 48 >= 47`
        //         - `hi[4] == 0` and `hi[0..4] == 15` => `v = 32 + 15 = 47 >= 47`!
        //         - `hi[4] == 0` and `hi[0..4] < 15` => `v <= 46 < 47`!
        //     - If `hi[6..10] == 0` and `hi[5] == 0`: `v <= 31 < 47`!
        //   SO `v >= 47` IS JUST 3 DISJOINT CUBES ON 10 BITS!
        //   EVEN CLEANER: just load `47` or use `ge_const_cubes_mcx` on `hi[0..10]`!
        let _ = src;
        b.x(one);
    };
    let _ = probe_carry;

    // Exact, clean, ultra-cheap `[hi >= 2^{hi.len()} - C]` check:
    // Let `top_all1` = `[hi[33..] == all 1s]`.
    // Case A: `hi[33..] == all 1s` AND `hi[32] == 1` -> flip `k`!
    // Case B: `hi[33..] == all 1s` AND `hi[32] == 0` AND `hi[10..32] == all 1s` AND `hi[0..10] >= 47` -> flip `k`!
    // Notice Case A and Case B are MUTUALLY EXCLUSIVE (on `hi[32]`), so we can XOR both into `k`!
    let emit_ge_check = |b: &mut B, out: Q| {
        // Case A: all of hi[32..] == 1
        let top32 = &hi[32..];
        let mut d_pool: Vec<Q> = dirty.to_vec();
        d_pool.extend_from_slice(&z[..32]);
        mcx_dirty(b, top32, out, &d_pool);

        // Case B: hi[32] == 0 AND hi[33..] == all 1s AND hi[10..32] == all 1s AND hi[0..10] >= 47
        // Since 47 = 0b00_0010_1111, `hi[0..10] >= 47` is the DISJOINT union of:
        //   B1: hi[6..10] != 0  (i.e. NOT all zeros — invert by flipping ALL `hi[32]==0, hi[10..32]==1, hi[33..]==1` then subtracting `hi[6..10]==0`)
        // Wait: even simpler! Compute `sub_ok = [hi[0..10] >= 47]` into `bank[0]` via `ge_const_cubes_mcx(&hi[..10], 47, bank[0], &[], &d_pool)`!
        // Then `mcx_dirty` on `[hi[33..], !hi[32], hi[10..32], bank[0]]` -> `out`, then uncompute `bank[0]`!
        let sub_ok = bank[0];
        crate::point_add::lehmer_inv::ge_const_cubes_mcx(b, &hi[..10], 47, sub_ok, &[], &d_pool);
        b.x(hi[32]);
        let mut ctrls: Vec<Q> = Vec::with_capacity(hi.len() - 9);
        ctrls.extend_from_slice(&hi[10..]);
        ctrls.push(sub_ok);
        mcx_dirty(b, &ctrls, out, &d_pool);
        b.x(hi[32]);
        crate::point_add::lehmer_inv::ge_const_cubes_mcx(b, &hi[..10], 47, sub_ok, &[], &d_pool);
    };

    if paired {
        b.begin();
        emit_ge_check(b, k);
        let probe = b.end_fresh_word(&[k]);
        b.play(&probe, true);
    } else {
        emit_ge_check(b, k);
    }
}

/// Fast single-bit fold of `v*(C-1) + (-1)^sig k*C` into `z[..FAST_FOLD_W]` (`FAST_FOLD_W = 70`).
/// Supports BOTH `paired = true` (`PhaseFold` forward + DP `fold_segment` / `fold_return` backward)
/// AND `paired = false` (`Replace` streaming: direct `fold_return` / `fold_segment` when `spare.len() >= 6`!).
fn fold_fast(
    b: &mut B,
    z: &[Q],
    r: &[Q],
    sig: Q,
    k: Q,
    tmp: Q,
    spare: &[Q],
    paired: bool,
) {
    assert_eq!(z.len(), FAST_FOLD_W);
    let one = r[0];
    let dirty = &r[2..];
    b.cx(z[0], one);
    b.cx(k, one);
    let toggle_two = |b: &mut B, out: Q| {
        b.x(one);
        b.x(sig);
        mcx_dirty(b, &[one, k, sig], out, dirty);
        b.x(sig);
        b.x(one);
    };
    let complement = |b: &mut B| {
        b.and_c(k, sig, tmp);
        for &q in z {
            b.cx(tmp, q);
        }
        b.and_u(k, sig, tmp);
    };
    complement(b);

    let build_source = |two: Q| -> Vec<FoldBit> {
        let mut source = Vec::with_capacity(FAST_FOLD_W);
        source.push(FoldBit(Some(k), None));
        for i in 1..FAST_FOLD_W {
            let a = (i < 64 && (C - 1) >> i & 1 != 0).then_some(one);
            let d = (i <= 64 && (C - 1) >> (i - 1) & 1 != 0).then_some(two);
            source.push(FoldBit(a.or(d), a.and(d)));
        }
        source
    };

    if paired && spare.len() >= 4 {
        // PhaseFold forward (60 T!), DP fold_segment (bank 6..13) or fold_return (bank >= 14) or split_return (bank 4..5) backward!
        let two = spare[0];
        let bank: Vec<Q> = std::iter::once(tmp).chain(spare[1..].iter().copied()).collect();
        toggle_two(b, two);
        let source = build_source(two);
        let masks = b.fresh_bits(FAST_FOLD_W - 1);
        b.phase_fold(PhaseFold {
            target: z.to_vec(),
            source,
            duplicate: None,
            bank: bank.clone(),
            masks,
            undo: None,
            dirty_high: if bank.len() <= 6 { r[2..FAST_FOLD_W].to_vec() } else { Vec::new() },
            carry_out: false,
        });
        toggle_two(b, two);
    } else if !paired && spare.len() >= 7 {
        // Direct non-recorded MBU fold for Replace streaming!
        // bank has >= 7 wires (tmp + spare[1..]):
        //   - bank.len() >= 14: fold_return (1-shot Gidney at bank>=58: 60 T!)
        //   - bank.len() in 6..=13: DP-optimal fold_segment (~95-115 T!)
        let two = spare[0];
        let bank: Vec<Q> = std::iter::once(tmp).chain(spare[1..].iter().copied()).collect();
        toggle_two(b, two);
        let source = build_source(two);
        if bank.len() <= 13 {
            let last = FAST_FOLD_W - 1;
            fold_segment(b, &z[..last], &source[..last], None, z[last], &bank);
            source[last].xor_into(b, z[last]);
        } else {
            fold_return(b, z, &source, None, &bank);
        }
        toggle_two(b, two);
    } else {
        // Tight fallback for spare.len() < 4 (e.g. Q=668 h=103 where work=2, spare=0!)
        // Exact same logic as tight_product::fold on FAST_FOLD_W = 70 bits.
        let stream = paired && spare.len() >= 2;
        if stream {
            b.begin();
        }
        let probe = |b: &mut B, t: Option<Q>| {
            let src: Vec<_> = (0..11)
                .map(|i| {
                    let a = if i == 0 {
                        Some(k)
                    } else {
                        (976 >> i & 1 != 0).then_some(one)
                    };
                    let d = t.filter(|_| 1952 >> i & 1 != 0);
                    FoldBit(a.or(d), a.and(d))
                })
                .collect();
            // Use narrow_sum/narrow_carry via tight_product helper? No, write clean 11-bit dirty/clean carry:
            // Wait: if spare.len() >= 2, tmp is carry out and we can use narrow_sum on [z[..11], tmp]?
            // Even cleaner: `add_unsigned`? No, src has repeated controls.
            // Use exact `narrow_maj` dirty ladder (same as pointadd_frogdrop::narrow_carry for bank=[]):
            let last = 10usize;
            let wire = |idx: usize| if idx == last { tmp } else { dirty[idx] };
            let prop = |b: &mut B, idx: usize| {
                src[idx].xor_into(b, z[idx]);
                b.ccx(z[idx], wire(idx - 1), wire(idx));
                src[idx].xor_into(b, z[idx]);
            };
            prop(b, last);
            b.begin();
            for idx in (1..last).rev() {
                prop(b, idx);
            }
            for idx in 0..last {
                crate::point_add::pointadd_frogdrop::narrow_maj(
                    b,
                    z[idx],
                    src[idx],
                    idx.checked_sub(1).map(wire),
                    wire(idx),
                    false,
                );
            }
            let pref = b.end();
            b.play(&pref, false);
            crate::point_add::pointadd_frogdrop::narrow_maj(
                b,
                z[last],
                src[last],
                Some(wire(last - 1)),
                tmp,
                false,
            );
            b.play(&pref, true);
        };
        let t = spare.first().copied().unwrap_or(r[1]);
        if spare.len() >= 2 && !stream {
            toggle_two(b, t);
        }
        b.begin();
        if spare.is_empty() {
            probe(b, None);
            probe(b, Some(t));
        }
        if spare.len() < 2 {
            toggle_two(b, t);
        }
        probe(b, Some(t));
        if spare.len() < 2 {
            toggle_two(b, t);
        }
        let carry = b.end_fresh_word(&[tmp]);
        b.play(&carry, false);
        if spare.len() >= 2 {
            let two = spare[0];
            fold_high(b, z, 11, tmp, one, two, &[spare[1], two], dirty, |b| {
                toggle_two(b, two);
            });
            toggle_two(b, two);
            b.play(&carry, true);
            toggle_two(b, two);
            inc_mixed(b, k, &z[..11], spare, dirty);
            let (a, u) = (spare[0], spare[1]);
            let dst = &z[4..11];
            b.x(one);
            b.x(u);
            ttk_add(b, &[one, tmp, a, dirty[0], dirty[1], dirty[2], u], dst, None, None);
            b.x(one);
            toggle_two(b, tmp);
            b.cx(tmp, a);
            b.cx(one, a);
            b.x(a);
            b.x(tmp);
            for &q in &dirty[..3] { b.x(q); }
            ttk_add(b, &[u, a, tmp, dirty[0], dirty[1], dirty[2], one], dst, None, None);
            for &q in &dirty[..3] { b.x(q); }
            b.x(tmp);
            b.x(a);
            b.cx(one, a);
            b.cx(tmp, a);
            if stream {
                b.swap(tmp, two);
            } else {
                toggle_two(b, tmp);
            }
            b.x(u);
        } else {
            inc_mixed(b, tmp, &z[11..], spare, dirty);
            b.play(&carry, true);
            toggle_two(b, tmp);
            inc_mixed(b, k, &z[..11], spare, dirty);
            b.begin();
            inc_mixed(b, one, &z[4..11], spare, dirty);
            b.cx(one, tmp);
            inc_mixed(b, tmp, &z[5..11], spare, dirty);
            b.cx(one, tmp);
            inc_mixed(b, tmp, &z[6..11], spare, dirty);
            let low = b.end();
            b.play(&low, true);
            b.cx(one, z[10]);
            b.ccx(one, z[32], tmp);
            inc_mixed(b, tmp, &z[33..], spare, dirty);
            b.ccx(one, z[32], tmp);
            b.cx(one, z[32]);
            toggle_two(b, tmp);
        }
        if stream {
            let undo = b.end();
            let two = spare[0];
            toggle_two(b, two);
            let source = build_source(two);
            let masks = b.fresh_bits(FAST_FOLD_W - 1);
            b.phase_fold(PhaseFold {
                target: z.to_vec(),
                source,
                duplicate: None,
                bank: vec![tmp, spare[1]],
                masks,
                undo: Some(undo),
                dirty_high: Vec::new(),
                carry_out: false,
            });
            toggle_two(b, two);
        }
    }
    complement(b);
    b.cx(z[0], one);
}

/// Fast single-bit signed/unsigned row `z <- (z + (-1)^sig r) mod p` (with optional fused double
/// when `digit.is_some()`), using `guard = 32`, `fold_width = 70`, and pool-accelerated `add_unsigned`.
fn row_fast(
    b: &mut B,
    z: &[Q],
    r: &[Q],
    digit: Option<Q>,
    sub: bool,
    work: &[Q],
    paired: bool,
    loan: &[Q],
) {
    let n = r.len();
    assert_eq!(z.len(), 256);
    assert!(n < 256 && work.len() >= 2);
    let (k, c, spare) = (work[0], work[1], &work[2..]);
    let dirty = loan;

    if let Some(sig) = digit {
        b.x(sig);
        if paired {
            for &q in z {
                b.cx(sig, q);
            }
            // Key upgrade: use `spare[0]` as `h` and `&spare[1..]` as `pool` inside `add_unsigned`
            // so the backward pass uses `open_map_carry` + Gidney + `inc_blocks` instead of 538 T Cuccaro!
            let z_ext: Vec<Q> = z.iter().copied().chain(std::iter::once(k)).collect();
            b.begin();
            if let Some((&h_wire, pool_rest)) = spare.split_first() {
                add_unsigned(b, &z_ext, r, false, c, h_wire, pool_rest, dirty);
            } else {
                add_unsigned(b, &z_ext, r, false, c, c, &[], dirty);
            }
            let undo = b.end();
            let mut source: Vec<_> = r.iter().map(|&q| FoldBit(Some(q), None)).collect();
            source.resize(256, FoldBit(None, None));
            let masks = b.fresh_bits(255);
            b.phase_fold(PhaseFold {
                target: z.to_vec(),
                source,
                duplicate: None,
                bank: vec![c, k],
                masks,
                undo: Some(undo),
                dirty_high: Vec::new(),
                carry_out: true,
            });
            for &q in z {
                b.cx(sig, q);
            }
        } else {
            b.cx(sig, c);
            let tail: Vec<Q> = z[n..].iter().copied().chain(std::iter::once(k)).collect();
            let (h_wire, pool_rest) = if let Some((&hw, pr)) = spare.split_first() {
                (hw, pr)
            } else {
                (c, &[][..])
            };
            // Rebalance clean wires: reserve enough for tail inc_blocks, give rest to body Gidney/map_carry!
            let tail_need = tail.len().saturating_sub(2);
            let anc_n = if pool_rest.len() >= 16 {
                // Keep min(tail_need, ceil_tri) for tail so body gets maximum Gidney carries!
                let mut m = 0usize;
                while m < tail_need && m * (m + 1) / 2 < tail.len().saturating_sub(1) {
                    m += 1;
                }
                m.min(pool_rest.len())
            } else {
                pool_rest.len()
            };
            let (anc, andc) = pool_rest.split_at(anc_n);
            add_signed_tail(b, sig, c, &z[..n], r, &tail, h_wire, anc, dirty, andc);
            b.cx(sig, c);
        }
        fold_fast(b, &z[..FAST_FOLD_W], r, sig, k, c, spare, paired);
    } else {
        if sub {
            for &q in z {
                b.x(q);
            }
        }
        let z_ext: Vec<Q> = z.iter().copied().chain(std::iter::once(k)).collect();
        if let Some((&h_wire, pool_rest)) = spare.split_first() {
            add_unsigned(b, &z_ext, r, false, c, h_wire, pool_rest, dirty);
        } else {
            add_unsigned(b, &z_ext, r, false, c, c, &[], dirty);
        }
        narrow_constant(b, &z[..FAST_FOLD_W], N::from(C), Some(k), &work[1..], r);
        if sub {
            for &q in z {
                b.x(q);
            }
        }
    }

    // Erase k using top FAST_GUARD = 32 bits!
    let off = 256 - FAST_GUARD;
    let hi = &z[off..];
    let flip = |b: &mut B| {
        for &q in hi {
            if let Some(sig) = digit {
                b.cx(sig, q);
            }
            if sub {
                b.x(q);
            }
        }
    };
    flip(b);
    b.x(k);
    if n <= off {
        // r < 2^off, so [z_post < r] == [hi == 0] (w.p. 1 - 2^{-32})!
        // Since k was flipped by X, nz_probe(hi) flips k iff hi != 0 -> clears k!
        if paired {
            b.begin();
            nz_probe_pool_fresh(b, hi, k, None, &work[1..], &r[..60.min(n)]);
            let probe = b.end();
            b.play(&probe, true);
        } else if !b.is_recording() && spare.len() >= 1 {
            b.begin();
            nz_probe_pool_fresh(b, hi, k, None, &work[1..], &r[..60.min(n)]);
            let probe = b.end();
            b.play(&probe, true);
        } else {
            nz_probe_pool(b, hi, k, None, &work[1..], &r[..60.min(n)]);
        }
    } else {
        let a = &r[off..];
        if paired {
            b.begin();
            ge_probe_pool_fresh(b, hi, a, k, None, c, spare, &r[..60.min(n)]);
            let probe = b.end();
            b.play(&probe, true);
        } else if !b.is_recording() && spare.len() >= 3 {
            ge_probe_pool_mbu_uncomp(b, hi, a, k, None, c, spare, &r[..60.min(n)]);
        } else {
            ge_probe_pool(b, hi, a, k, None, c, spare, &r[..60.min(n)]);
        }
    }
    flip(b);
    if let Some(sig) = digit {
        b.x(sig);
    }
}

/// Zero-padding streaming Radix-4 `Replace` product (`split_product_stream`):
/// Computes `z = (2^n * D + a) * r mod p` in place where `z` starts as `[0^n, D]` (`D` has `h = 256-n` bits),
/// X-measuring `a[0..n]` into `masks[0..n]` and immediately recycling each measured wire into the carry bank!
///
/// Switches to zero-padding Radix-4 paired rows (`guard = 32, fold = 70`, precomputed `3*r` top!)
/// as soon as `bank.len() >= r2_min_bank`, hitting ~85k-95k T for `n = 243` (`Q=765, h=13`) and
/// ~45k-55k T for `n = 128` (`Q=668, h=128`)!
pub fn split_product_stream(
    b: &mut B,
    z: &[Q],
    r: &[Q],
    a: &[Q],
    work: &[Q],
    masks: &[BitId],
) {
    let n = r.len();
    let h = 256 - n;
    assert_eq!((z.len(), a.len(), masks.len()), (256, n, n));
    assert!(work.len() >= 2 && h >= 1 && h <= 128);

    let mut zv = z.to_vec();
    zv.rotate_right(h);
    ratio::seed_nonzero(b, &zv, r, h, work, a, false);
    let dirty_all = [a, r].concat();
    mod_double_canonical(b, &mut zv, &dirty_all, C, work[0]);

    let k0 = sparse_shift_k0(h);
    let bit_pos = h + 1 + k0;
    mod_add_high_pow2(b, &zv, bit_pos, work, &dirty_all, false);

    let mut bank = work.to_vec();
    row_fast(b, &zv, r, None, false, &bank, false, &dirty_all);

    // Minimum bank for zero-padding Radix-4 paired rows (guard = 32, end = 60):
    //   Needs: 4 control wires (k, c0, h, sub) + 4 acc4 wires (lo0, lo1, hi0, hi1)
    //          + max(fold = 6+35+27 = 68, mbu_ovf = 1+34+31+33 = 99) = 107 wires!
    //   When n <= 222 (h >= 34, e.g. Q=668), 3*r < 2^224 so mbu_ovf needs ONLY 35 wires -> r2_min = 76!
    let m_hi_est = n.saturating_sub(256 - FAST_GUARD);
    // Exact minimum bank for Radix-4:
    //   ctrl4(4) + acc4(4) + b3_top(m_hi+2 if m_hi>0) + max(fold=68, mbu_ovf=68 if m_hi>0 else 34)
    let r2_min_bank = if m_hi_est == 0 { 76usize } else { 8 + (m_hi_est + 2) + 68 };
    let mut rem = n;
    while rem > 0 {
        if rem >= 2 && bank.len() >= r2_min_bank {
            break;
        }
        rem -= 1;
        zv.rotate_right(1);
        row_fast(b, &zv, r, Some(a[rem]), false, &bank, false, r);
        b.hmr_to(a[rem], masks[rem]);
        bank.push(a[rem]);
    }

    // Radix-4 paired suffix on `rem` remaining digits (`rem` even or odd: if odd, consume 1 more digit first)
    if rem >= 2 && (rem & 1) == 1 {
        rem -= 1;
        zv.rotate_right(1);
        row_fast(b, &zv, r, Some(a[rem]), false, &bank, false, r);
        b.hmr_to(a[rem], masks[rem]);
        bank.push(a[rem]);
    }

    if rem >= 2 {
        let paired_bits = rem;
        let guard = FAST_GUARD; // 32
        let end = FAST_FOLD_W;  // 60
        let offset = 256 - guard; // 224
        let (ctrl4, rest_bank) = bank.split_at(4);
        let (k, c0, hw, sub) = (ctrl4[0], ctrl4[1], ctrl4[2], ctrl4[3]);
        let (acc4, rem_init) = rest_bank.split_at(4);
        let (orig_lo0, orig_lo1, hi0, hi1) = (acc4[0], acc4[1], acc4[2], acc4[3]);
        let mut lo0 = orig_lo0;
        let mut lo1 = orig_lo1;
        let mut pool = rem_init.to_vec();

        // Precompute `b3_top = (3 * r)[offset..258]` (34 bits) if `n > offset`!
        // Note: `r[n..256] == 0`, so `r[offset..n]` has length `m = n - offset` (`<= 32`).
        let m_hi = n.saturating_sub(offset);
        let use_b3 = m_hi > 0;
        let b3_w = if use_b3 { m_hi + 2 } else { 0 };
        let b3_rec_opt = if use_b3 {
            let (b3_top, rpool) = pool.split_at(b3_w);
            b.begin();
            for j in 0..m_hi {
                b.cx(r[offset + j], b3_top[j]);
            }
            add_unsigned(b, &b3_top[1..b3_w], &r[offset..n], false, c0, hw, rpool, r);
            let rec = b.end_carry_pair();
            b.play(&rec, false);
            Some(rec)
        } else {
            None
        };

        for pair in (0..paired_bits / 2).rev() {
            let (b3_top, rem_pool) = pool.split_at(b3_w);
            let a_lo = a[2 * pair];
            let a_hi = a[2 * pair + 1];
            let mut acc = Vec::with_capacity(260);
            acc.push(lo0);
            acc.push(lo1);
            acc.extend_from_slice(&zv);
            acc.push(hi0);
            acc.push(hi1);

            // 1a. acc[0..260] += (2*a_lo - 1) * r (r has length n, tail has 260 - n = h + 4 bits!)
            {
                let tail_len = 260 - n;
                let anc_need = {
                    let mut m = 0usize;
                    while m < tail_len.saturating_sub(2) && m * (m + 1) / 2 < tail_len.saturating_sub(1) {
                        m += 1;
                    }
                    m.min(rem_pool.len())
                };
                let (anc4, car4_base) = rem_pool.split_at(anc_need);
                let mut car4 = Vec::with_capacity(car4_base.len() + 1);
                car4.push(k);
                car4.extend_from_slice(car4_base);
                b.x(sub);
                b.cx(a_lo, sub);
                b.cx(sub, c0);
                add_signed_tail(b, sub, c0, &acc[0..n], r, &acc[n..260], hw, anc4, r, &car4);
                b.cx(sub, c0);
                b.cx(a_lo, sub);
                b.x(sub);
            }

            // 1b. acc[1..260] += (2*a_hi - 1) * r (tail has 259 - n = h + 3 bits; keep sub = !a_hi live!)
            {
                let tail_len = 259 - n;
                let anc_need = {
                    let mut m = 0usize;
                    while m < tail_len.saturating_sub(2) && m * (m + 1) / 2 < tail_len.saturating_sub(1) {
                        m += 1;
                    }
                    m.min(rem_pool.len())
                };
                let (anc3, car3_base) = rem_pool.split_at(anc_need);
                let mut car3 = Vec::with_capacity(car3_base.len() + 1);
                car3.push(k);
                car3.extend_from_slice(car3_base);
                b.x(sub);
                b.cx(a_hi, sub);
                b.cx(sub, c0);
                add_signed_tail(b, sub, c0, &acc[1..1 + n], r, &acc[1 + n..260], hw, anc3, r, &car3);
                b.cx(sub, c0);
            }

            // 2. Fold acc[0..63] += q_top * C (|q_top| in 0..=6)
            {
                const F2_BODY: usize = 35;
                let fold_end = F2_BODY + end - 32; // 63
                let (q0, q1, q2, q_neg) = (acc[256], acc[257], acc[258], acc[259]);
                let (aux6, frest) = rem_pool.split_at(6);
                let (t_m1, m1, m2, p01, p02, p12) = (aux6[0], aux6[1], aux6[2], aux6[3], aux6[4], aux6[5]);
                let (constant, frest) = frest.split_at(F2_BODY);
                let tail_f = fold_end - F2_BODY; // 28
                let anc_f_n = (tail_f.saturating_sub(2)).min(frest.len());
                let (f_anc, f_car) = frest.split_at(anc_f_n);
                let f_car = &f_car[..F2_BODY.min(f_car.len())];

                b.cx(q1, m1);
                b.and_c(q_neg, q0, t_m1);
                b.cx(t_m1, m1);
                b.cx(q2, m2);
                b.cx(q_neg, m2);

                b.and_c(q0, m1, p01);
                b.and_c(q0, m2, p02);
                b.and_c(m1, m2, p12);

                let mask_w = [q0, q0, m1, p01, m2, p02, p12];
                b.begin();
                b.cx(q0, constant[32]);
                b.cx(m1, constant[33]);
                b.cx(m2, constant[34]);
                for m in 1usize..7 {
                    let mut coeff = 0u64;
                    for s_m in 0usize..7 {
                        if (s_m & !m) == 0 { coeff ^= (s_m as u64) * 977; }
                    }
                    if coeff == 0 { continue; }
                    let src = mask_w[m];
                    for j in 0..13 {
                        if (coeff >> j) & 1 != 0 { b.cx(src, constant[j]); }
                    }
                }
                let load = b.end();
                b.play(&load, false);
                b.cx(q_neg, c0);
                add_signed_tail(b, q_neg, c0, &acc[0..F2_BODY], constant, &acc[F2_BODY..fold_end], hw, f_anc, r, f_car);
                b.cx(q_neg, c0);
                b.play(&load, true);

                b.and_u(m1, m2, p12);
                b.and_u(q0, m2, p02);
                b.and_u(q0, m1, p01);
                b.cx(q_neg, m2);
                b.cx(q2, m2);
                b.cx(t_m1, m1);
                b.and_u(q_neg, q0, t_m1);
                b.cx(q1, m1);
            }

            // 3. Erase q_top[3] = sub & acc[258] via MBU and_u (0 T!)
            b.and_u(sub, acc[258], acc[259]);

            // 3b. Erase acc[258] via guard=32 MBU phase comparator!
            {
                let mut hi_a = vec![Q(0); guard + 2];
                hi_a[..guard].copy_from_slice(&acc[offset..256]);
                hi_a[guard] = acc[256];
                hi_a[guard + 1] = acc[257];

                b.x(sub);
                for &q in &hi_a { b.cx(sub, q); }

                if use_b3 {
                    let (aux1, orest) = rem_pool.split_at(1);
                    let is3 = aux1[0];
                    let (s_top, opool) = orest.split_at(guard + 2);
                    b.x(is3);
                    b.cx(a_hi, is3);
                    b.cx(a_lo, is3);

                    b.row_measure(acc[258]);
                    b.row_condition(true);
                    let start = b.tof;
                    b.begin();
                    b.cx(r[offset], s_top[0]);
                    for j in 1..m_hi { b.cx(r[offset + j], b3_top[j]); }
                    for j in 1..b3_w { b.and_c(is3, b3_top[j], s_top[j]); }
                    for j in 1..m_hi {
                        b.cx(r[offset + j], s_top[j]);
                        b.cx(r[offset + j], b3_top[j]);
                    }
                    let source = b.end();
                    b.play(&source, false);
                    crate::point_add::row_add::cmp_phase(b, s_top, &hi_a, c0, &opool[..guard + 1]);
                    b.play(&source, true);
                    b.map_conditional_tof += b.tof - start;
                    b.row_condition(false);

                    b.cx(a_lo, is3);
                    b.cx(a_hi, is3);
                    b.x(is3);
                } else {
                    // n <= 222 => 3*r < 2^224 => s_top == 0 identically!
                    // cmp_phase(0, hi_a, c0=0) == [0 + hi_a >= 2^34] == FALSE? WAIT:
                    // Check exact predicate! In pointadd_frogdrop.rs:2403:
                    //   When sub_orig = 0 (positive): hi_a was flipped by !sub_orig = 1 -> ~acc_top!
                    //   cmp_phase(s_top, ~acc_top) = carry(s_top + ~acc_top) = [acc_top < s_top]!
                    //   WAIT: when s_top == 0 (actually 0 < s < 2^224), acc_top == 0 iff acc < 2^224!
                    //   When ~acc_top == all 1s (i.e. acc_top == 0): acc < 2^224 => acc_258 == 1!
                    //   When sub_orig = 1 (negative): hi_a was NOT flipped -> acc_top;
                    //   acc_258 == 1 iff ~acc < s < 2^224 iff acc_top == all 1s (so hi_a == all 1s)!
                    //   IN BOTH CASES: acc[258] == [hi_a == all 1s]!!
                    //   Wait: check that!
                    //     - sub_orig = 0: hi_a = ~acc_top -> hi_a == all 1s iff acc_top == 0!
                    //     - sub_orig = 1: hi_a = acc_top  -> hi_a == all 1s iff acc_top == all 1s!
                    //   YES!! Under MBU row_measure(acc[258]), apply phase (-1)^{[hi_a == all 1s]}
                    //   using clean `and_c` tree on `hi_a` -> ONLY 33 T * 0.5 = 16.5 T!!
                    b.row_measure(acc[258]);
                    b.row_condition(true);
                    let start = b.tof;
                    let anc = &rem_pool[..guard + 1];
                    b.and_c(hi_a[0], hi_a[1], anc[0]);
                    for j in 2..guard + 1 {
                        b.and_c(anc[j - 2], hi_a[j], anc[j - 1]);
                    }
                    b.cz(anc[guard - 1], hi_a[guard + 1]);
                    for j in (2..guard + 1).rev() {
                        b.and_u(anc[j - 2], hi_a[j], anc[j - 1]);
                    }
                    b.and_u(hi_a[0], hi_a[1], anc[0]);
                    b.map_conditional_tof += b.tof - start;
                    b.row_condition(false);
                }

                for &q in &hi_a { b.cx(sub, q); }
                b.x(sub);
            }
            b.cx(a_hi, sub);
            b.x(sub);

            // 3c. Erase q_top[0..2] algebraically via C == 1 (mod 4) in 1 T!
            b.cx(acc[0], acc[256]);
            b.cx(r[0], acc[256]);
            let t_bit = rem_pool[0];
            b.x(t_bit);
            b.cx(a_lo, t_bit);
            b.cx(acc[0], t_bit);
            b.ccx(t_bit, r[0], acc[257]);
            b.cx(acc[0], t_bit);
            b.cx(a_lo, t_bit);
            b.x(t_bit);
            b.cx(acc[1], acc[257]);
            b.cx(r[1], acc[257]);

            // 4. Advance 258-wire ring & consume a_hi, a_lo into pool!
            lo0 = acc[256];
            lo1 = acc[257];
            zv.copy_from_slice(&acc[0..256]);
            b.hmr_to(a_hi, masks[2 * pair + 1]);
            b.hmr_to(a_lo, masks[2 * pair]);
            pool.extend([a_hi, a_lo]);
        }

        // Restore orig_lo0 / orig_lo1 into ring
        let pos = paired_bits - 2;
        debug_assert_eq!(zv[pos], orig_lo0);
        debug_assert_eq!(zv[pos + 1], orig_lo1);
        b.swap(orig_lo0, lo0);
        b.swap(orig_lo1, lo1);
        zv[pos] = lo0;
        zv[pos + 1] = lo1;

        if let Some(b3_rec) = b3_rec_opt {
            b.play(&b3_rec, true);
        }
        bank.extend_from_slice(&a[..paired_bits]);
    }

    // Final `-r` row + halve + restore wire order + remove sparse shift!
    row_fast(b, &zv, r, None, true, &bank, false, r);
    b.begin();
    narrow_constant(b, &zv[4..FAST_FOLD_W], N::from((C - 1) >> 4), Some(zv[0]), &bank, r);
    let halve = b.end();
    b.play(&halve, true);
    zv.rotate_left(1);
    for i in 0..256 {
        while zv[i] != z[i] {
            let j = z.iter().position(|&q| q == zv[i]).unwrap();
            b.swap(zv[i], zv[j]);
            zv.swap(i, j);
        }
    }
    mod_sub_c_shifted(b, z, k0, &bank, r, false);
}

/// Fast paired `Repair` inner product (`split_phase_product_core`):
/// Recorded inside `play_staged_pair`, runs `PhaseFold` + pool-accelerated `add_unsigned` undo
/// + `fold_width = 70` DP `fold_segment` + `guard = 32` `ge_probe_pool_fresh` + ultra-sparse shift!
pub fn split_phase_product_core(
    b: &mut B,
    z: &[Q],
    r: &[Q],
    a: &[Q],
    work: &[Q],
) {
    let n = r.len();
    let h = 256 - n;
    assert_eq!((z.len(), a.len()), (256, n));
    assert!(work.len() >= 2 && h >= 1 && h <= 128);

    let mut zv = z.to_vec();
    zv.rotate_right(h);
    ratio::seed_nonzero(b, &zv, r, h, work, a, true);
    let dirty_all = [a, r].concat();
    mod_double_canonical(b, &mut zv, &dirty_all, C, work[0]);

    let k0 = sparse_shift_k0(h);
    let bit_pos = h + 1 + k0;
    mod_add_high_pow2(b, &zv, bit_pos, work, &dirty_all, true);

    row_fast(b, &zv, r, None, false, work, true, &dirty_all);
    for i in (0..n).rev() {
        zv.rotate_right(1);
        row_fast(b, &zv, r, Some(a[i]), false, work, true, a);
    }
    row_fast(b, &zv, r, None, true, work, true, a);
    b.begin();
    narrow_constant(b, &zv[4..FAST_FOLD_W], N::from((C - 1) >> 4), Some(zv[0]), work, r);
    let halve = b.end();
    b.play(&halve, true);
    zv.rotate_left(1);
    for i in 0..256 {
        while zv[i] != z[i] {
            let j = z.iter().position(|&q| q == zv[i]).unwrap();
            b.swap(zv[i], zv[j]);
            zv.swap(i, j);
        }
    }
    mod_sub_c_shifted(b, z, k0, work, &dirty_all, true);
}

/// Complete end-to-end `prefix_product_fast` (`Replace` or `Repair`) dropping straight into
/// `short_ratio::prefix_product`'s contract at `Q <= 765` (`h = 11..15` `lookup` tail)!
pub fn prefix_product_fast(
    b: &mut B,
    x: &[Q],
    y: &[Q],
    h: usize,
    pool: &[Q],
    repair: Option<&[BitId]>,
) -> Vec<BitId> {
    let n = 256 - h;
    let (r, prev) = x.split_at(n);
    let sign = pool[0];
    let (u, w) = pool[1..].split_at(h);
    let retain = w.len() >= n + 4;
    let loan = if retain { &[][..] } else { prev };
    let free = [loan, w].concat();
    let (low, work) = free.split_at(n);
    let z = [low, &y[n..]].concat();
    let saved = b.stage_words;
    let mut dm = vec![];
    ratio::release(b, loan, &mut dm);
    let (inv, ws) = w.split_at(h);
    b.begin();
    let (held, scratch) = if h <= 15 {
        ratio::lookup(b, u, inv, ws);
        (vec![], ws.to_vec())
    } else {
        ratio::direct_reciprocal(b, u, inv, ws, r)
    };
    let reciprocal = b.end();
    let lift_y = |b: &mut B| {
        let bank = [&scratch[..], loan].concat();
        let (q, tmp) = bank.split_at(h);
        ratio::lift_quotient(b, y, u, q, inv, tmp, r);
        ratio::lift(b, y, u, q, tmp, r);
    };
    let mut result = vec![];
    if let Some(m) = repair {
        b.play(&reciprocal, false);
        b.begin();
        lift_y(b);
        let scaled = b.end_carry_pair();
        b.play(&scaled, false);
        let mut im = Vec::new();
        ratio::release(b, inv, &mut im);
        ratio::release(b, &held, &mut im);
        b.stage_words = true;
        b.begin();
        ratio::negate(b, y, sign, w, &[r, u].concat());
        split_phase_product_core(b, &z, r, &y[..n], work);
        b.stage_words = saved;
        let pair = b.play_staged_pair(false);
        product_phase_bits(b, r, &z, n, n, m, work);
        b.undo_staged_pair(pair);
        b.play(&reciprocal, false);
        for (q, m) in im {
            b.z_if(q, m);
        }
        b.play(&scaled, true);
    } else {
        result = b.fresh_bits(n);
        split_product_stream(b, &z, r, &y[..n], work, &result);
        for (&a, &t) in low.iter().zip(y) {
            b.swap(a, t);
        }
        ratio::negate(b, y, sign, w, &[r, u].concat());
        b.play(&reciprocal, false);
        lift_y(b);
    }
    if retain {
        b.play(&reciprocal, true);
        return result;
    }
    let previous: Vec<_> = prev.iter().rev().copied().collect();
    ratio::lift_quotient(b, r, u, &previous, inv, &scratch, y);
    b.play(&reciprocal, true);
    ratio::stack::transpose(b, u, &previous, w, y);
    ge_probe_pool(
        b,
        &[&w[1..2], &previous[..]].concat(),
        u,
        w[0],
        None,
        w[2],
        &w[3..],
        y,
    );
    for (q, m) in dm {
        b.z_if(q, m);
    }
    result
}
