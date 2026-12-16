//! Staged signed Horner with two clean controls. A short prefix of the
//! multiplier shares wires with the accumulator. The opposite traversal
//! needs to reproduce only the remaining (measured) low digits.
#[path = "short_ratio.rs"]
pub(in crate::point_add) mod ratio;
use super::{narrow_carry, narrow_constant, narrow_sum, FoldBit};
use crate::circuit::{BitId, QubitId as Q};
use crate::point_add::{
    arith::{ttk_add, ttk_carry},
    builder::B,
    canonical_short_clean::{add_small_clean, mod_double_canonical, xor_lt_small},
    frogdrop::inc_mixed,
    frogdrop_sched::{p, N},
    lehmer_inv::{add_signed_tail, ge_probe_pool, ge_probe_pool_fresh},
    mask::mcx_dirty,
    modp_frogdrop::C,
};
pub(in crate::point_add) use ratio::{prefix_product, product as ratio_product};

/// Toggle [x >= (p+1)/2] or conditionally replace x by p-x.
/// Both operations use the complete high limb, even in the short
/// interval between (p+1)/2 and 2^255. No payload wire is needed.
pub(in crate::point_add) fn inverse_reflection(b: &mut B, x: &[Q], sign: Q, toggle: bool) {
    let available = crate::point_add::lehmer_pl::lehmer_q_cap() - b.live as usize;
    let bank = b.alloc_n(available.min(252));
    let c = (C - 1) >> 4;
    if toggle && bank.len() < 252 {
        b.cx(x[255], sign);
        b.x(bank[0]);
        let src: Vec<_> = (0..252)
            .map(|i| FoldBit((i < 64 && c >> i & 1 != 0).then_some(bank[0]), None))
            .collect();
        b.begin();
        narrow_carry(b, &x[3..255], &src, bank[1], &bank[2..], &[]);
        let test = b.end();
        b.play(&test, false);
        b.cx(bank[1], sign);
        b.play(&test, true);
        b.x(bank[0]);
    } else if toggle {
        // x + (C-1)/2 cannot wrap for x < p.
        b.cx(x[255], sign);
        super::const_ovf_probe(
            b,
            &x[3..255],
            |i| i < 64 && c >> i & 1 != 0,
            false,
            Some(sign),
            &bank,
        );
    } else {
        // ~(x + C-1) = p-x. C-1 has four trailing zeroes.
        let src: Vec<_> = (0..252)
            .map(|i| FoldBit((i < 64 && c >> i & 1 != 0).then_some(sign), None))
            .collect();
        narrow_sum(b, &x[4..], &src, &bank, &[]);
        for &q in x {
            b.cx(sign, q);
        }
    }
    b.free_n(&bank);
}

fn zero(b: &mut B, word: &[Q], out: Q, dirty: &[Q]) {
    for &q in word {
        b.x(q);
    }
    mcx_dirty(b, word, out, dirty);
    for &q in word {
        b.x(q);
    }
}

// Inject the translation when the active lane is zero. The next
// canonical doubling turns this into the same 2^d R as a dense add.
fn seed_offset(d: usize) -> N {
    let mut offset = super::horner_shift();
    for _ in 1..d {
        offset = (offset + offset) % p();
    }
    offset
}

// z starts at D < 2^d. Inactive lanes hold D. At tick j, XOR j
// on the inactive lanes, activate zeros and undo the XOR only on
// lanes still inactive. Active lanes entered at some i >= j and
// now hold offset + (i-j)*x mod p. For nonzero x these cannot equal offset at
// the next tick. The full field correction is essential here.
fn seed(b: &mut B, z: &[Q], x: &[Q], d: usize, active: Q, k: Q, dirty: &[Q]) {
    assert!((1..=5).contains(&d));
    let offset = seed_offset(d);
    let translate = |b: &mut B| {
        for (i, &q) in z.iter().enumerate() {
            if offset.bit(i) {
                b.cx(active, q);
            }
        }
    };
    for j in (0..1usize << d).rev() {
        let select = |b: &mut B| {
            for (i, &q) in z[..d].iter().enumerate() {
                if j >> i & 1 != 0 {
                    b.x(q);
                    b.cx(active, q);
                }
            }
        };
        translate(b);
        select(b);
        zero(b, z, active, x);
        select(b);
        if j == 0 {
            break;
        }
        translate(b);
        ttk_add(b, x, z, Some(active), Some((k, dirty[0])));
        for &q in z {
            b.x(q);
        }
        // Inactive values are small and need no enable on this test.
        xor_lt_small(b, z, C, None, k, x);
        for &q in z {
            b.x(q);
        }
        // On active lanes !active is a clean carry. Inactive lanes
        // have k=0 and z<32, so the two low predicates do nothing.
        // The incoming one increments the all-zero high word once.
        // Reset that single bit after the carry has been restored.
        b.x(active);
        add_small_clean(b, z, k, C, active, dirty);
        b.cx(active, z[33]);
        b.x(active);
        // The corrected sum is below x exactly on active wrap.
        // During phase repair the adjoint reconstructs this predicate.
        b.begin();
        for &q in z {
            b.x(q);
        }
        ttk_carry(b, x, z, active, k, dirty[0]);
        for &q in z {
            b.x(q);
        }
        let wrapped = b.end_fresh_word(&[k]);
        b.play(&wrapped, true);
    }
    // At x=0 the toggle at D activates, the next deactivates
    // and leaves D-1. Restore D in this branch. After the remaining
    // doublings it occupies only the unmeasured high d bits, yielding
    // a reversible extension even at zero.
    b.x(active);
    inc_mixed(b, active, &z[..d], &[k], dirty);
    // An inactive lane has x=0 and D>0. Encode D as (offset+D)
    // XOR offset before removing the flag. Only the low d bits and
    // the following run of ones can change. The low d bits of this
    // encoding vanish exactly for D=0.
    let stop = (d..256).find(|&i| !offset.bit(i)).unwrap() + 1;
    for i in 0..stop {
        if offset.bit(i) {
            inc_mixed(b, active, &z[i..stop], &[k], dirty);
            b.cx(active, z[i]);
        }
    }
    zero(b, x, k, z);
    b.cx(k, active);
    for &q in &z[..d] {
        b.x(q);
    }
    mcx_dirty(b, &[&z[..d], &[k]].concat(), active, dirty);
    for &q in &z[..d] {
        b.x(q);
    }
    zero(b, x, k, z);
    for (i, &q) in z.iter().enumerate() {
        if offset.bit(i) {
            b.x(q);
        }
    }
}

// Fold v*(C-1) + (-1)^sig k*C. Complement under k & sig, so
// the magnitude is k + (C-1)*(one + 2*two), with exclusive flags.
// The low addend bit can hold one until the fold toggles z[0] by k.
fn fold(b: &mut B, z: &[Q], x: &[Q], sig: Q, k: Q, tmp: Q, spare: &[Q], paired: bool) {
    let one = x[0];
    let dirty = &x[2..];
    b.cx(z[0], one);
    b.cx(k, one);
    let toggle_two = |b: &mut B, out| {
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

    let stream = paired && spare.len() >= 2;
    // Once two more clean controls fit, let the phase-fold adjoint
    // reconstruct the return carries in segments. With fewer controls
    // the same forward ladder still uses the recorded dirty return.
    let fast = stream && spare.len() >= 4 && crate::point_add::lehmer_pl::tail_band() && x.len() < 256;
    if stream && !fast {
        b.begin();
    }
    if !fast {
        // F(t) is the carry from adding k + 976*one + 1952*t to
        // the low 11 bits. With just two controls the third bit r is
        // dirty. F(0) XOR F(r) XOR F(r XOR two) = F(two), for either r.
        // The same bitwise XOR convention must be used in both probes
        // when one and the dirty bit are simultaneously set.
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
            narrow_carry(b, &z[..11], &src, tmp, &[], dirty);
        };
        let t = spare.first().copied().unwrap_or(x[1]);
        // The diagonal already supplies the magnitude flag at both
        // ends of its return tape. Keep it through the low carry probe.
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
            // The second high source uses two zeroes. The two flag can be
            // cleared between the additions since it is cheap to recompute.
            let two = spare[0];
            super::fold_high(b, z, 11, tmp, one, two, &[spare[1], two], dirty, |b| {
                toggle_two(b, two)
            });
            toggle_two(b, two);
            b.play(&carry, true);
            toggle_two(b, two);
            inc_mixed(b, k, &z[..11], spare, dirty);
            // On bits 4..10, add -one - 2*(one+two) - 4*two + 64*one.
            // A dirty pair sums to -1. Replace its entries at 0,1,2,6
            // by (2-one, 1-one-two, 1-two, 1+one), respectively.
            let (a, u) = (spare[0], spare[1]);
            let dst = &z[4..11];
            b.x(one);
            b.x(u);
            ttk_add(
                b,
                &[one, tmp, a, dirty[0], dirty[1], dirty[2], u],
                dst,
                None,
                None,
            );
            b.x(one);
            toggle_two(b, tmp);
            b.cx(tmp, a);
            b.cx(one, a);
            b.x(a);
            b.x(tmp);
            for &q in &dirty[..3] {
                b.x(q);
            }
            ttk_add(
                b,
                &[u, a, tmp, dirty[0], dirty[1], dirty[2], one],
                dst,
                None,
                None,
            );
            for &q in &dirty[..3] {
                b.x(q);
            }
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
            // Low word modulo 2048. 976 = 1024-32-16, and 1952 = -64-32.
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
    }
    if stream {
        let undo = (!fast).then(|| b.end());
        let two = spare[0];
        toggle_two(b, two);
        let mut source = vec![FoldBit(Some(k), None)];
        for i in 1..z.len() {
            let a = (i < 64 && (C - 1) >> i & 1 != 0).then_some(one);
            let d = (i <= 64 && (C - 1) >> (i - 1) & 1 != 0).then_some(two);
            source.push(FoldBit(a.or(d), a.and(d)));
        }
        let masks = b.fresh_bits(z.len() - 1);
        b.phase_fold(super::PhaseFold {
            target: z.to_vec(),
            source,
            bank: if fast { [&[tmp][..], &spare[1..]].concat() } else { vec![tmp, spare[1]] },
            duplicate: None,
            masks,
            undo,
            dirty_high: if fast && spare.len() <= 6 { x[2..80].to_vec() } else { Vec::new() },
            carry_out: false,
        });
        toggle_two(b, two);
    }
    complement(b);
    b.cx(z[0], one);
}

// The three fold corrections share a carry window. The 60-wire dirty
// loans used by the row adder and comparison are independent of it.
pub(super) fn fold_width() -> usize {
    let tail = if crate::point_add::lehmer_pl::tail_band() {
        48
    } else {
        28
    };
    32 + tail
}

fn row(
    b: &mut B,
    z: &[Q],
    x: &[Q],
    digit: Option<Q>,
    sub: bool,
    work: &[Q],
    paired: bool,
    loan: &[Q],
) {
    let (k, c, spare) = (work[0], work[1], &work[2..]);
    if let Some(sig) = digit {
        b.x(sig);
        if paired {
            // The sign complements the low word. Its carry is the
            // borrow for a subtraction, independent of the top XOR.
            for &q in z {
                b.cx(sig, q);
            }
            b.begin();
            crate::point_add::lehmer_inv::add_unsigned(
                b,
                &[z, &[k]].concat(),
                x,
                false,
                c,
                c,
                spare,
                &loan[..60],
            );
            let undo = b.end();
            let mut source: Vec<_> = x.iter().map(|&q| FoldBit(Some(q), None)).collect();
            source.resize(256, FoldBit(None, None));
            let masks = b.fresh_bits(255);
            b.phase_fold(super::PhaseFold {
                target: z.to_vec(),
                source,
                bank: vec![c, k],
                duplicate: None,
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
            if x.len() == 256 {
                add_signed_tail(b, sig, c, z, x, &[k], c, &[], &[], spare);
            } else {
                let tail = [&z[x.len()..], &[k]].concat();
                add_signed_tail(
                    b,
                    sig,
                    c,
                    &z[..x.len()],
                    x,
                    &tail,
                    c,
                    spare,
                    &loan[..60],
                    &[],
                );
            }
            b.cx(sig, c);
        }
        fold(b, &z[..fold_width()], x, sig, k, c, spare, paired);
    } else {
        if sub {
            for &q in z {
                b.x(q);
            }
        }
        if x.len() == 256 {
            b.x(c);
            ttk_add(b, x, z, Some(c), Some((k, loan[0])));
            b.x(c);
        } else {
            crate::point_add::lehmer_inv::add_unsigned(
                b,
                &[z, &[k]].concat(),
                x,
                false,
                c,
                c,
                spare,
                loan,
            );
        }
        narrow_constant(b, &z[..fold_width()], N::from(C), Some(k), &work[1..], x);
        if sub {
            for &q in z {
                b.x(q);
            }
        }
    }
    let hi = &z[208..];
    let a = &x[208..];
    if x.len() < 256 {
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
        if paired {
            b.begin();
            ge_probe_pool_fresh(b, hi, a, k, None, c, spare, &x[..60]);
            let probe = b.end();
            b.play(&probe, true);
        } else {
            ge_probe_pool(b, hi, a, k, None, c, spare, &x[..60]);
        }
        flip(b);
        if let Some(sig) = digit {
            b.x(sig);
        }
        return;
    }
    let complement = |b: &mut B| {
        for &q in hi {
            if let Some(sig) = digit {
                b.cx(sig, q);
            }
            if !sub {
                b.x(q);
            }
        }
        for &q in a {
            b.x(q);
        }
    };
    complement(b);
    b.x(k);
    if paired {
        b.begin();
        ge_probe_pool_fresh(b, a, hi, k, None, c, spare, &[]);
        let r = b.end();
        b.play(&r, true);
    } else {
        ge_probe_pool(b, a, hi, k, None, c, spare, &[]);
    }
    complement(b);
    if let Some(sig) = digit {
        b.x(sig);
    }
}

// The diagonal can use extra shared digits. In the reversible
// extension at x=0, suppress their phase as the true product is zero.
pub(in crate::point_add) fn product_phase_bits(
    b: &mut B,
    x: &[Q],
    z: &[Q],
    n: usize,
    measured: usize,
    m: &[BitId],
    work: &[Q],
) {
    for (&q, &mask) in z[..n].iter().zip(m) {
        b.z_if(q, mask);
    }
    if measured == n {
        return;
    }
    let (nz, tmp) = (work[1], work[2]);
    b.begin();
    crate::point_add::lehmer_inv::nz_probe_pool(b, x, nz, None, &work[2..], z);
    let check = b.end();
    b.play(&check, false);
    for i in n..measured {
        b.and_c(nz, z[i], tmp);
        b.z_if(tmp, m[i]);
        b.and_u(nz, z[i], tmp);
    }
    b.play(&check, true);
}

pub(in crate::point_add) fn product(
    b: &mut B,
    z: &[Q],
    x: &[Q],
    y: &[Q],
    work: &[Q],
    consume: Option<&[BitId]>,
) {
    product_impl(b, z, x, y, work, consume, false)
}

fn product_impl(
    b: &mut B,
    z: &[Q],
    x: &[Q],
    y: &[Q],
    work: &[Q],
    consume: Option<&[BitId]>,
    nonzero_remainder: bool,
) {
    let d = 256 - y.len();
    let dirty = [y, x].concat();
    let mut zv = z.to_vec();
    // Relabel the missing digits into the low positions of the seed.
    if d > 0 {
        zv.rotate_right(d);
        if nonzero_remainder {
            ratio::seed_nonzero(b, &zv, x, d, work, y, consume.is_none() && crate::point_add::lehmer_pl::tail_band());
        } else if x.len() < 256 {
            ratio::seed(b, &zv, x, d, work, y);
        } else {
            seed(b, &zv, x, d, work[0], work[1], &dirty);
        }
        // Doubling borrows only y and the idle source.
        mod_double_canonical(b, &mut zv, &dirty, C, work[0]);
    }
    // Translation before the first signed row is 2^d R, just as if
    // the prefix had been processed using d ordinary shifted rows.
    let r = super::horner_shift();
    let mut off = r;
    for _ in 0..d {
        off = (off + off) % p();
    }
    if d == 0 {
        for (i, &q) in zv.iter().enumerate() {
            if off.bit(i) {
                b.x(q);
            }
        }
    } else if x.len() < 256 {
        super::subtract_translation(b, &zv, work, &dirty, p() - off, false);
    }
    let paired = consume.is_none();
    let mut bank = work.to_vec();
    row(b, &zv, x, None, false, &bank, paired, y);
    for i in (0..y.len()).rev() {
        zv.rotate_right(1);
        row(b, &zv, x, Some(y[i]), false, &bank, paired, y);
        if let Some(masks) = consume {
            b.hmr_to(y[i], masks[i]);
            bank.push(y[i]);
            let required = 4 + 256 - x.len();
            if bank.len() == required || (crate::point_add::lehmer_pl::tail_band()
                && x.len() < 256 && bank.len() > required)
            {
                let padded = [x, &bank[4..required]].concat();
                super::mul_mod_p_signed_ex(
                    b,
                    z,
                    &y[..i],
                    &padded,
                    true,
                    false,
                    false,
                    0,
                    &bank[..4],
                    &[],
                    true,
                    false,
                    Some(&masks[..i]),
                    Some(zv),
                );
                return;
            }
        }
    }
    row(b, &zv, x, None, true, &bank, paired, y);
    b.begin();
    narrow_constant(b, &zv[4..fold_width()], N::from((C - 1) >> 4), Some(zv[0]), work, x);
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
    super::remove_horner_shift(b, z, work, &dirty, consume.is_none());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::tests_frogdrop::{run, Rng};

    pub(super) fn put(w: &mut [u64], reg: &[Q], lane: usize, value: N) {
        for (i, q) in reg.iter().enumerate() {
            let dst = &mut w[q.0 as usize];
            *dst = (*dst & !(1 << lane)) | (u64::from(value.bit(i)) << lane);
        }
    }

    #[test]
    fn tight_seed_all_prefixes() {
        let mut rng = Rng::new(765);
        let one = N::from(1);
        for d in 1..=5 {
            let mut b = B::new();
            let z = b.alloc_n(256);
            let x = b.alloc_n(256);
            let y = b.alloc_n(256 - d);
            let f = b.alloc_n(2);
            seed(&mut b, &z, &x, d, f[0], f[1], &[&y[..], &x].concat());
            b.flush_dependency();
            for pair in [
                [N::ZERO, one],
                [p() - one, one << 255],
                [p() / N::from(3), one << 32],
            ] {
                let mut init = vec![0; b.width() as usize];
                for q in &y {
                    init[q.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0..64 {
                    let a = pair[lane / 32];
                    let prefix = N::from(lane % (1 << d));
                    put(&mut init, &x, lane, a);
                    put(&mut init, &z, lane, prefix);
                    put(&mut want, &x, lane, a);
                    let v = if a == N::ZERO {
                        prefix
                    } else {
                        prefix * a % p()
                    };
                    put(&mut want, &z, lane, (v + seed_offset(d)) % p());
                }
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                assert_eq!(sim.phase, 0);
                assert_eq!(sim.q, want, "prefix bits={d}");
            }
        }
    }

    #[test]
    fn tight_fold_exhaustive_low_word() {
        let mut rng = Rng::new(770);
        for extra in 0..=2 {
            let mut b = B::new();
            let z = b.alloc_n(fold_width());
            let x = b.alloc_n(256);
            let sig = b.alloc();
            let k = b.alloc();
            let work = b.alloc_n(1 + extra);
            fold(&mut b, &z, &x, sig, k, work[0], &work[1..], false);
            b.flush_dependency();
            for group in 0..256 {
                let mut init = vec![0; b.width() as usize];
                for q in &x {
                    init[q.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0..64 {
                    let code = (64 * group + lane) as u64;
                    let (v, carry, neg) = ((code >> 11) & 1, (code >> 12) & 1, code >> 13);
                    let hi = match lane % 3 {
                        0 => u128::MAX,
                        1 => 0,
                        _ => (u128::from(rng.next()) << 64) | u128::from(rng.next()),
                    };
                    let a = (hi << 11) | u128::from(code & 2047);
                    let diff = if neg == 0 { u128::from(C) } else { u128::from(C).wrapping_neg() };
                    let s = a.wrapping_add(u128::from(v * (C - 1))).wrapping_add(u128::from(carry) * diff);
                    for w in [&mut init, &mut want] {
                        put(w, &x[..1], lane, N::from(v ^ (a as u64 & 1)));
                        put(w, &[sig], lane, N::from(neg));
                        put(w, &[k], lane, N::from(carry));
                    }
                    put(&mut init, &z, lane, N::from(a));
                    put(&mut want, &z, lane, N::from(s));
                }
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                assert_eq!(sim.phase, 0);
                assert_eq!(sim.q, want, "extra={extra} group={group}");
            }
        }
    }
}
