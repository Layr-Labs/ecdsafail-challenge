//! Two encodings of the same Euclidean quotient list. A quotient
//! 1 b[k-1] ... b[0] takes k up ticks and k+1 down ticks. During
//! division push nothing on up, 0 on the first down and (1,b) on
//! subsequent downs. Unused positions equal the current shift depth.
//! Popping while undoing the remainder moves writes the ordinary
//! gamma code 0^k 1 b[k-1] ... b[0] into the vacated positions.
//! Reverse the pop circuit to apply the same moves to coefficients.
use super::*;
use crate::point_add::lehmer_inv::ge_const_cubes_mcx;

pub(super) fn euclid(b: &mut B, x: &[Q], md: Option<&[Q]>, out: &[Q], pool: &[Q], dirty: &[Q]) {
    let h = out.len();
    // Exact upper bounds by continuant dominance (see the test below).
    let ticks = match h {
        36 => 87,
        37 => 90,
        38 => 92,
        39 => 95,
        _ => (5 * h + 2) / 2,
    };
    let unary = h >= 37;
    // Set the least sampled bit to one, so B is odd and the
    // numerator approximation error is at most 1/A plus C/2^256.
    // At h>=38 take A=2^(2h). The stopping remainder is strictly
    // below 2^h and v<2^h. Even after multiplying the error by v,
    // (remainder + v + v*A*C/2^256)/A < 2^(1-h). The first shift
    // cannot reach A since the active B has an odd factor >1.
    // All later shifts are bounded by the preceding remainder.
    let small = h >= 38 && md.is_none();
    let m = 2 * h + usize::from(!small);
    // The rightmost one is a bottom marker. The number of
    // positions after it is exactly the current shift depth on
    // active rows. This saves both a counter and its replay.
    let tight = h == 39 && md.is_none();
    let (path, w) = pool.split_at(ticks + 1);
    let (idle, w) = w.split_at(if unary { 1 } else { ticks.ilog2() as usize + 1 });
    let (data, w) = w.split_at(if md.is_some() {
        0
    } else {
        m + 2 + usize::from(!small)
    });
    let a = md.unwrap_or_else(|| &data[..m + 1]);
    let r = if md.is_some() {
        x.to_vec()
    } else if small {
        [&data[m + 1..], &x[257 - m..]].concat()
    } else {
        [&data[m + 1..m + 2], &x[257 - m..], &data[m + 2..]].concat()
    };
    let cutoff = if md.is_some() { 0 } else { m - h };
    // For unary padding, leave a zero after the final active slot,
    // then write a one per idle tick. During transcoding the suffix
    // above the current tick is all ones exactly on idle ticks.
    let marked = [path, idle].concat();
    let (phase, up, down, bit, swap, stop, c) = (
        w[0],
        w[1],
        w[2],
        w[3],
        w[4],
        w[5],
        w[if tight { 5 } else { 6 }],
    );
    let t = if unary { c } else { w[7] };
    let used = if tight {
        6
    } else if unary {
        7
    } else {
        8
    };
    let work = &w[used + usize::from(md.is_some())..];
    let action = |b: &mut B, a: &[Q], r: &[Q], coeff: bool, pad: &[Q]| {
        // The up/down/stop predicates are one-hot. Borrow stop
        // as the carry while c holds a suffix condition.
        let zero = if unary { stop } else { c };
        let tail = if unary { stop } else { t };
        if unary {
            b.x(stop);
            b.cx(up, stop);
            b.cx(down, stop);
        }
        if coeff {
            cadd_fast(b, bit, a, r, a.len(), zero, tail, pad, dirty);
        } else {
            csub_fast(b, bit, a, r, a.len(), zero, tail, pad, dirty);
        }
        if unary {
            b.x(stop);
            b.cx(up, stop);
            b.cx(down, stop);
        }
        shift(b, up, r, false);
        b.cx(swap, down);
        shift(b, down, r, true);
        b.cx(swap, down);
        cswap_regs(b, swap, &a[..r.len()], r);
    };
    // A first down tick swaps at depth zero. A subsequent one
    // swaps at depth one. These are the last two possible marker
    // positions before extending the stack by this tick.
    let at_end = |b: &mut B, p: &[Q]| {
        let j = p.len() - 2;
        if j > 0 {
            b.cswap(phase, p[j - 1], p[j]);
        }
        b.ccx(down, p[j], swap);
        if j > 0 {
            b.cswap(phase, p[j - 1], p[j]);
        }
    };
    let update = |b: &mut B, p: &[Q]| {
        shift(b, down, p, false);
        b.cx(bit, p[0]);
        b.cx(down, p[0]);
        b.cx(phase, p[0]);
        shift(b, phase, p, false);
        b.cx(phase, p[0]);
        b.ccx(down, p[0], phase);
        b.cx(down, phase);
        b.cx(swap, phase);
    };
    let read = |b: &mut B, p: &[Q]| {
        b.x(stop);
        b.ccx(stop, p[p.len() - 1], swap);
        b.x(stop);
        b.cx(phase, down);
        b.cx(swap, down);
        b.x(up);
        b.cx(stop, up);
        b.cx(down, up);
        // A leading zero stands for the implicit leading one in q.
        b.cx(down, bit);
        b.x(p[1]);
        mcx_dirty(b, &[down, p[0], p[1]], bit, dirty);
        b.x(p[1]);
    };
    let transcode = |b: &mut B, coeff: bool, u: &[Q], v: &[Q], par: Option<Q>| {
        // In the narrowest denominator, borrow a high data wire
        // only after the remainders have been restored.
        let grouped = unary && (!tight || coeff);
        let c = if tight && coeff { data[2 * h] } else { c };
        for len in (1..=ticks).rev() {
            let p = &path[..=len];
            let last = p[len];
            // Keep one condition for a group of eight suffixes.
            // The bits above the group have already been converted.
            let end = ((len + 7) & !7).min(ticks);
            let high = &marked[end + 1..];
            let local = [&marked[len + 1..end + 1], &[c]].concat();
            let scratch = [work, &[up, down, bit, swap]].concat();
            let toggle_idle = |b: &mut B| {
                if unary && !grouped {
                    crate::point_add::lehmer_inv::trial_mcx(
                        b,
                        &marked[len + 1..],
                        stop,
                        &scratch,
                        dirty,
                    );
                } else if grouped {
                    crate::point_add::lehmer_inv::trial_mcx(b, &local, stop, &scratch, dirty);
                } else if work.len() >= idle.len() {
                    crate::point_add::mask::ge_const(
                        b,
                        idle,
                        (ticks - len + 1) as isize,
                        stop,
                        work,
                    );
                } else {
                    ge_const_cubes_mcx(b, idle, ticks - len + 1, stop, &[], dirty);
                }
            };
            if grouped && len == end {
                mcx_dirty(b, high, c, dirty);
            }
            toggle_idle(b);
            read(b, p);
            if coeff || md.is_none() {
                b.begin();
                action(b, u, v, coeff, work);
                let mv = b.end();
                b.play(&mv, true);
            }
            if let Some(q) = par {
                b.cx(swap, q);
            }
            b.begin();
            update(b, p);
            let push = b.end();
            b.play(&push, true);
            b.cx(bit, last);
            // Gamma code plus pre-state determines every control.
            if unary {
                b.x(stop);
                b.ccx(stop, last, bit);
                b.x(stop);
            } else {
                b.cx(last, bit);
            }
            at_end(b, p);
            b.cx(up, down);
            b.x(down);
            b.cx(stop, down);
            b.x(phase);
            b.x(stop);
            b.x(last);
            crate::point_add::lehmer_inv::trial_mcx(b, &[phase, stop, last], up, &[down], dirty);
            b.x(last);
            b.x(stop);
            b.x(phase);
            toggle_idle(b);
            if grouped && len % 8 == 1 {
                mcx_dirty(b, high, c, dirty);
            }
        }
    };
    b.begin();
    if md.is_none() {
        b.x(a[m]);
        b.x(r[0]);
    } else {
        modulus(b, a, &r, pool, dirty);
    }
    b.x(path[0]);
    for len in 1..=ticks {
        let (p, extra) = path.split_at(len + 1);
        let bank = [
            work,
            if unary {
                &extra[extra.len().min(1)..]
            } else {
                extra
            },
        ]
        .concat();
        let pad = &bank[..];
        nz_probe_pool(b, &r[cutoff..], down, None, pad, dirty);
        b.x(stop);
        b.cx(down, stop);
        ge_probe_pool(b, &a[1..], &r, up, Some(down), swap, pad, dirty);
        b.cx(up, down);
        ge_probe_pool(b, a, &r, bit, Some(down), swap, pad, dirty);
        at_end(b, p);
        action(b, a, &r, false, pad);
        update(b, p);
        if unary {
            b.cx(stop, marked[len + 1]);
        } else {
            inc_mixed(b, stop, idle, pad, dirty);
        }
        b.begin();
        read(b, p);
        let used = b.end();
        b.play(&used, true);
        if unary {
            b.cx(marked[len + 1], stop);
        } else {
            nz_probe_pool(b, idle, stop, None, pad, dirty);
        }
    }
    transcode(b, false, a, &r, None);
    if md.is_none() {
        b.x(a[m]);
        b.x(r[0]);
    } else {
        b.x(a[0]);
    }
    let (u, v, par) = if md.is_some() {
        (a, &r[..], Some(w[used]))
    } else {
        (&data[..h], &data[h..2 * h], None)
    };
    b.x(v[0]);
    b.begin();
    transcode(b, true, u, v, par);
    let replay = b.end();
    b.play(&replay, true);
    if let Some(p) = par {
        for &q in u {
            b.cx(p, q);
        }
        inc_mixed(b, p, u, work, dirty);
        cadd_fast(b, p, u, v, h, c, t, work, dirty);
    }
    // v recovers the original modulus in the full gcd. Restore
    // that caller input before pairing only private history wires.
    if md.is_some() {
        for (&i, &j) in u.iter().zip(v) {
            b.swap(i, j);
        }
    }
    let mut fresh = [v, path, idle].concat();
    if let Some(p) = par {
        fresh.push(p);
    } else {
        fresh.extend_from_slice(u);
    }
    let trace = b.end_fresh_word(&fresh);
    b.play(&trace, false);
    copy(b, v, out);
    b.play(&trace, true);
}

// Write p mod u, with u=2^k*v, v odd. Reduce the top 256-k
// bits modulo v. Append the remaining bits verbatim. The parity
// change identifies exactly the rows that subtracted v.
pub(super) fn modulus(b: &mut B, u: &[Q], r: &[Q], pool: &[Q], dirty: &[Q]) {
    use crate::point_add::lehmer_inv::v2_probe_pool;
    let n = u.len();
    let (amt, w) = pool.split_at(n.ilog2() as usize + 1);
    let (carry, sub, enabled, c, t, work) = (w[0], w[1], w[2], w[3], w[4], &w[5..]);
    b.begin();
    v2_probe_pool(b, u, amt, n - 1, None, c, work, dirty);
    barrel_rot(b, u, amt, true);
    let normalize = b.end();
    b.play(&normalize, false);
    let mut word = [r, &[carry]].concat();
    for i in (0..256).rev() {
        word.rotate_right(1);
        if p().bit(i) {
            b.x(word[0]);
        }
        let gate = if i >= n - 1 {
            None
        } else {
            b.x(enabled);
            ge_const_cubes_mcx(b, amt, i + 1, enabled, &[], dirty);
            Some(enabled)
        };
        ge_probe_pool(b, &word, u, sub, gate, c, work, dirty);
        csub_fast(b, sub, &word, u, 1, c, t, work, dirty);
        if p().bit(i) {
            b.x(word[0]);
        }
        if let Some(e) = gate {
            b.ccx(e, word[0], sub);
            ge_const_cubes_mcx(b, amt, i + 1, e, &[], dirty);
            b.x(e);
        } else {
            b.cx(word[0], sub);
        }
        if p().bit(i) {
            b.x(word[0]);
        }
    }
    for (i, &q) in r.iter().enumerate() {
        let j = word.iter().position(|&w| w == q).unwrap();
        if i != j {
            b.swap(word[i], word[j]);
            word.swap(i, j);
        }
    }
    b.play(&normalize, true);
}

#[test]
fn continuant_tick_limit() {
    // Each quotient costing 2k+1 ticks is at least 2^k. Retain
    // componentwise minimal pairs. Both coordinates are monotone
    // in each previous coordinate and the next quotient.
    let mut dp = vec![vec![(0u128, 1u128)]];
    for t in 1..=(5 * 39 + 2) / 2 {
        let mut row = Vec::new();
        for k in 0..=(t - 1) / 2 {
            for &(u, v) in &dp[t - 1 - 2 * k] {
                row.push((v, u + (v << k)));
            }
        }
        row.sort_unstable();
        let mut best = u128::MAX;
        row.retain(|&(_, v)| {
            let keep = v < best;
            best = best.min(v);
            keep
        });
        dp.push(row);
    }
    for (h, limit) in [(36, 87), (37, 90), (38, 92), (39, 95)] {
        for row in &dp[limit + 1..] {
            assert!(row.iter().all(|&(_, v)| v >= 1u128 << h));
        }
    }
}
