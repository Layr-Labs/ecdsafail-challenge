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
    if h >= 47 {
        return compact(b, x, md, out, pool, dirty);
    }
    // In a split traversal the caller will clear the other trace
    // words by measurement, then replay the entire trace for phase.
    let bank;
    let pool = if h >= 40 {
        bank = [out, pool].concat();
        &bank[..]
    } else {
        pool
    };
    // Exact upper bounds by continuant dominance (see the test below).
    let ticks = match h {
        36 => 87,
        37 => 90,
        38 => 92,
        39 => 95,
        40 => 97,
        41 => 99,
        42 => 102,
        43 => 104,
        44 => 107,
        45 => 109,
        46 => 112,
        _ => (5 * h + 2) / 2,
    };
    let unary = h >= 37;
    // Set the least sampled bit to one, so B is odd and the
    // numerator approximation error is at most 1/A plus C/2^256.
    // Use A=2^(2h) on all narrow staged caps here. The stopping remainder is strictly
    // below 2^h and v<2^h. Even after multiplying the error by v,
    // (remainder + v + v*A*C/2^256)/A < 2^(1-h). The first shift
    // cannot reach A since the active B has an odd factor >1.
    // All later shifts are bounded by the preceding remainder.
    let taper = narrow_staged();
    let small = (taper || h >= 38) && md.is_none();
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
    let span = |len: usize, coeff: bool| {
        if !taper { return usize::MAX; }
        if coeff { return coefficient_span(h, len - 1); }
        remainder_span(if md.is_some() { h } else { m }, cutoff, ticks, len - 1)
    };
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
                let n = span(len, coeff);
                action(b, &u[..n.min(u.len())], &v[..n.min(v.len())], coeff, work);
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
        let n = span(len, false);
        let (a, r) = (&a[..n.min(a.len())], &r[..n.min(r.len())]);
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
        ge_probe_pool(b, &a[1..], r, up, Some(down), swap, pad, dirty);
        b.cx(up, down);
        ge_probe_pool(b, a, r, bit, Some(down), swap, pad, dirty);
        at_end(b, p);
        action(b, a, r, false, pad);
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
    if h >= 40 {
        let trace = b.end();
        b.play(&trace, false);
        for (&q, &dst) in v.iter().zip(out) {
            b.swap(q, dst);
        }
        return;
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

// Use A=2^(2h)-1, B=floor(2^(2h)*x/2^256). The two roundings
// have opposite signs, so |A*x/2^256-B| < 1. Both words fit in
// 2h bits, even if B=A. The last active divisor is >=2^h,
// hence v<=A/2^h and R+v<=2^(h+1)-2 at exit.
fn compact(b: &mut B, x: &[Q], md: Option<&[Q]>, out: &[Q], pool: &[Q], dirty: &[Q]) {
    let h = out.len();
    let bank = [out, pool].concat();
    // Q725/724 have a bounded schedule. Unlike h=47 this does
    // NOT cover all possible continuants. See trace_sampling_audit
    // and the explicit overrun witnesses below.
    assert!((47..=49).contains(&h));
    let tight = h >= 48;
    let ticks = 255 - 3 * h + usize::from(tight);
    let (marked, w) = bank.split_at(ticks + 2);
    let (data, w) = w.split_at(if md.is_none() { 2 * h } else { 0 });
    let (phase, up, down) = (w[0], w[1], w[2]);
    let bit = if tight { up } else { w[3] };
    let a = md.unwrap_or(data);
    let r = if md.is_some() { x } else { &x[256 - 2 * h..] };
    let cutoff = if md.is_some() { 0 } else { h };
    // Use the full continuant bounds even on the two truncated
    // schedules. A pending quotient can outlast the allocated history.
    let taper = narrow_staged();
    let span = |len: usize, coeff: bool| {
        if !taper { return if coeff { h } else { a.len() }; }
        if coeff { return coefficient_span(h, len - 1); }
        let limit = [114, 116, 119][h - 47];
        remainder_span(a.len(), cutoff, limit, len - 1).min(a.len())
    };
    let push = |b: &mut B, p: &[Q]| {
        shift(b, down, p, false);
        b.cx(bit, p[0]);
        b.cx(down, p[0]);
        b.cx(phase, p[0]);
        shift(b, phase, p, false);
        b.cx(phase, p[0]);
        b.ccx(down, p[0], phase);
        b.cx(down, phase);
        // The new stack already knows whether the shift has ended.
        b.ccx(down, *p.last().unwrap(), phase);
    };
    let action = |b: &mut B, a: &[Q], r: &[Q], coeff: bool| {
        if coeff {
            ttk_add(b, r, a, Some(bit), None);
        } else {
            b.begin();
            ttk_add(b, r, a, Some(bit), None);
            let add = b.end();
            b.play(&add, true);
        }
        shift(b, up, r, false);
        shift(b, phase, r, true);
        b.cx(phase, down);
        cswap_regs(b, down, a, r);
        b.cx(phase, down);
    };
    let read = |b: &mut B, p: &[Q]| {
        // up initially holds stop. The updated phase selects a
        // continuing down step, the exposed marker a final one.
        b.x(up);
        b.ccx(up, *p.last().unwrap(), down);
        b.cx(phase, down);
        b.cx(down, up);
        b.cx(down, bit);
        b.x(p[1]);
        mcx_dirty(b, &[down, p[0], p[1]], bit, dirty);
        b.x(p[1]);
    };
    // During playback the digit moves directly from the stack
    // to its gamma slot. This frees bit as a grouped suffix flag.
    let pop = |b: &mut B, a: &[Q], r: &[Q], coeff: bool| {
        for len in (1..=ticks).rev() {
            let p = &marked[..=len];
            let last = p[len];
            let end = ((len + 7) & !7).min(ticks);
            let high = &marked[end + 1..];
            // Before tick t, both positive coefficients are bounded
            // by 2^(t-1). In early groups the high wire stays clear
            // and can cache the suffix. The full gcd pop is purely
            // symbolic and leaves both completed operands untouched.
            let short = tight && coeff && end + 1 < h;
            let grouped = !tight || short || (!coeff && md.is_some());
            let cache = if tight { a[h - 1] } else { bit };
            let n = span(len, coeff);
            let (a, r) = if short && !taper {
                (&a[..h - 1], &r[..h - 1])
            } else {
                (&a[..n], &r[..n])
            };
            let local = if grouped {
                [&marked[len + 1..=end], &[cache]].concat()
            } else {
                marked[len + 1..].to_vec()
            };
            if grouped && len == end {
                mcx_dirty(b, high, cache, dirty);
            }
            mcx_dirty(b, &local, up, dirty);
            b.x(up);
            b.ccx(up, last, down);
            b.cx(phase, down);
            b.cx(down, up);
            if coeff || md.is_none() {
                b.cx(phase, down);
                cswap_regs(b, down, a, r);
                b.cx(phase, down);
                shift(b, phase, r, false);
                shift(b, up, r, true);
            }
            b.cx(down, up);
            if !tight {
                b.x(up);
                mcx_dirty(b, &local, up, dirty);
            }

            b.ccx(down, last, phase);
            b.cx(down, phase);
            b.ccx(down, p[0], phase);
            b.cx(phase, p[0]);
            shift(b, phase, p, true);
            b.cx(phase, p[0]);
            b.cx(down, p[0]);
            shift(b, down, p, true);
            // With only three controls retain active in up. The
            // digit is active AND last. Once down is cleared we
            // can use its wire for that product.
            let clear_down = |b: &mut B| {
                b.cx(up, down);
                b.x(phase);
                b.x(last);
                mcx_dirty(b, &[phase, last, up], down, dirty);
                b.x(last);
                b.x(phase);
            };
            if tight {
                clear_down(b);
            }
            if coeff || md.is_none() {
                let (gate, enabled) = if tight { (down, up) } else { (up, down) };
                b.ccx(enabled, last, gate);
                if coeff {
                    b.begin();
                    ttk_add(b, r, a, Some(gate), None);
                    let add = b.end();
                    b.play(&add, true);
                } else {
                    ttk_add(b, r, a, Some(gate), None);
                }
                b.ccx(enabled, last, gate);
            }
            if !tight {
                mcx_dirty(b, &local, up, dirty);
                b.x(up);
                clear_down(b);
            }
            b.x(up);
            mcx_dirty(b, &local, up, dirty);
            if grouped && len % 8 == 1 {
                mcx_dirty(b, high, cache, dirty);
            }
        }
    };
    if md.is_none() {
        for &q in a {
            b.x(q);
        }
    } else {
        modulus(b, a, r, &bank, dirty);
    }
    b.x(marked[0]);
    for len in 1..=ticks {
        let n = span(len, false);
        let (a, r) = (&a[..n], &r[..n]);
        let p = &marked[..=len];
        let stop = marked[len + 1];
        let pad = &marked[len + 2..];
        nz_probe_pool(b, &r[cutoff..], down, None, pad, dirty);
        b.x(stop);
        b.cx(down, stop);
        if tight {
            // The empty incoming position supplies both comparators'
            // carry. Fold up into down before reusing it as the digit.
            let empty = p[len];
            ge_probe_pool(b, &a[1..], r, up, Some(down), empty, pad, dirty);
            b.cx(up, down);
            b.cx(down, up);
            b.cx(stop, up);
            b.x(up);
            ge_probe_pool(b, a, r, bit, Some(down), empty, pad, dirty);
            push(b, p);
            b.begin();
            ttk_add(b, r, a, Some(bit), None);
            let add = b.end();
            b.play(&add, true);
            b.cx(down, bit);
            b.x(p[1]);
            mcx_dirty(b, &[down, p[0], p[1]], bit, dirty);
            b.x(p[1]);
            b.x(up);
            b.cx(stop, up);
            b.cx(down, up);
            shift(b, up, r, false);
            shift(b, phase, r, true);
            b.cx(phase, down);
            cswap_regs(b, down, a, r);
            b.cx(phase, down);
            b.cx(down, up);
            b.ccx(up, empty, down);
            b.cx(phase, down);
            b.x(up);
            b.cx(stop, up);
        } else {
            ge_probe_pool(b, &a[1..], r, up, Some(down), bit, pad, dirty);
            b.cx(up, down);
            // up is zero whenever this comparison is enabled.
            ge_probe_pool(b, a, r, bit, Some(down), up, pad, dirty);
            push(b, p);
            action(b, a, r, false);
            b.begin();
            read(b, p);
            let rec = b.end();
            b.play(&rec, true);
            b.cx(stop, up);
        }
    }
    pop(b, a, r, false);
    let (u, v) = if md.is_none() {
        for &q in a {
            b.x(q);
        }
        data.split_at(h)
    } else {
        b.x(a[0]);
        (a, r)
    };
    b.x(v[0]);
    b.begin();
    pop(b, u, v, true);
    let coeff = b.end();
    b.play(&coeff, true);
    if md.is_some() {
        // Each completed quotient takes an odd number of ticks.
        // The zero after the bottom marker separates the stack
        // from a suffix of ones, one for each unused tick.
        for i in 1..=ticks {
            let end = ((i + 7) & !7).min(ticks);
            let high = &marked[end + 1..];
            if i % 8 == 1 {
                mcx_dirty(b, high, up, dirty);
            }
            mcx_dirty(b, &[&marked[i + 1..=end], &[up]].concat(), phase, dirty);
            if i == end {
                mcx_dirty(b, high, up, dirty);
            }
        }
        if ticks % 2 != 0 {
            b.x(phase);
        }
        for &q in u {
            b.cx(phase, q);
        }
        inc_mixed(b, phase, u, &w[1..], dirty);
        cadd_fast(b, phase, u, v, h, up, down, &w[3..], dirty);
        for (&i, &j) in u.iter().zip(v) {
            b.swap(i, j);
        }
    }
    for (&i, &j) in v.iter().zip(out) {
        b.swap(i, j);
    }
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
    // The potential bound in short_ratio covers larger t. Pairs
    // already at 2^53 can never contribute a feasible descendant.
    for t in 1..=(5 * 53 + 2) / 2 {
        let mut row = Vec::new();
        for k in 0..=(t - 1) / 2 {
            for &(u, v) in &dp[t - 1 - 2 * k] {
                let next = u + (v << k);
                if next < 1 << 53 {
                    row.push((v, next));
                }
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
    for (h, limit) in [
        (36, 87),
        (37, 90),
        (38, 92),
        (39, 95),
        (40, 97),
        (41, 99),
        (42, 102),
        (43, 104),
        (44, 107),
        (45, 109),
        (46, 112),
        (47, 114),
        (48, 116),
        (49, 119),
        (50, 121),
        (51, 124),
        (52, 126),
        (53, 129),
    ] {
        assert!(dp[limit].iter().any(|&(_, v)| v < 1u128 << h));
        for row in &dp[limit + 1..] {
            assert!(row.iter().all(|&(_, v)| v >= 1u128 << h));
        }
    }
}

#[cfg(test)]
fn classical_trace(mut a: u128, mut r: u128, cutoff: u128) -> (u128, usize) {
    let (mut s, mut v, mut ticks) = (0, 1, 0);
    while r >= cutoff {
        let q = a / r;
        ticks += 2 * q.ilog2() as usize + 1;
        (a, r) = (r, a % r);
        (s, v) = (v, s + q * v);
    }
    (v, ticks)
}

#[test]
fn schedule_witnesses() {
    for (h, b, expected) in [
        (47, 0x3c6ca3fb261550c1f63b8082, 114),
        (48, 0xf1b28fec985544301da15aa6, 116),
        (49, 0x3c6ca3fb2615510c076856abd, 118),
        (50, 0xe6204ddfab6c982c02391f121, 121),
        (51, 0x3988df26f44ad3e12cfe465320, 123),
        (52, 0xe6238502484b9f40c86450c788, 126),
        (53, 0x3988e1409212d97d017434a2f88, 128),
    ] {
        let (v, t) = classical_trace((1 << (2 * h)) - 1, b, 1 << h);
        assert_eq!(t, expected);
        assert!(v < 1 << h);
    }
}

// Each trial models ONE ratio product (one denominator, followed by
// its associated reciprocal). Count the union once even if both
// traces exceed their schedules. No second independent u is sampled.
#[test]
#[ignore = "10 million uniform field samples per width"]
fn trace_sampling_audit() {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    std::thread::scope(|scope| {
        for h in 40usize..=53 {
            scope.spawn(move || {
                let mut shake = sha3::Shake256::default();
                shake.update(b"iron-v54-sub726-quotient-tail");
                shake.update(&[h as u8]);
                let mut stream = shake.finalize_xof();
                let (mut den, mut inv, mut either, mut residue) = (0, 0, 0, 0);
                let (mut max_d, mut max_i) = (0, 0);
                let slots = match h {
                    40..=47 => [97, 99, 102, 104, 107, 109, 112, 114][h-40],
                    _ => 256 - 3*h,
                };
                let prime = p();
                let unit = 1u128 << (2*h);
                for _ in 0..10_000_000 {
                    let x = loop {
                        let mut bytes = [0u8; 32];
                        stream.read(&mut bytes);
                        let x = N::from_le_slice(&bytes);
                        if x < prime { break x; }
                    };
                    let b = (x >> (256usize-2*h)).to::<u128>() | u128::from(h < 47);
                    let (v, d) = classical_trace(unit - u128::from(h >= 47), b, 1 << h);
                    assert!(v > 0 && v < 1 << h);
                    let y = x*N::from(v) % prime;
                    residue += usize::from(y.min(prime-y) >= N::from(1) << (257-h));
                    let (_, i) = classical_trace(v, (prime % N::from(v)).to::<u128>(), 1);
                    den += usize::from(d > slots);
                    inv += usize::from(i > slots);
                    either += usize::from(d > slots || i > slots);
                    max_d = max_d.max(d);
                    max_i = max_i.max(i);
                }
                eprintln!("width={} h={h} slots={slots} samples=10000000 den={den} inv={inv} either={either} residue={residue} max_d={max_d} max_i={max_i}", 773-h);
                assert_eq!(residue, 0);
                if h <= 47 { assert_eq!(either, 0); }
            });
        }
    });
}
