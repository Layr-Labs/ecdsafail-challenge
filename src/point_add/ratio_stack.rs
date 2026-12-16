//! Two encodings of the same Euclidean quotient list. A quotient
//! 1 b[k-1] ... b[0] takes k up ticks and k+1 down ticks. During
//! division push nothing on up, 0 on the first down and (1,b) on
//! subsequent downs. Unused positions equal the current shift depth.
//! Popping while undoing the remainder moves writes the ordinary
//! gamma code 0^k 1 b[k-1] ... b[0] into the vacated positions.
//! Reverse the pop circuit to apply the same moves to coefficients.
use super::*;
use crate::point_add::lehmer_inv::{ge_const_cubes_mcx, ratio_trial};

// R_j(i) = j - i modulo the register length. R_j after R_0
// rotates by j. Share the first reflection between the two
// disjoint moves, including on a one-bit register.
fn reflect(b: &mut B, gate: Q, word: &[Q], j: usize) {
    for i in 0..word.len() {
        let k = (word.len() + j - i) % word.len();
        if i < k { b.cswap(gate, word[i], word[k]); }
    }
}

fn move_divisor(b: &mut B, r: &[Q], left: Q, right: Q) {
    b.cx(right, left);
    reflect(b, left, r, 0);
    b.cx(right, left);
    reflect(b, left, r, 1);
    reflect(b, right, r, r.len() - 1);
}

// A first descent pushes one zero. A continuing descent
// pushes both a one and its payload bit, nearest marker last.
// The two rotations share R_0 since phase implies down.
fn push_digits(b: &mut B, p: &[Q], down: Q, phase: Q, bit: Q) {
    reflect(b, down, p, 0);
    b.cx(phase, down);
    reflect(b, down, p, 1);
    b.cx(phase, down);
    reflect(b, phase, p, 2);
    b.cx(down, p[0]);
    b.cx(bit, p[0]);
    b.ccx(phase, bit, p[0]);
    b.ccx(phase, bit, p[1]);
}

// Leave the payload at the far end of the register instead of
// erasing it. A leading zero becomes the implicit leading one.
fn pop_digits(b: &mut B, p: &[Q], down: Q, phase: Q) {
    b.ccx(down, *p.last().unwrap(), phase);
    b.cx(down, phase);
    b.ccx(down, p[0], phase);
    b.cx(down, p[0]);
    reflect(b, phase, p, 2);
    b.cx(phase, down);
    reflect(b, down, p, 1);
    b.cx(phase, down);
    reflect(b, down, p, 0);
}

// Exact maximum tick cost for a positive quotient list whose
// continuant is < 2^h. See continuant_tick_limit. Only slots()
// below is sampled. Neither table bounds the payload stack depth.
fn continuant_limit(h: usize) -> usize {
    [
        58, 61, 63, 66, 68, 70, 73, 75, 78, 80, 83, 85, 87,
        90, 92, 95, 97, 99, 102, 104, 107, 109, 112, 114, 116, 119,
        121, 124, 126, 129, 131, 133, 136, 138, 141, 143, 145, 148, 150, 153,
    ][h - 24]
}

// Sampled schedules, not worst-case bounds. The taper on the
// ordinary stack also budgets half a bit per tick with headroom.
// See trace_sampling_audit for the joint event (time or width).
fn slots(h: usize) -> usize {
    [
        56, 58, 60, 62, 65, 67, 69, 71, 73, 76, 78, 80, 82,
        84, 86, 89, 91, 93, 95, 97, 99, 102, 104, 106, 108, 109,
        112, 114, 117, 119, 121, 123, 125, 128, 130, 132, 134, 136, 138, 141,
    ][h - 24]
}

fn walk_span(h: usize, gcd: bool, limit: usize, i: usize, coeff: bool) -> usize {
    // Below 40 the live reciprocal fits even for an unusually
    // long initial division. Keep those operand spans exact.
    let bounded = ((24..=48).contains(&h) || h >= 50) && (!gcd || h >= 40);
    let head = if h >= 50 { 30 } else if h == 45 { 25 } else { 27 };
    if coeff {
        let full = coefficient_span(h, i);
        return if bounded && gcd { full.min((i + head) / 2) } else { full };
    }
    let (bits, cutoff) = if gcd { (h, 0) } else { (2 * h, h) };
    let full = remainder_span(bits, cutoff, limit, i);
    if !bounded { return full; }
    let budget = (2 * bits + head - i) / 2;
    // Keep the full dividend through the first possible long
    // ascent, then allow at most one bit of shrink per descent.
    full.min(if gcd { budget } else { budget.max(3 * h + 1 - i) })
}

// Place a growing vector on a new set of wires. All wires outside
// its current support are clean. Resolve overlaps as a permutation.
fn relocate(b: &mut B, src: &mut Vec<Q>, dst: &[Q]) {
    for i in 0..src.len() {
        if dst[i] == src[i] { continue; }
        b.swap(src[i], dst[i]);
        if let Some(j) = src.iter().position(|&q| q == dst[i]) {
            src[j] = src[i];
        }
        src[i] = dst[i];
    }
    src.extend_from_slice(&dst[src.len()..]);
}

pub(super) fn euclid(b: &mut B, x: &[Q], md: Option<&[Q]>, out: &[Q], pool: &[Q], dirty: &[Q]) {
    walk(b, x, md, out, pool, dirty, out.len() >= 40);
}

pub(super) fn walk(
    b: &mut B, x: &[Q], md: Option<&[Q]>, out: &[Q], pool: &[Q], dirty: &[Q], split: bool,
) {
    let h = out.len();
    if h >= 47 || (split && left_staged() && h >= 45) {
        assert!(split);
        return compact(b, x, md, out, pool, dirty);
    }
    // In a split traversal the caller will clear the other trace
    // words by measurement, then replay the entire trace for phase.
    let bank;
    let pool = if split {
        bank = [out, pool].concat();
        &bank[..]
    } else {
        pool
    };
    // Exact upper bounds by continuant dominance (see the test below).
    let limit = if (36..=46).contains(&h) || (narrow_staged() && (24..=35).contains(&h)) {
        continuant_limit(h)
    } else {
        (5 * h + 2) / 2
    };
    let ticks = if narrow_staged() && split && h >= 24 { slots(h) } else { limit };
    let unary = h >= 37 || narrow_staged();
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
    let tight = h == 39 && md.is_none() && !split;
    // One marker, one idle sentinel, 2h+2 private data wires on
    // denominator calls, seven controls and a parity bit on gcds.
    if taper {
        let data = if md.is_none() { 2 * h + 2 } else { 0 };
        let controls = 7 + usize::from(md.is_some()) - usize::from(tight);
        assert!(pool.len() >= ticks + 2 + data + controls);
    }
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
        if !split {
            if coeff { return coefficient_span(h, len - 1); }
            return remainder_span(if md.is_some() { h } else { m }, cutoff, limit, len - 1);
        }
        walk_span(h, md.is_some(), limit, len - 1, coeff)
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
    let action = |b: &mut B, a: &[Q], r: &[Q], coeff: bool, pad: &[Q], fused: bool| {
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
        } else if !fused {
            csub_fast(b, bit, a, r, a.len(), zero, tail, pad, dirty);
        }
        if unary {
            b.x(stop);
            b.cx(up, stop);
            b.cx(down, stop);
        }
        if taper {
            b.cx(swap, down);
            move_divisor(b, r, up, down);
            b.cx(swap, down);
        } else {
            shift(b, up, r, false);
            b.cx(swap, down);
            shift(b, down, r, true);
            b.cx(swap, down);
        }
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
        if taper {
            push_digits(b, p, down, phase, bit);
        } else {
            shift(b, down, p, false);
            b.cx(bit, p[0]);
            b.cx(down, p[0]);
            b.cx(phase, p[0]);
            shift(b, phase, p, false);
            b.cx(phase, p[0]);
        }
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
        if taper && split {
            crate::point_add::lehmer_inv::trial_mcx(b, &[down, p[0], p[1]], bit, &[c], dirty);
        } else {
            mcx_dirty(b, &[down, p[0], p[1]], bit, dirty);
        }
        b.x(p[1]);
    };
    let transcode = |b: &mut B, coeff: bool, u: &[Q], v: &[Q], par: Option<Q>| {
        // In the narrowest denominator, borrow a high data wire
        // only after the remainders have been restored.
        let grouped = unary && (!tight || coeff);
        let c = if tight && coeff { data[2 * h] } else { c };
        // Keep a chain of suffixes at block boundaries. A block
        // depends only on gamma bits already finalized by the pop.
        // The controls can be erased together after the last pop.
        let cached = taper && grouped && work.len() >= 5;
        let count = if cached { (work.len() / 2).min(ticks / 3) } else { 0 };
        let group = if cached { ticks.div_ceil(count + 1) } else { 8 };
        let cache = [&[c][..], &work[..count]].concat();
        let mut undo = Vec::new();
        for len in (1..=ticks).rev() {
            let p = &path[..=len];
            let last = p[len];
            let end = (len.div_ceil(group) * group).min(ticks);
            let ncache = (ticks.div_ceil(group) - len.div_ceil(group)) * usize::from(cached);
            let c = cache[ncache];
            let high = &marked[end + 1..];
            let local = [&marked[len + 1..end + 1], &[c]].concat();
            let work = &work[ncache..];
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
                if cached {
                    let controls = if ncache == 0 {
                        high.to_vec()
                    } else {
                        let next = (end + group).min(ticks);
                        [&marked[end + 1..=next], &[cache[ncache - 1]]].concat()
                    };
                    b.begin();
                    suffix(b, &controls, c, &[up, down, bit, swap], dirty);
                    let rec = b.end();
                    b.play(&rec, false);
                    undo.push(rec);
                } else {
                    suffix(b, high, c, &scratch, dirty);
                }
            }
            toggle_idle(b);
            if taper && split {
                // Read just the two movement flags. After undoing
                // the moves, pop the digit directly to its gamma
                // slot. It controls the inverse sum from there.
                b.x(stop);
                b.ccx(stop, last, swap);
                b.cx(phase, down);
                b.cx(swap, down);
                b.cx(stop, up);
                b.cx(down, up);
                if let Some(q) = par { b.cx(swap, q); }
                let n = span(len, coeff);
                let a = &u[..n.min(u.len())];
                let r = &v[..n.min(v.len())];
                if coeff || md.is_none() {
                    cswap_regs(b, swap, &a[..r.len()], r);
                    move_divisor(b, r, phase, up);
                }
                b.ccx(stop, last, swap);
                b.cx(down, up);
                b.cx(stop, up);
                pop_digits(b, p, down, phase);
                b.cx(stop, down);
                b.x(phase);
                b.x(last);
                crate::point_add::lehmer_inv::trial_mcx(b, &[phase, last, stop], down, &[up], dirty);
                b.x(last);
                b.x(phase);
                if coeff || md.is_none() {
                    b.ccx(stop, last, bit);
                    let mut pad = work.to_vec();
                    if coeff {
                        pad.extend_from_slice(&u[n..]);
                        pad.extend_from_slice(&v[n..]);
                        csub_fast(b, bit, a, r, n, up, down, &pad, dirty);
                    } else {
                        cadd_fast(b, bit, a, r, a.len(), up, down, &pad, dirty);
                    }
                    b.ccx(stop, last, bit);
                }
                b.x(stop);
            } else {
                read(b, p);
                if coeff || md.is_none() {
                    b.begin();
                    let n = span(len, coeff);
                    let extra;
                    let pad = if coeff && taper && n < h {
                        extra = [work, &u[n..], &v[n..]].concat();
                        &extra[..]
                    } else { work };
                    action(b, &u[..n.min(u.len())], &v[..n.min(v.len())], coeff, pad, false);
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
            }
            toggle_idle(b);
            if grouped && !cached && len % 8 == 1 {
                suffix(b, high, c, &scratch, dirty);
            }
        }
        for rec in undo.iter().rev() { b.play(rec, true); }
    };
    b.begin();
    if md.is_none() {
        b.x(a[m]);
        b.x(r[0]);
    } else {
        modulus(b, a, &r, pool, dirty);
    }
    b.x(path[0]);
    // On a full gcd the final operands are (1,0). Track the
    // continuants in the same pass, using the disjoint high
    // remainder bits and the part of the tape still to be written.
    // Interleave the pair so that growing by one bit appends two
    // clean wires. Parked gcds retain just the low one.
    let joint = taper && split && md.is_some() && h <= 45;
    let mut pair = vec![];
    for len in 1..=ticks {
        let n = span(len, false);
        let (p, extra) = path.split_at(len + 1);
        let bank = if joint {
            let hi = n.min(h);
            let k = span(len, true);
            let mut free = work.to_vec();
            for j in (hi..h).rev() { free.extend([a[j], r[j]]); }
            free.extend(marked[len + 2..].iter().rev());
            let (dst, pad) = free.split_at(2 * k);
            relocate(b, &mut pair, dst);
            if len == 1 { b.x(pair[1]); }
            pad.to_vec()
        } else {
            let available = if unary { &extra[extra.len().min(1)..] } else { extra };
            [work, available].concat()
        };
        let (a, r) = (&a[..n.min(a.len())], &r[..n.min(r.len())]);
        let pad = &bank[..];
        if taper && split {
            let active = &r[cutoff..];
            let scratch = [&[swap, bit, up, stop][..], pad].concat();
            b.x(down);
            for &q in active { b.x(q); }
            suffix(b, active, down, &scratch, dirty);
            for &q in active { b.x(q); }
        } else {
            nz_probe_pool(b, &r[cutoff..], down, None, pad, dirty);
        }
        b.x(stop);
        b.cx(down, stop);
        ge_probe_pool(b, &a[1..], r, up, Some(down), swap, pad, dirty);
        b.cx(up, down);
        if taper {
            ratio_trial(b, a, r, bit, Some(down), swap, pad);
        } else {
            ge_probe_pool(b, a, r, bit, Some(down), swap, pad, dirty);
        }
        if taper && split {
            push_digits(b, p, down, phase, bit);
            b.ccx(down, p[0], phase);
            b.cx(down, phase);
            b.ccx(down, p[len], swap);
            b.cx(swap, phase);
        } else {
            at_end(b, p);
        }
        action(b, a, r, false, pad, taper);
        if joint {
            let u: Vec<_> = pair.iter().step_by(2).copied().collect();
            let v: Vec<_> = pair.iter().skip(1).step_by(2).copied().collect();
            action(b, &u, &v, true, pad, false);
            b.cx(swap, w[used]);
        }
        if !taper || !split { update(b, p); }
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
    if !joint { transcode(b, false, a, &r, None); }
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
    if joint {
        let dst: Vec<_> = (0..h).flat_map(|j| [u[j], v[j]]).collect();
        assert_eq!(pair.len(), dst.len());
        relocate(b, &mut pair, &dst);
    } else {
        b.x(v[0]);
        b.begin();
        transcode(b, true, u, v, par);
        let replay = b.end();
        b.play(&replay, true);
    }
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
    if split {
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

fn suffix(b: &mut B, high: &[Q], out: Q, scratch: &[Q], dirty: &[Q]) {
    if !narrow_staged() {
        mcx_dirty(b, high, out, dirty);
    } else if high.len() <= scratch.len() + 2 {
        crate::point_add::lehmer_inv::trial_mcx(b, high, out, scratch, dirty);
    } else {
        crate::point_add::mask::with_conjunction_one_clean(b, high, scratch[0], |b, ctrl| {
            crate::point_add::lehmer_inv::trial_mcx(b, ctrl, out, &scratch[1..], dirty);
        });
    }
}

// Use A=2^(2h)-1, B=floor(2^(2h)*x/2^256). The two roundings
// have opposite signs, so |A*x/2^256-B| < 1. Both words fit in
// 2h bits, even if B=A. The last active divisor is >=2^h,
// hence v<=A/2^h and R+v<=2^(h+1)-2 at exit.
fn compact(b: &mut B, x: &[Q], md: Option<&[Q]>, out: &[Q], pool: &[Q], dirty: &[Q]) {
    let h = out.len();
    let bank = [out, pool].concat();
    // Each new width fits a marker, an idle sentinel and four
    // controls in addition to the two data words and the tape.
    // The older h=49 path reconstructs parity from the final suffix.
    assert!((47..=49).contains(&h) || (left_staged() && h >= 45));
    let tight = h >= 48 && (!narrow_staged() || h == 49);
    let ticks = if narrow_staged() { slots(h) } else { 255 - 3 * h + usize::from(tight) };
    let data = if md.is_none() { 2 * h } else { 0 };
    assert!(bank.len() >= ticks + 2 + data + 4 - usize::from(tight));
    let (marked, w) = bank.split_at(ticks + 2);
    let (data, w) = w.split_at(if md.is_none() { 2 * h } else { 0 });
    let (phase, up, down) = (w[0], w[1], w[2]);
    let bit = if tight { up } else { w[3] };
    let a = md.unwrap_or(data);
    let r = if md.is_some() { x } else { &x[256 - 2 * h..] };
    let cutoff = if md.is_some() { 0 } else { h };
    // Base the deterministic bound on the full continuant limit
    // before applying the independently audited operand caps.
    let taper = narrow_staged();
    let span = |len: usize, coeff: bool| {
        if !taper { return if coeff { h } else { a.len() }; }
        let limit = continuant_limit(h);
        walk_span(h, md.is_some(), limit, len - 1, coeff).min(a.len())
    };
    let push = |b: &mut B, p: &[Q]| {
        if taper {
            push_digits(b, p, down, phase, bit);
        } else {
            shift(b, down, p, false);
            b.cx(bit, p[0]);
            b.cx(down, p[0]);
            b.cx(phase, p[0]);
            shift(b, phase, p, false);
            b.cx(phase, p[0]);
        }
        b.ccx(down, p[0], phase);
        b.cx(down, phase);
        // The new stack already knows whether the shift has ended.
        b.ccx(down, *p.last().unwrap(), phase);
    };
    let action = |b: &mut B, a: &[Q], r: &[Q], coeff: bool| {
        if coeff {
            ttk_add(b, r, a, Some(bit), None);
        } else if !taper {
            b.begin();
            ttk_add(b, r, a, Some(bit), None);
            let add = b.end();
            b.play(&add, true);
        }
        if taper {
            move_divisor(b, r, up, phase);
        } else {
            shift(b, up, r, false);
            shift(b, phase, r, true);
        }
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
    let fast = taper && !tight;
    let par = fast && md.is_some() && w.len() >= 5;
    let spare = if fast { &w[4 + usize::from(par)..] } else { &[] };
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
            let scratch = [&[down][..], spare].concat();
            if grouped && len == end {
                suffix(b, high, cache, &scratch, dirty);
            }
            suffix(b, &local, up, &scratch, dirty);
            b.x(up);
            b.ccx(up, last, down);
            b.cx(phase, down);
            b.cx(down, up);
            if coeff || md.is_none() {
                b.cx(phase, down);
                cswap_regs(b, down, a, r);
                b.cx(phase, down);
                if taper {
                    move_divisor(b, r, phase, up);
                } else {
                    shift(b, phase, r, false);
                    shift(b, up, r, true);
                }
            }
            b.cx(down, up);
            if !tight && !fast {
                b.x(up);
                mcx_dirty(b, &local, up, dirty);
            }

            if taper {
                pop_digits(b, p, down, phase);
            } else {
                b.ccx(down, last, phase);
                b.cx(down, phase);
                b.ccx(down, p[0], phase);
                b.cx(phase, p[0]);
                shift(b, phase, p, true);
                b.cx(phase, p[0]);
                b.cx(down, p[0]);
                shift(b, down, p, true);
            }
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
            if tight || fast {
                clear_down(b);
            }
            if coeff || md.is_none() {
                let (gate, enabled) = if tight || fast { (down, up) } else { (up, down) };
                b.ccx(enabled, last, gate);
                if fast && !spare.is_empty() {
                    let (carry, work) = (spare[0], &spare[1..]);
                    if coeff {
                        csub_fast(b, gate, a, r, n, carry, carry, work, dirty);
                    } else {
                        cadd_fast(b, gate, a, r, n, carry, carry, work, dirty);
                    }
                } else if coeff {
                    b.begin();
                    ttk_add(b, r, a, Some(gate), None);
                    let add = b.end();
                    b.play(&add, true);
                } else {
                    ttk_add(b, r, a, Some(gate), None);
                }
                b.ccx(enabled, last, gate);
            }
            if !tight && !fast {
                mcx_dirty(b, &local, up, dirty);
                b.x(up);
                clear_down(b);
            }
            b.x(up);
            suffix(b, &local, up, &scratch, dirty);
            if grouped && len % 8 == 1 {
                suffix(b, high, cache, &scratch, dirty);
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
        let bank = [&marked[len + 2..], spare].concat();
        let pad = &bank[..];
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
            if taper {
                ratio_trial(b, a, r, bit, Some(down), empty, pad);
            } else {
                ge_probe_pool(b, a, r, bit, Some(down), empty, pad, dirty);
            }
            push(b, p);
            if !taper {
                b.begin();
                ttk_add(b, r, a, Some(bit), None);
                let add = b.end();
                b.play(&add, true);
            }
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
            if taper {
                ratio_trial(b, a, r, bit, Some(down), p[len], pad);
            } else {
                ge_probe_pool(b, a, r, bit, Some(down), up, pad, dirty);
            }
            push(b, p);
            action(b, a, r, false);
            if par {
                b.cx(phase, w[4]);
                b.cx(down, w[4]);
            }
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
        if par {
            b.swap(w[4], phase);
        } else {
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
    // The high prefix of p consists entirely of ones. Keep its
    // residue R even and signed in [-u,u). With u odd, one more
    // prefix bit gives R' = 2R + 1 - u + 2u*[R < 0]. Thus
    // bit 1 of R' is u[1] XOR the old sign. Erase that sign as
    // soon as its row finishes, without a quotient tape.
    let low = if narrow_staged() { (n - 1).max(33) } else { 256 };
    if low < 256 {
        for _ in low..256 {
            b.swap(word[n], sub);
            word.rotate_right(1);
            b.x(word[0]);
            b.x(sub);
            for &q in &word { b.cx(sub, q); }
            add_unsigned(b, &word, u, false, c, t, work, dirty);
            for &q in &word { b.cx(sub, q); }
            b.x(sub);
            b.cx(u[1], sub);
            b.cx(word[1], sub);
        }
        // Restore the ordinary representative. Its low bit is
        // one exactly on the rows that needed the correction.
        b.swap(word[n], sub);
        cadd_fast(b, sub, &word[..n], u, n, c, t, work, dirty);
        b.cx(word[0], sub);
    }
    for i in (0..low).rev() {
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
        if narrow_staged() {
            ratio_trial(b, &word, u, sub, gate, c, work);
        } else {
            ge_probe_pool(b, &word, u, sub, gate, c, work, dirty);
            csub_fast(b, sub, &word, u, 1, c, t, work, dirty);
        }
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
    // Every digit costs at most 125 ticks (q < 2^63). Exhaust
    // until 125 consecutive empty rows rule out any next digit.
    // Shifts are at most 62 on operands below 2^63.
    for t in 1usize.. {
        let mut row = Vec::new();
        for k in 0..=62.min((t - 1) / 2) {
            for &(u, v) in &dp[t - 1 - 2 * k] {
                let next = u + (v << k);
                if next < 1 << 63 {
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
        if t >= 125 && dp[t-124..].iter().all(Vec::is_empty) { break; }
    }
    for (h, limit) in [
        (24, 58), (25, 61), (26, 63), (27, 66), (28, 68),
        (29, 70), (30, 73), (31, 75), (32, 78), (33, 80), (34, 83), (35, 85),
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
        (54, 131), (55, 133), (56, 136), (57, 138), (58, 141),
        (59, 143), (60, 145), (61, 148), (62, 150), (63, 153),
    ] {
        assert_eq!(limit, continuant_limit(h));
        let witness = dp[limit].iter().map(|&(_, v)| v).min().unwrap();
        assert!(witness < 1u128 << h);
        eprintln!("CONTINUANT h={h} ticks={limit} min={witness} exhausted={}", dp.len()-1);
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

// Follow each elementary tick at full precision. Check both sides
// of a move, since a shifted word or the just-written sum can be
// wider than either input. Idle moves have no arithmetic effect.
#[cfg(test)]
fn sampled_walk(mut a: u128, mut r: u128, h: usize, gcd: bool) -> (u128, usize, bool) {
    let limit = continuant_limit(h);
    let cutoff = if gcd { 1 } else { 1 << h };
    let (mut s, mut v, mut i, mut depth, mut wide) = (0u128, 1u128, 0usize, 0usize, false);
    while r >= cutoff {
        let (old_r, old_c) = (a | r, s | v);
        if a >= 2 * r {
            r *= 2;
            v *= 2;
            depth += 1;
        } else {
            if a >= r {
                a -= r;
                s += v;
            }
            if depth == 0 {
                (a, r) = (r, a);
                (s, v) = (v, s);
            } else {
                r /= 2;
                v /= 2;
                depth -= 1;
            }
        }
        if i < slots(h) {
            let ra = walk_span(h, gcd, limit, i, false).min(2 * h);
            let co = walk_span(h, gcd, limit, i, true);
            wide |= (old_r | a | r) >> ra != 0 || (old_c | s | v) >> co != 0;
        }
        i += 1;
    }
    (v, i, wide)
}

// Each trial models ONE ratio product (one denominator, followed by
// its associated reciprocal). Count the union once even if both
// traces exceed their schedules. No second independent u is sampled.
#[test]
#[ignore = "10 million uniform field samples per width"]
fn trace_sampling_audit() {
    sample_widths(24..=49);
}

#[test]
#[ignore = "10 million uniform field samples per width"]
fn left_sampling_audit() {
    sample_widths(50..=63);
}

#[cfg(test)]
fn sample_widths(widths: std::ops::RangeInclusive<usize>) {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    std::thread::scope(|scope| {
        for h in widths {
            scope.spawn(move || {
                let mut shake = sha3::Shake256::default();
                shake.update(b"iron-v54-sub726-quotient-tail");
                shake.update(&[h as u8]);
                let mut stream = shake.finalize_xof();
                let (mut den, mut inv, mut either, mut residue) = (0, 0, 0, 0);
                let (mut dw, mut iw) = (0, 0);
                let (mut max_d, mut max_i) = (0, 0);
                let slots = slots(h);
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
                    let (v, d, wd) = sampled_walk(unit - u128::from(h >= 47), b, h, false);
                    assert!(v > 0 && v < 1 << h);
                    let y = x*N::from(v) % prime;
                    residue += usize::from(y.min(prime-y) >= N::from(1) << (257-h));
                    let (u, i, wi) = sampled_walk(v, (prime % N::from(v)).to::<u128>(), h, true);
                    assert_eq!(u, v);
                    dw += usize::from(wd);
                    iw += usize::from(wi);
                    den += usize::from(d > slots);
                    inv += usize::from(i > slots);
                    either += usize::from(d > slots || i > slots || wd || wi);
                    max_d = max_d.max(d);
                    max_i = max_i.max(i);
                }
                eprintln!("width={} h={h} slots={slots} samples=10000000 den={den} inv={inv} dw={dw} iw={iw} either={either} residue={residue} max_d={max_d} max_i={max_i}", 773-h);
                assert_eq!(residue, 0);
                if h <= 48 { assert!(either <= 83); }
                if h >= 50 { assert!(either <= 415); }
            });
        }
    });
}

#[test]
fn trial_digits_exhaustive() {
    use crate::point_add::tests_frogdrop::run;
    // All seven-bit divisors, both dividend widths and every
    // enabled a < 2r. Disabled rows also include arbitrary high bits.
    for extra in [0, 1] {
        for bank in [0, 3, 7] {
            let mut b = B::new();
            let a = b.alloc_n(7 + extra);
            let r = b.alloc_n(7);
            let (digit, gate, carry) = (b.alloc(), b.alloc(), b.alloc());
            let pool = b.alloc_n(bank);
            ratio_trial(&mut b, &a, &r, digit, Some(gate), carry, &pool);
            b.flush_dependency();
            for y in 1..128 {
                for base in (0..1 << a.len()).step_by(64) {
                    for active in [false, true] {
                        let mut init = vec![0; b.width() as usize];
                        let mut want = init.clone();
                        for lane in 0..64 {
                            let x: usize = base + lane;
                            let enabled = active && x < 2 * y;
                            let take = enabled && x >= y;
                            let result = if take { x - y } else { x };
                            let mut set = |q: Q, before: usize, after: usize| {
                                init[q.0 as usize] |= ((before & 1) as u64) << lane;
                                want[q.0 as usize] |= ((after & 1) as u64) << lane;
                            };
                            for (i, &q) in a.iter().enumerate() { set(q, x >> i, result >> i); }
                            for (i, &q) in r.iter().enumerate() { set(q, y >> i, y >> i); }
                            set(gate, enabled as usize, enabled as usize);
                            set(digit, 0, take as usize);
                        }
                        let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                        assert_eq!(sim.phase, 0);
                        assert_eq!(sim.q, want);
                    }
                }
            }
        }
    }
}

// At tick i the processed output stops at i-d and the unread input
// starts at i+d. Between them lie d zeroes and a stack of d payload
// bits, bottom first. A push consumes 1,b, a separator consumes and
// emits 0, and a pop emits b,1. A final wire reversal gives the
// reversed quotient order with the original ordering within each code.
//
// The depth bound is sampled, like gcd_span. Check both orientations
// of both checkpoint walks against it in check_gcd.
fn code_depth(h: usize) -> usize {
    // At h=56, P mod (2^h-1) = -977. The centered quotient
    // actually consumes 46 payload positions. Reserve up to 48
    // in both orientations. Tight closes borrow both end markers.
    if h >= 60 { return 38; }
    let ticks = continuant_limit(h);
    // The narrowest bank has 257-h wires including the two
    // operands. Deduct the digit tape, idle count and state wires.
    let closed = 257 - h - ticks - (ticks.ilog2() as usize + 1) - 7;
    48.min(closed)
}

fn reverse_local(b: &mut B, path: &[Q], bank: &[Q], depth: usize) {
    let ticks = path.len() - 2;
    // State pairs at index d are (reading at depth d, popping at d+1).
    // At most one state is live. In the upper range store the pair
    // as one wire plus a shared direction bit.
    let split = (bank.len() - depth - 6).min(depth);
    assert!(split > 0);
    let (mut incoming, mut outgoing, tmp, shift) = (bank[0], bank[1], bank[2], bank[3]);
    let mut read = bank[4..4+split].to_vec();
    let mut pop = bank[4+split..4+2*split].to_vec();
    let high = &bank[4+2*split..5+split+depth];
    b.x(read[0]);
    for i in 0..ticks {
        let top = depth.min(i).min(ticks - i - 1);
        // When d == top == depth a new push is out of budget.
        // That singleton can only emit the zero separator.
        for d in (0..=top).rev() {
            let x = path[i+d];
            let z = path[i-d];
            if d == depth {
                b.cx(high[d-split], outgoing);
                b.cx(high[d-split], shift);
            } else {
                let packed = d >= split;
                let (a, c) = if packed {
                    let a = high[d-split];
                    // Decode in descending order, consuming the shared
                    // direction exactly when this is the active pair.
                    b.and_c(incoming, a, tmp);
                    b.cx(tmp, incoming);
                    b.cx(tmp, a);
                    (a, tmp)
                } else { (read[d], pop[d]) };
                // Pop writes the payload just before z. The new
                // delimiter at z distinguishes pop from separator.
                if i > d {
                    b.cswap(c, path[i+d], path[i-d-1]);
                }
                // x is the next input tag on a read, or the vacated
                // stack top on a pop. After the transition a is a
                // push, c is either a separator or a pop.
                let flag = bank[5+split+depth];
                b.and_c(a, x, flag);
                b.cx(flag, x);
                b.cx(c, z);
                b.cx(flag, a);
                b.cx(a, c);
                b.cx(c, a);
                b.and_u(c, z, a);
                b.swap(a, flag);
                if packed {
                    b.cx(c, a);
                    b.cx(c, outgoing);
                    b.and_u(outgoing, a, c);
                    b.cx(a, shift);
                } else {
                    b.cx(a, shift);
                    b.cx(c, shift);
                }
            }
            // The surviving stack has d bits on all three paths.
            if d > 0 { b.cswap(shift, path[i+d-1], path[i+d]); }
        }
        b.x(shift);
        // The upper output at d is either read(d+1) or pop(d).
        // Shift by two only on a pop. The boundary exchanges the
        // last low read(d+1) with the first high pop(d).
        let edge = read[split-1];
        if top >= split {
            let chain = [&[edge][..], &high[..(top+2-split).min(high.len())]].concat();
            reflect(b, outgoing, &chain, 0);
            reflect(b, outgoing, &chain, chain.len()-2);
            for j in (1..chain.len()).rev() { b.swap(chain[j-1], chain[j]); }
        } else {
            b.swap(edge, high[0]);
        }
        b.cx(edge, outgoing);
        std::mem::swap(&mut incoming, &mut outgoing);
        let start = pop[0];
        pop.rotate_left(1);
        pop[split-1] = edge;
        read.rotate_right(1);
        read[0] = start;
    }
    b.x(read[0]);
    for i in 0..ticks/2 { b.swap(path[i], path[ticks-1-i]); }
}

// A prefix of k tags enables the kth payload swap. Save one
// intermediate AND, return its shorter prefixes to the bank and
// reuse those wires to finish the run. For r free wires this can
// visit up to 2^r - 1 prefixes. Only the first visit swaps data.
fn insert_run(
    b: &mut B, path: &[Q], bits: &[Q], work: &[Q], start: usize, enable: Q,
    n: usize, plan: &[Vec<usize>], move_bits: bool, carry: Option<(Q, Q)>,
) {
    let slot = |i: usize| bits[(i / 2) % bits.len()];
    if n <= work.len() {
        let flag = |i: usize| if i == 0 { enable } else { work[i-1] };
        for k in 1..=n {
            let j = start - 2*k;
            b.and_c(flag(k-1), path[j], flag(k));
            if move_bits { b.cswap(flag(k), slot(j+2), slot(j)); }
        }
        if let Some((tag, out)) = carry { b.and_c(flag(n), tag, out); }
        for k in (1..=n).rev() {
            b.and_u(flag(k-1), path[start-2*k], flag(k));
        }
        return;
    }
    let k = plan[work.len()][n];
    assert!(k > 0);
    let (flag, tail) = work.split_first().unwrap();
    let j = start - 2*k;
    // Visit the first k-1 swaps and XOR the kth predicate into
    // flag. The intermediate prefix gates are replayed in reverse.
    let checkpoint = |b: &mut B, swaps: bool| {
        insert_run(b, path, bits, tail, start, enable, k-1, plan, swaps, Some((path[j], *flag)));
    };
    checkpoint(b, move_bits);
    if move_bits { b.cswap(*flag, slot(j+2), slot(j)); }
    insert_run(b, path, bits, tail, j, *flag, n-k, plan, move_bits, carry);
    b.begin();
    checkpoint(b, false);
    let reset = b.end();
    b.play(&reset, true);
}

// Strip each 1,b pair into a tag and a payload. Adjacent tags cannot
// both be set, so positions 2j and 2j+1 can share one payload slot.
// Keep only the last depth slots. Insert each new bit at the front of
// its run, stopping at the first missing tag. Once a slot falls out
// of the window no further insertion can reach either of its tags.
fn reverse_runs(b: &mut B, path: &[Q], bank: &[Q], depth: usize) {
    let t = path.len() - 2;
    let (bits, work) = bank.split_at(depth);
    let work = [work, &path[t..=t]].concat();
    let mut plan = vec![vec![0; depth]; work.len().min(depth-1)+1];
    let mut cost = vec![usize::MAX/4; depth];
    cost[0] = 0;
    for row in plan.iter_mut().skip(1) {
        let prev = cost.clone();
        // Saving a checkpoint after k swaps visits the earlier
        // k-1 prefixes twice. The remaining n-k use one less wire.
        for n in 1..depth {
            let (c, k) = (1..=n).map(|k| (1 + 2*prev[k-1] + prev[n-k], k)).min().unwrap();
            cost[n] = c.min(usize::MAX/4);
            row[n] = k;
        }
    }
    assert!(cost[depth-1] < usize::MAX/4);
    // The marker and a zero beyond it become the two leading blanks.
    // Emitted tags end up two positions to the right of their original
    // positions. The preceding blank receives the corresponding bit.
    b.x(path[t]);
    let slot = |i: usize| bits[(i / 2) % depth];
    let emit = |b: &mut B, i: usize| {
        b.cswap(path[i], slot(i), path[if i == 0 { t + 1 } else { i - 1 }]);
    };
    let mut first = 0;
    for i in 0..t.saturating_sub(2) {
        if i % 2 == 0 && i >= 2 * depth {
            emit(b, first);
            emit(b, first + 1);
            first += 2;
        }
        b.cswap(path[i], path[i + 1], slot(i));
        let n = (i / 2).min(depth - 1);
        insert_run(b, path, bits, &work, i, path[i], n, &plan, true, None);
    }
    for i in first..t.saturating_sub(2) { emit(b, i); }
    // Rotate the two blanks to the front and reverse the entire tape.
    // The last tag can only be at t-3, so the two trailing wires clear.
    for pair in path.windows(2).rev() { b.swap(pair[0], pair[1]); }
    for pair in path.windows(2).rev() { b.swap(pair[0], pair[1]); }
    b.x(path[t]);
    for i in 0..t / 2 { b.swap(path[i], path[t - 1 - i]); }
}

// A centered coprime pair (a,r) has continued fraction q1,...,qn
// with both endpoints >= 2. Reversing this list preserves a and
// replaces r by the smaller of its two signed inverses modulo a.
// Keep a marker at each end of the transducer. Each (1,b) token
// consumes two input bits and pushes b. The zero consumes one and
// writes one. Each pop then writes (1,b), in reverse payload order.
// Thus every tick retires one input wire and grows the output by one.
fn reverse_codes(b: &mut B, path: &[Q], bank: &[Q]) {
    let (phase, push, pop) = (bank[0], bank[1], bank[2]);

    let ticks = path.len() - 2;
    b.x(path[ticks + 1]);
    let mut out = vec![path[ticks + 1]];
    for i in 0..ticks {
        let input = &path[..=ticks - i];
        let n = input.len();
        let end = input[n - 1];
        // Shift the input down by 1+push-pop. The word after
        // removing a separator has a free high bit. A pop instead
        // takes that bit from the zero padding behind the marker.
        b.cx(phase, pop);
        b.x(phase);
        b.ccx(phase, input[0], push);
        b.x(phase);
        b.cx(pop, phase);
        b.cx(push, input[0]);
        // Stack payload occupies the vacated suffix of input.
        // A push moves [0,b] to the end and keeps b behind the
        // input marker. On a pop the end wire already carries b.
        for j in 1..n {
            b.swap(input[j - 1], input[j]);
        }
        move_divisor(b, input, pop, push);
        b.cswap(push, end, input[n - 2]);
        out.push(end);
        for j in (1..out.len()).rev() {
            b.swap(out[j - 1], out[j]);
        }
        move_divisor(b, &out, pop, push);
        b.cx(pop, out[0]);
        // New phase iff we did not push and are still inside a
        // codeword. In that case the output marker is below end.
        b.x(push);
        b.x(end);
        b.ccx(push, end, phase);
        b.ccx(push, out[0], pop);
        b.x(push);
        b.x(phase);
        b.ccx(phase, end, push);
        b.x(phase);
        b.x(end);
    }
    b.x(path[0]);
    b.x(*out.last().unwrap());
    for i in 0..(ticks + 2) / 2 {
        b.swap(path[i], path[ticks + 1 - i]);
    }
    b.x(path[ticks]);
}

// Read tags left to right. A tag 1 leaves a vacancy and sets the
// pending flag. The next bit fills that vacancy, leaving a 1 after
// the payload. Insert the payload before the preceding run of (b,1)
// pairs. Their tags survive the swaps, so measured ANDs can erase
// every prefix predicate. A separator stops insertion even if the
// preceding quotient also ended in a one payload.
fn reverse_in_place(b: &mut B, data: &[Q], pad: &[Q], depth: usize) {
    fn insert(b: &mut B, data: &[Q], n: usize, active: Q, bank: &[Q]) {
        if n == 0 { return; }
        let tag = |j: usize| data[data.len() - 2 - 2*j];
        let k = n.min(bank.len());
        assert!(k > 0);
        let prev = |j: usize| if j == 0 { active } else { bank[j-1] };
        for j in 0..k {
            b.and_c(prev(j), tag(j), bank[j]);
            let i = data.len() - 1 - 2*j;
            b.cswap(bank[j], data[i], data[i-2]);
        }
        // For a short bank retain just the last predicate across
        // the next block. Rebuild its inputs before erasing it.
        if k < n {
            for j in (0..k-1).rev() { b.and_u(prev(j), tag(j), bank[j]); }
            insert(b, &data[..data.len()-2*k], n-k, bank[k-1], &bank[..k-1]);
            for j in 0..k-1 { b.and_c(prev(j), tag(j), bank[j]); }
        }
        for j in (0..k).rev() { b.and_u(prev(j), tag(j), bank[j]); }
    }
    let (&pending, bank) = pad.split_first().unwrap();
    b.swap(data[0], pending);
    for i in 1..data.len()-1 {
        b.cswap(pending, data[i-1], data[i]);
        insert(b, &data[..i], ((i-1)/2).min(depth-1), pending, bank);
        b.swap(data[i], pending);
    }
    // Every code ends in zero, including the final code. Leave
    // that zero in place and reverse the other wires. This puts
    // the separators at the ends and restores payload order.
    let end = data.len()-1;
    for i in 0..end/2 { b.swap(data[i], data[end-1-i]); }
}

// At a restart, the tape is [newer, older, marker, depth zeroes].
// Remove a fixed-size older block from circulation. Rotate the last
// d+1 positions to the front, then rotate them back within the short
// head. The marker can sit outside that head only during idle ascents,
// when the entire head stays zero. Capping both counts at head.len()-1
// therefore covers idle padding of any length, including u = 1.
fn retire_block(b: &mut B, tape: &[Q], keep: usize, work: &[Q], dirty: &[Q]) {
    let width = keep.ilog2() as usize + 1;
    let (cnt, pad) = work.split_at(width);
    let count = |b: &mut B, x: &[Q]| {
        let suffix: Vec<_> = x.iter().rev().take(keep-1).copied().collect();
        crate::point_add::lehmer_inv::v2_probe_pool(
            b, &suffix, cnt, keep-1, None, pad[0], &pad[1..], dirty,
        );
    };
    count(b, tape);
    barrel_rot(b, tape, cnt, false);
    for i in (1..tape.len()).rev() { b.swap(tape[i-1], tape[i]); }
    for i in 1..keep { b.swap(tape[i-1], tape[i]); }
    barrel_rot(b, &tape[..keep], cnt, true);
    b.begin();
    count(b, &tape[..keep]);
    let clear = b.end();
    b.play(&clear, true);
}

fn shrink_gcd(b: &mut B, a: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) -> Vec<usize> {
    let h = a.len();
    let ticks = continuant_limit(h);
    let (w, tape) = bank.split_at(4);
    let (phase, up, down, bit) = (w[0], w[1], w[2], w[3]);
    let all: Vec<_> = tape
        .iter()
        .copied()
        .chain((0..h).rev().flat_map(|i| [a[i], r[i]]))
        .collect();
    let idle_up = crate::point_add::lehmer_pl::left_staged();
    let mut active = vec![all[0]];
    let mut archive = Vec::new();
    let mut sizes = Vec::new();
    b.x(all[0]);
    for len in 1..=ticks {
        let n = if idle_up { checkpoint_span(h, len - 1) } else { gcd_span(h, len - 1) };
        let (a, r) = (&a[..n], &r[..n]);
        active.push(all[len]);
        let p = &active[..];
        let last = p.len()-1;
        let stop = all[len + 1];
        // A terminal (1,0) takes an ascent. The zero rotates into
        // itself, leaving the marker in place and zero padding above.
        let pad = &all[len + 2 - usize::from(idle_up)..all.len() - 2 * n];
        if idle_up {
            b.x(down);
            crate::point_add::lehmer_inv::ge_probe_pool_fresh(b, &a[1..], r, up, None, bit, pad, dirty);
        } else {
            // The tight middle ticks cannot hold a full AND ladder.
            // After a positive prefix its controls are conditionally clean.
            let zeros: Vec<_> = r.iter().map(|&q| (q, true)).collect();
            b.x(down);
            crate::point_add::mask::mc_xor(b, &zeros, down, pad, dirty);
            b.x(stop);
            b.cx(down, stop);
            ge_probe_pool(b, &a[1..], r, up, Some(down), bit, pad, dirty);
        }
        b.cx(up, down);
        ratio_trial(b, a, r, bit, Some(down), p[last], pad);
        push_digits(b, p, down, phase, bit);
        b.ccx(down, p[0], phase);
        b.cx(down, phase);
        b.ccx(down, p[last], phase);
        move_divisor(b, r, up, phase);
        b.cx(phase, down);
        cswap_regs(b, down, a, r);
        b.cx(phase, down);
        b.x(p[1]);
        mcx_dirty(b, &[down, p[0], p[1]], bit, dirty);
        b.x(p[1]);
        b.cx(down, bit);
        b.cx(down, up);
        b.cx(phase, down);
        b.ccx(up, p[last], down);
        b.x(up);
        if !idle_up { b.cx(stop, up); }
        // Retire the short end first so every subsequent block
        // starts at a multiple of 32 in newest-first order.
        let keep = code_depth(h) + 1;
        let block = if sizes.is_empty() { ticks % 32 + 1 } else { 32 };
        if idle_up && pad.len() >= 7 && active.len() == keep + block
            && ticks - len >= 64 - keep
        {
            retire_block(b, &active, keep, pad, dirty);
            sizes.push(block);
            archive.extend(active.split_off(keep));
        }
    }
    b.x(a[0]);
    if !sizes.is_empty() {
        assert_eq!(active.len(), 64);
        sizes.reverse();
        for &size in &sizes {
            active.extend(archive.split_off(archive.len()-size));
        }
        sizes.insert(0, 64);
        for i in 0..active.len() {
            if active[i] != all[i] {
                let j = active.iter().position(|&q| q == all[i]).unwrap();
                b.swap(active[i],active[j]);
                active.swap(i,j);
            }
        }
    }
    sizes
}

// In newest-first order there is a single gap: whole empty blocks,
// then one block [data, marker, padding], then blocks of pure data.
// The marker can escape the live head only on terminal ascents.
// Scan each block backwards, with an extra zero to include the
// marker in the length. Only the block containing the marker needs
// a rotation to collect all blanks at the front.
fn reverse_blocks(b: &mut B, path: &[Q], sizes: &[usize], cnt: &[Q], pad: &[Q],
                  flip: Q, dirty: &[Q], depth: usize) {
    use crate::point_add::mask::{mc_xor, onehot_scan};
    let n = path.len()-1;
    let mut scan = vec![path[n]];
    let mut offset = 0;
    for &size in sizes {
        scan.extend(path[offset..offset+size].iter().rev().copied());
        offset += size;
    }
    assert_eq!(offset, n);
    b.begin();
    crate::point_add::lehmer_inv::v2_probe_pool(
        b, &scan[..n], cnt, n, None, pad[0], &pad[1..], dirty,
    );
    let count = b.end();
    b.play(&count, false);
    b.cx(cnt[0], flip);
    if n % 2 != 0 { b.x(flip); }
    b.begin();
    onehot_scan(b, cnt, pad, 0, n, 1, |b, i, controls| {
        mc_xor(b, controls, scan[i+1], &[], dirty);
    });
    let mut start = 0;
    for &size in sizes {
        let low = if start == 0 { 6 } else { 5 };
        let select = pad[0];
        let amt = &pad[1..=low];
        let high: Vec<_> = cnt.iter().enumerate().skip(low)
            .map(|(i,&q)| (q, start >> i & 1 == 0)).collect();
        b.begin();
        mc_xor(b, &high, select, &pad[1+low..], dirty);
        for (&q,&t) in cnt.iter().zip(amt) { b.and_c(select, q, t); }
        let shift = b.end();
        b.play(&shift, false);
        barrel_rot(b, &path[start..start+size], amt, false);
        b.play(&shift, true);
        start += size;
    }
    let prepare = b.end();
    b.play(&prepare, false);
    // Blanks behave as unit quotients. Move them back from the
    // end after reversal before restoring the original gap.
    reverse_in_place(b, &path[..n], pad, depth);
    barrel_rot(b, &path[..n], cnt, false);
    b.play(&prepare, true);
    b.play(&count, true);
}

// Each restart stops below 2^(h-next). The first quotient can span
// the entire accumulated prefix. Subsequent ones have both inputs
// below 2^(h-head), and obey the local Fibonacci bounds.
fn direct_blocks(h: usize) -> &'static [usize] {
    match h {
        50 => &[7, 7, 7, 7, 7, 7, 8],
        51 => &[7, 7, 7, 7, 7, 8, 8],
        52 => &[8, 8, 8, 8, 8, 7, 5],
        53 => &[9, 9, 9, 9, 9, 8],
        54 => &[10, 9, 9, 9, 9, 5, 3],
        55 => &[10, 9, 9, 9, 9, 6, 3],
        56 => &[9, 9, 9, 9, 9, 11],
        57 => &[9, 9, 9, 9, 9, 12],
        58 => &[10, 9, 12, 13, 14],
        59 => &[10, 16, 16, 17],
        60 => &[21, 20, 19],
        61 => &[21, 21, 19],
        _ => unreachable!(),
    }
}

// With the centered initial residue, every live pair of continuants
// has z < d. Absorb each digit into z by reversing division. The
// invariant x*d + y*z = u bounds z+q*d by u/y on accepted steps.
pub(super) fn direct_reciprocal(b: &mut B, u: &[Q], inv: &[Q], bank: &[Q], dirty: &[Q]) -> usize {
    use crate::point_add::lehmer_inv::{div_in_place, fib_drop, fresh_division_fit, trial_mcx};
    use crate::point_add::lehmer_pl::{fib_e_bits, m_lim_for_b};
    let h = u.len();
    let (odd, c, t) = (bank[0], bank[1], bank[2]);
    modulus(b, u, inv, &bank[1..], dirty);
    ge_probe_pool(b, &u[1..], inv, odd, None, c, &bank[2..], dirty);
    b.x(odd);
    for &q in inv { b.cx(odd, q); }
    inc_mixed(b, odd, inv, &bank[3..], dirty);
    cadd_fast(b, odd, inv, u, h, c, t, &bank[3..], dirty);
    let mut counts = vec![];
    let mut head = 0;
    let mut prev = vec![];
    let mut cur = vec![];
    let mut free = bank[5..].to_vec();
    for &block in direct_blocks(h) {
        let next = head + block;
        let steps = m_lim_for_b(block) + usize::from(head > 0);
        let bits = steps.ilog2() as usize + 1;
        let terminal = next == h && head >= block;
        // The terminal bridge only needs the enable until its quotient
        // has been consumed. Start the count in the retired dividend.
        let late = if terminal { bits.min(free.len().saturating_sub(block)) } else { bits };
        let mut count: Vec<_> = free.drain(..late).collect();
        prev.extend(free.drain(..block));
        // On the last bridge a miss is (1,0). On a hit the high
        // dividend becomes the quotient and is consumed by the MAC.
        // Either way it returns clean, funding the d extension.
        let high = &u[h-head..];
        if terminal {
            cur.extend_from_slice(&high[..block]);
            count.extend_from_slice(&high[block..block+bits-late]);
        } else {
            cur.extend(free.drain(..block));
        }
        if head == 0 { b.x(cur[0]); }
        // On other bridges park the high dividend in the unused d
        // extension. It can be nonzero only on an empty block, when
        // all subsequent arithmetic is disabled. A zero count selects
        // precisely those lanes for the return swap.
        let lent = if terminal { 0 } else { head.min(block) };
        let work = free.as_slice();
        let suffix = if terminal {
            [work, &high[block+bits-late..]].concat()
        } else {
            [work, &high[..lent]].concat()
        };
        let clear = |b: &mut B, s: usize, q| {
            let xor = |b: &mut B| {
                for (k, &v) in count.iter().enumerate() {
                    if s >> k & 1 == 0 { b.x(v); }
                }
            };
            xor(b);
            trial_mcx(b, &count, q, work, dirty);
            xor(b);
        };
        for s in 0..steps {
            let work = if s == 0 { work } else { &suffix };
            let (x, y, z, d) = if s % 2 == 0 {
                (u, inv, &prev, &cur)
            } else {
                (inv, u, &cur, &prev)
            };
            let ok = bank[3 + s % 2];
            let run = bank[4 - s % 2];
            let dl = (h - head - fib_drop(s)).max(h - next + 1);
            let l = if s == 0 { h } else { (h - head - fib_drop(s-1)).max(dl) };
            nz_probe_pool(b, &y[h-next..dl], ok, (s != 0).then_some(run), work, dirty);
            if s != 0 { clear(b, s, run); }
            if s != 0 { inc_mixed(b, ok, &count, work, dirty); }
            let bridge = s == 0 && head != 0;
            let eb = if bridge { next } else { fib_e_bits(block, s - usize::from(head != 0)) };
            if eb == 1 {
                csub_fast(b, ok, &x[..l], &y[..dl], l, c, t, work, dirty);
                cadd_fast(b, ok, z, d, next, c, t, work, dirty);
            } else if bridge {
                // On a miss only the low h-next divisor bits may be
                // nonzero. Mask those bits and undo the quotient
                // complement of division by zero. On a hit the high
                // dividend fits in the quotient extension.
                let low = h - next;
                let space = [work, &[run]].concat();
                let park = low != 0 && space.len() >= next + low;
                let clean = park || low == 0;
                let (digit, scratch) = if terminal {
                    ([&x[dl..], &z[head..]].concat(), space)
                } else if park {
                    let (digit, tail) = space.split_at(next);
                    cswap_regs(b, ok, &x[dl..], &digit[..head]);
                    (digit.to_vec(), [tail, &d[head..]].concat())
                } else if head >= block {
                    ([&x[dl..], &z[head..]].concat(), [&space[..], &d[head..]].concat())
                } else {
                    let (top, tail) = space.split_at(block);
                    ([&x[dl..], top].concat(), [tail, &d[head..]].concat())
                };
                if scratch.len() > low {
                    let (mask, tmp) = scratch.split_at(low);
                    for (&v, &m) in y.iter().zip(mask) { b.and_c(ok, v, m); }
                    let divisor = [mask, &y[low..dl]].concat();
                    div_in_place(b, &x[..dl], &divisor, &digit, None, c, t, tmp, dirty);
                    for &q in &digit { b.x(q); b.cx(ok, q); }
                    for (&v, &m) in y.iter().zip(mask) { b.and_u(ok, v, m); }
                } else {
                    div_in_place(b, &x[..dl], &y[..dl], &digit, Some(ok), c, t, &scratch, dirty);
                }
                // A parked miss presents (z,0) with z<d. At the last
                // cutoff a miss implies (x,y)=(1,0), so x's extension
                // is already clean. Otherwise preserve that extension.
                b.begin();
                div_in_place(b, &z[..head], &d[..head], &digit, (!clean).then_some(ok), c, t, &scratch, dirty);
                let mac = b.end();
                b.play(&mac, true);
                if clean {
                    for (&q, &v) in digit.iter().zip(&z[head..]) { b.swap(q, v); }
                } else {
                    cswap_regs(b, ok, &digit[..block], &z[head..]);
                }
                for (&q, &v) in high[..lent].iter().zip(&d[head..]) { b.swap(q, v); }
            } else {
                let space = [work, &[run]].concat();
                let (digit, scratch) = space.split_at(eb);
                assert!(!scratch.is_empty());
                fresh_division_fit(b, &x[..l], &y[..dl], digit, ok, c, t, scratch, dirty);
                b.begin();
                fresh_division_fit(b, z, &d[..if bridge { head } else { next }], digit, ok, c, t, scratch, dirty);
                let mac = b.end();
                b.play(&mac, true);
            }
            if s == 0 { b.cx(ok, count[0]); }
            if s+1 == steps { clear(b, steps, ok); }
        }
        if lent > 0 {
            clear(b, 0, bank[3]);
            cswap_regs(b, bank[3], &high[..lent], &cur[head..head+lent]);
            clear(b, 0, bank[3]);
        }
        cswap_regs(b, count[0], &u[..h-head], &inv[..h-head]);
        cswap_regs(b, count[0], &prev, &cur);
        b.cx(count[0], odd);
        // The new divisor is below the cutoff, even if the block
        // was empty. Add its high limb to the next allocation.
        free.extend_from_slice(&inv[h-next..h-head]);
        // Pack counts at the beginning of bank once the walk ends.
        // Keep their physical locations until the final permutation.
        counts.extend(count);
        head = next;
    }
    assert_eq!(head, h);
    b.x(u[0]);
    // The gcd is one and the divisor is zero. Relocate both
    // coefficients and the counts into the required output order.
    let mut occupied = [cur, prev].concat();
    let held = 1 + counts.len();
    occupied.extend(counts);
    relocate(b, &mut occupied, &[u, inv, &bank[1..held]].concat());
    let (c,t) = (bank[held],bank[held+1]);
    for &q in inv { b.cx(odd, q); }
    inc_mixed(b, odd, inv, &bank[held..], dirty);
    cadd_fast(b, odd, inv, u, h, c, t, &bank[held+2..], dirty);
    // The sign of the uncentered inverse is encoded by its half:
    // 2*inv >= u, including the u=2 tie and the empty u=1 walk.
    ge_probe_pool(b, &[&bank[held..held+1], inv].concat(), u, odd, None,
                  bank[held+1], &bank[held+2..], dirty);
    for i in 1..held { b.swap(bank[i-1], bank[i]); }
    held - 1
}

pub(super) fn reciprocal_tape(b: &mut B, u: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) {
    modulus(b, u, r, &bank[1..], dirty);
    transpose(b, u, r, bank, dirty);
}

// Map r to -1/r mod u, leaving the uncentering sign in bank[0].
pub(super) fn transpose(b: &mut B, u: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) {
    let h = u.len();
    let ticks = continuant_limit(h);
    let (flip, w) = (bank[0], &bank[1..]);
    // Center r. Choosing the negative representative flips the
    // sign correction once more. At u=1 the empty path maps 0 to 0.
    ge_probe_pool(b, &u[1..], r, flip, None, w[0], &w[1..], dirty);
    b.x(flip);
    let negate = |b: &mut B| {
        for &q in r {
            b.cx(flip, q);
        }
        inc_mixed(b, flip, r, &w[2..], dirty);
        cadd_fast(b, flip, r, u, h, w[0], w[1], &w[2..], dirty);
    };
    negate(b);
    b.begin();
    let sizes = shrink_gcd(b, u, r, w, dirty);
    let gcd = b.end();
    b.play(&gcd, false);
    let all: Vec<_> = w[4..]
        .iter()
        .copied()
        .chain((0..h).rev().flat_map(|i| [u[i], r[i]]))
        .chain(w[..4].iter().copied())
        .collect();
    let (path, free) = all.split_at(ticks + 2);
    let (cnt, pad) = free.split_at(ticks.ilog2() as usize + 1);
    if !sizes.is_empty() {
        reverse_blocks(b, path, &sizes, cnt, pad, flip, dirty, code_depth(h));
        b.play(&gcd, true);
        negate(b);
        return;
    }
    b.begin();
    // Count idle ticks from the marker. On the zero-padded path
    // exclude the spare wire beyond the marker from both rotations.
    let idle_up = crate::point_add::lehmer_pl::left_staged();
    let marked = &path[..path.len() - usize::from(idle_up)];
    let suffix: Vec<_> = marked.iter().rev().take(ticks).copied().collect();
    if !idle_up { for &q in &suffix { b.x(q); } }
    crate::point_add::lehmer_inv::v2_probe_pool(
        b, &suffix, cnt, ticks, None, pad[0], &pad[1..], dirty,
    );
    if !idle_up { for &q in &suffix { b.x(q); } }
    let count = b.end();
    b.play(&count, false);
    b.cx(cnt[0], flip);
    if ticks % 2 == 1 {
        b.x(flip);
    }
    b.begin();
    barrel_rot(b, marked, cnt, false);
    if !idle_up {
        // In adjacent differences a unary prefix of length k is
        // just one toggle at k-1. Share the high equality predicates
        // across all positions and undo the difference transform.
        let data = &path[..ticks];
        for pair in data.windows(2) {
            b.cx(pair[1], pair[0]);
        }
        assert!(pad.len() >= cnt.len() - 1);
        crate::point_add::mask::onehot_scan(b, cnt, pad, 0, ticks, 1, |b, i, controls| {
            crate::point_add::mask::mc_xor(b, controls, data[i], &[], dirty);
        });
        for pair in data.windows(2).rev() {
            b.cx(pair[1], pair[0]);
        }
    }
    let prepare = b.end();
    b.play(&prepare, false);
    let depth = if idle_up { code_depth(h) } else { 0 };
    if !idle_up {
        reverse_codes(b, path, pad);
    } else if left_staged() {
        reverse_in_place(b, &path[..ticks], pad, depth);
    } else if pad.len() >= 2 * depth - 1 {
        reverse_runs(b, path, pad, depth);
    } else {
        // The marker and the extra zero stay outside the local tape.
        b.x(path[ticks]);
        let bank = [pad, &path[ticks..]].concat();
        reverse_local(b, path, &bank, depth);
        b.x(path[ticks]);
    }
    barrel_rot(b, &path[..ticks], cnt, false);
    b.play(&prepare, true);
    b.play(&count, true);
    b.play(&gcd, true);
    negate(b);
}

#[test]
fn reverse_tape_small() {
    for mode in 0..=9 { check_reverse_tape(mode); }
}

#[cfg(test)]
fn check_reverse_tape(mode: usize) {
    use crate::point_add::tests_frogdrop::run;
    for t in 1..=13 {
        let mut b = B::new();
        let path = b.alloc_n(t + 2);
        let bank = b.alloc_n(12 + mode);
        match mode {
            0 => reverse_codes(&mut b, &path, &bank),
            1..=6 => reverse_local(&mut b, &path, &bank, 6),
            7 => reverse_runs(&mut b, &path, &bank, 4),
            9 => reverse_in_place(&mut b, &path[..t], &bank[..4], 4),
            _ => reverse_runs(&mut b, &path, &bank[..5], 4),
        }
        b.flush_dependency();
        for input in 0..1usize << t {
            let (mut a, mut n, mut z) = (input, t, 0);
            while n > 0 {
                let mut k = 0;
                while k < n && (a >> k) & 1 == 1 {
                    k += 2;
                }
                if k >= n || (mode >= 7 && k > 8) {
                    break;
                }
                k += 1;
                z = (z << k) | (a & ((1 << k) - 1));
                a >>= k;
                n -= k;
            }
            if n != 0 {
                continue;
            }
            let sim = run(&b.ops, b.width() as usize, &|q| {
                // All 64 lanes need a valid marker as it is lent to the ladder.
                for i in 0..=t {
                    q[i] = 0u64.wrapping_sub(((input | (1 << t)) >> i & 1) as u64);
                }
            });
            assert_eq!(sim.phase, 0);
            for (i, &q) in sim.q.iter().enumerate() {
                assert_eq!(
                    q & 1,
                    ((z | (1 << t)) >> i & 1) as u64,
                    "t={t} in={input:b} z={z:b} i={i}"
                );
            }
        }
    }
}

#[test]
fn centered_reciprocal() {
    use super::super::tests::put;
    use crate::point_add::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(445);
    for h in 48usize..=63 {
        let mut b = B::new();
        let u = b.alloc_n(h);
        let inv = b.alloc_n(h);
        let w = b.alloc_n(260 - 3 * h);
        let loan = b.alloc_n(190);
        reciprocal_tape(&mut b, &u, &inv, &w, &loan);
        b.flush_dependency();
        for batch in 0..10 {
            let mut init = vec![0; b.width() as usize];
            for q in &loan {
                init[q.0 as usize] = rng.next();
            }
            let mut want = init.clone();
            for lane in 0..64 {
                let v = if batch == 0 {
                    lane as u128 + 1
                } else {
                    1 + rng.next() as u128 % ((1 << h) - 1)
                };
                let (mut a, mut r) = (v, (p() % N::from(v)).to::<u128>());
                let mut flip = r > v / 2;
                let (mut dividend, mut divisor) = (v, r.min(v - r));
                while divisor > 0 {
                    flip = !flip;
                    (dividend, divisor) = (divisor, dividend % divisor);
                }
                put(&mut want, &w[..1], lane, N::from(flip as u64));
                let (mut s, mut t) = (0, 1);
                while r > 0 {
                    (s, t) = (t, (s + v * v - (a / r) * t) % v);
                    (a, r) = (r, a % r);
                }
                put(&mut init, &u, lane, N::from(v));
                put(&mut want, &u, lane, N::from(v));
                put(&mut want, &inv, lane, N::from((v - s) % v));
            }
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0);
            for (i, (&a, &c)) in sim.q.iter().zip(&want).enumerate() {
                assert_eq!(a, c, "h={h} batch={batch} i={i}");
            }
        }
    }
}

// The two reciprocal implementations have different wire budgets.
// After the opening, occupy every borrowed wire with a nonzero word.
// The closing must erase the sign and reciprocal without touching it.
#[test]
fn reciprocal_loan_roundtrip() {
    use super::super::tests::put;
    use crate::point_add::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(6510);
    for cap in 710..=723 {
        let h = crate::point_add::lehmer_pl::ratio_boundary(cap);
        let mut b = B::new();
        let u = b.alloc_n(h);
        let inv = b.alloc_n(h);
        let bank = b.alloc_n(cap - 513 - 2 * h);
        let prev = b.alloc_n(h);
        let dirty = b.alloc_n(256 - h);
        reciprocal_tape(&mut b, &u, &inv, &[&bank[..], &prev].concat(), &dirty);
        for &q in &prev {
            b.x(q);
        }
        b.begin();
        reciprocal_tape(&mut b, &u, &inv, &bank, &dirty);
        let close = b.end();
        b.play(&close, true);
        b.flush_dependency();
        let mut input = vec![0; b.width() as usize];
        for &q in &dirty {
            input[q.0 as usize] = rng.next();
        }
        for lane in 0..64 {
            let v = match lane {
                0 | 1 => lane as u64 + 1,
                2 => (1 << h) - 1,
                _ => 1 + rng.next() % ((1 << h) - 1),
            };
            put(&mut input, &u, lane, N::from(v));
        }
        let sim = run(&b.ops, input.len(), &|q| q.copy_from_slice(&input));
        for &q in &prev {
            input[q.0 as usize] = u64::MAX;
        }
        assert_eq!(sim.phase, 0);
        assert_eq!(sim.q, input, "Q{cap}");
    }
}

// At the start of the current quotient, after j earlier ticks, its
// dividend is below 2^H with H=h+1/2-2j/5. Indeed a+8r/25 falls
// by >=2^((2k+1)*2/5) per quotient with k ascents (see euclid).
// At i=j+k+l ticks, k<H and l counts completed descents. Both
// operands are below 2^(H+1-l), including on the first descent.
// Substitution of j >= (i-h-1/2-l)*5/3 gives the bound below.
// A move never increases the larger operand. Idle gcds hold (1,0).
fn gcd_span(h: usize, i: usize) -> usize {
    h.min((5 * h + 6 - 2 * i).div_ceil(3))
}

// With k <= depth ascents and l descents in this digit,
// j = i-k-l. Substitute into H+1-l above and round up.
fn checkpoint_span(h: usize, i: usize) -> usize {
    // Backwards from (1,0), a tick at most doubles the larger
    // operand. This also bounds the idle suffix and the reversed walk.
    gcd_span(h, i)
        .min(continuant_limit(h) - i + 1)
        .min((10*h + 15 + 4*code_depth(h) - 4*i).div_ceil(10))
}

#[test]
fn gcd_layout() {
    for h in 48..=63 {
        let wires = 260 - h; // after the sign, including both gcd inputs
        let pad = wires - 1 - continuant_limit(h) - 2 - (continuant_limit(h).ilog2() as usize + 1);
        assert!(code_depth(h) >= 33 && (pad-1)*pad/2 >= code_depth(h)-1);
        for i in 0..continuant_limit(h) {
            assert!(2 * checkpoint_span(h, i) + i + 7 <= wires);
        }
        let t = continuant_limit(h);
        let bits = t.ilog2() as usize + 1;
        assert!(t + 2 + bits + (bits - 1).max(3) + 1 <= wires);
    }
}

#[cfg(test)]
fn check_gcd(mut a: u64, mut r: u64, h: usize) -> (u64, usize, bool) {
    let (mut s, mut v, mut i, mut depth, mut wide) = (0u64, 1u64, 0usize, 0usize, false);
    while r != 0 {
        let before = a | r;
        if a >= 2 * r {
            r *= 2;
            v *= 2;
            depth += 1;
        } else {
            if a >= r {
                a -= r;
                s += v;
            }
            if depth == 0 {
                (a, r) = (r, a);
                (s, v) = (v, s);
            } else {
                r /= 2;
                v /= 2;
                depth -= 1;
            }
        }
        let depth_limit = code_depth(h);
        wide |= (before | a | r) >> checkpoint_span(h, i) != 0 || depth > depth_limit;
        i += 1;
    }
    assert_eq!(a, 1);
    (s, i, wide)
}

// At a restart remove the first (bridge) step, if present. Its
// divisor was below 2^(h-head), and is now the dividend A. In
// block zero A=u already has this bound. Put L=2^(h-next).
// If local step i (zero based) is accepted, its divisor Y >= L.
// Back-substituting all i earlier divisions (each q >= 1) gives
// A >= F_(i+1) X + F_i Y >= (F_(i+1) q_i + F_i) L.
// Thus m accepted steps imply F_(m+1) < 2^block. This covers
// arbitrary quotient lists, even the final exact division. Check
// both the extremal step and every per-step digit width independently
// of the production tables. A bridge satisfies q <= u/L < 2^next.
#[test]
fn direct_step_bounds() {
    use crate::point_add::lehmer_inv::fib_drop;
    use crate::point_add::lehmer_pl::{fib_e_bits, m_lim_for_b};
    for h in 50..=61 {
        let mut head = 0;
        for &block in direct_blocks(h) {
            let mut i = 0;
            let (mut a, mut b) = (0usize, 1usize);
            while a + b < 1 << block {
                let max_digit = ((1 << block) - 1 - a) / b;
                assert!(max_digit < 1 << fib_e_bits(block, i));
                assert!(1 << fib_drop(i) <= b);
                (a, b) = (b, a + b);
                i += 1;
            }
            assert_eq!(i, m_lim_for_b(block));
            assert!(1 << fib_drop(i) <= b);
            let steps = i + usize::from(head != 0);
            eprintln!("DIRECT h={h} head={head} block={block} steps={steps} last={b} excluded={}", a+b);
            head += block;
        }
        assert_eq!(head, h);
    }
}

// Check the actual accepted prefixes and both arithmetic operands.
// Rejected trials leave the state intact until the next restart.
#[cfg(test)]
fn check_direct(u: u64, mut y: u64, h: usize, expected: u64, ticks: usize) -> bool {
    use crate::point_add::lehmer_inv::fib_drop;
    use crate::point_add::lehmer_pl::{fib_e_bits, m_lim_for_b};
    let (mut x, mut z, mut d) = (u, 0u64, 1u64);
    let (mut head, mut parity) = (0, 0);
    for &block in direct_blocks(h) {
        let next = head + block;
        let mut s = 0;
        while y >= 1 << (h - next) {
            if s >= m_lim_for_b(block) + usize::from(head != 0) { return false; }
            let bridge = s == 0 && head != 0;
            let eb = if bridge { next } else { fib_e_bits(block, s - usize::from(head != 0)) };
            let dl = (h - head - fib_drop(s)).max(h - next + 1);
            let l = if s == 0 { h } else { (h - head - fib_drop(s - 1)).max(dl) };
            let q = x / y;
            if x >> l != 0 || y >> dl != 0 || q >> eb != 0 || z >= d
                || (bridge && d >> head != 0) || (z + q*d) >> next != 0 { return false; }
            (x, y) = (y, x % y);
            (z, d) = (d, z + q*d);
            parity ^= 1;
            s += 1;
        }
        head = next;
    }
    (x, y, z, d, parity) == (1, 0, expected, u, ticks % 2)
}

#[test]
fn direct_inverse_roundtrip() {
    use super::super::tests::put;
    use crate::point_add::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(6755);
    for h in 50..=61 {
        let mut b = B::new();
        let u = b.alloc_n(h);
        let inv = b.alloc_n(h);
        // Test the arithmetic independently of dispatch. At h=61
        // this layout takes four extra opening wires at Q710.
        let bank = b.alloc_n(match h {
            61 => 79,
            60 => 78,
            _ => 260 - 3*h,
        });
        let dirty = b.alloc_n(256 - h);
        let out = b.alloc_n(h);
        b.begin();
        direct_reciprocal(&mut b, &u, &inv, &bank, &dirty);
        let rec = b.end();
        b.play(&rec, false);
        for (&x, &y) in inv.iter().zip(&out) { b.cx(x, y); }
        b.play(&rec, true);
        b.flush_dependency();
        for op in &b.ops { op.try_validate().unwrap(); }
        for batch in 0..4 {
            let mut input = vec![0; b.width() as usize];
            for &q in &dirty { input[q.0 as usize] = rng.next(); }
            let mut expect = input.clone();
            for lane in 0..64 {
                let n = match batch {
                    0 => lane as u64 + 1,
                    1 => (1 << h) - 1 - lane as u64,
                    _ => 1 + rng.next() % ((1 << h) - 1),
                };
                let z = (p() % N::from(n)).to::<u64>();
                let (v, ticks, _) = check_gcd(n, z.min(n-z), h);
                assert!(check_direct(n, z.min(n-z), h, v, ticks));
                let m = if (z > n/2) ^ (ticks%2 == 1) { n-v } else { v };
                assert_eq!((z as u128*m as u128+1)%n as u128, 0);
                put(&mut input, &u, lane, N::from(n));
                put(&mut expect, &u, lane, N::from(n));
                put(&mut expect, &out, lane, N::from(m));
            }
            let sim = run(&b.ops, input.len(), &|q| q.copy_from_slice(&input));
            assert_eq!(sim.phase, 0);
            assert_eq!(sim.q, expect, "h={h} batch={batch}");
        }
    }
}

// Sample the mathematical checkpoint. The emitted inversion has
// its own predictor error budget. Here we isolate any further loss
// from the remainder, seed, reciprocal and cofactor tapes.
#[test]
#[ignore = "10M accepted uniform draws per emitted cap"]
fn boundary_sampling_audit() {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    std::thread::scope(|scope| {
        for cap in 710usize..=723 {
            scope.spawn(move || {
                let h=crate::point_add::lehmer_pl::ratio_boundary(cap);
                let limit=continuant_limit(h);
                let mut shake=sha3::Shake256::default();
                shake.update(b"iron-v71-q710-deep");
                shake.update(&(cap as u64).to_le_bytes());
                let mut stream=shake.finalize_xof();
                let prime=p();
                let (mut inv,mut cofactor,mut residue,mut seed,mut either)=(0,0,0,0,0);
                let (mut max_inv,mut max_prev)=(0,0);
                for _ in 0..10_000_000 {
                    let (x,prefix)=loop {
                        let mut bytes=[0u8;40];
                        stream.read(&mut bytes);
                        let x=N::from_le_slice(&bytes[..32]);
                        if x!=N::ZERO && x<prime {
                            break (x,u64::from_le_bytes(bytes[32..].try_into().unwrap())>>(64-h));
                        }
                    };
                    let (mut a,mut r)=(prime,x.min(prime-x));
                    let (mut old,mut u)=(0u64,1u64);
                    loop {
                        let (q,rem)=a.div_rem(r);
                        if q>=N::from(((1u64<<h)-old).div_ceil(u)) {break;}
                        (old,u)=(u,old+q.to::<u64>()*u);
                        (a,r)=(r,rem);
                    }
                    let large=r>=N::from(1)<<(256-h);
                    let overflow=r*N::from(prefix)>=prime;
                    let z=(prime%N::from(u)).to::<u64>();
                    let centered=z.min(u-z);
                    let (v,d,wd)=check_gcd(u,centered,h);
                    let (back,i,wi)=check_gcd(u,v,h);
                    assert_eq!((back,i),(centered,d));
                    let inv_miss=wd || wi || d>limit || (h <= 61 && !check_direct(u,centered,h,v,d));
                    let flip=(z>u/2)^(d%2==1);
                    let m=if flip {u-v} else {v};
                    assert_eq!((z as u128*m as u128+1)%u as u128,0);
                    let q=(r*N::from(m)%N::from(u)).to::<u64>();
                    let (pre,t,wide)=check_gcd(u,q.min(u-q),h);
                    let (rev,t2,wide2)=check_gcd(u,pre,h);
                    let sign=(q>u/2)^(t%2==1);
                    let recovered=if sign {u-pre} else {pre};
                    let prev_miss=wide || wide2 || t>limit || t!=t2 || rev!=q.min(u-q)
                        || recovered!=old || sign!=(2*old>=u);
                    inv+=usize::from(inv_miss);
                    cofactor+=usize::from(prev_miss);
                    residue+=usize::from(large);
                    seed+=usize::from(overflow);
                    either+=usize::from(inv_miss||prev_miss||large||overflow);
                    max_inv=max_inv.max(d);
                    max_prev=max_prev.max(t);
                }
                eprintln!("BOUND cap={cap} h={h} slots={limit} samples=10000000 inv={inv} cofactor={cofactor} residue={residue} seed={seed} either={either} max_inv={max_inv} max_prev={max_prev}");
                assert_eq!(either,0);
            });
        }
    });
}

#[test]
fn checkpoint_block_reversal() {
    use crate::point_add::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(170341);
    for h in 50..=63 {
        let ticks = continuant_limit(h);
        let mut sizes = vec![64];
        sizes.extend(vec![32; (ticks-64)/32]);
        sizes.push(ticks%32+1);
        let mut b = B::new();
        let path = b.alloc_n(ticks+2);
        let cnt = b.alloc_n(8);
        let pad = b.alloc_n(11);
        let flip = b.alloc();
        let dirty = b.alloc_n(256-h);
        reverse_blocks(&mut b, &path, &sizes, &cnt, &pad, flip, &dirty, code_depth(h));
        b.flush_dependency();
        for op in &b.ops { op.try_validate().unwrap(); }
        for batch in 0..=ticks/64 {
            let mut input = vec![0; b.width() as usize];
            for q in &dirty { input[q.0 as usize] = rng.next(); }
            let mut expected = input.clone();
            for lane in 0..64 {
                let blanks = (batch*64+lane).min(ticks);
                let mut left = ticks-blanks;
                let mut words = Vec::new();
                while left > 0 {
                    let depth = rng.next() as usize % (code_depth(h).min((left-1)/2)+1);
                    let mut word = Vec::new();
                    for _ in 0..depth {
                        word.extend([1u64, rng.next() & 1]);
                    }
                    word.push(0);
                    left -= word.len();
                    words.push(word);
                }
                let mut start = 0;
                let size = *sizes.iter().find(|&&n| {
                    if start+n > blanks { return true; }
                    start += n;
                    false
                }).unwrap();
                let marker = start+size-1-(blanks-start);
                let place = |q: &mut [u64], words: &[Vec<u64>]| {
                    q[marker] |= 1 << lane;
                    let slots = (start..marker).chain(start+size..=ticks);
                    for (i,&bit) in slots.zip(words.iter().flatten()) {
                        q[i] |= bit << lane;
                    }
                };
                place(&mut input, &words);
                words.reverse();
                place(&mut expected, &words);
                expected[flip.0 as usize] |= (words.len() as u64 & 1) << lane;
            }
            let sim = run(&b.ops, input.len(), &|q| q.copy_from_slice(&input));
            assert_eq!(sim.q, expected, "h={h}, batch={batch}");
            assert_eq!(sim.phase, 0);
        }
    }
}
