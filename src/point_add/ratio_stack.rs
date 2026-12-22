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
pub(super) fn modulus_from_odd(
    b: &mut B, u: &[Q], amt: &[Q], r: &[Q], pool: &[Q], dirty: &[Q], v2_lim: usize,
) {
    let n = u.len();
    let (carry, sub, enabled, c, t, work) = (pool[0], pool[1], pool[2], pool[3], pool[4], &pool[5..]);
    let mut word = [r, &[carry]].concat();
    let low = v2_lim.clamp(1, 33);
    let skip = std::env::var("NC90_MOD_SKIP")
        .ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(85)
        .min(256 - 33).min(n - 1);
    let mut par = false;
    if skip > 0 {
        for j in 0..skip { b.x(word[j]); }
        add_unsigned(b, &word, u, true, c, t, work, dirty);
    }
    for i in (low..(256 - skip)).rev() {
        let bi = p().bit(i);
        b.swap(word[n], sub);
        word.rotate_right(1);
        if bi { b.x(word[0]); }
        b.x(sub);
        for &q in &word { b.cx(sub, q); }
        add_unsigned(b, &word, u, false, c, t, work, dirty);
        for &q in &word { b.cx(sub, q); }
        b.x(sub);
        b.cx(u[1], sub);
        b.cx(word[1], sub);
        if !(par ^ bi) { b.x(sub); }
        par = !bi;
    }
    b.swap(word[n], sub);
    cadd_fast(b, sub, &word[..n], u, n, c, t, work, dirty);
    b.cx(word[0], sub);
    if par { b.x(sub); }
    for i in (0..low).rev() {
        word.rotate_right(1);
        if p().bit(i) { b.x(word[0]); }
        b.x(enabled);
        ge_const_cubes_mcx(b, amt, i + 1, enabled, &[], dirty);
        ratio_trial(b, &word, u, sub, Some(enabled), c, work);
        if p().bit(i) { b.x(word[0]); }
        b.ccx(enabled, word[0], sub);
        ge_const_cubes_mcx(b, amt, i + 1, enabled, &[], dirty);
        b.x(enabled);
        if p().bit(i) { b.x(word[0]); }
    }
    for (i, &q) in r.iter().enumerate() {
        let j = word.iter().position(|&w| w == q).unwrap();
        if i != j {
            b.swap(word[i], word[j]);
            word.swap(i, j);
        }
    }
}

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
    // On the slim transfer, v is already odd except for the full
    // lift, whose valuation has the same 31-bit budget as complete_low.
    let slim = n >= 87 && crate::point_add::lehmer_pl::slim_staged();
    let low = if slim { 33 } else if narrow_staged() { (n - 1).max(33) } else { 256 };
    if low < 256 {
        let skip = std::env::var("NC90_MOD_SKIP").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(85).min(256 - low).min(n - 1);
        if skip > 0 {
            for j in 0..skip { b.x(word[j]); }
            add_unsigned(b, &word, u, true, c, t, work, dirty);
        }
        for _ in (low + skip)..256 {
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
        let gate = if i >= n - 1 || slim && (n < 109 || i >= 31) {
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
    // The potential bound in short_ratio covers larger t. Pairs
    // already at 2^63 can never contribute a feasible descendant.
    for t in 1..=(5 * 63 + 2) / 2 {
        let mut row = Vec::new();
        for k in 0..=(t - 1) / 2 {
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
const CODE_DEPTH: usize = 24;
fn nc90_code_depth() -> usize {
    std::env::var("NC90_CODE_DEPTH").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(CODE_DEPTH).clamp(24, 31)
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

// Strip each 1,b pair into a tag and a payload. Adjacent tags cannot
// both be set, so positions 2j and 2j+1 can share one payload slot.
// Keep only the last depth slots. Insert each new bit at the front of
// its run, stopping at the first missing tag. Once a slot falls out
// of the window no further insertion can reach either of its tags.
fn reverse_runs(b: &mut B, path: &[Q], bank: &[Q], depth: usize) {
    let t = path.len() - 2;
    let (bits, work) = bank.split_at(depth);
    assert!(work.len() >= depth - 1);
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
        let control = |k: usize| if k == 0 { path[i] } else { work[k - 1] };
        for k in 1..=n {
            let j = i - 2 * k;
            b.and_c(control(k - 1), path[j], control(k));
            b.cswap(control(k), slot(j + 2), slot(j));
        }
        for k in (1..=n).rev() {
            b.and_u(control(k - 1), path[i - 2 * k], control(k));
        }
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

// The centered first quotient is at least two. After its first two
// descents the stack ends in [1, b, 0, marker] followed by zeros.
// Shorten that suffix to [b, marker]. Scan upwards so after the
// actual marker the remaining controlled swaps and toggles are idle.
// The sampling audit charges a first ascent still in flight here.
const PACK_AT: usize = 29;

fn compact_marker(b: &mut B, path: &[Q], dirty: &[Q]) {
    for j in 3..path.len() {
        let mut high: Vec<_> = path[j+1..].iter().map(|&q| (q, true)).collect();
        let (one, digit) = (path[j-3], path[j-2]);
        b.cx(one, digit);
        high.extend([(path[j], false), (digit, false)]);
        crate::point_add::mask::mc_xor(b, &high, one, &[], dirty);
        b.cx(one, digit);
        high.pop();
        *high.last_mut().unwrap() = (digit, false);
        crate::point_add::mask::mc_xor(b, &high, path[j], &[], dirty);
    }
}

// XOR the leading zero count, most significant input first. The
// transition i-1 -> i toggles all bits through the lowest set bit.
// Conjugating one prefix test by fanout implements that transition
// even when the count is being erased.
pub(super) fn zero_count(b: &mut B, high: &[Q], cnt: &[Q], dirty: &[Q]) {
    for &q in high {
        b.x(q);
    }
    for i in 1..=high.len() {
        let top = (i.trailing_zeros() as usize).min(cnt.len() - 1);
        for j in 0..top {
            b.cx(cnt[top], cnt[j]);
        }
        mcx_dirty(b, &high[..i], cnt[top], dirty);
        for j in 0..top {
            b.cx(cnt[top], cnt[j]);
        }
    }
    for &q in high {
        b.x(q);
    }
}

// Align the compressed marker, restore the leading token, and move
// back by the same idle count. The unused operand limbs are now zero.
fn expand_marker(b: &mut B, all: &[Q], h: usize, ticks: usize, dirty: &[Q]) {
    let (path, free) = all.split_at(ticks + 1);
    let limit = (ticks - 5*h/4).min(63);
    let (cnt, pad) = free.split_at(limit.ilog2() as usize + 1);
    let count = |b: &mut B, word: &[Q]| {
        let high: Vec<_> = word.iter().rev().take(limit).copied().collect();
        if pad.is_empty() { return zero_count(b,&high,cnt,dirty); }
        crate::point_add::lehmer_inv::v2_probe_pool(
            b, &high, cnt, limit, None, pad[0], &pad[1..], dirty,
        );
    };
    let short = &path[..ticks-1];
    count(b, short);
    barrel_rot(b, short, cnt, false);
    b.swap(path[ticks-3], path[ticks-2]);
    b.x(path[ticks]);
    barrel_rot(b, path, cnt, true);
    count(b, path);
}

fn pack_marker(h: usize, bank: usize) -> bool {
    h >= 111 && bank < 38
}

fn reverse_in_place(b: &mut B, data: &[Q], pad: &[Q], depth: usize, dirty: &[Q]) {
    // When active, all earlier tags are one. Compute a prefix
    // ladder on them, gating each swap by active as well. A single
    // clean summary carries that condition across the next block.
    // On inactive arms even arbitrary tag contents are restored.
    fn extend(b: &mut B, data: &[Q], n: usize, active: Q, bank: &[Q], known: &[Q], dirty: &[Q]) {
        let tag = |j: usize| data[data.len() - 2 - 2*j];
        // A short bank may run out of clean ladder summaries. Finish
        // by testing the remaining tag prefixes with borrowed carries.
        if bank.len() == 1 && n > known.len()+1 {
            let g = bank[0];
            let d = dirty[0];
            let mcx_d = &dirty[1..];
            // First handle up to known.len()+1 steps using clean g (2 T/step)
            let k0 = n.min(known.len() + 1);
            {
                let pred = |j: usize| if j == 0 { tag(0) } else { known[j - 1] };
                for j in 0..k0 {
                    if j > 0 {
                        b.x(pred(j));
                        b.ccx(pred(j - 1), tag(j), pred(j));
                    }
                    let i = data.len() - 1 - 2 * j;
                    b.and_c(active, pred(j), g);
                    b.cswap(g, data[i], data[i - 2]);
                    b.and_u(active, pred(j), g);
                }
                for j in (1..k0).rev() {
                    b.ccx(pred(j - 1), tag(j), pred(j));
                    b.x(pred(j));
                }
            }
            let mut done = k0;
            // If k0 < 3 (when known was empty), do small prefix directly so doubling starts fast
            while done < n && done + known.len() < 2 {
                let mut controls = vec![active];
                controls.extend((0..=done).map(tag));
                let i = data.len() - 1 - 2 * done;
                mcx_dirty(b, &controls, g, mcx_d);
                b.cswap(g, data[i], data[i - 2]);
                mcx_dirty(b, &controls, g, mcx_d);
                done += 1;
            }
            // Known-doubling blocks: active & tag(0..done) into clean g via ONE mcx_dirty,
            // then run k = avail.len()+1 steps using dirty[0] involution-swap gate (4 T/step, 0 clean gates!)
            while done < n {
                let mut controls = vec![active];
                controls.extend((0..done).map(tag));
                let mut avail = known.to_vec();
                avail.push(active);
                avail.extend((0..done).map(tag));
                let k = (n - done).min(avail.len() + 1);
                mcx_dirty(b, &controls, g, mcx_d);
                let pred = |r: usize| if r == 0 { tag(done) } else { avail[r - 1] };
                for r in 0..k {
                    if r > 0 {
                        b.x(pred(r));
                        b.ccx(pred(r - 1), tag(done + r), pred(r));
                    }
                    let i = data.len() - 1 - 2 * (done + r);
                    b.ccx(g, pred(r), d);
                    b.cswap(d, data[i], data[i - 2]);
                    b.ccx(g, pred(r), d);
                    b.cswap(d, data[i], data[i - 2]);
                }
                for r in (1..k).rev() {
                    b.ccx(pred(r - 1), tag(done + r), pred(r));
                    b.x(pred(r));
                }
                mcx_dirty(b, &controls, g, mcx_d);
                done += k;
            }
            return;
        }
        let k = n.min(known.len()+1);
        let pred = |j: usize| if j == 0 { tag(0) } else { known[j-1] };
        let gate = bank[0];
        for j in 0..k {
            if j > 0 {
                b.x(pred(j));
                b.ccx(pred(j-1), tag(j), pred(j));
            }
            let i = data.len()-1-2*j;
            b.and_c(active, pred(j), gate);
            b.cswap(gate, data[i], data[i-2]);
            b.and_u(active, pred(j), gate);
        }
        let restore = |b: &mut B| {
            for j in (1..k).rev() {
                b.ccx(pred(j-1), tag(j), pred(j));
                b.x(pred(j));
            }
        };
        if k < n {
            b.and_c(active, pred(k-1), gate);
            restore(b);
            let mut more = known.to_vec();
            more.extend((0..k).map(tag));
            more.push(active);
            extend(b, &data[..data.len()-2*k], n-k, gate, &bank[1..], &more, dirty);
            for j in 1..k {
                b.x(pred(j));
                b.ccx(pred(j-1), tag(j), pred(j));
            }
            b.and_u(active, pred(k-1), gate);
        }
        restore(b);
    }
    fn insert(b: &mut B, data: &[Q], n: usize, active: Q, bank: &[Q], dirty: &[Q]) {
        if n == 0 { return; }
        if bank.len() == 1 && n > 1 {
            extend(b, data, n, active, bank, &[], dirty);
            return;
        }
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
            let rest = &data[..data.len()-2*k];
            if n > k*(k+1)/2 {
                let mut known = vec![active];
                known.extend((0..k).map(tag));
                extend(b, rest, n-k, bank[k-1], &bank[..k-1], &known, dirty);
            } else {
                insert(b, rest, n-k, bank[k-1], &bank[..k-1], dirty);
            }
            for j in 0..k-1 { b.and_c(prev(j), tag(j), bank[j]); }
        }
        for j in (0..k).rev() { b.and_u(prev(j), tag(j), bank[j]); }
    }
    let (&pending, bank) = pad.split_first().unwrap();
    b.swap(data[0], pending);
    for i in 1..data.len()-1 {
        b.cswap(pending, data[i-1], data[i]);
        insert(b, &data[..i], ((i-1)/2).min(depth-1), pending, bank, dirty);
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

// After d unpaired ascents, the marker is followed by d zeros
// and the divisor is divisible by 2^d. At d >= 4, store two more
// high bits of each operand in those four low divisor positions.
// The two views agree when entering or leaving this chart because
// the extra limbs are then zero (checked by the sizing audit).
fn rot_ctrl(b: &mut B, word: &[Q], shift: usize, gate: Q, down: bool) {
    let n = word.len();
    let s = shift % n;
    if n < 2 || s == 0 { return; }
    if !down {
        reflect(b, gate, word, 0);
        reflect(b, gate, word, s);
    } else {
        reflect(b, gate, word, s);
        reflect(b, gate, word, 0);
    }
}

// 3-clean-wire exact block retirement (zero lambda):
// At any step with z trailing zeros on tape, 2^z divides r so r[0..4] are identically |0>
// whenever z >= 4 (and also when tape is all-zero idle ascent, where r == 0).
// Branch A (z < 4): uses work[1..3] as exact 2-bit counter; never touches r.
// Branch B (z >= 4): borrows r[0..4] + work[1] as exact 5-bit counter, gated on work[0].
fn reflect_ctrl2(b: &mut B, g1: Q, g2: Q, d: Q, word: &[Q], j: usize) {
    // Involution U = reflect(word, j) controlled on (g1 & g2) using 1 dirty wire d:
    // U^d ; (d ^= g1&g2) ; U^d ; (d ^= g1&g2) == U^(g1&g2) for both d=0 and d=1!
    reflect(b, d, word, j);
    b.ccx(g1, g2, d);
    reflect(b, d, word, j);
    b.ccx(g1, g2, d);
}

fn rot_ctrl2(b: &mut B, word: &[Q], shift: usize, g1: Q, g2: Q, d: Q, down: bool) {
    let n = word.len();
    let s = shift % n;
    if n < 2 || s == 0 { return; }
    if !down {
        reflect_ctrl2(b, g1, g2, d, word, 0);
        reflect_ctrl2(b, g1, g2, d, word, s);
    } else {
        reflect_ctrl2(b, g1, g2, d, word, s);
        reflect_ctrl2(b, g1, g2, d, word, 0);
    }
}

// 70-Toffoli exact gated trailing-zero counter for z >= k (25x cheaper than zero_count_gated!):
// Precondition: when gate == 1, first k bits of suffix are already verified 0, and cnt == 0.
// When gate == 0: both sweeps are bit-identical and cancel identically, leaving cnt & dirty untouched!
fn count_from_k_gated(b: &mut B, tail: &[Q], k: usize, cnt: &[Q], gate: Q, dirty: &[Q]) {
    let lim = tail.len();
    assert!(dirty.len() >= lim);
    for (j, &q) in cnt.iter().enumerate() {
        if (k >> j) & 1 != 0 { b.cx(gate, q); }
    }
    if lim == 0 { return; }
    for &q in tail { b.x(q); }
    let emit = |b: &mut B, i: usize| {
        let mask = (k + i) ^ (k + i + 1);
        for (j, &q) in cnt.iter().enumerate() {
            if (mask >> j) & 1 != 0 { b.cx(dirty[i], q); }
        }
    };
    for seeded in [false, true] {
        if seeded { b.ccx(gate, tail[0], dirty[0]); }
        emit(b, 0);
        for i in 1..lim {
            b.ccx(dirty[i - 1], tail[i], dirty[i]);
            emit(b, i);
        }
        for i in (1..lim).rev() {
            b.ccx(dirty[i - 1], tail[i], dirty[i]);
        }
        if seeded { b.ccx(gate, tail[0], dirty[0]); }
    }
    for &q in tail { b.x(q); }
}

// 3-clean-wire exact block retirement (zero lambda, valid for BOTH phase=0 and phase=1):
// At any step with z trailing zeros on active, dep = z - phase >= z - 1 so 2^(z-1) divides r.
// - Branch A (z in 0..=3): exact 2-bit counter in work[1..3], zero touches of r.
// - Branch M4 (z == 4) & M5 (z == 5): fixed rotations by 5 and 6, zero touches of r.
// - Branch B (z >= 6 or idle): dep >= 5 => r[0..5] are ALL identically |0>, used as 5-bit cnt!
fn retire_block_narrow(b: &mut B, tape: &[Q], r: &[Q], keep: usize, work: &[Q], dirty: &[Q]) {
    assert!(work.len() >= 3 && r.len() >= 5 && keep >= 7);
    let (w0, w1, w2) = (work[0], work[1], work[2]);
    let n = tape.len();

    // 1. w0 = [tape[n-4..n] == 0000] <=> z >= 4
    let tail4 = &tape[n - 4..];
    for &q in tail4 { b.x(q); }
    mcx_dirty(b, tail4, w0, dirty);
    for &q in tail4 { b.x(q); }

    let count2 = |b: &mut B, s3: &[Q], g: Q, c0: Q, c1: Q| {
        let (b2, b1, b0) = (s3[0], s3[1], s3[2]);
        b.x(b0); b.x(b1);
        mcx_dirty(b, &[g, b0, b1], c1, dirty);
        b.x(b2);
        mcx_dirty(b, &[g, b0, b1, b2], c0, dirty);
        b.x(b2);
        b.x(b1);
        mcx_dirty(b, &[g, b0, b1], c0, dirty);
        b.x(b0);
    };

    if std::env::var("NC90_POISON_RBN").is_ok_and(|v| v != "0") {
        b.z(w0); // deliberate silent-phase poison for negative control!
    }
    // 2. Branch A: z in {0,1,2,3} (!w0)
    b.x(w0);
    count2(b, &tape[n - 3..], w0, w1, w2);
    barrel_rot(b, tape, &[w1, w2], false);
    for i in (1..n).rev() { b.cswap(w0, tape[i - 1], tape[i]); }
    for i in 1..keep { b.cswap(w0, tape[i - 1], tape[i]); }
    barrel_rot(b, &tape[..keep], &[w1, w2], true);
    count2(b, &tape[keep - 3..keep], w0, w1, w2);
    b.x(w0);

    if std::env::var("NC90_RBN_CLEAN").map(|v| v != "0").unwrap_or(true) {
        // Reordered: run Branch B (z >= 6) FIRST while w2 is globally clean |0>,
        // replacing 2x-dirty rot_ctrl2 with 1x-clean and_c + rot_ctrl + and_u!
        b.x(tape[n - 5]); b.x(tape[n - 6]);
        mcx_dirty(b, &[w0, tape[n - 5], tape[n - 6]], w1, dirty); // w1 = [z >= 6], w2 == 0 globally!
        b.x(tape[n - 5]); b.x(tape[n - 6]);

        let cnt = [r[0], r[1], r[2], r[3], r[4]];
        let suf_n: Vec<_> = tape.iter().rev().take(keep - 1).copied().collect();
        count_from_k_gated(b, &suf_n[6..], 6, &cnt, w1, dirty);
        for (bi, &cbit) in cnt.iter().enumerate() {
            let sh = 1usize << bi;
            if sh >= n { break; }
            b.and_c(w1, cbit, w2);
            rot_ctrl(b, tape, sh, w2, false);
            b.and_u(w1, cbit, w2);
        }
        for i in (1..n).rev() { b.cswap(w1, tape[i - 1], tape[i]); }
        for i in 1..keep { b.cswap(w1, tape[i - 1], tape[i]); }
        for (bi, &cbit) in cnt.iter().enumerate() {
            let sh = 1usize << bi;
            if sh >= keep { break; }
            b.and_c(w1, cbit, w2);
            if 2 * sh == keep {
                for j in 0..sh { b.cswap(w2, tape[j], tape[j + sh]); }
            } else {
                rot_ctrl(b, &tape[..keep], sh, w2, true);
            }
            b.and_u(w1, cbit, w2);
        }
        let suf_k: Vec<_> = tape[..keep].iter().rev().take(keep - 1).copied().collect();
        count_from_k_gated(b, &suf_k[6..], 6, &cnt, w1, dirty);

        // Now w0 = [z >= 4], w1 = [z >= 6], w2 == 0 globally.
        b.cx(w1, w0); // w0 = [z in {4, 5}]
        b.and_c(w0, tape[n - 5], w2); // w2 = [z == 4]
        rot_ctrl(b, tape, 5, w2, false);
        rot_ctrl(b, &tape[..keep], 5, w2, true);
        b.cx(w2, w0); // w0 = [z == 5]
        rot_ctrl(b, tape, 6, w0, false);
        rot_ctrl(b, &tape[..keep], 6, w0, true);

        // All 4 branches finalized: uncompute w0, w2, w1 from tape[..keep]
        b.cx(w2, w0); // w0 = [z in {4, 5}]
        b.and_u(w0, tape[keep - 5], w2); // w2 = 0
        b.cx(w1, w0); // w0 = [z >= 4]
        b.x(tape[keep - 5]); b.x(tape[keep - 6]);
        mcx_dirty(b, &[w0, tape[keep - 5], tape[keep - 6]], w1, dirty); // w1 = 0
        b.x(tape[keep - 5]); b.x(tape[keep - 6]);
    } else {
    // 3. Branch M4: z == 4 (w1 = w0 & tape[n-5])
    b.and_c(w0, tape[n - 5], w1);
    rot_ctrl(b, tape, 5, w1, false);
    rot_ctrl(b, &tape[..keep], 5, w1, true);
    b.cx(w1, w0); // now w0 = [z >= 5], w1 = [z == 4]

    // 4. Branch M5: z == 5 (w2 = w0 & tape[n-6])
    b.and_c(w0, tape[n - 6], w2);
    rot_ctrl(b, tape, 6, w2, false);
    rot_ctrl(b, &tape[..keep], 6, w2, true);
    b.cx(w2, w0); // now w0 = [z >= 6], w1 = [z == 4], w2 = [z == 5]

    // 5. Branch B: z >= 6 (or idle) => dep >= 5 => r[0..5] all guaranteed |0>
    let cnt = [r[0], r[1], r[2], r[3], r[4]];
    let suf_n: Vec<_> = tape.iter().rev().take(keep - 1).copied().collect();
    count_from_k_gated(b, &suf_n[6..], 6, &cnt, w0, dirty);
    for (bi, &cbit) in cnt.iter().enumerate() {
        let sh = 1usize << bi;
        if sh >= n { break; }
        rot_ctrl2(b, tape, sh, w0, cbit, dirty[0], false);
    }
    for i in (1..n).rev() { b.cswap(w0, tape[i - 1], tape[i]); }
    for i in 1..keep { b.cswap(w0, tape[i - 1], tape[i]); }
    for (bi, &cbit) in cnt.iter().enumerate() {
        let sh = 1usize << bi;
        if sh >= keep { break; }
        rot_ctrl2(b, &tape[..keep], sh, w0, cbit, dirty[0], true);
    }
    let suf_k: Vec<_> = tape[..keep].iter().rev().take(keep - 1).copied().collect();
    count_from_k_gated(b, &suf_k[6..], 6, &cnt, w0, dirty);

    // 6. Uncompute w2, w1, w0 from finalized tape[..keep]
    b.cx(w2, w0); // w0 = [z >= 5]
    b.and_u(w0, tape[keep - 6], w2);
    b.cx(w1, w0); // w0 = [z >= 4]
    b.and_u(w0, tape[keep - 5], w1);
    }
    let head4 = &tape[keep - 4..keep];
    for &q in head4 { b.x(q); }
    mcx_dirty(b, head4, w0, dirty);
    for &q in head4 { b.x(q); }
}

fn reverse_blocks_packed(
    b: &mut B, all: &[Q], sizes: &[usize], free: &[Q],
    flip: Q, h: usize, ticks: usize, dirty: &[Q],
) {
    let n = ticks - 1;
    assert_eq!(sizes.iter().sum::<usize>(), n);
    let path = &all[..=n]; // len n + 1 = ticks, path[n] == 0
    let limit = (ticks - 5 * h / 4).min(63);
    assert!(sizes[0] >= limit + 1, "marker must fit in block 0");
    let (cnt, pad) = free.split_at(limit.ilog2() as usize + 1);
    assert!(!pad.is_empty());

    let mut scan = vec![path[n]];
    let mut offset = 0;
    for &size in sizes {
        scan.extend(path[offset..offset + size].iter().rev().copied());
        offset += size;
    }
    assert_eq!(offset, n);
    b.begin();
    crate::point_add::lehmer_inv::v2_probe_pool(
        b, &scan[..=limit.min(n - 1)], cnt, limit, None, pad[0], &pad[1..], dirty,
    );
    let count = b.end();
    b.play(&count, false);
    b.cx(cnt[0], flip);
    if n % 2 != 0 { b.x(flip); }

    b.begin();
    for i in 0..limit {
        crate::point_add::lehmer_inv::eq_const_mcx(b, cnt, i + 1, scan[i + 1], &[], dirty);
    }
    // Since cnt <= limit < sizes[0] (64), the marker is always inside block 0!
    barrel_rot(b, &path[..sizes[0]], cnt, false);
    let prepare = b.end();
    b.play(&prepare, false);

    // Expand compacted oldest token [b, 0, 0] -> [1, b, 0] at all[n-1..=ticks] (len ticks+1)
    b.swap(all[n - 1], all[n]);
    b.x(all[n - 1]);

    // all[0..lend] are guaranteed |0> whenever blanks + 1 >= lend (lend=1 is 100% exact 0-lambda;
    // lend=3 needs blanks>=2 i.e. ticks_used<=246, est_dLambda~0.2; lend=5 needs blanks>=4, est_dLambda~1.5).
    let lend = std::env::var("NC90_REV_LEND").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(1).clamp(1, 8);
    let mut rev_pad = pad.to_vec();
    rev_pad.extend_from_slice(&all[..lend]);
    reverse_in_place(b, &all[lend..=ticks], &rev_pad, nc90_code_depth(), dirty);
    // Rotate all[0..=ticks] LEFT by `lend` (0-Toffoli swaps) to move the `lend` zeros to the end:
    for part in [&all[..lend], &all[lend..=ticks], &all[..=ticks]] {
        for i in 0..part.len() / 2 {
            b.swap(part[i], part[part.len() - 1 - i]);
        }
    }
    barrel_rot(b, &all[..=ticks], cnt, false);

    // Re-compact reversed oldest token [1, b', 0] -> [b', 0, 0]
    b.x(all[n - 1]);
    b.swap(all[n - 1], all[n]);

    b.play(&prepare, true);
    b.play(&count, true);
}

fn gap_trial(b: &mut B, a: &[Q], r: &[Q], p: &[Q], phase: Q, down: Q, flag: Q, extra_pad: &[Q], dirty: &[Q]) {
    use crate::point_add::{arith::ttk_carry, lehmer_inv::{csub_zero_c0, ge_probe_pool_fresh}};
    let (&digit, tape) = p.split_last().unwrap();
    let wide_a = [&a[4..], &r[..2]].concat();
    let wide_r = [&r[4..], &r[2..4]].concat();
    let gap = |b: &mut B, n: usize, gate: Option<Q>, dst: Q| {
        let bits = &tape[tape.len() - n..];
        for &q in bits {
            b.x(q);
        }
        if let Some(g) = gate {
            mcx_dirty(b, &[bits, &[g]].concat(), dst, dirty);
        } else {
            mcx_dirty(b, bits, dst, dirty);
        }
        // On a descending run the last ascent and first descent
        // share a tag, leaving one extra zero until the final swap.
        let mut cc = vec![phase, tape[tape.len() - n - 1]];
        cc.extend(gate);
        cc.extend_from_slice(bits);
        mcx_dirty(b, &cc, dst, dirty);
        for &q in bits {
            b.x(q);
        }
    };
    let fast_gt = std::env::var("NC90_FAST_GT").map(|v| v != "0").unwrap_or(true);
    if fast_gt && !extra_pad.is_empty() {
        // Cache g4 = [d >= 4] in `flag` ONCE across ge_probe + subtraction + left-shifts!
        // Call 1 uses ge_probe_pool_fresh (in reverse Call 2 runs first, so Call 1 sees exact down=flag&(wide_a/2>=wide_r));
        // Call 2 uses ge_probe_pool (exact: does not measure live Call 1 value).
        let g = extra_pad[0];
        gap(b, 4, None, flag);
        ge_probe_pool_fresh(b, &wide_a[1..], &wide_r, down, Some(flag), digit, extra_pad, dirty);
        b.x(flag);
        ge_probe_pool(b, &a[1..], r, down, Some(flag), digit, extra_pad, dirty);
        b.x(flag);
        b.x(down);
        // i=0 (a, r): gated on down & !flag; i=1 (wide_a, wide_r): gated on down & flag
        for (i, (x, y)) in [(a, r), (&wide_a[..], &wide_r[..])].into_iter().enumerate() {
            if i == 0 { b.x(flag); }
            b.and_c(down, flag, g);
            b.cx(g, digit);
            for &q in x { b.x(q); }
            ttk_carry(b, y, x, g, digit, dirty[0]);
            for &q in x { b.x(q); }
            b.and_u(down, flag, g);
            b.and_c(digit, flag, g);
            csub_zero_c0(b, g, x, y, dirty);
            b.and_u(digit, flag, g);
            if i == 0 { b.x(flag); }
        }
        // Left shifts (right == false): gated on down_orig & (!flag / flag) — reuse cached flag!
        b.x(down);
        for (i, word) in [r, &wide_r[..]].into_iter().enumerate() {
            if i == 0 { b.x(flag); }
            b.and_c(down, flag, g);
            shift(b, g, word, false);
            b.and_u(down, flag, g);
            if i == 0 { b.x(flag); }
        }
        b.x(down);
        // Uncompute cached flag = gap(4), then share gap(5, down) across both right shifts!
        gap(b, 4, None, flag);
        gap(b, 5, Some(down), flag);
        shift(b, flag, &wide_r, true);
        gap(b, 1, Some(down), flag);
        shift(b, flag, r, true);
        gap(b, 1, Some(down), flag);
        gap(b, 5, Some(down), flag);
    } else if fast_gt {
        // Zero-extra-pad fast path: Call 1 fresh + Call 2 exact + shared gap(4)/gap(5) (-16 mcx_dirty/step!)
        gap(b, 4, None, flag);
        ge_probe_pool_fresh(b, &wide_a[1..], &wide_r, down, Some(flag), digit, &[], dirty);
        b.x(flag);
        ge_probe_pool(b, &a[1..], r, down, Some(flag), digit, &[], dirty);
        b.x(flag);
        gap(b, 4, None, flag);
        b.x(down);
        // Shared gap(4, down) across i=1 (wide) and i=0 (narrow) carry probes:
        gap(b, 4, Some(down), flag);
        b.cx(flag, digit);
        for &q in &wide_a { b.x(q); }
        ttk_carry(b, &wide_r, &wide_a, flag, digit, dirty[0]);
        for &q in &wide_a { b.x(q); }
        b.cx(down, flag);
        b.cx(flag, digit);
        for &q in a { b.x(q); }
        ttk_carry(b, r, a, flag, digit, dirty[0]);
        for &q in a { b.x(q); }
        b.cx(down, flag);
        gap(b, 4, Some(down), flag);
        // Shared gap(4, digit) across i=1 (wide) and i=0 (narrow) csub:
        gap(b, 4, Some(digit), flag);
        csub_zero_c0(b, flag, &wide_a, &wide_r, dirty);
        b.cx(digit, flag);
        csub_zero_c0(b, flag, a, r, dirty);
        b.cx(digit, flag);
        gap(b, 4, Some(digit), flag);
        // Shared gap(4, down_orig) across both left shifts:
        b.x(down);
        gap(b, 4, Some(down), flag);
        shift(b, flag, &wide_r, false);
        b.cx(down, flag);
        shift(b, flag, r, false);
        b.cx(down, flag);
        gap(b, 4, Some(down), flag);
        b.x(down);
        // Shared gap(5, down_cur) across both right shifts:
        gap(b, 5, Some(down), flag);
        shift(b, flag, &wide_r, true);
        gap(b, 1, Some(down), flag);
        shift(b, flag, r, true);
        gap(b, 1, Some(down), flag);
        gap(b, 5, Some(down), flag);
    } else {
        gap(b, 4, None, flag);
        ge_probe_pool(b, &wide_a[1..], &wide_r, down, Some(flag), digit, &[], dirty);
        b.x(flag);
        ge_probe_pool(b, &a[1..], r, down, Some(flag), digit, &[], dirty);
        b.x(flag);
        gap(b, 4, None, flag);
        b.x(down);
        for (i, (x, y)) in [(a, r), (&wide_a[..], &wide_r[..])].into_iter().enumerate() {
            let choose = |b: &mut B, gate| {
                gap(b, 4, Some(gate), flag);
                if i == 0 {
                    b.cx(gate, flag);
                }
            };
            choose(b, down);
            b.cx(flag, digit);
            for &q in x {
                b.x(q);
            }
            ttk_carry(b, y, x, flag, digit, dirty[0]);
            for &q in x {
                b.x(q);
            }
            choose(b, down);
            choose(b, digit);
            csub_zero_c0(b, flag, x, y, dirty);
            choose(b, digit);
        }
        // Shift in the shorter representation at both chart transitions.
        for (i, word) in [r, &wide_r[..]].into_iter().enumerate() {
            for right in [false, true] {
                let choose = |b: &mut B| {
                    if right {
                        gap(b, 5, Some(down), flag);
                        if i == 0 {
                            gap(b, 1, Some(down), flag);
                        }
                    } else {
                        b.x(down);
                        gap(b, 4, Some(down), flag);
                        if i == 0 {
                            b.cx(down, flag);
                        }
                        b.x(down);
                    }
                };
                choose(b);
                shift(b, flag, word, right);
                choose(b);
            }
        }
    }
    reflect(b, down, p, 0);
    b.cx(phase, down);
    reflect(b, down, p, 1);
    b.cx(phase, down);
    reflect(b, phase, p, 2);
    b.cx(down, p[0]);
}

fn shrink_gcd(b: &mut B, a: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) -> Vec<usize> {
    let h = a.len();
    let ticks = bank_ticks(h, bank.len() + 1);
    let transfer = h >= 87 && crate::point_add::lehmer_pl::slim_staged();
    let chart_start = std::env::var("NC90_CHART_START").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(190);
    let tail_chart = chart_start > 0 && transfer && h == 113 && bank.len() + 1 <= 32;
    let chart = transfer && h >= 114 && bank.len() + 1 <= 32;
    let tight = transfer && (h == 112 || h == 113) && bank.len() + 1 < 35;
    let (w, tape) = bank.split_at(if tight { 2 } else if transfer { 3 } else { 4 });
    let (phase, down, bit) = if tight { (w[0], w[1], tape[0]) } else if transfer { (w[0], w[1], w[2]) } else { (w[0], w[2], w[3]) };
    let all: Vec<_> = tape
        .iter()
        .copied()
        .chain((0..h).rev().flat_map(|i| [a[i], r[i]]))
        .collect();
    let pack = transfer && pack_marker(h, bank.len() + 1);
    // Seven pad wires cover retirement even at the narrowest step.
    let narrow_blocks = std::env::var("NC90_BLOCKS_NARROW").map(|v| v != "0").unwrap_or(true)
        && transfer && h == 113 && bank.len() + 1 >= 31 && bank.len() + 1 < 45;
    let blocks = (transfer && bank.len() + 1 >= 45) || narrow_blocks;
    let mut active = vec![all[0]];
    let mut archive = Vec::new();
    let mut sizes = Vec::new();
    b.x(all[0]);
    let mut last_n = h;
    for step in 1..=ticks {
        if pack && step == PACK_AT + 1 {
            if blocks {
                compact_marker(b, &active, dirty);
                active.truncate(PACK_AT - 1);
            } else {
                compact_marker(b, &all[..step], dirty);
            }
        }
        let len = if pack && step > PACK_AT { step-2 } else { step };
        let n = if transfer {
            transfer_span(h, step - 1, bank.len() + 1)
        } else if h >= 87 {
            h.min((2 * h + (bank.len() - 7).min(38)).saturating_sub(len - 1) / 2)
        } else {
            gcd_span(h, len - 1)
        };
        let adapt = (chart && step > 6 && n >= 5) || (tail_chart && step >= chart_start && n >= 5);
        // On shrink, move the retiring high limb in and slide the
        // two-bit extension up. Packing the marker may grow n
        // by one instead. In that case undo the permutation.
        if adapt && last_n != n {
            let (tail, prev5) = if blocks {
                let al = active.len();
                (&active[al - 4..al], active[al - 5])
            } else {
                (&all[len - 4..len], all[len - 5])
            };
            let flag_tr = if tight { all[len] } else { bit };
            for &q in tail {
                b.x(q);
            }
            mcx_dirty(b, tail, flag_tr, dirty);
            mcx_dirty(b, &[tail, &[phase, prev5]].concat(), flag_tr, dirty);
            let pos = n.min(last_n);
            for (high, low) in [(a[pos], &r[..2]), (r[pos], &r[2..4])] {
                let [x, y] = if last_n > n { [low[0], low[1]] } else { [low[1], low[0]] };
                b.cswap(flag_tr, high, x);
                b.cswap(flag_tr, high, y);
            }
            mcx_dirty(b, tail, flag_tr, dirty);
            mcx_dirty(b, &[tail, &[phase, prev5]].concat(), flag_tr, dirty);
            for &q in tail {
                b.x(q);
            }
        }
        last_n = n;
        let (a, r) = (&a[..n], &r[..n]);
        let p = if blocks {
            active.push(all[len]);
            &active[..]
        } else { &all[..=len] };
        let last = p.len() - 1;
        // A zero divisor is already an ascent: it rotates to
        // itself and never writes a digit. No stop test or idle tag.
        let pad = &all[len + 2 - usize::from(transfer)..all.len() - 2 * n];
        if adapt {
            let (flag_gt, extra_gt): (Q, &[Q]) = if tight { (pad[0], &pad[1..]) } else { (bit, pad) };
            gap_trial(b, a, r, p, phase, down, flag_gt, extra_gt, dirty);
        } else {
            let bit = if tight { p[last] } else { bit };
            if transfer {
                crate::point_add::lehmer_inv::ge_probe_pool_fresh(b, &a[1..], r, down, None, bit, pad, dirty);
                b.x(down);
            } else {
                let up = w[1];
                if h >= 62 {
                    // Keep using the available clean prefix even when there
                    // is too little pad for a full measurement-uncomputed AND.
                    let bits: Vec<_> = r.iter().map(|&q| (q, true)).collect();
                    crate::point_add::mask::mc_xor(b, &bits, down, pad, dirty);
                    b.x(down);
                } else {
                    nz_probe_pool(b, r, down, None, pad, dirty);
                }
                let stop = all[len + 1];
                b.x(stop);
                b.cx(down, stop);
                ge_probe_pool(b, &a[1..], r, up, Some(down), bit, pad, dirty);
                b.cx(up, down);
            }
            if tight {
                if !pad.is_empty() {
                    ratio_trial(b, a, r, bit, Some(down), pad[0], &pad[1..]);
                } else {
                    b.cx(down, bit);
                    for &q in a { b.x(q); }
                    crate::point_add::arith::ttk_carry(b, r, a, down, bit, dirty[0]);
                    for &q in a { b.x(q); }
                    crate::point_add::lehmer_inv::csub_zero_c0(b, bit, a, r, dirty);
                }
                reflect(b, down, p, 0);
                b.cx(phase, down);
                reflect(b, down, p, 1);
                b.cx(phase, down);
                reflect(b, phase, p, 2);
                b.cx(down, p[0]);
            } else {
                ratio_trial(b, a, r, bit, Some(down), p[last], pad);
                push_digits(b, p, down, phase, bit);
            }
        }
        b.ccx(down, p[0], phase);
        b.cx(down, phase);
        b.ccx(down, p[last], phase);
        // gap_trial already moved the divisor using the old depth.
        if transfer && !adapt {
            b.x(down);
            move_divisor(b, r, down, phase);
            b.x(down);
        } else if !transfer {
            move_divisor(b, r, w[1], phase);
        }
        b.cx(phase, down);
        cswap_regs(b, down, a, r);
        b.cx(phase, down);
        if !tight && !adapt {
            b.x(p[1]);
            mcx_dirty(b, &[down, p[0], p[1]], bit, dirty);
            b.x(p[1]);
            b.cx(down, bit);
        }
        if transfer {
            b.cx(phase, down);
            b.cx(p[last], down);
        } else {
            let up = w[1];
            b.cx(down, up);
            b.cx(phase, down);
            b.ccx(up, p[last], down);
            b.x(up);
            b.cx(all[len+1], up);
        }
        // Retire the short end first so every subsequent block
        // starts at a multiple of 32 in newest-first order.
        let keep = nc90_code_depth() + 1;
        let eff_ticks = if blocks && pack { ticks - 2 } else { ticks };
        let block = if sizes.is_empty() { eff_ticks % 32 + 1 } else { 32 };
        if blocks && active.len() == keep + block
            && eff_ticks - len >= 64 - keep
        {
            if narrow_blocks {
                assert!(pad.len() >= 2, "narrow_blocks pad={} step={} bank={}", pad.len(), step, bank.len()+1);
                retire_block_narrow(b, &active, r, keep, &[down, pad[0], pad[1]], dirty);
            } else {
                retire_block(b, &active, keep, pad, dirty);
            }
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
    if pack && !blocks {
        if tight || chart { expand_marker(b, &[&all[..], w].concat(), h, ticks, dirty); }
        else { expand_marker(b, &all, h, ticks, dirty); }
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
                  flip: Q, dirty: &[Q]) {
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
    reverse_in_place(b, &path[..n], pad, nc90_code_depth(), dirty);
    barrel_rot(b, &path[..n], cnt, false);
    b.play(&prepare, true);
    b.play(&count, true);
}

pub(super) fn reciprocal_tape(b: &mut B, u: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) {
    modulus(b, u, r, &bank[1..], dirty);
    transpose(b, u, r, bank, dirty);
}

// The final stack ends in marker, zero, then one bit per idle tick.
// Move the idle suffix to the front and replace it by dummy unit
// quotients. After reversing all codes, move the padding back.
pub(super) fn transpose(b: &mut B, u: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) {
    let h = u.len();
    let ticks = bank_ticks(h, bank.len());
    let (flip, w) = bank.split_first().unwrap();
    let flip = *flip;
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
    let t0 = b.tof;
    negate(b);
    let t_neg1 = b.tof;
    b.begin();
    let sizes = shrink_gcd(b, u, r, w, dirty);
    let gcd = b.end();
    let t_gcd_rec = b.tof;
    b.play(&gcd, false);
    let t_gcd_fwd = b.tof;
    // Use the same tape origin as shrink_gcd. Its control wires
    // are now clean and can sit after the interleaved operands.
    let transfer = h >= 87 && crate::point_add::lehmer_pl::slim_staged();
    let header = if transfer && (h == 112 || h == 113) && bank.len() < 35 { 2 } else if transfer { 3 } else { 4 };
    let all: Vec<_> = w[header..]
        .iter()
        .copied()
        .chain((0..h).rev().flat_map(|i| [u[i], r[i]]))
        .chain(w[..header].iter().copied())
        .collect();
    let short = transfer && h >= 113 && bank.len() <= 32;
    let (path, free) = all.split_at(ticks + 2 - usize::from(short));
    if !sizes.is_empty() {
        if transfer && pack_marker(h, bank.len()) {
            let free_p = &all[ticks + 1..];
            reverse_blocks_packed(b, &all, &sizes, free_p, flip, h, ticks, dirty);
        } else {
            let (cnt, pad) = free.split_at(ticks.ilog2() as usize + 1);
            reverse_blocks(b, path, &sizes, cnt, pad, flip, dirty);
        }
        b.play(&gcd, true);
        negate(b);
        return;
    }
    // The transfer audit charges paths shorter than 5h/4. On
    // all other inputs the idle count fits in seven bits.
    let limit = if transfer { (ticks - 5*h/4).min(63) } else { ticks };
    let (cnt, pad) = free.split_at(limit.ilog2() as usize + 1);
    let marked = &path[..path.len() - usize::from(transfer && !short)];
    let suffix: Vec<_> = marked.iter().rev().take(limit).copied().collect();
    b.begin();
    if !transfer { for &q in &suffix { b.x(q); } }
    if pad.is_empty() {
        zero_count(b,&suffix,cnt,dirty);
    } else {
        crate::point_add::lehmer_inv::v2_probe_pool(
            b, &suffix, cnt, limit, None, pad[0], &pad[1..], dirty,
        );
    }
    if !transfer { for &q in &suffix { b.x(q); } }
    let count = b.end();
    b.play(&count, false);
    b.cx(cnt[0], flip);
    if ticks % 2 == 1 { b.x(flip); }
    if transfer {
        barrel_rot(b, marked, cnt, false);
        // The marker, spare and last separator are absent from
        // every insertion. The smallest bank uses only the marker
        // and separator, one pending bit and one clean gate.
        b.x(path[ticks]);
        let scratch = [pad, &path[ticks-1..]].concat();
        reverse_in_place(b, &path[..ticks], &scratch, nc90_code_depth(), dirty);
        b.x(path[ticks]);
        // Reversal already moved the idle zeroes to the end.
        // Only the marker needs to move back into position.
        b.x(path[ticks]);
        if pad.len() >= cnt.len() {
            crate::point_add::mask::onehot_scan(b, cnt, pad, 0, limit+1, 0, |b, i, controls| {
                crate::point_add::mask::mc_xor(b, controls, path[ticks-i], &[], dirty);
            });
        } else {
            for i in 0..=limit {
                crate::point_add::lehmer_inv::eq_const_mcx(b, cnt, i, path[ticks-i], &[], dirty);
            }
        }
    } else {
        b.begin();
        barrel_rot(b, path, cnt, false);
        for (i, &q) in path[..ticks].iter().enumerate() {
            ge_const_cubes_mcx(b, cnt, i + 1, q, &[], dirty);
        }
        let prepare = b.end();
        b.play(&prepare, false);
        reverse_codes(b, path, pad);
        barrel_rot(b, &path[..ticks], cnt, false);
        b.play(&prepare, true);
    }
    let t_rev = b.tof;
    b.play(&count, true);
    let t_cnt2 = b.tof;
    b.play(&gcd, true);
    let t_gcd_undo = b.tof;
    negate(b);
    let t_end = b.tof;
    if std::env::var_os("PROF_TRANSPOSE").is_some() {
        eprintln!("PROF_TR h={} bank={} tot={} neg1={} gcd_fwd={} rev={} cnt2={} gcd_undo={} neg2={}",
            h, bank.len(), t_end-t0, t_neg1-t0, t_gcd_fwd-t_gcd_rec, t_rev-t_gcd_fwd, t_cnt2-t_rev, t_gcd_undo-t_cnt2, t_end-t_gcd_undo);
    }
}

#[test]
fn reverse_tape_small() {
    check_reverse_tape(None);
}

#[cfg(test)]
fn check_reverse_tape(local: Option<usize>) {
    use crate::point_add::tests_frogdrop::run;
    for t in 1..=if local.is_some() { 13 } else { 11 } {
        let mut b = B::new();
        let path = b.alloc_n(t + 2);
        if local == Some(0) {
            let bank = b.alloc_n(11);
            reverse_runs(&mut b, &path, &bank, 6);
        } else if let Some(split) = local {
            let bank = b.alloc_n(12 + split);
            reverse_local(&mut b, &path, &bank, 6);
        } else {
            let bank = b.alloc_n(3);
            reverse_codes(&mut b, &path, &bank);
        }
        b.flush_dependency();
        for input in 0..1usize << t {
            let (mut a, mut n, mut z) = (input, t, 0);
            while n > 0 {
                let mut k = 0;
                while k < n && (a >> k) & 1 == 1 {
                    k += 2;
                }
                if k >= n {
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
                for i in 0..=t {
                    q[i] = ((input | (1 << t)) >> i & 1) as u64;
                }
            });
            assert_eq!(sim.phase, 0);
            for (i, &q) in sim.q.iter().enumerate() {
                assert_eq!(
                    q & 1,
                    ((z | (1 << t)) >> i & 1) as u64,
                    "t={t} in={input:b} z={z:b} i={i} local={local:?}"
                );
            }
        }
    }
}

#[test]
fn local_tape_small() {
    for split in 0..=6 {
        check_reverse_tape(Some(split));
    }
}

#[test]
fn compact_transfer_reciprocal() {
    use super::super::tests::put;
    use crate::point_add::lehmer_pl::{set_lehmer_outer_q_cap, staged_v4};
    use crate::point_add::tests_frogdrop::{run, Rng};
    if !staged_v4() { return; }
    for (cap, h, bank) in [(663,108,36), (660,111,35), (659,112,33), (659,112,34), (658,113,31), (658,113,32), (657,114,29), (657,114,30), (656,115,27), (656,115,28), (655,116,25), (655,116,26)] {
        set_lehmer_outer_q_cap(cap);
        let mut rng = Rng::new(771);
        let mut b = B::new();
        let u = b.alloc_n(h);
        let inv = b.alloc_n(h);
        let w = b.alloc_n(bank);
        let loan = b.alloc_n(256);
        reciprocal_tape(&mut b, &u, &inv, &w, &loan);
        b.flush_dependency();
        for op in &b.ops { op.try_validate().unwrap(); }
        for batch in 0..8 {
            let mut init = vec![0; b.width() as usize];
            for q in &loan { init[q.0 as usize] = rng.next(); }
            let mut want = init.clone();
            for lane in 0..64 {
                let v = (1u128 << (h-1)) | ((rng.next() as u128 >> (129-h)) << 64) | rng.next() as u128 | u128::from(cap == 663);
                let modulus = N::from(v);
                let r = (p() % modulus).to::<u128>();
                let (mut a, mut d) = (v, r.min(v - r));
                let mut flip = r > v / 2;
                while d != 0 {
                    flip = !flip;
                    (a, d) = (d, a % d);
                }
                put(&mut init, &u, lane, modulus);
                put(&mut want, &u, lane, modulus);
                put(&mut want, &w[..1], lane, N::from(flip as u64));
                put(&mut want, &inv, lane, modulus - N::from(r).inv_mod(modulus).unwrap());
            }
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0);
            for (i, (&a, &c)) in sim.q.iter().zip(&want).enumerate() {
                assert_eq!(a, c, "batch={batch} i={i}");
            }
        }
    }
}

#[test]
fn centered_reciprocal() {
    use super::super::tests::put;
    use crate::point_add::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(445);
    for h in 48usize..=61 {
        let mut b = B::new();
        let u = b.alloc_n(h);
        let inv = b.alloc_n(h);
        let w = b.alloc_n(258 - 3 * h);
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

// The reciprocal borrows one less wire than the other three
// transfers. Spend that wire on one more tick in the wider banks.
fn bank_ticks(h: usize, bank: usize) -> usize {
    if h >= 115 && bank >= 45 {
        let extra = std::env::var("NC90_TR1_EXTRA").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(56);
        return 2 * h + extra;
    }
    tape_ticks(h) + usize::from((h == 113 && bank >= 32) || (h == 112 && bank >= 34))
}

fn tape_ticks(h: usize) -> usize {
    // The smallest transfer banks have room for a 22nd excess tick.
    if h >= 115 { return 249; }
    if h >= 114 { return 2 * h + 20; }
    if h >= 87 { return 2 * h + 21 + usize::from(h >= 108); }
    if h >= 62 {
        (11 * h + 4) / 5 + 6
    } else {
        continuant_limit(h)
    }
}

// For h <= 61, at the start of the current quotient, after j earlier ticks, its
// dividend is below 2^H with H=h+1/2-2j/5. Indeed a+8r/25 falls
// by >=2^((2k+1)*2/5) per quotient with k ascents (see euclid).
// At i=j+k+l ticks, k<H and l counts completed descents. Both
// operands are below 2^(H+1-l), including on the first descent.
// Substitution of j >= (i-h-1/2-l)*5/3 gives the bound below.
// A move never increases the larger operand. Idle gcds hold (1,0).
// One centering flag, three controls, a marker and the new digit.
fn transfer_span(h: usize, i: usize, bank: usize) -> usize {
    if h < 87 { return gcd_span(h, i); }
    let saved = if pack_marker(h, bank) && i >= PACK_AT { 2 } else { 0 };
    let cap = if std::env::var("NC90_SPAN_TIGHT").is_ok_and(|v| v != "0") && h == 113 {
        27
    } else if h >= 115 && bank >= 45 {
        std::env::var("NC90_TR1_CAP").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(64)
    } else {
        32
    };
    let mut n = h.min((2 * h + (bank + saved + usize::from(h == 112 && bank < 35) - 6).min(cap)).saturating_sub(i) / 2);
    if std::env::var("NC90_SPAN_TIGHT").is_ok_and(|v| v != "0") && h == 113 {
        // Coprime 500k-shot verified 0-failure mid-step trim (gap0 >= 1..3 on i in 20..105)
        let trim = if (30..=55).contains(&i) { 2 } else if (20..=105).contains(&i) { 1 } else { 0 };
        n = n.saturating_sub(trim);
    }
    n
}

fn gcd_span(h: usize, i: usize) -> usize {
    if h >= 87 { return transfer_span(h, i, 36); }
    if h >= 62 {
        return h.min((2 * h + 38 - i) / 2);
    }
    h.min((5 * h + 6 - 2 * i).div_ceil(3))
}

#[test]
fn gcd_layout() {
    for cap in 685..=709 {
        let h = crate::point_add::lehmer_pl::ratio_boundary(cap);
        let bank = cap - 513 - 2 * h;
        let wires = 2 * h + bank + h - 5;
        let ticks = tape_ticks(h);
        assert!(bank >= 8);
        for i in 0..ticks {
            assert!(2 * gcd_span(h, i) + i + 8 <= wires);
        }
        assert!(ticks + 2 + (ticks.ilog2() as usize + 1) + 3 + 1 <= wires);
    }

    for h in 48..=61 {
        let wires = 258 - h; // after the sign, including both gcd inputs
        for i in 0..continuant_limit(h) {
            assert!(2 * gcd_span(h, i) + i + 8 <= wires);
        }
        let t = continuant_limit(h);
        assert!(t + 2 + (t.ilog2() as usize + 1) + 3 + 1 <= wires);
    }
}

#[cfg(test)]
fn check_gcd(a: u128, r: u128, h: usize) -> (u128, usize, bool) {
    check_gcd_bank(a, r, h, 36)
}

#[cfg(test)]
fn check_gcd_bank(mut a: u128, mut r: u128, h: usize, bank: usize) -> (u128, usize, bool) {
    let (mut s, mut v, mut i, mut depth, mut wide) = (0u128, 1u128, 0usize, 0usize, false);
    if pack_marker(h, bank) { wide |= r == 0 || (a >> (PACK_AT - 1)) >= r; }
    while r != 0 {
        let old_depth = depth;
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
        let n = transfer_span(h, i, bank);
        // Both sides of either chart transition must fit the short view.
        let extra = if h >= 113 && bank <= 32 && i >= 6 && n >= 5 && depth.min(old_depth) >= 4 { 2 } else { 0 };
        wide |= (before | a | r) >> (n + extra) != 0
            || (h >= 87 && depth > CODE_DEPTH);
        i += 1;
    }
    assert_eq!(a, 1);
    (s, i, wide)
}

// In the folded seed, after exposing the odd part R, two distinct
// overflow candidates can collide only if j*C/R is within 2^(d+len)
// of zero mod 2^m for 1 <= j < 2^t. Check all such differences.
#[cfg(test)]
fn seed_risk(r: N, prefix: u128, d: usize, t: usize) -> (bool, bool, bool) {
    let exact = r * N::from(prefix);
    if t == 0 {
        return (false, exact >= p(), false);
    }
    let k = exact >> 256usize;
    let folded = exact + N::from(C) * k;
    let limit = super::valuation_bits(d);
    let m = d + limit + super::FOLD_GUARD + t;
    let approx = ((r >> t) | N::from(1)) * N::from(prefix);
    let round = folded >= (k << 256usize) + p() || approx >> (m - t) != folded >> m;
    let shift = r.trailing_zeros();
    if shift >= limit {
        return (true, round, false);
    }
    let a = r >> shift;
    let mut inv = N::from(1);
    for _ in 0..8 {
        inv = inv * (N::from(2) - a * inv);
    }
    let unit = N::from(1) << m;
    let mask = unit - N::from(1);
    let step = (inv * N::from(C)) & mask;
    let gap = N::from(1) << (d + limit);
    let mut residue = N::ZERO;
    for _ in 1..1usize << t {
        residue = (residue + step) & mask;
        if residue.min(unit - residue) < gap {
            return (false, round, true);
        }
    }
    (false, round, false)
}

#[test]
#[ignore = "10M accepted uniform draws per emitted cap"]
fn boundary_sampling_audit() {
    sample_boundary(false);
}

#[test]
#[ignore = "independent 10M accepted uniform draws per checkpoint width"]
fn width_sampling_audit() {
    sample_boundary(true);
}

#[cfg(test)]
fn sample_boundary(by_width: bool) {
    use crate::point_add::lehmer_pl::ratio_boundary;
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    std::thread::scope(|scope| {
        let mut seen = std::collections::BTreeSet::new();
        for cap in 685usize..=709 {
            let h = ratio_boundary(cap);
            // First cap for each h has its largest seed prefix.
            if by_width && !seen.insert(h) {
                continue;
            }
            scope.spawn(move || {
                let bits=771-cap;
                let t=bits-h;
                let limit=tape_ticks(h);
                let mut shake=sha3::Shake256::default();
                shake.update(b"iron-v64-q685-poly");
                if by_width {
                    shake.update(b"-width");
                    shake.update(&(h as u64).to_le_bytes());
                } else {
                    shake.update(&(cap as u64).to_le_bytes());
                }
                let mut stream=shake.finalize_xof();
                let prime=p();
                let (mut den,mut inv,mut dw,mut iw,mut residue,mut seed,mut either)=(0,0,0,0,0,0,0);
                let (mut val,mut round,mut alias,mut even,mut borrow)=(0,0,0,0,0);
                let (mut max_d,mut max_i)=(0,0);
                for _ in 0..10_000_000 {
                    let (x,prefix)=loop {
                        let mut bytes=[0u8;48];
                        stream.read(&mut bytes);
                        let x=N::from_le_slice(&bytes[..32]);
                        if x!=N::ZERO && x<prime {
                            break (x,u128::from_le_bytes(bytes[32..].try_into().unwrap())>>(128-bits));
                        }
                    };
                    let (mut a,mut r)=(prime,x.min(prime-x));
                    let (mut old,mut u)=(0u128,1u128);
                    loop {
                        let (q,rem)=a.div_rem(r);
                        if q>=N::from(((1u128<<h)-old).div_ceil(u)) {break;}
                        (old,u)=(u,old+q.to::<u128>()*u);
                        (a,r)=(r,rem);
                    }
                    let k=u.trailing_zeros();
                    let large=r>=N::from(1)<<(256-h);
                    let (long,carry,hit)=seed_risk(r,prefix,bits,t);
                    let overflow=long||carry||hit;
                    let u=u>>k;
                    let small=r<N::from(C)*N::from(u);
                    let z=(prime%N::from(u)).to::<u128>();
                    let (v,d,wd)=check_gcd(u,z.min(u-z),h);
                    let (back,i,wi)=check_gcd(u,v,h);
                    assert_eq!((back,i),(z.min(u-z),d));
                    den+=usize::from(d>limit);
                    inv+=usize::from(i>limit);
                    dw+=usize::from(wd);
                    iw+=usize::from(wi);
                    residue+=usize::from(large);
                    even+=usize::from(k>31);
                    borrow+=usize::from(small);
                    val+=usize::from(long);
                    round+=usize::from(carry);
                    alias+=usize::from(hit);
                    seed+=usize::from(overflow);
                    either+=usize::from(d>limit||i>limit||wd||wi||large||overflow||small||k>31);
                    max_d=max_d.max(d);
                    max_i=max_i.max(i);
                }
                eprintln!("BOUND cap={cap} h={h} slots={limit} samples=10000000 den={den} inv={inv} dw={dw} iw={iw} residue={residue} seed={seed} either={either} max_d={max_d} max_i={max_i} val={val} round={round} alias={alias} even={even} borrow={borrow} overflow_bits={t}");
                assert!(either<=138);
            });
        }
    });
}

#[test]
#[ignore = "10M independent checkpoint samples per cap"]
fn transfer_sampling_audit() {
    sample_transfers(660..=684);
}

#[test]
#[ignore = "10M independent checkpoint samples per left cap"]
fn left_transfer_sampling_audit() {
    sample_transfers(658..=659);
}

#[cfg(test)]
fn sample_transfers(caps: std::ops::RangeInclusive<usize>) {
    use crate::point_add::lehmer_pl::ratio_boundary;
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    std::thread::scope(|scope| {
        for cap in caps {
            scope.spawn(move || {
                let h = ratio_boundary(cap);
                let limit = tape_ticks(h);
                let ext = super::transfer_ext(h);
                let mut shake = sha3::Shake256::default();
                shake.update(b"iron-v66-q673-deep");
                shake.update(&(cap as u64).to_le_bytes());
                let mut stream = shake.finalize_xof();
                let prime = p();
                let mut counts = [0usize; 16];
                let mut longest = [0usize;4];
                let mut either = 0;
                for _ in 0..10_000_000 {
                    let (x,y) = loop {
                        let mut bytes = [0u8;64];
                        stream.read(&mut bytes);
                        let x = N::from_le_slice(&bytes[..32]);
                        let y = N::from_le_slice(&bytes[32..]);
                        if x!=N::ZERO && x<prime && y<prime { break (x,y); }
                    };
                    let (mut a,mut r)=(prime,x.min(prime-x));
                    let (mut old,mut u)=(0u128,1u128);
                    loop {
                        let (q,rem)=a.div_rem(r);
                        if q>=N::from(((1u128<<h)-old).div_ceil(u)) {break;}
                        (old,u)=(u,old+q.to::<u128>()*u);
                        (a,r)=(r,rem);
                    }
                    let k = u.trailing_zeros();
                    let v = u >> k;
                    let rv = (r % N::from(v)).to::<u128>();
                    let m = if h >= 109 { u } else { v };
                    let pv = (prime % N::from(m)).to::<u128>();
                    let ov = old % v;
                    let mut bad = [false;16];
                    for (j,(m,s)) in [(m,pv),(v,rv),(v,ov),(u,old)].into_iter().enumerate() {
                        let z = s.min(m-s);
                        let bank = match j {
                            0 => cap-513-h-1-if h >= 109 { 0 } else { 5 },
                            1 | 2 => cap-513-5-ext,
                            _ => cap-513-h,
                        };
                        let (t,d,wd) = check_gcd_bank(m,z,h,bank);
                        let (back,i,wi) = check_gcd_bank(m,t,h,bank);
                        assert_eq!((back,i),(z,d));
                        longest[j]=longest[j].max(d);
                        bad[2*j]=d>bank_ticks(h,bank);
                        bad[15] |= d < 5 * h / 4 || i < 5 * h / 4;
                        bad[2*j+1]=wd||wi;
                    }
                    bad[8]=v==1 || k>31;
                    bad[9]=r>=N::from(1)<<(256-h);
                    bad[10]=old>>ext >= v;
                    bad[11]=(r>>(256-2*h+ext))>=N::from(v);
                    bad[12]=N::from(ov)>=r;
                    bad[13]=(y>>(256-h))*r+N::from(ov)>=prime;
                    bad[14]=y+N::from(rv)>=prime;
                    either+=usize::from(bad.contains(&true));
                    for (sum,event) in counts.iter_mut().zip(bad) { *sum+=usize::from(event); }
                }
                let extra_ticks = bank_ticks(h,cap-513-h);
                eprintln!("TRANSFER cap={cap} h={h} ext={ext} ticks={limit} other_ticks={extra_ticks} samples=10000000 counts={counts:?} longest={longest:?} either={either}");
                assert!(either<=138);
            });
        }
    });
}

// Count the shared wire set, including the centering flag. This
// checks capacity only, including widths outside EC dispatch.
#[test]
fn transfer_layout_floor() {
    for cap in (646usize..=684).rev() {
        let h = crate::point_add::lehmer_pl::ratio_boundary(cap);
        let ticks = tape_ticks(h);
        let bank = cap - 513 - h - 1 - if h >= 109 { 0 } else { 5 };
        let shrink = (0..ticks)
            .map(|i| 2 * transfer_span(h, i, bank) + i + 6 - usize::from(h == 112 && bank < 35) - if pack_marker(h, bank) && i >= PACK_AT { 2 } else { 0 })
            .max()
            .unwrap()
            - 2 * h;
        // Marker, optional spare, idle count, ladder pad and sign.
        // Below 658 use the same minimal two-wire reversal as at 658.
        let (path, pad) = match cap {
            ..=658 => (1, 0),
            659 => (2, 1),
            _ => (2, 3),
        };
        let reverse = ticks + path + ((ticks - 5*h/4).ilog2() as usize + 1) + pad + 1 - 2 * h;
        let need = shrink.max(reverse);
        eprintln!(
            "LAYOUT cap={cap} h={h} bank={bank} shrink={shrink} reverse={reverse} need={need}"
        );
        assert_eq!(bank >= need, cap >= 658);
    }
}

#[test]
fn checkpoint_block_reversal() {
    use crate::point_add::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(170341);
    for h in 87..=111 {
        let ticks = tape_ticks(h);
        let mut sizes = vec![64];
        sizes.extend(vec![32; (ticks-64)/32]);
        sizes.push(ticks%32+1);
        let mut b = B::new();
        let path = b.alloc_n(ticks+2);
        let cnt = b.alloc_n(8);
        let pad = b.alloc_n(9);
        let flip = b.alloc();
        let dirty = b.alloc_n(256-h);
        reverse_blocks(&mut b, &path, &sizes, &cnt, &pad, flip, &dirty);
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
                    let depth = rng.next() as usize % (CODE_DEPTH.min((left-1)/2)+1);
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



// === TRANSPOSE_NARROW_BEGIN ===

/// Controlled `t += g * s` using Takahashi `ttk_add` (3n Toffolis, 0 ancillas!).
/// Rueckwaerts-Rest + Stillstand-Teiler toggle (non-restoring inverse-division t-update & non-rotating div).
const TN_NR_ROT_DOWN: bool = false;
fn tn_nonrestoring() -> bool {
    std::env::var("NC90_TN_NR").map(|v| v != "0").unwrap_or(true)
}

fn tn_cadd(b: &mut B, g: Q, t: &[Q], s: &[Q], zero_pad: Q, c0: Q, t_tmp: Q, pool: &[Q], dirty: &[Q]) {
    use crate::point_add::arith::ttk_add;
    use crate::point_add::lehmer_inv::cadd_fast;
    let n = t.len();
    if n == 0 || s.is_empty() { return; }
    if n == 1 {
        b.ccx(g, s[0], t[0]);
        return;
    }
    if s.len() == n {
        ttk_add(b, s, t, Some(g), None);
    } else if s.len() + 1 == n {
        let mut a = Vec::with_capacity(n);
        a.extend_from_slice(s);
        a.push(zero_pad);
        ttk_add(b, &a, t, Some(g), None);
    } else {
        cadd_fast(b, g, t, s, n, c0, t_tmp, pool, dirty);
    }
}

/// Controlled `out ^= g & (a >= d)` using Takahashi `ttk_carry` (2n + 3 Toffolis, 0 ancillas!).
fn tn_ge(b: &mut B, a: &[Q], d: &[Q], out: Q, g: Q, zero_pad: Q, dirty: &[Q]) {
    use crate::point_add::arith::ttk_carry;
    let n = a.len();
    assert!(n == d.len() || n == d.len() + 1, "tn_ge len mismatch a={} d={}", a.len(), d.len());
    if n == 1 {
        b.cx(g, out);
        b.x(a[0]);
        crate::point_add::mask::mcx_dirty(b, &[g, a[0], d[0]], out, dirty);
        b.x(a[0]);
        return;
    }
    for &q in a { b.x(q); }
    b.cx(g, out);
    if d.len() == n {
        ttk_carry(b, d, a, g, out, dirty[0]);
    } else {
        let mut dp = Vec::with_capacity(n);
        dp.extend_from_slice(d);
        dp.push(zero_pad);
        ttk_carry(b, &dp, a, g, out, dirty[0]);
    }
    for &q in a { b.x(q); }
}

/// Exact zero-tape 4-register Extended Euclid modular inverse transpose:
/// Maps `(u, r)` -> `(u, (-r^{-1}) mod u)` (or `(1, 0)` -> `(1, 0)`) in place,
/// leaving `bank` (len >= 19) clean |0> with zero phase error.
/// Uses left-alignment (`u << clz(u), r << clz(u)`) + `q=1` pre-step + single Euclid substep!
pub(super) fn transpose_narrow(b: &mut B, u: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) {
    use crate::point_add::arith::{ttk_add, ttk_carry};
    use crate::point_add::lehmer_inv::{
        barrel_rot, barrel_rot_gated, eq_const_mcx,
        ge_probe_pool, nz_probe_pool, v2_probe_pool,
    };
    let h = u.len();
    assert_eq!(r.len(), h);
    assert!(bank.len() >= 13, "transpose_narrow needs bank.len() >= 13, got {}", bank.len());
    let q_max = std::env::var("NC90_TN_Q1").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(25).min(30);
    if std::env::var("NC90_POISON_TN").ok().is_some_and(|v| v != "0") {
        b.z(r[0]);
    }

    let sign = bank[0];
    let a_top = bank[1];
    let e = &bank[2..7];       // 5 bits: 0..31 (shared with clz_r during active substep!)
    let act = bank[7];
    let q_hi = bank[8];        // shared with act1 during q=1 pre-step (q_hi == |0> there!)
    let act1 = q_hi;
    let t_ovf = bank[9];
    let g_bit = bank[10];
    let c0 = bank[11];
    let t_tmp = bank[12];
    let pool = &bank[13..];

    let p_ext = [&[t_tmp][..], pool].concat();

    // Step 0: pre-center r into (0, u/2) using sign = (2*r > u) = !(u[1..] >= r).
    ge_probe_pool(b, &u[1..], r, sign, None, c0, &p_ext, dirty);
    b.x(sign);
    let negate_r = |b: &mut B, w_c: Q, w_t: Q, w_p: &[Q]| {
        for &q in r { b.cx(sign, q); }
        inc_mixed(b, sign, r, &[&[w_c, w_t], w_p].concat(), dirty);
        tn_cadd(b, sign, r, u, w_c, w_c, w_t, w_p, dirty);
    };
    negate_r(b, c0, t_tmp, pool);

    let mut reg_a = Vec::with_capacity(h + 1);
    reg_a.extend_from_slice(u);
    reg_a.push(a_top);
    let reg_b: Vec<Q> = r.to_vec();

    // Step 0.5: Left-align both reg_a[..h] (= u) and reg_b[..h] (= r0) by s = clz_h(u).min(s_max)
    // using e[..s_bits] (clean |0> on entry/exit).
    let s_bits = (h.ilog2() as usize).min(5);
    let s_max = (1usize << s_bits) - 1;
    if s_bits > 0 {
        let rev_u: Vec<Q> = reg_a[..h].iter().rev().copied().collect();
        v2_probe_pool(b, &rev_u, &e[..s_bits], s_max, None, c0, &p_ext, dirty);
        barrel_rot(b, &reg_a[..h], &e[..s_bits], false);
        barrel_rot(b, &reg_b[..h], &e[..s_bits], false);
        b.begin();
        for k in (0..s_bits).rev() {
            let step = 1usize << k;
            let slice: Vec<Q> = reg_a[..step].iter().chain(&reg_b[..step]).copied().collect();
            nz_probe_pool(b, &slice, e[k], None, &p_ext, dirty);
            b.x(e[k]);
            if k > 0 {
                for i in 0..step {
                    b.cswap(e[k], reg_a[i], reg_a[i + step]);
                    b.cswap(e[k], reg_b[i], reg_b[i + step]);
                }
            }
        }
        for k in 1..s_bits {
            let step = 1usize << k;
            for i in 0..step {
                b.cswap(e[k], reg_a[i], reg_a[i + step]);
                b.cswap(e[k], reg_b[i], reg_b[i + step]);
            }
        }
        let v2p = b.end();
        b.play(&v2p, true);
    }

    b.x(reg_a[h]); // t_cur = 1

    let cdec5 = |b: &mut B, g: Q, reg: &[Q], p_w: &[Q]| {
        b.begin();
        inc_mixed(b, g, reg, p_w, dirty);
        let rec = b.end();
        b.play(&rec, true);
    };

    let mut s_prof = [0u64; 8];
    let mut run_substep = |b: &mut B, t: usize, wr: usize, q_lim: usize, gate: Q| {
        let p0 = b.tof;
        let k_lim = q_lim.min(wr);
        let l_max = k_lim - 1;

        // 1. Compute l0 = clz_{wr}(B[0..wr]) directly into `e` (e == 0 whenever gate == 1!).
        let rev_b: Vec<Q> = reg_b[..wr].iter().rev().copied().collect();
        if l_max > 0 {
            v2_probe_pool(b, &rev_b, e, l_max, Some(gate), c0, &p_ext, dirty);
        }
        // 2. Rotate B[0..wr] left by e (exact no-op with Step 4 on gate == 0 since Step 3 is gated!).
        if l_max > 0 && wr > 1 {
            barrel_rot(b, &reg_b[..wr], e, false);
        }
        s_prof[0] += b.tof - p0; let p1 = b.tof;

        // 3. NON-RESTORING in-place division of R = [A[0..wr], q_hi] by B[0..wr].
        let mut reg_r = Vec::with_capacity(wr + 1);
        reg_r.extend_from_slice(&reg_a[..wr]);
        reg_r.push(q_hi);

        let mut t_ext = Vec::with_capacity(h + 1);
        for k in 0..t { t_ext.push(reg_b[h - 1 - k]); }
        t_ext.push(t_ovf);
        for k in 0..wr { t_ext.push(reg_b[wr - 1 - k]); }

        let use_fast_rdiv = std::env::var("NC90_TN_FAST_RDIV").map(|v| v != "0").unwrap_or(true);
        let use_fest_rest = std::env::var("NC90_TN_FEST_REST").map(|v| v != "0").unwrap_or(true);
        let use_einhot = std::env::var("NC90_TN_EINHOT").map(|v| v != "0").unwrap_or(true);
        let dec_k = if use_einhot {
            std::env::var("NC90_TN_DEC_K").ok().and_then(|v| v.parse::<usize>().ok())
                .unwrap_or_else(|| if pool.len() >= 3 { (pool.len() - 1).min(4) } else if pool.len() == 2 { 2 } else { 0 })
                .min(pool.len()).min(4)
        } else { 0 };
        let (dec_pre, pool_rem): (&[Q], &[Q]) = if dec_k > 0 {
            (&pool[..dec_k], &pool[dec_k..])
        } else {
            (&[], pool)
        };
        let p_rdiv = if dec_k > 0 { pool_rem } else { pool };
        if use_fest_rest && wr >= std::env::var("NC90_TN_FEST_MIN_WR").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(20) {
            // Fest-Rest + Einhot-E: fixed-remainder non-restoring division + incremental one-hot e-decoder!
            b.cx(gate, t_tmp);
            let mut dec = crate::point_add::mask::Dec::new(e, dec_pre);
            for step in 0..k_lim {
                if step == 0 {
                    for &q in &reg_r { b.x(q); }
                    if use_fast_rdiv {
                        cadd_fast(b, t_tmp, &reg_r, &reg_b[..wr], 1, c0, g_bit, p_rdiv, dirty);
                    } else {
                        let mut d_pad = Vec::with_capacity(wr + 1);
                        d_pad.extend_from_slice(&reg_b[..wr]);
                        d_pad.push(c0);
                        ttk_add(b, &d_pad, &reg_r, Some(t_tmp), None);
                    }
                    for &q in &reg_r { b.x(q); }
                } else {
                    let slice_r = &reg_r[0..=wr - step];
                    let slice_b = &reg_b[step..wr];
                    let q_prev = reg_r[wr + 1 - step];
                    for &q in slice_r { b.cx(q_prev, q); }
                    if use_fast_rdiv {
                        cadd_fast(b, t_tmp, slice_r, slice_b, 1, c0, g_bit, p_rdiv, dirty);
                    } else {
                        let mut slice_d = Vec::with_capacity(slice_b.len() + 1);
                        slice_d.extend_from_slice(slice_b);
                        slice_d.push(c0);
                        ttk_add(b, &slice_d, slice_r, Some(t_tmp), None);
                    }
                    for &q in slice_r { b.cx(q_prev, q); }
                }
                b.cx(t_tmp, reg_r[wr - step]);
                if step <= l_max {
                    if !dec_pre.is_empty() {
                        let mut lits = dec.ctrls(b, step);
                        lits.push((gate, false));
                        crate::point_add::mask::mc_xor(b, &lits, t_tmp, pool_rem, dirty);
                    } else {
                        eq_const_mcx(b, e, step, t_tmp, &[gate], dirty);
                    }
                }
            }
            if !dec_pre.is_empty() { dec.clear(b); }
            s_prof[1] += b.tof - p1; let p2 = b.tof;

            // 4. Restore B[0..wr] right by e BEFORE non-restoring correction so B is aligned with R_final in reg_r[0..wr-l]!
            if l_max > 0 && wr > 1 {
                barrel_rot(b, &reg_b[..wr], e, true);
            }
            s_prof[2] += b.tof - p2; let p3 = b.tof;

            // Final non-restoring correction on reg_r[0..=wr] by un-rotated B = reg_b[0..wr] (carries +1 into reg_r[wr-l], undone below):
            let corr_pre_v: Vec<Q> = if use_einhot {
                let mut v = pool.to_vec();
                v.push(c0);
                v.push(t_tmp);
                v
            } else { Vec::new() };
            let (c_pre, c_tmp): (&[Q], &[Q]) = if corr_pre_v.len() >= 4 {
                (&corr_pre_v[..4], &corr_pre_v[4..])
            } else {
                (&corr_pre_v[..], &[])
            };
            if use_einhot && !c_pre.is_empty() {
                let mut dec_c = crate::point_add::mask::Dec::new(e, c_pre);
                for step in 0..=l_max {
                    let q0 = reg_r[wr - step];
                    let mut lits = dec_c.ctrls(b, step);
                    lits.push((gate, false));
                    lits.push((q0, true));
                    crate::point_add::mask::mc_xor(b, &lits, g_bit, c_tmp, dirty);
                }
                dec_c.clear(b);
            } else {
                for step in 0..=l_max {
                    let q0 = reg_r[wr - step];
                    b.x(q0);
                    eq_const_mcx(b, e, step, g_bit, &[gate, q0], dirty);
                    b.x(q0);
                }
            }
            if use_fast_rdiv {
                cadd_fast(b, g_bit, &reg_r, &reg_b[..wr], 1, c0, t_tmp, pool, dirty);
            } else {
                let mut d_pad = Vec::with_capacity(wr + 1);
                d_pad.extend_from_slice(&reg_b[..wr]);
                d_pad.push(c0);
                ttk_add(b, &d_pad, &reg_r, Some(g_bit), None);
            }
            if use_einhot && !c_pre.is_empty() {
                let mut dec_c = crate::point_add::mask::Dec::new(e, c_pre);
                for step in 0..=l_max {
                    let mut lits = dec_c.ctrls(b, step);
                    lits.push((g_bit, false));
                    crate::point_add::mask::mc_xor(b, &lits, reg_r[wr - step], c_tmp, dirty);
                }
                for step in (0..=l_max).rev() {
                    let q0 = reg_r[wr - step];
                    let mut lits = dec_c.ctrls(b, step);
                    lits.push((gate, false));
                    lits.push((q0, true));
                    crate::point_add::mask::mc_xor(b, &lits, g_bit, c_tmp, dirty);
                }
                dec_c.clear(b);
            } else {
                for step in 0..=l_max {
                    eq_const_mcx(b, e, step, reg_r[wr - step], &[g_bit], dirty);
                }
                for step in 0..=l_max {
                    let q0 = reg_r[wr - step];
                    b.x(q0);
                    eq_const_mcx(b, e, step, g_bit, &[gate, q0], dirty);
                    b.x(q0);
                }
            }
            s_prof[1] += b.tof - p3; let p3 = b.tof;

            // 5. Align only the k_lim-bit suffix q_win = &reg_r[wr + 1 - k_lim ..= wr] left by (e + 1) mod k_lim
            //    so [q_0..q_l] sits at q_win[0..=l], run Step 5 to erase it, then un-align q_win right by (e + 1)!
            let q_win = &reg_r[wr + 1 - k_lim..=wr];
            for i in (1..k_lim).rev() {
                b.cswap(gate, q_win[i], q_win[i - 1]);
            }
            if l_max > 0 {
                barrel_rot_gated(b, q_win, e, false, Some(gate), g_bit);
            }

            let t_cur: Vec<Q> = (0..=t).map(|k| reg_a[h - k]).collect();

            let use_trial_rev = std::env::var("NC90_TN_TRIAL_REV").map(|v| v != "0").unwrap_or(true);
            b.cx(gate, t_tmp);
            let mut dec5 = crate::point_add::mask::Dec::new(e, dec_pre);
            let pool5 = if !dec_pre.is_empty() { pool_rem } else { pool };
            for j in 0..k_lim {
                let w_slice = (t + 2).min(t_ext.len() - j);
                let has_top = w_slice == t + 2;
                let is_valid_eq = j <= l_max;
                if has_top && is_valid_eq {
                    if !dec_pre.is_empty() {
                        let mut lits = dec5.ctrls(b, j);
                        lits.push((gate, false));
                        crate::point_add::mask::mc_xor(b, &lits, t_ext[j + t + 1], pool_rem, dirty);
                    } else {
                        eq_const_mcx(b, e, j, t_ext[j + t + 1], &[gate], dirty);
                    }
                }
                if use_trial_rev && w_slice >= t_cur.len() {
                    b.begin();
                    crate::point_add::lehmer_inv::ratio_trial_gated(
                        b, &t_ext[j..j + w_slice], &t_cur, q_win[j], t_tmp, g_bit, c0, pool5,
                    );
                    let rt = b.end();
                    b.play(&rt, true);
                } else {
                    b.ccx(t_tmp, q_win[j], g_bit);
                    tn_cadd(b, g_bit, &t_ext[j..j + w_slice], &t_cur, c0, c0, g_bit, pool5, dirty);
                    b.ccx(t_tmp, q_win[j], g_bit);

                    tn_ge(b, &t_ext[j..j + w_slice], &t_cur, q_win[j], t_tmp, c0, dirty);
                }

                if is_valid_eq {
                    if !dec_pre.is_empty() {
                        let mut lits = dec5.ctrls(b, j);
                        lits.push((gate, false));
                        if has_top {
                            crate::point_add::mask::mc_xor(b, &lits, t_ext[j + t + 1], pool_rem, dirty);
                        }
                        crate::point_add::mask::mc_xor(b, &lits, t_tmp, pool_rem, dirty);
                    } else if has_top {
                        eq_const_mcx(b, e, j, g_bit, &[gate], dirty);
                        b.cx(g_bit, t_ext[j + t + 1]);
                        b.cx(g_bit, t_tmp);
                        eq_const_mcx(b, e, j, g_bit, &[gate], dirty);
                    } else {
                        eq_const_mcx(b, e, j, t_tmp, &[gate], dirty);
                    }
                }
            }
            if !dec_pre.is_empty() { dec5.clear(b); }
            s_prof[3] += b.tof - p3; let p4 = b.tof;

            // 6. Un-rotate only q_win right by (e + 1) mod k_lim -> R_final is already at reg_a[0..wr-l]!
            if l_max > 0 {
                barrel_rot_gated(b, q_win, e, true, Some(gate), g_bit);
            }
            for i in 0..k_lim.saturating_sub(1) {
                b.cswap(gate, q_win[i], q_win[i + 1]);
            }
            s_prof[4] += b.tof - p4;
        } else {
        b.cx(gate, t_tmp);
        let mut dec = crate::point_add::mask::Dec::new(e, dec_pre);
        for step in 0..k_lim {
            if step == 0 {
                for &q in &reg_r { b.x(q); }
                if use_fast_rdiv {
                    cadd_fast(b, t_tmp, &reg_r, &reg_b[..wr], 1, c0, g_bit, p_rdiv, dirty);
                } else {
                    let mut d_pad = Vec::with_capacity(wr + 1);
                    d_pad.extend_from_slice(&reg_b[..wr]);
                    d_pad.push(c0);
                    ttk_add(b, &d_pad, &reg_r, Some(t_tmp), None);
                }
                for &q in &reg_r { b.x(q); }
            } else if step < wr {
                let slice_r = &reg_r[step..];
                let slice_b = &reg_b[step..wr];
                for &q in slice_r { b.cx(reg_r[0], q); }
                if use_fast_rdiv {
                    cadd_fast(b, t_tmp, slice_r, slice_b, 1, c0, g_bit, p_rdiv, dirty);
                } else {
                    let mut slice_d = Vec::with_capacity(slice_b.len() + 1);
                    slice_d.extend_from_slice(slice_b);
                    slice_d.push(c0);
                    ttk_add(b, &slice_d, slice_r, Some(t_tmp), None);
                }
                for &q in slice_r { b.cx(reg_r[0], q); }
            }
            b.cx(t_tmp, reg_r[wr]);
            for i in (1..=wr).rev() {
                b.cswap(t_tmp, reg_r[i], reg_r[i - 1]);
            }
            if step <= l_max {
                if !dec_pre.is_empty() {
                    let mut lits = dec.ctrls(b, step);
                    lits.push((gate, false));
                    crate::point_add::mask::mc_xor(b, &lits, t_tmp, pool_rem, dirty);
                } else {
                    eq_const_mcx(b, e, step, t_tmp, &[gate], dirty);
                }
            }
        }
        if !dec_pre.is_empty() { dec.clear(b); }
        // Final non-restoring correction if gate == 1 && R[0] == 0:
        b.x(reg_r[0]);
        b.ccx(gate, reg_r[0], g_bit);
        b.x(reg_r[0]);
        let rem_slice = &reg_r[1..];
        if rem_slice.len() == 1 {
            b.ccx(g_bit, reg_b[0], rem_slice[0]);
        } else if use_fast_rdiv && !pool.is_empty() {
            cadd_fast(b, g_bit, rem_slice, &reg_b[..wr], 0, c0, t_tmp, pool, dirty);
        } else {
            ttk_add(b, &reg_b[..wr], rem_slice, Some(g_bit), None);
        }
        b.x(reg_r[0]);
        b.ccx(gate, reg_r[0], g_bit);
        b.x(reg_r[0]);
        s_prof[1] += b.tof - p1; let p2 = b.tof;

        // 4. Restore B[0..wr] right by e (cancels Step 2 identically on gate == 0 lanes too!).
        if l_max > 0 && wr > 1 {
            barrel_rot(b, &reg_b[..wr], e, true);
        }
        s_prof[2] += b.tof - p2; let p3 = b.tof;

        // 5. Single-pass upward t_next = t_prev + q * t_cur AND uncompute R[0..l+1] -> 0!
        let t_cur: Vec<Q> = (0..=t).map(|k| reg_a[h - k]).collect();

        let use_trial_rev = std::env::var("NC90_TN_TRIAL_REV").map(|v| v != "0").unwrap_or(true);
        b.cx(gate, t_tmp);
        let mut dec5 = crate::point_add::mask::Dec::new(e, dec_pre);
        let pool5 = if !dec_pre.is_empty() { pool_rem } else { pool };
        for j in 0..k_lim {
            let w_slice = (t + 2).min(t_ext.len() - j);
            let has_top = w_slice == t + 2;
            let is_valid_eq = j <= l_max;
            if has_top && is_valid_eq {
                if !dec_pre.is_empty() {
                    let mut lits = dec5.ctrls(b, j);
                    lits.push((gate, false));
                    crate::point_add::mask::mc_xor(b, &lits, t_ext[j + t + 1], pool_rem, dirty);
                } else {
                    eq_const_mcx(b, e, j, t_ext[j + t + 1], &[gate], dirty);
                }
            }
            if use_trial_rev && w_slice >= t_cur.len() {
                b.begin();
                crate::point_add::lehmer_inv::ratio_trial_gated(
                    b, &t_ext[j..j + w_slice], &t_cur, reg_r[j], t_tmp, g_bit, c0, pool5,
                );
                let rt = b.end();
                b.play(&rt, true);
            } else {
                b.ccx(t_tmp, reg_r[j], g_bit);
                tn_cadd(b, g_bit, &t_ext[j..j + w_slice], &t_cur, c0, c0, g_bit, pool5, dirty);
                b.ccx(t_tmp, reg_r[j], g_bit);

                tn_ge(b, &t_ext[j..j + w_slice], &t_cur, reg_r[j], t_tmp, c0, dirty);
            }

            if is_valid_eq {
                if !dec_pre.is_empty() {
                    let mut lits = dec5.ctrls(b, j);
                    lits.push((gate, false));
                    if has_top {
                        crate::point_add::mask::mc_xor(b, &lits, t_ext[j + t + 1], pool_rem, dirty);
                    }
                    crate::point_add::mask::mc_xor(b, &lits, t_tmp, pool_rem, dirty);
                } else if has_top {
                    eq_const_mcx(b, e, j, g_bit, &[gate], dirty);
                    b.cx(g_bit, t_ext[j + t + 1]);
                    b.cx(g_bit, t_tmp);
                    eq_const_mcx(b, e, j, g_bit, &[gate], dirty);
                } else {
                    eq_const_mcx(b, e, j, t_tmp, &[gate], dirty);
                }
            }
        }
        if !dec_pre.is_empty() { dec5.clear(b); }
        s_prof[3] += b.tof - p3; let p4 = b.tof;

        // 6. Un-rotate R right by (l + 1), gated on `gate` so gate == 0 lanes (e > 0) stay untouched!
        for i in 0..wr {
            b.cswap(gate, reg_r[i], reg_r[i + 1]);
        }
        if l_max > 0 {
            barrel_rot_gated(b, &reg_r, e, true, Some(gate), g_bit);
        }
        s_prof[4] += b.tof - p4;
        }
        let p5 = b.tof;

        // 7. COMBINED SWAP using monotonic g_active in `t_tmp`:
        for i in 0..wr.saturating_sub(l_max) {
            b.cswap(gate, reg_a[i], reg_b[i]);
        }
        for k in 0..=t {
            b.cswap(gate, reg_a[h - k], t_ext[k]);
        }
        if l_max > 0 {
            b.cx(gate, t_tmp);
            let sw_pre_v: Vec<Q> = if use_einhot {
                let mut v = pool.to_vec();
                v.push(c0);
                v
            } else { Vec::new() };
            let (s_pre, s_tmp): (&[Q], &[Q]) = if sw_pre_v.len() >= 4 {
                (&sw_pre_v[..4], &sw_pre_v[4..])
            } else {
                (&sw_pre_v[..], &[])
            };
            let mut dec7 = crate::point_add::mask::Dec::new(e, s_pre);
            for m in 1..=l_max {
                if use_einhot && !s_pre.is_empty() {
                    let mut lits = dec7.ctrls(b, m - 1);
                    lits.push((gate, false));
                    crate::point_add::mask::mc_xor(b, &lits, t_tmp, s_tmp, dirty);
                } else {
                    eq_const_mcx(b, e, m - 1, t_tmp, &[gate], dirty);
                }
                let k = t + m;
                b.cswap(t_tmp, reg_a[h - k], t_ext[k]);
                let i = wr - m;
                b.cx(gate, g_bit);
                b.cx(t_tmp, g_bit);
                b.cswap(g_bit, reg_a[i], reg_b[i]);
                b.cx(t_tmp, g_bit);
                b.cx(gate, g_bit);
            }
            if use_einhot && !s_pre.is_empty() {
                let mut lits = dec7.ctrls(b, l_max);
                lits.push((gate, false));
                crate::point_add::mask::mc_xor(b, &lits, t_tmp, s_tmp, dirty);
                dec7.clear(b);
            } else {
                eq_const_mcx(b, e, l_max, t_tmp, &[gate], dirty);
            }
        }
        b.cswap(gate, reg_b[wr - 1], t_ovf);
        b.cx(gate, sign);
        s_prof[5] += b.tof - p5; let p6 = b.tof;

        // 8+9. Gmeinsams-E exact in-place sweep: transform `e` from `clz_r` -> `hi_t` on `gate == 1` lanes!
        // Because `reg_a[wr - 1 - clz_r] == 1` (MSB of old r_cur), `(e == k - 1) & !reg_a[wr - k]` is
        // FALSE when `clz_r == k - 1` and TRUE iff iteration `k` just decremented `e` from `k` to `k - 1`!
        if l_max > 0 {
            let hi_temps: Vec<Q> = if use_einhot {
                let mut v = vec![c0, t_tmp];
                v.extend_from_slice(pool);
                v
            } else { Vec::new() };
            for k in (1..=l_max).rev() {
                let a_bit = reg_a[wr - k];
                if use_einhot && !hi_temps.is_empty() {
                    let mut lits1 = Vec::with_capacity(7);
                    lits1.push((gate, false));
                    lits1.push((a_bit, true));
                    for bit in 0..5 { lits1.push((e[bit], ((k >> bit) & 1) == 0)); }
                    crate::point_add::mask::mc_xor(b, &lits1, g_bit, &hi_temps, dirty);
                    let diff = k ^ (k - 1);
                    for bit in 0..5 {
                        if (diff >> bit) & 1 != 0 { b.cx(g_bit, e[bit]); }
                    }
                    let mut lits2 = Vec::with_capacity(7);
                    lits2.push((gate, false));
                    lits2.push((a_bit, true));
                    for bit in 0..5 { lits2.push((e[bit], (((k - 1) >> bit) & 1) == 0)); }
                    crate::point_add::mask::mc_xor(b, &lits2, g_bit, &hi_temps, dirty);
                } else {
                    b.x(a_bit);
                    eq_const_mcx(b, e, k, g_bit, &[gate, a_bit], dirty);
                    let diff = k ^ (k - 1);
                    for bit in 0..5 {
                        if (diff >> bit) & 1 != 0 { b.cx(g_bit, e[bit]); }
                    }
                    eq_const_mcx(b, e, k - 1, g_bit, &[gate, a_bit], dirty);
                    b.x(a_bit);
                }
            }
        }
        s_prof[6] += b.tof - p6;
    };

    let prof_tn = std::env::var_os("PROF_TN").is_some();
    let (mut p_act, mut p_pre, mut p_sub, p_a1u) = (0u64, 0u64, 0u64, 0u64);
    let t_init = b.tof;

    for t in 0..h {
        let wr = h - t;
        let tp0 = b.tof;

        // 1. Compute act = (e == 0) & (r_cur != 0), decrement e when (!act) & (r_cur != 0)
        nz_probe_pool(b, &reg_b[..wr], g_bit, None, &p_ext, dirty);
        eq_const_mcx(b, e, 0, c0, &[], dirty);
        b.ccx(g_bit, c0, act);
        eq_const_mcx(b, e, 0, c0, &[], dirty);
        b.x(act);
        b.ccx(g_bit, act, c0);
        b.x(act);
        cdec5(b, c0, e, &[&[t_tmp], pool].concat());
        b.x(act);
        b.ccx(g_bit, act, c0);
        b.x(act);
        nz_probe_pool(b, &reg_b[..wr], g_bit, None, &p_ext, dirty);
        p_act += b.tof - tp0;

        // 2. Cheap q=1 pre-step (ONLY when wr > 1 && t > 0!), reusing `act1 = q_hi` (|0> here):
        let tp1 = b.tof;
        if wr > 1 && t > 0 {
            let t_prev_t: Vec<Q> = (0..t).map(|k| reg_b[h - 1 - k]).collect();
            let t_cur_t: Vec<Q> = (0..t).map(|k| reg_a[h - k]).collect();
            let t_cur_all_t: Vec<Q> = (0..=t).map(|k| reg_a[h - k]).collect();

            b.begin();
            b.cx(act, g_bit);
            b.x(reg_b[wr - 1]);
            b.ccx(act, reg_b[wr - 1], t_ovf);
            b.x(reg_b[wr - 1]);
            tn_ge(b, &reg_a[1..wr], &reg_b[..wr - 1], g_bit, t_ovf, c0, dirty);
            b.x(reg_b[wr - 1]);
            b.ccx(act, reg_b[wr - 1], t_ovf);
            b.x(reg_b[wr - 1]);
            let cmp_r = b.end();

            b.begin();
            b.cx(act, t_tmp);
            if t == 1 {
                crate::point_add::mask::mcx_dirty(b, &[act, t_prev_t[0], t_cur_t[0]], t_tmp, dirty);
            } else {
                ttk_carry(b, &t_prev_t, &t_cur_t, act, t_tmp, dirty[0]);
            }
            let cmp_t = b.end();

            b.play(&cmp_r, false);
            b.play(&cmp_t, false);
            b.ccx(g_bit, t_tmp, act1);
            b.play(&cmp_t, true);
            b.play(&cmp_r, true);

            for &q in &reg_a[..wr] { b.x(q); }
            ttk_add(b, &reg_b[..wr], &reg_a[..wr], Some(act1), None);
            for &q in &reg_a[..wr] { b.x(q); }
            let mut t_prev_ext = Vec::with_capacity(t + 1);
            t_prev_ext.extend_from_slice(&t_prev_t);
            t_prev_ext.push(t_ovf);
            ttk_add(b, &t_cur_all_t, &t_prev_ext, Some(act1), None);
            for i in 0..wr { b.cswap(act1, reg_a[i], reg_b[i]); }
            for k in 0..=t { b.cswap(act1, t_cur_all_t[k], t_prev_ext[k]); }
            b.cx(act1, sign);
            // Exact 0-T uncomputation: t_ovf == old t_cur[t] == act1 on every lane -> clears q_hi back to |0>!
            b.cx(t_ovf, act1);
        }
        p_pre += b.tof - tp1;

        // 3. Single full Euclid substep (gated on act)!
        let tp2 = b.tof;
        run_substep(b, t, wr, q_max, act);
        p_sub += b.tof - tp2;

        // 5. Final `e` update when act == 1 and wr > 1:
        //    If r_cur != 0: e -= 1 (guaranteed e >= 1!).
        //    If r_cur == 0: r_prev == 1 << s and e == wr - 1 - s == clz_{wr}(reg_a) <= k_hi -> clear directly!
        if wr > 1 {
            nz_probe_pool(b, &reg_b[..wr - 1], g_bit, Some(act), &p_ext, dirty);
            cdec5(b, g_bit, e, &[&[t_tmp], pool].concat());
            b.x(g_bit);
            b.ccx(act, g_bit, t_ovf);
            b.x(g_bit);
            let k_hi = q_max.min(wr - 1);
            if k_hi > 0 {
                // reg_a[0..s]==0, reg_a[s]==1 (r_prev=1<<s), e == wr-1-s <= k_hi.
                // In reg_a[wr-1-k_hi .. wr], trailing zeros == s - (wr-1-k_hi) == k_hi - e!
                // Transform e -> (k_hi - e) mod 32 in place (gated on t_ovf), then XOR v2 -> 0!
                let base = wr - 1 - k_hi;
                for bit in 0..5 { b.cx(t_ovf, e[bit]); }
                let add_val = (k_hi + 1) & 31;
                for bit in 0..5 {
                    if (add_val >> bit) & 1 != 0 {
                        inc_mixed(b, t_ovf, &e[bit..], &[&[c0, t_tmp], pool].concat(), dirty);
                    }
                }
                v2_probe_pool(b, &reg_a[base..wr], e, k_hi, Some(t_ovf), c0, &p_ext, dirty);
            }
            b.x(g_bit);
            b.ccx(act, g_bit, t_ovf);
            b.x(g_bit);
            nz_probe_pool(b, &reg_b[..wr - 1], g_bit, Some(act), &p_ext, dirty);
        }

        // 6. Uncompute act via B[wr - 1] == act
        b.cx(reg_b[wr - 1], act);
    }

    if prof_tn {
        let tot = b.tof;
        let rem = tot.saturating_sub(t_init + p_act + p_pre + p_sub + p_a1u);
        eprintln!("[PROF_TN_V2 h={h} bank={} q={q_max}] tot={tot} init={t_init} act={p_act} pre={p_pre} sub={p_sub} a1u={p_a1u} end={rem}", bank.len());
        eprintln!("[PROF_SUB_V2 h={h}] clz+rot={} rdiv={} unrotB={} tmul+ge={} unrotR={} swap={} hi_t={} unclz={}", s_prof[0], s_prof[1], s_prof[2], s_prof[3], s_prof[4], s_prof[5], s_prof[6], s_prof[7]);
    }

    for k in 0..(h + 1) / 2 { b.swap(reg_a[k], reg_a[h - k]); }
    for k in 0..h / 2 { b.swap(reg_b[k], reg_b[h - 1 - k]); }

    // Step 7: Clear the sentinel bit `r_prev = 1 << s` which now sits at reg_a[h - s] (clz_{h+1}(reg_a) == s)!
    if s_bits > 0 {
        let rev_a_all: Vec<Q> = reg_a.iter().rev().copied().collect();
        v2_probe_pool(b, &rev_a_all, &e[..s_bits], s_max, None, c0, &p_ext, dirty);
        barrel_rot(b, &reg_a, &e[..s_bits], false);
        b.x(reg_a[h]);
        barrel_rot(b, &reg_a, &e[..s_bits], true);
        let rev_a_h: Vec<Q> = reg_a[..h].iter().rev().copied().collect();
        v2_probe_pool(b, &rev_a_h, &e[..s_bits], s_max, None, c0, &p_ext, dirty);
    } else {
        b.x(reg_a[h]);
    }

    negate_r(b, c0, t_tmp, pool);
    ge_probe_pool(b, &u[1..], r, sign, None, c0, &p_ext, dirty);
    b.x(sign);
}

/// Exact zero-ancilla `11`-wire Extended Euclid modular inverse transpose (`Schieb-Abstieg` + `Kommutator-Tausch`):
/// Maps `(u, r)` -> `(u, (-r^{-1}) mod u)` in place using `bank.len() >= 11` (`0` phase, `0` bank garbage).
/// Uses `q=1` pre-step (in-place via `q_hi -> t_ovf`), reuses `e[0..5]` as `clz_r` during `act == 1` (`e == 0`),
/// transforms `l0 -> hi_t` IN PLACE via unitary adjacent swaps, and eliminates `c0` + `act1` (+ `g_bit` when `bank.len() == 11`).
pub(super) fn transpose_narrow_11(b: &mut B, u: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) {
    use crate::point_add::arith::{ttk_add, ttk_carry};
    use crate::point_add::lehmer_inv::{
        barrel_rot, barrel_rot_gated, eq_const_mcx,
        ge_probe_pool, nz_probe_pool, v2_probe_pool,
    };
    let h = u.len();
    assert_eq!(r.len(), h);
    assert!(bank.len() >= 11, "transpose_narrow_11 needs bank.len() >= 11, got {}", bank.len());
    let q_max = std::env::var("NC90_TN_Q1").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(25).min(30);

    let sign = bank[0];
    let a_top = bank[1];
    let e = &bank[2..7];       // 5 bits: holds e between steps, reused as clz_r when act == 1!
    let act = bank[7];
    let q_hi = bank[8];
    let t_ovf = bank[9];
    let t_tmp = bank[10];
    let g_bit_opt = bank.get(11).copied();
    let extra = if bank.len() > 12 { &bank[12..] } else { &[][..] };

    let init_pool: Vec<Q> = [a_top, e[0], e[1], e[2], e[3], e[4], act, t_ovf, t_tmp]
        .into_iter().chain(g_bit_opt).chain(extra.iter().copied()).collect();
    let negate_r = |b: &mut B| {
        for &q in r { b.cx(sign, q); }
        let mut inc_p = Vec::with_capacity(1 + init_pool.len());
        inc_p.push(q_hi);
        inc_p.extend_from_slice(&init_pool);
        inc_mixed(b, sign, r, &inc_p, dirty);
        ttk_add(b, u, r, Some(sign), None);
    };

    // Step 0: pre-center r into (0, u/2) using sign = (2*r > u) = !(u[1..] >= r).
    ge_probe_pool(b, &u[1..], r, sign, None, q_hi, &init_pool, dirty);
    b.x(sign);
    negate_r(b);

    let mut reg_a = Vec::with_capacity(h + 1);
    reg_a.extend_from_slice(u);
    reg_a.push(a_top);
    let reg_b: Vec<Q> = r.to_vec();

    // Step 0.5: Left-align reg_a[..h] and reg_b[..h] by s = clz_h(u).min(s_max) using e[..s_bits].
    let s_bits = (h.ilog2() as usize).min(5);
    let s_max = (1usize << s_bits) - 1;
    let s_pool: Vec<Q> = [t_ovf, t_tmp, act].into_iter().chain(g_bit_opt).chain(extra.iter().copied()).collect();
    if s_bits > 0 {
        let rev_u: Vec<Q> = reg_a[..h].iter().rev().copied().collect();
        v2_probe_pool(b, &rev_u, &e[..s_bits], s_max, None, q_hi, &s_pool, dirty);
        barrel_rot(b, &reg_a[..h], &e[..s_bits], false);
        barrel_rot(b, &reg_b[..h], &e[..s_bits], false);
        b.begin();
        for k in (0..s_bits).rev() {
            let step = 1usize << k;
            let slice: Vec<Q> = reg_a[..step].iter().chain(&reg_b[..step]).copied().collect();
            nz_probe_pool(b, &slice, e[k], None, &s_pool, dirty);
            b.x(e[k]);
            if k > 0 {
                for i in 0..step {
                    b.cswap(e[k], reg_a[i], reg_a[i + step]);
                    b.cswap(e[k], reg_b[i], reg_b[i + step]);
                }
            }
        }
        for k in 1..s_bits {
            let step = 1usize << k;
            for i in 0..step {
                b.cswap(e[k], reg_a[i], reg_a[i + step]);
                b.cswap(e[k], reg_b[i], reg_b[i + step]);
            }
        }
        let v2p = b.end();
        b.play(&v2p, true);
    }

    b.x(reg_a[h]); // t_cur = 1

    let cdec5 = |b: &mut B, g: Q, reg: &[Q], p_w: &[Q]| {
        b.begin();
        inc_mixed(b, g, reg, p_w, dirty);
        let rec = b.end();
        b.play(&rec, true);
    };

    let cadd_0c0 = |b: &mut B, g: Q, dst: &[Q], src: &[Q]| {
        let n = dst.len();
        if n == 0 || src.is_empty() { return; }
        if n == 1 {
            b.ccx(g, src[0], dst[0]);
        } else if src.len() == n {
            ttk_add(b, src, dst, Some(g), None);
        } else {
            assert_eq!(src.len() + 1, n);
            if src.len() == 1 {
                crate::point_add::mask::mcx_dirty(b, &[g, src[0], dst[0]], dst[1], dirty);
                b.ccx(g, src[0], dst[0]);
            } else {
                ttk_add(b, src, &dst[..n - 1], Some(g), Some((dst[n - 1], dirty[0])));
            }
        }
    };

    let ccadd_comm = |b: &mut B, c1: Q, c2: Q, dst: &[Q], src: &[Q]| {
        let n = dst.len();
        if n == 0 || src.is_empty() { return; }
        if n == 1 {
            crate::point_add::mask::mcx_dirty(b, &[c1, c2, src[0]], dst[0], dirty);
            return;
        }
        let d_reg = &dirty[..n];
        let d_aux = dirty[n];
        for &q in dst { b.x(q); }
        ttk_add(b, d_reg, dst, Some(c1), None);
        for &q in dst { b.x(q); }
        if src.len() == n {
            ttk_add(b, src, d_reg, Some(c2), None);
        } else {
            assert_eq!(src.len() + 1, n);
            if src.len() == 1 {
                crate::point_add::mask::mcx_dirty(b, &[c2, src[0], d_reg[0]], d_reg[1], &dirty[n..]);
                b.ccx(c2, src[0], d_reg[0]);
            } else {
                ttk_add(b, src, &d_reg[..n - 1], Some(c2), Some((d_reg[n - 1], d_aux)));
            }
        }
        ttk_add(b, d_reg, dst, Some(c1), None);
        for &q in d_reg { b.x(q); }
        if src.len() == n {
            ttk_add(b, src, d_reg, Some(c2), None);
        } else if src.len() == 1 {
            crate::point_add::mask::mcx_dirty(b, &[c2, src[0], d_reg[0]], d_reg[1], &dirty[n..]);
            b.ccx(c2, src[0], d_reg[0]);
        } else {
            ttk_add(b, src, &d_reg[..n - 1], Some(c2), Some((d_reg[n - 1], d_aux)));
        }
        for &q in d_reg { b.x(q); }
    };

    let ge_0c0 = |b: &mut B, a: &[Q], d: &[Q], out: Q, g: Q, zero_pad_opt: Option<Q>| {
        let n = a.len();
        assert!(n == d.len() || n == d.len() + 1);
        if n == 1 {
            b.cx(g, out);
            b.x(a[0]);
            crate::point_add::mask::mcx_dirty(b, &[g, a[0], d[0]], out, dirty);
            b.x(a[0]);
            return;
        }
        if d.len() == n {
            for &q in a { b.x(q); }
            b.cx(g, out);
            ttk_carry(b, d, a, g, out, dirty[0]);
            for &q in a { b.x(q); }
        } else if let Some(zp) = zero_pad_opt {
            for &q in a { b.x(q); }
            b.cx(g, out);
            let mut dp = Vec::with_capacity(n);
            dp.extend_from_slice(d);
            dp.push(zp);
            ttk_carry(b, &dp, a, g, out, dirty[0]);
            for &q in a { b.x(q); }
        } else {
            let a_lo = &a[..n - 1];
            let a_hi = a[n - 1];
            let d0 = dirty[0];
            let d1 = dirty[1];
            b.cx(g, out);
            b.x(a_hi);
            let carry_lt = |b: &mut B| {
                if a_lo.len() == 1 {
                    b.x(a_lo[0]);
                    crate::point_add::mask::mcx_dirty(b, &[g, a_lo[0], d[0]], d0, &dirty[1..]);
                    b.x(a_lo[0]);
                } else {
                    for &q in a_lo { b.x(q); }
                    ttk_carry(b, d, a_lo, g, d0, d1);
                    for &q in a_lo { b.x(q); }
                }
            };
            carry_lt(b);
            b.ccx(d0, a_hi, out);
            carry_lt(b);
            b.ccx(d0, a_hi, out);
            b.x(a_hi);
        }
    };

    let sub_pool: Vec<Q> = g_bit_opt.into_iter().chain(extra.iter().copied()).collect();
    let step_pool: Vec<Q> = [t_tmp].into_iter().chain(sub_pool.iter().copied()).collect();

    for t in 0..h {
        let wr = h - t;

        // Outer 1: act = (e == 0) & (r_cur != 0), decrement e when !act & (r_cur != 0)
        nz_probe_pool(b, &reg_b[..wr], t_ovf, None, &step_pool, dirty);
        eq_const_mcx(b, e, 0, q_hi, &[], dirty);
        b.ccx(t_ovf, q_hi, act);
        eq_const_mcx(b, e, 0, q_hi, &[], dirty);
        b.x(act);
        b.ccx(t_ovf, act, q_hi);
        b.x(act);
        cdec5(b, q_hi, e, &step_pool);
        b.x(act);
        b.ccx(t_ovf, act, q_hi);
        b.x(act);
        nz_probe_pool(b, &reg_b[..wr], t_ovf, None, &step_pool, dirty);

        // Outer 2: Cheap q=1 pre-step (wr > 1 && t > 0) using q_hi as act1 -> leaves t_ovf == act1, q_hi == 0!
        // Guarantees hi_t >= 1 on every active lane entering run_substep (Fibonacci growth)!
        if wr > 1 && t > 0 {
            let t_prev_t: Vec<Q> = (0..t).map(|k| reg_b[h - 1 - k]).collect();
            let t_cur_t: Vec<Q> = (0..t).map(|k| reg_a[h - k]).collect();
            let t_cur_all_t: Vec<Q> = (0..=t).map(|k| reg_a[h - k]).collect();

            // t_ovf = act & (r_prev < 2*r_cur)  (uses t_tmp as temp wire!)
            b.begin();
            b.cx(act, t_ovf);
            b.x(reg_b[wr - 1]);
            b.ccx(act, reg_b[wr - 1], t_tmp);
            b.x(reg_b[wr - 1]);
            ge_0c0(b, &reg_a[1..wr], &reg_b[..wr - 1], t_ovf, t_tmp, g_bit_opt);
            b.x(reg_b[wr - 1]);
            b.ccx(act, reg_b[wr - 1], t_tmp);
            b.x(reg_b[wr - 1]);
            let cmp_r = b.end();

            // t_tmp = act & (t_prev + t_cur < 2^{t+1})
            b.begin();
            b.cx(act, t_tmp);
            if t == 1 {
                crate::point_add::mask::mcx_dirty(b, &[act, t_prev_t[0], t_cur_t[0]], t_tmp, dirty);
            } else {
                ttk_carry(b, &t_prev_t, &t_cur_t, act, t_tmp, dirty[0]);
            }
            let cmp_t = b.end();

            b.play(&cmp_r, false);
            b.play(&cmp_t, false);
            b.ccx(t_ovf, t_tmp, q_hi); // q_hi = act1
            b.play(&cmp_t, true);
            b.play(&cmp_r, true);

            // Execute q=1 pre-step gated on q_hi (= act1); t_ovf and t_tmp are |0>!
            for &q in &reg_a[..wr] { b.x(q); }
            ttk_add(b, &reg_b[..wr], &reg_a[..wr], Some(q_hi), None);
            for &q in &reg_a[..wr] { b.x(q); }
            let mut t_prev_ext = Vec::with_capacity(t + 1);
            t_prev_ext.extend_from_slice(&t_prev_t);
            t_prev_ext.push(t_ovf);
            ttk_add(b, &t_cur_all_t, &t_prev_ext, Some(q_hi), None);
            for i in 0..wr { b.cswap(q_hi, reg_a[i], reg_b[i]); }
            for k in 0..=t { b.cswap(q_hi, t_cur_all_t[k], t_prev_ext[k]); }
            b.cx(q_hi, sign);
            // Exact 0-T uncomputation: t_ovf == old t_cur[t] == act1!
            b.cx(t_ovf, q_hi);
        }
        // Entering run_substep: q_hi == 0, t_tmp == 0, t_ovf == act1 (0 or 1)!

        let k_lim = q_max.min(wr);
        let l_max = k_lim - 1;

        // Sub 1: e ^= clz_{wr}(B[0..wr]) gated on act (q_hi and t_tmp are clean!)
        let rev_b: Vec<Q> = reg_b[..wr].iter().rev().copied().collect();
        if l_max > 0 {
            v2_probe_pool(b, &rev_b, e, l_max, Some(act), q_hi, &step_pool, dirty);
        }
        // Sub 2: Rotate B[0..wr] left by e, GATED on act! (t_tmp is clean!)
        if l_max > 0 && wr > 1 {
            barrel_rot_gated(b, &reg_b[..wr], e, false, Some(act), t_tmp);
        }

        // Sub 3: Non-restoring in-place division of R = [A[0..wr], q_hi] by B[0..wr].
        // Note: t_ovf holds act1, so do NOT use t_ovf as 0-pad! Use cadd_0c0 (ttk_add with carry into reg_r[wr])!
        let mut reg_r = Vec::with_capacity(wr + 1);
        reg_r.extend_from_slice(&reg_a[..wr]);
        reg_r.push(q_hi);

        b.cx(act, t_tmp);
        if tn_nonrestoring() {
            // Stillstand-Teiler (non-rotating sliding-divisor division, 0 extra wires -> works at bank >= 11!)
            for k in 0..k_lim {
                let win = &reg_r[..=wr - k];
                let sl_d = &reg_b[k..wr];
                if k == 0 {
                    for &q in win { b.x(q); }
                } else {
                    for &q in win { b.cx(reg_r[wr - k + 1], q); }
                }
                cadd_0c0(b, t_tmp, win, sl_d);
                if k == 0 {
                    for &q in win { b.x(q); }
                } else {
                    for &q in win { b.cx(reg_r[wr - k + 1], q); }
                }
                b.cx(t_tmp, reg_r[wr - k]);
                if k <= l_max {
                    eq_const_mcx(b, e, k, t_tmp, &[act], dirty);
                }
            }
            // Note: in TN11, `e` can be nonzero when act==0, so MUST gate the barrel rotation on `act`!
            if l_max > 0 {
                barrel_rot_gated(b, &reg_r, e, TN_NR_ROT_DOWN, Some(act), t_tmp);
            }
            for i in (1..=wr).rev() {
                b.cswap(act, reg_r[i], reg_r[i - 1]);
            }
        } else {
        for step in 0..k_lim {
            if step == 0 {
                for &q in &reg_r { b.x(q); }
                cadd_0c0(b, t_tmp, &reg_r, &reg_b[..wr]);
                for &q in &reg_r { b.x(q); }
            } else {
                let d_start = step.max(1);
                let slice_r = &reg_r[d_start..];
                let slice_d = &reg_b[d_start..wr];
                for &q in slice_r { b.cx(reg_r[0], q); }
                cadd_0c0(b, t_tmp, slice_r, slice_d);
                for &q in slice_r { b.cx(reg_r[0], q); }
            }
            b.cx(t_tmp, reg_r[wr]);
            for i in (1..=wr).rev() {
                b.cswap(t_tmp, reg_r[i], reg_r[i - 1]);
            }
            if step <= l_max {
                eq_const_mcx(b, e, step, t_tmp, &[act], dirty);
            }
        }
        }
        // t_tmp is guaranteed |0> now! Use t_tmp as g_bit for final non-restoring correction!
        b.x(reg_r[0]);
        b.ccx(act, reg_r[0], t_tmp);
        b.x(reg_r[0]);
        let rem_slice = &reg_r[1..];
        if rem_slice.len() == 1 {
            b.ccx(t_tmp, reg_b[0], rem_slice[0]);
        } else {
            ttk_add(b, &reg_b[..wr], rem_slice, Some(t_tmp), None);
        }
        b.x(reg_r[0]);
        b.ccx(act, reg_r[0], t_tmp);
        b.x(reg_r[0]);

        // Sub 4: Restore B[0..wr] right by e, GATED on act! (t_tmp is clean |0>!)
        if l_max > 0 && wr > 1 {
            barrel_rot_gated(b, &reg_b[..wr], e, true, Some(act), t_tmp);
        }

        // Sub 5: Single-pass upward t_next = t_prev + q * t_cur AND uncompute R[0..l+1] -> 0!
        // t_ext[t] is t_ovf (= t_prev[t] == act1 entering this step)!
        let mut t_ext = Vec::with_capacity(h + 1);
        for k in 0..t { t_ext.push(reg_b[h - 1 - k]); }
        t_ext.push(t_ovf);
        for k in 0..wr { t_ext.push(reg_b[wr - 1 - k]); }
        let t_cur: Vec<Q> = (0..=t).map(|k| reg_a[h - k]).collect();

        if tn_nonrestoring() && k_lim <= wr && g_bit_opt.is_some() && !extra.is_empty() {
            // Rueckwaerts-Rest in TN11 (bank >= 13: gb = bank[11], c0 = bank[12], pool = &bank[13..])!
            let gb = g_bit_opt.unwrap();
            let c0 = extra[0];
            let nr_pool = &extra[1..];
            b.cx(act, t_tmp);
            let w0 = &t_ext[..t + 1];
            b.x(reg_r[0]);
            b.ccx(t_tmp, reg_r[0], gb);
            b.x(reg_r[0]);
            b.begin();
            tn_cadd(b, gb, w0, &t_cur, c0, c0, gb, nr_pool, dirty);
            let rec = b.end();
            b.play(&rec, true);
            b.x(reg_r[0]);
            b.ccx(t_tmp, reg_r[0], gb);
            b.x(reg_r[0]);
            for s in 0..k_lim {
                let idx = t_ext[s + t + 1];
                let win = &t_ext[s..s + t + 2];
                b.x(reg_r[s + 1]);
                b.x(idx);
                b.and_c(reg_r[s + 1], idx, c0);
                b.ccx(c0, t_tmp, gb);
                b.and_u(reg_r[s + 1], idx, c0);
                b.x(idx);
                b.x(reg_r[s + 1]);
                b.cswap(t_tmp, reg_r[s], idx);
                b.cx(t_tmp, idx);
                for &w in win { b.cx(gb, w); }
                tn_cadd(b, t_tmp, win, &t_cur, c0, c0, gb, nr_pool, dirty);
                for &w in win { b.cx(gb, w); }
                b.cx(t_tmp, idx);
                b.cx(t_tmp, reg_r[s]);
                if s <= l_max {
                    eq_const_mcx(b, e, s, t_tmp, &[act], dirty);
                }
                b.cx(t_tmp, idx);
                b.cx(t_tmp, reg_r[s]);
                b.x(reg_r[s + 1]);
                b.ccx(t_tmp, reg_r[s + 1], gb);
                b.x(reg_r[s + 1]);
            }
        } else if let Some(gb) = g_bit_opt {
            b.cx(act, t_tmp);
            for j in 0..k_lim {
                let w_slice = (t + 2).min(t_ext.len() - j);
                let has_top = w_slice == t + 2;
                let is_valid_eq = j <= l_max;
                if has_top && is_valid_eq {
                    eq_const_mcx(b, e, j, t_ext[j + t + 1], &[act], dirty);
                }
                b.ccx(t_tmp, reg_r[j], gb);
                cadd_0c0(b, gb, &t_ext[j..j + w_slice], &t_cur);
                b.ccx(t_tmp, reg_r[j], gb);
                ge_0c0(b, &t_ext[j..j + w_slice], &t_cur, reg_r[j], t_tmp, Some(gb));
                if is_valid_eq {
                    if has_top {
                        eq_const_mcx(b, e, j, gb, &[act], dirty);
                        b.cx(gb, t_ext[j + t + 1]);
                        b.cx(gb, t_tmp);
                        eq_const_mcx(b, e, j, gb, &[act], dirty);
                    } else {
                        eq_const_mcx(b, e, j, t_tmp, &[act], dirty);
                    }
                }
            }
        } else {
            // Single-tmp 11-wire fast Sub 5 (Leiter-Rutsch): compute (act & e >= j & reg_r[j]) and (act & e >= j)
            // on demand into `t_tmp` via ge_const_cubes_mcx -> 1x cadd_0c0 instead of 4x commutator!
            use crate::point_add::lehmer_inv::ge_const_cubes_mcx;
            for j in 0..k_lim {
                let w_slice = (t + 2).min(t_ext.len() - j);
                let has_top = w_slice == t + 2;
                let is_valid_eq = j <= l_max;
                if has_top && is_valid_eq {
                    eq_const_mcx(b, e, j, t_ext[j + t + 1], &[act], dirty);
                }
                // 1. t_tmp = act & (e >= j) & reg_r[j]
                if j == 0 {
                    b.ccx(act, reg_r[0], t_tmp);
                } else {
                    ge_const_cubes_mcx(b, e, j, t_tmp, &[act, reg_r[j]], dirty);
                }
                cadd_0c0(b, t_tmp, &t_ext[j..j + w_slice], &t_cur);
                if j == 0 {
                    b.ccx(act, reg_r[0], t_tmp);
                } else {
                    ge_const_cubes_mcx(b, e, j, t_tmp, &[act, reg_r[j]], dirty);
                }
                // 2. ge_0c0 gated on act & (e >= j)
                if j == 0 {
                    ge_0c0(b, &t_ext[j..j + w_slice], &t_cur, reg_r[0], act, Some(t_tmp));
                } else {
                    ge_const_cubes_mcx(b, e, j, t_tmp, &[act], dirty);
                    ge_0c0(b, &t_ext[j..j + w_slice], &t_cur, reg_r[j], t_tmp, None);
                    ge_const_cubes_mcx(b, e, j, t_tmp, &[act], dirty);
                }
                if has_top && is_valid_eq {
                    eq_const_mcx(b, e, j, t_ext[j + t + 1], &[act], dirty);
                }
            }
        }

        // Sub 6: Un-rotate R right by (e + 1), GATED on act!
        for i in 0..wr {
            b.cswap(act, reg_r[i], reg_r[i + 1]);
        }
        if l_max > 0 {
            barrel_rot_gated(b, &reg_r, e, true, Some(act), t_tmp);
        }

        // Sub 7: COMBINED SWAP using monotonic g_active in `t_tmp` and `q_hi` as g_bit!
        for i in 0..wr.saturating_sub(l_max) {
            b.cswap(act, reg_a[i], reg_b[i]);
        }
        for k in 0..=t {
            b.cswap(act, reg_a[h - k], t_ext[k]);
        }
        if l_max > 0 {
            b.cx(act, t_tmp);
            for m in 1..=l_max {
                eq_const_mcx(b, e, m - 1, t_tmp, &[act], dirty);
                let k = t + m;
                b.cswap(t_tmp, reg_a[h - k], t_ext[k]);
                let i = wr - m;
                b.cx(act, q_hi);
                b.cx(t_tmp, q_hi);
                b.cswap(q_hi, reg_a[i], reg_b[i]);
                b.cx(t_tmp, q_hi);
                b.cx(act, q_hi);
            }
            eq_const_mcx(b, e, l_max, t_tmp, &[act], dirty);
        }
        b.cswap(act, reg_b[wr - 1], t_ovf);
        b.cx(act, sign);

        // Sub 8+9 (Schieb-Abstieg): Exact zero-ancilla in-place unitary `e: l0 -> hi_t`!
        if l_max > 0 {
            for m in (1..=l_max).rev() {
                let k = m.trailing_zeros() as usize;
                let a_bit = reg_a[wr - m];
                for bit in 0..k {
                    b.cx(e[k], e[bit]);
                }
                b.x(a_bit);
                let mut cc = Vec::with_capacity(6);
                cc.push(act);
                cc.push(a_bit);
                for bit in 0..5 {
                    if bit == k { continue; }
                    let want_one = if bit < k { true } else { ((m >> bit) & 1) != 0 };
                    if !want_one { b.x(e[bit]); }
                    cc.push(e[bit]);
                }
                crate::point_add::mask::mcx_dirty(b, &cc, e[k], dirty);
                for bit in 0..5 {
                    if bit == k { continue; }
                    let want_one = if bit < k { true } else { ((m >> bit) & 1) != 0 };
                    if !want_one { b.x(e[bit]); }
                }
                b.x(a_bit);
                for bit in 0..k {
                    b.cx(e[k], e[bit]);
                }
            }
        }

        // Outer 5: Final `e` update when act == 1 && wr > 1 (guaranteed e >= 1 when r_cur != 0!):
        if wr > 1 {
            nz_probe_pool(b, &reg_b[..wr - 1], q_hi, Some(act), &step_pool, dirty);
            cdec5(b, q_hi, e, &step_pool);
            b.x(q_hi);
            b.ccx(act, q_hi, t_ovf);
            b.x(q_hi);
            let k_hi = q_max.min(wr - 1);
            let base = wr - 1 - k_hi;
            for m in 1..=k_hi {
                let pos = wr - 1 - m;
                let mut cc = Vec::with_capacity(2 + (pos - base));
                cc.push(t_ovf);
                cc.push(reg_a[pos]);
                for idx in base..pos {
                    b.x(reg_a[idx]);
                    cc.push(reg_a[idx]);
                }
                crate::point_add::mask::mcx_dirty(b, &cc, t_tmp, dirty);
                for bit in 0..5 {
                    if (m >> bit) & 1 != 0 { b.cx(t_tmp, e[bit]); }
                }
                crate::point_add::mask::mcx_dirty(b, &cc, t_tmp, dirty);
                for idx in base..pos {
                    b.x(reg_a[idx]);
                }
            }
            b.x(q_hi);
            b.ccx(act, q_hi, t_ovf);
            b.x(q_hi);
            nz_probe_pool(b, &reg_b[..wr - 1], q_hi, Some(act), &step_pool, dirty);
        }

        // Outer 6: Uncompute act via B[wr - 1] == act
        b.cx(reg_b[wr - 1], act);
    }

    for k in 0..(h + 1) / 2 { b.swap(reg_a[k], reg_a[h - k]); }
    for k in 0..h / 2 { b.swap(reg_b[k], reg_b[h - 1 - k]); }

    // Step 7: Clear sentinel `1 << s` at reg_a[h - s] using e[..s_bits].
    if s_bits > 0 {
        let rev_a_all: Vec<Q> = reg_a.iter().rev().copied().collect();
        v2_probe_pool(b, &rev_a_all, &e[..s_bits], s_max, None, q_hi, &s_pool, dirty);
        barrel_rot(b, &reg_a, &e[..s_bits], false);
        b.x(reg_a[h]);
        barrel_rot(b, &reg_a, &e[..s_bits], true);
        let rev_a_h: Vec<Q> = reg_a[..h].iter().rev().copied().collect();
        v2_probe_pool(b, &rev_a_h, &e[..s_bits], s_max, None, q_hi, &s_pool, dirty);
    } else {
        b.x(reg_a[h]);
    }

    negate_r(b);
    ge_probe_pool(b, &u[1..], r, sign, None, q_hi, &init_pool, dirty);
    b.x(sign);
}


#[cfg(test)]
mod tn_tests {
    use super::*;
    use crate::point_add::frogdrop_sched::N;
    use crate::point_add::tests_frogdrop::run;

    fn put_bits(state: &mut [u64], qs: &[Q], lane: usize, val: &N) {
        for (i, &q) in qs.iter().enumerate() {
            if val.bit(i) {
                state[q.0 as usize] |= 1u64 << lane;
            }
        }
    }

    #[test]
    fn tn_exact_h8_and_h119() {
        {
            let h = 8usize;
            let mut b = B::new();
            let u = b.alloc_n(h);
            let r = b.alloc_n(h);
            let bank = b.alloc_n(19);
            let dirty = b.alloc_n(32);
            transpose_narrow(&mut b, &u, &r, &bank, &dirty);
            let t_h8 = b.tof;
            let mut init = vec![0u64; b.peak as usize];
            let mut want = vec![0u64; b.peak as usize];
            for (di, &dq) in dirty.iter().enumerate() {
                let pat = 0xA5A5_5A5A_1234_5678u64.rotate_left(di as u32);
                init[dq.0 as usize] = pat;
                want[dq.0 as usize] = pat;
            }
            let mut pairs = vec![(1u64, 0u64), (3, 1), (3, 2), (4, 1), (4, 3), (5, 1), (5, 2), (5, 3), (5, 4), (6, 1), (6, 5), (7, 3), (8, 3), (8, 5), (12, 5), (16, 7), (254, 125), (254, 1), (255, 1), (255, 254), (255, 127), (255, 128)];
            let mut st = 0x1234_5678_9abc_def1u64;
            let mut next = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; st };
            let gcd = |mut a: u64, mut b: u64| { while b != 0 { let t = a % b; a = b; b = t; } a };
            while pairs.len() < 64 {
                let uu = ((next() % 127) * 2 + 3) as u64;
                let rr = (next() % (uu - 1)) + 1;
                if gcd(uu, rr) == 1 { pairs.push((uu, rr)); }
            }
            for (lane, &(uu, rr)) in pairs.iter().enumerate() {
                put_bits(&mut init, &u, lane, &N::from(uu));
                put_bits(&mut init, &r, lane, &N::from(rr));
                put_bits(&mut want, &u, lane, &N::from(uu));
                let inv_neg = if uu == 1 { 0 } else {
                    let mut k = 1u64;
                    while (k * rr) % uu != uu - 1 { k += 1; }
                    k
                };
                put_bits(&mut want, &r, lane, &N::from(inv_neg));
            }
            b.flush_dependency();
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0, "h=8 phase error: {:#x}", sim.phase);
            for (i, (&got, &exp)) in sim.q.iter().zip(&want).enumerate() {
                assert_eq!(got, exp, "h=8 mismatch at wire {i}: got={got:#x} exp={exp:#x}");
            }
            eprintln!("[TN_TEST h=8] 64/64 EXACT PASS! phase=0, bank=0, dirty=intact, tof={t_h8}");
        }
        {
            let h = 119usize;
            let mut b = B::new();
            let u = b.alloc_n(h);
            let r = b.alloc_n(h);
            let bank = b.alloc_n(19);
            let dirty = b.alloc_n(256);
            transpose_narrow(&mut b, &u, &r, &bank, &dirty);
            eprintln!("[TN_TEST h=119 bank=19] ops={} tof={} peak={}", b.ops.len(), b.tof, b.peak);
            let mut init = vec![0u64; b.peak as usize];
            let mut want = vec![0u64; b.peak as usize];
            for (di, &dq) in dirty.iter().enumerate() {
                let pat = 0xDEAD_BEEF_CAFE_BABEu64.rotate_left(di as u32);
                init[dq.0 as usize] = pat;
                want[dq.0 as usize] = pat;
            }
            let mut st = 0x9e37_79b9_7f4a_7c15u64;
            let mut next = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; st };
            let mask119: u128 = (1u128 << 119) - 1;
            let gcd128 = |mut a: u128, mut b: u128| { while b != 0 { let t = a % b; a = b; b = t; } a };
            let modinv128 = |a: u128, m: u128| -> u128 {
                let (mut r0, mut r1) = (m as i128, a as i128);
                let (mut t0, mut t1) = (0i128, 1i128);
                while r1 != 0 {
                    let q = r0 / r1;
                    (r0, r1) = (r1, r0 - q * r1);
                    (t0, t1) = (t1, t0 - q * t1);
                }
                assert_eq!(r0, 1);
                let inv = t0.rem_euclid(m as i128) as u128;
                (m - inv) % m
            };
            for lane in 0..64 {
                let (uu, rr) = loop {
                    let lo = next() as u128;
                    let hi = next() as u128;
                    let sh = (lane % 16) as u32; let uu_raw = ((((hi << 64) | lo) & mask119) | (1u128 << 118)) >> sh; let uu = if lane % 3 == 0 { uu_raw & !1u128 } else { uu_raw | 1u128 }; if uu < 3 { continue; }
                    let rlo = next() as u128;
                    let rhi = next() as u128;
                    let rr = (((rhi << 64) | rlo) & mask119) % uu;
                    if rr > 0 && gcd128(uu, rr) == 1 { break (uu, rr); }
                };
                let inv_neg = modinv128(rr, uu);
                let u_n = N::from(uu as u64) + (N::from((uu >> 64) as u64) << 64);
                let r_n = N::from(rr as u64) + (N::from((rr >> 64) as u64) << 64);
                let inv_n = N::from(inv_neg as u64) + (N::from((inv_neg >> 64) as u64) << 64);
                put_bits(&mut init, &u, lane, &u_n);
                put_bits(&mut init, &r, lane, &r_n);
                put_bits(&mut want, &u, lane, &u_n);
                put_bits(&mut want, &r, lane, &inv_n);
            }
            b.flush_dependency();
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0, "h=119 phase error: {:#x}", sim.phase);
            for (i, (&got, &exp)) in sim.q.iter().zip(&want).enumerate() {
                assert_eq!(got, exp, "h=119 mismatch at wire {i}: got={got:#x} exp={exp:#x}");
            }
            eprintln!("[TN_TEST h=119] 64/64 EXACT PASS! phase=0, bank=0, dirty=intact!");
        }
    }

    #[test]
    fn transpose_narrow_11_exact() {
        use crate::point_add::frogdrop_sched::N;
        use crate::point_add::tests_frogdrop::run;
        fn put_bits(w: &mut [u64], reg: &[Q], lane: usize, v: &N) {
            for (i, &q) in reg.iter().enumerate() {
                if v.bit(i) { w[q.0 as usize] |= 1u64 << lane; }
            }
        }
        for (h, bk) in [(8usize, 11usize), (8, 12), (8, 13), (8, 17), (117, 17), (117, 18), (123, 11), (119, 19)] {
            let mut b = B::new();
            let u = b.alloc_n(h);
            let r = b.alloc_n(h);
            let bank = b.alloc_n(bk);
            let dirty = b.alloc_n(256);
            transpose_narrow_11(&mut b, &u, &r, &bank, &dirty);
            let tof = b.tof;
            eprintln!("[TN11_TEST h={h} bank={bk}] ops={} tof={tof} peak={}", b.ops.len(), b.peak);
            let mut init = vec![0u64; b.peak as usize];
            let mut want = vec![0u64; b.peak as usize];
            for (di, &dq) in dirty.iter().enumerate() {
                let pat = 0xDEAD_BEEF_CAFE_BABEu64.rotate_left(di as u32);
                init[dq.0 as usize] = pat;
                want[dq.0 as usize] = pat;
            }
            let mut st = 0x9e37_79b9_7f4a_7c15u64 ^ (h as u64);
            let mut next = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; st };
            let mask_h: u128 = (1u128 << h) - 1;
            let gcd128 = |mut a: u128, mut b: u128| { while b != 0 { let t = a % b; a = b; b = t; } a };
            let modinv128 = |a: u128, m: u128| -> u128 {
                let (mut r0, mut r1) = (m as i128, a as i128);
                let (mut t0, mut t1) = (0i128, 1i128);
                while r1 != 0 {
                    let q = r0 / r1;
                    (r0, r1) = (r1, r0 - q * r1);
                    (t0, t1) = (t1, t0 - q * t1);
                }
                assert_eq!(r0, 1);
                let inv = t0.rem_euclid(m as i128) as u128;
                (m - inv) % m
            };
            for lane in 0..64 {
                let (uu, rr) = loop {
                    let lo = next() as u128;
                    let hi = next() as u128;
                    let sh = if h == 8 { (lane % 4) as u32 } else { (lane % 16) as u32 };
                    let uu_raw = ((((hi << 64) | lo) & mask_h) | (1u128 << (h - 1))) >> sh;
                    let uu = if lane % 3 == 0 { uu_raw & !1u128 } else { uu_raw | 1u128 };
                    if uu < 3 { continue; }
                    let rlo = next() as u128;
                    let rhi = next() as u128;
                    let rr = (((rhi << 64) | rlo) & mask_h) % uu;
                    if rr > 0 && gcd128(uu, rr) == 1 { break (uu, rr); }
                };
                let inv_neg = modinv128(rr, uu);
                let u_n = N::from(uu as u64) + (N::from((uu >> 64) as u64) << 64);
                let r_n = N::from(rr as u64) + (N::from((rr >> 64) as u64) << 64);
                let inv_n = N::from(inv_neg as u64) + (N::from((inv_neg >> 64) as u64) << 64);
                put_bits(&mut init, &u, lane, &u_n);
                put_bits(&mut init, &r, lane, &r_n);
                put_bits(&mut want, &u, lane, &u_n);
                put_bits(&mut want, &r, lane, &inv_n);
            }
            b.flush_dependency();
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0, "h={h} bank={bk} phase error: {:#x}", sim.phase);
            for (i, (&got, &exp)) in sim.q.iter().zip(&want).enumerate() {
                assert_eq!(got, exp, "h={h} bank={bk} mismatch at wire {i}: got={got:#x} exp={exp:#x}");
            }
            eprintln!("[TN11_TEST h={h} bank={bk}] 64/64 EXACT PASS! phase=0, bank=0, dirty=intact, tof={tof}");
        }
    }

}
