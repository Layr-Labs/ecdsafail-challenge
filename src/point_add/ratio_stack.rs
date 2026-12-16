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
    ][h - 24]
}

// Sampled schedules, not worst-case bounds. The taper on the
// ordinary stack also budgets half a bit per tick with headroom.
// See trace_sampling_audit for the joint event (time or width).
fn slots(h: usize) -> usize {
    [
        56, 58, 60, 62, 65, 67, 69, 71, 73, 76, 78, 80, 82,
        84, 86, 89, 91, 93, 95, 97, 99, 102, 104, 106, 108, 109,
    ][h - 24]
}

fn walk_span(h: usize, gcd: bool, limit: usize, i: usize, coeff: bool) -> usize {
    // Below 40 the live reciprocal fits even for an unusually
    // long initial division. Keep those operand spans exact.
    let bounded = (24..=48).contains(&h) && (!gcd || h >= 40);
    let head = if h == 45 { 25 } else { 27 };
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
    walk_impl(b, x, md, out, pool, dirty, split, None);
}

// Only the phase replay may leave x changed across the midpoint.
// It observes the final stack and both continuants, then reverses
// the entire walk, including all temporary moves of the input.
#[cfg(test)]
pub(super) fn close_denominator(
    b: &mut B, x: &[Q], out: &[Q], pool: &[Q], dirty: &[Q], masks: &[(Q, BitId)],
) {
    walk_impl(b, x, None, out, pool, dirty, true, Some(masks));
}

fn walk_impl(
    b: &mut B, x: &[Q], md: Option<&[Q]>, out: &[Q], pool: &[Q], dirty: &[Q], split: bool,
    close: Option<&[(Q, BitId)]>,
) {
    let h = out.len();
    if h >= 47 {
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
    let joint = close.is_some() || (taper && split && md.is_some() && h <= 45);
    let mut pair = vec![];
    let mut segments = Vec::new();
    let mut loans = Vec::new();
    let mut next = 3;
    // For h=39..41 the unused divisor suffix alone cannot hold both
    // continuants. Release one high dividend bit per three path slots
    // until even the final tick fits. Only the phase replay does this.
    let borrow = if close.is_some() && taper && (39..=41).contains(&h) {
        (2 * h).saturating_sub(work.len() + r.len().saturating_sub(span(ticks, false)))
    } else { 0 };
    for len in 1..=ticks {
        let n = span(len, false);
        let (p, extra) = path.split_at(len + 1);
        let bank = if close.is_some() {
            let k = span(len, true);
            let private = [work, &marked[len + 2..]].concat();
            let high = a.len() - 1 - loans.len();
            if loans.len() < borrow && len >= next && high >= span(len - 2, false) {
                // z is the previous idle flag. If z=1 the three slots
                // are 101, 011 or 111 after one, two or more idle ticks.
                // The first pattern starts with the final swap marker.
                // A bit above the active span two ticks ago can be set
                // only in the last pattern. Encode 111 with a set bit
                // as 001, an otherwise impossible triple. The walk never
                // moves these positions again on a parked branch.
                assert!(len >= h + 2);
                let q = a[high];
                let (x, y, z) = (p[len - 2], p[len - 1], p[len]);
                // Both altered slots have direct path masks. Apply their
                // XOR difference once here, outside the reversible tape.
                let segment = b.end();
                b.play(&segment, false);
                segments.push(segment);
                for &(wire, mask) in close.unwrap() {
                    if wire == x || wire == y { b.z_if(q, mask); }
                }
                b.begin();
                b.cx(q, x);
                b.cx(q, y);
                b.x(x);
                b.x(y);
                crate::point_add::lehmer_inv::trial_mcx(b, &[x, y, z], q, &[up], dirty);
                b.x(y);
                b.x(x);
                loans.push(q);
                next = len + 3;
            }
            let need = 2 * k - loans.len();
            let take = need.saturating_sub(r.len().saturating_sub(n));
            let mut dst = private[..take].to_vec();
            dst.extend_from_slice(&r[r.len() - (need - take)..]);
            dst.extend_from_slice(&loans);
            relocate(b, &mut pair, &dst);
            if len == 1 { b.x(pair[1]); }
            private[take..].to_vec()
        } else if joint {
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
            if md.is_some() { b.cx(swap, w[used]); }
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
    if let Some(masks) = close {
        let trace = b.end();
        b.play(&trace, false);
        assert_eq!(pair.len(), 2 * h);
        // In the open walk the last swap exchanges v and the first
        // h path bits. The other coefficient u stays in data[..h].
        for &(wire, mask) in masks {
            let source = if let Some(i) = out.iter().position(|&q| q == wire) {
                pair[2*i+1]
            } else if let Some(i) = data[..h].iter().position(|&q| q == wire) {
                pair[2*i]
            } else if let Some(i) = data[h..2*h].iter().position(|&q| q == wire) {
                path[i]
            } else if marked.contains(&wire) {
                wire
            } else {
                continue;
            };
            b.z_if(source, mask);
        }
        b.play(&trace, true);
        for segment in segments.iter().rev() { b.play(segment, true); }
        return;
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
    // At h=47,48 store exchange parity during the forward walk
    // and lend all remaining scratch to the pop. Only h=49
    // still needs to reconstruct parity from the final suffix.
    assert!((47..=49).contains(&h));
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
    ] {
        if h <= 49 { assert_eq!(limit, continuant_limit(h)); }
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
            let ra = walk_span(h, gcd, limit, i, false);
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
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    std::thread::scope(|scope| {
        for h in 24usize..=49 {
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

// One slot per tick, with the high digit implicit in the untagged
// centre. A quotient with k payload bits has k blank ascents (00),
// a first descent (01), then k tagged descents (1b, MSB first).
// The depth counts ascents less tagged descents. It returns to zero
// at each quotient boundary. Terminal (1,0) only takes blank ascents,
// so the final depth also gives the amount of idle padding.
fn tagged_gcd(b: &mut B, a: &[Q], r: &[Q], tape: &[Q], count: &[Q], dirty: &[Q]) {
    use crate::point_add::lehmer_inv::{ge_probe_pool_fresh, nz_probe_pool_fresh};
    let h = a.len();
    let ticks = continuant_limit(h);
    let (ctrl, all) = tape.split_at(4);
    let (up, down, phase, carry) = (ctrl[0], ctrl[1], ctrl[2], ctrl[3]);
    for i in 0..ticks {
        // Reverse growth is at most a doubling per remaining tick,
        // including a descent that restores the shifted divisor.
        let n = gcd_span(h, i).min(ticks - i + 1);
        let (a, r) = (&a[..n], &r[..n]);
        let (tag, bit) = (all[2*i], all[2*i+1]);
        let work = &all[2*i+2..all.len()-2*n];
        b.swap(phase, tag);
        ge_probe_pool_fresh(b, &a[1..], r, up, None, carry, work, dirty);
        b.x(down);
        b.cx(up, down);
        ratio_trial(b, a, r, bit, Some(down), carry, work);

        // Ascents and continuations are disjoint. Complementing the
        // counter on continuations turns one increment into +/-1.
        for &q in count { b.cx(tag, q); }
        b.cx(tag, up);
        inc_mixed(b, up, count, work, dirty);
        b.cx(tag, up);
        for &q in count { b.cx(tag, q); }
        nz_probe_pool_fresh(b, count, phase, Some(down), work, dirty);
        move_divisor(b, r, up, phase);
        b.cx(phase, down);
        cswap_regs(b, down, a, r);
        b.cx(phase, down);
        // The leading digit on every first descent is one.
        b.cx(down, up);
        b.x(up);
        b.cx(tag, down);
        b.x(tag);
        b.ccx(tag, bit, down);
        b.x(tag);
    }
    b.x(a[0]);
}

// Mirror the tagged run to the left of its centre. A live prefix
// guarantees that the corresponding left tag and digit are blank.
// After moving a tag, the same prefix can be erased from that side.
// Split long ladders at a retained prefix if scratch is scarce.
fn mirror_run(b: &mut B, slots: &[Q], mid: usize, start: usize, end: usize,
              live: Q, pad: &[Q]) {
    if start >= end { return; }
    let stop = end.min(start + pad.len());
    let prev = |d: usize| if d == start { live } else { pad[d-start-1] };
    for d in start..stop {
        let (l, r) = (2*(mid-d), 2*(mid+d));
        let take = pad[d-start];
        b.and_c(prev(d), slots[r], take);
        b.cx(take, slots[r]);
        b.cx(take, slots[l]);
        b.cswap(take, slots[l+1], slots[r+1]);
    }
    if stop < end {
        let last = stop - start - 1;
        for d in (start..stop-1).rev() {
            b.and_u(prev(d), slots[2*(mid-d)], pad[d-start]);
        }
        mirror_run(b, slots, mid, stop, end, pad[last], &pad[..last]);
        for d in start..stop-1 {
            b.and_c(prev(d), slots[2*(mid-d)], pad[d-start]);
        }
    }
    for d in (start..stop).rev() {
        b.and_u(prev(d), slots[2*(mid-d)], pad[d-start]);
    }
}

fn reverse_tagged(b: &mut B, slots: &[Q], pad: &[Q], depth: usize) {
    let ticks = slots.len()/2;
    assert!(pad.len() * (pad.len()+1) / 2 >= depth-1);
    // Scan from low to high. Earlier runs now stop below mid-1,
    // future runs start at or above mid+1. Only the run centred
    // here can have a tag at mid+1, and mid-1 is always blank
    // on that branch. The centre digit stays on its own wire.
    for mid in 1..ticks-1 {
        // On a tape starting at h=depth+1, the dividend at tick
        // j=mid-k is below 2^(h+1/2-2j/5) by continuant dominance.
        // A k-bit payload requires a dividend of at least 2^k.
        let bound = (5 * (depth + 1) + 2).saturating_sub(2 * mid) / 3;
        let k = depth.min(mid).min(ticks-1-mid).min(bound);
        let (l, r) = (2*(mid-1), 2*(mid+1));
        b.cswap(slots[r], slots[l+1], slots[r+1]);
        b.swap(slots[l], slots[r]);
        mirror_run(b, slots, mid, 2, k+1, slots[l], pad);
    }
    for i in 0..ticks/2 {
        for j in 0..2 { b.swap(slots[2*i+j], slots[2*(ticks-1-i)+j]); }
    }
}

fn tagged_transpose(b: &mut B, u: &[Q], r: &[Q], w: &[Q], flip: Q, dirty: &[Q]) {
    let h = u.len();
    let ticks = continuant_limit(h);
    let (count, free) = w.split_at(ticks.ilog2() as usize + 1);
    let all: Vec<_> = free.iter().copied()
        .chain((0..h).rev().flat_map(|i| [u[i], r[i]])).collect();
    b.begin();
    tagged_gcd(b, u, r, &all, count, dirty);
    let trace = b.end();
    b.play(&trace, false);
    b.cx(count[0], flip);
    if ticks % 2 == 1 { b.x(flip); }
    // Mirror before moving the gap: the absolute tick bound in
    // reverse_tagged counts real quotients from the start of the tape.
    // After reversal the idle slots are a single blank prefix.
    let (slot, spare) = all[4..].split_at(2*ticks);
    reverse_tagged(b, slot, &[&all[..4], spare].concat(), h-1);
    for track in 0..2 {
        let wires: Vec<_> = slot[track..].iter().step_by(2).copied().collect();
        barrel_rot(b, &wires, count, true);
    }
    b.play(&trace, true);
}

fn shrink_gcd(b: &mut B, a: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) {
    let h = a.len();
    let ticks = continuant_limit(h);
    let (w, tape) = bank.split_at(4);
    let (phase, up, down, bit) = (w[0], w[1], w[2], w[3]);
    let all: Vec<_> = tape
        .iter()
        .copied()
        .chain((0..h).rev().flat_map(|i| [a[i], r[i]]))
        .collect();
    let idle_up = narrow_staged();
    b.x(all[0]);
    for len in 1..=ticks {
        let n = gcd_span(h, len - 1);
        let (a, r) = (&a[..n], &r[..n]);
        let p = &all[..=len];
        let stop = all[len + 1];
        // At (1,0) the ascent comparison always succeeds, rotating
        // a zero into itself. No separate nonzero test or stop bit.
        let pad = &all[len + 2 - usize::from(idle_up)..all.len() - 2 * n];
        if idle_up {
            b.x(down);
            crate::point_add::lehmer_inv::ge_probe_pool_fresh(b, &a[1..], r, up, None, bit, pad, dirty);
        } else {
            crate::point_add::lehmer_inv::nz_probe_pool_fresh(b, r, down, None, pad, dirty);
            b.x(stop);
            b.cx(down, stop);
            crate::point_add::lehmer_inv::ge_probe_pool_fresh(b, &a[1..], r, up, Some(down), bit, pad, dirty);
        }
        b.cx(up, down);
        ratio_trial(b, a, r, bit, Some(down), p[len], pad);
        push_digits(b, p, down, phase, bit);
        b.ccx(down, p[0], phase);
        b.cx(down, phase);
        b.ccx(down, p[len], phase);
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
        b.ccx(up, p[len], down);
        b.x(up);
        if !idle_up { b.cx(stop, up); }
    }
    b.x(a[0]);
}

pub(super) fn reciprocal_tape(b: &mut B, u: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) {
    let w = &bank[1..];
    modulus(b, u, r, w, dirty);
    transpose(b, u, r, bank, dirty);
}

pub(super) fn transpose(b: &mut B, u: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) {
    let h = u.len();
    let ticks = continuant_limit(h);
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
    negate(b);
    // At the cofactor close the reciprocal bank is free, so both
    // tracks fit alongside the shrinking inputs (see gcd_layout).
    if narrow_staged() && w.len() + 2*h >= 259 {
        tagged_transpose(b, u, r, w, flip, dirty);
        negate(b);
        return;
    }
    b.begin();
    shrink_gcd(b, u, r, w, dirty);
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
    b.begin();
    // Count the zero padding above the marker. The spare wire
    // beyond the maximum tape is not part of the count.
    let idle_up = narrow_staged();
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
    if ticks % 2 == 1 { b.x(flip); }
    b.begin();
    barrel_rot(b, marked, cnt, false);
    if !idle_up {
        let data = &path[..ticks];
        for pair in data.windows(2) { b.cx(pair[1], pair[0]); }
        assert!(pad.len() >= cnt.len() - 1);
        crate::point_add::mask::onehot_scan(b, cnt, pad, 0, ticks, 1, |b, i, controls| {
            crate::point_add::mask::mc_xor(b, controls, data[i], &[], dirty);
        });
        for pair in data.windows(2).rev() { b.cx(pair[1], pair[0]); }
    }
    let prepare = b.end();
    b.play(&prepare, false);
    if idle_up {
        // Every quotient fits in h bits, including its leading 1.
        // The full h-1 payload depth therefore suffices at any cap.
        let depth = h - 1;
        if pad.len() >= 2 * depth - 1 {
            reverse_runs(b, path, pad, depth);
        } else {
            reverse_codes(b, path, pad);
        }
        // The prefix zeroes were dummy unit quotients. After
        // reversal they are already at the end, so move just the
        // marker to ticks-count instead of rotating the data twice.
        b.x(path[ticks]);
        crate::point_add::mask::onehot_scan(b, cnt, pad, 0, ticks + 1, 0, |b, i, controls| {
            crate::point_add::mask::mc_xor(b, controls, path[ticks-i], &[], dirty);
        });
    } else {
        reverse_codes(b, path, pad);
        barrel_rot(b, &path[..ticks], cnt, false);
        b.play(&prepare, true);
    }
    b.play(&count, true);
    b.play(&gcd, true);
    negate(b);
}

#[test]
fn reverse_tape_small() {
    for mode in 0..=2 { check_reverse_tape(mode); }
}

#[cfg(test)]
fn check_reverse_tape(mode: usize) {
    use crate::point_add::tests_frogdrop::run;
    for t in 1..=13 {
        let mut b = B::new();
        let path = b.alloc_n(t + 2);
        let bank = b.alloc_n(if mode == 1 { 7 } else { 11 });
        match mode {
            0 => reverse_codes(&mut b, &path, &bank),
            1 => reverse_runs(&mut b, &path, &bank, 4),
            _ => reverse_runs(&mut b, &path, &bank, 6),
        }
        b.flush_dependency();
        for input in 0..1usize << t {
            let (mut a, mut n, mut z) = (input, t, 0);
            while n > 0 {
                let mut k = 0;
                while k < n && (a >> k) & 1 == 1 {
                    k += 2;
                }
                if k >= n || (mode == 1 && k > 8) {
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
                    "t={t} in={input:b} z={z:b} i={i}"
                );
            }
        }
    }
}

#[test]
fn tagged_run_boundaries() {
    use crate::point_add::tests_frogdrop::run;
    // Every composition into odd code lengths, with every payload.
    // Three scratch wires force a split on the longest runs.
    fn cases(remaining: usize, input: u64, output: u64, list: &mut Vec<(u64, u64)>) {
        list.push((input, output));
        for len in (1..=remaining).step_by(2) {
            let k = len/2;
            for q in 0..1u64 << k {
                let mut word = 2 << (2*k);
                for j in 0..k {
                    word |= (1 + 2*((q >> j) & 1)) << (2*(k+1+j));
                }
                cases(remaining-len, (input << (2*len)) | word,
                      output | (word << (2*(13-remaining))), list);
            }
        }
    }
    let mut list = Vec::new();
    cases(13, 0, 0, &mut list);
    let mut b = B::new();
    let slots = b.alloc_n(26);
    let pad = b.alloc_n(3);
    reverse_tagged(&mut b, &slots, &pad, 6);
    b.flush_dependency();
    for (input, output) in list {
        // Unfilled (high) slots are padding. Reversal moves them low.
        let shift = 26 - (64 - input.leading_zeros());
        let shift = shift & !1;
        let sim = run(&b.ops, b.width() as usize, &|q| {
            for i in 0..26 { q[i] = input >> i & 1; }
        });
        assert_eq!(sim.phase, 0);
        for (i,&q) in sim.q.iter().enumerate() {
            assert_eq!(q, ((output << shift) >> i) & 1, "input={input:b} i={i}");
        }
    }
}

#[test]
fn centered_reciprocal() {
    check_centered_reciprocal(false);
}

#[test]
fn tagged_centered_reciprocal() {
    check_centered_reciprocal(true);
}

#[cfg(test)]
fn check_centered_reciprocal(full: bool) {
    use super::super::tests::put;
    use crate::point_add::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(445);
    for h in 24usize..=49 {
        let mut b = B::new();
        let u = b.alloc_n(h);
        let inv = b.alloc_n(h);
        let w = b.alloc_n(260 - if full { 2 * h } else { 3 * h });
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

#[test]
fn gcd_layout() {
    for h in 24..=49 {
        let wires = 260 - h; // after the sign, including both gcd inputs
        for i in 0..continuant_limit(h) {
            assert!(2 * gcd_span(h, i) + i + 8 <= wires);
        }
        let t = continuant_limit(h);
        let bits = t.ilog2() as usize + 1;
        for i in 0..t {
            // The last digit of the previous cofactor has a wider
            // bank than the standalone reciprocal (259 incl. inputs).
            assert!(2 * gcd_span(h, i) + 2 * (i + 1) + 4 + bits <= 259);
        }
        let pad = 259 - 2 * t - bits;
        assert!(pad * (pad + 1) / 2 >= h-2);
        assert!(t + 2 + (t.ilog2() as usize + 1) + 3 + 1 <= wires);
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
        let remaining = continuant_limit(h).saturating_sub(i);
        wide |= (before | a | r) >> gcd_span(h, i).min(remaining + 1) != 0;
        i += 1;
    }
    assert_eq!(a, 1);
    (s, i, wide)
}

// Check every enabled divider and continuant width on the direct path.
// A block may stop as soon as the divisor is below the next cutoff.
#[cfg(test)]
fn check_direct(mut x: u64, mut y: u64, h: usize) -> (u64, bool) {
    use crate::point_add::lehmer_pl::{fib_e_bits, m_lim_for_b};
    let (mut z, mut d, mut head) = (0u64, 1u64, 0);
    let mut miss = false;
    while head < h {
        let block = threshold_block(h, head);
        let next = head + block;
        let threshold = 1 << (h - next);
        let mut s = 0;
        while y >= threshold {
            let q = x / y;
            let bridge = head != 0 && s == 0;
            let bits = if bridge {
                next
            } else {
                fib_e_bits(block, s - usize::from(head != 0))
            };
            miss |= q >= 1 << bits || z >= d || z + q * d >= 1 << next;
            use crate::point_add::lehmer_inv::fib_drop;
            let (lx, ly) = if s == 0 {
                (h, h - head)
            } else {
                (h - head - fib_drop(s - 1), h - head - fib_drop(s))
            };
            miss |= x >= 1 << lx || y >= 1 << ly.max(h - next + 1);
            miss |= bridge && d >= 1 << head;
            (z, d) = (d, z + q * d);
            (x, y) = (y, x % y);
            s += 1;
        }
        miss |= s > m_lim_for_b(block) + usize::from(head != 0);
        head = next;
    }
    assert_eq!((x, y), (1, 0));
    (z, miss)
}

#[test]
fn direct_centered_reciprocal() {
    use super::super::tests::put;
    use crate::point_add::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(4280);
    for h in 24..=DIRECT_MAX {
        let mut b = B::new();
        let u = b.alloc_n(h);
        let inv = b.alloc_n(h);
        let bank = b.alloc_n(260 - 3 * h);
        let loan = b.alloc_n(256 - h);
        let copy_out = b.alloc_n(h);
        b.begin();
        let (held, free) = direct_reciprocal(&mut b, &u, &inv, &bank, &loan);
        assert_eq!(held.len() + free.len(), bank.len());
        assert!(free.len() >= 2 * h + 2 || (h >= 47 && free.len() >= h + h / 2 + 6));
        let rec = b.end();
        b.play(&rec, false);
        copy(&mut b, &inv, &copy_out);
        b.play(&rec, true);
        b.flush_dependency();
        for batch in 0..10 {
            let mut init = vec![0; b.width() as usize];
            for wire in &loan {
                init[wire.0 as usize] = rng.next();
            }
            let mut want = init.clone();
            for lane in 0..64 {
                let v = match batch {
                    0 => lane as u64 + 1,
                    1 => (1u64 << h) - 1 - lane as u64,
                    _ => 1 + rng.next() % ((1u64 << h) - 1),
                };
                let r = (p() % N::from(v)).to::<u64>();
                let (z, miss) = check_direct(v, r.min(v - r), h);
                let (t, count, wide) = check_gcd(v, r.min(v - r), h);
                assert!(!miss && !wide && z == t);
                let flip = (r > v / 2) ^ (count % 2 == 1);
                let result = if flip { v - z } else { z };
                assert_eq!((result as u128 * r as u128 + 1) % v as u128, 0);
                put(&mut init, &u, lane, N::from(v));
                put(&mut want, &u, lane, N::from(v));
                put(&mut want, &copy_out, lane, N::from(result));
            }
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0);
            assert!(sim.q == want, "h={h} batch={batch}");
        }
    }
}

// Sample the mathematical checkpoint. The emitted inversion has
// its own predictor error budget. Here we isolate any further loss
// from the remainder, seed, reciprocal and cofactor reconstruction.
#[test]
#[ignore = "10M accepted uniform draws per emitted cap"]
fn boundary_sampling_audit() {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    std::thread::scope(|scope| {
        for cap in 724usize..=749 {
            scope.spawn(move || {
                let h=crate::point_add::lehmer_pl::ratio_boundary(cap);
                let limit=continuant_limit(h);
                let mut shake=sha3::Shake256::default();
                shake.update(b"iron-v70-q724-deep");
                shake.update(&(cap as u64).to_le_bytes());
                let mut stream=shake.finalize_xof();
                let prime=p();
                let (mut direct,mut inv,mut cofactor,mut residue,mut seed,mut either)=(0,0,0,0,0,0);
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
                    let direct_miss=if h<=DIRECT_MAX {
                        let (out,miss)=check_direct(u,centered,h);
                        miss || out!=v
                    } else {false};
                    let inv_miss=h>DIRECT_MAX && (wd || wi || d>limit);
                    let flip=(z>u/2)^(d%2==1);
                    let m=if flip {u-v} else {v};
                    let q=(r*N::from(m)%N::from(u)).to::<u64>();
                    let (pre,t,wide)=check_gcd(u,q.min(u-q),h);
                    let (rev,t2,wide2)=check_gcd(u,pre,h);
                    let sign=(q>u/2)^(t%2==1);
                    let recovered=if sign {u-pre} else {pre};
                    let prev_miss=wide || wide2 || t>limit || t!=t2 || rev!=q.min(u-q)
                        || recovered!=old || sign!=(2*old>=u);
                    direct+=usize::from(direct_miss);
                    inv+=usize::from(inv_miss);
                    cofactor+=usize::from(prev_miss);
                    residue+=usize::from(large);
                    seed+=usize::from(overflow);
                    either+=usize::from(inv_miss||prev_miss||direct_miss||large||overflow);
                    max_inv=max_inv.max(d);
                    max_prev=max_prev.max(t);
                }
                eprintln!("BOUND cap={cap} h={h} slots={limit} samples=10000000 direct={direct} inv={inv} cofactor={cofactor} residue={residue} seed={seed} either={either} max_inv={max_inv} max_prev={max_prev}");
                assert_eq!(either,0);
            });
        }
    });
}
