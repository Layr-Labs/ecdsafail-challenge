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
const CODE_DEPTH: usize = 32;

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
    let limit = ticks - 5*h/4;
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
            let mut controls = vec![active];
            for j in 0..n {
                controls.push(tag(j));
                let i = data.len()-1-2*j;
                mcx_dirty(b, &controls, bank[0], dirty);
                b.cswap(bank[0], data[i], data[i-2]);
                mcx_dirty(b, &controls, bank[0], dirty);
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
fn gap_trial(b: &mut B, a: &[Q], r: &[Q], p: &[Q], phase: Q, down: Q, flag: Q, dirty: &[Q]) {
    use crate::point_add::{arith::ttk_carry, lehmer_inv::csub_zero_c0};
    let (&digit, tape) = p.split_last().unwrap();
    let wide_a = [&a[4..], &r[..2]].concat();
    let wide_r = [&r[4..], &r[2..4]].concat();
    let gap = |b: &mut B, n: usize, gate: Option<Q>| {
        let bits = &tape[tape.len() - n..];
        for &q in bits {
            b.x(q);
        }
        if let Some(g) = gate {
            mcx_dirty(b, &[bits, &[g]].concat(), flag, dirty);
        } else {
            mcx_dirty(b, bits, flag, dirty);
        }
        // On a descending run the last ascent and first descent
        // share a tag, leaving one extra zero until the final swap.
        let mut cc = vec![phase, tape[tape.len() - n - 1]];
        cc.extend(gate);
        cc.extend_from_slice(bits);
        mcx_dirty(b, &cc, flag, dirty);
        for &q in bits {
            b.x(q);
        }
    };
    gap(b, 4, None);
    ge_probe_pool(b, &wide_a[1..], &wide_r, down, Some(flag), digit, &[], dirty);
    b.x(flag);
    ge_probe_pool(b, &a[1..], r, down, Some(flag), digit, &[], dirty);
    b.x(flag);
    gap(b, 4, None);
    b.x(down);
    for (i, (x, y)) in [(a, r), (&wide_a[..], &wide_r[..])].into_iter().enumerate() {
        let choose = |b: &mut B, gate| {
            gap(b, 4, Some(gate));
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
                    gap(b, 5, Some(down));
                    if i == 0 {
                        gap(b, 1, Some(down));
                    }
                } else {
                    b.x(down);
                    gap(b, 4, Some(down));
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
    let chart = transfer && h == 113 && bank.len() + 1 <= 32;
    let tight = transfer && h == 112 && bank.len() + 1 < 35;
    let (w, tape) = bank.split_at(if tight { 2 } else if transfer { 3 } else { 4 });
    let (phase, down, bit) = if tight { (w[0], w[1], tape[0]) } else if transfer { (w[0], w[1], w[2]) } else { (w[0], w[2], w[3]) };
    let all: Vec<_> = tape
        .iter()
        .copied()
        .chain((0..h).rev().flat_map(|i| [a[i], r[i]]))
        .collect();
    let pack = transfer && pack_marker(h, bank.len() + 1);
    // Seven pad wires cover retirement even at the narrowest step.
    let blocks = transfer && bank.len() + 1 >= 45;
    let mut active = vec![all[0]];
    let mut archive = Vec::new();
    let mut sizes = Vec::new();
    b.x(all[0]);
    let mut last_n = h;
    for step in 1..=ticks {
        if pack && step == PACK_AT + 1 { compact_marker(b, &all[..step], dirty); }
        let len = if pack && step > PACK_AT { step-2 } else { step };
        let n = if transfer {
            transfer_span(h, step - 1, bank.len() + 1)
        } else if h >= 87 {
            h.min((2 * h + (bank.len() - 7).min(38)).saturating_sub(len - 1) / 2)
        } else {
            gcd_span(h, len - 1)
        };
        let adapt = chart && step > 6 && n >= 5;
        // On shrink, move the retiring high limb in and slide the
        // two-bit extension up. Packing the marker may grow n
        // by one instead. In that case undo the permutation.
        if adapt && last_n != n {
            let tail = &all[len - 4..len];
            for &q in tail {
                b.x(q);
            }
            mcx_dirty(b, tail, bit, dirty);
            mcx_dirty(b, &[tail, &[phase, all[len - 5]]].concat(), bit, dirty);
            let pos = n.min(last_n);
            for (high, low) in [(a[pos], &r[..2]), (r[pos], &r[2..4])] {
                let [x, y] = if last_n > n { [low[0], low[1]] } else { [low[1], low[0]] };
                b.cswap(bit, high, x);
                b.cswap(bit, high, y);
            }
            mcx_dirty(b, tail, bit, dirty);
            mcx_dirty(b, &[tail, &[phase, all[len - 5]]].concat(), bit, dirty);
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
            gap_trial(b, a, r, p, phase, down, bit, dirty);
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
                // Write the digit straight to the incoming stack wire.
                // On a first descent it is one and cancels with down.
                // A continuing descent rotates a zero gap followed by the
                // digit into the two leading slots. Ascents write nothing.
                b.cx(down, bit);
                for &q in a { b.x(q); }
                crate::point_add::arith::ttk_carry(b, r, a, down, bit, dirty[0]);
                for &q in a { b.x(q); }
                crate::point_add::lehmer_inv::csub_zero_c0(b, bit, a, r, dirty);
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
        let keep = CODE_DEPTH + 1;
        let block = if sizes.is_empty() { ticks % 32 + 1 } else { 32 };
        if blocks && active.len() == keep + block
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
    if pack && (tight || chart) { expand_marker(b, &[&all[..], w].concat(), h, ticks, dirty); }
    else if pack { expand_marker(b, &all, h, ticks, dirty); }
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
    reverse_in_place(b, &path[..n], pad, CODE_DEPTH, dirty);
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
    negate(b);
    b.begin();
    let sizes = shrink_gcd(b, u, r, w, dirty);
    let gcd = b.end();
    b.play(&gcd, false);
    // Use the same tape origin as shrink_gcd. Its control wires
    // are now clean and can sit after the interleaved operands.
    let transfer = h >= 87 && crate::point_add::lehmer_pl::slim_staged();
    let header = if transfer && h == 112 && bank.len() < 35 { 2 } else if transfer { 3 } else { 4 };
    let all: Vec<_> = w[header..]
        .iter()
        .copied()
        .chain((0..h).rev().flat_map(|i| [u[i], r[i]]))
        .chain(w[..header].iter().copied())
        .collect();
    let short = transfer && h == 113 && bank.len() <= 32;
    let (path, free) = all.split_at(ticks + 2 - usize::from(short));
    if !sizes.is_empty() {
        let (cnt, pad) = free.split_at(ticks.ilog2() as usize + 1);
        reverse_blocks(b, path, &sizes, cnt, pad, flip, dirty);
        b.play(&gcd, true);
        negate(b);
        return;
    }
    // The transfer audit charges paths shorter than 5h/4. On
    // all other inputs the idle count fits in seven bits.
    let limit = if transfer { ticks - 5*h/4 } else { ticks };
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
        reverse_in_place(b, &path[..ticks], &scratch, CODE_DEPTH, dirty);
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
    b.play(&count, true);
    b.play(&gcd, true);
    negate(b);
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
    for (cap, h, bank) in [(663,108,36), (660,111,35), (659,112,33), (659,112,34), (658,113,31), (658,113,32)] {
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
    tape_ticks(h) + usize::from((h == 113 && bank >= 32) || (h == 112 && bank >= 34))
}

fn tape_ticks(h: usize) -> usize {
    // The smallest transfer banks have room for a 22nd excess tick.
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
    h.min((2 * h + (bank + saved + usize::from(h == 112 && bank < 35) - 6).min(32)).saturating_sub(i) / 2)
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
        let extra = if h == 113 && bank <= 32 && i >= 6 && n >= 5 && depth.min(old_depth) >= 4 { 2 } else { 0 };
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
