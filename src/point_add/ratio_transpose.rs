//! Two encodings of the same Euclidean quotient list. A quotient
//! 1 b[k-1] ... b[0] takes k up ticks and k+1 down ticks. During
//! division push nothing on up, 0 on the first down and (1,b) on
//! subsequent downs. Unused positions equal the current shift depth.
//! Popping while undoing the remainder moves writes the ordinary
//! gamma code 0^k 1 b[k-1] ... b[0] into the vacated positions.
//! Reverse the pop circuit to apply the same moves to coefficients.
use super::*;
use crate::point_add::lehmer_inv::{barrel_rot, ge_const_cubes_mcx, ratio_trial};
use crate::point_add::mask::mcx_dirty;

// R_j(i) = j - i modulo the register length. R_j after R_0
// rotates by j. Share the first reflection between the two
// disjoint moves, including on a one-bit register.
fn reflect(b: &mut B, gate: Q, word: &[Q], j: usize) {
    for i in 0..word.len() {
        let k = (word.len() + j - i) % word.len();
        if i < k {
            b.cswap(gate, word[i], word[k]);
        }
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

fn continuant_limit(h: usize) -> usize {
    continuant_ticks(h)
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
    let low = (n - 1).max(33);
    if low < 256 {
        for _ in low..256 {
            b.swap(word[n], sub);
            word.rotate_right(1);
            b.x(word[0]);
            b.x(sub);
            for &q in &word {
                b.cx(sub, q);
            }
            add_unsigned(b, &word, u, false, c, t, work, dirty);
            for &q in &word {
                b.cx(sub, q);
            }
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
        if tail_band() {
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

// The last position of each codeword is a separator. Mark payloads
// by f[i] = path[i-1] AND !f[i-1], starting at f[0] = 0. Removing
// the leading ones leaves at most one data bit in each adjacent pair.
// Its other wire becomes workspace for the run predicates.
fn reverse_packed_codes(b: &mut B, data: &[Q], flag: &[Q]) {
    let t = data.len();
    for i in 1..t {
        b.x(flag[i - 1]);
        b.and_c(flag[i - 1], data[i - 1], flag[i]);
        b.x(flag[i - 1]);
        b.cx(flag[i], data[i - 1]);
    }
    let pack = |b: &mut B| {
        for i in (1..t).step_by(2) {
            b.cswap(flag[i], data[i - 1], data[i]);
        }
    };
    pack(b);
    // Insert each new payload at the front of its own run, crossing
    // the preceding payloads at distance two until the first gap.
    // The prefix controls depend only on flags and survive the swaps.
    for i in 3..t - 1 {
        let mut live = flag[i];
        for j in (3..=i).rev().step_by(2) {
            let k = j / 2 * 2;
            b.and_c(live, flag[j - 2], data[k - 1]);
            live = data[k - 1];
            b.cswap(live, data[k], data[k - 2]);
        }
        for j in (3 + (i + 1) % 2..=i).step_by(2) {
            let k = j / 2 * 2;
            let prev = if j == i { flag[i] } else { data[k + 1] };
            b.and_u(prev, flag[j - 2], data[k - 1]);
        }
    }
    pack(b);
    // Put each one after its payload. The same recurrence read from
    // the right now recovers exactly these flags, in reverse order.
    for i in 0..t - 1 {
        b.cx(flag[i], data[i + 1]);
        b.x(flag[i + 1]);
        b.and_u(flag[i + 1], data[i + 1], flag[i]);
        b.x(flag[i + 1]);
    }
    for i in 0..t / 2 {
        b.swap(data[i], data[t - 1 - i]);
    }
}


// At tick i, output ends at i-d and unread input starts at i+d.
// Between them lie d zeroes followed by d stacked payload bits.
// read[d] reads at depth d, pop[d] pops at depth d+1. Only one
// state is live. Even at the largest cut there is room for both
// unary arrays. A quotient is at most the h-bit initial dividend,
// so the full h-1 payload depth is sufficient without sampling.
fn reverse_local(b: &mut B, path: &[Q], bank: &[Q], depth: usize) {
    let ticks = path.len() - 2;
    let (flag, shift) = (bank[0], bank[1]);
    let mut read = bank[2..3 + depth].to_vec();
    let mut pop = bank[3 + depth..3 + 2 * depth].to_vec();
    b.x(read[0]);
    for i in 0..ticks {
        let top = depth.min(i).min(ticks - i - 1);
        for d in (0..=top).rev() {
            let a = read[d];
            if d == depth {
                // Only a separator is legal at maximum depth.
                b.cx(a, shift);
            } else {
                let c = pop[d];
                let x = path[i + d];
                let z = path[i - d];
                if i > d {
                    b.cswap(c, x, path[i - d - 1]);
                }
                // A push consumes 1,b. A separator emits zero and
                // a pop emits b,1. The new tag uncomputes the pop.
                b.and_c(a, x, flag);
                b.cx(flag, x);
                b.cx(c, z);
                b.cx(flag, a);
                b.cx(a, c);
                b.cx(c, a);
                b.and_u(c, z, a);
                b.swap(a, flag);
                b.cx(a, shift);
                b.cx(c, shift);
            }
            if d > 0 { b.cswap(shift, path[i + d - 1], path[i + d]); }
        }
        b.x(shift);
        // Push raises depth. Pop lowers it. An empty stack starts
        // another code, and a full stack starts popping.
        let start = pop[0];
        pop.rotate_left(1);
        pop[depth - 1] = read[depth];
        read.rotate_right(1);
        read[0] = start;
    }
    b.x(read[0]);
    for i in 0..ticks / 2 { b.swap(path[i], path[ticks - 1 - i]); }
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
        let n = gcd_span(h, i);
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
        let k = depth.min(mid).min(ticks-1-mid);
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
    // Rotate the blank suffix to the front before reversing the list.
    let (slot, spare) = all[4..].split_at(2*ticks);
    for track in 0..2 {
        let wires: Vec<_> = slot[track..].iter().step_by(2).copied().collect();
        barrel_rot(b, &wires, count, false);
    }
    reverse_tagged(b, slot, &[&all[..4], spare].concat(), h-1);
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
    let local = tail_band();
    b.x(all[0]);
    for len in 1..=ticks {
        let n = gcd_span(h, len - 1);
        let (a, r) = (&a[..n], &r[..n]);
        let p = &all[..=len];
        let stop = all[len + 1];
        // After reaching (1,0), an ascent leaves the marker
        // stationary and the idle suffix zero. No stop test needed.
        let pad = &all[len + 2 - usize::from(local)..all.len() - 2 * n];
        if local {
            b.x(down);
            crate::point_add::lehmer_inv::ge_probe_pool_fresh(b, &a[1..], r, up, None, bit, pad, dirty);
        } else {
            nz_probe_pool(b, r, down, None, pad, dirty);
            b.x(stop);
            b.cx(down, stop);
            ge_probe_pool(b, &a[1..], r, up, Some(down), bit, pad, dirty);
        }
        b.cx(up, down);
        if local {
            ratio_trial(b, a, r, bit, Some(down), p[len], pad);
        } else {
            ge_probe_pool(b, a, r, bit, Some(down), p[len], pad, dirty);
            csub_fast(b, bit, a, r, 1, p[len], pad[0], &pad[1..], dirty);
        }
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
        if !local { b.cx(stop, up); }
    }
    b.x(a[0]);
}

pub(in crate::point_add) fn transpose(b: &mut B, u: &[Q], r: &[Q], bank: &[Q], dirty: &[Q]) {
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
    // The short checkpoint leaves both tracks and the full mirror
    // ladder free. Even the smallest bank fits (see gcd_layout).
    if tail_band() && h <= 32 && w.len() + 2*h >= 226 {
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
    // With idle ascents, count zeroes above the marker, excluding
    // the spare wire. Each zero is itself a dummy unit digit.
    let local = tail_band();
    let marked = &path[..path.len() - usize::from(local)];
    let suffix: Vec<_> = marked.iter().rev().take(ticks).copied().collect();
    if !local { for &q in &suffix { b.x(q); } }
    crate::point_add::lehmer_inv::v2_probe_pool(
        b, &suffix, cnt, ticks, None, pad[0], &pad[1..], dirty,
    );
    if !local { for &q in &suffix { b.x(q); } }
    let count = b.end();
    b.play(&count, false);
    b.cx(cnt[0], flip);
    if ticks % 2 == 1 {
        b.x(flip);
    }
    b.begin();
    barrel_rot(b, marked, cnt, false);
    if !local {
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
    if local && pad.len() >= ticks {
        reverse_packed_codes(b, &path[..ticks], &pad[..ticks]);
    } else if local && pad.len() >= 2 * h + 1 {
        reverse_local(b, path, pad, h - 1);
    } else {
        reverse_codes(b, path, pad);
    }
    barrel_rot(b, &path[..ticks], cnt, false);
    b.play(&prepare, true);
    b.play(&count, true);
    b.play(&gcd, true);
    negate(b);
}

#[test]
fn reverse_tape_small() {
    check_tape(false, false);
}

#[test]
fn local_tape_small() {
    check_tape(true, false);
}

#[test]
fn packed_tape_small() {
    check_tape(false, true);
}

#[cfg(test)]
fn check_tape(local: bool, packed: bool) {
    use crate::point_add::tests_frogdrop::run;
    for t in 1..=11 {
        let mut b = B::new();
        let path = b.alloc_n(t + 2);
        if packed {
            let bank = b.alloc_n(t);
            reverse_packed_codes(&mut b, &path[..t], &bank);
        } else if local {
            let depth = (t / 2).max(1);
            let bank = b.alloc_n(2 * depth + 3);
            reverse_local(&mut b, &path, &bank, depth);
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
                    "t={t} in={input:b} z={z:b} i={i}"
                );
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
fn gcd_layout() {
    for h in 5..=32 {
        let wires = 260 - h; // after the sign, including both gcd inputs
        for i in 0..continuant_limit(h) {
            assert!(2 * gcd_span(h, i) + i + 8 <= wires);
        }
        let t = continuant_limit(h);
        let bits = t.ilog2() as usize + 1;
        for i in 0..t {
            assert!(2 * gcd_span(h, i) + 2 * (i + 1) + 4 + bits <= 226);
        }
        let pad = 226 - 2 * t - bits;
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
        wide |= (before | a | r) >> gcd_span(h, i) != 0;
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
    for h in 16..=32 {
        let mut b = B::new();
        let u = b.alloc_n(h);
        let inv = b.alloc_n(h);
        let bank = b.alloc_n(260 - 3 * h);
        let loan = b.alloc_n(256 - h);
        let copy_out = b.alloc_n(h);
        b.begin();
        let (held, free) = direct_reciprocal(&mut b, &u, &inv, &bank, &loan);
        assert_eq!(held.len() + free.len(), bank.len());
        assert!(free.len() >= 2 * h + 2);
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

// Include both centering choices, the u=1 empty path and the u=2
// tie. Compare every returned wire with a classical modular inverse.
#[test]
fn cofactor_transpose_roundtrip() {
    use super::super::tests::put;
    use crate::point_add::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(749);
    for h in 5..=32 {
        let mut b = B::new();
        let u = b.alloc_n(h);
        let r = b.alloc_n(h);
        let bank = b.alloc_n(260 - 2 * h);
        let dirty = b.alloc_n(256);
        transpose(&mut b, &u, &r, &bank, &dirty);
        b.flush_dependency();
        for batch in 0..10 {
            let mut init = vec![0; b.width() as usize];
            for q in &dirty {
                init[q.0 as usize] = rng.next();
            }
            let mut want = init.clone();
            for lane in 0..64 {
                let v = if batch == 0 {
                    1 + lane as u128 % ((1 << h) - 1)
                } else {
                    1 + rng.next() as u128 % ((1 << h) - 1)
                };
                let (digit, prev) = loop {
                    let digit = rng.next() as u128 % v;
                    let (mut x, mut y) = (v, digit);
                    let (mut a, mut c) = (0, 1);
                    while y != 0 {
                        (a, c) = (c, (a + v * v - (x / y) * c) % v);
                        (x, y) = (y, x % y);
                    }
                    if x == 1 {
                        break (digit, (v - a) % v);
                    }
                };
                put(&mut init, &u, lane, N::from(v));
                put(&mut init, &r, lane, N::from(digit));
                put(&mut want, &u, lane, N::from(v));
                put(&mut want, &r, lane, N::from(prev));
                put(&mut want, &bank[..1], lane, N::from((2 * prev >= v) as u64));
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
        for cap in 750usize..=780 {
            scope.spawn(move || {
                let h=crate::point_add::lehmer_pl::ratio_boundary(cap);
                let limit=continuant_limit(h);
                let mut shake=sha3::Shake256::default();
                shake.update(b"iron-v65-q750-sub5g");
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
                    let direct_miss=if h>=16 {
                        let (out,miss)=check_direct(u,centered,h);
                        miss || out!=v
                    } else {false};
                    let inv_miss=wd || wi || d>limit;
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
