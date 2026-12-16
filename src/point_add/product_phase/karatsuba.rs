//! Exact Karatsuba phase repair. A compact path uses Montgomery rotations,
//! a wider one keeps a 384-bit intermediate and can split twice. The only
//! consumer is diagonal, so redundant limbs and carries survive to the
//! adjoint. No arithmetic tail is truncated.
use super::{add_unsigned, add_wide, adjust, csub_fast, inc_mixed, signed_row, BitId, B, Q};

pub(super) const MIN_WORK: usize = 79;
const N: usize = 128;

fn add(b: &mut B, t: &[Q], x: &[Q], sub: bool, work: &[Q], dirty: &[Q]) {
    add_unsigned(b, t, x, sub, work[0], work[1], &work[2..], dirty);
}

// Low n bits initially arbitrary, upper n bits zero. After digit i the
// partial product is low + ((a mod 2^(i+1)) - 2^i)*x. It fits in n+i+1
// signed bits. Extend its sign by copying into the next fresh bit.
fn fresh_high(b: &mut B, t: &[Q], x: &[Q], a: &[Q], work: &[Q]) {
    let n = x.len();
    assert_eq!(t.len(), 2 * n);
    b.x(a[0]);
    csub_fast(
        b,
        a[0],
        &t[..n + 1],
        x,
        1,
        work[0],
        work[1],
        &work[2..],
        &[],
    );
    b.x(a[0]);
    for i in 1..n {
        b.cx(t[n + i - 1], t[n + i]);
        // Future sign-extension wires are still clean at this row.
        let bank = [work, &t[n + i + 1..]].concat();
        signed_row(b, &t[i - 1..=n + i], x, a[i], &bank);
    }
    add(b, &t[n - 1..], x, false, work, a);
}

// A 28-bit register followed by the digits of v starts as 2^28*v.
// Stream in 61*v from the low end. Each digit's carry into the next
// digit is kept separately so that unprocessed source bits stay intact.
fn scale(b: &mut B, v: &[Q], free: &mut Vec<Q>, dirty: &[Q]) -> Vec<Q> {
    let mut out = free.split_off(free.len() - 32);
    out.extend_from_slice(v);
    let mut prev = None;
    for i in (0..v.len()).step_by(22) {
        let n = 22.min(v.len() - i);
        let src = &v[i..i + n];
        let mut lo = out[4 + i..32 + i].to_vec();
        if let Some(q) = prev {
            lo.push(q);
        } else {
            lo.push(free.pop().unwrap());
        }
        // floor((2^28 + 61)*(2^i - 1)/2^i) < 2^28 + 61.
        // Thus the low word plus 61*src fits 29 bits.
        for (j, sub) in [(6, false), (2, true), (0, false)] {
            add(b, &lo[j..], src, sub, free, dirty);
        }
        let top = free.pop().unwrap();
        let mut dst = src.to_vec();
        dst.push(top);
        inc_mixed(b, lo[28], &dst, free, dirty);
        prev = Some(top);
    }
    out.push(prev.unwrap());
    out
}

// The overflow out of bit n+i is that of the ENTIRE prefix, measured
// relative to t after the low-bit subtraction. The signed multiplier
// (a[1..=i] as an integer)*2 - (2^i-1) has magnitude < 2^i and sign
// given by a[i]. Thus the overflow is zero or +/-1 with known sign.
// Keep one qubit per boundary and propagate it before the next block.
fn block_size(work: usize, width: usize) -> usize {
    // The first compact product (257 bits) needs to reserve space for
    // the following cross product and rotation. Wider blocks hold fewer
    // carries but propagate farther within each block.
    match (width, work) {
        (257, 0..=75) | (_, 0..=28) => 32,
        (257, 76..=99) | (_, 29..=42) => 22,
        (257, 100..=127) | (_, 43..=80) => 16,
        _ => 10,
    }
}

fn accumulate(b: &mut B, t: &[Q], x: &[Q], a: &[Q], free: &mut Vec<Q>, dirty: &[Q]) {
    let n = x.len();
    b.x(a[0]);
    csub_fast(
        b,
        a[0],
        t,
        x,
        t.len() - n,
        free[0],
        free[1],
        &free[2..],
        dirty,
    );
    b.x(a[0]);
    let mut prev = None;
    let stride = block_size(free.len(), t.len());
    for i in (0..n - 1).step_by(stride) {
        let end = (i + stride).min(n - 1);
        let mut block = t[..n + end].to_vec();
        if end == n - 1 {
            block.extend_from_slice(&t[n + end..]);
        } else {
            block.push(free.pop().unwrap());
        }
        if let Some(flag) = prev {
            let tail = &block[n + i..];
            for &q in tail {
                b.cx(a[i], q);
                b.x(q);
            }
            inc_mixed(b, flag, tail, free, dirty);
            for &q in tail {
                b.cx(a[i], q);
                b.x(q);
            }
        }
        for j in i..end {
            signed_row(b, &block[j..], x, a[j + 1], free);
        }
        if end != n - 1 {
            prev = Some(block[n + end]);
        }
    }
    add(b, &t[n - 1..], x, false, free, dirty);
}

fn diff(b: &mut B, v: &[Q], sign: Q, work: &[Q], dirty: &[Q]) {
    let n = v.len() / 2;
    let mut d = v[..n].to_vec();
    d.push(sign);
    add(b, &d, &v[n..], true, work, dirty);
    for &q in &v[..n] {
        b.cx(sign, q);
    }
    inc_mixed(b, sign, &v[..n], work, dirty);
}

// Reduce L + R*U + C*(V-R) with R=2^128, 0<=V<8R. Its magnitude is
// less than 2p. Two signed corrections leave the canonical residue.
fn finish(b: &mut B, z: &[Q], v: &[Q], signs: Option<(Q, Q)>, free: &[Q], dirty: &[Q]) {
    for (i, sub) in [(32, false), (10, false), (5, true), (4, true), (0, false)] {
        add(b, &z[i..], v, sub, free, dirty);
    }
    correct(b, z, signs, free, dirty);
}

fn correct(b: &mut B, z: &[Q], signs: Option<(Q, Q)>, free: &[Q], dirty: &[Q]) {
    let neg = free[0];
    b.x(neg);
    // Remove the R^2 bias after the last rotation, in one ripple.
    // R^3 is C*R in the field.
    let mut limb = &z[N..];
    for &q in limb {
        b.x(q);
    }
    assert!(free.len() >= 15);
    let mut bank = &free[2..];
    let mut cin = free[1];
    let mut pos = 0;
    let mut pending = Vec::new();
    while pos < 33 {
        let n = (bank.len() / 2).min(33 - pos);
        assert!(n > 0);
        let src = &bank[n..2 * n];
        b.begin();
        for (i, &q) in src.iter().enumerate() {
            if super::C >> (pos + i) & 1 != 0 {
                b.x(q);
            }
        }
        let load = b.end();
        b.play(&load, false);
        let id = b.open_map_carry(&limb[..n], src, cin, None, &bank[..n]);
        b.play(&load, true);
        pending.push((id, load));
        cin = bank[0];
        bank = &bank[1..];
        limb = &limb[n..];
        pos += n;
    }
    inc_mixed(b, cin, limb, bank, dirty);
    for (id, load) in pending.into_iter().rev() {
        b.play(&load, false);
        b.close_map_carry(id);
        b.play(&load, true);
    }
    for &q in &z[N..] {
        b.x(q);
    }
    if let Some((r, s)) = signs {
        b.cx(r, s);
        for &q in z {
            b.cx(s, q);
        }
        add_wide(b, z, &[], s, &free[1..], dirty);
        b.cx(r, s);
    }
    b.cx(z[257], free[1]);
    for &q in z {
        b.cx(free[1], q);
    }
    adjust(b, z, neg, true, &free[2..], dirty);
    for &q in z {
        b.cx(free[1], q);
    }
    b.cx(z[257], free[2]);
    b.x(neg);
    adjust(
        b,
        z,
        free[2],
        false,
        &[&[neg][..], &free[3..]].concat(),
        dirty,
    );
}

pub(super) fn repair(
    b: &mut B,
    x: &[Q],
    a: &[Q],
    mask: &[BitId],
    signs: Option<(Q, Q)>,
    scratch: usize,
) {
    let wires = b.alloc_n(256 + scratch);
    b.begin();
    let result = if scratch >= 210 {
        wide(b, &wires, x, a, signs)
    } else {
        compact(b, &wires, x, a, signs)
    };
    let tape = b.end_carry_pair();
    b.play(&tape, false);
    for (&q, &bit) in result.iter().zip(mask) {
        b.z_if(q, bit);
    }
    b.play(&tape, true);
    b.free_n(&wires);
}

fn wide(b: &mut B, wires: &[Q], x: &[Q], a: &[Q], signs: Option<(Q, Q)>) -> Vec<Q> {
    let (z, work) = wires.split_at(3 * N);
    let mut free = work.to_vec();
    // With R=2^128 and Pj=xj*aj, A=P0+R*P1=L+R*M+R^2*H.
    // A <= (R+1)*(R-1)^2 < R^3, including the carry from P0.
    // A second split retains 64+3 bits and six prefix carries.
    // Reserve 222 more for the remaining arithmetic. The second
    // overlap also needs 128 wires to save the incoming low limb.
    if work.len() >= 295 {
        split_product(b, &z[..2 * N], &x[..N], &a[..N], &mut free);
    } else {
        fresh_high(
            b,
            &z[..2 * N],
            &x[..N],
            &a[..N],
            &[&z[2 * N..], work].concat(),
        );
    }
    if free.len() >= 423 {
        let low = free.split_off(free.len() - N);
        for (&q, &w) in z[N..2 * N].iter().zip(&low) {
            b.swap(q, w);
        }
        split_product(b, &z[N..], &x[N..], &a[N..], &mut free);
        add(b, &z[N..], &low, false, &free, x);
    } else {
        fresh_high(b, &z[N..], &x[N..], &a[N..], &free);
    }
    // xy=(1+R)A-R*(x0-x1)*(a0-a1). Reduce R^2=C before
    // the third product. V=M+H, U=L+V+(C-1)H=L+M+C*H.
    let (l, m, h) = (&z[..N], &z[N..2 * N], &z[2 * N..]);
    let mut v = m.to_vec();
    v.extend(free.split_off(free.len() - 3));
    add(b, &v, h, false, &free, x);
    let u = scale(b, h, &mut free, x);
    add(b, &u, l, false, &free, x);
    add(b, &u, &v, false, &free, x);
    add(b, &v, &u[N..], false, &free, x);
    let mut t = u[..N].to_vec();
    t.extend_from_slice(&v);
    cross(b, &t, x, a, &mut free, true);
    let mut result = l.to_vec();
    result.extend_from_slice(&u[..N]);
    result.extend(free.split_off(free.len() - 2));
    finish(b, &result, &v, signs, &free, x);
    result
}

// Second Karatsuba level. Start with the two disjoint products
// [L,H] and [M,U] in radix B=2^64. The inner limbs need H+M
// twice. Retain H and the carries until after the phase.
fn split_product(b: &mut B, t: &[Q], x: &[Q], a: &[Q], free: &mut Vec<Q>) {
    let n = N / 2;
    fresh_high(b, &t[..N], &x[..n], &a[..n], free);
    fresh_high(b, &t[N..], &x[n..], &a[n..], free);
    let old = free.split_off(free.len() - n);
    for (&q, &d) in t[n..N].iter().zip(&old) {
        b.cx(q, d);
    }
    let c = free.pop().unwrap();
    let mut mid = t[n..N].to_vec();
    mid.push(c);
    add(b, &mid, &t[N..3 * n], false, free, x);
    let mut high = t[N..3 * n].to_vec();
    high.extend(free.split_off(free.len() - 2));
    add(b, &high, &old, false, free, x);
    add(b, &high, &t[3 * n..], false, free, x);
    inc_mixed(b, c, &high, free, x);
    add(b, &t[3 * n..], &high[n..], false, free, x);
    add(b, &t[n..], &t[..n], false, free, x);
    cross(b, &t[n..], x, a, free, false);
}

fn cross(b: &mut B, t: &[Q], x: &[Q], a: &[Q], free: &mut Vec<Q>, bias: bool) {
    let n = x.len() / 2;
    let sx = free.pop().unwrap();
    let sa = free.pop().unwrap();
    b.begin();
    let bank = &free[..free.len() - (n - 2) / block_size(free.len(), t.len())];
    diff(b, x, sx, bank, a);
    diff(b, a, sa, bank, x);
    b.cx(sx, sa);
    b.x(sa);
    let diff_tape = b.end();
    b.play(&diff_tape, false);
    // Complementing the complete accumulator conjugates + into -.
    for &q in t {
        b.cx(sa, q);
    }
    // Keep the difference workspace intact across carry lifetimes.
    accumulate(b, t, &x[..n], &a[..n], free, &x[n..]);
    for &q in t {
        b.cx(sa, q);
    }
    b.play(&diff_tape, true);
    free.extend([sa, sx]);
    // The outer difference can be negative by less than R^2.
    // Adding R^2 makes it nonnegative and below 8R^2. The 64-bit
    // split accumulates modulo 2^256 and needs no range correction.
    if !bias {
        return;
    }
    let one = free.pop().unwrap();
    b.x(one);
    inc_mixed(b, one, &t[2 * N..], free, x);
    b.x(one);
    free.push(one);
}

// A rotation of r bits with exact carry propagation. The low r bits
// of m*C are independent of the upper body. For division first recover
// m from that low word and retain the borrow into m. For multiplication
// the overhang from the previous step is part of the next digit.
fn rotate(b: &mut B, z: &mut Vec<Q>, down: bool, free: &mut Vec<Q>, dirty: &[Q]) {
    // The low product must fit 32 bits. Division has no overhang.
    // Multiplication has three extra bits on entry and one thereafter.
    let step = if down { 22 } else { 19 };
    for i in (0..N).step_by(step) {
        let r = step.min(N - i);
        let mut m = if down {
            z.drain(..r).collect::<Vec<_>>()
        } else {
            z.split_off(256 - r)
        };
        if down {
            b.begin();
            super::scale_low(b, &m, free);
            let rec = b.end();
            b.play(&rec, true);
        }
        let extra = free.pop().unwrap();
        z.push(extra);
        if !down && free.len() < 50 {
            // Add the 2^32 term before using m in place for 977*m.
            // Only ten more bits are needed for that exact product.
            let cut = 32 - r;
            add_wide(b, &z[cut..], &m, free[0], &free[1..], dirty);
            let (ext, work) = free.split_at(10);
            let mut product = m.clone();
            product.extend_from_slice(ext);
            b.begin();
            super::scale_low(b, &product, work);
            let prep = b.end();
            b.play(&prep, false);
            add(b, z, &product[r..], false, work, dirty);
            b.play(&prep, true);
        } else {
            let (tmp, work) = free.split_at(m.len() + 10);
            b.begin();
            for (&d, &src) in tmp.iter().zip(&m) {
                b.cx(src, d);
            }
            for (j, sub) in [(10, false), (5, true), (4, true)] {
                add(b, &tmp[j..], &m, sub, work, dirty);
            }
            let prep = b.end();
            b.play(&prep, false);
            let mut src = tmp[r..].to_vec();
            let (zeros, bank) = work.split_at(32 - r - src.len());
            src.extend_from_slice(zeros);
            src.extend_from_slice(&m);
            if down {
                for &q in z.iter() {
                    b.x(q);
                }
            }
            add_wide(b, z, &src, bank[0], &bank[1..], dirty);
            if down {
                for &q in z.iter() {
                    b.x(q);
                }
            }
            b.play(&prep, true);
        }
        if down {
            z.pop();
            for &q in &m {
                b.x(q);
            }
            inc_mixed(b, extra, &m, free, dirty);
            for &q in &m {
                b.x(q);
            }
            z.extend(m);
        } else {
            super::scale_low(b, &m[..r], free);
            m.truncate(r);
            m.extend_from_slice(z);
            *z = m;
        }
    }
}

// Divide P0 by R first, so the two overlapping products fit in
// 257 bits. The last rotation restores the original scale.
fn compact(b: &mut B, wires: &[Q], x: &[Q], a: &[Q], signs: Option<(Q, Q)>) -> Vec<Q> {
    // At work=79, store 6 division borrows, one high bit, 3 carries
    // of the first accumulation, 3 V bits, 39 scaling wires, 3 cross
    // carries, 7 rotation bits and one sign extension. 16 remain.
    let mut z = wires[..256].to_vec();
    let mut free = wires[256..].to_vec();
    fresh_high(b, &z, &x[..N], &a[..N], &free);
    rotate(b, &mut z, true, &mut free, x);
    z.push(free.pop().unwrap());
    accumulate(b, &z, &x[N..], &a[N..], &mut free, &x[..N]);
    // A=L+R*H. (1+R)*A = (V+(C-1)*H)+R*V, V=L+H.
    let (l, h) = z.split_at(N);
    let mut v = l.to_vec();
    v.extend(free.split_off(free.len() - 3));
    add(b, &v, h, false, &free, x);
    let mut u = scale(b, h, &mut free, x);
    add(b, &u, &v, false, &free, x);
    add(b, &v, &u[N..], false, &free, x);
    u.truncate(N);
    u.extend_from_slice(&v);
    cross(b, &u, x, a, &mut free, true);
    rotate(b, &mut u, false, &mut free, x);
    u.push(free.pop().unwrap());
    correct(b, &u, signs, &free, x);
    u
}
