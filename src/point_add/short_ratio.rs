//! Reversible short rational representatives for the two-control product.
#[path = "ratio_stack.rs"]
mod stack;
use crate::point_add::lehmer_pl::{left_staged, narrow_staged};
use crate::circuit::QubitId as Q;
use crate::point_add::{
    arith::{cswap_regs, ttk_add},
    builder::B,
    frogdrop::inc_mixed,
    frogdrop_sched::{p, N},
    lehmer_inv::{add_unsigned, barrel_rot, cadd_fast, csub_fast, ge_probe_pool, nz_probe_pool},
    mask::mcx_dirty,
    modp_frogdrop::C,
};

fn copy(b: &mut B, src: &[Q], dst: &[Q]) {
    for (&s, &t) in src.iter().zip(dst) {
        b.cx(s, t);
    }
}

fn shift(b: &mut B, g: Q, a: &[Q], right: bool) {
    for j in 1..a.len() {
        let i = if right { j } else { a.len() - j };
        b.cswap(g, a[i - 1], a[i]);
    }
}

// Each triple is (digit, descending, swap). After the first tick
// in a block, the previous triple predicts one redundant bit. The
// resulting nine bits have just 121 legal words. This reversible
// permutation clears their two high bits. Each entry toggles bit t
// when word & mask == value. The grammar test below exhausts the
// language, independently of the choice of field inputs.
const PACK4: &[(usize, u16, u16)] = &[
    (8, 128, 128),
    (8, 130, 128),
    (8, 156, 12),
    (1, 260, 256),
    (8, 2, 0),
    (8, 48, 16),
    (8, 208, 16),
    (8, 194, 64),
    (8, 178, 16),
    (1, 288, 288),
    (8, 6, 4),
    (6, 260, 256),
    (8, 195, 64),
    (8, 242, 82),
    (2, 264, 264),
    (8, 71, 69),
    (3, 384, 384),
    (8, 12, 4),
    (8, 44, 4),
    (7, 32, 32),
    (7, 34, 0),
    (2, 144, 128),
    (7, 4, 4),
    (7, 20, 20),
    (5, 192, 192),
    (7, 112, 80),
    (7, 103, 69),
    (4, 160, 128),
    (7, 52, 20),
    (7, 60, 28),
    (1, 192, 192),
    (7, 50, 16),
    (7, 114, 16),
    (3, 192, 192),
    (7, 58, 16),
    (6, 129, 128),
    (7, 95, 76),
    (2, 160, 128),
    (7, 95, 69),
    (4, 132, 132),
    (7, 93, 29),
    (0, 136, 128),
    (7, 29, 20),
    (7, 125, 20),
    (2, 144, 144),
    (7, 31, 20),
    (7, 127, 118),
    (2, 160, 128),
    (6, 132, 128),
    (0, 136, 136),
    (3, 192, 128),
    (7, 93, 20),
    (1, 192, 128),
    (7, 59, 16),
    (5, 130, 128),
    (7, 122, 16),
    (6, 144, 144),
    (7, 119, 16),
    (7, 123, 80),
    (0, 132, 128),
    (0, 136, 128),
    (1, 129, 128),
    (6, 136, 128),
    (5, 132, 128),
    (2, 144, 128),
    (5, 132, 128),
    (0, 160, 128),
    (2, 144, 128),
    (4, 160, 128),
    (0, 144, 144),
    (6, 144, 128),
    (4, 129, 129),
    (4, 132, 128),
    (6, 144, 128),
    (2, 144, 128),
    (5, 129, 129),
    (1, 192, 128),
    (0, 136, 128),
    (3, 132, 132),
    (1, 192, 192),
    (7, 126, 100),
];

fn pack_four(b: &mut B, group: &[Vec<Q>], work: &[Q], dirty: &[Q]) {
    use crate::point_add::lehmer_inv::trial_mcx;
    let bits: Vec<_> = group
        .iter()
        .enumerate()
        .flat_map(|(i, v)| v[..if i == 0 { 3 } else { 2 }].iter().copied())
        .collect();
    for &(t, mask, val) in PACK4 {
        let mut controls = Vec::new();
        for (i, &q) in bits.iter().enumerate() {
            if mask >> i & 1 != 0 {
                controls.push(q);
                if val >> i & 1 == 0 {
                    b.x(q);
                }
            }
        }
        trial_mcx(b, &controls, bits[t], work, dirty);
        for (i, &q) in bits.iter().enumerate() {
            if (mask ^ val) >> i & 1 != 0 {
                b.x(q);
            }
        }
    }
}

// At tick i, j completed quotient ticks and k ascents and l descents
// of the current quotient imply j + 2l >= 2i - limit (k-l still owed).
// The potential v + 8u/25 bounds the starting dividend by
// 1.32 A 2^(-2j/5). For l>0 both live operands are below twice this
// bound times 2^-l. The stop probe still sees every active remainder.
// Parked dividends need not fit, since all their moves are disabled.
fn remainder_span(bits: usize, cutoff: usize, limit: usize, i: usize) -> usize {
    (bits + 2 - 2 * (2 * i).saturating_sub(limit) / 5).max(cutoff + 1)
}

// One addition or doubling per tick, starting with coefficient sum 1.
fn coefficient_span(h: usize, tick: usize) -> usize {
    (tick + 2).min(h)
}

// The original schedule for h<=23 uses A=2^(2h+1) and
// B=floor(A*x/2^256) until the smaller remainder is at most A/2^h.
// At each quotient boundary a*v + b*u = A. Since b > A/2^h
// before the division, the next v is strictly below 2^h. Replacing
// B/A by x/p costs less than 2/A, so the final |v*x mod +/-p| is
// below 2^(257-h). This leaves h-1 positions for the prefix.
fn denominator(b: &mut B, x: &[Q], out: &[Q], pool: &[Q], dirty: &[Q]) {
    euclid(b, x, None, out, pool, dirty)
}

// With a modulus, run through the last division. At exit the
// remainder pair is (1,0), so both registers can hold coefficients.
// The last coefficient reproduces the modulus itself.
fn euclid(b: &mut B, x: &[Q], modulus: Option<&[Q]>, out: &[Q], pool: &[Q], dirty: &[Q]) {
    if out.len() > 28 {
        return stack::euclid(b, x, modulus, out, pool, dirty);
    }
    let h = out.len();
    let gcd = modulus.is_some();
    let taper = h >= 24 && narrow_staged();
    let m = 2 * h + usize::from(!taper || gcd);
    // A quotient q costs 2 floor(log2 q)+1 ticks. The potential
    // v + 8u/25 grows by at least 2^(ticks/2.5) per quotient.
    // Its ratio is (q+8/25+t)/(1+8t/25), t=u/v in [0,1].
    // Check the endpoints for q=1,2,4,8. Doubling q>=8 then
    // multiplies both endpoint ratios by more than 2^(2/2.5).
    // The final potential is below 1.32 * 2^h.
    let ticks = (5 * h + 2) / 2;
    // For A=2^(2h), the midpoint error in A*x/p is at most
    // 1 + A*(2^32 + 977)/p < 1 + 2^-h here. Both r and v are
    // strictly below 2^h, so the signed numerator fits 257-h bits.
    // For dense traces replace the bottom sampled bit by one. This
    // rounds B to an odd integer with error at most 1. Hence gcd(A,B)
    // is one and a division starting at r=A/2^h cannot have remainder
    // zero. The denominator still fits h bits even with >= at the
    // threshold. This avoids a full-width equality probe every tick.
    let dense = h > 23;
    let (path, rest) = pool.split_at(if dense {
        ticks.div_ceil(4) * 7
    } else {
        2 * ticks + ticks.div_ceil(3)
    });
    let (extra, rest) = rest.split_at(if dense { 5 } else { 2 });
    let (a, w) = if let Some(md) = modulus {
        (md, rest)
    } else {
        rest.split_at(m + 1)
    };
    let r = if gcd {
        x.to_vec()
    } else if dense {
        [&w[1..2], &x[257 - m..], &w[..1]].concat()
    } else {
        [&x[256 - m..], &w[..1]].concat()
    };
    let (depth, w) =
        w[usize::from(!gcd) * (1 + usize::from(dense))..].split_at(if h <= 32 { 5 } else { 6 });
    let (c, work) = (w[0], &w[1..]);
    let advance = |b: &mut B, a: &[Q], r: &[Q], code: &[Q], w: &[Q], coeff: bool| {
        let (c, t, g, work) = (w[0], w[1], w[2], &w[3..]);
        let (bit, down, swap) = (code[0], code[1], code[2]);
        b.and_c(bit, down, g);
        if coeff {
            cadd_fast(b, g, a, r, a.len(), c, t, work, dirty);
        } else {
            csub_fast(b, g, a, r, a.len(), c, t, work, dirty);
        }
        b.and_u(bit, down, g);
        b.x(down);
        b.and_c(bit, down, g);
        b.x(down);
        shift(b, g, r, false);
        if !coeff {
            inc_mixed(b, g, depth, work, dirty);
        }
        b.x(down);
        b.and_u(bit, down, g);
        b.x(down);
        b.cx(down, g);
        b.cx(swap, g);
        if !coeff {
            b.begin();
            inc_mixed(b, g, depth, work, dirty);
            let dec = b.end();
            b.play(&dec, true);
        }
        shift(b, g, r, true);
        b.cx(swap, g);
        b.cx(down, g);
        cswap_regs(b, swap, a, r);
    };
    // After an ordinary down tick the next tick must descend.
    // After a swap or frozen tick any descent must swap, and after
    // an up tick no swap is possible. Thus subsequent codes within
    // a group need only two bits, given the preceding full code.
    let pack = |b: &mut B, prev: &[Q], next: &[Q], tmp: Q| {
        b.cx(prev[1], tmp);
        b.cx(prev[2], tmp);
        b.cswap(tmp, next[1], next[2]);
        b.cx(tmp, next[2]);
        b.cx(prev[2], tmp);
        b.cx(prev[1], tmp);
        b.ccx(prev[2], next[1], next[2]);
    };
    let groups: Vec<Vec<Vec<Q>>> = path
        .chunks(7)
        .map(|p| {
            let mut codes = vec![p[..3].to_vec()];
            if dense {
                codes.push(vec![p[3], p[4], extra[2]]);
                codes.push(vec![p[5], p[6], extra[3]]);
                codes.push(vec![extra[0], extra[1], extra[4]]);
                return codes;
            }
            for (pair, &q) in p[3..].chunks(2).zip(extra) {
                codes.push(vec![pair[0], pair[1], q]);
            }
            codes
        })
        .collect();
    b.begin();
    if !gcd {
        b.x(a[m]);
        if dense {
            b.x(r[0]);
        }
    }
    let mut moves = vec![];
    let mut tick = 0;
    for (idx, group) in groups.iter().enumerate() {
        let bank = if dense {
            [work, &path[((idx + 1) * 7).min(path.len())..]].concat()
        } else {
            work.to_vec()
        };
        let work = &bank[..];
        for code in group {
            let (bit, down, swap) = (code[0], code[1], code[2]);
            let cutoff = if gcd { 0 } else { m - h };
            let span = if taper {
                remainder_span(if gcd { h } else { m }, cutoff, ticks, tick)
            } else { a.len() };
            tick += 1;
            let (a, r) = (&a[..span.min(a.len())], &r[..span.min(r.len())]);
            if gcd {
                nz_probe_pool(b, r, down, None, work, dirty);
            } else {
                nz_probe_pool(b, &r[cutoff..], down, None, work, dirty);
                if !dense {
                    for (i, &q) in r.iter().enumerate() {
                        if i != h + 1 {
                            b.x(q);
                        }
                    }
                    mcx_dirty(b, &r, down, dirty);
                    for (i, &q) in r.iter().enumerate() {
                        if i != h + 1 {
                            b.x(q);
                        }
                    }
                }
            }
            ge_probe_pool(b, &a[1..], r, bit, Some(down), c, work, dirty);
            b.cx(bit, down);
            ge_probe_pool(b, a, r, bit, Some(down), c, work, dirty);
            nz_probe_pool(b, depth, swap, Some(down), work, dirty);
            b.cx(down, swap);
            b.begin();
            advance(b, a, r, code, w, false);
            let mv = b.end();
            b.play(&mv, false);
            moves.push(mv);
        }
        for i in (1..group.len()).rev() {
            pack(b, &group[i - 1], &group[i], c);
        }
        if dense {
            pack_four(b, group, w, dirty);
        }
    }
    if gcd {
        b.x(a[0]);
    } else {
        // Restore the high input slice while retaining the shift history.
        for group in groups.iter().rev() {
            b.begin();
            for i in (1..group.len()).rev() {
                pack(b, &group[i - 1], &group[i], c);
            }
            if dense {
                pack_four(b, group, w, dirty);
            }
            let codec = b.end();
            b.play(&codec, true);
            for _ in group {
                b.play(&moves.pop().unwrap(), true);
            }
            b.play(&codec, false);
        }
        if !gcd {
            b.x(a[m]);
            if dense {
                b.x(r[0]);
            }
        }
    }
    let trace = if dense && !gcd {
        b.end_fresh_word(path)
    } else {
        b.end()
    };
    b.play(&trace, false);
    let (u, v, w) = if gcd {
        (a, &r[..], rest)
    } else {
        (&rest[..h], &rest[h..2 * h], &rest[2 * h..])
    };
    let (par, w) = if gcd {
        (Some(w[0]), &w[1..])
    } else {
        (None, w)
    };
    b.begin();
    b.x(v[0]);
    tick = 0;
    for group in &groups {
        b.begin();
        for i in (1..group.len()).rev() {
            pack(b, &group[i - 1], &group[i], w[0]);
        }
        if dense {
            pack_four(b, group, w, dirty);
        }
        let codec = b.end();
        b.play(&codec, true);
        for code in group {
            let n = if taper { coefficient_span(h, tick) } else { h };
            tick += 1;
            advance(b, &u[..n], &v[..n], code, w, true);
            if let Some(p) = par {
                b.cx(code[2], p);
            }
        }
        b.play(&codec, false);
    }
    if let Some(p) = par {
        // For an odd number of swaps the first coefficient is positive.
        // Negate it modulo v, including u=0 when v=1 and no swaps.
        for &q in u {
            b.cx(p, q);
        }
        inc_mixed(b, p, u, w, dirty);
        cadd_fast(b, p, u, v, h, w[0], w[1], &w[2..], dirty);
    }
    let coeff = if dense {
        b.end_fresh_word(&[u, v, &par.into_iter().collect::<Vec<_>>()].concat())
    } else {
        b.end()
    };
    b.play(&coeff, false);
    copy(b, if gcd { u } else { v }, out);
    b.play(&coeff, true);
    b.play(&trace, true);
}
// Non-restoring division with the quotient packed into the dividend.
// For -u <= R < u, the next remainder is 2R+bit +/- u. The previous
// sign, just outside the slice, selects addition for a negative R.
// The new sign occupies the high bit vacated by the shift. Complement
// these signs to get the binary quotient, then restore a negative
// final remainder in its low n bits. The initial high word must be < u.
// Exact zero-ancilla non-restoring in-place division:
//   input:  a[0..dl+ql] = N < 2^ql * d
//   output: a[0..dl] = N mod d, a[dl..dl+ql] = floor(N / d)
fn div_rem_zero_c0(b: &mut B, a: &[Q], d: &[Q], dirty: &[Q]) {
    let dl = d.len();
    let ql = a.len() - dl;
    assert!(ql > 0 && dl > 0);
    crate::point_add::lehmer_pl::add_zero_c0(b, &a[ql - 1..ql + dl], d, true, dirty);
    for k in (0..ql - 1).rev() {
        let s = a[k + dl + 1];
        let a_sl = &a[k..k + dl + 1];
        b.x(s);
        for &w in a_sl { b.cx(s, w); }
        crate::point_add::lehmer_pl::add_zero_c0(b, a_sl, d, false, dirty);
        for &w in a_sl { b.cx(s, w); }
    }
    crate::point_add::lehmer_inv::cadd_zero_c0(b, a[dl], &a[..dl], d, dirty);
    b.x(a[dl]);
}

fn divide_packed(b: &mut B, word: &[Q], u: &[Q], c: Q, t: Q, pool: &[Q], dirty: &[Q]) {
    packed_rows(b, word, u, c, t, pool, dirty, None);
}

// A matched divider and its inverse share each row's input masks.
// Some pairs start with the inverse divider (an exact product seed).
// In that case record the adjoint of the measured row so the masks
// are produced on the first traversal in either orientation.
fn packed_rows(
    b: &mut B, word: &[Q], u: &[Q], c: Q, t: Q, pool: &[Q], dirty: &[Q],
    paired_inverse: Option<bool>,
) {
    let n = u.len();
    let steps = word.len() - n;
    assert!(steps != 0);
    for i in (0..steps).rev() {
        let (low, hi) = word[i..].split_at(n);
        if let Some(inverse) = paired_inverse {
            let dst = &word[i..=i+n];
            let flip = |b: &mut B| {
                for &q in dst {
                    if i + 1 == steps { b.x(q); } else { b.cx(hi[1], q); }
                }
            };
            flip(b);
            b.begin();
            add_unsigned(b, dst, u, false, c, t, pool, dirty);
            let undo = b.end();
            super::super::paired_sum(b, dst, u, [c, t], inverse, undo);
            flip(b);
        } else if i + 1 == steps {
            add_unsigned(b, &word[i..], u, true, c, t, pool, dirty);
        } else {
            let sig = hi[1];
            b.cx(sig, c);
            crate::point_add::lehmer_inv::add_signed_tail(
                b,
                sig,
                c,
                low,
                u,
                &hi[..1],
                t,
                &[],
                dirty,
                pool,
            );
            b.cx(sig, c);
        }
        b.x(hi[0]);
    }
    b.x(word[n]);
    cadd_fast(b, word[n], &word[..n], u, n, c, t, pool, dirty);
    b.x(word[n]);
}

// B = p mod (2u) is odd even for an even denominator. Reduce the
// 255 high bits of p in three chunks, retaining two short remainders.
fn modulus(b: &mut B, u: &[Q], dst: &[Q], pool: &[Q], dirty: &[Q]) {
    let n = u.len();
    let (hi, w) = pool.split_at(n);
    let (mid, w) = w.split_at(n);
    let reduce = |b: &mut B, at: usize, len: usize, high: &[Q], target: &[Q]| {
        let (v, w) = w.split_at(len + n - high.len());
        let word = [v, high].concat();
        b.begin();
        for (i, &q) in v[..len].iter().enumerate() {
            if p().bit(at + i) {
                b.x(q);
            }
        }
        divide_packed(b, &word, u, w[0], w[1], &w[2..], dirty);
        let trial = b.end();
        b.play(&trial, false);
        copy(b, &word[..n], target);
        b.play(&trial, true);
    };
    b.begin();
    reduce(b, 186, 70, &[], hi);
    reduce(b, 94, 92, hi, mid);
    let load = b.end();
    b.play(&load, false);
    reduce(b, 1, 93, mid, &dst[1..]);
    b.play(&load, true);
    b.x(dst[0]);
}

// Small denominators use a unary traversal. The two children share
// one AND, since the low child is parent XOR high child. Load
// eight residues at each leaf and select with three low bits.
fn lookup(b: &mut B, u: &[Q], out: &[Q], pool: &[Q]) {
    fn visit(b: &mut B, u: &[Q], dst: &[Q], pool: &[Q], parent: Q, index: usize) {
        if let Some((&bit, rest)) = u.split_last() {
            let (next, p) = (pool[0], &pool[1..]);
            b.and_c(parent, bit, next);
            visit(b, rest, dst, p, next, 2 * index + 1);
            b.cx(parent, next);
            visit(b, rest, dst, p, next, 2 * index);
            b.cx(parent, next);
            b.and_u(parent, bit, next);
        } else {
            for (offset, dst) in dst.chunks_exact(dst.len() / 8).enumerate() {
                let index = 8 * index + offset;
                if index <= 1 {
                    continue;
                }
                let (mut a, mut d) = (index as i64, (p() % N::from(index)).as_limbs()[0] as i64);
                let (mut v, mut w) = (0i64, 1i64);
                while d != 0 {
                    (v, w) = (w, v - a / d * w);
                    (a, d) = (d, a % d);
                }
                let residue = (-v).rem_euclid(index as i64);
                for (i, &q) in dst.iter().enumerate() {
                    if residue >> i & 1 != 0 {
                        b.cx(parent, q);
                    }
                }
            }
        }
    }
    let n = out.len();
    let (table, work) = pool.split_at(8 * n);
    let (&top, rest) = u[3..].split_last().unwrap();
    b.begin();
    visit(b, rest, table, work, top, 1);
    b.x(top);
    visit(b, rest, table, work, top, 0);
    b.x(top);
    for (i, &q) in u[..3].iter().enumerate() {
        let span = n << i;
        for chunk in table.chunks_exact(2 * span) {
            cswap_regs(b, q, &chunk[..n], &chunk[span..span + n]);
        }
    }
    let read = b.end();
    b.play(&read, false);
    copy(b, &table[..n], out);
    b.play(&read, true);
}

// -1/p mod u. For h>23 use the exact Euclidean trace on (u,p mod u).
// Otherwise run binary gcd on (u,B), always keeping the second
// operand odd. Each tick drops the total bit length by at least one
// until we reach (0,1). Then replay the same choices on coefficients
// modulo B. If beta*u = 1 mod B, (beta*u - 1)/B is the answer.
fn reciprocal(b: &mut B, u: &[Q], out: &[Q], pool: &[Q], dirty: &[Q]) {
    if u.len() > 23 {
        let n = u.len();
        let (r, w) = pool.split_at(n);
        if n > 28 {
            return stack::euclid(b, r, Some(u), out, w, dirty);
        }
        b.begin();

        let (hi, w) = w.split_at(n);
        let (mid, w) = w.split_at(n);
        let space = w;
        let reduce = |b: &mut B, at: usize, len: usize, high: &[Q], dst: &[Q]| {
            let bank = if high.len() != 0 {
                space.to_vec()
            } else {
                [space, mid].concat()
            };
            let (buf, w) = bank.split_at(n + len - high.len());
            let word = [buf, high].concat();
            b.begin();
            for (i, &q) in buf[..len].iter().enumerate() {
                if p().bit(at + i) {
                    b.x(q);
                }
            }
            divide_packed(b, &word, u, w[0], w[1], &w[2..], dirty);
            let rec = b.end();
            b.play(&rec, false);
            copy(b, &word[..n], dst);
            b.play(&rec, true);
        };
        b.begin();
        reduce(b, 173, 83, &[], hi);
        reduce(b, 86, 87, hi, mid);
        let load = b.end_fresh_word(&[hi, mid].concat());
        b.play(&load, false);
        reduce(b, 0, 86, mid, r);
        b.play(&load, true);
        let load = b.end_fresh_word(r);
        b.play(&load, false);
        euclid(b, r, Some(u), out, &pool[n..], dirty);

        b.play(&load, true);
        return;
    }
    if u.len() <= 16 {
        return lookup(b, u, out, pool);
    }
    use crate::point_add::lehmer_inv::div_odd_fast;
    let n = u.len();
    let (m, w) = pool.split_at(n + 1);
    b.begin();
    modulus(b, u, m, w, dirty);
    let load = b.end();
    b.play(&load, false);
    // Initial combined length <= 2n+1. At length two the only
    // unfinished pair is (1,1), so the final swap is unnecessary.
    let (history, w) = w.split_at(4 * n - 1);
    let (a, w) = w.split_at(n + 2);
    let (d, w) = w.split_at(n + 2);
    let (c, t, g, work) = (w[0], w[1], w[2], &w[3..]);
    b.begin();
    copy(b, u, a);
    copy(b, m, d);
    for pair in history.chunks(2) {
        let odd = pair[0];
        b.cx(a[0], odd);
        if let Some(&swap) = pair.get(1) {
            ge_probe_pool(b, a, d, swap, Some(odd), c, work, dirty);
            b.cx(odd, swap);
            cswap_regs(b, swap, a, d);
        }
        csub_fast(b, odd, a, d, a.len(), c, t, work, dirty);
        for i in 1..a.len() {
            b.swap(a[i - 1], a[i]);
        }
    }
    b.x(d[0]);
    let trace = b.end();
    b.play(&trace, false);
    b.begin();
    // With B=1 the coefficients stay at zero. Use beta=1 at exit.
    nz_probe_pool(b, &m[1..], a[0], None, work, dirty);
    for pair in history.chunks(2) {
        let odd = pair[0];
        if let Some(&swap) = pair.get(1) {
            cswap_regs(b, swap, a, d);
        }
        csub_fast(b, odd, a, d, a.len(), c, t, work, dirty);
        b.cx(a[n + 1], g);
        cadd_fast(b, g, a, m, a.len(), c, t, work, dirty);
        // negative difference iff the corrected value plus d
        // crosses B; recompute it as a+d >= B.
        add_unsigned(b, a, d, false, c, t, work, dirty);
        ge_probe_pool(b, a, m, g, Some(odd), c, work, dirty);
        add_unsigned(b, a, d, true, c, t, work, dirty);
        b.cx(a[0], g);
        cadd_fast(b, g, a, m, a.len(), c, t, work, dirty);
        for i in 1..a.len() {
            b.swap(a[i - 1], a[i]);
        }
        // The discarded parity is 1 iff 2*a >= B.
        ge_probe_pool(
            b,
            &[&[a[n + 1]], &a[..n + 1]].concat(),
            m,
            g,
            None,
            c,
            work,
            dirty,
        );
    }
    b.x(d[0]);
    nz_probe_pool(b, &m[1..], d[0], None, work, dirty);
    let coeff = b.end();
    b.play(&coeff, false);
    for (i, &bit) in u.iter().enumerate() {
        cadd_fast(b, bit, &out[i..], d, n, c, t, work, dirty);
    }
    b.x(g);
    b.begin();
    inc_mixed(b, g, out, work, dirty);
    let one = b.end();
    b.play(&one, true);
    b.x(g);
    div_odd_fast(b, out, m, n, c, t, work, dirty);
    b.play(&coeff, true);
    b.play(&trace, true);
    b.play(&load, true);
}

// XOR q=(-z/p mod u) into dst. This is the unique lift for which
// (z + p*q)/u is an integer in [0,p).
fn lift_quotient(b: &mut B, z: &[Q], u: &[Q], dst: &[Q], inv: &[Q], w: &[Q], dirty: &[Q]) {
    let n = u.len();
    if n >= 40 || (n >= 24 && narrow_staged()) {
        // The low n wires of ext now hold z mod u. Multiply them
        // in place by inv, extending into just one more n-bit word.
        // inv=0 occurs only at u=1, where the remainder is zero.
        let (hi, w) = w.split_at(n);
        let bands = n >= 48 || (left_staged() && n >= 45);
        let j = if bands {
            // Each of g parking flags costs a wire. The remaining
            // span must cover n in g parking bands and one free band.
            let reserve = if left_staged() && n == 61 {
                5
            } else if left_staged() {
                2 + (2..=6).find(|&g| (w.len() - 2 - g) * (g + 1) >= n).unwrap()
            } else { 6 };
            if left_staged() { (n + reserve).saturating_sub(w.len()) } else { n + reserve - w.len() }
        } else if n == 47 {
            25
        } else if n > 43 {
            n / 2
        } else {
            0
        };
        let (top, w) = w.split_at(n - j);
        let (c, t, pad) = (w[0], w[1], &w[2..]);
        let ext = [z, hi].concat();
        let shared = &hi[n - j..];
        let prod = [&z[..n], top, shared].concat();
        let mul_remainder = |b: &mut B| {
            if narrow_staged() {
                packed_seed(b, &prod, inv, n, &[t, c], dirty);
            } else {
                triangular_seed(b, &prod, inv, n, t, c, dirty);
            }
        };
        b.begin();
        divide_packed(b, &ext, u, c, t, &[top, pad].concat(), dirty);
        if bands {
            // Partition the shared quotient suffix into bands. If
            // u >= 2^k, its top k quotient bits vanish. Otherwise
            // u and inv both have zeros at positions k and above.
            let span = n - j;
            let groups = j.div_ceil(span);
            // At h=61 the seven nested size predicates fit in a
            // three-bit count. The divider carries are free at both
            // parking boundaries. All other caps keep unary flags.
            let binary = left_staged() && n == 61;
            assert!(groups <= pad.len() || (binary && groups <= 7));
            let park = |b: &mut B, from: &[Q], to: &[Q]| {
                for i in 0..groups {
                    let start = i * span;
                    let end = j.min(start + span);
                    if binary {
                        use crate::point_add::lehmer_inv::ge_const_cubes_mcx;
                        ge_const_cubes_mcx(b, &pad[..3], i + 1, c, &[], dirty);
                        cswap_regs(b, c, &from[start..end], &to[start..end]);
                        ge_const_cubes_mcx(b, &pad[..3], i + 1, c, &[], dirty);
                    } else {
                        cswap_regs(b, pad[i], &from[start..end], &to[start..end]);
                    }
                }
            };
            let classify = |b: &mut B| {
                for i in 0..groups {
                    let k = j - i * span;
                    if binary {
                        let mask = i ^ (i + 1);
                        for (bit, &q) in pad[..3].iter().enumerate() {
                            if mask >> bit & 1 == 1 {
                                nz_probe_pool(b, &u[k..], q, None, &[c, t], dirty);
                                b.x(q);
                            }
                        }
                    } else {
                        nz_probe_pool(b, &u[k..], pad[i], None, &[], dirty);
                        b.x(pad[i]);
                    }
                }
            };
            classify(b);
            // The first band holds the lowest quotient bits, and
            // requires zeros above j. Lay the parking bands out in
            // reverse order without reversing bits inside a band.
            let slots = |word: &[Q]| -> Vec<Q> {
                (0..groups)
                    .flat_map(|i| {
                        let end = n - i * span;
                        &word[end - span.min(j - i * span)..end]
                    })
                    .copied()
                    .collect()
            };
            let us = slots(u);
            let is = slots(inv);
            park(b, shared, &us);
            mul_remainder(b);
            park(b, &us, &is);
            classify(b);
        } else if n == 47 {
            // For u < 2^22 park all 25 high bits. For larger u
            // only three can remain, and those are zero as well
            // once u reaches 2^25.
            let (small, mid) = (pad[0], pad[1]);
            let classify = |b: &mut B| {
                nz_probe_pool(b, &u[22..], small, None, &[], dirty);
                b.x(small);
                nz_probe_pool(b, &u[25..], mid, None, &[], dirty);
                b.x(mid);
            };
            classify(b);
            cswap_regs(b, mid, &shared[..3], &u[44..]);
            cswap_regs(b, small, &shared[3..], &u[22..44]);
            mul_remainder(b);
            cswap_regs(b, small, &u[22..44], &inv[22..44]);
            cswap_regs(b, mid, &u[44..], &inv[44..]);
            classify(b);
        } else if j != 0 {
            // If u >= 2^j, the top j quotient bits are zero.
            // Otherwise u and inv both have j leading zeros. Park
            // the quotient in u for the multiply, inv for division.
            let small = pad[0];
            nz_probe_pool(b, &u[j..], small, None, &pad[1..], dirty);
            b.x(small);
            cswap_regs(b, small, shared, &u[n - j..]);
            mul_remainder(b);
            cswap_regs(b, small, &u[n - j..], &inv[n - j..]);
            b.x(small);
            nz_probe_pool(b, &u[j..], small, None, &pad[1..], dirty);
        } else {
            mul_remainder(b);
        }
        divide_packed(b, &prod, u, c, t, pad, dirty);
        let mul = b.end();
        b.play(&mul, false);
        copy(b, &prod[..n], dst);
        b.play(&mul, true);
        return;
    }
    if n >= 38 {
        // q=floor(z/u) and inv<u cannot both occupy their top j
        // wires for j<=n/2. Lend the quotient prefix, hiding it in
        // the unused high controls of inv for small denominators.
        let j = n / 2;
        let (hi, w) = w.split_at(n);
        let (short, w) = w.split_at(2 * n - j);
        let (c, t, large, g, pad) = (w[0], w[1], w[2], w[3], &w[4..]);
        let ext = [z, hi].concat();
        let top = &hi[n - j..];
        let prod = [short, top].concat();
        b.begin();
        divide_packed(b, &ext, u, c, t, &[short, pad].concat(), dirty);
        nz_probe_pool(b, &u[j..], large, None, pad, dirty);
        b.x(large);
        cswap_regs(b, large, top, &inv[n - j..]);
        b.x(large);
        for (i, &bit) in inv.iter().enumerate() {
            let gate = if i < n - j {
                bit
            } else {
                b.and_c(large, bit, g);
                g
            };
            cadd_fast(b, gate, &prod[i..], &ext[..n], n, c, t, pad, dirty);
            if i >= n - j {
                b.and_u(large, bit, g);
            }
        }
        divide_packed(b, &prod, u, c, t, pad, dirty);
        let mul = b.end();
        b.play(&mul, false);
        copy(b, &prod[..n], dst);
        b.play(&mul, true);
        return;
    }
    let (hi, w) = w.split_at(n);
    let (prod, w) = w.split_at(2 * n);
    let (c, t, work) = (w[0], w[1], &w[2..]);
    b.begin();
    let ext = [z, hi].concat();
    if n > 23 {
        divide_packed(b, &ext, u, c, t, &[work, prod].concat(), dirty);
    } else {
        divide_packed(b, &ext, u, c, t, work, dirty);
    }
    for (i, &bit) in inv.iter().enumerate() {
        cadd_fast(b, bit, &prod[i..], &ext[..n], n, c, t, work, dirty);
    }
    divide_packed(b, prod, u, c, t, work, dirty);
    let mul = b.end();
    b.play(&mul, false);
    copy(b, &prod[..n], dst);
    b.play(&mul, true);
}

fn lift(b: &mut B, z: &[Q], u: &[Q], q: &[Q], w: &[Q], dirty: &[Q]) {
    let n = u.len();
    let (k, c, t, w) = (w[0], w[1], w[2], &w[3..]);
    let split = w.len() < n + 33;
    // At h=61 even 977*(q+1)+2^32 fits in n+10 bits.
    let extra = if left_staged() && n == 61 { 10 } else if split { 11 } else { 33 };
    let (small, work) = w.split_at(n + extra);
    let ext = [z, &[k]].concat();
    let scaled = |b: &mut B, plus: bool| {
        if plus {
            for i in 0..33 {
                if C >> i & 1 != 0 {
                    b.x(small[i]);
                }
            }
        }
        for i in [0, 4, 6, 7, 8, 9, 32] {
            if split && i == 32 {
                continue;
            }
            add_unsigned(b, &small[i..], q, false, c, t, work, dirty);
        }
    };
    b.begin();
    scaled(b, false);
    let scale = b.end();
    b.play(&scale, false);
    if split {
        add_unsigned(b, &ext[32..], q, true, c, t, work, dirty);
    }
    add_unsigned(b, &ext, small, true, c, t, work, dirty);
    b.play(&scale, true);
    b.begin();
    inc_mixed(b, k, q, work, dirty);
    let dec = b.end();
    b.play(&dec, true);
    // A borrow lowers the high word to q-1. Adding (high+1)*C
    // back to the low word crosses the radix exactly on this branch.
    b.begin();
    scaled(b, true);
    let scale = b.end();
    b.play(&scale, false);
    if split {
        add_unsigned(b, &ext[32..], q, false, c, t, work, dirty);
    }
    add_unsigned(b, &ext, small, false, c, t, work, dirty);
    add_unsigned(b, z, small, true, c, t, work, dirty);
    if split {
        add_unsigned(b, &z[32..], q, true, c, t, work, dirty);
    }
    b.play(&scale, true);
    let word = [z, q].concat();
    divide_packed(b, &word, u, c, t, if n >= 37 || narrow_staged() { w } else { work }, dirty);
    for i in 0..256 {
        b.swap(word[i], word[i + n]);
    }
}

// Reverse packed division from an exact quotient and a reduced remainder.
// The signed rows also handle even factors, without a valuation probe.
fn packed_seed(b: &mut B, z: &[Q], r: &[Q], d: usize, work: &[Q], dirty: &[Q]) {
    let n = r.len();
    assert_eq!(n + d, z.len());
    assert!(d <= n);
    if crate::point_add::lehmer_pl::slim_staged() {
        // The remainder may be nonzero. Send D past it intact.
        for part in [&z[..d], &z[d..], z] {
            for i in 0..part.len() / 2 { b.swap(part[i], part[part.len() - 1 - i]); }
        }
    } else {
        for i in 0..d { b.swap(z[i], z[n+i]); }
    }
    b.begin();
    let paired = crate::point_add::lehmer_pl::slim_staged() && b.stage_words;
    packed_rows(b, z, r, work[0], work[1], &work[2..], dirty, paired.then_some(true));
    let divide = b.end();
    b.play(&divide, true);

    // At r=0 every signed addition is the identity. Only the quotient
    // complements ran, so restore D in the low positions on this branch.
    let zero = work[0];
    super::zero(b, r, zero, dirty);
    for &q in &z[n..] { b.cx(zero, q); }
    cswap_regs(b, zero, &z[..d], &z[n..]);
    super::zero(b, r, zero, dirty);
}

// Process D from high to low, leaving every unread digit in its
// original position. After moving D[i] to g, the slice starting at
// i contains 2*floor(D/2^(i+1))*r. After the add its bit v2(r) is
// D[i]. Comparing the reversed slice with its XOR by r reads that
// bit, since it is the first position at which they differ.
fn triangular_seed(b: &mut B, z: &[Q], r: &[Q], d: usize, g: Q, c: Q, dirty: &[Q]) {
    use crate::point_add::arith::ttk_carry;
    // For r=0 substitute 1. Keep the zero indicator in the carry
    // wire. In that branch adding into an empty low digit never
    // carries, so every tail receives one extra increment. Together
    // these set exactly the high d bits. The comparison's incoming
    // borrow affects only equality, impossible with a nonzero r.
    super::zero(b, r, c, dirty);
    b.cx(c, r[0]);
    let rev: Vec<_> = r.iter().copied().rev().collect();
    for i in (0..d).rev() {
        let (a, tail) = z[i..].split_at(r.len());
        b.swap(a[0], g);
        ttk_add(b, r, a, Some(g), Some((c, dirty[0])));
        inc_mixed(b, c, tail, &[], dirty);
        for &q in a {
            b.x(q);
        }
        ttk_carry(b, r, a, g, c, dirty[0]);
        for &q in a {
            b.x(q);
        }
        let az: Vec<_> = a.iter().copied().rev().collect();
        copy(b, a, r);
        ge_probe_pool(b, &rev, &az, g, None, c, &[], dirty);
        b.x(g);
        copy(b, a, r);
    }
    for &q in &z[r.len()..] {
        b.cx(c, q);
    }
    b.cx(c, r[0]);
    super::zero(b, r, c, dirty);
}

// Small-width fallback for Q685..687. The private controls would
// otherwise crowd out the last few denominator digits. Adapt the
// folded seed from ca119818 with a wider alias and valuation check.
const FOLD_GUARD: usize = 26;

// Exposing the odd unit needs d + 2*limit + FOLD_GUARD + t - 1
// wires out of 256 - d + t. Fill the available pairs, retaining
// a 28-bit minimum in the below-band feasibility diagnostic.
fn valuation_bits(d: usize) -> usize {
    ((257 - FOLD_GUARD) / 2 - d).max(28)
}

fn carryless_seed(b: &mut B, word: &[Q], r: &[Q], d: usize, dirty: &[Q]) {
    let n = r.len();
    assert_eq!(n + d, word.len());
    for i in 0..d {
        b.swap(word[i], word[n + i]);
    }
    b.begin();
    for i in (0..d).rev() {
        let row = &word[i..=i + n];
        let flip = |b: &mut B| {
            for &q in row {
                if i + 1 == d {
                    b.x(q);
                } else {
                    b.cx(word[i + n + 1], q);
                }
            }
        };
        flip(b);
        ttk_add(b, &[r, &dirty[..1]].concat(), row, None, None);
        b.cx(dirty[0], row[n]);
        flip(b);
        b.x(row[n]);
    }
    b.x(word[n]);
    ttk_add(b, r, &word[..n], Some(word[n]), None);
    b.x(word[n]);
    let divide = b.end();
    b.play(&divide, true);

    // Division by zero only complements the packed prefix. Apply
    // the zero-branch permutation with a borrowed control.
    let flag = dirty[0];
    for _ in 0..2 {
        super::zero(b, r, flag, &[&dirty[1..], &word[..n]].concat());
        for &q in &word[n..] {
            b.cx(flag, q);
        }
    }
    for _ in 0..2 {
        super::zero(b, r, flag, &[&dirty[1..], &word[d..n]].concat());
        cswap_regs(b, flag, &word[..d], &word[n..]);
    }
}

// Multiplication modulo a power of two, with the bottom bit of the
// multiplier implied. Each successive row acts on a finished suffix.
fn times_unit(b: &mut B, x: &[Q], high: &[Q]) {
    assert_eq!(x.len(), high.len() + 1);
    for i in (0..x.len() - 1).rev() {
        let dst = &x[i + 1..];
        if dst.len() == 1 {
            b.ccx(x[i], high[0], dst[0]);
        } else {
            ttk_add(b, &high[..dst.len()], dst, Some(x[i]), None);
        }
    }
}

// Move the unary valuation prefix past m-1 payload bits. A branch
// is recognized on entry by the prefix, on exit by its new position.
// The all-zero prefix is a separate code for the exceptional tail.
fn expose_unit(b: &mut B, r: &[Q], m: usize, limit: usize, d: Option<&[Q]>, work: &[Q], dirty: &[Q]) {
    let (done, f) = (work[0], work[1]);
    let probe = |b: &mut B, w: &[Q], i: usize| {
        for &q in &w[..i] {
            b.x(q);
        }
        mcx_dirty(b, &[&[done][..], &w[..(i + 1).min(limit)]].concat(), f, dirty);
        for &q in &w[..i] {
            b.x(q);
        }
    };
    for i in 0..=limit {
        b.x(done);
        probe(b, r, i);
        b.x(done);
        let n = (i + 1).min(limit);
        if let Some(x) = d {
            if i > 0 && i < limit {
                for j in (0..x.len() - i).rev() {
                    b.cswap(f, x[j], x[j + i]);
                }
            }
        }
        let a = &r[..m - 1 + n];
        for w in [&a[..n], &a[n..], a] {
            for j in 0..w.len() / 2 {
                b.cswap(f, w[j], w[w.len() - 1 - j]);
            }
        }
        b.cx(f, done);
        probe(b, &r[m - 1..], i);
    }
    b.x(done);
}

// A borrowed odd unit S (the bottom bit is implicit) supplies a
// reversible inverse without a second clean word:
// (R,S) -> (RS,S) -> (RS,1/R) -> (S,1/R) -> (1/R,S).
fn invert_unit(b: &mut B, high: &[Q], one: Q, dirty: &[Q]) {
    let s = &dirty[..high.len()];
    let r = [&[one][..], high].concat();
    b.x(one);
    times_unit(b, &r, s);
    b.begin();
    times_unit(b, &[&[one][..], s].concat(), high);
    let mul = b.end();
    b.play(&mul, true);
    times_unit(b, &r, s);
    for (&a, &c) in s.iter().zip(high) {
        b.swap(a, c);
    }
    b.x(one);
}

fn folded_seed(b: &mut B, z: &[Q], r: &[Q], d: usize, work: &[Q], dirty: &[Q]) {
    let t = r.len() + d - 256;
    // The first limit wires identify the valuation. A further
    // FOLD_GUARD+t bits distinguish all possible overflow candidates.
    assert!(t > 0);
    let limit = valuation_bits(d);
    let m = d + limit + FOLD_GUARD + t;
    assert!(m - 1 + limit <= r.len());
    let (done, flag) = (work[0], work[1]);
    // Round r/2^t to an odd integer. This changes D*r by less
    // than 2^(d+t). Restore the bottom m bits exactly below.
    b.x(done);
    let factor = [&[done][..], &r[t + 1..]].concat();
    carryless_seed(b, z, &factor, d, dirty);
    b.x(done);
    b.begin();
    times_unit(b, &z[..m - t], &r[t + 1..m]);
    let div = b.end();
    b.play(&div, true);
    for w in [&z[m - t..256 - t], &z[256 - t..], &z[m - t..]] {
        for j in 0..w.len() / 2 {
            b.swap(w[j], w[w.len() - 1 - j]);
        }
    }
    let lo = &z[..m];
    let top = &lo[m - t..];
    expose_unit(b, r, m, limit, Some(&lo[..d + limit]), work, dirty);
    let unit = &r[..m - 1];
    invert_unit(b, unit, flag, dirty);
    // An unprocessed branch still contains (2^v D, k). Enter at
    // k, erase the index and apply one increment C/R per remaining
    // step. Earlier entries are distinguished by the high guard.
    let high = &lo[d + limit..];
    for k in (0..1usize << t).rev() {
        b.x(done);
        for (i, &q) in top.iter().enumerate() {
            if k >> i & 1 == 0 {
                b.x(q);
            }
        }
        mcx_dirty(b, &[top, &[done]].concat(), flag, dirty);
        for (i, &q) in top.iter().enumerate() {
            if k >> i & 1 == 0 {
                b.x(q);
            }
        }
        b.x(done);
        for (i, &q) in top.iter().enumerate() {
            if k >> i & 1 != 0 {
                b.cx(flag, q);
            }
        }
        b.cx(flag, done);
        for &q in high {
            b.x(q);
        }
        mcx_dirty(b, &[high, &[done]].concat(), flag, dirty);
        for &q in high {
            b.x(q);
        }
        if k != 0 {
            b.x(flag);
            let src = [&[flag][..], unit].concat();
            for j in [0, 4, 6, 10, 32] {
                b.begin();
                ttk_add(b, &src[..m - j], &lo[j..], Some(done), None);
                let add = b.end();
                b.play(&add, j == 6);
            }
            b.x(flag);
        }
    }
    b.x(done);
    invert_unit(b, unit, flag, dirty);
    times_unit(b, lo, unit);
    b.begin();
    expose_unit(b, r, m, limit, None, work, dirty);
    let norm = b.end();
    b.play(&norm, true);
}


// Multiply x (len m) by odd unit (1 + 2 * high) mod 2^m when high.len() <= m - 1.
// Signed-Binary (Zeiche-Reihe) + Kamm-Uebertrag: decomposes high = r1 + 2*h2 so every row uses
// uncontrolled Cuccaro MAJ/UMA (2*L instead of 3*L..5*L Toffolis), then subtracts 2*h2 once at end.
fn times_unit_short(b: &mut B, x: &[Q], high: &[Q], c_bit: Q, dirty: &[Q]) {
    let n = x.len();
    let hl = high.len();
    assert!(hl <= n - 1 && hl >= 2);
    let r1 = high[0];
    let h2 = &high[1..];
    let hl2 = h2.len();
    for i in (0..n - 1).rev() {
        let dst = &x[i + 1..];
        let l = dst.len();
        if l == 1 {
            b.cx(h2[0], dst[0]);
            b.ccx(x[i], r1, dst[0]);
        } else {
            for &q in dst {
                b.cx(x[i], q);
                b.x(q);
            }
            b.ccx(x[i], r1, c_bit);
            if l <= hl2 {
                crate::point_add::arith::cuccaro_add_crest(b, &h2[..l], dst, c_bit, &[], dirty);
            } else {
                crate::point_add::arith::cuccaro_add_crest(b, h2, &dst[..hl2], c_bit, &dst[hl2..], dirty);
            }
            b.ccx(x[i], r1, c_bit);
            for &q in dst {
                b.x(q);
                b.cx(x[i], q);
            }
        }
    }
    // Single final offset: x[1..n] <- x[1..n] - h2 (mod 2^(n-1)) via ~(~x[1..n] + h2) with cin=c_bit=0
    let dst = &x[1..];
    for &q in dst { b.x(q); }
    if dst.len() <= hl2 {
        crate::point_add::arith::cuccaro_add_crest(b, &h2[..dst.len()], dst, c_bit, &[], dirty);
    } else {
        crate::point_add::arith::cuccaro_add_crest(b, h2, &dst[..hl2], c_bit, &dst[hl2..], dirty);
    }
    for &q in dst { b.x(q); }
}

// Exact r.len()-bit v2(r) bijection for v in 0..limit (no m <= r.len() constraint!):
// - v == 0: r[0] == 1, r[1..] = R[1..] untouched.
// - 1 <= v < limit: r[0] == 0, r[1..n_r] becomes [R[1..n_r-v], 1, 0^{v-1}].
// - v >= limit: r[0..limit] == 0, untouched.
// Also shifts d_reg left by v when Some(d_reg) is passed.
fn expose_unit_compact(b: &mut B, r: &[Q], limit: usize, d_reg: Option<&[Q]>, work: &[Q], dirty: &[Q]) {
    let (done, f) = (work[0], work[1]);
    let nr = r.len();
    assert!(limit < nr);
    // Handle v = 0: if r[0] == 1, just set done = 1 (r untouched!)
    b.cx(r[0], done);
    // Handle v = 1..limit:
    for v in 1..limit {
        // f ^= !done & (r[0..v] == 0) & (r[v] == 1)
        b.x(done);
        for &q in &r[..v] { b.x(q); }
        let mut cc = Vec::with_capacity(v + 2);
        cc.push(done);
        cc.extend_from_slice(&r[..=v]);
        mcx_dirty(b, &cc, f, dirty);
        for &q in &r[..v] { b.x(q); }
        b.x(done);

        if let Some(x) = d_reg {
            for j in (0..x.len() - v).rev() {
                b.cswap(f, x[j], x[j + v]);
            }
        }
        // Two reversals on r[1..nr]: rev(r[v+1..nr]) then rev(r[1..nr])
        // transforms [0^{v-1}, 1, b1..b_{nr-1-v}] -> [b1..b_{nr-1-v}, 1, 0^{v-1}]!
        let tail = &r[v + 1..nr];
        for j in 0..tail.len() / 2 {
            b.cswap(f, tail[j], tail[tail.len() - 1 - j]);
        }
        let body = &r[1..nr];
        for j in 0..body.len() / 2 {
            b.cswap(f, body[j], body[body.len() - 1 - j]);
        }
        b.cx(f, done);
        // Uncompute f: done==1 & r[0]==0 & r[nr-v]==1 & r[nr-v+1..nr]==0
        b.x(r[0]);
        for &q in &r[nr - v + 1..nr] { b.x(q); }
        let mut uc = Vec::with_capacity(v + 2);
        uc.push(done);
        uc.push(r[0]);
        uc.extend_from_slice(&r[nr - v..nr]);
        mcx_dirty(b, &uc, f, dirty);
        for &q in &r[nr - v + 1..nr] { b.x(q); }
        b.x(r[0]);
    }
    // Clear done: done == 1 iff NOT(r[0..limit] == 0)! Wait: after encoding, if v < limit then
    // either r[0]==1 (v=0) or r[0]==0 & r[nr-limit+1..nr] != 0 (sentinel 1 is in nr-limit+1..nr)!
    // If v >= limit, done == 0 AND r[0]==0 AND r[nr-limit+1..nr] could be anything!
    // Wait: we MUST clear `done` cleanly for ALL v including v >= limit!
    // Check: when v >= limit, r[0..limit] == 0 STILL holds (untouched!), whereas for v < limit:
    //   v == 0 => r[0] == 1
    //   1 <= v < limit => r[0] == 0, AND wait: could R[1..limit] happen to be 0? YES!
    // So instead, handle v == limit sentinel OR track done = !(r[0]==0 && ...):
    // Even simpler: just uncompute done by flipping done on v==0 (r[0]==1) and on each v=1..limit (r[0]==0 && r[nr-v]==1 && r[nr-v+1..nr]==0)?
    // NO! If v >= limit, r[nr-v..nr] could ALSO match [1, 0^{v-1}]!
    // Wait: if we ONLY support v < limit (v >= limit is the rare 2^{-15} failure tail, JUST like stock expose_unit!),
    // stock expose_unit does `b.x(done)` at line 1159 (expecting done == 1 on all valid v < limit!).
    // CHECK stock expose_unit line 1138: it loops `0..=limit` so even `v >= limit` sets done=1!
    // Here for v < limit, done == 1 identically, so `b.x(done)` clears done to 0 on ALL valid lanes (v < limit)!
    b.x(done);
}

// Multiply lo (len m) by true odd unit R_true encoded in compact r (len nr) mod 2^m.
// R_enc = 1 + sum_{j=1}^{nr-1} r[j]*2^j; R_true = R_enc - [r[0]==0 && 1<=v<limit] * 2^{nr-v}.
// Splits times_unit_short at i_split = m - 1 - (nr - limit + 1) so sentinel subtraction sees unmodified lo_in[0..]!
fn times_unit_compact(b: &mut B, lo: &[Q], r: &[Q], limit: usize, c_bit: Q, dirty: &[Q]) {
    let m = lo.len();
    let nr = r.len();
    assert!(nr >= 3);
    let r1 = r[1];
    let h2 = &r[2..nr];
    let hl2 = h2.len(); // nr - 2
    let j_min = nr - limit + 1; // smallest sentinel weight index (v = limit - 1)
    assert!(j_min < nr && m > j_min);
    let i_split = m - j_min; // for i >= i_split, dst.len() = m - 1 - i < j_min, so sentinel r[j>=j_min] is NEVER read!
    assert!(i_split < j_min, "sentinel subtraction requires i_split ({i_split}) < j_min ({j_min})");

    // Signed-Binary (Zeiche-Reihe) + Kamm-Uebertrag:
    // Each row adds +(h2 + r1) if lo[i]==1 else -h2 (via ~(~dst + h2)), using uncontrolled Cuccaro MAJ/UMA
    // (2*L Toffolis vs 3*L..5*L), followed by a single final -h2 on lo[1..m] (commutes with Part 2!).
    let run_row = |b: &mut B, i: usize| {
        let dst = &lo[i + 1..];
        let l = dst.len();
        if l == 1 {
            b.cx(h2[0], dst[0]);
            b.ccx(lo[i], r1, dst[0]);
        } else {
            for &q in dst {
                b.cx(lo[i], q);
                b.x(q);
            }
            b.ccx(lo[i], r1, c_bit);
            if l <= hl2 {
                crate::point_add::arith::cuccaro_add_crest(b, &h2[..l], dst, c_bit, &[], dirty);
            } else {
                crate::point_add::arith::cuccaro_add_crest(b, h2, &dst[..hl2], c_bit, &dst[hl2..], dirty);
            }
            b.ccx(lo[i], r1, c_bit);
            for &q in dst {
                b.x(q);
                b.cx(lo[i], q);
            }
        }
    };

    // Part 1: i from m - 2 down to i_split (never reads r[j_min..nr], leaves lo[0..=i_split] untouched!)
    for i in (i_split..m - 1).rev() {
        run_row(b, i);
    }
    // Part 2: Subtract lo_in[0..m-j] from lo[j..m] for each sentinel j = nr - v (v = 1..limit)!
    for v in 1..limit {
        let j = nr - v;
        if j >= m { continue; }
        let w = m - j; // <= i_split < j, so lo[0..w] is completely disjoint from lo[j..m] and still equals lo_in[0..w]!
        b.x(r[0]);
        for &q in &r[j + 1..nr] { b.x(q); }
        let mut cc = Vec::with_capacity(v + 1);
        cc.push(r[0]);
        cc.extend_from_slice(&r[j..nr]);
        mcx_dirty(b, &cc, c_bit, dirty);
        for &q in &r[j + 1..nr] { b.x(q); }
        b.x(r[0]);

        if w == 1 {
            b.ccx(c_bit, lo[0], lo[j]);
        } else {
            b.begin();
            ttk_add(b, &lo[..w], &lo[j..m], Some(c_bit), None);
            let add_rec = b.end();
            b.play(&add_rec, true);
        }

        b.x(r[0]);
        for &q in &r[j + 1..nr] { b.x(q); }
        mcx_dirty(b, &cc, c_bit, dirty);
        for &q in &r[j + 1..nr] { b.x(q); }
        b.x(r[0]);
    }
    // Part 3: i from i_split - 1 down to 0
    for i in (0..i_split).rev() {
        run_row(b, i);
    }
    // Part 4: Single final offset lo[1..m] <- lo[1..m] - h2 (mod 2^(m-1)) via ~(~lo[1..m] + h2) with cin=c_bit=0
    let dst = &lo[1..];
    for &q in dst { b.x(q); }
    if dst.len() <= hl2 {
        crate::point_add::arith::cuccaro_add_crest(b, &h2[..dst.len()], dst, c_bit, &[], dirty);
    } else {
        crate::point_add::arith::cuccaro_add_crest(b, h2, &dst[..hl2], c_bit, &dst[hl2..], dirty);
    }
    for &q in dst { b.x(q); }
}

// Extended Folded Seed (EFS) for arbitrary m > r.len() (e.g. Q=648 h=117 t=6: d=123, nr=139, m=158).
// Zero extra clean qubits beyond work[0..2]; uses in-place lo <- (lo*R + done*C)*R^{-1} mod 2^m!
// Spitz-Waechter: shift v = v2(r) < limit into a single top sentinel [R[1..L-v], 1, 0^v]
// using only 2 cswap reversals per i, keeping all L-1-v bits of R contiguous at r[0..L-1-v].
fn expose_unit_top(b: &mut B, r: &[Q], limit: usize, d: Option<&[Q]>, work: &[Q], dirty: &[Q]) {
    let (done, f) = (work[0], work[1]);
    let l = r.len();
    let probe_in = |b: &mut B, i: usize| {
        for &q in &r[..i] { b.x(q); }
        mcx_dirty(b, &[&[done][..], &r[..(i + 1).min(limit)]].concat(), f, dirty);
        for &q in &r[..i] { b.x(q); }
    };
    let probe_out = |b: &mut B, i: usize| {
        if i < limit {
            let mut cc = Vec::with_capacity(i + 2);
            cc.push(done);
            cc.push(r[l - 1 - i]);
            for &q in &r[l - i..l] { b.x(q); cc.push(q); }
            mcx_dirty(b, &cc, f, dirty);
            for &q in &r[l - i..l] { b.x(q); }
        } else {
            let mut cc = Vec::with_capacity(limit + 1);
            cc.push(done);
            for &q in &r[l - limit..l] { b.x(q); cc.push(q); }
            mcx_dirty(b, &cc, f, dirty);
            for &q in &r[l - limit..l] { b.x(q); }
        }
    };
    for i in 0..=limit {
        b.x(done);
        probe_in(b, i);
        b.x(done);
        let n = (i + 1).min(limit);
        if let Some(x) = d {
            if i > 0 && i < limit {
                for j in (0..x.len() - i).rev() {
                    b.cswap(f, x[j], x[j + i]);
                }
            }
        }
        // Reverse r[n..l], then reverse r[0..l]: [0^i, 1, R_hi] -> [R_hi, 1, 0^i]!
        for w in [&r[n..l], r] {
            for j in 0..w.len() / 2 {
                b.cswap(f, w[j], w[w.len() - 1 - j]);
            }
        }
        b.cx(f, done);
        probe_out(b, i);
    }
    b.x(done);
}

// Multiply lo (mod 2^m) by R after expose_unit_top(r, limit):
// 1 + 2*r = R + 2^(L - v), so one contiguous mul_odd_signed followed by subtracting the
// single sentinel term L_0 * 2^(L - v) over v in 0..limit!
fn times_unit_top(b: &mut B, lo: &[Q], r: &[Q], limit: usize, flag: Q, dirty: &[Q]) {
    let m = lo.len();
    let l = r.len();
    let odd_full = [&[dirty[0]][..], r].concat();
    let d_sub = &dirty[1..];
    crate::point_add::lehmer_inv::mul_odd_signed(b, lo, &odd_full, m, flag, flag, flag, &[], d_sub);
    let min_pos = l.saturating_sub(limit.saturating_sub(1));
    let tail_n = m.saturating_sub(min_pos);
    if tail_n > 0 && min_pos > tail_n {
        let odd_sm = [&[dirty[0]][..], &r[..tail_n.min(l)]].concat();
        if tail_n >= 2 {
            crate::point_add::lehmer_inv::div_odd_signed(b, &lo[..tail_n], &odd_sm, tail_n, flag, flag, flag, &[], d_sub);
        }
        for v in 0..limit {
            let pos = l - v;
            if pos >= m { continue; }
            let w = m - pos;
            if v == 0 {
                let ctl = r[l - 1];
                if w == 1 {
                    b.ccx(ctl, lo[0], lo[pos]);
                } else {
                    b.begin();
                    ttk_add(b, &lo[..w], &lo[pos..], Some(ctl), None);
                    let add = b.end();
                    b.play(&add, true);
                }
            } else {
                let toggle_v = |b: &mut B| {
                    let mut cc = Vec::with_capacity(v + 1);
                    cc.push(r[l - 1 - v]);
                    for &q in &r[l - v..l] { b.x(q); cc.push(q); }
                    mcx_dirty(b, &cc, flag, dirty);
                    for &q in &r[l - v..l] { b.x(q); }
                };
                toggle_v(b);
                if w == 1 {
                    b.ccx(flag, lo[0], lo[pos]);
                } else {
                    b.begin();
                    ttk_add(b, &lo[..w], &lo[pos..], Some(flag), None);
                    let add = b.end();
                    b.play(&add, true);
                }
                toggle_v(b);
            }
        }
        if tail_n >= 2 {
            crate::point_add::lehmer_inv::mul_odd_signed(b, &lo[..tail_n], &odd_sm, tail_n, flag, flag, flag, &[], d_sub);
        }
    }
}

fn folded_seed_wide(b: &mut B, z: &[Q], r: &[Q], d: usize, work: &[Q], dirty: &[Q]) {
    let t = r.len() + d - 256;
    assert!(t > 0);
    let limit = std::env::var("NC90_EFS_LIMIT").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(17).clamp(8, 22);
    let guard = std::env::var("NC90_EFS_GUARD").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(20).clamp(10, 24);
    let m = d + limit + guard + t;
    assert!(m <= 256, "folded_seed_wide m={m} > 256");
    let (done, flag) = (work[0], work[1]);

    // 1. Exact integer product z = D * R_round where R_round = (r >> t) | 1 (len 256 - d)
    b.x(done);
    let factor = [&[done][..], &r[t + 1..]].concat();
    carryless_seed(b, z, &factor, d, dirty);
    b.x(done);

    let ex_dirty = [dirty, &z[m..]].concat();
    let use_top = std::env::var("NC90_EFS_TOP").map(|v| v != "0").unwrap_or(false)
        && ex_dirty.len() >= 2 && r.len() > limit && (r.len() - (limit - 1)) > m.saturating_sub(r.len() - (limit - 1));

    // 2. Divide z[..m - t] by R_round -> z[..d] = D, z[d..m-t] = 0, z[m-t..256] = top(D * R_round)
    if use_top && r.len() > t + 2 {
        let odd_pad = [&[ex_dirty[0]][..], &r[t + 1..]].concat();
        crate::point_add::lehmer_inv::div_odd_signed(b, &z[..m - t], &odd_pad, m - t, done, flag, flag, &work[2..], &ex_dirty[1..]);
    } else {
        b.begin();
        times_unit_short(b, &z[..m - t], &r[t + 1..], flag, dirty);
        let div = b.end();
        b.play(&div, true);
    }

    // 3. Rotate z[m-t..256] left by t -> z[m..256] = top(D*r mod p), z[m-t..m] = k in 0..2^t
    for w in [&z[m - t..256 - t], &z[256 - t..], &z[m - t..]] {
        for j in 0..w.len() / 2 {
            b.swap(w[j], w[w.len() - 1 - j]);
        }
    }

    let lo = &z[..m];
    let top = &lo[m - t..];
    let high = &lo[d + limit..];

    // 4. Compact v2(r) bijection + shift lo[..d+limit] left by v
    if use_top {
        expose_unit_top(b, r, limit, Some(&lo[..d + limit]), work, &ex_dirty);
    } else {
        expose_unit_compact(b, r, limit, Some(&lo[..d + limit]), work, dirty);
    }

    // Pre-record mul_r once (replayed fwd & inv in k-loop!)
    b.begin();
    if use_top {
        times_unit_top(b, lo, r, limit, flag, &ex_dirty);
    } else {
        times_unit_compact(b, lo, r, limit, flag, dirty);
    }
    let mul_r = b.end();

    // 5. k-loop: enter at k_true, erase top, verify high==0, step lo += done * C * R^{-1} mod 2^m
    for k in (0..1usize << t).rev() {
        b.x(done);
        for (i, &q) in top.iter().enumerate() {
            if k >> i & 1 == 0 { b.x(q); }
        }
        mcx_dirty(b, &[top, &[done]].concat(), flag, dirty);
        for (i, &q) in top.iter().enumerate() {
            if k >> i & 1 == 0 { b.x(q); }
        }
        b.x(done);
        for (i, &q) in top.iter().enumerate() {
            if k >> i & 1 != 0 { b.cx(flag, q); }
        }
        b.cx(flag, done);
        for &q in high { b.x(q); }
        mcx_dirty(b, &[high, &[done]].concat(), flag, dirty);
        for &q in high { b.x(q); }
        if k != 0 {
            // lo <- ((lo * R_true + done * C) * R_true^{-1}) mod 2^m
            b.play(&mul_r, false);
            let d_ext = [dirty, &z[m..]].concat();
            crate::point_add::lehmer_inv::add_const_u64(b, lo, C, Some(done), false, &d_ext);
            b.play(&mul_r, true);
        }
    }
    b.x(done);

    // 6. Final multiply lo <- lo * R_true mod 2^m and undo v2(r) bijection
    b.play(&mul_r, false);
    b.begin();
    if use_top {
        expose_unit_top(b, r, limit, None, work, &ex_dirty);
    } else {
        expose_unit_compact(b, r, limit, None, work, dirty);
    }
    let norm_r = b.end();
    b.play(&norm_r, true);
}

pub(super) fn seed(b: &mut B, z: &[Q], r: &[Q], d: usize, work: &[Q], dirty: &[Q]) {
    if r.len() + d > z.len() {
        if d < 100 && crate::point_add::lehmer_pl::deep_staged() {
            let t = r.len() + d - z.len();
            let limit = valuation_bits(d);
            let m = d + limit + FOLD_GUARD + t;
            if m - 1 + limit <= r.len() {
                return folded_seed(b, z, r, d, work, dirty);
            }
        }
        return folded_seed_wide(b, z, r, d, work, dirty);
    }
    if left_staged() {
        assert_eq!(r.len() + d, z.len());
    }
    if narrow_staged() {
        return packed_seed(b, z, r, d, work, dirty);
    }
    // D*r fits in the accumulator as an integer. Align D at the first
    // set bit k of r. At step i the bit i+k of z is still D[i]. Remove
    // it and add r<<i under that control; the same bit clears the control.
    // Zero r leaves D undisturbed, just as in the short sweep.
    use crate::point_add::{arith::ttk_carry, lehmer_inv::v2_probe_pool};
    let (g, c) = (work[0], work[1]);
    assert_eq!(r.len() + d, 256);
    if d > 22 {
        return triangular_seed(b, z, r, d, g, c, dirty);
    }
    let amt = &z[248..];
    b.begin();
    v2_probe_pool(b, r, amt, r.len(), None, c, &[], dirty);
    super::zero(b, r, g, dirty);
    for (i, &q) in amt.iter().enumerate() {
        if (r.len() >> i) & 1 != 0 {
            b.cx(g, q);
        }
    }
    let count = b.end();
    b.play(&count, false);
    barrel_rot(b, &z[..248], amt, false);
    b.play(&count, true);
    // Only a placement crossing bit 248 wraps. Move its prefix
    // out of the low byte before the triangular multiplication.
    let limit = 249 - d;
    super::zero(b, &r[..limit], g, dirty);
    super::zero(b, r, g, dirty);
    cswap_regs(b, g, &z[..8], amt);
    super::zero(b, r, g, dirty);
    super::zero(b, &r[..limit], g, dirty);

    let rev: Vec<_> = r.iter().copied().rev().collect();
    for i in (0..d).rev() {
        let (a, tail) = z[i..].split_at(r.len());
        let az: Vec<_> = a.iter().copied().rev().collect();
        let read = |b: &mut B| {
            copy(b, a, r);
            ge_probe_pool(b, &rev, &az, g, None, c, &[], dirty);
            b.x(g);
            copy(b, a, r);
        };
        read(b);
        // (r XOR (r-1)) XOR ((r XOR (r-1)) >> 1) isolates bit k.
        copy(b, r, a);
        copy(b, &r[1..], a);
        b.begin();
        inc_mixed(b, g, r, &[c], dirty);
        let inc = b.end();
        b.play(&inc, true);
        copy(b, r, a);
        copy(b, &r[1..], a);
        b.play(&inc, false);
        ttk_add(b, r, a, Some(g), Some((c, dirty[0])));
        inc_mixed(b, c, tail, &[], dirty);
        for &q in a {
            b.x(q);
        }
        ttk_carry(b, r, a, g, c, dirty[0]);
        for &q in a {
            b.x(q);
        }
        read(b);
    }
}

fn negate(b: &mut B, z: &[Q], sign: Q, w: &[Q], dirty: &[Q]) {
    let (nz, work) = w.split_at(1);
    nz_probe_pool(b, z, nz[0], Some(sign), work, dirty);
    let src: Vec<_> = (0..252)
        .map(|i| {
            super::FoldBit(
                (i < 60 && (C - 1) >> (i + 4) & 1 != 0).then_some(nz[0]),
                None,
            )
        })
        .collect();
    super::narrow_sum(b, &z[4..], &src, work, dirty);
    for &q in z {
        b.cx(nz[0], q);
    }
    nz_probe_pool(b, z, nz[0], Some(sign), work, dirty);
}

// x = (-1)^sign r/u. In the consuming direction multiply by r
// first, then divide both registers by u with a shared reciprocal.
// The quotient of the first lift is redundant. Measure it while the
// seed is live and cancel its phase when that lift is reconstructed.
// The diagonal instead divides y before the product so that it
// reconstructs exactly the measured low bits of the original operand.
pub(in crate::point_add) fn product(
    b: &mut B,
    x: &[Q],
    y: &[Q],
    pool: &[Q],
    repair: Option<&[crate::circuit::BitId]>,
) -> Vec<crate::circuit::BitId> {
    // One extra bit each for the denominator and the sign, in
    // addition to the two row controls. The numerator has n bits.
    let measured = pool.len() - 4;
    // Leave two private carries for the streamed diagonal down to
    // Q730. This raises the repair walk width by two (at most 45).
    let stream = narrow_staged() && repair.is_some() && measured >= 214;
    let n = measured - if stream { 2 } else { 0 };
    let d = 256 - n;
    if d >= 39 || (narrow_staged() && d >= 23) {
        return split_product(b, x, y, pool, n, repair);
    }
    let (u, w) = pool.split_at(d + 1);
    let (sign, w2) = (w[0], &w[1..]);
    let (r, top) = x.split_at(n);
    // The cleared top of x supplies accumulator digits only. Keep the
    // measured carry bank in the private pool throughout the diagonal.
    let free = if narrow_staged() { [top, w2].concat() } else { [w2, top].concat() };
    let (low, work) = free.split_at(n);
    debug_assert!(!narrow_staged() || work.iter().all(|q| w2.contains(q)));
    let z = [low, &y[n..]].concat();
    let (inv, ws) = w.split_at(u.len());
    let (q, tmp) = ws.split_at(u.len());
    let pack_sign = |b: &mut B| {
        b.cx(x[255], sign);
        negate(b, x, sign, w2, y);
        negate(b, y, sign, if narrow_staged() { w2 } else { &free }, &[r, u].concat());
    };
    if let Some(m) = repair {
        b.begin();
        let prev = b.stage_words;
        b.stage_words = true;
        denominator(b, x, u, w, y);
        b.begin();
        reciprocal(b, u, inv, ws, x);
        let inverse = b.end_fresh_word(inv);
        b.play(&inverse, false);
        b.begin();
        lift(b, x, u, q, tmp, y);
        let unscale = b.end();
        b.play(&unscale, true);
        b.begin();
        lift_quotient(b, x, u, q, inv, tmp, y);
        let evict = b.end_fresh_word(q);
        b.play(&evict, true);
        lift_quotient(b, y, u, q, inv, tmp, x);
        lift(b, y, u, q, tmp, x);
        b.play(&inverse, true);
        pack_sign(b);
        super::product(b, &z, r, &y[..n], work, None);
        b.stage_words = prev;
        let pair = b.play_staged_pair(false);
        super::product_phase_bits(b, r, &z, n, measured, m, work);
        b.undo_staged_pair(pair);
        vec![]
    } else {
        b.begin();
        let prev = b.stage_words;
        if u.len() > 23 {
            b.stage_words = true;
        }
        denominator(b, x, u, w, y);
        b.stage_words = prev;
        let (denom, pair) = if u.len() > 23 {
            (vec![], Some(b.play_product_pair(false, y)))
        } else {
            let denom = b.end();
            b.play(&denom, false);
            (denom, None)
        };
        b.begin();
        lift(b, x, u, q, tmp, y);
        let unscale = b.end();
        b.play(&unscale, true);
        let masks = b.fresh_bits(q.len());
        for (&wire, &bit) in q.iter().zip(&masks) {
            b.hmr_to(wire, bit);
        }
        b.cx(x[255], sign);
        negate(b, x, sign, w2, y);
        let m = b.fresh_bits(256);
        super::product(b, &z, r, &y[..n], work, Some(&m[..n]));
        for (&a, &t) in low.iter().zip(y) {
            b.swap(a, t);
        }
        let flag = work[0];
        b.begin();
        nz_probe_pool(b, r, flag, None, &low[d..], y);
        b.x(flag);
        let is_zero = b.end();
        b.play(&is_zero, false);
        cswap_regs(b, flag, &low[..d], &y[n..]);
        b.play(&is_zero, true);
        for (&q, &bit) in low[..d].iter().zip(&m[n..]) {
            b.hmr_to(q, bit);
        }
        b.begin();
        pack_sign(b);
        let restore = b.end();
        b.play(&restore, true);
        b.begin();
        if u.len() > 23 {
            b.stage_words = true;
        }
        reciprocal(b, u, inv, ws, x);
        b.stage_words = prev;
        let (inverse, ipair) = if u.len() > 23 {
            (vec![], Some(b.play_product_pair(false, &[x, y].concat())))
        } else {
            let inverse = b.end();
            b.play(&inverse, false);
            (inverse, None)
        };
        lift_quotient(b, x, u, q, inv, tmp, y);
        for (&wire, &bit) in q.iter().zip(&masks) {
            b.z_if(wire, bit);
        }
        b.play(&unscale, false);
        lift_quotient(b, y, u, q, inv, tmp, x);
        lift(b, y, u, q, tmp, x);
        if let Some(p) = ipair {
            b.undo_staged_pair(p);
        } else {
            b.play(&inverse, true);
        }
        if let Some(p) = pair {
            b.undo_staged_pair(p);
        } else {
            b.play(&denom, true);
        }
        m
    }
}

use crate::circuit::BitId;
use crate::point_add::builder::G;

// A trace occupies the output and its entire private bank. Release
// the bank as soon as the result is ready. After the last reader,
// release the result too. Replaying the trace once on the original
// inputs then cancels every mask before the ordinary adjoint.
fn release(b: &mut B, wires: &[Q], masks: &mut Vec<(Q, BitId)>) {
    for (&q, m) in wires.iter().zip(b.fresh_bits(wires.len())) {
        b.hmr_to(q, m);
        masks.push((q, m));
    }
}

fn close_trace(b: &mut B, trace: &[G], masks: Vec<(Q, BitId)>) {
    b.play(trace, false);
    for (q, m) in masks {
        b.z_if(q, m);
    }
    b.play(trace, true);
}

fn split_product(
    b: &mut B, x: &[Q], y: &[Q], pool: &[Q], n: usize, repair: Option<&[BitId]>,
) -> Vec<BitId> {
    let measured = pool.len() - 4;
    let d = 256 - n;
    let h = d + 1;
    let (u, w) = pool.split_at(h);
    let (sign, w2) = (w[0], &w[1..]);
    let (r, top) = x.split_at(257 - h);
    // The cleared top of x supplies accumulator digits only. Keep the
    // measured carry bank in the private pool throughout the diagonal.
    let free = if narrow_staged() { [top, w2].concat() } else { [w2, top].concat() };
    let (low, work) = free.split_at(n);
    debug_assert!(!narrow_staged() || work.iter().all(|q| w2.contains(q)));
    let z = [low, &y[n..]].concat();
    let (inv, ws) = w.split_at(u.len());
    let (q, tmp) = ws.split_at(u.len());
    let pack_sign = |b: &mut B| {
        b.cx(x[255], sign);
        negate(b, x, sign, w2, y);
        negate(b, y, sign, if narrow_staged() { w2 } else { &free }, &[r, u].concat());
    };
    b.begin();
    stack::walk(b, x, None, u, w, y, true);
    let denom = b.end();
    let mut dm = vec![];
    b.play(&denom, false);
    release(b, w, &mut dm);

    b.begin();
    let (rem, bank) = ws.split_at(u.len());
    stack::walk(b, rem, Some(u), inv, bank, x, true);
    let inverse = b.end();
    let mut im = vec![];
    let open = |b: &mut B, im: &mut Vec<_>| {
        b.play(&inverse, false);
        release(b, ws, im);
    };
    b.begin();
    lift(b, x, u, q, tmp, y);
    let unscale = b.end();
    let mut result = vec![];
    if let Some(m) = repair {
        open(b, &mut im);
        b.begin();
        let prev = b.stage_words;
        b.stage_words = true;
        b.play(&unscale, true);
        b.begin();
        lift_quotient(b, x, u, q, inv, tmp, y);
        let evict = b.end_fresh_word(q);
        b.play(&evict, true);
        lift_quotient(b, y, u, q, inv, tmp, x);
        lift(b, y, u, q, tmp, x);
        let scaled = b.play_staged_pair(false);
        release(b, inv, &mut im);
        b.begin();
        pack_sign(b);
        super::product(b, &z, r, &y[..n], work, None);
        b.stage_words = prev;
        let pair = b.play_staged_pair(false);
        super::product_phase_bits(b, r, &z, n, measured, m, work);
        b.undo_staged_pair(pair);
        open(b, &mut im);
        b.undo_staged_pair(scaled);
    } else {
        b.play(&unscale, true);
        let masks = b.fresh_bits(q.len());
        for (&wire, &bit) in q.iter().zip(&masks) {
            b.hmr_to(wire, bit);
        }
        b.cx(x[255], sign);
        negate(b, x, sign, w2, y);
        result = b.fresh_bits(256);
        super::product(b, &z, r, &y[..n], work, Some(&result[..n]));
        for (&a, &t) in low.iter().zip(y) {
            b.swap(a, t);
        }
        let flag = work[0];
        b.begin();
        nz_probe_pool(b, r, flag, None, &low[d..], y);
        b.x(flag);
        let is_zero = b.end();
        b.play(&is_zero, false);
        cswap_regs(b, flag, &low[..d], &y[n..]);
        b.play(&is_zero, true);
        for (&q, &bit) in low[..d].iter().zip(&result[n..]) {
            b.hmr_to(q, bit);
        }
        b.begin();
        pack_sign(b);
        let restore = b.end();
        b.play(&restore, true);
        open(b, &mut im);
        lift_quotient(b, x, u, q, inv, tmp, y);
        for (&wire, &bit) in q.iter().zip(&masks) {
            b.z_if(wire, bit);
        }
        b.play(&unscale, false);
        lift_quotient(b, y, u, q, inv, tmp, x);
        lift(b, y, u, q, tmp, x);
    }
    release(b, inv, &mut im);
    close_trace(b, &inverse, im);
    release(b, u, &mut dm);
    close_trace(b, &denom, dm);
    result
}

// The low bit of an odd divisor is implicit. Subtracting it
// borrows exactly when word[0] was zero. Use the complemented
// low bit as the incoming borrow, then finish that bit separately.
fn odd_trial(b: &mut B, word: &[Q], v: &[Q], bit: Q, pad: &[Q]) {
    b.x(word[0]);
    crate::point_add::lehmer_inv::ratio_trial(b, &word[1..], &v[1..], bit, None, word[0], pad);
    b.x(word[0]);
    b.cx(bit, word[0]);
}

// Compute z*(-1/p) modulo the odd part. For odd v each doubling
// is a permutation. Its reduction digit equals the resulting parity.
fn stream_quotient(b: &mut B, z: &[Q], v: &[Q], q: &[Q], inv: &[Q], w: &[Q], dirty: &[Q]) {
    if w.is_empty() {
        // Buebe-Bit: v is odd (v[0] == 1 identically on valid shots), so X(v[0]) yields a clean |0> hi wire!
        let hi = v[0];
        let vh = &v[1..];
        b.x(hi);
        let word = [q, &[hi]].concat();
        for &digit in z.iter().rev() {
            // 1) q <- 2*q mod v_odd (v_odd = 2*vh + 1):
            for i in (1..word.len()).rev() {
                b.swap(word[i], word[i - 1]);
            }
            // word = 2*q (word[0] == 0). Subtract 2*vh + 1:
            //   word[0] = 1, word[1..] += ~vh + 2^(h-1) (mod 2^h)
            b.x(word[0]);
            for &vi in vh { b.x(vi); }
            crate::point_add::lehmer_pl::add_zero_c0(b, &word[1..], vh, false, dirty);
            b.x(hi);
            // Restore if hi == 1: q[0] ^= hi (1->0, carry 1 into q[1..]), q[1..] += vh + 1 == q[1..] - (~vh) mod 2^(h-1)
            b.cx(hi, q[0]);
            b.begin(); ttk_add(b, vh, &q[1..], Some(hi), None); let r_sub = b.end(); b.play(&r_sub, true);
            for &vi in vh { b.x(vi); }
            // Uncompute hi: hi == !q[0] identically (odd v -> 2q-v odd, 2q even)
            b.x(q[0]);
            b.cx(q[0], hi);
            b.x(q[0]);

            // 2) q <- (q + digit * inv) mod v_odd:
            crate::point_add::lehmer_inv::cadd_zero_c0(b, digit, &word, inv, dirty);
            // Subtract digit * (2*vh + 1) = digit * 1 + digit * 2 * vh:
            for &wi in &word { b.cx(digit, wi); }
            inc_mixed(b, digit, &word, &[], dirty);
            for &wi in &word { b.cx(digit, wi); }
            crate::point_add::lehmer_inv::csub_zero_c0(b, digit, &word[1..], vh, dirty);
            // Restore q += hi * (2*vh + 1) mod 2^h:
            ttk_add(b, vh, &q[1..], Some(hi), None);
            inc_mixed(b, hi, q, &[], dirty);
            // Uncompute hi (exact even for v == 1!):
            b.cx(digit, hi);
            for &bit in q { b.x(bit); }
            crate::point_add::arith::ttk_carry(b, inv, q, digit, hi, dirty[0]);
            for &bit in q { b.x(bit); }
        }
        b.x(hi);
        return;
    }
    if w.len() == 1 {
        let hi = w[0];
        let word = [q, &[hi]].concat();
        for &digit in z.iter().rev() {
            for i in (1..word.len()).rev() {
                b.swap(word[i], word[i - 1]);
            }
            crate::point_add::lehmer_pl::add_zero_c0(b, &word, v, true, dirty);
            ttk_add(b, v, q, Some(hi), None);
            b.x(q[0]);
            b.cx(q[0], hi);
            b.x(q[0]);
            crate::point_add::lehmer_inv::cadd_zero_c0(b, digit, &word, inv, dirty);
            crate::point_add::lehmer_inv::csub_zero_c0(b, digit, &word, v, dirty);
            ttk_add(b, v, q, Some(hi), None);
            b.cx(digit, hi);
            for &bit in q { b.x(bit); }
            crate::point_add::arith::ttk_carry(b, inv, q, digit, hi, dirty[0]);
            for &bit in q { b.x(bit); }
        }
        return;
    }
    let (hi, bit, pad) = (w[0], w[1], &w[2..]);
    let word = [q, &[hi]].concat();
    for &digit in z.iter().rev() {
        for i in (1..word.len()).rev() {
            b.swap(word[i], word[i - 1]);
        }
        odd_trial(b, &word, v, bit, pad);
        b.cx(q[0], bit);
        cadd_fast(b, digit, &word, inv, 1, bit, bit, pad, dirty);
        odd_trial(b, &word, v, bit, pad);
        ge_probe_pool(b, q, inv, bit, Some(digit), hi, pad, dirty);
        b.cx(digit, bit);
    }
}

// Restore the 2-adic component of the lift. q agrees modulo v.
// At bit i, add v*2^i iff z/C differs there. This addition preserves
// the lower digits. Its predicate is recoverable by comparison.
fn nc90_v2_lim() -> usize {
    std::env::var("NC90_V2_LIM").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(20).clamp(1, 31)
}

fn complete_even(b: &mut B, z: &[Q], v: &[Q], q: &[Q], amt: &[Q], w: &[Q], dirty: &[Q]) {
    let pad = &w[2..];
    b.begin();
    let v2_lim = nc90_v2_lim().min((1usize << amt.len()) - 1);
    for i in 0..v2_lim {
        for j in [4, 6, 10] {
            if i + j < v2_lim {
                b.begin();
                inc_mixed(b, z[i], &z[i + j..v2_lim], pad, dirty);
                let inc = b.end();
                b.play(&inc, j != 6);
            }
        }
    }
    let divide = b.end();
    b.play(&divide, false);
    complete_low(b, Some(z), v, q, amt, w, dirty);
    b.play(&divide, true);
}

// Lift an odd residue to v*2^amt. For the reciprocal of -p
// the missing low digits are known, since -p = C mod 2^31.
fn complete_low(b: &mut B, z: Option<&[Q]>, v: &[Q], q: &[Q], amt: &[Q], w: &[Q], dirty: &[Q]) {
    use crate::point_add::lehmer_inv::ge_const_cubes_mcx;
    let (en, bit, pad) = (w[0], w[1], &w[2..]);
    let mut inv = 1u32;
    for _ in 0..5 { inv = inv.wrapping_mul(2u32.wrapping_sub((C as u32).wrapping_mul(inv))); }
    let v2_lim = nc90_v2_lim().min((1usize << amt.len()) - 1);
    for i in 0..v2_lim {
        ge_const_cubes_mcx(b, amt, i + 1, en, &[], dirty);
        if let Some(z) = z {
            b.ccx(en, z[i], bit);
        } else if inv >> i & 1 != 0 {
            b.cx(en, bit);
        }
        b.ccx(en, q[i], bit);
        let a = &q[i..];
        let d = &v[..a.len()];
        if let Some((&c, rest)) = pad.split_first() {
            cadd_fast(b, bit, a, d, 0, c, c, rest, dirty);
            ge_probe_pool(b, a, d, bit, Some(en), c, rest, dirty);
        } else {
            ttk_add(b, d, a, Some(bit), None);
            for &q in a {
                b.x(q);
            }
            crate::point_add::arith::ttk_carry(b, d, a, en, bit, dirty[0]);
            b.cx(en, bit);
            for &q in a {
                b.x(q);
            }
        }
        ge_const_cubes_mcx(b, amt, i + 1, en, &[], dirty);
    }
}

// Subtract C*q directly. A borrow means the upper word is q-1.
// The correction (high+1)*C crosses the radix exactly in that case.
fn sparse_lift(b: &mut B, z: &[Q], u: &[Q], q: &[Q], w: &[Q], dirty: &[Q]) {
    sparse_rows(b, z, u, q, w, dirty, false);
}

fn sparse_rows(b: &mut B, z: &[Q], u: &[Q], q: &[Q], w: &[Q], dirty: &[Q], paired: bool) {
    if w.len() <= 1 {
        let carry_h = std::env::var("NC90_SPARSE_CARRY").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(30);
        for j in [0, 4, 6, 10, 32] {
            let end = if carry_h > 0 { (j + q.len() + carry_h).min(z.len()) } else { z.len() };
            crate::point_add::lehmer_pl::add_zero_c0(b, &z[j..end], q, true ^ (j == 6), dirty);
        }
        let word = [z, q].concat();
        div_rem_zero_c0(b, &word, u, dirty);
        for i in 0..256 {
            b.swap(word[i], word[i + u.len()]);
        }
        return;
    }
    let (k, c, t, pad) = if w.len() >= 3 { (w[0], w[1], w[2], &w[3..]) } else { (w[0], w[0], w[1], &[][..]) };
    let ext = [z, &[k]].concat();
    let scale = |b: &mut B, dst: &[Q], plus: bool, sub: bool| {
        let carry_h = std::env::var("NC90_SPARSE_CARRY").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(30);
        for j in [0, 4, 6, 10, 32] {
            let end = if carry_h > 0 { (j + q.len() + carry_h).min(dst.len()) } else { dst.len() };
            add_unsigned(b, &dst[j..end], q, sub ^ (j == 6), c, t, pad, dirty);
        }
        if plus {
            crate::point_add::lehmer_inv::add_const_u64(b, dst, C, None, sub, &[dirty, u, q].concat());
        }
    };
    if w.len() < 3 || std::env::var("NC90_SPARSE_FAST").map(|v| v != "0").unwrap_or(true) {
        scale(b, z, false, true);
    } else {
        scale(b, &ext, false, true);
        b.begin();
        inc_mixed(b, k, q, pad, dirty);
        let inc = b.end();
        b.play(&inc, true);
        scale(b, &ext, true, false);
        scale(b, z, true, true);
    }
    let word = [z, q].concat();
    packed_rows(b, &word, u, c, t, pad, dirty, paired.then_some(false));
    for i in 0..256 {
        b.swap(word[i], word[i + u.len()]);
    }
}

// Transposition on an arbitrary unit returns -1/a. Its sign bit
// is recoverable from the high half of that residue.
fn transpose_unit(b: &mut B, v: &[Q], a: &[Q], w: &[Q], dirty: &[Q]) {
    if v.len() >= 116 && w.len() < 26 {
        stack::transpose_narrow(b, v, a, w, dirty);
        return;
    }
    stack::transpose(b, v, a, w, dirty);
    ge_probe_pool(
        b,
        &[&w[1..2], a].concat(),
        v,
        w[0],
        None,
        w[2],
        &w[3..],
        dirty,
    );
}

fn complement_unit(b: &mut B, v: &[Q], a: &[Q], w: &[Q], dirty: &[Q]) {
    for &bit in a {
        b.x(bit);
    }
    b.x(w[0]);
    inc_mixed(b, w[0], a, &w[1..], dirty);
    b.x(w[0]);
    add_unsigned(b, a, v, false, w[0], w[1], &w[2..], dirty);
}

// For odd v, represent x by the odd signed word R = 2*x - v.
// A doubling becomes 2R + v for negative R and 2R - v otherwise.
// The old sign is bit 1 of the result XOR bit 1 of v, since 2R
// is always 2 mod 4. Only the endpoints need a change of encoding.
fn double_run(b: &mut B, v: &[Q], a: &[Q], w: &[Q], dirty: &[Q], steps: usize) {
    let n = a.len();
    assert_eq!(n, v.len());
    if w.is_empty() {
        // Buebe-Bit: v is odd (v[0] == 1), X(v[0]) provides clean |0> hi wire!
        let hi = v[0];
        let vh = &v[1..];
        b.x(hi);
        let word = [a, &[hi]].concat();
        for _ in 0..steps {
            for i in (1..word.len()).rev() {
                b.swap(word[i], word[i - 1]);
            }
            b.x(word[0]);
            for &vi in vh { b.x(vi); }
            crate::point_add::lehmer_pl::add_zero_c0(b, &word[1..], vh, false, dirty);
            b.x(hi);
            b.cx(hi, a[0]);
            b.begin(); ttk_add(b, vh, &a[1..], Some(hi), None); let r_sub = b.end(); b.play(&r_sub, true);
            for &vi in vh { b.x(vi); }
            b.x(a[0]);
            b.cx(a[0], hi);
            b.x(a[0]);
        }
        b.x(hi);
        return;
    }
    if w.len() == 1 {
        if std::env::var("NC90_DOUBLE_BUEB").map(|v| v != "0").unwrap_or(true) && n >= 2 {
            // Doppel-Bueb: v is odd (v[0] == 1), so X(v[0]) supplies the clean `sign` qubit for signed
            // R = 2*x - v doubling, using word[0] as carry-in to Cuccaro on vh -> 2(n-1) T/step vs 5n!
            use crate::point_add::arith::{down_m, up_m, Dm};
            let sign = v[0];
            let vh = &v[1..];
            let mut word = [a, &w[..1]].concat();
            b.x(sign);
            word.rotate_right(1);
            b.x(word[0]);
            let u0 = up_m(b, &word[1..n], vh, word[0], true);
            b.play(&u0, false);
            b.cx(vh[n - 2], word[n]);
            let d0 = down_m(b, &word[1..n], vh, word[0], Dm::Sum, true);
            b.play(&d0, false);
            for _ in 0..steps {
                b.swap(word[n], sign);
                word.rotate_right(1);
                b.x(sign);
                for &q in &word { b.cx(sign, q); }
                let u = up_m(b, &word[1..n], vh, word[0], false);
                b.play(&u, false);
                b.cx(vh[n - 2], word[n]);
                let d = down_m(b, &word[1..n], vh, word[0], Dm::Sum, false);
                b.play(&d, false);
                b.x(word[0]);
                for &q in &word { b.cx(sign, q); }
                b.x(sign);
                b.cx(v[1], sign);
                b.cx(word[1], sign);
            }
            let ue = up_m(b, &word[1..n], vh, word[0], false);
            b.play(&ue, false);
            b.cx(vh[n - 2], word[n]);
            let de = down_m(b, &word[1..n], vh, word[0], Dm::Sum, false);
            b.play(&de, false);
            b.x(word[0]);
            word.rotate_left(1);
            for (i, &q) in a.iter().enumerate() {
                let j = word.iter().position(|&bit| bit == q).unwrap();
                if i != j {
                    b.swap(word[i], word[j]);
                    word.swap(i, j);
                }
            }
            b.x(sign);
            return;
        }
        let hi = w[0];
        let word = [a, &[hi]].concat();
        for _ in 0..steps {
            for i in (1..word.len()).rev() {
                b.swap(word[i], word[i - 1]);
            }
            crate::point_add::lehmer_pl::add_zero_c0(b, &word, v, true, dirty);
            ttk_add(b, v, a, Some(hi), None);
            b.x(a[0]);
            b.cx(a[0], hi);
            b.x(a[0]);
        }
        return;
    }
    let mut word = [a, &w[..1]].concat();
    let sign = w[1];
    let add_w = |b: &mut B, dst: &[Q], sub: bool| {
        if w.len() >= 4 {
            add_unsigned(b, dst, v, sub, w[2], w[3], &w[4..], dirty);
        } else if w.len() == 3 {
            add_unsigned(b, dst, v, sub, w[2], w[2], &[], dirty);
        } else {
            crate::point_add::lehmer_pl::add_zero_c0(b, dst, v, sub, dirty);
        }
    };
    word.rotate_right(1);
    add_w(b, &word, true);
    for _ in 0..steps {
        b.swap(word[n], sign);
        word.rotate_right(1);
        b.x(sign);
        for &q in &word { b.cx(sign, q); }
        add_w(b, &word, false);
        for &q in &word { b.cx(sign, q); }
        b.x(sign);
        b.cx(v[1], sign);
        b.cx(word[1], sign);
    }
    add_w(b, &word, false);
    word.rotate_left(1);
    for (i, &q) in a.iter().enumerate() {
        let j = word.iter().position(|&bit| bit == q).unwrap();
        if i != j {
            b.swap(word[i], word[j]);
            word.swap(i, j);
        }
    }
}

// Accumulate a scaled unit in a reduced word.
fn add_residue(b: &mut B, v: &[Q], a: &[Q], x: &[Q], w: &[Q], dirty: &[Q]) {
    if w.is_empty() {
        // Buebe-Bit: v is odd (v[0] == 1), X(v[0]) provides clean |0> hi wire!
        let hi = v[0];
        let vh = &v[1..];
        b.x(hi);
        let word = [a, &[hi]].concat();
        crate::point_add::lehmer_pl::add_zero_c0(b, &word, x, false, dirty);
        crate::point_add::lehmer_inv::add_const_u64(b, &word, 1, None, true, dirty);
        crate::point_add::lehmer_pl::add_zero_c0(b, &word[1..], vh, true, dirty);
        // hi == 1 iff a + x < v_odd (borrow); restore a += 2*vh + 1!
        ttk_add(b, vh, &a[1..], Some(hi), None);
        inc_mixed(b, hi, a, &[], dirty);
        // Uncompute hi: wrap (hi==0) <=> a_new < x <=> carry(~a_new + x)==1.
        // Dirty-control trick: carry(d) ^ carry(!d) = carry(1) with 0 clean ancillas!
        for &bit in a { b.x(bit); }
        crate::point_add::arith::ttk_carry(b, x, a, dirty[0], hi, dirty[1]);
        b.x(dirty[0]);
        crate::point_add::arith::ttk_carry(b, x, a, dirty[0], hi, dirty[1]);
        b.x(dirty[0]);
        for &bit in a { b.x(bit); }
        b.x(hi); // flips 1->0 (uncomputes hi to 0)
        b.x(hi); // restores v[0] = 1 (note: two b.x(hi) cancel -> v[0] already restored to 1!)
        return;
    }
    if w.len() == 1 {
        let hi = w[0];
        let word = [a, &[hi]].concat();
        crate::point_add::lehmer_pl::add_zero_c0(b, &word, x, false, dirty);
        crate::point_add::lehmer_pl::add_zero_c0(b, &word, v, true, dirty);
        ttk_add(b, v, a, Some(hi), None);
        b.x(hi);
        for &bit in a { b.x(bit); }
        crate::point_add::arith::ttk_carry(b, x, a, v[0], hi, dirty[0]);
        for &bit in a { b.x(bit); }
        return;
    }
    let word = [a, &w[..1]].concat();
    add_unsigned(b, &word, x, false, w[1], w[1], &w[2..], dirty);
    odd_trial(b, &word, v, w[1], &w[2..]);
    ge_probe_pool(b, a, x, w[1], None, w[0], &w[2..], dirty);
    b.x(w[1]);
}

// a <- p*x mod v, using the signed binary expansion of p.
fn times_prime(b: &mut B, v: &[Q], a: &[Q], x: &[Q], w: &[Q], dirty: &[Q]) {
    copy(b, x, a);
    let mut last = 256;
    for j in [32, 10, 6, 4, 0] {
        double_run(b, v, a, w, dirty, last-j);
        last = j;
        b.begin();
        add_residue(b, v, a, x, w, dirty);
        let add = b.end();
        b.play(&add, j != 6);
    }
}

// A modular rotation needs only the guarded low correction.
fn scale_field(b: &mut B, y: &[Q], count: usize, w: &[Q], dirty: &[Q]) {
    let mut z = y.to_vec();
    if std::env::var("NC90_SCALE_WIN").map(|v| v != "0").unwrap_or(true) && w.len() >= 14 {
        let (t, pad) = w.split_at(10);
        let mut rem = count;
        while rem > 0 {
            let k = rem.min(4);
            rem -= k;
            z.rotate_right(k);
            // t = 61 * z[0..k] = (z[0..k] << 6) - (z[0..k] << 2) + z[0..k]
            for i in 0..k {
                b.cx(z[i], t[i]);
                b.cx(z[i], t[6 + i]);
            }
            add_unsigned(b, &t[2..10], &z[..k], true, pad[0], pad[1], &pad[2..], dirty);
            let mut src = vec![super::FoldBit(None, None); 64];
            for i in 0..10 { src[i] = super::FoldBit(Some(t[i]), None); }
            for i in 0..k  { src[28 + i] = super::FoldBit(Some(z[i]), None); }
            super::narrow_sum(b, &z[4..68], &src, pad, dirty);
            add_unsigned(b, &t[2..10], &z[..k], false, pad[0], pad[1], &pad[2..], dirty);
            for i in 0..k {
                b.cx(z[i], t[i]);
                b.cx(z[i], t[6 + i]);
            }
        }
    } else {
        for _ in 0..count {
            z.rotate_right(1);
            super::narrow_constant(b, &z[4..80], N::from((C - 1) >> 4), Some(z[0]), w, dirty);
        }
    }
    for part in [y, &y[..count], &y[count..]] {
        for i in 0..part.len() / 2 {
            b.swap(part[i], part[part.len() - 1 - i]);
        }
    }
}

// At the checkpoint p = u*r_previous + r*previous. Write v for
// the odd part of u. Both r and previous are units modulo v.
// Seed the stream with 1/r (or 1/previous on the repair pass).
// Then floor((z+p*q)/v) transfers the other residue into q:
//   q = 1/r - z/p,  p*q+z = previous (mod v).
// With previous included in z the quotient is exactly the desired
// division. This shares the live residue with the lift accumulator.
fn transfer_ext(h: usize) -> usize {
    if h >= 116 { (256usize.saturating_sub(2 * h + 8)).clamp(8, 16) } else if h >= 115 { 18 } else if h >= 114 { 20 } else if h >= 112 { 22 } else if h >= 109 { 23 } else { 21 }
}

fn transfer_product(
    b: &mut B,
    x: &[Q],
    y: &[Q],
    pool: &[Q],
    repair: Option<&[BitId]>,
) -> Vec<BitId> {
    let n = pool.len() - 3;
    let h = crate::point_add::lehmer_pl::ratio_boundary(pool.len() + 512);
    let n_r = 256 - h;
    let folded_h = n_r > n;
    let (r, prev) = x.split_at(n_r);
    let previous: Vec<_> = prev.iter().rev().copied().collect();
    let sign = pool[0];
    let (v, bank) = pool[1..].split_at(h);
    let free = [&previous[..], bank].concat();
    let (low, work) = free.split_at(n);
    let z = [low, &y[n..]].concat();
    let inv = &previous[..];
    let narrow_bank = h >= 116 && bank.len() < 26;
    let (amt, tmp) = bank.split_at(if narrow_bank { 4 } else { 5 });
    let def_ws = if narrow_bank && folded_h { 0usize } else { 1usize };
    let narrow_ws = std::env::var("NC90_NARROW_WS").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(def_ws).clamp(0, 5);
    let ext_len = if narrow_bank { tmp.len() - narrow_ws } else { transfer_ext(h) };
    let (ext, ws) = tmp.split_at(ext_len);
    let v2_lim = nc90_v2_lim().min((1usize << amt.len()) - 1);
    let packed = [r, ext].concat();
    let rem = &packed[..h];
    let spare = [inv, ws].concat();
    let all = tmp;

    // At the smallest banks restore u while forming -1/p.
    // At h=113 erase the centering sign inside transpose_unit so
    // all five workspace bits are available to both normalizations.
    let full = h >= 109;
    let compact = h >= 113;
    // When ws.is_empty() (Null-Werk), use &ext[1..] (clean at EVERY norm site, including inside reciprocal after lend!)
    let norm_scratch: Vec<Q> = if ws.is_empty() { ext[1..].to_vec() } else { ws[usize::from(full && !compact)..].to_vec() };
    let tp0 = b.tof;
    b.begin();
    crate::point_add::lehmer_inv::v2_probe_pool(b, v, amt, v2_lim, None, norm_scratch[0], &norm_scratch[1..], r);
    barrel_rot(b, v, amt, true);
    let norm = b.end();
    b.play(&norm, false);
    b.begin();
    if ws.len() <= 1 {
        div_rem_zero_c0(b, &[&previous, ext].concat(), v, y);
    } else {
        divide_packed(b, &[&previous, ext].concat(), v, ws[0], ws[1], &ws[2..], y);
    }
    let split = b.end();
    b.play(&split, false);
    let mut high_masks = vec![];
    release(b, ext, &mut high_masks);
    b.begin();
    if ws.len() <= 1 {
        div_rem_zero_c0(b, &packed, v, y);
    } else {
        packed_rows(b, &packed, v, ws[0], ws[1], &ws[2..], y, Some(false));
    }
    let pack = b.end();
    let saved_sw_rec = b.stage_words;
    b.stage_words = true;
    b.begin();
    // Let l be min(clz_h(v), ext.len()-1). Every live residue here
    // is < v, so its top l wires are zero. Since r < 2^n, the packed
    // quotient r/v uses at most n-h+l+1 bits (or all extension bits
    // when l saturates). In [ext[1..], reversed residue] there are
    // therefore ext.len()-1 consecutive zeros starting at l.
    // Rotate them into a fixed bank, lending even the count wires.
    // Reserve the reciprocal sign unless it is erased immediately.
    let loan = ext.len() - 1;
    let leading: Vec<_> = v.iter().rev().take(loan).copied().collect();
    let slots: Vec<_> = ext[1..].iter().chain(rem.iter().rev().take(loan)).copied().collect();
    b.begin();
    if compact && ws.is_empty() {
        // Null-Werk 0-ancilla step-by-step rotation: rot_1 = rev(slots[1..]) o rev(slots[0..]),
        // each reversal is an involution P^2=I executed via dirty-bit toggle (d = y[0], dirty = y[1..])!
        let d_bit = y[0];
        let d_rest = &y[1..];
        let rev_cond = |b: &mut B, sl: &[Q], cond: &[G]| {
            for j in 0..sl.len() / 2 { b.cswap(d_bit, sl[j], sl[sl.len() - 1 - j]); }
            b.play(cond, false);
            for j in 0..sl.len() / 2 { b.cswap(d_bit, sl[j], sl[sl.len() - 1 - j]); }
            b.play(cond, true);
        };
        for i in 1..=loan {
            b.begin();
            for &q in &leading[..i] { b.x(q); }
            mcx_dirty(b, &leading[..i], d_bit, d_rest);
            for &q in &leading[..i] { b.x(q); }
            let cond = b.end();
            // Rotate left by 1 (moving slots[j] -> slots[j-1]): rev(slots[1..]) then rev(slots[0..])!
            // Check: [a0, a1, a2, a3] -> rev(1..): [a0, a3, a2, a1] -> rev(0..): [a1, a2, a3, a0]!
            // Matches `for j in 1..slots.len() { cswap(w, slots[j-1], slots[j]); }`!
            rev_cond(b, &slots[1..], &cond);
            rev_cond(b, &slots, &cond);
        }
    } else if compact && ws.len() == 1 {
        // Exact 1-wire step-by-step rotation for arbitrary loan using only ws[0]!
        for i in 1..=loan {
            b.begin();
            for &q in &leading[..i] { b.x(q); }
            mcx_dirty(b, &leading[..i], ws[0], y);
            for &q in &leading[..i] { b.x(q); }
            let flag = b.end();
            b.play(&flag, false);
            for j in 1..slots.len() {
                b.cswap(ws[0], slots[j - 1], slots[j]);
            }
            b.play(&flag, true);
        }
    } else if compact && ws.len() == 2 && loan > 3 {
        // Exact multi-step rotation for arbitrary loan using only 2 clz wires (ws[..2])!
        let mut off = 0usize;
        while off < loan {
            let chunk = (loan - off).min(3);
            b.begin();
            for &q in &leading[..off + chunk] { b.x(q); }
            for i in 1..=chunk {
                let top = (i.trailing_zeros() as usize).min(1);
                for j in 0..top { b.cx(ws[top], ws[j]); }
                mcx_dirty(b, &leading[..off + i], ws[top], y);
                for j in 0..top { b.cx(ws[top], ws[j]); }
            }
            for &q in &leading[..off + chunk] { b.x(q); }
            let cnt = b.end();
            b.play(&cnt, false);
            barrel_rot(b, &slots, &ws[..2], true);
            b.play(&cnt, true);
            off += chunk;
        }
    } else if compact && ws.len() == 3 && loan > 7 {
        // Exact 2-step rotation for loan <= 14 using only 3 clz wires (ws[..3])!
        // Step 1: rotate by min(clz(v), 7)
        let c1_len = 7usize;
        b.begin();
        stack::zero_count(b, &leading[..c1_len], &ws[..3], y);
        let cnt1 = b.end();
        b.play(&cnt1, false);
        barrel_rot(b, &slots, &ws[..3], true);
        b.play(&cnt1, true);
        // Step 2: gated on leading[..7] == 0, rotate by min(clz(v) - 7, loan - 7)
        let rem_len = loan - c1_len;
        assert!(rem_len <= 7, "2-step lend supports loan <= 14, got {loan}");
        b.begin();
        for &q in &leading[..loan] { b.x(q); }
        for i in 1..=rem_len {
            let top = (i.trailing_zeros() as usize).min(2);
            for j in 0..top { b.cx(ws[top], ws[j]); }
            mcx_dirty(b, &leading[..c1_len + i], ws[top], y);
            for j in 0..top { b.cx(ws[top], ws[j]); }
        }
        for &q in &leading[..loan] { b.x(q); }
        let cnt2 = b.end();
        b.play(&cnt2, false);
        barrel_rot(b, &slots, &ws[..3], true);
        b.play(&cnt2, true);
    } else {
        b.begin();
        let clz = if compact { &ws[..ws.len().min(5)] } else { &ws[1..6] };
        if compact { stack::zero_count(b, &leading, clz, y); }
        else { crate::point_add::lehmer_inv::v2_probe_pool(b, &leading, clz, loan, None, ws[6], &ws[7..], y); }
        let count = b.end();
        b.play(&count, false);
        barrel_rot(b, &slots, clz, true);
        b.play(&count, true);
    }
    let lend = b.end();
    b.play(&lend, false);
    if full {
        // The count is zero after denormalization, lending five
        // more bits to the taper and the quotient tape. The inverse
        // lift then strips the known low component of -1/p mod u.
        let tape = [ws, &ext[1..], amt].concat();
        if compact && std::env::var("NC90_MOD_FAST").map(|v| v != "0").unwrap_or(true) {
            let mpool = if ws.len() > 1 { [&ws[1..], &ext[1..]].concat() } else { ext[1..].to_vec() };
            stack::modulus_from_odd(b, v, amt, inv, &mpool, y, v2_lim);
            b.play(&norm, true);
            transpose_unit(b, v, inv, &tape, y);
        } else {
            b.play(&norm, true);
            if compact {
                stack::modulus(b, v, inv, &tape[1..], y);
                transpose_unit(b, v, inv, &tape, y);
            } else {
                stack::reciprocal_tape(b, v, inv, &tape, y);
            }
        }
        b.play(&norm, false);
        b.begin();
        complete_low(b, None, v, inv, amt, &if ws.len() > 1 { [&ws[1..], &ext[1..]].concat() } else { ext[1..].to_vec() }, y);
        let lift = b.end();
        b.play(&lift, true);
    } else {
        stack::reciprocal_tape(b, v, inv, &[ws, &ext[1..]].concat(), y);
    }
    b.play(&lend, true);
    let reciprocal = b.end();
    b.stage_words = saved_sw_rec;
    let mut result = vec![];
    let mut rem_masks = vec![];
    b.begin();
    // The offset is shorter than 2^h. Charge any crossing of
    // the field boundary in the sizing audit.
    if ws.len() <= 1 {
        crate::point_add::lehmer_pl::add_zero_c0(b, y, rem, false, &[v, &previous].concat());
    } else {
        add_unsigned(
            b,
            y,
            rem,
            false,
            ws[0],
            ws[1],
            &ws[2..],
            &[v, &previous].concat(),
        );
    }
    let offset = b.end();
    let mut prev_masks = vec![];
    if repair.is_none() {
        if folded_h {
            // Frei-Kofaktor: release previous (v_prev mod v_odd) so low=[previous, bank] is 100% |0> for folded_seed_wide!
            release(b, &previous, &mut prev_masks);
        }
        b.play(&norm, true);
        result = b.fresh_bits(n);
        super::product(b, &z, r, &y[..n], work, Some(&result));
        for (&a, &t) in low.iter().zip(y) {
            b.swap(a, t);
        }
        b.begin();
        scale_field(b, y, n, &free, r);
        let weight = b.end();
        b.play(&weight, true); // undo the Horner weighting
        b.play(&norm, false);
        b.play(&pack, false);
    } else {
        b.play(&pack, false);
        b.play(&offset, false);
        release(b, rem, &mut rem_masks);
        for (&a, &d) in rem.iter().zip(&previous) {
            b.swap(a, d);
        }
    }
    let t_before_tr1 = b.tof;
    transpose_unit(b, v, rem, &spare, y);
    complement_unit(b, v, rem, &spare, y);
    if repair.is_none() && folded_h {
        // Reconstruct previous = p * r^{-1} mod v_odd (= v_prev mod v_odd!), repair prev_masks phase,
        // add previous into y (matching stock packed_seed's +previous), and uncompute previous -> |0>!
        b.begin();
        times_prime(b, v, &previous, rem, ws, y);
        let tp_prev = b.end();
        b.play(&tp_prev, false);
        for (q, bit) in prev_masks {
            b.z_if(q, bit);
        }
        crate::point_add::lehmer_pl::add_zero_c0(b, y, &previous, false, &[v, rem].concat());
        b.play(&tp_prev, true);
    }
    let t_after_tr1 = b.tof;
    let mut rec_pair = if repair.is_none() {
        b.begin();
        b.play(&reciprocal, false);
        Some(b.play_product_pair(false, y))
    } else {
        b.play(&reciprocal, false);
        None
    };
    let t_after_rec1 = b.tof;
    let saved_sw_xf = b.stage_words;
    b.stage_words = true;
    b.begin();
    if ws.is_empty() {
        // Streifen-Transfer (Null-Werk ws=0): cancel 256 doublings and stream all 256 bits of y directly!
        // Eliminates reduce/align/top completely (0 ws wires, 0 red_clz failures)!
        let loan = [inv, &packed[h..]].concat();
        b.begin();
        double_run(b, v, rem, &[], &loan, 256);
        let doubles = b.end();
        b.play(&doubles, true);
        let sq_dirty_hi = [&packed[h..], &y[..128]].concat();
        let sq_dirty_lo = [&packed[h..], &y[128..]].concat();
        stream_quotient(b, &y[128..], v, rem, inv, &[], &sq_dirty_hi);
        stream_quotient(b, &y[..128], v, rem, inv, &[], &sq_dirty_lo);
        sparse_rows(b, y, v, rem, &[], &loan, repair.is_some());
    } else {
    let w = &ws[usize::from(!compact)..];
    let (&top, rest) = w.split_last().unwrap();
    let space = [amt, rest].concat();
    let red_clz_def = if space.len() < 7 { 15usize } else { 31usize };
    let max_cnt_bits = if rest.is_empty() { space.len().max(3) } else { space.len().saturating_sub(if space.len() <= 5 { 1 } else { 2 }).max(3) };
    let red_clz = std::env::var("NC90_RED_CLZ").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(red_clz_def).clamp(7, (1usize << max_cnt_bits).saturating_sub(1).min(h - 1));
    let cnt_bits = red_clz.ilog2() as usize + 1;
    let (count, pad) = space.split_at(cnt_bits);
    let loan = [inv, &packed[h..]].concat();
    b.begin();
    if rest.is_empty() {
        stack::zero_count(b, &v[..v2_lim], amt, &loan);
    } else {
        crate::point_add::lehmer_inv::v2_probe_pool(b, v, amt, v2_lim, None, rest[0], &rest[1..], &loan);
    }
    barrel_rot(b, v, amt, true);
    let normalize = b.end();
    b.begin();
    b.play(&normalize, true);
    b.begin();
    let high: Vec<_> = v.iter().rev().copied().collect();
    if pad.is_empty() {
        stack::zero_count(b, &high[..red_clz], count, &loan);
    } else {
        crate::point_add::lehmer_inv::v2_probe_pool(b, &high, count, red_clz, None, pad[0], &pad[1..], &loan);
    }
    barrel_rot(b, v, count, false);
    let align = b.end();
    b.play(&align, false);
    let y_top = [y, &[top]].concat();
    if pad.len() >= 2 {
        packed_rows(b, &y_top, v, pad[0], pad[1], &pad[2..], &loan, Some(false));
    } else if pad.len() == 1 {
        crate::point_add::lehmer_inv::div_rem_inplace_gated(b, &y_top, v, y_top.len() - v.len(), None, pad[0], pad[0], &[], &loan);
    } else {
        div_rem_zero_c0(b, &y_top, v, &loan);
    }
    b.play(&align, true);
    b.play(&normalize, false);
    let reduce = b.end();
    b.begin();
    double_run(b, v, rem, if rest.len() < 2 { w } else { rest }, &loan, h);
    let doubles = b.end();
    b.play(&doubles, true);
    b.play(&reduce, false);
    let sq_dirty = if rest.is_empty() { [&packed[h..], &y[h..]].concat() } else { packed[h..].to_vec() };
    stream_quotient(b, &y[..h], v, rem, inv, rest, &sq_dirty);
    b.play(&reduce, true);
    sparse_rows(b, y, v, rem, w, &[inv, &packed[h..]].concat(), repair.is_some());
    }
    let shift = 256 % h;
    for part in [rem, &rem[..shift], &rem[shift..]] {
        for i in 0..part.len() / 2 {
            b.swap(part[i], part[part.len() - 1 - i]);
        }
    }
    let transfer = b.end();
    b.stage_words = saved_sw_xf;
    let t_before_xfer = b.tof;
    let xfer_pair = if repair.is_some() {
        b.begin();
        b.play(&transfer, false);
        Some(b.play_product_pair(false, &[]))
    } else {
        b.play(&transfer, false);
        None
    };
    let t_after_xfer = b.tof;
    if let Some(m) = repair {
        for (q, bit) in rem_masks {
            b.z_if(q, bit);
        }
        let mut masks = vec![];
        release(b, inv, &mut masks);
        if !ws.is_empty() { release(b, &ws[..1], &mut masks); }
        b.play(&pack, true);
        b.play(&norm, true);
        b.begin();
        let saved = b.stage_words;
        b.stage_words = true;
        // The sign and power of two are common to both products.
        scale_sign(b, y, sign, v, bank, r);
        super::product(b, &z, r, &y[..n], work, None);
        b.stage_words = saved;
        let pair = b.play_staged_pair(false);
        super::product_phase_bits(b, r, &z, n, n, m, work);
        b.undo_staged_pair(pair);
        b.play(&norm, false);
        b.play(&pack, false);
        b.begin();
        b.play(&reciprocal, false);
        rec_pair = Some(b.play_product_pair(false, y));
        for (q, bit) in masks {
            b.z_if(q, bit);
        }
        b.undo_staged_pair(xfer_pair.unwrap());
    }
    let t_before_rec_u = b.tof;
    b.undo_staged_pair(rec_pair.unwrap());
    let t_after_rec_u = b.tof;
    if repair.is_none() {
        transpose_unit(b, v, rem, &spare, y);
        complement_unit(b, v, rem, &spare, y);
    }
    // rem = r/p mod v. Recreate r mod v beside it, then upgrade
    // the negative residue to -r/p mod u and transpose to previous.
    times_prime(b, v, &previous, rem, ws, y);
    for (&a, &d) in rem.iter().zip(&previous) {
        b.swap(a, d);
    }
    if repair.is_some() {
        b.play(&offset, true);
    }
    b.play(&pack, true);
    complement_unit(b, v, &previous, all, y);
    complete_even(b, r, v, &previous, amt, all, y);
    b.play(&norm, true);
    transpose_unit(b, v, &previous, bank, y);
    b.play(&norm, false);
    b.play(&split, false);
    for (q, bit) in high_masks {
        b.z_if(q, bit);
    }
    b.play(&split, true);
    b.play(&norm, true);
    if repair.is_none() {
        scale_field(b, y, n, bank, r);
        scale_sign(b, y, sign, v, bank, r);
    }
    if std::env::var_os("PROF_TRANSPOSE").is_some() {
        eprintln!("PROF_TP h={} bank={} repair={} tot={} pre={} tr1={} rec1={} xfer={} mid_rep={} rec_u={} post={}",
            h, bank.len(), repair.is_some(), b.tof - tp0,
            t_before_tr1 - tp0, t_after_tr1 - t_before_tr1, t_after_rec1 - t_after_tr1,
            t_after_xfer - t_before_xfer, t_before_rec_u - t_after_xfer,
            t_after_rec_u - t_before_rec_u, b.tof - t_after_rec_u);
    }
    result
}

fn scale_sign(b: &mut B, y: &[Q], sign: Q, v: &[Q], bank: &[Q], r: &[Q]) {
    use crate::point_add::lehmer_inv::{ge_const_cubes_mcx, v2_probe_pool};
    let (amt, w) = bank.split_at(5);
    let dirty = [r, v].concat();
    b.begin();
    let v2_lim = nc90_v2_lim();
    v2_probe_pool(b, v, amt, v2_lim, None, w[0], &w[1..], r);
    let count = b.end();
    b.play(&count, false);
    for i in 1..=v2_lim {
        ge_const_cubes_mcx(b, amt, i, w[0], &[], r);
        b.and_c(y[0], w[0], w[1]);
        b.begin();
        if std::env::var("NC90_SCALE_WIN").map(|v| v != "0").unwrap_or(true) {
            let val = N::from((C - 1) >> 4);
            let src: Vec<_> = (0..60).map(|bi| super::FoldBit(val.bit(bi).then_some(w[1]), None)).collect();
            super::narrow_sum(b, &y[4..64], &src, &w[2..], &dirty);
        } else {
            super::narrow_constant(
                b,
                &y[4..80],
                N::from((C - 1) >> 4),
                Some(w[1]),
                &w[2..],
                &dirty,
            );
        }
        let halve = b.end();
        b.play(&halve, true);
        b.and_u(y[0], w[0], w[1]);
        for j in 1..256 {
            b.cswap(w[0], y[j - 1], y[j]);
        }
        ge_const_cubes_mcx(b, amt, i, w[0], &[], r);
    }
    b.play(&count, true);
    negate(b, y, sign, bank, &dirty);
}

// Truncate the ordinary no-payload transform at denominator size h.
// The ring then holds the short remainder and the previous cofactor.
// Discard that cofactor privately and recover the field input by a
// single lift. Its phase is settled when the prefix is played again.
pub(in crate::point_add) fn prefix_product(
    b: &mut B,
    x: &[Q],
    y: &[Q],
    pool: &[Q],
    prefix: &[G],
    repair: Option<&[BitId]>,
) -> Vec<BitId> {
    if crate::point_add::lehmer_pl::slim_staged() {
        return transfer_product(b, x, y, pool, repair);
    }
    let n = pool.len() - 3;
    let deep = crate::point_add::lehmer_pl::deep_staged();
    let h = if deep {
        crate::point_add::lehmer_pl::ratio_boundary(pool.len() + 512)
    } else {
        256 - n
    };
    let (r, prev) = x.split_at(256 - h);
    let sign = pool[0];
    let (u, w) = pool[1..].split_at(h);
    let free = [prev, w].concat();
    let (low, work) = free.split_at(n);
    let z = [low, &y[n..]].concat();
    let saved = b.stage_words;
    let mut dm = vec![];
    release(b, prev, &mut dm);
    let (inv, ws) = w.split_at(h);
    let normalize = |b: &mut B, bank: &[Q]| {
        let (amt, work) = bank.split_at(5);
        b.begin();
        crate::point_add::lehmer_inv::v2_probe_pool(b, u, amt, 31, None, work[0], &work[1..], r);
        barrel_rot(b, u, amt, true);
        b.end()
    };
    b.begin();
    if deep {
        let norm = normalize(b, &[&ws[..5], &ws[6..], prev].concat());
        b.play(&norm, false);
        stack::reciprocal_tape(b, u, inv, &[&ws[5..], prev].concat(), r);
        b.play(&norm, true);
    } else {
        stack::reciprocal_tape(b, u, inv, ws, r);
    }
    let reciprocal = b.end();
    let flag = if deep { 5 } else { 0 };
    let scratch = [&ws[..flag], &ws[flag + 1..]].concat();
    let quotient = |b: &mut B, z: &[Q], q: &[Q], tmp: &[Q], dirty: &[Q]| {
        if deep {
            let norm = normalize(b, tmp);
            b.play(&norm, false);
            let (amt, pad) = tmp.split_at(flag);
            stream_quotient(b, z, u, q, inv, pad, dirty);
            complete_even(b, z, u, q, amt, pad, dirty);
            b.play(&norm, true);
        } else {
            lift_quotient(b, z, u, q, inv, tmp, dirty);
        }
    };
    let lift_y = |b: &mut B| {
        let bank = [&scratch[..], prev].concat();
        let (q, tmp) = bank.split_at(h);
        quotient(b, y, q, tmp, r);
        if deep {
            sparse_lift(b, y, u, q, tmp, r);
        } else {
            lift(b, y, u, q, tmp, r);
        }
    };
    // At d=h the integer seed D*r fits directly. The last three
    // caps have d-h = 1,3,4 and apply the bounded fold above.
    // Only the low n input digits are measured. On the repair pass
    // reconstruct them with the reciprocal of the other multiplier.
    let mut result = vec![];
    if let Some(m) = repair {
        b.play(&reciprocal, false);
        b.begin();
        lift_y(b);
        let scaled = b.end();
        b.play(&scaled, false);
        let mut im = Vec::new();
        release(b, inv, &mut im);
        release(b, &ws[flag..=flag], &mut im);
        b.stage_words = true;
        b.begin();
        negate(b, y, sign, w, &[r, u].concat());
        super::product(b, &z, r, &y[..n], work, None);
        b.stage_words = saved;
        let pair = b.play_staged_pair(false);
        super::product_phase_bits(b, r, &z, n, n, m, work);
        b.undo_staged_pair(pair);
        b.play(&reciprocal, false);
        for (q, m) in im {
            b.z_if(q, m);
        }
        b.play(&scaled, true);
    } else {
        result = b.fresh_bits(n);
        super::product(b, &z, r, &y[..n], work, Some(&result));
        for (&a, &t) in low.iter().zip(y) {
            b.swap(a, t);
        }
        negate(b, y, sign, w, &[r, u].concat());
        b.play(&reciprocal, false);
        lift_y(b);
    }
    // Recover x from r. The small-width branch temporarily reuses
    // the previous cofactor wires during reciprocal erasure.
    if deep {
        // Absorb the odd lift into the short numerator. Modulo v,
        // (r-Cq) + 2^256 q = 0. The h-bit gap can be traversed by
        // modular doubling, then ordinary packed division leaves
        // h clean remainder wires for the reciprocal adjoint.
        // Assume r >= C*v so the subtraction fits. The sizing
        // audit charges every smaller r, even if q would fit.
        let norm = normalize(b, &scratch);
        b.play(&norm, false);
        let (amt, pad) = scratch.split_at(5);
        stream_quotient(b, r, u, prev, inv, pad, y);
        b.begin();
        for j in [0, 4, 6, 10, 32] {
            add_unsigned(b, &r[j..], prev, j != 6, pad[0], pad[1], &pad[2..], y);
        }
        let reduce = b.end();
        b.play(&reduce, false);
        b.begin();
        let high = [prev, &pad[..1]].concat();
        for _ in 0..h {
            for i in (1..high.len()).rev() {
                b.swap(high[i], high[i - 1]);
            }
            odd_trial(b, &high, u, pad[1], &pad[2..]);
            b.cx(prev[0], pad[1]);
        }
        divide_packed(b, x, u, pad[0], pad[1], &pad[2..], y);
        for (&a, &d) in r.iter().zip(prev) {
            b.swap(a, d);
        }
        let park = b.end();
        b.play(&park, false);
        b.play(&norm, true);
        b.play(&reciprocal, true);
        b.play(&norm, false);
        b.play(&park, true);
        b.play(&reduce, true);
        complete_even(b, r, u, prev, amt, pad, y);
        b.play(&norm, true);
    } else {
        quotient(b, r, prev, &scratch, y);
        b.play(&reciprocal, true);
    }

    for (&a, &t) in prev.iter().zip(inv) {
        b.swap(a, t);
    }
    if deep {
        sparse_lift(b, x, u, inv, ws, y);
    } else {
        lift(b, x, u, inv, ws, y);
    }
    negate(b, x, sign, w, y);
    release(b, u, &mut dm);
    release(b, &[sign], &mut dm);
    b.play(prefix, false);
    for (q, m) in dm {
        b.z_if(q, m);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::super::tests::put;
    use super::*;
    use crate::point_add::tests_frogdrop::{run, Rng};
    // Check the nonzero remainder in the seed, the residue
    // transposition sign, and the sparse p multiplication together.
    #[test]
    fn transfer_seed_residue() {
        if !crate::point_add::lehmer_pl::slim_staged() {
            return;
        }
        let mut rng = Rng::new(650673);
        for h in [87, 98] {
            let n = 256 - h;
            let mut b = B::new();
            let r = b.alloc_n(n);
            let z = b.alloc_n(256);
            let v = b.alloc_n(h);
            let a = b.alloc_n(h);
            let out = b.alloc_n(h);
            let bank = b.alloc_n(36);
            let loan = b.alloc_n(n);
            packed_seed(&mut b, &z, &r, h, &bank[..2], &loan);
            transpose_unit(&mut b, &v, &a, &bank, &loan);
            complement_unit(&mut b, &v, &a, &bank, &loan);
            times_prime(&mut b, &v, &out, &a, &bank, &loan);
            b.flush_dependency();
            let mut init = vec![0; b.width() as usize];
            for q in &loan {
                init[q.0 as usize] = rng.next();
            }
            let mut expected = init.clone();
            for lane in 0..64 {
                let mut d = rng.below(h);
                if lane == 0 {
                    d = (N::from(1) << h) - N::from(1);
                }
                let mut factor = rng.below(n) | (N::from(1) << (n - 1));
                if lane == 0 {
                    factor = (N::from(1) << n) - N::from(1);
                }
                let m = rng.below(h) | N::from(3);
                let mut w = rng.below(h) % m;
                while w.inv_mod(m).is_none() {
                    w = (w + N::from(1)) % m;
                }
                let inv = w.inv_mod(m).unwrap();
                for data in [&mut init, &mut expected] {
                    put(data, &v, lane, m);
                    put(data, &r, lane, factor);
                }
                put(&mut init, &a, lane, w);
                put(&mut expected, &a, lane, inv);
                put(&mut expected, &out, lane, p() * inv % m);
                put(&mut init, &z, lane, d + (w << h));
                put(&mut expected, &z, lane, d * factor + w);
            }
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0);
            assert_eq!(sim.q, expected);
        }
    }

    // Keep the previous folded layout as a regression comparison.
    #[test]
    fn prefix_width_floor() {
        for cap in (673..=688).rev() {
            let d = 771 - cap;
            let h = d.min((cap - 521)/2);
            let t = d - h;
            let n = 256 - h;
            let need = d + 2 * valuation_bits(d) + FOLD_GUARD + t - 1;
            let slack = cap as isize - 521 - 2 * d as isize;
            assert_eq!(slack >= 0, t == 0);
            assert_eq!(need <= n, cap >= 684);
            let price = if need <= n {
                let mut b = B::new();
                b.count_only = true;
                let r = b.alloc_n(n);
                let z = b.alloc_n(256);
                let w = b.alloc_n(2);
                let dirty = b.alloc_n(256 - d);
                if t == 0 {
                    packed_seed(&mut b, &z, &r, d, &w, &dirty);
                } else {
                    folded_seed(&mut b, &z, &r, d, &w, &dirty);
                }
                b.tof.to_string()
            } else {
                "infeasible".to_string()
            };
            eprintln!("FLOOR cap={cap} d={d} h={h} slack={slack} t={t} need={need} n={n} seed_t={price}");
        }
    }

    #[test]
    fn folded_seed_wide_exact_test() {
        let get_bits = |w: &[u64], reg: &[Q], lane: usize| -> N {
            let mut out = N::ZERO;
            for (i, &q) in reg.iter().enumerate() {
                if (w[q.0 as usize] >> lane) & 1 != 0 { out = out + (N::from(1u64) << i); }
            }
            out
        };
        let mut rng = Rng::new(20261221);
        let d = 123usize;
        let nr = 139usize; // Q=648, h=117, t=6!
        let mut b = B::new();
        let r = b.alloc_n(nr);
        let z = b.alloc_n(256);
        let w = b.alloc_n(2);
        let dirty = b.alloc_n(133);
        folded_seed_wide(&mut b, &z, &r, d, &w, &dirty);
        b.flush_dependency();
        eprintln!("[EFS_TEST d={d} nr={nr} t={}] ops={} tof={} peak={}", nr + d - 256, b.ops.len(), b.tof, b.width());
        let mut init = vec![0u64; b.width() as usize];
        for &q in &dirty {
            init[q.0 as usize] = rng.next();
        }
        let mut want = init.clone();
        for lane in 0..64 {
            let shift = lane % 14; // test v = 0..13!
            let a = (rng.below(nr - shift) | N::from(1)) << shift;
            let prefix = rng.below(d);
            put(&mut init, &r, lane, a);
            put(&mut want, &r, lane, a);
            put(&mut init, &z, lane, prefix);
            put(&mut want, &z, lane, a * prefix % p());
        }
        let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
        let mut bad = 0usize;
        for lane in 0..64 {
            let gz = get_bits(&sim.q, &z, lane);
            let wz = get_bits(&want, &z, lane);
            let gr = get_bits(&sim.q, &r, lane);
            let wr = get_bits(&want, &r, lane);
            if gz != wz || gr != wr {
                bad += 1;
                if bad <= 6 {
                    eprintln!("  EFS_BAD lane={lane} v={} z_ok={} r_ok={}", lane % 14, gz == wz, gr == wr);
                }
            }
        }
        let d_bad = dirty.iter().filter(|q| sim.q[q.0 as usize] != want[q.0 as usize]).count();
        let w_bad = w.iter().filter(|q| sim.q[q.0 as usize] != 0).count();
        eprintln!("[EFS_TEST] bad={bad}/64 d_bad={d_bad} w_bad={w_bad} phase={:016x}", sim.phase);
        assert_eq!(bad, 0, "folded_seed_wide value mismatch");
        assert_eq!(d_bad, 0, "folded_seed_wide dirty corrupted");
        assert_eq!(w_bad, 0, "folded_seed_wide work not clean");
        assert_eq!(sim.phase, 0, "folded_seed_wide phase error");
    }

    #[test]
    fn transfer_product_q648_h117_exact() {
        let get_bits = |w: &[u64], reg: &[Q], lane: usize| -> N {
            let mut out = N::ZERO;
            for (i, &q) in reg.iter().enumerate() {
                if (w[q.0 as usize] >> lane) & 1 != 0 { out = out + (N::from(1u64) << i); }
            }
            out
        };
        std::env::set_var("LEHMER_Q_CAP", "648");
        crate::point_add::lehmer_pl::set_lehmer_q_cap(648);
        crate::point_add::lehmer_pl::set_lehmer_outer_q_cap(648);
        std::env::set_var("NC90_RATIO_H", "117");
        std::env::set_var("NC90_NARROW_WS", "0");
        let h = 117usize;
        let nr = 256 - h;
        let cap = 648usize;
        let pp = p();
        let euclid_cp = |x_in: N| -> (N, N, N, u8) {
            let half = (pp + N::from(1u64)) >> 1;
            let (mut sgn, mut r1) = if x_in >= half { (1u8, pp - x_in) } else { (0u8, x_in) };
            let (mut r0, mut u0, mut u1) = (pp, N::ZERO, N::from(1u64));
            let lim = N::from(1u64) << h;
            loop {
                let q = r0 / r1;
                let r2 = r0 - q * r1;
                let u2 = u0 + q * u1;
                if u2 >= lim { return (r1, u0, u1, sgn); }
                r0 = r1; r1 = r2; u0 = u1; u1 = u2; sgn ^= 1;
            }
        };
        let mut rng = Rng::new(648117);
        let mut xs = Vec::new();
        let mut ys = Vec::new();
        for _ in 0..64 {
            loop {
                let x = rng.below(255) | N::from(1);
                let (r1, _, u1, _) = euclid_cp(x);
                let xinv = x.inv_mod(pp).unwrap();
                let (r2, _, u2, _) = euclid_cp(xinv);
                let ok_one = |rr: N, uu: N| {
                    let mut v2 = 0usize;
                    let mut tmp = uu;
                    while !tmp.is_zero() && !tmp.bit(0) { tmp >>= 1; v2 += 1; }
                    if v2 >= 16 { return false; }
                    let vo = uu >> v2;
                    rr / vo < (N::from(1u64) << 36)
                };
                if ok_one(r1, u1) && ok_one(r2, u2) {
                    xs.push(x);
                    ys.push(rng.below(255) | N::from(1));
                    break;
                }
            }
        }
        // 1. Test replace (repair = None) on 64 real random secp256k1 checkpoints:
        let mut b = B::new();
        b.allow_rec_free = true;
        b.stage_words = false;
        b.staged_cmp_bits = 48;
        let x_reg = b.alloc_n(256);
        let y_reg = b.alloc_n(256);
        let sign = b.alloc();
        let q_reg = b.alloc_n(h);
        let extra = b.alloc_n(cap - b.live as usize);
        let pool = [&[sign][..], &q_reg, &extra].concat();
        let t0 = b.tof;
        let _masks = transfer_product(&mut b, &x_reg, &y_reg, &pool, None);
        let t1 = b.tof;
        b.flush_dependency();
        let peak_rep = b.peak;

        let mut init = vec![0u64; b.width() as usize];
        for s in 0..64 {
            let (er, eprev, eu, esgn) = euclid_cp(xs[s]);
            put(&mut init, &x_reg[..nr], s, er);
            for (i, &qi) in x_reg[nr..].iter().rev().enumerate() {
                if eprev.bit(i) { init[qi.0 as usize] |= 1u64 << s; }
            }
            put(&mut init, &q_reg, s, eu);
            if esgn != 0 { init[sign.0 as usize] |= 1u64 << s; }
            put(&mut init, &y_reg, s, ys[s]);
        }
        let sim1 = run(&b.ops, init.len(), &|w| w.copy_from_slice(&init));
        let mut bad1 = 0usize;
        for s in 0..64 {
            let exp_y = ys[s].mul_mod(xs[s], pp);
            let (er, _, eu, _) = euclid_cp(xs[s]);
            let gy = get_bits(&sim1.q, &y_reg, s);
            let gr = get_bits(&sim1.q, &x_reg[..nr], s);
            let gu = get_bits(&sim1.q, &q_reg, s);
            if gy != exp_y || gr != er || gu != eu {
                bad1 += 1;
                if bad1 <= 5 { eprintln!("  TP_H117_REP_BAD s={s} y_ok={} r_ok={} u_ok={}", gy==exp_y, gr==er, gu==eu); }
            }
        }
        let anc1 = extra.iter().filter(|q| sim1.q[q.0 as usize] != 0).count();
        eprintln!("[TP_H117 REPLACE] peak={peak_rep} tof={} bad={bad1}/64 anc={anc1}", t1 - t0);
        assert_eq!(bad1, 0, "replace value mismatch");
        assert_eq!(anc1, 0, "replace ancilla dirty");

        // 2. Test repair cost + peak (and verify replace+repair on x^2==1 & full ratio_pair next):
        let mut b2 = B::new();
        b2.allow_rec_free = true; b2.stage_words = false; b2.staged_cmp_bits = 48;
        let x2 = b2.alloc_n(256);
        let y2 = b2.alloc_n(256);
        let s2 = b2.alloc();
        let q2 = b2.alloc_n(h);
        let e2 = b2.alloc_n(cap - b2.live as usize);
        let pool2 = [&[s2][..], &q2, &e2].concat();
        let m2 = transfer_product(&mut b2, &x2, &y2, &pool2, None);
        let t_mid = b2.tof;
        let _ = transfer_product(&mut b2, &x2, &y2, &pool2, Some(&m2));
        let t_rpr = b2.tof - t_mid;
        b2.flush_dependency();
        eprintln!("[TP_H117 REPAIR] peak={} tof_rep={} tof_rpr={t_rpr}", b2.peak, t_mid);
        assert_eq!(b2.peak, 648, "peak must be 648");
    }

    #[test]
    fn folded_checkpoint_seeds() {
        let mut rng = Rng::new(64685);
        for d in 84..=86 {
            let h = crate::point_add::lehmer_pl::ratio_boundary(771 - d);
            let mut b = B::new();
            let r = b.alloc_n(256 - h);
            let z = b.alloc_n(256);
            let w = b.alloc_n(2);
            let dirty = b.alloc_n(256 - d);
            folded_seed(&mut b, &z, &r, d, &w, &dirty);
            b.flush_dependency();
            let mut init = vec![0; b.width() as usize];
            for q in &dirty {
                init[q.0 as usize] = rng.next();
            }
            let mut want = init.clone();
            for lane in 0..64 {
                let shift = lane % valuation_bits(d);
                let a = (rng.below(256 - h - shift) | N::from(1)) << shift;
                let prefix = rng.below(d);
                put(&mut init, &r, lane, a);
                put(&mut want, &r, lane, a);
                put(&mut init, &z, lane, prefix);
                put(&mut want, &z, lane, a * prefix % p());
            }
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0);
            assert!(sim.q == want, "d={d}");
        }
    }

    #[test]
    fn odd_lift_roundtrip() {
        let mut rng = Rng::new(64688);
        for (h, extra) in [(62, 65), (82, 2), (83, 3)] {
            let mut b = B::new();
            let z = b.alloc_n(256);
            let v = b.alloc_n(h);
            let q = b.alloc_n(h);
            let inv = b.alloc_n(h);
            let amt = b.alloc_n(5);
            let work = b.alloc_n(extra);
            let dirty = b.alloc_n(256 - h);
            stream_quotient(&mut b, &z, &v, &q, &inv, &work, &dirty);
            complete_even(&mut b, &z, &v, &q, &amt, &work, &dirty);
            barrel_rot(&mut b, &v, &amt, false);
            let carry = b.alloc_n(5);
            sparse_lift(&mut b, &z, &v, &q, &[&work[..], &carry].concat(), &dirty);
            b.flush_dependency();
            let mut init = vec![0; b.width() as usize];
            for wire in &dirty {
                init[wire.0 as usize] = rng.next();
            }
            let mut want = init.clone();
            for lane in 0..64 {
                let k = lane % 32;
                let odd = if lane < 2 {
                    N::from(1)
                } else {
                    rng.below(h - k) | N::from(1)
                };
                let u = odd << k;
                let m = if odd == N::from(1) {
                    N::ZERO
                } else {
                    odd - (p() % odd).inv_mod(odd).unwrap()
                };
                let val = match lane % 5 {
                    0 => N::ZERO,
                    1 => p() - N::from(1),
                    _ => rng.below(256) % p(),
                };
                for state in [&mut init, &mut want] {
                    put(state, &amt, lane, N::from(k));
                    put(state, &inv, lane, m);
                }
                put(&mut init, &v, lane, odd);
                put(&mut init, &z, lane, val * u % p());
                put(&mut want, &v, lane, u);
                put(&mut want, &z, lane, val);
            }
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0);
            assert!(sim.q == want, "h={h}");
        }
    }

    #[test]
    fn prefix_seed_alignment() {
        let mut rng = Rng::new(8109);
        for d in 48..=61 {
            let n = 256 - d;
            let mut b = B::new();
            let r = b.alloc_n(n);
            let z = b.alloc_n(256);
            let w = b.alloc_n(2);
            let y = b.alloc_n(256 - d);
            packed_seed(&mut b, &z, &r, d, &w, &y);
            b.flush_dependency();
            for j in 0..4 {
                let mut init = vec![0; b.width() as usize];
                for q in &y {
                    init[q.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0usize..64 {
                    let a = if lane == 0 { N::ZERO } else { rng.below(n) };
                    let prefix = rng.below(d);
                    put(&mut init, &r, lane, a);
                    put(&mut want, &r, lane, a);
                    put(&mut init, &z, lane, prefix);
                    put(
                        &mut want,
                        &z,
                        lane,
                        if a == N::ZERO {
                            prefix
                        } else {
                            a * prefix % p()
                        },
                    );
                }
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                assert_eq!(sim.phase, 0);
                assert!(sim.q == want, "d={d} j={j}");
            }
        }
    }

    #[test]
    fn prefix_parking_thresholds() {
        if !left_staged() {
            return;
        }
        let mut rng = Rng::new(7632);
        let mut b = B::new();
        let z = b.alloc_n(195);
        let u = b.alloc_n(61);
        let inv = b.alloc_n(61);
        let q = b.alloc_n(61);
        let w = b.alloc_n(74);
        let loan = b.alloc_n(256);
        lift_quotient(&mut b, &z, &u, &q, &inv, &w, &loan);
        b.flush_dependency();
        for k in [5, 13, 21, 29, 37, 45, 53, 61] {
            let mut init = vec![0; b.width() as usize];
            for wire in &loan {
                init[wire.0 as usize] = rng.next();
            }
            let mut want = init.clone();
            for lane in 0..64 {
                let v = (1u128 << k) - (if k == 61 { 64 } else { 31 }) + lane as u128;
                let (mut a, mut r) = (v, (p() % N::from(v)).to::<u128>());
                let (mut s, mut t) = (0, 1);
                while r > 0 {
                    (s, t) = (t, (s + v * v - (a / r) * t) % v);
                    (a, r) = (r, a % r);
                }
                let value = if lane % 2 == 0 {
                    (N::from(1) << 195) - N::from(1)
                } else {
                    rng.below(195)
                };
                let m = N::from((v - s) % v);
                for state in [&mut init, &mut want] {
                    put(state, &z, lane, value);
                    put(state, &u, lane, N::from(v));
                    put(state, &inv, lane, m);
                }
                put(&mut want, &q, lane, value * m % N::from(v));
            }
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0);
            assert_eq!(sim.q, want, "k={k}");
        }
    }
    #[test]
    fn ratio_seed_alignment() {
        let mut rng = Rng::new(8109);
        for d in 8..=52 {
            let mut b = B::new();
            let n = 256 - d;
            let r = b.alloc_n(n);
            let z = b.alloc_n(256);
            let w = b.alloc_n(2);
            let y = b.alloc_n(n);
            seed(&mut b, &z, &r, d, &w, &y);
            b.flush_dependency();
            for j in 0..8 {
                let mut init = vec![0; b.width() as usize];
                for q in &y {
                    init[q.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0usize..64 {
                    let k = (j % 4) * 64 + lane;
                    let one = N::from(1);
                    let a = if k >= n {
                        N::ZERO
                    } else if j < 4 {
                        one << k
                    } else {
                        (rng.below(n - k) | one) << k
                    };
                    let prefix = if j < 4 {
                        (one << d) - one
                    } else {
                        rng.below(d)
                    };
                    put(&mut init, &r, lane, a);
                    put(&mut want, &r, lane, a);
                    put(&mut init, &z, lane, prefix);
                    put(
                        &mut want,
                        &z,
                        lane,
                        if a == N::ZERO { prefix } else { a * prefix },
                    );
                }
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                assert_eq!(sim.phase, 0);
                assert_eq!(sim.q, want, "d={d} j={j}");
            }
        }
    }
    #[test]
    fn packed_four_grammar() {
        // Start anywhere in a quotient, ascending or descending.
        // Four outstanding shifts cover any deeper starting state.
        fn visit(
            word: &mut Vec<u16>,
            depth: usize,
            descending: bool,
            frozen: bool,
            seen: &mut std::collections::BTreeSet<u16>,
        ) {
            if word.len() == 4 {
                let mut v = word[0];
                for i in 1..4 {
                    let code = if matches!(word[i - 1], 2 | 3) {
                        word[i] & 1 | (word[i] & 4) >> 1
                    } else {
                        word[i] & 3
                    };
                    v |= code << (1 + 2 * i);
                }
                for &(t, mask, val) in PACK4 {
                    if v & mask == val {
                        v ^= 1 << t;
                    }
                }
                assert!(v < 128);
                seen.insert(v);
                return;
            }
            let mut step = |code, d, desc, f| {
                word.push(code);
                visit(word, d, desc, f, seen);
                word.pop();
            };
            if frozen || (!descending && depth == 0) {
                step(0, 0, false, true);
            }
            if frozen {
                return;
            }
            if !descending {
                step(1, depth + 1, false, false);
            }
            for bit in usize::from(!descending)..=1 {
                if depth == 0 {
                    step(6 + bit as u16, 0, false, false);
                } else {
                    step(2 + bit as u16, depth - 1, true, false);
                }
            }
        }
        let mut seen = std::collections::BTreeSet::new();
        for depth in 0..=4 {
            for down in [false, true] {
                visit(&mut Vec::new(), depth, down, false, &mut seen);
            }
        }
        assert_eq!(seen.len(), 121);
    }
    #[test]
    fn split_trace_denominators() {
        let mut rng = Rng::new(7833);
        for h in 40..=49 {
            let mut b = B::new();
            let x = b.alloc_n(256);
            let y = b.alloc_n(256);
            let pool = b.alloc_n(261 - h);
            let (u, w) = pool.split_at(h);
            denominator(&mut b, &x, u, w, &y);
            b.flush_dependency();
            let m = 2 * h;
            let unit = 1u128 << m;
            let limit = 1u128 << h;
            for j in 0..8 {
                let mut init = vec![0; b.width() as usize];
                for q in &y {
                    init[q.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0..64 {
                    let k = lane as u128;
                    let z = match j {
                        0 => (p() - N::from(1)) * N::from(k) / N::from(63),
                        1 => N::from(limit - 32 + k) << (256 - m),
                        2 => N::from(unit - 1 - k) << (256 - m),
                        _ => rng.below(256),
                    };
                    let compact = h >= 47 || (left_staged() && h >= 45);
                    let mut a = unit - u128::from(compact);
                    let mut r = (z >> (256usize - m)).to::<u128>() | u128::from(!compact);
                    let (mut s, mut v) = (0u128, 1u128);
                    while r >= limit {
                        (s, v) = (v, s + (a / r) * v);
                        (a, r) = (r, a % r);
                    }
                    assert!(v > 0 && v < limit);
                    let reduced = z * N::from(v) % p();
                    assert!(reduced.min(p() - reduced) < (N::from(1) << (257 - h)));
                    put(&mut init, &x, lane, z);
                    put(&mut want, &x, lane, z);
                    put(&mut want, u, lane, N::from(v));
                }
                // The trace is deliberately still live in w.
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                assert_eq!(sim.phase, 0);
                for q in x.iter().chain(&y).chain(u) {
                    assert_eq!(
                        sim.q[q.0 as usize], want[q.0 as usize],
                        "h={h} batch={j} wire={q:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn split_trace_division() {
        let mut rng = Rng::new(73440);
        for h in 40..=49 {
            let mut b = B::new();
            let z = b.alloc_n(256);
            let y = b.alloc_n(256);
            let pool = b.alloc_n(261 - h);
            let (u, w) = pool.split_at(h);
            let (inv, ws) = w.split_at(h);
            let (q, tmp) = ws.split_at(h);
            b.begin();
            reciprocal(&mut b, u, inv, ws, &y);
            let trace = b.end();
            let mut masks = vec![];
            b.play(&trace, false);
            release(&mut b, ws, &mut masks);
            lift_quotient(&mut b, &z, u, q, inv, tmp, &y);
            lift(&mut b, &z, u, q, tmp, &y);
            release(&mut b, inv, &mut masks);
            close_trace(&mut b, &trace, masks);
            b.flush_dependency();
            let thresholds: &[usize] = match h {
                48 => &[33, 18, 3],
                49 => &[39, 29, 19, 9],
                _ => &[],
            };
            for j in 0..9 + thresholds.len() {
                let mut init = vec![0; b.width() as usize];
                for q in &y {
                    init[q.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0..64 {
                    let k = lane as u64;
                    let v = N::from(match j {
                        0 => k + 1,
                        1 => (1 << h) - 1 - k,
                        2 => (1 << 22) - 32 + k,
                        3 => (1 << 25) - 32 + k,
                        4 => (1 << (h / 2)) - 32 + k,
                        9.. => {
                            (1 << thresholds[j - 9]) - (if thresholds[j - 9] < 6 { 7 } else { 32 })
                                + k
                        }
                        _ => 1 + rng.next() % ((1 << h) - 1),
                    });
                    let n = match lane % 8 {
                        0 => N::ZERO,
                        1 => p() - N::from(1),
                        2 => N::from(1),
                        _ => rng.below(256),
                    };
                    put(&mut init, u, lane, v);
                    put(&mut want, u, lane, v);
                    put(&mut init, &z, lane, n * v % p());
                    put(&mut want, &z, lane, n);
                }
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                assert_eq!(sim.phase, 0, "h={h} j={j}");
                assert_eq!(sim.q, want, "h={h} j={j}");
            }
        }
    }

    #[test]
    fn joint_reciprocal_phase() {
        if !narrow_staged() { return; }
        let mut rng = Rng::new(61245);
        for h in 24usize..=45 {
            let mut b = B::new();
            let u = b.alloc_n(h);
            let inv = b.alloc_n(h);
            let scratch = b.alloc_n(261 - 3 * h);
            let dirty = b.alloc_n(256);
            let copy_out = b.alloc_n(h);
            let (rem, bank) = scratch.split_at(h);
            b.begin();
            stack::walk(&mut b, rem, Some(&u), &inv, bank, &dirty, true);
            let tape = b.end();
            let mut masks = vec![];
            b.play(&tape, false);
            release(&mut b, &scratch, &mut masks);
            copy(&mut b, &inv, &copy_out);
            release(&mut b, &inv, &mut masks);
            close_trace(&mut b, &tape, masks);
            b.flush_dependency();
            for batch in 0..3 {
                let mut init = vec![0; b.width() as usize];
                for q in &dirty { init[q.0 as usize] = rng.next(); }
                let bound = (1u64 << h) - 1;
                let mut inputs = vec![];
                for lane in 0..64 {
                    let value = match batch {
                        0 => lane as u64 + 1,
                        1 => bound - lane as u64,
                        _ => 1 + rng.next() % bound,
                    };
                    put(&mut init, &u, lane, N::from(value));
                    inputs.push(N::from(value));
                }
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                assert_eq!(sim.phase, 0, "h={h} batch={batch}");
                for (lane, modulus) in inputs.into_iter().enumerate() {
                    let value = copy_out.iter().enumerate().fold(0u64, |v, (i, q)| {
                        v | ((sim.q[q.0 as usize] >> lane) & 1) << i
                    });
                    let v = N::from(value);
                    assert!(v < modulus && (v * p() + N::from(1)) % modulus == N::ZERO,
                            "h={h} batch={batch} lane={lane}");
                    put(&mut init, &copy_out, lane, v);
                }
                assert!(sim.q.iter().eq(&init), "h={h} batch={batch}");
            }
        }
    }

    #[test]
    fn ratio_inverse() {
        for h in 24usize..=39 {
            let mut b = B::new();
            let u = b.alloc_n(h);
            let inv = b.alloc_n(h);
            let w = b.alloc_n(261 - 3 * h);
            let y = b.alloc_n(256);
            reciprocal(&mut b, &u, &inv, &w, &y);
            b.flush_dependency();
            for j in 0..2 {
                let mut init = vec![0; b.width() as usize];
                for lane in 0usize..64 {
                    let a = if j == 0 {
                        1 + lane
                    } else {
                        (1 << h) - 1 - lane
                    };
                    put(&mut init, &u, lane, N::from(a));
                }
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                for lane in 0usize..64 {
                    let a = if j == 0 {
                        1 + lane
                    } else {
                        (1 << h) - 1 - lane
                    };
                    let v = inv
                        .iter()
                        .enumerate()
                        .map(|(i, q)| ((sim.q[q.0 as usize] >> lane) & 1) << i)
                        .sum::<u64>();
                    if (N::from(v) * p() + N::from(1)) % N::from(a) != N::ZERO || v >= a as u64 {
                        panic!("INV_COL h={h} a={a} rem={} inv={v}", p() % N::from(a));
                    }
                }
                assert_eq!(sim.phase, 0);
                assert!(w.iter().all(|q| sim.q[q.0 as usize] == 0));
            }
        }
    }
    #[test]
    fn ratio_division() {
        let mut rng = Rng::new(73440);
        for h in 9..=39 {
            let mut b = B::new();
            let z = b.alloc_n(256);
            let y = b.alloc_n(256);
            let u = b.alloc_n(h);
            let pool = b.alloc_n(if h <= 23 { 238 - h } else { 261 - 2 * h });
            let (inv, w) = pool.split_at(h);
            let (q, work) = w.split_at(h);
            b.begin();
            reciprocal(&mut b, &u, inv, w, &y);
            let rec = b.end();
            b.play(&rec, false);
            lift_quotient(&mut b, &z, &u, q, inv, work, &y);
            lift(&mut b, &z, &u, q, work, &y);
            b.play(&rec, true);
            b.flush_dependency();
            eprintln!("width={} h={h} T={}", b.width(), b.tof);
            for j in 0..6 {
                let mut init = vec![0; b.width() as usize];
                for q in &y {
                    init[q.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0usize..64 {
                    let n = match j {
                        0 => N::ZERO,
                        1 => p() - N::from(1),
                        2 => N::from(1),
                        _ => rng.below(256),
                    };
                    let v = N::from(if j == 0 {
                        lane as u64 + 1
                    } else if j == 1 {
                        (1 << h) - 1 - lane as u64
                    } else {
                        1 + rng.next() % ((1 << h) - 1)
                    });
                    put(&mut init, &u, lane, v);
                    put(&mut want, &u, lane, v);
                    put(&mut init, &z, lane, n * v % p());
                    put(&mut want, &z, lane, n);
                }
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                assert_eq!(sim.phase, 0);
                assert_eq!(sim.q, want, "h={h} j={j}");
            }
        }
    }
    #[test]
    fn ratio_denominator() {
        let mut rng = Rng::new(7833);
        for h in 9..=39 {
            let mut b = B::new();
            let x = b.alloc_n(256);
            let y = b.alloc_n(256);
            let u = b.alloc_n(h);
            let pool = b.alloc_n(if h <= 23 { 238 - h } else { 261 - 2 * h });
            denominator(&mut b, &x, &u, &pool, &y);
            b.flush_dependency();
            eprintln!("width={} h={h} T={}", b.width(), b.tof);
            for j in 0..6 {
                let mut init = vec![0; b.width() as usize];
                for q in &y {
                    init[q.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0usize..64 {
                    let n = if j == 0 {
                        (p() - N::from(1)) * N::from(lane) / N::from(63)
                    } else if j == 1 {
                        N::from(lane) << (256 - h - 1)
                    } else {
                        rng.below(256)
                    };
                    put(&mut init, &x, lane, n);
                    put(&mut want, &x, lane, n);
                    let m = 2 * h + usize::from(h < 38 && (h < 24 || !narrow_staged()));
                    let mut a = 1u128 << m;
                    let mut r = (n >> (256usize - m)).to::<u128>() | u128::from(h > 23);
                    let (mut s, mut v) = (0u128, 1u128);
                    while r > (1 << (m - h)) - u128::from(h > 23) {
                        (s, v) = (v, s + a / r * v);
                        (a, r) = (r, a % r);
                    }
                    put(&mut want, &u, lane, N::from(v));
                    let z = n * N::from(v) % p();
                    assert!(z.min(p() - z) < (N::from(1) << (257 - h)));
                }
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                assert_eq!(sim.phase, 0);
                assert_eq!(sim.q, want, "h={h} j={j}");
            }
        }
    }
}
