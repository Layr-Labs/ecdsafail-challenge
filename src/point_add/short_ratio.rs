//! Reversible short rational representatives for the two-control product.
#[path = "ratio_stack.rs"]
mod stack;
use crate::point_add::lehmer_pl::narrow_staged;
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
// D = u << clz(u) is at least 2^(h-1), so the high h-1
// bits of z already satisfy the packed divider's entry bound.
// Only one extra bit is needed, even for u = 1. The residue is
// congruent to z modulo u but may exceed u. This is harmless:
// inv < u implies residue * inv < 2^h * u for the second division.
fn aligned_quotient(b: &mut B, z: &[Q], u: &[Q], dst: &[Q], inv: &[Q], bank: &[Q], dirty: &[Q]) {
    let h = u.len();
    let (ext, bank) = bank.split_at(1);
    let (high, work) = bank.split_at(h);
    let word = [z, ext].concat();
    let prod = [&z[..h], high].concat();
    // The destination is clean only on the outward traversal.
    // Use it for the initial normalization and carry ladders.
    let reduce = |b: &mut B, pool: &[Q], pair| {
        let (count, pad) = pool.split_at(h.ilog2() as usize + 1);
        let upper: Vec<_> = u.iter().rev().copied().collect();
        b.begin();
        crate::point_add::lehmer_inv::v2_probe_pool(b, &upper, count, h-1, None, pad[0], &pad[1..], dirty);
        barrel_rot(b, u, count, false);
        let align = b.end();
        b.play(&align, false);
        packed_rows(b, &word, u, pad[0], pad[1], &pad[2..], dirty, pair);
        b.play(&align, true);
    };
    let paired = narrow_staged() && b.is_recording();
    reduce(b, &[bank, dst].concat(), paired.then_some(false));
    b.begin();
    // At u=1 the aligned remainder can be nonzero. Inverse division
    // by zero puts it in the complemented upper limb. Restore it
    // to the low limb, where division by one gives remainder zero.
    seed_nonzero(b, &prod, inv, h, work, dirty, false);
    b.begin();
    crate::point_add::lehmer_inv::nz_probe_pool_fresh(b, inv, work[0], None, &work[1..], dirty);
    b.x(work[0]);
    let zero = b.end();
    b.play(&zero, false);
    for &q in high { b.cx(work[0], q); }
    cswap_regs(b, work[0], &prod[..h], high);
    b.play(&zero, true);
    divide_packed(b, &prod, u, work[0], work[1], &work[2..], dirty);
    let mul = b.end_carry_pair();
    b.play(&mul, false);
    copy(b, &prod[..h], dst);
    b.play(&mul, true);
    b.begin();
    reduce(b, bank, paired.then_some(true));
    let undo = b.end();
    b.play(&undo, true);
}

fn lift_quotient(b: &mut B, z: &[Q], u: &[Q], dst: &[Q], inv: &[Q], w: &[Q], dirty: &[Q]) {
    let n = u.len();
    if n >= 40 || (n >= 24 && narrow_staged()) {
        // The low n wires of ext now hold z mod u. Multiply them
        // in place by inv, extending into just one more n-bit word.
        // inv=0 occurs only at u=1, where the remainder is zero.
        let (hi, w) = w.split_at(n);
        // Reserve a triangular carry bank for each of the two
        // short dividers. Parking a few more high quotient bits
        // avoids a long ripple even when the product itself fits.
        // The standalone split trace has a smaller bank. Keep its
        // original parking depths when only the minimum slots fit.
        let j = if narrow_staged() && w.len() >= n / 2 + 3 {
            let carries = (1..=n).find(|&k| k*(k+1)/2 >= n).unwrap();
            let need = (n + 2 + carries).saturating_sub(w.len());
            if need == 0 { 0 } else { (need + 2).min(n - 1) }
        } else if n >= 48 {
            n + 6 - w.len()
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
                let extra = &pad[j.div_ceil(n-j)..];
                let work = [&[t, c][..], extra].concat();
                let paired = extra.len() * (extra.len()+1) < n;
                seed_nonzero(b, &prod, inv, n, &work, dirty, paired);
                // inv is zero only at u=1. Then the seed input is
                // itself zero. Undo just the quotient complements.
                b.begin();
                crate::point_add::lehmer_inv::nz_probe_pool_fresh(b, inv, t, None, extra, dirty);
                b.x(t);
                let zero = b.end();
                b.play(&zero, false);
                for &q in &prod[n..] { b.cx(t, q); }
                b.play(&zero, true);
            } else {
                triangular_seed(b, &prod, inv, n, t, c, dirty);
            }
        };
        b.begin();
        divide_packed(b, &ext, u, c, t, &[top, pad].concat(), dirty);
        if j == 0 {
            mul_remainder(b);
        } else if narrow_staged() || n >= 48 {
            // Partition the shared quotient suffix into bands. If
            // u >= 2^k, its top k quotient bits vanish. Otherwise
            // u and inv both have zeros at positions k and above.
            let span = n - j;
            let groups = j.div_ceil(span);
            assert!(groups <= pad.len());
            let park = |b: &mut B, from: &[Q], to: &[Q]| {
                for i in 0..groups {
                    let start = i * span;
                    let end = j.min(start + span);
                    cswap_regs(b, pad[i], &from[start..end], &to[start..end]);
                }
            };
            let classify = |b: &mut B| {
                for i in 0..groups {
                    let k = j - i * span;
                    nz_probe_pool(b, &u[k..], pad[i], None, &[], dirty);
                    b.x(pad[i]);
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
        } else {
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
        }
        let paired = narrow_staged() && pad.len() * (pad.len()+1) < n;
        packed_rows(b, &prod, u, c, t, pad, dirty, paired.then_some(false));
        let mul = if narrow_staged() { b.end_carry_pair() } else { b.end() };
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
    // The standalone split product plays the inverse first. A recorded
    // lift alone does not guarantee a forward measurement and return.
    lift_impl(b, z, u, q, w, dirty, false);
}

fn lift_impl(b: &mut B, z: &[Q], u: &[Q], q: &[Q], w: &[Q], dirty: &[Q], prefix: bool) {
    let n = u.len();
    let (k, c, t, w) = (w[0], w[1], w[2], &w[3..]);
    let split = w.len() < n + 33;
    let (small, work) = w.split_at(n + if split { 11 } else { 33 });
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
    let paired = prefix && narrow_staged() && b.is_recording();
    packed_rows(b, &word, u, c, t, if n >= 37 || narrow_staged() { w } else { work }, dirty, paired.then_some(false));
    for i in 0..256 {
        b.swap(word[i], word[i + n]);
    }
}

// Reverse packed division from an exact quotient and zero remainder.
// The signed rows also handle even factors, without a valuation probe.
pub(super) fn seed_nonzero(b: &mut B, z: &[Q], r: &[Q], d: usize, work: &[Q], dirty: &[Q], paired: bool) {
    let n = r.len();
    assert_eq!(n + d, z.len());
    assert!(d <= n);
    for i in 0..d { b.swap(z[i], z[n+i]); }
    b.begin();
    packed_rows(b, z, r, work[0], work[1], &work[2..], dirty, paired.then_some(true));
    let divide = b.end();
    b.play(&divide, true);
}

fn packed_seed(b: &mut B, z: &[Q], r: &[Q], d: usize, work: &[Q], dirty: &[Q]) {
    seed_nonzero(b, z, r, d, work, dirty, false);
    repair_zero_seed(b, z, r, d, work, dirty);
}

fn repair_zero_seed(b: &mut B, z: &[Q], r: &[Q], d: usize, work: &[Q], dirty: &[Q]) {
    let n = r.len();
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

pub(super) fn seed(b: &mut B, z: &[Q], r: &[Q], d: usize, work: &[Q], dirty: &[Q]) {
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
    // Fixed schedules without the prefix boundary can still use this
    // split path. The joint replay omits private masks that need not
    // vanish on a truncated walk (Shot 4280). Replay the original
    // recording so every measurement is paired on the same wire.
    close_trace(b, &denom, dm);
    result
}

// Balance bridge widths against the space occupied by earlier
// counts. At the largest checkpoints the first block must fit
// before any high remainder wires have become available.
const DIRECT_MAX: usize = 49;
fn threshold_block(h: usize, head: usize) -> usize {
    // Price both the compute-only and paired divider replays,
    // reserving the compressed counts through both field lifts.
    // Short early blocks leave the wide bridges for smaller divisors.
    let blocks: &[usize] = match h {
        24 => &[1, 1, 3, 3, 3, 3, 5, 5],
        25 => &[3, 3, 3, 3, 3, 5, 5],
        26 => &[1, 3, 3, 3, 3, 3, 5, 5],
        27 => &[3, 3, 3, 3, 3, 3, 4, 5],
        28 => &[3, 3, 3, 3, 3, 3, 5, 5],
        29 => &[1, 3, 3, 3, 3, 3, 3, 5, 5],
        30 => &[1, 1, 3, 3, 3, 3, 3, 3, 5, 5],
        31 => &[3, 3, 3, 3, 3, 3, 3, 5, 5],
        32 => &[1, 1, 3, 3, 3, 3, 3, 5, 5, 5],
        33 => &[3, 3, 3, 3, 3, 3, 5, 5, 5],
        34 => &[3, 3, 3, 3, 3, 4, 5, 5, 5],
        35 => &[3, 3, 3, 3, 3, 5, 5, 5, 5],
        36 => &[3, 3, 3, 3, 3, 3, 3, 5, 5, 5],
        37 => &[1, 1, 3, 3, 3, 3, 3, 5, 5, 5, 5],
        38 => &[3, 3, 3, 3, 3, 3, 5, 5, 5, 5],
        39 => &[1, 1, 3, 3, 3, 3, 3, 5, 5, 5, 7],
        40 => &[3, 3, 3, 3, 3, 3, 5, 5, 5, 7],
        41 => &[3, 3, 3, 3, 3, 4, 5, 5, 5, 7],
        42 => &[3, 3, 3, 3, 3, 5, 5, 5, 5, 7],
        43 => &[3, 3, 3, 3, 3, 4, 5, 5, 7, 7],
        44 => &[3, 3, 3, 3, 3, 5, 5, 5, 7, 7],
        45 => &[3, 3, 4, 4, 5, 5, 7, 7, 7],
        46 => &[5, 6, 7, 7, 7, 7, 7],
        47 => &[3, 3, 3, 3, 4, 5, 5, 7, 7, 7],
        48 => &[3, 3, 3, 4, 4, 5, 5, 7, 7, 7],
        49 => &[5, 3, 4, 4, 7, 7, 5, 7, 7],
        _ => unreachable!(),
    };
    let mut start = 0;
    for &width in blocks {
        if start == head { return width; }
        start += width;
    }
    unreachable!("invalid reciprocal restart")
}

// Descend from 2^h to 1. Each quotient goes directly into the
// continuant pair. Retain only the accepted count for each block.
fn threshold_walk(
    b: &mut B,
    a: &[Q],
    r: &[Q],
    p: &[Q],
    v: &[Q],
    rest: &[Q],
    odd: Q,
    dirty: &[Q],
) -> usize {
    use crate::point_add::lehmer_inv::{div_in_place, fib_drop, fresh_division_fit, nz_probe_pool_fresh};
    use crate::point_add::lehmer_pl::{fib_e_bits, m_lim_for_b};
    let (c, t, flags) = (rest[0], rest[1], &rest[2..]);
    let h = p.len();
    let m = a.len();
    // The inputs start with a < 2^m, r < a. At entry to a
    // block, r < 2^(m-head). Its first quotient may span all
    // next bits. After that exchange the dividend is smaller
    // than the previous threshold, so the local Fibonacci
    // bound applies.
    // At each restart the divisor is below the preceding cutoff.
    // Append its newly zero high bits in descending order. Counts
    // stored there survive because later swaps stop at that cutoff.
    let order: Vec<_> = flags.iter().chain(r.iter().rev()).copied().collect();
    let base = flags.len();
    let mut head = 0;
    let mut used = 0;

    b.x(v[0]);
    while head < h {
        let block = threshold_block(h, head);
        let steps = m_lim_for_b(block) + usize::from(head > 0);
        let next = head + block;
        let flags = &order[..base + head];
        let start = used;
        for s in 0..steps {
            let (x, y, z, d) = if s % 2 == 0 {
                (a, r, p, v)
            } else {
                (r, a, v, p)
            };
            let ok = flags[used];
            let run = if s == 0 { None } else { Some(flags[used - 1]) };
            used += 1;
            let eb = if head == 0 {
                fib_e_bits(block, s)
            } else if s == 0 {
                next
            } else {
                fib_e_bits(block, s - 1)
            };
            // Beyond next, both continuants are still zero. The
            // dividend can be full width only at the first step.
            let bank = [&flags[used..], &p[next..], &v[next..]].concat();
            let bank = &bank[..];
            let (l, dl) = if s == 0 {
                (m, m - head)
            } else {
                (m - head - fib_drop(s - 1), m - head - fib_drop(s))
            };
            let dl = dl.max(m - next + 1);
            let l = l.max(dl);
            nz_probe_pool_fresh(b, &y[m - next..dl], ok, run, bank, dirty);
            let (z, d) = (&z[..next], &d[..next]);
            if eb == 1 {
                csub_fast(b, ok, &x[..l], &y[..dl], l, c, t, bank, dirty);
                cadd_fast(b, ok, z, d, next, c, t, bank, dirty);
            } else if s == 0 && head > 0 {
                // If the cutoff is missed, y's upper block is zero.
                // Mask only the low part. Division by zero in this
                // non-restoring circuit just complements the quotient.
                let low = h - next;
                let clean = low == 0 || bank.len() >= next + low;
                let parked = if clean && low != 0 { head } else { 0 };
                let (top, work) = bank.split_at(block + parked);
                let digit = if parked == 0 {
                    [&x[dl..], top].concat()
                } else {
                    cswap_regs(b, ok, &x[dl..], &top[..head]);
                    top.to_vec()
                };
                // The coefficient extensions are zero at the restart
                // and unused until after the remainder division.
                let scratch = [work, &z[head..], &d[head..]].concat();
                if scratch.len() >= low {
                    let (masked, tmp) = scratch.split_at(low);
                    for (&v, &w) in y.iter().zip(masked) { b.and_c(ok, v, w); }
                    let divisor = [masked, &y[low..dl]].concat();
                    div_in_place(b, &x[..dl], &divisor, &digit, None, c, t, tmp, dirty);
                    for &q in &digit { b.x(q); b.cx(ok, q); }
                    for (&v, &w) in y.iter().zip(masked) { b.and_u(ok, v, w); }
                } else {
                    div_in_place(b, &x[..dl], &y[..dl], &digit, Some(ok), c, t, &scratch, dirty);
                }
                // With a clean quotient, a disabled step presents
                // (z,0) with z<d, so the inverse divider does nothing.
                // At the final cutoff a miss means (x,y)=(1,0) by
                // coprimality, hence x's upper limb is already clean.
                b.begin();
                div_in_place(b, &z[..head], &d[..head], &digit, (!clean).then_some(ok), c, t, &scratch, dirty);
                let mac = b.end();
                b.play(&mac, true);
                if clean {
                    for (&q, &w) in digit.iter().zip(&z[head..]) { b.swap(q, w); }
                } else {
                    cswap_regs(b, ok, &digit[..block], &z[head..]);
                }
            } else {
                let (digit, work) = bank.split_at(eb);
                fresh_division_fit(b, &x[..l], &y[..dl], digit, ok, c, t, work, dirty);
                // Centering gives z < d. Before a bridge both
                // coefficients are still below the old cutoff.
                b.begin();
                let prev = if s == 0 && head > 0 { head } else { next };
                fresh_division_fit(b, z, &d[..prev], digit, ok, c, t, work, dirty);
                let mac = b.end();
                b.play(&mac, true);
            }
        }
        for &f in &flags[start + 1..used] {
            b.cx(f, flags[start]);
        }
        cswap_regs(b, flags[start], &a[..m-head], &r[..m-head]);
        cswap_regs(b, flags[start], &p[..next], &v[..next]);
        b.cx(flags[start], odd);
        for &f in &flags[start + 1..used] {
            b.cx(f, flags[start]);
        }
        // The flags encode a prefix of ones. Store the length in
        // binary between blocks so that the next bridge digit fits.
        if h <= 26 {
            head = next;
            continue;
        }
        let size = steps.ilog2() as usize + 1;
        let count = if flags.len() >= used + size { &flags[used..used+size] } else { &p[next..next+size] };
        for (j, &f) in flags[start..used].iter().enumerate() {
            for (k, &bit) in count.iter().enumerate() {
                if (j ^ (j + 1)) >> k & 1 != 0 {
                    b.cx(f, bit);
                }
            }
        }
        for (j, &f) in flags[start..used].iter().enumerate() {
            crate::point_add::lehmer_inv::ge_const_cubes_mcx(b, count, j + 1, f, &[], dirty);
        }
        for (&a, &c) in flags[start..].iter().zip(count) {
            b.swap(a, c);
        }
        used = start + size;
        head = next;
    }
    used
}

// With z the centered magnitude of P mod u, (u,z) finishes at
// (1,0), v=u, and p*z = (-1)^(steps+1) mod u. Combine the parity
// with the initial sign to return -1/P mod u. At u=1, p stays zero.
// Return the occupied wires and the free bank for the lifts.
fn direct_reciprocal(b: &mut B, u: &[Q], inv: &[Q], bank: &[Q], dirty: &[Q]) -> (Vec<Q>, Vec<Q>) {
    let n = u.len();
    stack::modulus(b, u, inv, bank, dirty);
    let (p, rest) = bank.split_at(n);
    let (v, rest) = rest.split_at(n);
    let (odd, rest) = (rest[0], &rest[1..]);
    ge_probe_pool(b, &u[1..], inv, odd, None, rest[0], &rest[1..], dirty);
    b.x(odd);
    for &q in inv {
        b.cx(odd, q);
    }
    inc_mixed(b, odd, inv, &rest[2..], dirty);
    cadd_fast(b, odd, inv, u, n, rest[0], rest[1], &rest[2..], dirty);
    let used = threshold_walk(b, u, inv, p, v, rest, odd, dirty);
    b.x(u[0]);
    for i in 0..n {
        b.swap(u[i], v[i]);
        b.swap(inv[i], p[i]);
        b.cx(odd, inv[i]);
    }
    // The old r is now in p. Preserve the spilled block counts
    // there until the adjoint, including across both field lifts.
    let spill = used.saturating_sub(rest.len() - 2);
    let (empty, counts) = p.split_at(n - spill);
    let own = used - spill;
    let free = [empty, v, &rest[2 + own..]].concat();
    inc_mixed(b, odd, inv, &free, dirty);
    cadd_fast(b, odd, inv, u, n, rest[0], rest[1], &free, dirty);
    // The spill was written downwards from the high end of inv.
    let mut held = [&[odd][..], &rest[2..2 + own]].concat();
    held.extend(counts.iter().rev().copied());
    (held, [free, rest[..2].to_vec()].concat())
}

// Truncate the ordinary no-payload transform at denominator size h.
// The ring then holds the short remainder and the previous cofactor.
// Measure just the preceding cofactor to make room for the seed.
// Its negative inverse is the lift quotient of the short remainder.
pub(in crate::point_add) fn prefix_product(
    b: &mut B,
    x: &[Q],
    y: &[Q],
    pool: &[Q],
    repair: Option<&[BitId]>,
) -> Vec<BitId> {
    let n = pool.len() - 5;
    let h = 256 - n;
    let (r, prev) = x.split_at(n);
    let sign = pool[0];
    let (u, w) = pool[1..].split_at(h);
    let free = [prev, w].concat();
    let (low, work) = free.split_at(n);
    let z = [low, &y[n..]].concat();
    let saved = b.stage_words;
    let mut dm = vec![];
    release(b, prev, &mut dm);
    let (inv, ws) = w.split_at(h);
    b.begin();
    let (held, scratch) = if narrow_staged() && h <= DIRECT_MAX {
        direct_reciprocal(b, u, inv, ws, r)
    } else {
        stack::reciprocal_tape(b, u, inv, ws, r);
        (ws[..1].to_vec(), ws[1..].to_vec())
    };
    let closing = b.end();
    // The high cofactor is unoccupied until the last lift. When
    // counts spill into p in the smaller return bank, route those
    // same counts there on the opening tape too.
    let opening = if narrow_staged() && h >= 40 {
        b.begin();
        let (slots, _) = direct_reciprocal(b, u, inv, &[ws, prev].concat(), r);
        assert_eq!(slots.len(), held.len());
        for (&src, &dst) in slots.iter().zip(&held) {
            if src != dst {
                assert!(!slots.contains(&dst));
                b.swap(src, dst);
            }
        }
        b.end()
    } else { closing.clone() };
    let lift_y = |b: &mut B| {
        let bank = [&scratch[..], prev].concat();
        let (q, tmp) = bank.split_at(h);
        aligned_quotient(b, y, u, q, inv, tmp, r);
        lift_impl(b, y, u, q, tmp, r, true);
    };
    // D < 2^h and r < 2^(256-h), so the full seed D*r is below p.
    // The last zero remainder would have denominator P, which
    // cannot fit below 2^h. Hence r is nonzero on the inversion
    // domain and neither seed needs the standalone zero repair.
    // Only the low n input digits are measured. On the repair pass
    // reconstruct them with the reciprocal of the other multiplier.
    let mut result = vec![];
    if let Some(m) = repair {
        b.play(&opening, false);
        b.begin();
        lift_y(b);
        // The inverse runs after restoring the same reciprocal
        // and counts, with the product and sign already undone.
        let scaled = b.end_carry_pair();
        b.play(&scaled, false);
        let mut im = Vec::new();
        release(b, inv, &mut im);
        release(b, &held, &mut im);
        b.stage_words = true;
        b.begin();
        negate(b, y, sign, w, &[r, u].concat());
        super::product_impl(b, &z, r, &y[..n], work, None, true);
        b.stage_words = saved;
        let pair = b.play_staged_pair(false);
        super::product_phase_bits(b, r, &z, n, n, m, work);
        b.undo_staged_pair(pair);
        b.play(&opening, false);
        for (q, m) in im {
            b.z_if(q, m);
        }
        b.play(&scaled, true);
    } else {
        result = b.fresh_bits(n);
        super::product_impl(b, &z, r, &y[..n], work, Some(&result), true);
        for (&a, &t) in low.iter().zip(y) {
            b.swap(a, t);
        }
        negate(b, y, sign, w, &[r, u].concat());
        b.play(&opening, false);
        lift_y(b);
    }
    // At this checkpoint P = u*r_previous + r*previous. Therefore
    // (-r/P mod u) * previous = -1 mod u. Transpose once in place
    // to recover exactly the measured word, in reversed wire order.
    let previous: Vec<_> = prev.iter().rev().copied().collect();
    aligned_quotient(b, r, u, &previous, inv, &scratch, y);
    b.play(&closing, true);
    stack::transpose(b, u, &previous, w, y);
    // The sign used to uncenter the result is [2*previous >= u].
    // Equality occurs at u=2, with a single quotient of two.
    ge_probe_pool(
        b,
        &[&w[1..2], &previous[..]].concat(),
        u,
        w[0],
        None,
        w[2],
        &w[3..],
        y,
    );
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
    #[test]
    fn aligned_lift_corners() {
        let mut rng = Rng::new(724749);
        let one = N::from(1);
        for h in 24..=49 {
            let mut b = B::new();
            let z = b.alloc_n(if h % 2 == 0 { 256 } else { 256 - h });
            let u = b.alloc_n(h);
            let inv = b.alloc_n(h);
            let dst = b.alloc_n(h);
            let bank = b.alloc_n(h+8);
            let dirty = b.alloc_n(256);
            aligned_quotient(&mut b, &z, &u, &dst, &inv, &bank, &dirty);
            b.flush_dependency();
            let mut init = vec![0; b.width() as usize];
            for q in &dirty { init[q.0 as usize] = rng.next(); }
            let mut want = init.clone();
            for lane in 0..64 {
                let m = match lane {
                    0..=3 => one,
                    4..=7 => N::from(2),
                    8..=11 => (one << h) - one,
                    12..=15 => one << (h-1),
                    _ => rng.below(h).max(one),
                };
                let k = if m == one { N::ZERO } else { m - (p()%m).inv_mod(m).unwrap() };
                let v = match lane % 4 {
                    0 => N::ZERO,
                    1 => one,
                    2 => (one << z.len()) - one,
                    _ => rng.below(z.len()),
                };
                for (word, x) in [(&z,v), (&u,m), (&inv,k)] {
                    put(&mut init, word, lane, x);
                    put(&mut want, word, lane, x);
                }
                put(&mut want, &dst, lane, (v % m)*k % m);
            }
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            assert_eq!(sim.phase, 0);
            assert_eq!(sim.q, want, "h={h}");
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
                    let mut a = unit - u128::from(h >= 47);
                    let mut r = (z >> (256usize - m)).to::<u128>() | u128::from(h < 47);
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
    fn joint_denominator_phase() {
        if !narrow_staged() { return; }
        let mut rng = Rng::new(619354);
        for h in 24usize..=41 {
            let mut b = B::new();
            let x = b.alloc_n(256);
            let out = b.alloc_n(h);
            let work = b.alloc_n(260 - 2 * h);
            let dirty = b.alloc_n(256);
            let result = b.alloc_n(h);
            stack::walk(&mut b, &x, None, &out, &work, &dirty, true);
            let mut masks = vec![];
            release(&mut b, &work, &mut masks);
            copy(&mut b, &out, &result);
            release(&mut b, &out, &mut masks);
            stack::close_denominator(&mut b, &x, &out, &work, &dirty, &masks);
            b.flush_dependency();
            let mut init = vec![0; b.width() as usize];
            for q in dirty.iter().chain(&x[..256 - 2*h]) { init[q.0 as usize] = rng.next(); }
            let unit = 1u128 << h;
            for lane in 0..64 {
                // Include a parked full-width dividend and the longest
                // initial ascent, plus ordinary and nearly equal operands.
                let mut a = unit * unit;
                let mut r = match lane {
                    0..=7 => lane as u128,
                    8..=23 => unit + lane as u128 - 8,
                    24..=31 => a - (lane as u128 - 23),
                    _ => ((rng.next() as u128) << 32 | rng.next() as u128) % a,
                };
                put(&mut init, &x[256 - 2*h..], lane, N::from(r));
                r |= 1;
                let (mut u, mut v) = (0u128, 1u128);
                while r >= unit {
                    (u, v) = (v, u + a / r * v);
                    (a, r) = (r, a % r);
                }
                put(&mut init, &result, lane, N::from(v));
            }
            let sim = run(&b.ops, init.len(), &|q| {
                q.copy_from_slice(&init);
                for bit in &result { q[bit.0 as usize] = 0; }
            });
            assert_eq!(sim.phase, 0, "h={h}");
            assert!(sim.q.iter().eq(&init), "h={h}");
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
