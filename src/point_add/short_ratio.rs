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
    // The rounded factor has an explicit low one.
    b.begin();
    divide_without_carry(b, word, r, dirty);
    let divide = b.end();
    b.play(&divide, true);
}

// Non-restoring division using one dirty extension in place of
// a clean carry pair. The extension cancels at each row's top bit.
fn divide_without_carry(b: &mut B, word: &[Q], r: &[Q], dirty: &[Q]) {
    let n = r.len();
    let d = word.len() - n;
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
}

// Multiply X in place by 1+2H (mod 2^m). The signed expansion
// sum_i (2x_i-1) 2^i = 2X+1 mod 2^m needs just one final -H.
// Descending rows see the original bit. At position i, +/-H flips
// bit i by H[0] and adds +/-ceil(H/2) above it (a borrow on zero,
// a carry on one). H[0] supplies the incoming carry in either case.
fn times_unit(b: &mut B, x: &[Q], high: &[Q], zero: Q, spare: Option<Q>) {
    use crate::point_add::arith::{up_m, down_m, Dm};
    let m = x.len();
    assert_eq!(m, high.len() + 1);
    let h = [high, &[zero]].concat();
    for i in (0..m).rev() {
        let dst = &x[i+1..];
        if let Some((&top, body)) = dst.split_last() {
            let src = &h[1..1+body.len()];
            b.x(x[i]);
            for &q in dst { b.cx(x[i], q); }
            // Inside an odd-by-odd product x[0] stays one until
            // the final row. Use it for the alternating carry pair.
            // The last row reads the zero extension itself.
            let mapped = i != 0 && dst.len() >= 3 && b.is_recording();
            if mapped { b.begin(); }
            let rise = up_m(b, body, src, h[0], false);
            let fall = down_m(b, body, src, h[0], Dm::Sum, false);
            b.play(&rise, false);
            b.cx(*src.last().unwrap_or(&h[0]), top);
            b.play(&fall, false);
            b.cx(h[dst.len()], top);
            if mapped {
                let undo = b.end();
                if spare.is_none() { b.x(x[0]); }
                b.map_sum(super::super::MapSum {
                    x: dst.to_vec(), src: h[1..=dst.len()].to_vec(),
                    input: h[0], bank: [zero, spare.unwrap_or(x[0])], undo,
                });
                if spare.is_none() { b.x(x[0]); }
            }
            for &q in dst { b.cx(x[i], q); }
            b.x(x[i]);
        }
        b.cx(h[0], x[i]);
    }
    b.begin();
    ttk_add(b, &h, x, None, None);
    let bias = b.end();
    b.play(&bias, true);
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

// A borrowed odd unit S (bottom bit implicit) gives
// (R,S) -> (RS,S) -> (RS,1/R) -> (1/R,RS). All intervening
// controls restore their dirty scratch. Keep RS there and undo
// this same recording to avoid two full triangular products.
fn open_inverse(b: &mut B, high: &[Q], one: Q, zero: Q, dirty: &[Q]) {
    let s = &dirty[..high.len()];
    let r = [&[one][..], high].concat();
    b.x(one);
    times_unit(b, &r, s, zero, None);
    b.begin();
    times_unit(b, &[&[one][..], s].concat(), high, zero, None);
    let mul = b.end();
    b.play(&mul, true);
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
    times_unit(b, &z[..m - t], &r[t + 1..m], done, Some(flag));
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
    // In the consume arm the unit and its inverse have their
    // own matched lifetime. Repair already records an outer pair.
    let local = !b.is_recording();
    b.begin();
    open_inverse(b, unit, flag, done, dirty);
    let (inverse, pair) = if local {
        (vec![], Some(b.play_staged_pair(false)))
    } else {
        let inverse = b.end();
        b.play(&inverse, false);
        (inverse, None)
    };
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
        // If v < 12, D<<v ends before d+12. Otherwise use
        // d+limit. The unary valuation starts just after the unit.
        let short = &lo[d+12..];
        let prefix = &r[m-1..m-1+12];
        for &q in short.iter().chain(prefix) { b.x(q); }
        for (guard, cond) in [(short, &prefix[..0]), (short, prefix), (high, prefix)] {
            mcx_dirty(b, &[guard, cond, &[done]].concat(), flag, dirty);
        }
        for &q in short.iter().chain(prefix) { b.x(q); }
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
    if let Some(pair) = pair { b.undo_staged_pair(pair); } else { b.play(&inverse, true); }
    times_unit(b, lo, unit, done, Some(flag));
    b.begin();
    expose_unit(b, r, m, limit, None, work, dirty);
    let norm = b.end();
    b.play(&norm, true);
}

pub(super) fn seed(b: &mut B, z: &[Q], r: &[Q], d: usize, work: &[Q], dirty: &[Q]) {
    if left_staged() {
        if crate::point_add::lehmer_pl::deep_staged() && r.len() + d > z.len() {
            return folded_seed(b, z, r, d, work, dirty);
        }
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

// Keep R = 2*x - v odd and signed for the entire gap. Each
// doubling maps it to 2*R +/- v, choosing + for negative R.
// Bit one of the result XOR v[1] recovers the old sign. The low
// zero of 2*R is our carry-in, so the two-wire layout can borrow
// the implicit v[0] for the sign without reading it as an addend.
fn double_gap(b: &mut B, v: &[Q], x: &[Q], pad: &[Q], dirty: &[Q]) {
    use crate::point_add::lehmer_inv::add_signed_tail;
    let n = v.len();
    let mut word = [x, &pad[..1]].concat();
    let sign = pad[1];
    let step = |b: &mut B, w: &[Q]| {
        b.x(sign);
        add_signed_tail(b, sign, w[0], &w[1..n], &v[1..], &w[n..],
                        w[0], &[], dirty, &pad[2..]);
        b.x(sign);
        b.x(w[0]);
    };
    word.rotate_right(1);
    step(b, &word);
    for _ in 0..n {
        b.swap(word[n], sign);
        word.rotate_right(1);
        step(b, &word);
        b.cx(v[1], sign);
        b.cx(word[1], sign);
    }
    b.begin();
    step(b, &word);
    let encode = b.end();
    b.play(&encode, true);
    word.rotate_left(1);
    // n steps on n+1 wires leave a one-position left rotation.
    for i in 1..word.len() {
        b.swap(word[i], word[i-1]);
    }
}

// The denominator can have a long even part independently of
// the valuation of the folded seed. Include the 2^32 term of C.
const EVEN_LIMIT: usize = 36;
const SHIFT_BITS: usize = 6;
// Six count bits, centering sign, four GCD controls, marker and
// the next tape position, plus 38 positions for the shifted limbs.
const DIRECT_CLOSE: usize = SHIFT_BITS + 1 + 4 + 2 + 38;

// Reduce z first, using a multiple of the original denominator u.
// D = u << clz(u) has its high bit set, so the first h-1 input
// bits are already below D. The quotient needs just one extension.
// The remainder agrees with z modulo the odd part of u. Undo the
// division after multiplying just those h bits by the reciprocal.
fn reduce_lift(b: &mut B, z: &[Q], u: &[Q], work: &[Q], dirty: &[Q], paired_return: bool) {
    let h = u.len();
    let (count, pad) = work.split_at(h.ilog2() as usize + 1);
    let high: Vec<_> = u.iter().rev().copied().collect();
    b.begin();
    if let Some((&tmp, rest)) = pad.split_first() {
        crate::point_add::lehmer_inv::v2_probe_pool(b, &high, count, h-1, None, tmp, rest, dirty);
    } else {
        // All seven clean wires hold the count. Take the difference
        // of two dirty prefix sweeps, seeding only the second.
        for &x in &high[..h-1] { b.x(x); }
        for seed in [false, true] {
            if seed { b.cx(high[0], dirty[0]); }
            for i in 0..h-1 {
                if i > 0 { b.ccx(dirty[i-1], high[i], dirty[i]); }
                for (j, &bit) in count.iter().enumerate() {
                    if (i ^ (i+1)) >> j & 1 == 1 { b.cx(dirty[i], bit); }
                }
            }
            for i in (1..h-1).rev() { b.ccx(dirty[i-1], high[i], dirty[i]); }
            if seed { b.cx(high[0], dirty[0]); }
        }
        for &x in &high[..h-1] { b.x(x); }
    }
    barrel_rot(b, u, count, false);
    let align = b.end();
    b.play(&align, false);
    if pad.len() >= 2 {
        packed_rows(b, z, u, pad[0], pad[1], &pad[2..], dirty, paired_return.then_some(true));
    } else {
        divide_without_carry(b, z, u, dirty);
    }
    b.play(&align, true);
}

// Lend the empty destination to the outward divider. The return
// divider has the same classical action with a smaller carry bank.
// Neither divider uses the valuation register across the multiply.
fn short_quotient(b: &mut B, z: &[Q], u: &[Q], q: &[Q], inv: &[Q], w: &[Q], dirty: &[Q]) {
    let h = u.len();
    let (&top, w) = w.split_last().unwrap();
    let extended = [z, &[top]].concat();
    reduce_lift(b, &extended, u, &[w, q].concat(), dirty, false);
    let (amt, pad) = w.split_at(SHIFT_BITS);
    b.begin();
    crate::point_add::lehmer_inv::v2_probe_pool(b, u, amt, EVEN_LIMIT, None, pad[0], &pad[1..], dirty);
    barrel_rot(b, u, amt, true);
    let norm = b.end();
    b.play(&norm, false);
    stream_quotient(b, &z[..h], u, q, inv, pad, dirty);
    b.play(&norm, true);
    // In the recorded repair arm this smaller divider runs backward
    // first. Stream its signed rows and defer the input phases until
    // the outer adjoint has restored their operands.
    let paired = b.is_recording();
    b.begin();
    reduce_lift(b, &extended, u, w, dirty, paired);
    let restore = b.end();
    b.play(&restore, true);
}

// Compute z*(-1/p) modulo the odd part. For odd v each doubling
// is a permutation. Its reduction digit equals the resulting parity.
fn stream_quotient(b: &mut B, z: &[Q], v: &[Q], q: &[Q], inv: &[Q], w: &[Q], dirty: &[Q]) {
    // odd_trial reads only v[1..]. Borrow the implicit one at
    // the two layouts with only one other clean wire.
    let bit = if w.len() == 1 { b.x(v[0]); v[0] } else { w[1] };
    let (hi, pad) = (w[0], &w[w.len().min(2)..]);
    let word = [q, &[hi]].concat();
    for &digit in z.iter().rev() {
        for i in (1..word.len()).rev() {
            b.swap(word[i], word[i - 1]);
        }
        odd_trial(b, &word, v, bit, pad);
        b.cx(q[0], bit);
        cadd_fast(b, digit, &word, inv, 1, bit, bit, pad, dirty);
        odd_trial(b, &word, v, bit, pad);
        // The second reduction wraps exactly for digit && q < inv.
        // Undo a fresh comparison. Across the paired repair lift the
        // return trip reconstructs it before the reduction is undone.
        b.cx(digit, bit);
        b.begin();
        crate::point_add::lehmer_inv::ge_probe_pool_fresh(b, q, inv, bit, Some(digit), hi, pad, dirty);
        let compare = b.end();
        b.play(&compare, true);
    }
    if w.len() == 1 { b.x(v[0]); }
}

// Restore the 2-adic component of the lift. q agrees modulo v.
// At bit i, add v*2^i iff z/C differs there. This addition preserves
// the lower digits. Its predicate is recoverable by comparison.
fn complete_even(b: &mut B, z: &[Q], v: &[Q], q: &[Q], amt: &[Q], w: &[Q], dirty: &[Q]) {
    use crate::point_add::lehmer_inv::ge_const_cubes_mcx;
    // With a single spare, use the odd low bit as enable. It
    // equals one whenever the addition fires. The controlled
    // carry reads d[0] without targeting it, also when disabled.
    let en = if w.len() == 1 { b.x(v[0]); v[0] } else { w[1] };
    let (bit, pad) = (w[0], &w[w.len().min(2)..]);
    b.begin();
    for i in 0..EVEN_LIMIT {
        for j in [4, 6, 10, 32] {
            if i + j < EVEN_LIMIT {
                b.begin();
                inc_mixed(b, z[i], &z[i + j..EVEN_LIMIT], pad, dirty);
                let inc = b.end();
                b.play(&inc, j != 6);
            }
        }
    }
    let divide = b.end();
    b.play(&divide, false);
    for i in 0..EVEN_LIMIT {
        ge_const_cubes_mcx(b, amt, i + 1, en, &[], dirty);
        b.ccx(en, z[i], bit);
        b.ccx(en, q[i], bit);
        let a = &q[i..];
        let d = &v[..a.len()];
        if let Some((&c, rest)) = pad.split_first() {
            cadd_fast(b, bit, a, d, 0, c, c, rest, dirty);
            b.begin();
            crate::point_add::lehmer_inv::ge_probe_pool_fresh(b, a, d, bit, Some(en), c, rest, dirty);
            let compare = b.end();
            b.play(&compare, true);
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
    b.play(&divide, true);
    if w.len() == 1 { b.x(v[0]); }
}

// Subtract C*q directly. A borrow means the upper word is q-1.
// The correction (high+1)*C crosses the radix exactly in that case.
fn sparse_lift(b: &mut B, z: &[Q], u: &[Q], q: &[Q], w: &[Q], dirty: &[Q]) {
    let (k, c, t, pad) = (w[0], w[1], w[2], &w[3..]);
    let ext = [z, &[k]].concat();
    let paired = b.is_recording();
    let scale = |b: &mut B, dst: &[Q], plus: bool, sub: bool| {
        for j in [0, 4, 6, 10, 32] {
            let sub = sub ^ (j == 6);
            if paired {
                // Complement the target around a positive addition.
                // This leaves the measured direction the same for
                // all five terms, including the negative 2^6 term.
                let limb = &dst[j..];
                if sub { for &x in limb { b.x(x); } }
                b.begin();
                add_unsigned(b, limb, q, false, c, t, pad, dirty);
                let undo = b.end();
                super::super::paired_sum(b, limb, q, [c, t], false, undo);
                if sub { for &x in limb { b.x(x); } }
            } else {
                add_unsigned(b, &dst[j..], q, sub, c, t, pad, dirty);
            }
        }
        if plus {
            crate::point_add::lehmer_inv::add_const_u64(b, dst, C, None, sub, &[dirty, u, q].concat());
        }
    };
    scale(b, &ext, false, true);
    b.begin();
    inc_mixed(b, k, q, pad, dirty);
    let inc = b.end();
    b.play(&inc, true);
    scale(b, &ext, true, false);
    scale(b, z, true, true);
    let word = [z, q].concat();
    packed_rows(b, &word, u, c, t, pad, dirty, paired.then_some(false));
    for i in 0..256 {
        b.swap(word[i], word[i + u.len()]);
    }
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
    let deep = crate::point_add::lehmer_pl::deep_staged();
    let n = if deep {
        256 - crate::point_add::lehmer_pl::prefix_bits(pool.len() + 512)
    } else {
        pool.len() - 3
    };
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
        let (amt, work) = bank.split_at(SHIFT_BITS);
        b.begin();
        crate::point_add::lehmer_inv::v2_probe_pool(b, u, amt, EVEN_LIMIT, None, work[0], &work[1..], r);
        barrel_rot(b, u, amt, true);
        b.end()
    };
    b.begin();
    if deep {
        let norm = normalize(b, &[&ws[..SHIFT_BITS], &ws[SHIFT_BITS+1..], prev].concat());
        b.play(&norm, false);
        stack::odd_reciprocal(b, u, inv, &[&ws[SHIFT_BITS..], prev].concat(), r);
        // The odd reciprocal's centering flag is [2*inv > v].
        // Return it to the lift as the high packed quotient bit.
        ge_probe_pool(b, &u[1..], inv, ws[SHIFT_BITS], None, ws[SHIFT_BITS+1], prev, r);
        b.x(ws[SHIFT_BITS]);
        b.play(&norm, true);
    } else {
        stack::reciprocal_tape(b, u, inv, ws, r);
    }
    let reciprocal = b.end();
    let flag = if deep { SHIFT_BITS } else { 0 };
    let mut scratch = [&ws[..flag], &ws[flag + 1..]].concat();
    if deep { scratch.push(ws[flag]); }
    let quotient = |b: &mut B, z: &[Q], q: &[Q], tmp: &[Q], dirty: &[Q]| {
        if deep {
            short_quotient(b, z, u, q, inv, tmp, dirty);
            let norm = normalize(b, tmp);
            b.play(&norm, false);
            let (amt, pad) = tmp.split_at(flag);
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
    // A zero remainder requires denominator P, outside this prefix.
    // The folded seed has a different layout and keeps its own repair.
    let nonzero = deep && r.len() + 256 - n == z.len();
    // Below the direct close threshold the parked numerator leaves
    // exactly the opening workspace clean. Pair that reciprocal's
    // predicates through the lift. The dirty r loan is restored by
    // every arithmetic primitive and contributes to no predicate.
    let mut original = None;
    let mut open = |b: &mut B| {
        if deep && ws.len() < DIRECT_CLOSE {
            b.begin();
            b.play(&reciprocal, false);
            original = Some(b.play_product_pair(false, r));
        } else {
            b.play(&reciprocal, false);
        }
    };
    let mut result = vec![];
    if let Some(m) = repair {
        open(b);
        b.begin();
        lift_y(b);
        // The reciprocal is restored before reversing this lift.
        let (scaled, lift_pair) = if deep {
            (vec![], Some(b.play_staged_pair(false)))
        } else {
            let rec = b.end();
            b.play(&rec, false);
            (rec, None)
        };
        let mut im = Vec::new();
        release(b, inv, &mut im);
        if !deep { release(b, &ws[flag..=flag], &mut im); }
        b.stage_words = true;
        b.begin();
        negate(b, y, sign, w, &[r, u].concat());
        super::product_impl(b, &z, r, &y[..n], work, None, nonzero);
        b.stage_words = saved;
        let pair = b.play_staged_pair(false);
        super::product_phase_bits(b, r, &z, n, n, m, work);
        b.undo_staged_pair(pair);
        b.play(&reciprocal, false);
        for (q, m) in im {
            b.z_if(q, m);
        }
        if let Some(pair) = lift_pair {
            b.undo_staged_pair(pair);
        } else {
            b.play(&scaled, true);
        }
    } else {
        result = b.fresh_bits(n);
        super::product_impl(b, &z, r, &y[..n], work, Some(&result), nonzero);
        for (&a, &t) in low.iter().zip(y) {
            b.swap(a, t);
        }
        negate(b, y, sign, w, &[r, u].concat());
        open(b);
        lift_y(b);
    }
    // Park the odd lift during reciprocal erasure.
    if deep {
        if ws.len() >= DIRECT_CLOSE {
            quotient(b, r, prev, &scratch, y);
            b.begin();
            let norm = normalize(b, &scratch[..scratch.len()-1]);
            b.play(&norm, false);
            stack::odd_reciprocal(b, u, inv, &ws[SHIFT_BITS..], y);
            ge_probe_pool(b, &u[1..], inv, ws[SHIFT_BITS], None, ws[SHIFT_BITS+1], &ws[SHIFT_BITS+2..], y);
            b.x(ws[SHIFT_BITS]);
            b.play(&norm, true);
            let close = b.end();
            b.play(&close, true);
        } else {
            // Absorb the odd lift into the short numerator. Modulo v,
            // (r-Cq) + 2^256 q = 0. The h-bit gap can be traversed by
            // modular doubling, then ordinary packed division leaves
            // h clean remainder wires for the reciprocal adjoint.
            // Assume r >= C*v so the subtraction fits. The sizing
            // audit charges every smaller r, even if q would fit.
            short_quotient(b, r, u, prev, inv, &scratch, y);
            let norm = normalize(b, &scratch);
            b.play(&norm, false);
            let (amt, pad) = scratch.split_at(SHIFT_BITS);
            // The odd divisor is not read by the sparse correction.
            let pair = [pad[0], u[0]];
            let tight = pad.len() == 1;
            let pad = if tight { &pair[..] } else { pad };
            b.begin();
            if tight { b.x(u[0]); }
            for j in [0, 4, 6, 10, 32] {
                add_unsigned(b, &r[j..], prev, j != 6, pad[0], pad[1], &pad[2..], y);
            }
            if tight { b.x(u[0]); }
            let reduce = b.end();
            b.play(&reduce, false);
            let park = |b: &mut B, pad: &[Q]| {
                b.begin();
                let borrowed = pad[1] == u[0];
                if borrowed { b.x(u[0]); }
                double_gap(b, u, prev, pad, y);
                if borrowed {
                    b.x(u[0]);
                    divide_without_carry(b, x, u, y);
                } else {
                    divide_packed(b, x, u, pad[0], pad[1], &pad[2..], y);
                }
                for (&a, &d) in r.iter().zip(prev) {
                    b.swap(a, d);
                }
                b.end()
            };
            let entry = park(b, pad);
            b.play(&entry, false);
            b.play(&norm, true);
            b.undo_staged_pair(original.unwrap());
            b.play(&norm, false);
            // The erased reciprocal now supplies an entire carry
            // bank for unpacking and the 2-adic completion.
            let wide = [&scratch[SHIFT_BITS..], inv].concat();
            let exit = park(b, &wide);
            b.play(&exit, true);
            b.play(&reduce, true);
            complete_even(b, r, u, prev, amt, &wide, y);
            b.play(&norm, true);
        }
        // P = u*r_previous + r*previous, hence the completed quotient
        // q = -r/P satisfies q*previous = -1 mod u (including even u).
        // The measured cofactor was stored high bit first in the ring.
        let previous: Vec<_> = prev.iter().rev().copied().collect();
        for i in 0..h/2 { b.swap(prev[i], previous[i]); }
        stack::transpose(b, u, &previous, w, y);
        // Clear the uncentering sign, including the tie at u=2.
        ge_probe_pool(b, &[&w[1..2], &previous[..]].concat(), u,
                      w[0], None, w[2], &w[3..], y);
    } else {
        quotient(b, r, prev, &scratch, y);
        b.play(&reciprocal, true);
        for (&a, &t) in prev.iter().zip(inv) {
            b.swap(a, t);
        }
        lift(b, x, u, inv, ws, y);
        negate(b, x, sign, w, y);
        release(b, u, &mut dm);
        release(b, &[sign], &mut dm);
        b.play(prefix, false);
    }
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
    // Price the isolated seed below the supported point-add range.
    // This deliberately does not enable any additional EC dispatch.
    #[test]
    fn prefix_width_floor() {
        for cap in (673..=688).rev() {
            let d = 771 - cap;
            let h = crate::point_add::lehmer_pl::ratio_boundary(cap);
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
    fn signed_gap_rows() {
        let mut rng = Rng::new(710685);
        for h in [70, 82, 83] {
            for extra in [1, 2, 22, 90] {
                let mut b = B::new();
                let v = b.alloc_n(h);
                let x = b.alloc_n(h);
                let pad = b.alloc_n(extra);
                let dirty = b.alloc_n(256);
                if extra == 1 {
                    b.x(v[0]);
                    double_gap(&mut b, &v, &x, &[pad[0], v[0]], &dirty);
                    b.x(v[0]);
                } else {
                    double_gap(&mut b, &v, &x, &pad, &dirty);
                }
                b.flush_dependency();
                let mut init = vec![0; b.width() as usize];
                for wire in &dirty {
                    init[wire.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0..64 {
                    let odd = if lane == 0 { N::from(1) } else { rng.below(h) | N::from(1) };
                    let val = match lane % 5 {
                        0 => N::ZERO,
                        1 => odd - N::from(1),
                        _ => rng.below(h) % odd,
                    };
                    put(&mut init, &v, lane, odd);
                    put(&mut want, &v, lane, odd);
                    put(&mut init, &x, lane, val);
                    put(&mut want, &x, lane, (val << h) % odd);
                }
                let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
                assert_eq!(sim.phase, 0);
                assert!(sim.q == want, "h={h} extra={extra}");
            }
        }
    }

    #[test]
    fn odd_lift_roundtrip() {
        let mut rng = Rng::new(64688);
        for (h, extra) in [(62, 65), (82, 1), (82, 2), (83, 3)] {
            let mut b = B::new();
            let z = b.alloc_n(256);
            let v = b.alloc_n(h);
            let q = b.alloc_n(h);
            let inv = b.alloc_n(h);
            let amt = b.alloc_n(SHIFT_BITS);
            let work = b.alloc_n(extra);
            let dirty = b.alloc_n(256 - h);
            let top = b.alloc();
            short_quotient(&mut b, &z, &v, &q, &inv, &[&amt[..], &work, &[top]].concat(), &dirty);
            crate::point_add::lehmer_inv::v2_probe_pool(&mut b, &v, &amt, EVEN_LIMIT, None, work[0], &work[1..], &dirty);
            barrel_rot(&mut b, &v, &amt, true);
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
                let k = lane % (EVEN_LIMIT + 1);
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
                    put(state, &inv, lane, m);
                }
                put(&mut want, &amt, lane, N::from(k));
                put(&mut init, &v, lane, u);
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
