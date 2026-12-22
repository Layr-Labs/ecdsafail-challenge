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

// Compute z*(-1/p) modulo the odd part. For odd v each doubling
// is a permutation. Its reduction digit equals the resulting parity.
fn stream_quotient(b: &mut B, z: &[Q], v: &[Q], q: &[Q], inv: &[Q], w: &[Q], dirty: &[Q]) {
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
    complete_even_lim(b, z, v, q, amt, nc90_v2_lim(), w, dirty);
}

fn complete_even_lim(b: &mut B, z: &[Q], v: &[Q], q: &[Q], amt: &[Q], v2_lim: usize, w: &[Q], dirty: &[Q]) {
    let pad = &w[2..];
    b.begin();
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
    complete_low_lim(b, Some(z), v, q, amt, v2_lim, w, dirty);
    b.play(&divide, true);
}

// Lift an odd residue to v*2^amt. For the reciprocal of -p
// the missing low digits are known, since -p = C mod 2^31.
fn complete_low(b: &mut B, z: Option<&[Q]>, v: &[Q], q: &[Q], amt: &[Q], w: &[Q], dirty: &[Q]) {
    complete_low_lim(b, z, v, q, amt, nc90_v2_lim(), w, dirty);
}

fn complete_low_lim(b: &mut B, z: Option<&[Q]>, v: &[Q], q: &[Q], amt: &[Q], v2_lim: usize, w: &[Q], dirty: &[Q]) {
    use crate::point_add::lehmer_inv::ge_const_cubes_mcx;
    let (en, bit, pad) = (w[0], w[1], &w[2..]);
    let mut inv = 1u32;
    for _ in 0..5 { inv = inv.wrapping_mul(2u32.wrapping_sub((C as u32).wrapping_mul(inv))); }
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
    let (k, c, t, pad) = (w[0], w[1], w[2], &w[3..]);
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
    if std::env::var("NC90_SPARSE_FAST").map(|v| v != "0").unwrap_or(true) {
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
    packed_rows(b, &word, u, c, t, &w[3..], dirty, paired.then_some(false));
    for i in 0..256 {
        b.swap(word[i], word[i + u.len()]);
    }
}

// Transposition on an arbitrary unit returns -1/a. Its sign bit
// is recoverable from the high half of that residue.
fn transpose_unit(b: &mut B, v: &[Q], a: &[Q], w: &[Q], dirty: &[Q]) {
    if v.len() >= 116 && w.len() <= 26 && std::env::var("NC90_USE_TN").map(|v| v != "0").unwrap_or(true) {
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
    if h >= 116 { 18 } else if h >= 115 { 18 } else if h >= 114 { 20 } else if h >= 112 { 22 } else if h >= 109 { 23 } else { 21 }
}

fn transfer_ext_for(h: usize, bank_len: usize) -> usize {
    if h == 128 {
        if bank_len <= 29 {
            bank_len - 10 // 17@27, 18@28, 19@29 (ws=5)
        } else if bank_len <= 31 {
            19 // ws=6@30, ws=7@31
        } else if bank_len <= 34 {
            20 // ws=7..10
        } else {
            21 // ws>=11
        }
    } else {
        transfer_ext(h)
    }
}

pub(in crate::point_add) fn release_wires(b: &mut B, wires: &[Q], masks: &mut Vec<(Q, BitId)>) {
    release(b, wires, masks);
}

/// Symmetriepaar bridge helper: given coprime 128-bit `(num, den)` and clean `out(128)`,
/// computes `out = (p * num^{-1}) mod den` in-place leaving `num`, `den`, `bank`, `dirty` restored.
pub(in crate::point_add) fn build_bezout_prev_128(
    b: &mut B,
    num: &[Q],
    den: &[Q],
    out: &[Q],
    bank: &[Q],
    dirty: &[Q],
) {
    let h = 128usize;
    assert_eq!((num.len(), den.len(), out.len()), (h, h, h));
    assert!(bank.len() >= 32, "build_bezout_prev_128 currently requires bank >= 32 (Q >= 673), got {}", bank.len());
    let ext_len = transfer_ext_for(h, bank.len());
    let (amt, tmp) = bank.split_at(5);
    let (ext, ws) = tmp.split_at(ext_len);
    assert!(ws.len() >= 7);
    let v2_lim = nc90_v2_lim().min(ext_len);
    let packed = [num, ext].concat();
    let rem = &packed[..h];
    let spare = [out, ws].concat();

    // 1. Normalize den -> v_den (odd)
    b.begin();
    crate::point_add::lehmer_inv::v2_probe_pool(b, den, amt, v2_lim, None, ws[0], &ws[1..], dirty);
    barrel_rot(b, den, amt, true);
    let norm = b.end();
    b.play(&norm, false);

    // 2. Pack (num % v_den, num / v_den) into [rem, ext]
    b.begin();
    packed_rows(b, &packed, den, ws[0], ws[1], &ws[2..], dirty, None);
    let pack = b.end();
    b.play(&pack, false);

    // 3. Invert rem = num % v_den -> +num^{-1} mod v_den using wide spare (>= 135 Q)
    transpose_unit(b, den, rem, &spare, dirty);
    complement_unit(b, den, rem, &spare, dirty);

    // 4. Compute out = (p * num^{-1}) mod v_den while rem is untouched (< v_den)
    times_prime(b, den, out, rem, ws, dirty);

    // 5. Lend ext[1..] into out's unused top clz(v_den) zero wires (out < v_den, and tr1_undo never touches out!)
    let loan = ext.len() - 1;
    let leading: Vec<_> = den.iter().rev().take(loan).copied().collect();
    let slots: Vec<_> = ext[1..].iter().chain(out.iter().rev().take(loan)).copied().collect();
    b.begin();
    b.begin();
    let clz = &ws[..5];
    crate::point_add::lehmer_inv::v2_probe_pool(b, &leading, clz, loan, None, ws[5], &ws[6..], dirty);
    let count = b.end();
    b.play(&count, false);
    barrel_rot(b, &slots, clz, true);
    b.play(&count, true);
    let lend = b.end();
    b.play(&lend, false);

    // 6. Undo +num^{-1} mod v_den -> num % v_den using bank_free = [ws, ext[1..]] (>= 26 Q)
    let bank_free = [ws, &ext[1..]].concat();
    complement_unit(b, den, rem, &bank_free, dirty);
    transpose_unit(b, den, rem, &bank_free, dirty);

    // 7. Restore out & ext, then undo pack to restore num and free ext
    b.play(&lend, true);
    b.play(&pack, true);

    // 8. Lift out from mod v_den to mod den = v_den * 2^amt via Hensel (-C)/(num|1) mod 2^v2_lim
    let t_buf = &ext[..v2_lim];
    b.begin();
    let neg_c = 0u64.wrapping_sub(C);
    for i in 0..v2_lim {
        if (neg_c >> i) & 1 != 0 {
            b.x(t_buf[i]);
        }
    }
    for i in 0..v2_lim - 1 {
        let rem_len = v2_lim - 1 - i;
        if rem_len == 1 {
            b.ccx(t_buf[i], num[1], t_buf[v2_lim - 1]);
        } else {
            csub_fast(b, t_buf[i], &t_buf[i + 1..v2_lim], &num[1..1 + rem_len], rem_len, ws[0], ws[1], &ws[2..], dirty);
        }
    }
    let hensel = b.end();
    b.play(&hensel, false);
    complete_low_lim(b, Some(t_buf), den, out, amt, v2_lim, ws, dirty);
    b.play(&hensel, true);
    b.play(&norm, true);
}

pub(in crate::point_add) fn transfer_product_128(
    b: &mut B,
    x: &[Q],
    y: &[Q],
    pool: &[Q],
    repair: Option<&[BitId]>,
) -> Vec<BitId> {
    transfer_product_inner(b, x, y, pool, Some(128), repair)
}

fn transfer_product(
    b: &mut B,
    x: &[Q],
    y: &[Q],
    pool: &[Q],
    repair: Option<&[BitId]>,
) -> Vec<BitId> {
    transfer_product_inner(b, x, y, pool, None, repair)
}

fn transfer_product_inner(
    b: &mut B,
    x: &[Q],
    y: &[Q],
    pool: &[Q],
    h_override: Option<usize>,
    repair: Option<&[BitId]>,
) -> Vec<BitId> {
    let h = h_override.unwrap_or_else(|| 256 - (pool.len() - 3));
    let n = 256 - h;
    let (r, prev) = x.split_at(n);
    let previous: Vec<_> = prev.iter().rev().copied().collect();
    let sign = pool[0];
    let (v, bank) = pool[1..].split_at(h);
    let free = [&previous[..], bank].concat();
    let (low, work) = free.split_at(n);
    let z = [low, &y[n..]].concat();
    let inv = &previous[..];
    let (amt, tmp) = bank.split_at(5);
    let (ext, ws) = tmp.split_at(transfer_ext_for(h, bank.len()));
    let packed = [r, ext].concat();
    let rem = &packed[..h];
    let spare = [inv, ws].concat();
    let all = tmp;

    // At the smallest banks restore u while forming -1/p.
    // At h=113 erase the centering sign inside transpose_unit so
    // all five workspace bits are available to both normalizations.
    let full = if h == 128 { bank.len() < 44 } else { h >= 109 };
    let compact = if h == 128 { ws.len() < 7 } else { h >= 113 };
    let v2_lim = nc90_v2_lim().min(ext.len());
    let scratch = &ws[usize::from(full && !compact)..];
    let tp0 = b.tof;
    b.begin();
    crate::point_add::lehmer_inv::v2_probe_pool(b, v, amt, v2_lim, None, scratch[0], &scratch[1..], r);
    barrel_rot(b, v, amt, true);
    let norm = b.end();
    b.play(&norm, false);
    b.begin();
    divide_packed(b, &[&previous, ext].concat(), v, ws[0], ws[1], &ws[2..], y);
    let split = b.end();
    b.play(&split, false);
    let mut high_masks = vec![];
    release(b, ext, &mut high_masks);
    b.begin();
    packed_rows(b, &packed, v, ws[0], ws[1], &ws[2..], y, Some(false));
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
    if compact && ws.len() == 3 && loan > 7 {
        let mut off = 0usize;
        while off < loan {
            let chunk = (loan - off).min(7);
            b.begin();
            if off == 0 {
                stack::zero_count(b, &leading[..chunk], &ws[..3], y);
            } else {
                for &q in &leading[..off + chunk] { b.x(q); }
                for i in 1..=chunk {
                    let top = (i.trailing_zeros() as usize).min(2);
                    for j in 0..top { b.cx(ws[top], ws[j]); }
                    mcx_dirty(b, &leading[..off + i], ws[top], y);
                    for j in 0..top { b.cx(ws[top], ws[j]); }
                }
                for &q in &leading[..off + chunk] { b.x(q); }
            }
            let cnt = b.end();
            b.play(&cnt, false);
            barrel_rot(b, &slots, &ws[..3], true);
            b.play(&cnt, true);
            off += chunk;
        }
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
            let mpool = [&ws[1..], &ext[1..]].concat();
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
        complete_low_lim(b, None, v, inv, amt, v2_lim, &[&ws[1..], &ext[1..]].concat(), y);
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
    let offset = b.end();
    if repair.is_none() {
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
    let w = &ws[usize::from(!compact)..];
    // The seed is already live here. Undo the valuation to lend its
    // five wires to the alignment, leaving the reciprocal sign alone.
    // D = u << clz(u) has its high bit set. The high h-1 bits of y
    // are less than D, so a single extension holds the packed quotient.
    // D is a multiple of v, hence the low h bits suffice for the stream.
    let (&top, rest) = w.split_last().unwrap();
    let space = [amt, rest].concat();
    let red_clz = std::env::var("NC90_RED_CLZ").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(31).clamp(7, h - 1);
    let cnt_bits = red_clz.ilog2() as usize + 1;
    let (count, pad) = space.split_at(cnt_bits);
    let loan = [inv, &packed[h..]].concat();
    b.begin();
    crate::point_add::lehmer_inv::v2_probe_pool(b, v, amt, v2_lim, None, rest[0], &rest[1..], &loan);
    barrel_rot(b, v, amt, true);
    let normalize = b.end();
    b.begin();
    b.play(&normalize, true);
    b.begin();
    let high: Vec<_> = v.iter().rev().copied().collect();
    crate::point_add::lehmer_inv::v2_probe_pool(b, &high, count, red_clz, None, pad[0], &pad[1..], &loan);
    barrel_rot(b, v, count, false);
    let align = b.end();
    b.play(&align, false);
    packed_rows(b, &[y, &[top]].concat(), v, pad[0], pad[1], &pad[2..], &loan, Some(false));
    b.play(&align, true);
    b.play(&normalize, false);
    let reduce = b.end();
    b.play(&reduce, false);
    // Cancel only h doublings of the seed, exactly matching the
    // number of Horner steps on the reduced input.
    b.begin();
    double_run(b, v, rem, rest, &loan, h);
    let doubles = b.end();
    b.play(&doubles, true);
    stream_quotient(b, &y[..h], v, rem, inv, rest, &packed[h..]);
    b.play(&reduce, true);
    sparse_rows(b, y, v, rem, w, &[inv, &packed[h..]].concat(), repair.is_some());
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
        release(b, &ws[..1], &mut masks);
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
    complete_even_lim(b, r, v, &previous, amt, v2_lim, all, y);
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
        scale_sign_lim(b, y, sign, v, bank, r, v2_lim);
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
    scale_sign_lim(b, y, sign, v, bank, r, nc90_v2_lim());
}

fn scale_sign_lim(b: &mut B, y: &[Q], sign: Q, v: &[Q], bank: &[Q], r: &[Q], v2_lim: usize) {
    use crate::point_add::lehmer_inv::{ge_const_cubes_mcx, v2_probe_pool};
    let (amt, w) = bank.split_at(5);
    let dirty = [r, v].concat();
    b.begin();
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

    #[test]
    fn sym_pair_bezout_prev_64() {
        use crate::point_add::lehmer_pl::{set_lehmer_outer_q_cap, set_lehmer_q_cap};
        let mut rng = Rng::new(20261221);
        let mut samples = Vec::new();
        for _ in 0..64 {
            let x = rng.below(256) % p();
            let (mut r0, mut r1) = (p(), x);
            let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
            let lim = N::from(1u64) << 128usize;
            while t1 < lim {
                let q = r0 / r1;
                let r2 = r0 - q * r1;
                let t2 = t0 + q * t1;
                if t2 >= lim {
                    break;
                }
                r0 = r1;
                r1 = r2;
                t0 = t1;
                t1 = t2;
            }
            samples.push((r1, t0, t1));
        }
        // 0) Test standalone transpose_unit at h=128 for banks 26, 27, 32, 33, 43, 134
        for bank_len in [134usize, 43, 33, 32, 27, 26] {
            set_lehmer_outer_q_cap(668);
            set_lehmer_q_cap(668);
            let mut b = B::new();
            let v = b.alloc_n(128);
            let a = b.alloc_n(128);
            let bank = b.alloc_n(bank_len);
            let dirty = b.alloc_n(256);
            transpose_unit(&mut b, &v, &a, &bank, &dirty);
            b.flush_dependency();
            let mut init = vec![0u64; b.width() as usize];
            for q in &dirty { init[q.0 as usize] = rng.next(); }
            let mut want = init.clone();
            for (lane, &(r, _pu, u)) in samples.iter().enumerate() {
                let (nv, dv) = if lane % 2 == 0 { (u, r) } else { (r, u) };
                let av = nv % dv;
                let inv_a = dv - av.inv_mod(dv).unwrap();
                put(&mut init, &v, lane, dv);
                put(&mut init, &a, lane, av);
                put(&mut want, &v, lane, dv);
                put(&mut want, &a, lane, inv_a);
            }
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            let mut bad_q = 0u64;
            for (&g, &w) in sim.q.iter().zip(&want) { bad_q |= g ^ w; }
            eprintln!("TR128 bank={bank_len:3} T={} phase={:#x} bad_q={:#x}", b.tof, sim.phase, bad_q);
        }
        // 1) Test build_bezout_prev_128 at cap=684, 678, 674, 673
        for cap in [684usize, 678, 674, 673] {
            set_lehmer_outer_q_cap(cap);
            set_lehmer_q_cap(cap);
            let bank_len = cap - 641;
            let mut b = B::new();
            let num = b.alloc_n(128);
            let den = b.alloc_n(128);
            let out = b.alloc_n(128);
            let bank = b.alloc_n(bank_len);
            let dirty = b.alloc_n(256);
            build_bezout_prev_128(&mut b, &num, &den, &out, &bank, &dirty);
            b.flush_dependency();
            assert_eq!(b.width() as usize, cap - 1);
            for op in &b.ops {
                op.try_validate().unwrap();
            }
            let mut init = vec![0u64; b.width() as usize];
            for q in &dirty {
                init[q.0 as usize] = rng.next();
            }
            let mut want = init.clone();
            for (lane, &(r, _pu, u)) in samples.iter().enumerate() {
                let (nv, dv) = if lane % 2 == 0 { (u, r) } else { (r, u) };
                let inv_n = (nv % dv).inv_mod(dv).unwrap();
                let pv = ((p() % dv) * inv_n) % dv;
                put(&mut init, &num, lane, nv);
                put(&mut init, &den, lane, dv);
                put(&mut want, &num, lane, nv);
                put(&mut want, &den, lane, dv);
                put(&mut want, &out, lane, pv);
            }
            let sim = run(&b.ops, init.len(), &|q| q.copy_from_slice(&init));
            let mut bad_num = 0u64; let mut bad_den = 0u64; let mut bad_out = 0u64; let mut bad_anc = 0u64;
            for &q in &num { bad_num |= sim.q[q.0 as usize] ^ want[q.0 as usize]; }
            for &q in &den { bad_den |= sim.q[q.0 as usize] ^ want[q.0 as usize]; }
            for &q in &out { bad_out |= sim.q[q.0 as usize] ^ want[q.0 as usize]; }
            for &q in &bank { bad_anc |= sim.q[q.0 as usize] ^ want[q.0 as usize]; }
            eprintln!("BEZ128 cap={cap} bank={bank_len} T={} exp={:.0} phase={:#x} bad_num={:#x} bad_den={:#x} bad_out={:#x} bad_anc={:#x}",
                b.tof, b.tof as f64 - b.map_conditional_tof as f64 / 2.0,
                sim.phase, bad_num, bad_den, bad_out, bad_anc);
            assert_eq!(sim.phase, 0, "BEZ128 cap={cap} phase");
            assert_eq!(bad_num | bad_den | bad_out | bad_anc, 0, "BEZ128 cap={cap} value/anc");
        }
    }
}
