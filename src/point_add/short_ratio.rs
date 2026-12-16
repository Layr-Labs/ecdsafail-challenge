//! Reversible short rational representatives for the two-control product.
use crate::circuit::QubitId as Q;
use crate::point_add::{
    lehmer_pl::tail_band,
    arith::cswap_regs,
    builder::B,
    frogdrop::inc_mixed,
    frogdrop_sched::{p, N},
    lehmer_inv::{add_unsigned, cadd_fast, csub_fast, ge_probe_pool, nz_probe_pool},
    modp_frogdrop::C,
};

fn copy(b: &mut B, src: &[Q], dst: &[Q]) {
    for (&s, &t) in src.iter().zip(dst) {
        b.cx(s, t);
    }
}

fn reflect(b: &mut B, g: Q, a: &[Q], offset: usize) {
    for i in 0..a.len() {
        let j = (offset + a.len() - i) % a.len();
        if i < j { b.cswap(g, a[i], a[j]); }
    }
}

fn shift(b: &mut B, g: Q, a: &[Q], right: bool) {
    for j in 1..a.len() {
        let i = if right { j } else { a.len() - j };
        b.cswap(g, a[i - 1], a[i]);
    }
}

// At fixed tick count retain only the componentwise minimal pairs
// of consecutive continuants. The transition (p,t) -> (t,p+q*t) is
// monotone and q costs 2*floor(log2(q))+1, so it suffices to visit the
// smallest digit of each bit length. The first denominator to attain
// 2^h is excluded by the odd midpoint bound below.
fn continuant_ticks(h: usize) -> usize {
    let limit = 1usize << h;
    let upper = (5 * h + 2) / 2;
    let mut levels = vec![vec![(0usize, 1usize)]];
    let mut longest = 0;
    for cost in 1..=upper {
        let mut pairs = Vec::new();
        for j in 0..h.min(cost.div_ceil(2)) {
            for &(p, t) in &levels[cost - 1 - 2 * j] {
                let next = p + (t << j);
                if next < limit { pairs.push((t, next)); }
            }
        }
        pairs.sort_unstable();
        let mut least = limit;
        pairs.retain(|&(_, t)| {
            let take = t < least;
            least = least.min(t);
            take
        });
        if !pairs.is_empty() { longest = cost; }
        levels.push(pairs);
    }
    longest
}

// A=2^(2h). Round A*x/2^256 to the midpoint of its two-unit
// bin, an odd B. Stop at the first remainder below 2^h. At every
// quotient boundary a*v + r*u = A. Since gcd(A,B)=1 a divisor
// r >= 2^h cannot divide a, so the next v is strictly below 2^h
// even at equality. The final residual divided by A is < 2^-h.
// The rounding error times v is also < 2^-h, including the change
// of radix to p: |B-A*x/p| <= 1 + A*C/p < 1 + 2^-h for h<=25.
// Thus the signed numerator fits 257-h bits, as the seed requires.
fn denominator(b: &mut B, x: &[Q], out: &[Q], pool: &[Q], dirty: &[Q]) {
    let h = out.len();
    let m = 2 * h;
    // A quotient q costs 2 floor(log2 q)+1 ticks. The potential
    // v + 8u/25 grows by at least 2^(ticks/2.5) per quotient.
    // Its ratio is (q+8/25+t)/(1+8t/25), t=u/v in [0,1].
    // Check the endpoints for q=1,2,4,8. Doubling q>=8 then
    // multiplies both endpoint ratios by more than 2^(2/2.5).
    // The final potential is below 1.32 * 2^h.
    let ticks = if tail_band() { continuant_ticks(h) } else { (5 * h + 2) / 2 };
    let (path, rest) = pool.split_at(2 * ticks + ticks.div_ceil(3));
    let (extra, rest) = rest.split_at(2);
    let (a, w) = rest.split_at(m + 1);
    let private = tail_band() && w.len() >= m + 1 + 5 + 2*h + 8;
    let (private_r, w) = w.split_at(if private { m - 1 } else { 0 });
    let input = &x[257 - m..];
    let r = [&w[..1], if private { private_r } else { input }, &w[1..2]].concat();
    let (depth, w) = w[2..].split_at(5);
    let c = w[0];
    let move_pair = |b: &mut B, a: &[Q], r: &[Q], code: &[Q], w: &[Q], coeff: bool, trial_done: bool| {
        let (c, t, g, work) = (w[0], w[1], w[2], &w[3..]);
        let (bit, down, swap) = (code[0], code[1], code[2]);
        if !trial_done {
            b.and_c(bit, down, g);
            if coeff {
                cadd_fast(b, g, a, r, a.len(), c, t, work, dirty);
            } else {
                csub_fast(b, g, a, r, a.len(), c, t, work, dirty);
            }
            b.and_u(bit, down, g);
        }
        b.x(down);
        b.and_c(bit, down, g);
        b.x(down);
        if tail_band() {
            // An ascent and a nonterminal descent are disjoint.
            // Rotations by +/-1 share the first reflection i -> -i.
            // The second is i -> 1-i or i -> -1-i, respectively.
            b.cx(down, g);
            b.cx(swap, g);
            reflect(b, g, r, 0);
            b.cx(swap, g);
            b.cx(down, g);
            reflect(b, g, r, 1);
        } else {
            shift(b, g, r, false);
        }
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
        if tail_band() {
            reflect(b, g, r, r.len() - 1);
        } else {
            shift(b, g, r, true);
        }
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
            for (pair, &q) in p[3..].chunks(2).zip(extra) {
                codes.push(vec![pair[0], pair[1], q]);
            }
            codes
        })
        .collect();
    // At tick i let j completed ticks precede the current quotient,
    // with k ascents and l descents so far. At least k-l ticks remain,
    // hence j+2l >= 2i-ticks. The potential above bounds the starting
    // dividend by 1.32*A*2^(-2j/5). After l>=1 descents the residual
    // and shifted divisor are each below twice that bound times 2^-l.
    // On a frozen path r < 2^h, so the truncated enable is still zero
    // and no operation touches the possibly larger parked dividend.
    let span = |i: usize| (m + 2 - 2 * (2*i).saturating_sub(ticks) / 5)
        .clamp(h + 1, m + 1);
    let mut tick = 0;
    b.begin();
    if private { copy(b, input, private_r); }
    b.x(a[m]);
    b.x(r[0]);
    for (index, group) in groups.iter().enumerate() {
        // Later codes are still clean when the decision is made. The
        // move is undone separately with the permanent bank only.
        let bank = [w, &path[((index+1)*7).min(path.len())..]].concat();
        let work = &bank[1..];
        for code in group {
            let (bit, down, swap) = (code[0], code[1], code[2]);
            let n = span(tick);
            tick += 1;
            let (a, r) = (&a[..n], &r[..n]);
            nz_probe_pool(b, &r[h..], down, None, work, dirty);
            ge_probe_pool(b, &a[1..], r, bit, Some(down), c, work, dirty);
            b.cx(bit, down);
            // On descent the ascent flag is zero. The gated one-bit
            // quotient can write its decision there and use the same
            // carry chain for subtraction. On ascent its gate is off,
            // preserving both the dividend and the existing one.
            let trial = tail_band() && bank.len() >= 3;
            if trial {
                crate::point_add::lehmer_inv::div_in_place(b, a, r, &code[..1], Some(down),
                                                c, bank[1], &bank[2..], dirty);
            } else {
                ge_probe_pool(b, a, r, bit, Some(down), c, work, dirty);
            }
            nz_probe_pool(b, depth, swap, Some(down), work, dirty);
            b.cx(down, swap);
            move_pair(b, a, r, code, &bank, false, trial);
        }
        for i in (1..group.len()).rev() {
            pack(b, &group[i - 1], &group[i], c);
        }
    }
    // A private copy permits the two final residuals and depth to
    // retire with the path. They stay live through the coefficient walk.
    let trace = if private {
        tick = 0;
        b.end_fresh_word(&[path, a, &r, depth].concat())
    } else {
        // Restore the high input slice while retaining the shift history.
        for group in groups.iter().rev() {
            b.begin();
            for i in (1..group.len()).rev() {
                pack(b, &group[i - 1], &group[i], c);
            }
            let codec = b.end();
            b.play(&codec, true);
            for code in group.iter().rev() {
                b.begin();
                tick -= 1;
                let n = span(tick);
                move_pair(b, &a[..n], &r[..n], code, w, false, false);
                let back = b.end();
                b.play(&back, true);
            }
            b.play(&codec, false);
        }
        b.x(a[m]);
        b.x(r[0]);
        // The moves above restore both operands and depth. Only the
        // compressed path needs a mask until its dual regeneration.
        b.end_fresh_word(path)
    };
    b.play(&trace, false);
    let rest = if private { w } else { rest };
    let (u, w) = rest.split_at(h);
    let (v, w) = w.split_at(h);
    b.begin();
    b.x(v[0]);
    for group in &groups {
        b.begin();
        for i in (1..group.len()).rev() {
            pack(b, &group[i - 1], &group[i], w[0]);
        }
        let codec = b.end();
        b.play(&codec, true);
        for code in group {
            // Only one of doubling or addition can occur in a tick.
            // The coefficient sum starts at one and at most doubles.
            let n = (tick+2).min(h);
            tick += 1;
            move_pair(b, &u[..n], &v[..n], code, w, true, false);
        }
        b.play(&codec, false);
    }
    let coeff = b.end_fresh_word(&[u, v].concat());
    b.play(&coeff, false);
    copy(b, v, out);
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
    let n = u.len();
    let steps = word.len() - n;
    assert!(steps != 0);
    for i in (0..steps).rev() {
        let (low, hi) = word[i..].split_at(n);
        if i + 1 == steps {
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

// Compute floor(p/2) mod u from r = 2^63 mod u. Two squares
// give 2^127 and 2^255 by doubling each result. For the final
// reduction add 2^32*u before subtracting floor(C/2)+1, keeping
// the dividend nonnegative and below 2^33*u even at u=1.
fn square_modulus(b: &mut B, u: &[Q], dst: &[Q], bank: &[Q], dirty: &[Q]) {
    let n = u.len();
    let (r, bank) = bank.split_at(n);
    let (s, bank) = bank.split_at(n);
    let (word, bank) = bank.split_at(n + 64);
    let (c, t, work) = (bank[0], bank[1], &bank[2..]);
    b.begin();
    b.x(word[63]);
    divide_packed(b, word, u, c, t, work, dirty);
    let start = b.end();
    b.begin();
    b.play(&start, false);
    copy(b, &word[..n], r);
    b.play(&start, true);
    let square = |b: &mut B, x: &[Q], final_step: bool| {
        let (z, spare) = word.split_at(n + if final_step { 33 } else { n + 1 });
        let pool = [work, spare].concat();
        let (zero, pool) = pool.split_first().unwrap();
        copy(b, x, &z[1+n..]);
        nz_probe_pool(b, x, *zero, None, pool, dirty);
        b.x(*zero);
        b.cx(*zero, x[0]);
        b.begin();
        divide_packed(b, &z[1..1+2*n], x, c, t, pool, dirty);
        let mul = b.end();
        b.play(&mul, true);
        b.cx(*zero, x[0]);
        b.x(*zero);
        nz_probe_pool(b, x, *zero, None, pool, dirty);
        if final_step {
            add_unsigned(b, &z[32..], u, false, c, t, pool, dirty);
            let (constant, rest) = pool.split_at(32);
            for i in 0..32 {
                if (C / 2 + 1) >> i & 1 != 0 { b.x(constant[i]); }
            }
            add_unsigned(b, z, constant, true, c, t, rest, dirty);
            for i in 0..32 {
                if (C / 2 + 1) >> i & 1 != 0 { b.x(constant[i]); }
            }
        }
        divide_packed(b, z, u, c, t, pool, dirty);
    };
    b.begin();
    square(b, r, false);
    let step = b.end();
    b.play(&step, false);
    copy(b, &word[..n], s);
    b.play(&step, true);
    let load = b.end_fresh_word(&[r,s].concat());
    b.play(&load, false);
    b.begin();
    square(b, s, true);
    let finish = b.end();
    b.play(&finish, false);
    copy(b, &word[..n], &dst[1..]);
    b.play(&finish, true);
    b.play(&load, true);
    b.x(dst[0]);
}

// B = p mod (2u) is odd even for an even denominator. Reduce the
// 255 high bits of p in three chunks, retaining two short remainders.
fn modulus(b: &mut B, u: &[Q], dst: &[Q], pool: &[Q], dirty: &[Q]) {
    let n = u.len();
    if tail_band() && n >= 17 { return square_modulus(b,u,dst,pool,dirty); }
    let (hi, rest) = pool.split_at(n);
    let (mid, w) = rest.split_at(n);
    let reduce = |b: &mut B, at: usize, len: usize, high: &[Q], target: &[Q], bank: &[Q]| {
        let (v, w) = bank.split_at(len + n - high.len());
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
    // During the top reduction mid is still free. The initial zero
    // extension costs n wires, so all three reductions can use the
    // same length without squeezing the top ripple. Retire both
    // remainders together on a paired traversal.
    b.begin();
    reduce(b, 171, 85, &[], hi, rest);
    reduce(b, 86, 85, hi, mid, w);
    let load = b.end_fresh_word(&[hi, mid].concat());
    b.play(&load, false);
    reduce(b, 1, 85, mid, &dst[1..], w);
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
    // The permuted table is private and depends only on u. The paired
    // traversal can measure all eight entries after copying the selected
    // one, then repair their phases at the matching read on the return.
    let read = if tail_band() && n >= 10 { b.end_fresh_word(table) } else { b.end() };
    b.play(&read, false);
    copy(b, &table[..n], out);
    b.play(&read, true);
}

// -1/p mod u. Run binary gcd on (u,B), always keeping the second
// operand odd. Each tick drops the total bit length by at least one
// until we reach (0,1). Then replay the same choices on coefficients
// modulo B. If beta*u = 1 mod B, (beta*u - 1)/B is the answer.
fn reciprocal(b: &mut B, u: &[Q], out: &[Q], pool: &[Q], dirty: &[Q]) {
    if u.len() <= 16 || (tail_band() && u.len() == 17) {
        return lookup(b, u, out, pool);
    }
    use crate::point_add::lehmer_inv::div_odd_fast;
    let n = u.len();
    let (m, w) = pool.split_at(n + 1);
    b.begin();
    modulus(b, u, m, w, dirty);
    let load = b.end_fresh_word(m);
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
    for (index, pair) in history.chunks(2).enumerate() {
        let bank = [work, &history[(2*index + pair.len())..]].concat();
        let work = &bank[..];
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
    let trace = b.end_fresh_word(history);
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
    let coeff = b.end_fresh_word(&[a, d].concat());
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
    let (hi, w) = w.split_at(n);
    let (prod, w) = w.split_at(2 * n);
    let (c, t, work) = (w[0], w[1], &w[2..]);
    b.begin();
    let ext = [z, hi].concat();
    divide_packed(b, &ext, u, c, t, work, dirty);
    if tail_band() {
        // Use exact reverse division for (z mod u) * inv. For u=1
        // both factors are zero. Substitute one for the zero divisor
        // on this branch only, preserving the zero product.
        let (nz, bank) = work.split_first().unwrap();
        nz_probe_pool(b, &u[1..], *nz, None, bank, dirty);
        b.x(*nz);
        b.cx(*nz, inv[0]);
        copy(b, &ext[..n], &prod[n..]);
        b.begin();
        divide_packed(b, prod, inv, c, t, bank, dirty);
        let reverse = b.end();
        b.play(&reverse, true);
        b.cx(*nz, inv[0]);
        b.x(*nz);
        nz_probe_pool(b, &u[1..], *nz, None, bank, dirty);
    } else {
        for (i, &bit) in inv.iter().enumerate() {
            cadd_fast(b, bit, &prod[i..], &ext[..n], n, c, t, work, dirty);
        }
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
    let (small, work) = w.split_at(n + 33);
    let ext = [z, &[k]].concat();
    let scaled = |b: &mut B, plus: bool| {
        if tail_band() {
            // q < u < 2^n, so q+1 also fits. The shift by 32 and
            // the signed expansion 977=1024-64+16+1 are exact even
            // when the limbs overlap. No propagation past n+10 is
            // needed until the high term is added.
            if plus {
                b.x(work[0]);
                inc_mixed(b, work[0], q, &work[1..], dirty);
                b.x(work[0]);
            }
            for (i, &wire) in q.iter().enumerate() { b.cx(wire, small[i]); }
            for shift in [4, 10, 6] {
                add_unsigned(b, &small[shift..n+10], q, shift == 6, c, t, work, dirty);
            }
            if n <= 22 {
                copy(b, q, &small[32..32+n]);
            } else {
                add_unsigned(b, &small[32..], q, false, c, t, work, dirty);
            }
            return;
        }
        if plus {
            for i in 0..33 {
                if C >> i & 1 != 0 {
                    b.x(small[i]);
                }
            }
        }
        for i in [0, 4, 6, 7, 8, 9, 32] {
            add_unsigned(b, &small[i..], q, false, c, t, work, dirty);
        }
    };
    b.begin();
    scaled(b, false);
    let scale = b.end();
    b.play(&scale, false);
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
    if tail_band() {
        // The carry of z + small is [~z < small].
        for &bit in z { b.x(bit); }
        ge_probe_pool(b, z, small, k, None, c, work, dirty);
        b.x(k);
        for &bit in z { b.x(bit); }
    } else {
        add_unsigned(b, &ext, small, false, c, t, work, dirty);
        add_unsigned(b, z, small, true, c, t, work, dirty);
    }
    b.play(&scale, true);
    let word = [z, q].concat();
    divide_packed(b, &word, u, c, t, work, dirty);
    for i in 0..256 {
        b.swap(word[i], word[i + n]);
    }
}

// D*r fits in n+d bits. Undo the packed division starting at its
// exact exit (zero remainder below the d quotient bits). This works
// even for even r and does not require locating its first set bit.
pub(super) fn seed(b: &mut B, z: &[Q], r: &[Q], d: usize, work: &[Q], dirty: &[Q]) {
    let n = r.len();
    assert_eq!(n + d, z.len());
    assert!(d <= n);
    for i in 0..d { b.swap(z[i], z[n+i]); }
    b.begin();
    divide_packed(b, z, r, work[0], work[1], &work[2..], dirty);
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
    let n = measured - if repair.is_some() { 2 } else { 0 };
    let d = 256 - n;
    let (u, w) = pool.split_at(d + 1);
    let (sign, w2) = (w[0], &w[1..]);
    let (r, top) = x.split_at(n);
    let free = [w2, top].concat();
    let (low, work) = free.split_at(n);
    let z = [low, &y[n..]].concat();
    let (inv, ws) = w.split_at(u.len());
    let (q, tmp) = ws.split_at(u.len());
    let pack_sign = |b: &mut B| {
        b.cx(x[255], sign);
        negate(b, x, sign, w2, y);
        negate(b, y, sign, &free, &[r, u].concat());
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
        // x is restored before the dual traversal. Both the denominator
        // and reciprocal use the changing payload only as dirty scratch.
        let prev = b.stage_words;
        b.stage_words = true;
        b.begin();
        denominator(b, x, u, w, y);
        let denom = b.play_product_pair(false, y);
        b.stage_words = prev;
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
        b.stage_words = true;
        b.begin();
        reciprocal(b, u, inv, ws, x);
        let inverse = b.play_product_pair(false, x);
        b.stage_words = prev;
        lift_quotient(b, x, u, q, inv, tmp, y);
        for (&wire, &bit) in q.iter().zip(&masks) {
            b.z_if(wire, bit);
        }
        b.play(&unscale, false);
        lift_quotient(b, y, u, q, inv, tmp, x);
        lift(b, y, u, q, tmp, x);
        b.undo_staged_pair(inverse);
        b.undo_staged_pair(denom);
        m
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::put;
    use super::*;
    use crate::point_add::tests_frogdrop::{run, Rng};
    #[test]
    fn continuant_budget() {
        let bounds = [12, 15, 17, 20, 22, 25, 27, 29, 32, 34, 37, 39, 41, 44, 46, 49, 51, 53, 56, 58, 61];
        for (i, bound) in bounds.into_iter().enumerate() {
            assert_eq!(continuant_ticks(i + 5), bound);
        }
    }

    #[test]
    fn ratio_seed_alignment() {
        let mut rng = Rng::new(8109);
        for d in 4..=24 {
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
                for lane in 0..64 {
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
    fn ratio_division() {
        let mut rng = Rng::new(73440);
        for h in 5..=25 {
            let mut b = B::new();
            let z = b.alloc_n(256);
            let y = b.alloc_n(256);
            let u = b.alloc_n(h);
            let pool = b.alloc_n(238 - h);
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
                for lane in 0..64 {
                    let n = match j {
                        0 => N::ZERO,
                        1 => p() - N::from(1),
                        2 => N::from(1),
                        _ => rng.below(256),
                    };
                    let v = N::from(if j == 0 {
                        lane as u64 % ((1 << h) - 1) + 1
                    } else if j == 1 {
                        (1 << h) - 1 - lane as u64 % ((1 << h) - 1)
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
        for h in 5..=25 {
            let mut b = B::new();
            let x = b.alloc_n(256);
            let y = b.alloc_n(256);
            let u = b.alloc_n(h);
            let pool = b.alloc_n(238 - h);
            denominator(&mut b, &x, &u, &pool, &y);
            b.flush_dependency();
            eprintln!("width={} h={h} T={}", b.width(), b.tof);
            for j in 0..6 {
                let mut init = vec![0; b.width() as usize];
                for q in &y {
                    init[q.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0..64 {
                    let n = if j == 0 {
                        (p() - N::from(1)) * N::from(lane) / N::from(63)
                    } else if j == 1 {
                        N::from(lane) << (256 - h - 1)
                    } else {
                        rng.below(256)
                    };
                    put(&mut init, &x, lane, n);
                    put(&mut want, &x, lane, n);
                    let mut a = 1u64 << (2 * h);
                    let mut r = (n >> (256usize - 2 * h)).as_limbs()[0] | 1;
                    let (mut s, mut v) = (0u64, 1u64);
                    while r >= 1 << h {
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
