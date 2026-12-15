//! Signed Horner windows for a phase-only modular product.
//!
//! Keep a high quotient bit and a carry per window across the diagonal. The remaining
//! r bits are recoverable from the low r output bits, without an approximate
//! comparison. Full-width folds use a 257-bit redundant accumulator.
use super::builder::{B, G};
use super::frogdrop::inc_mixed;
use super::lehmer_inv::{add_signed_tail, add_unsigned, csub_fast};
use super::modp_frogdrop::C;
use crate::circuit::{BitId, QubitId as Q};

// At the maximum window size, 255 signed rows = 12 windows of 20 and a final window of 15.
// At the minimum scratch budget, 67 - 1 guard - 2*11 retained bits
// - 20 low zeros leaves 24 work bits even in the last full window.
// Also 977 * (2^21-1) < 2^32, as required by fold_magnitude.
const WINDOW: usize = 20;
mod karatsuba;

fn signed_row(b: &mut B, t: &[Q], x: &[Q], digit: Q, work: &[Q]) {
    let (c, h, bank) = (work[0], work[1], &work[2..]);
    let n = x.len().min(t.len());
    let (body, tail) = t.split_at(n);
    let (anc, carries) = bank.split_at(tail.len().saturating_sub(2).min(bank.len()));
    b.x(digit);
    b.cx(digit, c);
    add_signed_tail(b, digit, c, body, &x[..n], tail, h, anc, &[], carries);
    b.cx(digit, c);
    b.x(digit);
}

// Multiply by C modulo 2^r. Factor the odd unit into (1 ± 2^j) terms
// from low to high. Within a factor use disjoint source strips high first.
fn scale_low(b: &mut B, q: &[Q], pool: &[Q]) {
    let mut scale = 1u64;
    for j in 4..q.len() {
        if ((scale ^ C) >> j) & 1 == 0 {
            continue;
        }
        // Select the sign that also matches the next higher bit.
        let plus = scale.wrapping_add(scale << j);
        let sub = ((plus ^ C) >> (j + 1)) & 1 != 0;
        scale = if sub {
            scale.wrapping_sub(scale << j)
        } else {
            plus
        };
        let mut end = q.len() - j;
        while end != 0 {
            let lo = end.saturating_sub(j);
            add_unsigned(
                b,
                &q[lo + j..],
                &q[lo..end],
                sub,
                pool[0],
                pool[1],
                &pool[2..],
                &[],
            );
            end = lo;
        }
    }
}

// Zero-extend a short operand across a long increment. Each block borrows
// zero source wires only for its own open/close. Between blocks just the
// boundary carry is live. Recording with end_carry_pair defers the cost
// of every outward comparator to the corresponding inverse borrow.
fn add_wide(b: &mut B, mut t: &[Q], mut src: &[Q], mut cin: Q, mut bank: &[Q], dirty: &[Q]) {
    let mut ids = Vec::new();
    while !src.is_empty() || (t.len() > bank.len() + 2 && bank.len() >= 6) {
        let n = ((bank.len() + src.len()) / 2)
            .min(bank.len())
            .min(t.len() - 1);
        assert!(n > 0);
        let used = n.min(src.len());
        let mut word = src[..used].to_vec();
        word.extend_from_slice(&bank[n..n + n - used]);
        ids.push(b.open_map_carry(&t[..n], &word, cin, None, &bank[..n]));
        cin = bank[0];
        bank = &bank[1..];
        src = &src[used..];
        t = &t[n..];
    }
    inc_mixed(b, cin, t, bank, dirty);
    for id in ids.into_iter().rev() {
        b.close_map_carry(id);
    }
}

// t += |q| * C. Compute the low-word carry using 977=1024+1-32-16.
// The four partial sums may wrap modulo 2^33. Their final sum is below
// 2^33, so one bit suffices as the input carry to the upper adder.
fn fold_magnitude(b: &mut B, t: &[Q], q: &[Q], pool: &[Q], dirty: &[Q], flag: Q) {
    let (c, h, bank) = (pool[0], pool[1], &pool[2..]);
    let mut lo = t[..32].to_vec();
    lo.push(flag);
    let need = super::lehmer_inv::sparse_977_need(q.len());
    let width = q.len() + 10;
    if bank.len() >= need + width + 32 {
        let (prod, bank) = bank.split_at(width);
        let (heap, rest) = bank.split_at(need);
        b.begin();
        super::lehmer_inv::sparse_977(b, q, prod, heap);
        let prep = b.end();
        b.play(&prep, false);
        add_unsigned(b, &lo, prod, false, c, h, rest, dirty);
        b.play(&prep, true);
    } else {
        for (offset, sub) in [(10, false), (0, false), (5, true), (4, true)] {
            add_unsigned(b, &lo[offset..], q, sub, c, h, bank, dirty);
        }
    }
    add_wide(b, &t[32..], q, flag, pool, dirty);
}

// For R=2^r, N=2^256, X=R*z+D*x and |D|<R, the quotient Q=floor(X/N)
// fits [-R,2R). When x>=N/2 its sign is determined by D and Q[r].
// When x<N/2 the tighter interval [-R/2,3R/2) makes Q[r:r-1] sufficient.
// The small overhang of z beyond [0,N) is <2*R_max*C, so R times
// that overhang is <N/2. Thus all these bounds hold across windows.
fn fold(b: &mut B, t: &[Q], q: &[Q], x: &[Q], top: Q, pool: &[Q], flag: Q) {
    let r = q.len() - 1;
    let (choose, neg, bank) = (pool[0], pool[1], &pool[2..]);
    b.begin();
    b.x(top);
    b.cx(q[r - 1], top);
    b.and_c(top, x[255], choose);
    b.cx(q[r - 1], top);
    b.x(top);
    b.cx(q[r - 1], choose);
    b.and_c(q[r], choose, neg);
    for &v in q {
        b.cx(neg, v);
    }
    inc_mixed(b, neg, q, bank, x);
    for &v in t {
        b.cx(neg, v);
    }
    let prep = b.end();
    b.play(&prep, false);
    fold_magnitude(b, t, q, bank, x, flag);
    b.play(&prep, true);
}

// Add +/- p under a control, modulo 2^258. High two bits represent N.
fn adjust(b: &mut B, z: &[Q], flag: Q, sub: bool, pool: &[Q], dirty: &[Q]) {
    if !sub {
        for &q in z {
            b.x(q);
        }
    }
    let mut cin = pool[0];
    let mut work = &pool[1..];
    let mut pos = 0;
    let mut blocks = Vec::new();
    while pos < 33 {
        let n = (work.len() / 2).min(33 - pos);
        assert!(n > 0);
        let src = &work[n..2 * n];
        b.begin();
        for (i, &w) in src.iter().enumerate() {
            if C >> (pos + i) & 1 != 0 {
                b.cx(flag, w);
            }
        }
        let prep = b.end();
        b.play(&prep, false);
        let id = b.open_map_carry(&z[pos..pos + n], src, cin, None, &work[..n]);
        b.play(&prep, true);
        blocks.push((id, prep));
        cin = work[0];
        work = &work[1..];
        pos += n;
    }
    add_wide(b, &z[33..], &[], cin, work, dirty);
    for (id, prep) in blocks.into_iter().rev() {
        b.play(&prep, false);
        b.close_map_carry(id);
        b.play(&prep, true);
    }
    if !sub {
        for &q in z {
            b.x(q);
        }
    }
    if sub {
        b.cx(flag, z[256]);
    }
    b.ccx(flag, z[256], z[257]);
    if !sub {
        b.cx(flag, z[256]);
    }
}

// Signed digit string through a[1] gives (a + 1 - a[0])*x.
// Subtract the last correction and reduce an integer of magnitude <2p.
// Every branch flag is retained for the return journey.
fn finish(b: &mut B, z: &[Q], a: &[Q], x: &[Q], signs: Option<(Q, Q)>, pool: &[Q]) {
    let mut wide = z.to_vec();
    wide.push(pool[0]);
    let z = &wide;
    b.and_c(z[255], z[256], z[257]);
    b.x(a[0]);
    csub_fast(b, a[0], z, x, 2, pool[1], pool[2], &pool[3..], &[]);
    b.x(a[0]);
    if let Some((u, v)) = signs {
        b.cx(u, v);
        for &w in z {
            b.cx(v, w);
        }
        add_wide(b, z, &[], v, &pool[1..], x);
        b.cx(u, v);
    }
    // Bring (-2p,2p) into [-p,p) with one signed subtraction,
    // then add p exactly when the intermediate result is negative.
    b.cx(z[257], pool[1]);
    for &w in z {
        b.cx(pool[1], w);
    }
    b.x(pool[2]);
    adjust(b, z, pool[2], true, &pool[3..], x);
    for &w in z {
        b.cx(pool[1], w);
    }
    b.cx(z[257], pool[3]);
    adjust(b, z, pool[3], false, &pool[4..], x);
}

// The measured low quotient bits have no further use until this same
// window is undone. Recreate them then, not on both traversals.
struct Window {
    rows: Vec<G>,
    erase: Vec<G>,
    low: Vec<Q>,
    masks: Vec<BitId>,
}

pub(super) fn repair(
    b: &mut B,
    x: &[Q],
    a: &[Q],
    mask: &[BitId],
    signs: Option<(Q, Q)>,
    scratch: usize,
) {
    assert!(!b.is_recording());
    assert!(scratch >= 67);
    assert_eq!((x.len(), a.len(), mask.len()), (256, 256, 256));
    if scratch >= karatsuba::MIN_WORK {
        return karatsuba::repair(b, x, a, mask, signs, scratch);
    }
    let wires = b.alloc_n(256 + scratch);
    let mut z = wires[..257].to_vec();
    let mut free = wires[257..].to_vec();
    let mut windows = Vec::with_capacity(255usize.div_ceil(WINDOW));
    b.begin();
    for (&src, &dst) in x.iter().zip(&z) {
        b.cx(src, dst);
    }
    // A window is equivalent to r iterations of z <- 2z ± x.
    // Form R*z in a ring of size 2*R*N by prepending r zeros.
    // At large widths fifteen equal groups reduce the high extensions
    // and quotient reconstruction while retaining a full fold bank.
    let window = if scratch >= 189 { 17 } else { WINDOW };
    let mut hi = 256;
    while hi > 1 {
        let r = window.min(hi - 1);
        let digits = &a[hi - r..hi];
        let mut acc = free.split_off(free.len() - r);
        acc.extend_from_slice(&z);
        // The shifted rows commute modulo 2^(257+r). Descending order
        // keeps acc[..j] clean on entry to row j, on both traversals.
        for (j, &bit) in digits.iter().enumerate().rev() {
            let bank = [&free[..], &acc[..j]].concat();
            signed_row(b, &acc[j..], x, bit, &bank);
        }
        let q = &acc[256..];
        z[..256].copy_from_slice(&acc[..256]);
        z[256] = free.pop().unwrap();
        let flag = free.pop().unwrap();
        fold(b, &z, q, x, digits[r - 1], &free, flag);

        let rows = b.end_carry_pair();
        b.play(&rows, false);

        // u = t + Q*C, so Q*C + D*x - u vanishes mod R.
        let lo = &q[..r];
        // Keep the entire quotient when its retention leaves enough
        // room for cheap carries through every remaining full row.
        let remaining = (hi - r - 1).div_ceil(window);
        let reserve = if remaining == 0 {
            36
        } else {
            260 + WINDOW + 2 * remaining
        };
        if free.len() >= reserve {
            windows.push(Window {
                rows,
                erase: vec![],
                low: vec![],
                masks: vec![],
            });
            hi -= r;
            b.begin();
            continue;
        }
        let masks = b.fresh_bits(r);
        for (&wire, &m) in lo.iter().zip(&masks) {
            b.hmr_to(wire, m);
        }
        b.begin();
        scale_low(b, lo, &free);
        for (j, &bit) in digits.iter().enumerate() {
            signed_row(b, &lo[j..], x, bit, &free);
        }
        // Only the inverse is played. It starts from zero, so its
        // initial +u is a copy. This is not a general subtraction.
        for (&d, &u) in lo.iter().zip(&z) {
            b.cx(u, d);
        }
        windows.push(Window {
            rows,
            erase: b.end(),
            low: lo.to_vec(),
            masks,
        });
        free.extend_from_slice(lo);
        // q[r] remains live and untouched until the reverse of this window.
        hi -= r;
        b.begin();
    }
    finish(b, &z, a, x, signs, &free);
    let tape = b.end_carry_pair();
    b.play(&tape, false);
    for (&v, &m) in z.iter().zip(mask) {
        b.z_if(v, m);
    }
    b.play(&tape, true);
    // Reverse borrow equals forward carry. end_carry_pair arranges
    // its Z correction. Quotient masks are independent and applied
    // here only once, before touching the restored quotient.
    for w in windows.into_iter().rev() {
        b.play(&w.erase, true);
        for (&wire, &m) in w.low.iter().zip(&w.masks) {
            b.z_if(wire, m);
        }
        b.play(&w.rows, true);
    }
    b.free_n(&wires);
}

// Cost of the whole phase repair as a function of its scratch, over the
// widths the checkpoint planner actually leaves (67 at the floor, up to
// about 100). Count-only, so this is emitted gates with the conditional
// comparator halves reported separately.
#[cfg(test)]
#[test]
#[ignore]
fn product_repair_scratch_census() {
    use super::lehmer_pl::{lehmer_q_cap, set_lehmer_q_cap};
    let old = lehmer_q_cap();
    let mut prev: Option<(usize, f64)> = None;
    for work in [67, 70, 75, 77, 80, 85, 88, 90, 97, 100, 110, 129, 150, 200, 260] {
        set_lehmer_q_cap(771 + work);
        let mut b = B::new();
        b.count_only = true;
        b.peep = false;
        let x = b.alloc_n(256);
        let y = b.alloc_n(256);
        let _flags = b.alloc_n(3);
        let mask = b.fresh_bits(256);
        let t0 = (b.tof, b.map_conditional_tof);
        repair(&mut b, &x, &y, &mask, None, work);
        b.flush_dependency();
        let (emit, cond) = (b.tof - t0.0, b.map_conditional_tof - t0.1);
        let exp = emit as f64 - cond as f64 / 2.;
        let delta = prev.map_or(0., |(w, e)| (exp - e) / (work - w) as f64);
        eprintln!("REPAIR work={work} emit={emit} cond={cond} expected={exp:.1} per_wire={delta:.1}");
        prev = Some((work, exp));
    }
    set_lehmer_q_cap(old);
}

// Independent census at the Q850 work widths. Re-emit the disjoint
// arithmetic pieces in isolation, with the same forward/return pairing.
// This is a gate count only. product_repair_phase checks the live stream.
#[cfg(test)]
#[test]
fn product_window_costs_q850() {
    let mut b = B::new();
    b.count_only = true;
    b.peep = false;
    let x = b.alloc_n(256);
    let a = b.alloc_n(256);
    let z = b.alloc_n(257 + WINDOW);
    let pool = b.alloc_n(79);
    let mut totals = [(0, 0); 4];
    let mut measure = |index: usize, pair: bool, emit: &dyn Fn(&mut B)| {
        let start = (b.tof, b.map_conditional_tof);
        b.begin();
        emit(&mut b);
        let tape = if pair { b.end_carry_pair() } else { b.end() };
        if pair {
            b.play(&tape, false);
        }
        b.play(&tape, true);
        totals[index].0 += b.tof - start.0;
        totals[index].1 += b.map_conditional_tof - start.1;
    };
    for i in 0..13 {
        let r = if i < 12 { 20 } else { 15 };
        let work = 79 - 1 - 2 * i - r;
        let q = &z[256..257 + r];
        measure(0, true, &|b| {
            for j in (0..r).rev() {
                let bank = [&pool[..work], &z[..j]].concat();
                signed_row(b, &z[j..257 + r], &x, a[j], &bank);
            }
        });
        measure(1, true, &|b| {
            let mut t = z[..256].to_vec();
            t.push(pool[work - 1]);
            fold(b, &t, q, &x, a[r - 1], &pool[..work - 2], pool[work - 2]);
        });
        if i < 12 {
            measure(2, false, &|b| {
                scale_low(b, &q[..r], &pool[..work - 2]);
                for j in 0..r {
                    signed_row(b, &q[j..r], &x, a[j], &pool[..work - 2]);
                }
                for j in 0..r {
                    b.cx(z[j], q[j]);
                }
            });
        }
    }
    measure(3, true, &|b| {
        finish(b, &z[..257], &a, &x, None, &pool[..37])
    });
    for (label, (t, c)) in ["rows", "fold", "quotient", "finish"]
        .into_iter()
        .zip(totals)
    {
        eprintln!(
            "PIECE {label} emit={t} cond={c} expected={:.1}",
            t as f64 - c as f64 / 2.
        );
    }
    assert_eq!(totals.iter().map(|v| v.0).sum::<u64>(), 207_659);
    assert_eq!(totals.iter().map(|v| v.1).sum::<u64>(), 56_740);
}

#[test]
fn product_repair_phase() {
    use super::frogdrop_sched::{p, N};
    use super::lehmer_pl::{lehmer_q_cap, set_lehmer_q_cap};
    use crate::circuit::OperationType;
    use super::tests_frogdrop::Rng;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};
    let old = lehmer_q_cap();
    let mut rng = Rng::new(0xe71a_b973);
    let mut shake = sha3::Shake256::default();
    shake.update(b"product_repair_phase");
    let mut xof = shake.finalize_xof();
    let prime = p();
    // Preserve the original random workload and also exercise every
    // dispatch boundary, checkpoint budget and limb edge independently.
    let original = [67, 79, 100, 129, 150, 169, 189, 229, 256, 400];
    let corners = [
        67, 75, 77, 78, 79, 80, 82, 83, 85, 92, 97, 100, 106, 107, 110, 129,
        134, 135, 150, 169, 189, 209, 210, 229, 256, 309, 400, 422, 423, 623, 624, 709,
    ];
    for (work, limb_cases) in original.into_iter().map(|w| (w, false))
        .chain(corners.into_iter().map(|w| (w, true)))
    {
        for signed in [false, true] {
            set_lehmer_q_cap(771 + work);
            let mut b = B::new();
            let x = b.alloc_n(256);
            let y = b.alloc_n(256);
            let flags = b.alloc_n(3);
            let mask = b.fresh_bits(256);
            repair(
                &mut b,
                &x,
                &y,
                &mask,
                signed.then_some((flags[0], flags[1])),
                work,
            );
            b.flush_dependency();
            eprintln!(
                "width={} work={work} signed={signed} expected_T={}",
                b.peak, b.tof - b.map_conditional_tof / 2
            );
            assert_eq!(b.live, 515);
            assert!(b.peak <= (771 + work) as u64);
            let mut sim = Simulator::new(b.width() as usize, b.bits_end() as usize, &mut xof);
            for &m in &mask {
                sim.bits[m.0 as usize] = rng.next();
            }
            for &q in &flags {
                sim.qubits[q.0 as usize] = rng.next();
            }
            let mut reference = [0u64; 256];
            let mut phase = 0;
            for lane in 0..64 {
                let mut a = rng.below(256) % prime;
                let mut d = rng.below(256) % prime;
                match lane {
                    0 => a = N::ZERO,
                    1 => a = N::from(1),
                    2 => d = prime - N::from(1),
                    3 => a = prime - N::from(1),
                    4 => d = N::from(1),
                    5 => d = N::ZERO,
                    6 => {
                        a = prime - N::from(1);
                        d = a;
                    }
                    7 => {
                        a = N::from(1) << 255;
                        d = prime - N::from(2);
                    }
                    8 => {
                        a = (N::from(1) << 255) - N::from(1);
                        d = N::from(2);
                    }
                    9 => {
                        a = N::from(1);
                        d = N::from(1);
                    }
                    10 => {
                        a = N::from(1);
                        d = N::ZERO;
                    }
                    11 => {
                        a = prime - N::from(1);
                        d = N::ZERO;
                    }
                    12 => {
                        a = prime - N::from(1);
                        d = N::from(1);
                    }
                    13..=37 if limb_cases => {
                        let one = N::from(1);
                        let cuts = [one << 32, one << 127, one << 128, one << 228, prime - one];
                        a = cuts[(lane - 13) / 5];
                        d = cuts[(lane - 13) % 5];
                    }
                    _ => {}
                }
                // Fixed p-1 regression from the staged baseline, mask bit i
                // controls the ith least significant product bit.
                if lane == 3 {
                    d = N::from_str_radix(
                        "f0dd0e717692128c6f6661bb56471526a25ff6d322da7046463800a154560954",
                        16,
                    )
                    .unwrap();
                    let m = N::from_str_radix(
                        "9e26dc1cefa00d5541795544565c3c8342a5094b3ee885269b28bd2fb3c5c72d",
                        16,
                    )
                    .unwrap();
                    for (i, k) in mask.iter().enumerate() {
                        let bit = &mut sim.bits[k.0 as usize];
                        *bit = (*bit & !(1 << lane)) | (u64::from(m.bit(i)) << lane);
                    }
                }
                let mut z = N::ZERO;
                for i in (0..256).rev() {
                    z = (z + z + if a.bit(i) { d } else { N::ZERO }) % prime;
                }
                if signed
                    && !z.is_zero()
                    && (sim.qubit(flags[0]) ^ sim.qubit(flags[1])) >> lane & 1 != 0
                {
                    z = prime - z;
                }
                for i in 0..256 {
                    sim.qubits[x[i].0 as usize] |= u64::from(a.bit(i)) << lane;
                    sim.qubits[y[i].0 as usize] |= u64::from(d.bit(i)) << lane;
                    if z.bit(i) {
                        reference[i] |= 1 << lane;
                        phase ^= sim.bits[mask[i].0 as usize] & (1 << lane);
                    }
                }
            }
            let init = sim.qubits.clone();
            // Check the forward product before Z. The deferred HMR phases
            // and retained quotient bits are live until the inverse ends.
            let pos = b
                .ops
                .iter()
                .position(|op| op.kind == OperationType::Z && op.c_condition == mask[0])
                .unwrap();
            sim.apply_iter(b.ops[..pos].iter());
            assert_eq!(&sim.qubits[..515], &init[..515]);
            for (i, op) in b.ops[pos..pos + 256].iter().enumerate() {
                assert_eq!((op.kind, op.c_condition), (OperationType::Z, mask[i]));
                assert_eq!(
                    sim.qubit(op.q_target),
                    reference[i],
                    "forward bit {i} work={work} signed={signed}"
                );
            }
            sim.apply_iter(b.ops[pos..].iter());
            assert_eq!(
                sim.phase,
                phase,
                "phase work={work} signed={signed} diff={:#x}",
                phase ^ sim.phase
            );
            for (i, (&before, &after)) in init.iter().zip(&sim.qubits).enumerate() {
                assert_eq!(after, before, "wire {i}, work={work} signed={signed}");
            }
        }
    }
    set_lehmer_q_cap(old);
}
