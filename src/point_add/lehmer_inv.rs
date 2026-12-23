//! Self-Dual Bounded-Overshoot Lehmer 3-of-4 Euclid Inverter:
//!   F = H^{-1} o SWITCH o H : |x>|0> -> |+-1/x>|par>|0>
//!
//! Each macro-column advances B bits at once (m <= ~12 Euclid steps) via:
//!   1. Single multi-step map: r_{j'} = (-1)^{m-1} (c * p - r_j * t_{j'}) / t_j (mod 2^cut)
//!   2. In-place cofactor transform via (a, c) only (no b, no d register):
//!      t_j = (-1)^{m+1} (c * t_{j'-1} - a * t_{j'})
//!   3. Bounded-overshoot checkpoint t_{j(i)} < 2^{Bi} <= t_{j(i)+1}:
//!      guarantees bl(r_j) + bl(t_{j'}) <= 256 + B and exact zero-history reverse uncompute.

#![allow(dead_code)]

use super::arith::{cswap_regs, down_m, ttk_add, ttk_carry, up_m, Dm};
use super::builder::B;
use super::modp_frogdrop::inc_dirty_free;
use crate::circuit::QubitId;

/// Write the capped trailing-zero count into a zero register. Borrowed
/// wires must be disjoint from x, ez, the optional gate and clean tmp.
pub fn v2_probe(b: &mut B, x: &[QubitId], ez: &[QubitId], emax: usize, tmp: QubitId, dirty: &[QubitId]) {
    v2_probe_g(b, x, ez, emax, None, tmp, dirty);
}

/// As above, leaving ez at zero when the optional gate is disabled.
pub fn v2_probe_g(
    b: &mut B,
    x: &[QubitId],
    ez: &[QubitId],
    emax: usize,
    gate: Option<QubitId>,
    tmp: QubitId,
    dirty: &[QubitId],
) {
    v2_probe_pool(b, x, ez, emax, gate, tmp, &[], dirty);
}

/// Use the available prefix carries for a single AND sweep. The original
/// dirty sweep remains valid at every smaller pool size.
pub(super) fn v2_probe_pool(
    b: &mut B, x: &[QubitId], ez: &[QubitId], emax: usize, gate: Option<QubitId>,
    tmp: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let w = ez.len();
    let lim = emax.min(x.len()).min((1usize << w) - 1);
    // XOR all zero-prefix indicators P_j with the coefficient j ^ (j-1).
    // For a run of r zeros the masks telescope to r. Two sweeps through
    // borrowed wires cancel their unknown inputs. Only the seeded sweep
    // includes P_1, so the difference propagates as P_{j+1} = P_j & !x[j].
    if lim == 0 { return; }
    if let Some(work) = pool.get(..lim - 1) {
        let prefix = |i: usize| if i == 0 { tmp } else { work[i - 1] };
        for &q in &x[..lim] { b.x(q); }
        match gate {
            Some(g) => b.and_c(g, x[0], tmp),
            None => b.cx(x[0], tmp),
        }
        for i in 0..lim {
            if i > 0 { b.and_c(prefix(i - 1), x[i], prefix(i)); }
            let mask = i ^ (i + 1);
            for (j, &q) in ez.iter().enumerate() {
                if mask >> j & 1 != 0 { b.cx(prefix(i), q); }
            }
        }
        for i in (1..lim).rev() { b.and_u(prefix(i - 1), x[i], prefix(i)); }
        match gate {
            Some(g) => b.and_u(g, x[0], tmp),
            None => b.cx(x[0], tmp),
        }
        for &q in &x[..lim] { b.x(q); }
        return;
    }
    if let Some(work) = dirty.get(..lim - 1) {
        let prefix = |i: usize| if i == 0 { tmp } else { work[i - 1] };
        let emit = |b: &mut B, i: usize| {
            let mask = i ^ (i + 1);
            for (j, &q) in ez.iter().enumerate() {
                if mask >> j & 1 != 0 { b.cx(prefix(i), q); }
            }
        };
        for &q in &x[..lim] { b.x(q); }
        for seeded in [false, true] {
            if seeded {
                match gate {
                    Some(g) => b.and_c(g, x[0], tmp),
                    None => b.cx(x[0], tmp),
                }
                emit(b, 0);
            }
            // The first update is an identity in the unseeded sweep (tmp=0).
            let start = if seeded { 1 } else { 2 };
            for i in 1..lim {
                if i >= start { b.ccx(prefix(i - 1), x[i], prefix(i)); }
                emit(b, i);
            }
            for i in (start..lim).rev() {
                b.ccx(prefix(i - 1), x[i], prefix(i));
            }
            if seeded {
                match gate {
                    Some(g) => b.and_u(g, x[0], tmp),
                    None => b.cx(x[0], tmp),
                }
            }
        }
        for &q in &x[..lim] { b.x(q); }
        return;
    }

    // Short dirty pool: retain the sequential zero-initialized counter.
    for k in 0..lim {
        let mut ctrls = Vec::with_capacity(w + 2);
        if let Some(g) = gate { ctrls.push(g); }
        for i in 0..w {
            if ((k >> i) & 1) == 0 { b.x(ez[i]); }
            ctrls.push(ez[i]);
        }
        b.x(x[k]);
        ctrls.push(x[k]);
        mcx_dirty(b, &ctrls, tmp, dirty);
        b.x(x[k]);
        for i in 0..w {
            if ((k >> i) & 1) == 0 { b.x(ez[i]); }
        }
        let d = k ^ (k + 1);
        for i in 0..w {
            if ((d >> i) & 1) == 1 { b.cx(tmp, ez[i]); }
        }
        let k1 = k + 1;
        let mut ctrls2 = Vec::with_capacity(w + 2);
        if let Some(g) = gate { ctrls2.push(g); }
        for i in 0..w {
            if ((k1 >> i) & 1) == 0 { b.x(ez[i]); }
            ctrls2.push(ez[i]);
        }
        b.x(x[k]);
        ctrls2.push(x[k]);
        mcx_dirty(b, &ctrls2, tmp, dirty);
        b.x(x[k]);
        for i in 0..w {
            if ((k1 >> i) & 1) == 0 { b.x(ez[i]); }
        }
    }
}

/// An initially zero count capped at lim cannot set a higher shift bit.
pub(super) fn count_bits(ez: &[QubitId], lim: usize) -> &[QubitId] {
    &ez[..ez.len().min((usize::BITS - lim.leading_zeros()) as usize)]
}

/// Exact leading-zero count: `lz ^= clz(x)` up to `lmax`.
pub fn clz_probe(b: &mut B, x: &[QubitId], lz: &[QubitId], lmax: usize, tmp: QubitId, dirty: &[QubitId]) {
    let rev: Vec<QubitId> = x.iter().rev().copied().collect();
    v2_probe_g(b, &rev, lz, lmax, None, tmp, dirty);
}

/// Negate `z` modulo 2^L in place (two's complement: ~z + 1), optionally controlled by `ctl`.
/// Uses `dirty` (>= z.len() + 1 wires disjoint from z and ctl) for zero-clean-ancilla increment.
pub fn neg_mod2k(b: &mut B, z: &[QubitId], ctl: Option<QubitId>, dirty: &[QubitId]) {
    // The low bit is invariant. Modulo four, only an odd input
    // changes the high bit.
    if z.len() <= 1 { return; }
    if z.len() == 2 {
        match ctl {
            None => b.cx(z[0], z[1]),
            Some(c) => b.ccx(c, z[0], z[1]),
        }
        return;
    }
    match ctl {
        None => {
            for &q in z { b.x(q); }
            inc_dirty_free(b, z, dirty);
        }
        Some(c) => {
            for &q in z { b.cx(c, q); }
            let mut v = Vec::with_capacity(z.len() + 1);
            v.push(c);
            v.extend_from_slice(z);
            inc_dirty_free(b, &v, dirty);
            b.x(c);
        }
    }
}

/// Increment with m clean wires and up to m(m+1)/2 carries. Retain
/// only the block carry during recursion. Recomputing the interiors
/// costs one extra AND per missing wire, instead of a dirty ripple.
fn inc_blocks(b: &mut B, ctrl: QubitId, z: &[QubitId], pool: &[QubitId]) {
    let m = pool.len();
    if z.len() <= m + 1 {
        super::frogdrop::inc_mixed(b, ctrl, z, pool, &[]);
        return;
    }
    // Leave enough carries upstairs to use all m-1 remaining wires.
    let k = m.min(z.len() - m);
    let (low, high) = z.split_at(k);
    let (out, work) = pool.split_last().unwrap();
    let prev = |i: usize| if i == 0 { ctrl } else { work[i - 1] };
    let build = |b: &mut B| {
        for i in 0..k - 1 { b.and_c(prev(i), low[i], work[i]); }
    };
    build(b);
    b.and_c(prev(k - 1), low[k - 1], *out);
    for i in (0..k - 1).rev() { b.and_u(prev(i), low[i], work[i]); }
    inc_blocks(b, *out, high, work);
    build(b);
    b.and_u(prev(k - 1), low[k - 1], *out);
    b.cx(prev(k - 1), low[k - 1]);
    for i in (0..k - 1).rev() {
        b.and_u(prev(i), low[i], work[i]);
        b.cx(prev(i), low[i]);
    }
}

/// Use blocks only where every carry fits in the triangular capacity
/// and a single clean sweep would run out of wires.
fn use_inc_blocks(n: usize, m: usize) -> bool {
    let carries = n.saturating_sub(1);
    m < carries && m * (m + 1) / 2 >= carries
}

/// Two's-complement negation with a clean prefix when scratch is available.
/// Keep the borrowed-only construction for a pool too short for the suffix.
pub(super) fn neg_with_pool(
    b: &mut B, z: &[QubitId], ctrl: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    if z.is_empty() { return; }
    if pool.len() < super::frogdrop::conditional_inc_need(z.len()) {
        neg_mod2k(b, z, Some(ctrl), dirty);
        return;
    }
    for &q in z { b.cx(ctrl, q); }
    if use_inc_blocks(z.len(), pool.len()) {
        inc_blocks(b, ctrl, z, pool);
    } else {
        super::frogdrop::inc_mixed(b, ctrl, z, pool, &[]);
    }
}

/// Gated L <- (-1)^negative L - minus + (plus << shift) - tie.
/// A negative sign complements L, with the missing +1 folded into the
/// addition. The tie is the incoming borrow of the subtraction. Both
/// carry inputs are restored. No full-width standalone increment needed.
pub(super) fn signed_difference(
    b: &mut B, gate: QubitId, l: &[QubitId], negative: QubitId,
    minus: &[QubitId], plus: &[QubitId], shift: bool,
    tie: Option<(QubitId, bool)>, tmp: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    b.and_c(gate, negative, tmp);
    for &q in l { b.cx(tmp, q); }
    b.and_u(gate, negative, tmp);

    let load_tie = |b: &mut B| {
        if let Some((bit, invert)) = tie {
            b.cx(bit, c0);
            if invert { b.x(c0); }
        }
    };
    load_tie(b);
    // tprev=0 has an empty subtrahend but can still have a tie.
    let zero = [tmp];
    let rhs = if minus.is_empty() { &zero[..] } else { minus };
    csub_fast(b, gate, l, rhs, l.len(), c0, h, pool, dirty);
    load_tie(b);
    if shift {
        // 2*plus + negative, including the least significant bit.
        let mut rhs = vec![negative];
        rhs.extend_from_slice(plus);
        cadd_fast(b, gate, l, &rhs, l.len(), c0, h, pool, dirty);
    } else {
        b.cx(negative, c0);
        cadd_fast(b, gate, l, plus, l.len(), c0, h, pool, dirty);
        b.cx(negative, c0);
    }
}

/// Exact controlled add: `t += a (mod 2^{t.len()})` if `ctl` (or unconditional if `None`).
/// Requires `a.len() <= t.len()`. Uses 1 dirty wire `d` (restored) when `a.len() < t.len()`.
pub fn add_mod2k(b: &mut B, t: &[QubitId], a: &[QubitId], ctl: Option<QubitId>, dirty: &[QubitId]) {
    let n = t.len();
    let m = a.len().min(n);
    if m == 0 { return; }
    if m == n {
        ttk_add(b, &a[..n], t, ctl, None);
        return;
    }
    // Add low `m` bits with carry out into a temporary clean? No: we can propagate carry into `t[m..]`
    // using a clean flag? Better: use TTK carry-out into `c_out` or zero-extend?
    // Even simpler: use `add_mod2k_clean` when a clean carry bit `cflag` is passed, or pass `cflag` explicitly!
    let _ = dirty;
    panic!("use add_mod2k_c when a.len() < t.len()");
}

/// Exact (optionally controlled) addition `t += a (mod 2^{t.len()})` where `a.len() <= t.len()`.
/// When `a.len() < t.len()`, uses 1 clean qubit `cflag` (|0> -> |0>) and `dirty` (>= t.len() - a.len() + 2).
pub fn add_mod2k_c(
    b: &mut B,
    t: &[QubitId],
    a: &[QubitId],
    ctl: Option<QubitId>,
    cflag: QubitId,
    dirty: &[QubitId],
) {
    let n = t.len();
    let m = a.len().min(n);
    if m == 0 { return; }
    if m == 1 {
        match ctl {
            None => {
                if n == 1 {
                    b.cx(a[0], t[0]);
                } else {
                    let mut v = Vec::with_capacity(n + 1);
                    v.push(a[0]);
                    v.extend_from_slice(t);
                    inc_dirty_free(b, &v, dirty);
                    b.x(a[0]);
                }
            }
            Some(c) => {
                if n == 1 {
                    b.ccx(c, a[0], t[0]);
                } else {
                    b.and_c(c, a[0], cflag);
                    let mut v = Vec::with_capacity(n + 1);
                    v.push(cflag);
                    v.extend_from_slice(t);
                    inc_dirty_free(b, &v, dirty);
                    b.x(cflag);
                    b.and_u(c, a[0], cflag);
                }
            }
        }
        return;
    }
    if m == n {
        ttk_add(b, &a[..n], t, ctl, None);
        return;
    }
    // m >= 2 && m < n
    match ctl {
        Some(c) => {
            ttk_add(b, &a[..m], &t[..m], Some(c), Some((cflag, dirty[0])));
            let mut v = Vec::with_capacity(n - m + 1);
            v.push(cflag);
            v.extend_from_slice(&t[m..]);
            inc_dirty_free(b, &v, dirty);
            b.x(cflag);
            for &q in &t[..m] { b.x(q); }
            ttk_carry(b, &a[..m], &t[..m], c, cflag, dirty[0]);
            for &q in &t[..m] { b.x(q); }
        }
        None => {
            // Uncontrolled m < n: compute carry out via dirty[1] toggle trick or ttk_add + borrow!
            // Actually compute carry(t_old + a) into cflag first, then ttk_add(uncontrolled), then inc t[m..], then uncompute cflag via borrow(t_new - a)!
            let d1 = dirty[1];
            ttk_add(b, &a[..m], &t[..m], None, None);
            for &q in &t[..m] { b.x(q); }
            ttk_carry(b, &a[..m], &t[..m], d1, cflag, dirty[0]);
            b.x(d1);
            ttk_carry(b, &a[..m], &t[..m], d1, cflag, dirty[0]);
            b.x(d1);
            for &q in &t[..m] { b.x(q); }
            let mut v = Vec::with_capacity(n - m + 1);
            v.push(cflag);
            v.extend_from_slice(&t[m..]);
            inc_dirty_free(b, &v, dirty);
            b.x(cflag);
            for &q in &t[..m] { b.x(q); }
            ttk_carry(b, &a[..m], &t[..m], d1, cflag, dirty[0]);
            b.x(d1);
            ttk_carry(b, &a[..m], &t[..m], d1, cflag, dirty[0]);
            b.x(d1);
            for &q in &t[..m] { b.x(q); }
        }
    }
}

/// Exact (optionally controlled) subtraction `t -= a (mod 2^{t.len()})` = exact inverse of `add_mod2k_c`.
pub fn sub_mod2k_c(
    b: &mut B,
    t: &[QubitId],
    a: &[QubitId],
    ctl: Option<QubitId>,
    cflag: QubitId,
    dirty: &[QubitId],
) {
    b.begin();
    add_mod2k_c(b, t, a, ctl, cflag, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Add a classical u64 constant `k` into `t` (mod 2^{t.len()}), optionally controlled on `ctl`.
/// Exact (zero truncation). Uses `dirty` (>= t.len() + 1).
pub fn add_const_u64(b: &mut B, t: &[QubitId], mut k: u64, ctl: Option<QubitId>, sub: bool, dirty: &[QubitId]) {
    let mut i = 0usize;
    while k != 0 && i < t.len() {
        if (k & 1) == 1 {
            // NAF signed digit: if bit 1 is also 1, subtract 1 here and add 2
            let neg = ((k >> 1) & 1) == 1;
            if neg { k = k.wrapping_add(1); } else { k -= 1; }
            let do_sub = neg ^ sub;
            let slice = &t[i..];
            b.begin();
            match ctl {
                None => inc_dirty_free(b, slice, dirty),
                Some(c) => {
                    let mut v = Vec::with_capacity(slice.len() + 1);
                    v.push(c);
                    v.extend_from_slice(slice);
                    inc_dirty_free(b, &v, dirty);
                    b.x(c);
                }
            }
            let rec = b.end();
            b.play(&rec, do_sub);
        }
        k >>= 1;
        i += 1;
    }
}

/// Exact in-place `z <- (-1)^{m_par - 1} * (c * p - z) (mod 2^L)` where `p = 2^256 - 2^32 - 977`
/// and `L = z.len() <= 256` (actually works for ANY `L <= 256`!).
/// Note: `c * p (mod 2^L) = -c * (2^32 + 977) (mod 2^L)`!
///Wait: if `L > 256`, `c * 2^256` contributes `c` at bit `256`! Handle `L > 256` automatically too!
/// Formula:
///   1. `z <- -z (mod 2^L)`
///   2. For each bit `j` of `c`:
///        - if `j + 256 < L`: `z[j+256..] += c[j]`
///        - `z[j..] -= c[j] * (2^32 + 977)` (using NAF of 977 = 1024 - 64 + 16 + 1, plus 2^32!)
///   3. If `m_par == 0` (even `m`): `z <- -z (mod 2^L)` (so result is `z_old - c * p`)!
pub fn cp_minus_mod2k(b: &mut B, z: &[QubitId], c: &[QubitId], m_par: QubitId, dirty: &[QubitId]) {
    let l = z.len();
    // Step 1: z <- -z (mod 2^l)
    neg_mod2k(b, z, None, dirty);
    // Step 2: z += c * p (mod 2^l) where p = 2^256 - 2^32 - 977
    // 977 in NAF: 977 = 1024 - 47 = 1024 - 64 + 16 + 1  (only 4 non-zero digits + bit 32 = 5 digits per bit of c!)
    for (j, &cj) in c.iter().enumerate() {
        if j + 256 < l {
            add_const_u64(b, &z[j + 256..], 1, Some(cj), false, dirty);
        }
        if j + 32 < l {
            add_const_u64(b, &z[j + 32..], 1, Some(cj), true, dirty);
        }
        if j < l {
            add_const_u64(b, &z[j..], 977, Some(cj), true, dirty);
        }
    }
    // Step 3: negate iff m_par == 0
    b.x(m_par);
    neg_mod2k(b, z, Some(m_par), dirty);
    b.x(m_par);
}

/// Exact (zero-truncation) in-place odd multiplication: `x <- x * a (mod 2^{x.len()})`, `a` odd (`a[0] = 1` implied).
/// Uses 1 clean qubit `cflag` and `dirty` (>= x.len() + 2).
/// Note: top-down loop `i = L-2 .. 0` adds `a[1..]` shifted by `i + 1` controlled on `x[i]`.
pub fn mul_odd_exact(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    cflag: QubitId,
    dirty: &[QubitId],
) {
    let l = x.len();
    let m = a.len().saturating_sub(1);
    if l < 2 || m == 0 { return; }
    for i in (0..l - 1).rev() {
        let lo = i + 1;
        let rem = l - lo;
        let nm = m.min(rem);
        add_mod2k_c(b, &x[lo..], &a[1..1 + nm], Some(x[i]), cflag, dirty);
    }
}

/// Exact inverse of `mul_odd_exact`: `x <- x / a (mod 2^{x.len()})`, `a` odd.
pub fn div_odd_exact(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    cflag: QubitId,
    dirty: &[QubitId],
) {
    b.begin();
    mul_odd_exact(b, x, a, cflag, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Barrel-rotate `v` right (down: `v[i] <- v[(i + amt) % n]`) or left (up) by quantum `amt`.
/// Controlled swap using pre-allocated clean `saved` wires when recorded in a forward+reverse pair:
/// forward uses `and_c` (1 T), reverse erases `delta` via MBU `and_u` (0 T -> 50% total T!).
#[inline]
fn cswap_saved(
    b: &mut B,
    ctrl: QubitId,
    a: &[QubitId],
    c: &[QubitId],
    saved: &mut std::slice::Iter<'_, QubitId>,
) {
    debug_assert_eq!(a.len(), c.len());
    for (&x, &y) in a.iter().zip(c) {
        if let Some(&delta) = saved.next() {
            b.cx(x, y);
            b.and_c(ctrl, y, delta);
            b.cx(delta, x);
            b.cx(x, y);
        } else {
            b.cswap(ctrl, x, y);
        }
    }
}

pub fn barrel_rot(b: &mut B, v: &[QubitId], amt: &[QubitId], down: bool) {
    rotate_reflections(b, v, amt, down, 0, &mut [].iter());
}

/// Left rotation for a read-only high slice. The low `discard` outputs
/// are unspecified, so replay the recorded inverse after reading.
pub(super) fn barrel_high(b: &mut B, v: &[QubitId], amt: &[QubitId], discard: usize) {
    rotate_reflections(b, v, amt, false, discard, &mut [].iter());
}

// Reflection R_j moves lane i to discard - 2^j - i (mod n).
// R_{j+1} followed by R_j therefore moves content up by 2^j.
// Process the high controls first: neighboring pairs share an identical
// reflection, an involution, so only their control XOR is needed. Reverse
// the order for the inverse. The controls are restored after every stage.
//
// A caller that records and undoes the rotation may lend zero wires
// until inverse playback. Store ctrl & (x XOR y) once per lent wire.
// In reverse, the restored XOR erases that AND by measurement, saving
// the second Fredkin. With no remaining wires use ordinary swaps.
fn rotate_reflections(
    b: &mut B, v: &[QubitId], amt: &[QubitId], down: bool, discard: usize,
    saved: &mut std::slice::Iter<'_, QubitId>,
) {
    let n = v.len();
    if n < 2 || discard >= n { return; }
    debug_assert!(!down || discard == 0);
    // A power-of-two register ignores all higher shift bits.
    let k = if n.is_power_of_two() {
        amt.len().min(n.trailing_zeros() as usize)
    } else {
        amt.len()
    };
    if k == 0 { return; }

    let mut reverse = |b: &mut B, ctrl, slice: &[QubitId]| {
        for i in 0..slice.len() / 2 {
            let (x, y) = (slice[i], slice[slice.len() - 1 - i]);
            if let Some(&delta) = saved.next() {
                b.cx(x, y);
                b.and_c(ctrl, y, delta);
                b.cx(delta, x);
                b.cx(x, y);
            } else {
                b.cswap(ctrl, x, y);
            }
        }
    };
    for step in 0..=k {
        let j = if down { step } else { k - step };
        let ctrl = amt[j.min(k - 1)];
        let middle = j > 0 && j < k;
        if middle { b.cx(amt[j - 1], ctrl); }

        // Working backward from the requested suffix, R_0 preserves
        // [discard,n). R_j expands the needed interval down to
        // discard + 1 - 2^j. Until this wraps, its prefix is never
        // read, and R_j is just reversal of that expanded suffix.
        // The extra reflection can reach j == usize::BITS. After
        // wrapping, only the residue matters, so keep it above the cut.
        let weight = 1usize.checked_shl(j as u32)
            .unwrap_or_else(|| n + (0..j).fold(1, |w, _| 2 * w % n));
        if weight <= discard + 1 {
            reverse(b, ctrl, &v[discard + 1 - weight..]);
        } else {
            // A circular reflection splits into two ordinary reversals.
            let split = (n - (weight - discard - 1) % n) % n;
            reverse(b, ctrl, &v[..split]);
            reverse(b, ctrl, &v[split..]);
        }
        if middle { b.cx(amt[j - 1], ctrl); }
    }
}

/// Lower bounds on the first needed lanes in a top product. For signed
/// rows the correction reads a starting at s+1-len(b), and a row at k
/// is skipped if k+len(a) <= s+1. Use conservative bounds for plain rows.
pub(super) fn product_cuts(s: usize, a: usize, b: usize, signed: bool) -> (usize, usize) {
    let s1 = s + usize::from(signed);
    (s1.saturating_sub(b), (s1 + 1).saturating_sub(a))
}

/// Exact in-place multi-step map on fixed-width `z` (`L = z.len()`):
///   `z <- (-1)^{m_par - 1} * (c * p - z * x_new) / y (mod 2^L)`
/// Requires `bl(z) + v2(x_new) <= L`, `bl(z_new) + v2(y) <= L`, `v2(x_new), v2(y) <= emax`.
/// Uses `ez` (`ceil(log2(emax+1))` clean qubits), `epre` (`ez.len()` clean), `tmp`, `cflag` (clean), and `dirty`.
pub fn map_cp_fixed(
    b: &mut B,
    z: &[QubitId],
    x_new: &[QubitId],
    y: &[QubitId],
    c: &[QubitId],
    m_par: QubitId,
    emax: usize,
    ez: &[QubitId],
    epre: &[QubitId],
    tmp: QubitId,
    cflag: QubitId,
    dirty: &[QubitId],
) {
    // 1. Multiply z by x_new: probe v2(x_new), rotate x_new down, rotate z up (shifts z << v2(x_new) since top bits 0),
    //    mul_odd_exact(z, x_new), undo rotate x_new, unprobe v2(x_new).
    let ex_lim = emax.min(x_new.len() - 1);
    let _ = epre;
    b.begin();
    v2_probe(b, &x_new[..ex_lim + 1], ez, ex_lim, tmp, dirty);
    let px = b.end();
    b.play(&px, false);
    barrel_rot(b, x_new, ez, true);  // x_new -> x_odd (low bits were 0, rotated to top!)
    barrel_rot(b, z, ez, false);     // z -> z << v2(x_new) (top bits were 0!)
    mul_odd_exact(b, z, x_new, cflag, dirty);
    barrel_rot(b, x_new, ez, false); // restore x_new
    b.play(&px, true);               // uncompute ez = 0

    // 2. z <- (-1)^{m_par - 1} * (c * p - z) (mod 2^L)
    cp_minus_mod2k(b, z, c, m_par, dirty);

    // 3. Divide z by y: probe v2(y), rotate y down, div_odd_exact(z, y), rotate z down (z >> v2(y)),
    //    undo rotate y, unprobe v2(y).
    let ey_lim = emax.min(y.len() - 1);
    b.begin();
    v2_probe(b, &y[..ey_lim + 1], ez, ey_lim, tmp, dirty);
    let py = b.end();
    b.play(&py, false);
    barrel_rot(b, y, ez, true);      // y -> y_odd
    div_odd_exact(b, z, y, cflag, dirty);
    barrel_rot(b, z, ez, true);      // z -> z >> v2(y) (low v2(y) bits were 0!)
    barrel_rot(b, y, ez, false);     // restore y
    b.play(&py, true);               // uncompute ez = 0
}

/// Exact in-place cofactor transform via `(a, c, m_par)` ONLY (no `b`, no `d` register!):
/// Given `q_reg = t_{j'}` (read-only) and `y_reg = t_{j'-1}` (target, modified in-place):
///   `y_reg <- (-1)^{m_par + 1} * (c * y_reg - a * q_reg) = t_j`
/// Note: `t_j` fits in `y_reg` (`L = y_reg.len() >= bl(t_{j'}) + bl(c)`).
/// Exact inverse (`b.play(&rec, true)`) transforms `t_j -> t_{j'-1}` in place!
pub fn qy_to_tj_inplace(
    b: &mut B,
    y_reg: &[QubitId],
    q_reg: &[QubitId],
    a: &[QubitId],
    c: &[QubitId],
    m_par: QubitId,
    ez: &[QubitId],
    epre: &[QubitId],
    tmp: QubitId,
    cflag: QubitId,
    dirty: &[QubitId],
) {
    // 1. Multiply y_reg in-place by c (handling v2(c) <= c.len() - 1):
    let ec_lim = c.len() - 1;
    let _ = epre;
    b.begin();
    v2_probe(b, c, ez, ec_lim, tmp, dirty);
    let pc = b.end();
    b.play(&pc, false);
    barrel_rot(b, c, ez, true);
    barrel_rot(b, y_reg, ez, false);
    mul_odd_exact(b, y_reg, c, cflag, dirty);
    barrel_rot(b, c, ez, false);
    b.play(&pc, true);

    // 2. Subtract a * q_reg from y_reg (mod 2^{y_reg.len()}):
    //    For each bit k of a: if a[k], y_reg[k..] -= q_reg[..min(q.len(), y.len()-k)]
    let yl = y_reg.len();
    for (k, &ak) in a.iter().enumerate() {
        if k >= yl { break; }
        let nm = q_reg.len().min(yl - k);
        sub_mod2k_c(b, &y_reg[k..], &q_reg[..nm], Some(ak), cflag, dirty);
    }

    // 3. Negate y_reg iff m_par == 0 (since (-1)^{m_par + 1} = +1 when m_par=1, -1 when m_par=0!)
    b.x(m_par);
    neg_mod2k(b, y_reg, Some(m_par), dirty);
    b.x(m_par);
}

/// Fast controlled addition `t += g * s` with carry tail truncated at `tail` lanes,
/// lending clean carries to the tail before the body.
pub fn cadd_fast(
    b: &mut B,
    g: QubitId,
    t: &[QubitId],
    s: &[QubitId],
    tail: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let n = t.len();
    let nm = s.len().min(n);
    if nm == 0 { return; }
    let nt = tail.min(n - nm);
    // Spend clean wires on the tail first. A prefix carry there replaces
    // roughly three Toffolis with one, versus two with one in the body.
    let used_anc = nt.saturating_sub(1).min(pool.len());
    let (anc, andc) = pool.split_at(used_anc);
    add_tail_core(b, AddAction::Controlled(g), c0, &t[..nm], &s[..nm], &t[nm..nm + nt], h, anc, dirty, andc);
}

/// Fast controlled subtraction `t -= g * s` (exact inverse of `cadd_fast`).
pub fn csub_fast(
    b: &mut B,
    g: QubitId,
    t: &[QubitId],
    s: &[QubitId],
    tail: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    cadd_fast(b, g, t, s, tail, c0, h, pool, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Fast in-place odd multiplication `x <- x * a (mod 2^L)` with `tail` and clean `pool`.
/// Set `tail >= x.len()` for 100% exact (zero truncation); set `tail = 28..32` for ultra-low Toffoli!
pub fn mul_odd_fast(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    tail: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let l = x.len();
    let m = a.len().saturating_sub(1);
    if l < 2 || m == 0 { return; }
    for i in (0..l - 1).rev() {
        let lo = i + 1;
        let nm = m.min(l - lo);
        cadd_fast(b, x[i], &x[lo..], &a[1..1 + nm], tail, c0, h, pool, dirty);
    }
}

/// Exact inverse of `mul_odd_fast`: `x <- x / a (mod 2^L)`.
pub fn div_odd_fast(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    tail: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    mul_odd_fast(b, x, a, tail, c0, h, pool, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Fast `z <- (-1)^{m_par - 1} * (c * p - z) (mod 2^L)` using `cadd_fast` on 5 NAF terms of `p = 2^256 - 2^32 - 977`.
/// `977 = 1024 - 64 + 16 + 1`, so `c * p = +c<<256 - c<<32 - c<<10 + c<<6 - c<<4 - c<<0`.
pub fn cp_minus_fast(
    b: &mut B,
    z: &[QubitId],
    c: &[QubitId],
    m_par: QubitId,
    tail: usize,
    one: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let l = z.len();
    // 1. z <- -z (mod 2^L)
    neg_mod2k(b, z, None, dirty);
    // 2. z += c * p (mod 2^L) via 6 NAF-shifted register adds (or constant -p when c is empty)
    if c.is_empty() {
        let mut cd = dirty.to_vec();
        if cd.len() < l + 3 { cd.extend_from_slice(pool); }
        add_const_u64(b, z, (1u64 << 32) + 977, None, true, &cd);
        if l > 256 { add_const_u64(b, &z[256..], 1, None, false, &cd); }
    } else {
        b.x(one); // |0> -> |1>
        let terms: [(usize, bool); 6] = [
            (256, false), // + c << 256
            (32, true),   // - c << 32
            (10, true),   // - c << 10
            (6, false),   // + c << 6
            (4, true),    // - c << 4
            (0, true),    // - c << 0
        ];
        for &(sh, is_sub) in &terms {
            if sh < l {
                if is_sub {
                    csub_fast(b, one, &z[sh..], c, tail, c0, h, pool, dirty);
                } else {
                    cadd_fast(b, one, &z[sh..], c, tail, c0, h, pool, dirty);
                }
            }
        }
        b.x(one); // |1> -> |0>
    }
    // 3. Negate z iff m_par == 0 (skip when m_par == one, i.e. unconditional m_par = 1)
    if m_par != one {
        b.x(m_par);
        neg_mod2k(b, z, Some(m_par), dirty);
        b.x(m_par);
    }
}

/// Fast `map_cp_fixed` using `mul_odd_fast`, `cp_minus_fast`, `div_odd_fast`!
pub fn map_cp_fast(
    b: &mut B,
    z: &[QubitId],
    x_new: &[QubitId],
    y: &[QubitId],
    c: &[QubitId],
    m_par: QubitId,
    emax: usize,
    tail: usize,
    ez: &[QubitId],
    tmp: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    // 1. z <- z * x_new (mod 2^L)
    let ex_lim = emax.min(x_new.len() - 1);
    b.begin();
    v2_probe(b, &x_new[..ex_lim + 1], ez, ex_lim, tmp, dirty);
    let px = b.end();
    b.play(&px, false);
    barrel_rot(b, x_new, ez, true);
    barrel_rot(b, z, ez, false);
    mul_odd_signed(b, z, x_new, tail, tmp, c0, h, pool, dirty);
    barrel_rot(b, x_new, ez, false);
    b.play(&px, true);

    // 2. z <- (-1)^{m_par - 1} * (c * p - z) (mod 2^L)
    cp_minus_fast(b, z, c, m_par, tail, tmp, c0, h, pool, dirty);

    // 3. z <- z / y (mod 2^L)
    let ey_lim = emax.min(y.len() - 1);
    b.begin();
    v2_probe(b, &y[..ey_lim + 1], ez, ey_lim, tmp, dirty);
    let py = b.end();
    b.play(&py, false);
    barrel_rot(b, y, ez, true);
    div_odd_signed(b, z, y, tail, tmp, c0, h, pool, dirty);
    barrel_rot(b, z, ez, true);
    barrel_rot(b, y, ez, false);
    b.play(&py, true);
}

/// Fast `qy_to_tj_inplace`: `y_reg <- (-1)^{m_par + 1} * (c * y_reg - a * q_reg) = t_j`
/// Uses `mul_odd_fast` + `csub_fast` (exact tail since y_reg is small <= 136 bits!).
pub fn qy_to_tj_fast(
    b: &mut B,
    y_reg: &[QubitId],
    q_reg: &[QubitId],
    a: &[QubitId],
    c: &[QubitId],
    m_par: QubitId,
    tail: usize,
    ez: &[QubitId],
    tmp: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ec_lim = c.len() - 1;
    b.begin();
    v2_probe(b, c, ez, ec_lim, tmp, dirty);
    let pc = b.end();
    b.play(&pc, false);
    barrel_rot(b, c, ez, true);
    barrel_rot(b, y_reg, ez, false);
    mul_odd_fast(b, y_reg, c, tail, c0, h, pool, dirty);
    barrel_rot(b, c, ez, false);
    b.play(&pc, true);

    let yl = y_reg.len();
    for (k, &ak) in a.iter().enumerate() {
        if k >= yl { break; }
        let nm = q_reg.len().min(yl - k);
        csub_fast(b, ak, &y_reg[k..], &q_reg[..nm], tail, c0, h, pool, dirty);
    }

    b.x(m_par);
    neg_mod2k(b, y_reg, Some(m_par), dirty);
    b.x(m_par);
}

/// Exact comparison `out ^= gate & [a >= d]` for arbitrary lengths of `a` and `d` (restores `a, d`).
/// Uses 1 clean carry `c0` and `dirty` (disjoint from `a, d, out, gate, c0`).
pub fn ge_probe(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    out: QubitId,
    gate: Option<QubitId>,
    c0: QubitId,
    dirty: &[QubitId],
) {
    ge_probe_pool(b, a, d, out, gate, c0, &[], dirty);
}

// Between division digits the same bank is available for comparisons.
// Keep the high borrows in clean carries and erase them after copying the
// predicate. The remaining low prefix uses the in-place majority ladder.
pub(super) fn ge_probe_pool(
    b: &mut B, a: &[QubitId], d: &[QubitId], out: QubitId, gate: Option<QubitId>,
    c0: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let m = a.len().min(d.len());
    if m == 0 {
        if a.is_empty() {
            // a = 0 >= d iff d == 0
            let mut ctrls = Vec::with_capacity(d.len() + 1);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in d { b.x(q); ctrls.push(q); }
            trial_mcx(b, &ctrls, out, pool, dirty);
            for &q in d { b.x(q); }
        } else {
            // d = 0: always a >= 0
            match gate { Some(g) => b.cx(g, out), None => b.x(out) }
        }
        return;
    }
    // MBU-blocked borrow ladder when clean pool is narrower than m (replaces 2.0 T/bit Cuccaro up_m
    // with 1.5 T/bit and_c/and_u + row_add::cmp_phase MBU on tight LO / low-Q pools!).
    if !b.is_recording() && pool.len() < m && pool.len() >= 3
        && std::env::var("LEHMER_GE_MBU_BLK").map(|v| v != "0").unwrap_or(true)
    {
        let extra_ctrls = a.len().abs_diff(d.len()) + usize::from(gate.is_some());
        let reserve = extra_ctrls.saturating_sub(1).min(pool.len().saturating_sub(3));
        let (work_all, rest_mcx) = pool.split_at(pool.len() - reserve);
        let mut rem_pool = work_all;
        let mut pos = 0usize;
        let mut cin = c0;
        let mut blocks: Vec<(usize, usize, QubitId, QubitId, Vec<QubitId>)> = Vec::new();
        while !rem_pool.is_empty() && m - pos > rem_pool.len() {
            let excess = (m - pos) - rem_pool.len();
            let len = (excess + 1).min(rem_pool.len()).min(m - pos);
            if len < 2 || pos + len >= m { break; }
            let flag = rem_pool[0];
            let blk_work = rem_pool[1..len].to_vec();
            let mut bor = cin;
            for k in 0..len {
                let next = if k + 1 < len { blk_work[k] } else { flag };
                b.x(a[pos + k]);
                b.cx(bor, a[pos + k]);
                b.cx(bor, d[pos + k]);
                b.and_c(a[pos + k], d[pos + k], next);
                b.cx(bor, next);
                bor = next;
            }
            let prev_last = if len == 1 { cin } else { blk_work[len - 2] };
            b.cx(prev_last, d[pos + len - 1]);
            b.cx(prev_last, a[pos + len - 1]);
            b.x(a[pos + len - 1]);
            for k in (0..len - 1).rev() {
                let prev = if k == 0 { cin } else { blk_work[k - 1] };
                b.cx(prev, blk_work[k]);
                b.and_u(a[pos + k], d[pos + k], blk_work[k]);
                b.cx(prev, d[pos + k]);
                b.cx(prev, a[pos + k]);
                b.x(a[pos + k]);
            }
            blocks.push((pos, len, cin, flag, blk_work));
            cin = flag;
            rem_pool = &rem_pool[1..];
            pos += len;
        }
        let rem = m - pos;
        let (carry, top_rest) = rem_pool.split_at(rem.min(rem_pool.len()));
        let lo = rem - carry.len();
        b.begin();
        let low = up_m(b, &a[pos..pos + lo], &d[pos..pos + lo], cin, true);
        b.play(&low, false);
        let mut bor = if lo == 0 { cin } else { d[pos + lo - 1] };
        for (i, &next) in (pos + lo..m).zip(carry) {
            b.x(a[i]);
            b.cx(bor, a[i]);
            b.cx(bor, d[i]);
            b.and_c(a[i], d[i], next);
            b.cx(bor, next);
            bor = next;
        }
        let u = b.end();
        b.play(&u, false);
        let mcx_pool = [top_rest, rest_mcx].concat();
        if a.len() >= d.len() {
            match gate { Some(g) => b.cx(g, out), None => b.x(out) }
            let mut ctrls = Vec::with_capacity((a.len() - m) + 2);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in &a[m..] { b.x(q); ctrls.push(q); }
            ctrls.push(bor);
            trial_mcx(b, &ctrls, out, &mcx_pool, dirty);
            for &q in &a[m..] { b.x(q); }
        } else {
            let mut ctrls = Vec::with_capacity((d.len() - m) + 2);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in &d[m..] { b.x(q); ctrls.push(q); }
            b.x(bor);
            ctrls.push(bor);
            trial_mcx(b, &ctrls, out, &mcx_pool, dirty);
            b.x(bor);
            for &q in &d[m..] { b.x(q); }
        }
        b.play(&u, true);
        for (bpos, blen, bcin, bflag, blk_work) in blocks.into_iter().rev() {
            b.row_measure_slot(bflag, 0);
            b.row_condition_slot(true, 0);
            let start = b.tof;
            for &q in &a[bpos..bpos + blen] { b.x(q); }
            super::row_add::cmp_phase(b, &a[bpos..bpos + blen], &d[bpos..bpos + blen], bcin, &blk_work);
            for &q in &a[bpos..bpos + blen] { b.x(q); }
            b.map_conditional_tof += b.tof - start;
            b.row_condition_slot(false, 0);
        }
        return;
    }
    let (carry, pool) = pool.split_at(m.min(pool.len()));
    let lo = m - carry.len();
    b.begin();
    let low = up_m(b, &a[..lo], &d[..lo], c0, true);
    b.play(&low, false);
    let mut bor = if lo == 0 { c0 } else { d[lo - 1] };
    for (i, &next) in (lo..m).zip(carry) {
        b.x(a[i]);
        b.cx(bor, a[i]);
        b.cx(bor, d[i]);
        b.and_c(a[i], d[i], next);
        b.cx(bor, next);
        bor = next;
    }
    let u = b.end();
    b.play(&u, false);
    if a.len() >= d.len() {
        // [a >= d] = 1 ^ ([a[m..] == 0] & bor)
        match gate { Some(g) => b.cx(g, out), None => b.x(out) }
        let mut ctrls = Vec::with_capacity((a.len() - m) + 2);
        if let Some(g) = gate { ctrls.push(g); }
        for &q in &a[m..] { b.x(q); ctrls.push(q); }
        ctrls.push(bor);
        trial_mcx(b, &ctrls, out, pool, dirty);
        for &q in &a[m..] { b.x(q); }
    } else {
        // d.len() > a.len(): [a >= d] = [d[m..] == 0] & !bor
        let mut ctrls = Vec::with_capacity((d.len() - m) + 2);
        if let Some(g) = gate { ctrls.push(g); }
        for &q in &d[m..] { b.x(q); ctrls.push(q); }
        b.x(bor);
        ctrls.push(bor);
        trial_mcx(b, &ctrls, out, pool, dirty);
        b.x(bor);
        for &q in &d[m..] { b.x(q); }
    }
    b.play(&u, true);
}

fn mcz_phase(b: &mut B, ctrls: &[QubitId], out_zero: QubitId, pool: &[QubitId], dirty: &[QubitId]) {
    let k = ctrls.len();
    if k == 0 {
        b.x(out_zero);
        b.z(out_zero);
        b.x(out_zero);
        return;
    }
    if k == 1 {
        b.z(ctrls[0]);
        return;
    }
    if k == 2 {
        b.cz(ctrls[0], ctrls[1]);
        return;
    }
    let need = k - 2;
    if pool.len() >= need {
        let prefix = |i: usize| if i == 0 { ctrls[0] } else { pool[i - 1] };
        for i in 1..(k - 1) { b.and_c(prefix(i - 1), ctrls[i], prefix(i)); }
        b.cz(prefix(k - 2), ctrls[k - 1]);
        for i in (1..(k - 1)).rev() { b.and_u(prefix(i - 1), ctrls[i], prefix(i)); }
    } else if pool.len() + 1 == need {
        let mut ext = Vec::with_capacity(need);
        ext.extend_from_slice(pool);
        ext.push(out_zero);
        let prefix = |i: usize| if i == 0 { ctrls[0] } else { ext[i - 1] };
        for i in 1..(k - 1) { b.and_c(prefix(i - 1), ctrls[i], prefix(i)); }
        b.cz(prefix(k - 2), ctrls[k - 1]);
        for i in (1..(k - 1)).rev() { b.and_u(prefix(i - 1), ctrls[i], prefix(i)); }
    } else {
        trial_mcx(b, &ctrls[..k - 1], out_zero, pool, dirty);
        b.cz(out_zero, ctrls[k - 1]);
        trial_mcx(b, &ctrls[..k - 1], out_zero, pool, dirty);
    }
}

/// Measurement-based uncomputation of `out = gate & [a >= d]` -> `|0>`.
/// Exact on every basis state and relative phase; executes comparator only on 50% of shots!
pub(super) fn ge_probe_pool_mbu_uncomp(
    b: &mut B, a: &[QubitId], d: &[QubitId], out: QubitId, gate: Option<QubitId>,
    c0: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let m = a.len().min(d.len());
    b.row_measure(out);
    b.row_condition(true);
    let start = b.tof;
    if m == 0 {
        if a.is_empty() {
            let mut ctrls = Vec::with_capacity(d.len() + 1);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in d { b.x(q); ctrls.push(q); }
            mcz_phase(b, &ctrls, out, pool, dirty);
            for &q in d { b.x(q); }
        } else {
            match gate {
                Some(g) => b.z(g),
                None => { b.x(out); b.z(out); b.x(out); }
            }
        }
    } else if a.len() == d.len() && gate.is_none() && !pool.is_empty() {
        let (carry, _rest) = pool.split_at((m - 1).min(pool.len()));
        let lo = (m - 1) - carry.len();
        b.begin();
        let low = up_m(b, &a[..lo], &d[..lo], c0, true);
        b.play(&low, false);
        let mut bor = if lo == 0 { c0 } else { d[lo - 1] };
        for (i, &next) in (lo..m - 1).zip(carry) {
            b.x(a[i]);
            b.cx(bor, a[i]);
            b.cx(bor, d[i]);
            b.and_c(a[i], d[i], next);
            b.cx(bor, next);
            bor = next;
        }
        let u = b.end();
        b.play(&u, false);
        b.x(d[m - 1]);
        b.x(bor);
        b.cz(a[m - 1], d[m - 1]);
        b.cz(a[m - 1], bor);
        b.cz(d[m - 1], bor);
        b.x(bor);
        b.x(d[m - 1]);
        b.play(&u, true);
    } else if !b.is_recording() && pool.len() < m && pool.len() >= 3
        && std::env::var("LEHMER_GE_MBU_BLK").map(|v| v != "0").unwrap_or(true)
    {
        let extra_ctrls = a.len().abs_diff(d.len()) + usize::from(gate.is_some());
        let reserve = extra_ctrls.saturating_sub(1).min(pool.len().saturating_sub(3));
        let (work_all, rest_mcx) = pool.split_at(pool.len() - reserve);
        let mut rem_pool = work_all;
        let mut pos = 0usize;
        let mut cin = c0;
        let mut blocks: Vec<(usize, usize, QubitId, QubitId, Vec<QubitId>)> = Vec::new();
        while !rem_pool.is_empty() && m - pos > rem_pool.len() {
            let excess = (m - pos) - rem_pool.len();
            let len = (excess + 1).min(rem_pool.len()).min(m - pos);
            if len < 2 || pos + len >= m { break; }
            let flag = rem_pool[0];
            let blk_work = rem_pool[1..len].to_vec();
            let mut bor = cin;
            for k in 0..len {
                let next = if k + 1 < len { blk_work[k] } else { flag };
                b.x(a[pos + k]);
                b.cx(bor, a[pos + k]);
                b.cx(bor, d[pos + k]);
                b.and_c(a[pos + k], d[pos + k], next);
                b.cx(bor, next);
                bor = next;
            }
            let prev_last = if len == 1 { cin } else { blk_work[len - 2] };
            b.cx(prev_last, d[pos + len - 1]);
            b.cx(prev_last, a[pos + len - 1]);
            b.x(a[pos + len - 1]);
            for k in (0..len - 1).rev() {
                let prev = if k == 0 { cin } else { blk_work[k - 1] };
                b.cx(prev, blk_work[k]);
                b.and_u(a[pos + k], d[pos + k], blk_work[k]);
                b.cx(prev, d[pos + k]);
                b.cx(prev, a[pos + k]);
                b.x(a[pos + k]);
            }
            blocks.push((pos, len, cin, flag, blk_work));
            cin = flag;
            rem_pool = &rem_pool[1..];
            pos += len;
        }
        let rem = m - pos;
        let (carry, top_rest) = rem_pool.split_at(rem.min(rem_pool.len()));
        let lo = rem - carry.len();
        b.begin();
        let low = up_m(b, &a[pos..pos + lo], &d[pos..pos + lo], cin, true);
        b.play(&low, false);
        let mut bor = if lo == 0 { cin } else { d[pos + lo - 1] };
        for (i, &next) in (pos + lo..m).zip(carry) {
            b.x(a[i]);
            b.cx(bor, a[i]);
            b.cx(bor, d[i]);
            b.and_c(a[i], d[i], next);
            b.cx(bor, next);
            bor = next;
        }
        let u = b.end();
        b.play(&u, false);
        let mcx_pool = [top_rest, rest_mcx].concat();
        if a.len() >= d.len() {
            match gate {
                Some(g) => b.z(g),
                None => { b.x(out); b.z(out); b.x(out); }
            }
            let mut ctrls = Vec::with_capacity((a.len() - m) + 2);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in &a[m..] { b.x(q); ctrls.push(q); }
            ctrls.push(bor);
            mcz_phase(b, &ctrls, out, &mcx_pool, dirty);
            for &q in &a[m..] { b.x(q); }
        } else {
            let mut ctrls = Vec::with_capacity((d.len() - m) + 2);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in &d[m..] { b.x(q); ctrls.push(q); }
            b.x(bor);
            ctrls.push(bor);
            mcz_phase(b, &ctrls, out, &mcx_pool, dirty);
            b.x(bor);
            for &q in &d[m..] { b.x(q); }
        }
        b.play(&u, true);
        // Nested slot 1 inside outer slot-0 condition (executes on 25% of shots).
        let mut slot1_tof = 0u64;
        for (bpos, blen, bcin, bflag, blk_work) in blocks.into_iter().rev() {
            b.row_measure_slot(bflag, 1);
            b.row_condition_slot(true, 1);
            let s1 = b.tof;
            for &q in &a[bpos..bpos + blen] { b.x(q); }
            super::row_add::cmp_phase(b, &a[bpos..bpos + blen], &d[bpos..bpos + blen], bcin, &blk_work);
            for &q in &a[bpos..bpos + blen] { b.x(q); }
            slot1_tof += b.tof - s1;
            b.row_condition_slot(false, 1);
        }
        // Outer slot 0 already credits 0.5x on all ops inside slot 0; add 0.5x of nested slot 1 so
        // its expected cost is priced at 0.25x instead of 0.5x!
        b.map_conditional_tof += slot1_tof / 2;
    } else {
        let (carry, rest_pool) = pool.split_at(m.min(pool.len()));
        let lo = m - carry.len();
        b.begin();
        let low = up_m(b, &a[..lo], &d[..lo], c0, true);
        b.play(&low, false);
        let mut bor = if lo == 0 { c0 } else { d[lo - 1] };
        for (i, &next) in (lo..m).zip(carry) {
            b.x(a[i]);
            b.cx(bor, a[i]);
            b.cx(bor, d[i]);
            b.and_c(a[i], d[i], next);
            b.cx(bor, next);
            bor = next;
        }
        let u = b.end();
        b.play(&u, false);
        if a.len() >= d.len() {
            match gate {
                Some(g) => b.z(g),
                None => { b.x(out); b.z(out); b.x(out); }
            }
            let mut ctrls = Vec::with_capacity((a.len() - m) + 2);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in &a[m..] { b.x(q); ctrls.push(q); }
            ctrls.push(bor);
            mcz_phase(b, &ctrls, out, rest_pool, dirty);
            for &q in &a[m..] { b.x(q); }
        } else {
            let mut ctrls = Vec::with_capacity((d.len() - m) + 2);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in &d[m..] { b.x(q); ctrls.push(q); }
            b.x(bor);
            ctrls.push(bor);
            mcz_phase(b, &ctrls, out, rest_pool, dirty);
            b.x(bor);
            for &q in &d[m..] { b.x(q); }
        }
        b.play(&u, true);
    }
    b.map_conditional_tof += b.tof - start;
    b.row_condition(false);
}

/// Fresh-target `[a >= d]` predicate (`out` MUST start `|0>`):
/// computes unitary forward, MBU-uncomputes (`-50%` expected T!) when reversed!
pub(super) fn ge_probe_pool_fresh(
    b: &mut B, a: &[QubitId], d: &[QubitId], out: QubitId, gate: Option<QubitId>,
    c0: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let m = a.len().min(d.len());
    if m == 0 {
        if a.is_empty() {
            let mut ctrls = Vec::with_capacity(d.len() + 1);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in d { b.x(q); ctrls.push(q); }
            trial_mcx_fresh(b, &ctrls, out, pool, dirty);
            for &q in d { b.x(q); }
        } else {
            match gate { Some(g) => b.cx(g, out), None => b.x(out) }
        }
        return;
    }
    b.record_ge_probe(a, d, out, gate, c0, pool, dirty);
}

/// Multi-controlled `[a >= d]` probe (ZERO clean ancillas!): flips `out` iff
/// `extra_ctrls` (all 1s) AND optional `[lzt >= thresh]` AND `[a >= d]`.
pub(super) fn ge_probe_mcx(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    out: QubitId,
    extra_ctrls: &[QubitId],
    lzt_ge: Option<(&[QubitId], usize)>,
    c0: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    use super::arith::up_m;
    use super::mask::mcx_dirty;
    let m = a.len().min(d.len());
    let flip = |b: &mut B, ctrls: &[QubitId]| {
        if let Some((lzt, k)) = lzt_ge {
            ge_const_cubes_mcx(b, lzt, k, out, ctrls, dirty);
        } else {
            mcx_dirty(b, ctrls, out, dirty);
        }
    };
    if m == 0 {
        if a.is_empty() {
            let mut ctrls = Vec::with_capacity(extra_ctrls.len() + d.len());
            ctrls.extend_from_slice(extra_ctrls);
            for &q in d { b.x(q); ctrls.push(q); }
            flip(b, &ctrls);
            for &q in d { b.x(q); }
        } else {
            flip(b, extra_ctrls);
        }
        return;
    }
    let (carry, _rest) = pool.split_at(m.min(pool.len()));
    let lo = m - carry.len();
    b.begin();
    let low = up_m(b, &a[..lo], &d[..lo], c0, true);
    b.play(&low, false);
    let mut bor = if lo == 0 { c0 } else { d[lo - 1] };
    for (i, &next) in (lo..m).zip(carry) {
        b.x(a[i]);
        b.cx(bor, a[i]);
        b.cx(bor, d[i]);
        b.and_c(a[i], d[i], next);
        b.cx(bor, next);
        bor = next;
    }
    let u = b.end();
    b.play(&u, false);
    if a.len() >= d.len() {
        flip(b, extra_ctrls);
        let mut ctrls = Vec::with_capacity(extra_ctrls.len() + (a.len() - m) + 1);
        ctrls.extend_from_slice(extra_ctrls);
        for &q in &a[m..] { b.x(q); ctrls.push(q); }
        ctrls.push(bor);
        flip(b, &ctrls);
        for &q in &a[m..] { b.x(q); }
    } else {
        let mut ctrls = Vec::with_capacity(extra_ctrls.len() + (d.len() - m) + 1);
        ctrls.extend_from_slice(extra_ctrls);
        for &q in &d[m..] { b.x(q); ctrls.push(q); }
        b.x(bor);
        ctrls.push(bor);
        flip(b, &ctrls);
        b.x(bor);
        for &q in &d[m..] { b.x(q); }
    }
    b.play(&u, true);
}

// For equal widths, use the unwritten quotient as the upper limb of
// the dividend. After digit k, -d*2^k <= R <= a, so n+k bits plus
// one sign suffice even for a saturated quotient. The sign lands in
// q[k] and will never be part of another sum. Complement it to obtain
// the digit, which selects subtraction for the next row iff R >= 0.
fn div_in_place(
    b: &mut B, a: &[QubitId], d: &[QubitId], q: &[QubitId], gate: Option<QubitId>,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let n = a.len();
    debug_assert_eq!(n, d.len());
    debug_assert!(!q.is_empty() && q.len() <= n);
    let (tmp, work) = if gate.is_some() { (pool[0], &pool[1..]) } else { (h, pool) };
    if q.len() == 1 {
        let trial = AddAction::Trial { enable: gate, bit: q[0], tmp };
        for &bit in a { b.x(bit); }
        add_tail_core(b, trial, c0, a, d, &[], h, &[], dirty, work);
        for &bit in a { b.x(bit); }
        return;
    }

    let ext = [a, q].concat();
    for k in (0..q.len()).rev() {
        let next = q.get(k + 1).copied();
        let sig = match (next, gate) {
            (Some(bit), Some(g)) => { b.and_c(g, bit, tmp); Some(tmp) }
            _ => next,
        };
        let row = &ext[k..=k + n];
        let flip = |b: &mut B| {
            for &bit in row {
                if let Some(ctrl) = sig { b.cx(ctrl, bit); } else { b.x(bit); }
            }
        };
        flip(b);
        let action = gate.map_or(AddAction::Sum, |g| AddAction::Upper { g, from: n - k });
        add_tail_core(b, action, c0, &row[..n], d, &row[n..], h, &[], dirty, work);
        flip(b);
        if let Some(g) = gate {
            if let Some(bit) = next { b.and_u(g, bit, tmp); }
            b.cx(g, q[k]);
        } else {
            b.x(q[k]);
        }
    }
    // Disabled rows never write the high limb, even if q was dirty.
    // The low limb gets -2^(m-1)*d then +(2^(m-1)-1)*d. The same
    // correction that restores a negative final remainder cancels -d.
    let ctrl = if let Some(g) = gate { b.and_c(g, q[0], tmp); tmp } else { q[0] };
    b.x(ctrl);
    cadd_fast(b, ctrl, a, d, n, c0, h, work, dirty);
    b.x(ctrl);
    if let Some(g) = gate { b.and_u(g, q[0], tmp); }
}

/// Exact saturating binary division (optionally gated):
///   `(a, d, 0) -> (a % d, d, a // d)` (assuming `a // d < 2^{q_out.len()}`).
/// When `gate == Some(g)` and `g == 0`, exact NO-OP!
pub fn div_rem_fixed(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if a.len() == d.len() && !q_out.is_empty() && q_out.len() <= a.len() {
        div_in_place(b, a, d, q_out, gate, c0, h, pool, dirty);
        return;
    }
    // Use pool[0] as g_and when gate is Some (pool has >= 1 clean wire)
    for k in (0..q_out.len()).rev() {
        if k >= a.len() { continue; }
        let a_sl = &a[k..];
        if gate.is_none() {
            ge_probe_pool_fresh(b, a_sl, d, q_out[k], gate, c0, pool, dirty);
        } else {
            ge_probe_pool(b, a_sl, d, q_out[k], gate, c0, pool, dirty);
        }
        let nm = a_sl.len().min(d.len());
        match gate {
            None => csub_fast(b, q_out[k], a_sl, &d[..nm], a_sl.len(), c0, h, pool, dirty),
            Some(g) => {
                if !pool.is_empty() {
                    let g_and = pool[0];
                    b.and_c(g, q_out[k], g_and);
                    csub_fast(b, g_and, a_sl, &d[..nm], a_sl.len(), c0, h, &pool[1..], dirty);
                    b.and_u(g, q_out[k], g_and);
                } else {
                    // Exact ZERO-pool gated subtraction: d[..nm] = d[0] + 2*d[1..nm].
                    if nm > 1 {
                        for &q in a_sl { b.cx(g, q); }
                        cadd_fast(b, q_out[k], a_sl, &d[1..nm], a_sl.len(), c0, h, &[], dirty);
                        for &q in a_sl { b.cx(g, q); }
                        csub_fast(b, q_out[k], a_sl, &d[1..nm], a_sl.len(), c0, h, &[], dirty);
                    }
                    if nm >= 1 {
                        use super::mask::mcx_dirty;
                        mcx_dirty(b, &[g, q_out[k], d[0]], c0, dirty);
                        for &q in a_sl { b.x(q); }
                        let inc_pool: &[QubitId] = if h == c0 { &[] } else { &[h] };
                        super::frogdrop::inc_mixed(b, c0, a_sl, inc_pool, dirty);
                        for &q in a_sl { b.x(q); }
                        mcx_dirty(b, &[g, q_out[k], d[0]], c0, dirty);
                    }
                }
            }
        }
    }
}

/// Exact inverse of `div_rem_fixed`:
///   `(r, d, q) -> (r + q * d, d, 0)` (assuming `0 <= r < d` and `r + q * d < 2^{r.len()}`).
/// Simultaneously updates `r <- r + q * d` AND erases `q` to `|0>` with ZERO extra qubits!
pub fn div_rem_inv(
    b: &mut B,
    r: &[QubitId],
    d: &[QubitId],
    q_in: &[QubitId],
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    div_rem_fixed(b, r, d, q_in, gate, c0, h, pool, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Zero-`g_tmp` 2-control inverse division `r <- r + q_in * d; q_in <- 0` gated on `g1 & g2`
/// (requires `q_in == 0` whenever `!(g1 & g2)`). Saves `-1 Q` in `step0_payload_inner` (`cap <= 657`).
pub fn div_rem_inv_gated2(
    b: &mut B,
    r: &[QubitId],
    d: &[QubitId],
    q_in: &[QubitId],
    g1: QubitId,
    g2: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    for k in (0..q_in.len()).rev() {
        if k >= r.len() { continue; }
        let a_sl = &r[k..];
        ge_probe_mcx(b, a_sl, d, q_in[k], &[g1, g2], None, c0, pool, dirty);
        let nm = a_sl.len().min(d.len());
        if h == c0 {
            csub_zero_c0(b, q_in[k], a_sl, &d[..nm], dirty);
        } else {
            csub_fast(b, q_in[k], a_sl, &d[..nm], a_sl.len(), c0, h, pool, dirty);
        }
    }
    let rec = b.end();
    b.play(&rec, true);
}

/// Core zero-alloc non-restoring division kernel (`pad_slice.len() == pad_n`, `work_pool` disjoint).
fn div_rem_nr_core(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    work_pool: &[QubitId],
    dirty: &[QubitId],
    pad_slice: &[QubitId],
    extra_one: QubitId,
    clean_digits: bool,
) {
    let el = a.len() + pad_slice.len();
    let mut ext: Vec<QubitId> = Vec::with_capacity(el);
    ext.extend_from_slice(a);
    ext.extend_from_slice(pad_slice);
    let al = a.len();
    let (ql, dl) = (q_out.len(), d.len());
    // One quotient bit needs only a trial subtraction. The complemented
    // dividend plus d carries iff A < d. Use that comparison to choose
    // between sum and restore on the same return pass. For widely unequal
    // lengths keep the ordinary short-source adder below.
    let n = al.max(dl);
    if ql == 1 && n - dl <= 2 {
        let mut work = work_pool.to_vec();
        work.extend_from_slice(&ext[n..]);
        if work.len() >= n - dl {
            let (pad, carries) = work.split_at(n - dl);
            let mut rhs = d.to_vec();
            rhs.extend_from_slice(pad);
            let trial = AddAction::Trial { enable: gate, bit: q_out[0], tmp: extra_one };
            for &q in &ext[..n] { b.x(q); }
            add_tail_core(b, trial, c0, &ext[..n], &rhs, &[], h, &[], dirty, carries);
            for &q in &ext[..n] { b.x(q); }
            return;
        }
    }

    let (mut previous, mut scratch, bias) = div_rem_nr_digits(
        b, &ext, al, d, q_out, gate, true, c0, h, work_pool, dirty, extra_one, clean_digits,
    );

    // Add d precisely when !(g & q[0]), taking g=1 if ungated.
    if let (Some(g), None) = (gate, bias) {
        b.and_c(g, q_out[0], extra_one);
        b.x(extra_one);
        cadd_fast(b, extra_one, &ext, d, el, c0, h, &scratch, dirty);
        b.x(extra_one);
        b.and_u(g, q_out[0], extra_one);
    } else {
        // The last sign is itself the correction control. Active output
        // fits dl bits. Inactive output is a-2^al modulo 2^(previous-1).
        previous -= 1;
        let last = ext[previous];
        scratch.push(extra_one);
        cadd_fast(b, last, &ext[..previous], d, previous, c0, h, &scratch, dirty);
        b.x(last);
        if let Some(g) = bias {
            b.and_u(g, q_out[0], last);
            for &bit in &ext[al..previous] { b.cx(g, bit); b.x(bit); }
        } else {
            b.cx(q_out[0], last);
        }
    }
}

/// Signed digits before the final non-restoring correction.
fn div_rem_nr_digits(
    b: &mut B, ext: &[QubitId], al: usize, d: &[QubitId], q_out: &[QubitId],
    gate: Option<QubitId>, write_q: bool, c0: QubitId, h: QubitId,
    work_pool: &[QubitId], dirty: &[QubitId], extra_one: QubitId, clean_digits: bool,
) -> (usize, Vec<QubitId>, Option<QubitId>) {
    let dl = d.len();
    let ql = q_out.len();
    let el = ext.len();

    // After digit k, an active remainder R satisfies -d*2^k <= R < d*2^k.
    // Its sign is !q[k]. For disabled division, bias a to a-2^al while
    // there is room for a second sign bit. The digits -,+,...,+ leave
    // R = a-2^al-d*2^k, strictly negative even for d=0 and arbitrary q.
    // Thus max(al,dl+k)+2 signed bits suffice, and the old top bit is
    // !(g & q[k]) in BOTH branches. Without room, retain the full width.
    let bias = gate.filter(|_| al + 2 <= el);
    let width = |k: usize| match (gate, bias) {
        (None, _) => dl + k + 1,
        (_, Some(_)) => al.max(dl + k) + 2,
        _ => el,
    };
    let mut previous = width(ql - 1);
    if let Some(g) = bias {
        for &bit in &ext[al..previous] { b.x(bit); b.cx(g, bit); }
    }
    let mut scratch = work_pool.to_vec();
    for k in (0..ql).rev() {
        let end = width(k);
        let t = &ext[k..k + dl];
        let tl = &ext[k + dl..end];
        let sig = if k + 1 == ql {
            b.x(extra_one);
            extra_one
        } else if bias.is_some() {
            // !sign already equals g & q[k+1]. Copy it before the add
            // and erase that conjunction against the unchanged g and q.
            b.x(extra_one);
            b.cx(ext[previous - 1], extra_one);
            extra_one
        } else if let Some(g) = gate {
            b.and_c(g, q_out[k + 1], extra_one);
            extra_one
        } else {
            q_out[k + 1]
        };
        if end < previous {
            // Drop sign extension modulo the new width and lend the
            // released wire to this and the remaining carry chains.
            debug_assert_eq!(end + 1, previous);
            b.x(ext[end]);
            b.cx(sig, ext[end]);
            scratch.push(ext[end]);
        }
        previous = end;
        // Only calls with fresh output guarantee that inactive digits
        // are zero too. Before row k, digits 0..=k are still unwritten.
        // Inverse playback has already cleared them at this point.
        let keep = scratch.len();
        if clean_digits { scratch.extend_from_slice(&q_out[..=k]); }
        let used = tl.len().saturating_sub(1).min(scratch.len());
        let (anc, andc) = scratch.split_at(used);
        add_magnitude(b, sig, c0, t, d, tl, h, anc, dirty, andc);
        scratch.truncate(keep);
        if k + 1 == ql {
            b.x(extra_one);
        } else if let Some(g) = gate {
            b.and_u(g, q_out[k + 1], extra_one);
        }
        if write_q {
            let sgn = ext[end - 1];
            b.x(sgn);
            // A disabled biased remainder is negative, so !sign is zero
            // and the XOR preserves even an arbitrary inactive quotient.
            match (gate, bias) {
                (Some(g), None) => b.ccx(g, sgn, q_out[k]),
                _ => b.cx(sgn, q_out[k]),
            }
            b.x(sgn);
        }
    }
    (previous, scratch, bias)
}

/// Continue the reverse payload without materializing its corrected
/// remainder. W is signed, v positive, e = max(0, floor(W/v)).
/// Non-restoring digits leave R = W - (e + 1 - e[0])*v. Therefore
/// the next numerator is ~R + e[0]*v + carry. For negative W the
/// disabled bias exactly sign-extends W before the last subtraction.
/// On a stopped branch the next accumulator is private until replay.
pub(super) fn reverse_payload_digit(
    b: &mut B, w: &[QubitId], v: &[QubitId], e: &[QubitId], run: QubitId,
    carry: bool, saved_sign: QubitId, enabled: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    let al = w.len() - 1;
    debug_assert!(al >= v.len() + 2);
    b.swap(w[al], saved_sign);
    b.x(saved_sign);
    b.and_c(run, saved_sign, enabled);

    // Keep the low sign in w. The high sign is !e[0] on both paths.
    // The unwritten quotient and released sign wires serve as carries.
    let pad = (v.len() + e.len() + 1).max(al + 2) - w.len();
    let (upper, rest) = pool.split_at(pad);
    let ext = [w, upper].concat();
    let (last, _, _) = div_rem_nr_digits(
        b, &ext, al, v, e, Some(enabled), true, c0, h, &rest[1..], dirty, rest[0], true,
    );
    debug_assert_eq!(last, al + 2);
    b.x(upper[0]);
    b.cx(e[0], upper[0]);
    b.and_u(run, saved_sign, enabled);
    b.x(saved_sign);

    for &q in w { b.x(q); }
    if carry {
        let (term, work) = pool.split_at(v.len());
        for (&x, &dst) in v.iter().zip(term) { b.and_c(e[0], x, dst); }
        b.x(c0);
        add_unsigned(b, w, term, false, c0, h, work, dirty);
        b.x(c0);
        for (&x, &dst) in v.iter().zip(term).rev() { b.and_u(e[0], x, dst); }
    } else {
        cadd_fast(b, e[0], w, v, w.len(), c0, h, pool, dirty);
    }
}

/// Erase q = floor(a/d) without changing a. The given digits produce the
/// same intermediate remainder as division. Reverse the quotient writes
/// against that remainder. The two final corrections cancel at the join.
pub(super) fn erase_midpoint_quotient(
    b: &mut B, a: &[QubitId], d: &[QubitId], q: &[QubitId], gate: QubitId,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId], pad: &[QubitId],
) {
    assert_eq!(a.len(), d.len() + q.len());
    let mut ext = a.to_vec();
    ext.push(pad[0]);
    let mut work = pool.to_vec();
    work.extend_from_slice(&pad[2..]);
    div_rem_nr_digits(b, &ext, a.len(), d, q, Some(gate), false, c0, h, &work, dirty, pad[1], false);
    b.begin();
    div_rem_nr_digits(b, &ext, a.len(), d, q, Some(gate), true, c0, h, &work, dirty, pad[1], false);
    let rec = b.end();
    b.play(&rec, true);
}

/// Exact Non-Restoring Signed-Binary Division (machine-verified via `nrDivRem_exact`):
///   `(a, d, 0) -> (a % d, d, a // d)` assuming `0 <= a < d * 2^{q_out.len()}` and `d > 0`.
pub fn div_rem_nr_with_pad(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
    ext_pad: &[QubitId],
) {
    div_rem_workspace(b, a, d, q_out, gate, c0, h, pool, dirty, ext_pad, false, false);
}

/// Step 0 and Stage 5 divide into fresh digits, or erase them all
/// (also zero when disabled). Other divisions can have live inactive digits.
pub(super) fn step0_division(
    b: &mut B, a: &[QubitId], d: &[QubitId], digits: &[QubitId], gate: QubitId,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
    pad: &[QubitId], inverse: bool,
) {
    // The staged advance consumes a fresh quotient. On acceptance
    // a = q*d + r with r < d, so a < 2^digits.len() * d. Each signed
    // residual after bit k fits d.len()+k+1 bits even before restoration.
    if b.stage_words && super::lehmer_pl::narrow_staged() && inverse && pad.is_empty()
        && digits.len() >= 2 && !d.is_empty() && d.len() <= a.len() && pool.len() >= a.len() - d.len() + 2 + if super::lehmer_pl::slim_staged() { 1 } else { d.len().min(8) }
    {
        b.begin();
        fresh_division_fit(b, a, d, digits, gate, c0, h, pool, dirty);
        let advance = b.end();
        b.play(&advance, true);
        return;
    }
    div_rem_workspace(b, a, d, digits, Some(gate), c0, h, pool, dirty, pad, inverse, true);
}

fn div_rem_workspace(
    b: &mut B, a: &[QubitId], d: &[QubitId], q_out: &[QubitId], gate: Option<QubitId>,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
    ext_pad: &[QubitId], inverse: bool, clean_digits: bool,
) {
    let al = a.len();
    let dl = d.len();
    let ql = q_out.len();
    if ql == 0 || dl == 0 { return; }

    let pad_n = (dl + ql).saturating_sub(al) + 1;
    let need_total = pad_n + 1; // pad_n + 1 extra_one wire
    let mut avail: Vec<QubitId> = Vec::with_capacity(ext_pad.len() + pool.len());
    avail.extend_from_slice(ext_pad);
    avail.extend_from_slice(pool);
    let alloc_extra = if avail.len() < need_total {
        b.alloc_n(need_total - avail.len())
    } else {
        vec![]
    };
    avail.extend_from_slice(&alloc_extra);
    let pad_slice = &avail[..pad_n];
    let extra_one = avail[pad_n];
    let work_pool = &avail[need_total..];

    if inverse { b.begin(); }
    div_rem_nr_core(b, a, d, q_out, gate, c0, h, work_pool, dirty, pad_slice, extra_one, clean_digits);
    if inverse {
        let rec = b.end();
        b.play(&rec, true);
    }
    b.free_n(&alloc_extra);
}

pub fn div_rem_nr(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    div_rem_nr_with_pad(b, a, d, q_out, gate, c0, h, pool, dirty, &[]);
}

/// Exact inverse of `div_rem_nr`: `(r, d, q) -> (r + q * d, d, 0)` (assuming `0 <= r < d`, `r + q*d < 2^{r.len()}`).
pub fn div_rem_nr_inv_with_pad(
    b: &mut B,
    r: &[QubitId],
    d: &[QubitId],
    q_in: &[QubitId],
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
    ext_pad: &[QubitId],
) {
    div_rem_workspace(b, r, d, q_in, gate, c0, h, pool, dirty, ext_pad, true, false);
}

pub fn div_rem_nr_inv(
    b: &mut B,
    r: &[QubitId],
    d: &[QubitId],
    q_in: &[QubitId],
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    div_rem_nr_inv_with_pad(b, r, d, q_in, gate, c0, h, pool, dirty, &[]);
}

// In-place divider and single-accumulator search.
/// In-place non-restoring division. The quotient overwrites the high dividend.
///   `a[0..dl+ql]` (`0 <= a < d * 2^ql`, `d > 0`) -> `(a[0..dl] = a % d, a[dl..dl+ql] = a // d)`.
/// Uses only 2 clean wires (`sgn`, `extra_one`), drawn from `pool` (or allocated if `pool.len() < 2`).
pub(super) fn div_rem_nr_inplace(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    ql: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let dl = d.len();
    if ql == 0 || dl == 0 { return; }
    assert!(a.len() >= dl + ql, "div_rem_nr_inplace: a.len()={} < dl({}) + ql({})", a.len(), dl, ql);
    let mut avail: Vec<QubitId> = pool.to_vec();
    let one_anc = avail.len() < 2;
    let alloc_extra = if avail.is_empty() { b.alloc_n(1) } else { vec![] };
    avail.extend_from_slice(&alloc_extra);
    let sgn = avail[0];
    let (extra_one_opt, work_pool): (Option<QubitId>, &[QubitId]) = if one_anc {
        (None, &avail[1..])
    } else {
        (Some(avail[1]), &avail[2..])
    };

    for k in (0..ql).rev() {
        let t = &a[k..k + dl];
        let tl = [a[k + dl], sgn];
        let used = 1usize.min(work_pool.len());
        let anc = &work_pool[..used];
        let andc = &work_pool[used..work_pool.len().min(used + dl)];
        if k + 1 == ql && extra_one_opt.is_none() {
            let mut full_sl = Vec::with_capacity(dl + 2);
            full_sl.extend_from_slice(t);
            full_sl.push(a[k + dl]);
            full_sl.push(sgn);
            add_unsigned(b, &full_sl, d, true, c0, h, work_pool, dirty);
        } else {
            let sig = if k + 1 == ql {
                let eo = extra_one_opt.unwrap();
                b.x(eo);
                eo
            } else {
                let qprev = a[dl + k + 1];
                b.x(qprev);
                b.cx(qprev, sgn);
                b.x(qprev);
                qprev
            };
            b.cx(sig, c0);
            add_signed_tail(b, sig, c0, t, d, &tl, h, anc, dirty, andc);
            b.cx(sig, c0);
            if k + 1 == ql {
                b.x(extra_one_opt.unwrap());
            }
        }
        b.cx(a[k + dl], sgn);
        b.x(a[k + dl]);
    }
    b.x(a[dl]);
    cadd_fast(b, a[dl], &a[..dl], d, dl, c0, h, work_pool, dirty);
    b.x(a[dl]);

    b.free_n(&alloc_extra);
}

/// Exact inverse of `div_rem_nr_inplace`:
///   `(a[0..dl] = r, a[dl..dl+ql] = q)` -> `a[0..dl+ql] = r + q * d` (ZERO separate `q` register!).
pub(super) fn div_rem_nr_inplace_inv(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    ql: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let dl = d.len();
    if ql == 0 || dl == 0 { return; }
    let mut avail: Vec<QubitId> = pool.to_vec();
    let alloc_extra = if avail.is_empty() { b.alloc_n(1) } else { vec![] };
    avail.extend_from_slice(&alloc_extra);
    b.begin();
    div_rem_nr_inplace(b, a, d, ql, c0, h, &avail, dirty);
    let rec = b.end();
    b.play(&rec, true);
    b.free_n(&alloc_extra);
}

/// Single-accumulator Bézout search for Step 0 on a common high prefix.
/// Given `y_full` (len `ti = tprev + b_step`, `b_step == 1`, holding `t_{j-1}` on entry), `r_reg = r_j`,
/// `tj = t_j`, and `q0_out` (len `q0_bits`, `|0>` on entry):
///   Computes `q_cap = min(q_0, q_lim)` into `q0_out` AND advances `y_full <- t_{j-1} + q_cap * t_j < 2^{ti}`!
///   When `gate == Some(g)` and `g == 0`: exact NO-OP!
///   Total internal scratch: `w_acc + 3` qubits (`acc(w_acc+1) + y_hi(1) + fits_k(1)`).
pub(super) fn step0_bezout_bsearch_buf(
    b: &mut B,
    r_reg: &[QubitId],   // len 256 - tprev
    y_full: &[QubitId],  // len ti = tprev + 1 (holds t_{j-1} on entry -> t_{j-1} + q_cap * t_j on exit)
    tj: &[QubitId],      // len b_len = max(1, tprev)
    q0_out: &[QubitId],  // len q0_bits, |0> -> q_cap
    gate: Option<QubitId>,
    w_acc: usize,
    y_hi: QubitId,
    fits_k: QubitId,
    acc: &[QubitId],     // len w_acc + 1
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ti = y_full.len();
    let b_len = tj.len();
    let q0_bits = q0_out.len();
    assert_eq!(acc.len(), w_acc + 1);

    let mut y_ext: Vec<QubitId> = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_full);
    y_ext.push(y_hi);

    b.begin();
    top_prod_acc_signed(b, acc, r_reg, y_full, r_reg.len() + tj.len() - w_acc, false, c0, h, pool, dirty);
    let prod_rec = b.end();

    for k in (0..q0_bits).rev() {
        let cut = ti.saturating_sub(k);
        // 1. fits_k = gate & [tj[cut..] == 0]
        if cut < b_len {
            nz_probe(b, &tj[cut..], fits_k, gate, dirty);
            match gate {
                Some(g) => b.cx(g, fits_k),
                None => b.x(fits_k),
            }
        } else {
            match gate {
                Some(g) => b.cx(g, fits_k),
                None => b.x(fits_k),
            }
        }

        // 2. Trial add: y_ext += fits_k * (tj << k)
        let nm = b_len.min(cut);
        if nm > 0 {
            cadd_fast(b, fits_k, &y_ext[k..], &tj[..nm], ti + 1, c0, h, pool, dirty);
        }

        // 3. Test r_j * y_full < 2^{256} (acc[w_acc] == 0) AND y_hi == 0 AND fits_k == 1
        b.play(&prod_rec, false);
        b.x(y_hi);
        b.and_c(fits_k, y_hi, c0);
        b.x(acc[w_acc]);
        b.ccx(c0, acc[w_acc], q0_out[k]);
        b.x(acc[w_acc]);
        b.and_u(fits_k, y_hi, c0);
        b.x(y_hi);
        b.play(&prod_rec, true);

        // Accepted paths keep a live quotient during rejection replay.
        // A disabled trial must preserve even a nonzero quotient.
        let toggle = |b: &mut B| match gate {
            Some(g) => b.ccx(g, q0_out[k], fits_k),
            None => b.cx(q0_out[k], fits_k),
        };
        toggle(b);
        if nm > 0 {
            csub_fast(b, fits_k, &y_ext[k..], &tj[..nm], ti + 1, c0, h, pool, dirty);
        }
        toggle(b);

        // 5. Uncompute fits_k
        if cut < b_len {
            match gate {
                Some(g) => b.cx(g, fits_k),
                None => b.x(fits_k),
            }
            nz_probe(b, &tj[cut..], fits_k, gate, dirty);
        } else {
            match gate {
                Some(g) => b.cx(g, fits_k),
                None => b.x(fits_k),
            }
        }
    }
}

/// Check the next cofactor using the same product precision as the search.
/// Given `y_full = t_{j-1} + q_cap * t_j < 2^{ti}` (with `b_step == 1`), tests
///   `step0_ok ^= [r_j * (y_full + t_j) >= 2^{256}]`!
/// Total internal scratch: `w_acc + 3` qubits (`acc(w_acc+2) + y_hi(1)`).
pub(super) fn step0_bezout_test_ok_buf(
    b: &mut B,
    r_reg: &[QubitId],
    y_full: &[QubitId],
    tj: &[QubitId],
    step0_ok: QubitId,
    w_acc: usize,
    y_hi: QubitId,
    acc_ok: &[QubitId], // len w_acc + 2
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ti = y_full.len();
    assert_eq!(acc_ok.len(), w_acc + 2);
    let mut y_ext: Vec<QubitId> = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_full);
    y_ext.push(y_hi);

    b.begin();
    // An unconditional sum leaves the fit flag free as the high
    // product bit. The carry wire is restored before the product.
    add_unsigned(b, &y_ext, tj, false, c0, h, pool, dirty);
    top_prod_acc_signed(b, acc_ok, r_reg, &y_ext, r_reg.len() + tj.len() - w_acc, false, c0, h, pool, dirty);
    let ok_rec = b.end();

    b.play(&ok_rec, false);
    b.x(acc_ok[w_acc]);
    b.x(acc_ok[w_acc + 1]);
    b.x(step0_ok);
    b.ccx(acc_ok[w_acc], acc_ok[w_acc + 1], step0_ok);
    b.x(acc_ok[w_acc + 1]);
    b.x(acc_ok[w_acc]);
    b.play(&ok_rec, true);
}

/// Dirty-guarded top-slice signed product accumulate: prepends `g_bits` (up to 8) dirty qubits from
/// `dirty[..g_bits]` below `acc`, cutting multi-row truncation error from +/-6 ULPs to `[0, +1]` ULP (ZERO clean qubits!).
pub fn top_prod_acc_dirty_guard(
    b: &mut B,
    acc: &[QubitId],
    a: &[QubitId],
    b_reg: &[QubitId],
    s_shift: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    top_prod_acc_dirty_guard_g(b, acc, a, b_reg, s_shift, 8, c0, h, pool, dirty);
}

pub fn top_prod_acc_dirty_guard_g(
    b: &mut B,
    acc: &[QubitId],
    a: &[QubitId],
    b_reg: &[QubitId],
    s_shift: usize,
    g_req: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let g_bits = if dirty.len() >= acc.len() + g_req + 12 && s_shift >= g_req { g_req } else { 0usize };
    if g_bits == 0 {
        top_prod_acc_signed(b, acc, a, b_reg, s_shift, false, c0, h, pool, dirty);
    } else {
        let mut buf = Vec::with_capacity(g_bits + acc.len());
        buf.extend_from_slice(&dirty[..g_bits]);
        buf.extend_from_slice(acc);
        top_prod_acc_signed_general(b, &buf, a, b_reg, s_shift - g_bits, false, c0, h, pool, &dirty[g_bits..]);
    }
}

/// Dirty-guarded variant of `step0_bezout_bsearch_buf` for `cap < 680` (+3 effective bits of precision, ZERO extra qubits!).
pub(super) fn step0_bezout_bsearch_buf_guarded(
    b: &mut B,
    r_reg: &[QubitId],
    y_full: &[QubitId],
    tj: &[QubitId],
    q0_out: &[QubitId],
    gate: Option<QubitId>,
    w_acc: usize,
    y_hi: QubitId,
    fits_k: QubitId,
    acc: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ti = y_full.len();
    let b_len = tj.len();
    let q0_bits = q0_out.len();
    assert_eq!(acc.len(), w_acc + 1);
    let mut y_ext: Vec<QubitId> = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_full);
    y_ext.push(y_hi);

    let s_shift = r_reg.len() + tj.len() - w_acc;
    b.begin();
    top_prod_acc_dirty_guard(b, acc, r_reg, y_full, s_shift, c0, h, pool, dirty);
    let prod_rec = b.end();

    for k in (0..q0_bits).rev() {
        let cut = ti.saturating_sub(k);
        if cut < b_len {
            nz_probe(b, &tj[cut..], fits_k, gate, dirty);
            match gate {
                Some(g) => b.cx(g, fits_k),
                None => b.x(fits_k),
            }
        } else {
            match gate {
                Some(g) => b.cx(g, fits_k),
                None => b.x(fits_k),
            }
        }
        let nm = b_len.min(cut);
        if nm > 0 {
            cadd_fast(b, fits_k, &y_ext[k..], &tj[..nm], ti + 1, c0, h, pool, dirty);
        }
        b.play(&prod_rec, false);
        b.x(y_hi);
        b.and_c(fits_k, y_hi, c0);
        b.x(acc[w_acc]);
        b.ccx(c0, acc[w_acc], q0_out[k]);
        b.x(acc[w_acc]);
        b.and_u(fits_k, y_hi, c0);
        b.x(y_hi);
        b.play(&prod_rec, true);

        let toggle = |b: &mut B| match gate {
            Some(g) => b.ccx(g, q0_out[k], fits_k),
            None => b.cx(q0_out[k], fits_k),
        };
        toggle(b);
        if nm > 0 {
            csub_fast(b, fits_k, &y_ext[k..], &tj[..nm], ti + 1, c0, h, pool, dirty);
        }
        toggle(b);

        if cut < b_len {
            match gate {
                Some(g) => b.cx(g, fits_k),
                None => b.x(fits_k),
            }
            nz_probe(b, &tj[cut..], fits_k, gate, dirty);
        } else {
            match gate {
                Some(g) => b.cx(g, fits_k),
                None => b.x(fits_k),
            }
        }
    }
}

/// Dirty-guarded variant of `step0_bezout_test_ok_buf` for `cap < 680` (zero false negatives!).
pub(super) fn step0_bezout_test_ok_buf_guarded(
    b: &mut B,
    r_reg: &[QubitId],
    y_full: &[QubitId],
    tj: &[QubitId],
    step0_ok: QubitId,
    w_acc: usize,
    y_hi: QubitId,
    acc_ok: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ti = y_full.len();
    assert_eq!(acc_ok.len(), w_acc + 2);
    let mut y_ext: Vec<QubitId> = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_full);
    y_ext.push(y_hi);

    let s_shift = r_reg.len() + tj.len() - w_acc;
    b.begin();
    add_unsigned(b, &y_ext, tj, false, c0, h, pool, dirty);
    top_prod_acc_dirty_guard(b, acc_ok, r_reg, &y_ext, s_shift, c0, h, pool, dirty);
    let ok_rec = b.end();

    b.play(&ok_rec, false);
    b.x(acc_ok[w_acc]);
    b.x(acc_ok[w_acc + 1]);
    b.x(step0_ok);
    b.ccx(acc_ok[w_acc], acc_ok[w_acc + 1], step0_ok);
    b.x(acc_ok[w_acc + 1]);
    b.x(acc_ok[w_acc]);
    b.play(&ok_rec, true);
}

/// Exact GATED in-place Restoring division (ZERO separate `q_out` register!):
///   When `gate == Some(g)` and `g == 0`: exact NO-OP for ARBITRARY `a`!
///   When active (`0 <= a < d * 2^ql`, `d > 0`):
///     `a[0..dl+ql]` -> `(a[0..dl] = a % d, a[dl..dl+ql] = a // d)`.
pub fn div_rem_inplace_gated(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    ql: usize,
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let dl = d.len();
    if ql == 0 || dl == 0 { return; }
    assert!(a.len() >= dl + ql, "div_rem_inplace_gated: a.len()={} < dl({}) + ql({})", a.len(), dl, ql);
    match gate {
        Some(g) if div_nr_gated() => {
            // Gschlosse-Teiler: gated NON-restoring in-place division, bit-for-bit equal to the
            // restoring branch below on EVERY input (incl. overflow and gate=0 garbage).
            let mut avail: Vec<QubitId> = pool.to_vec();
            let alloc_extra = if avail.is_empty() && h != c0 { b.alloc_n(1) } else { vec![] };
            avail.extend_from_slice(&alloc_extra);
            let rctl = if avail.is_empty() { c0 } else { avail[0] };
            let work_pool = if avail.is_empty() { &[][..] } else { &avail[1..] };
            let gadd = |b: &mut B, ctl: QubitId, t: &[QubitId], sub: bool| {
                if h == c0 {
                    if sub { csub_zero_c0(b, ctl, t, d, dirty); } else { cadd_zero_c0(b, ctl, t, d, dirty); }
                } else if sub {
                    csub_fast(b, ctl, t, d, t.len(), c0, h, work_pool, dirty);
                } else {
                    cadd_fast(b, ctl, t, d, t.len(), c0, h, work_pool, dirty);
                }
            };
            gadd(b, g, &a[ql - 1..ql + dl], true);
            for k in (0..ql - 1).rev() {
                let s = a[k + dl + 1];
                let a_sl = &a[k..k + dl + 1];
                b.cx(g, s);
                for &w in a_sl { b.cx(s, w); }
                gadd(b, g, a_sl, false);
                for &w in a_sl { b.cx(s, w); }
            }
            b.and_c(g, a[dl], rctl);
            gadd(b, rctl, &a[..dl], false);
            b.and_u(g, a[dl], rctl);
            b.cx(g, a[dl]);
            b.free_n(&alloc_extra);
        }
        Some(g) => {
            let mut avail: Vec<QubitId> = pool.to_vec();
            let alloc_extra = if avail.is_empty() && h != c0 { b.alloc_n(1) } else { vec![] };
            avail.extend_from_slice(&alloc_extra);
            let rctl = if avail.is_empty() { c0 } else { avail[0] };
            let work_pool = if avail.is_empty() { &[][..] } else { &avail[1..] };
            for k in (0..ql).rev() {
                let a_sl = &a[k..k + dl + 1];
                if h == c0 {
                    csub_zero_c0(b, g, a_sl, d, dirty);
                    b.and_c(g, a_sl[dl], rctl);
                    cadd_zero_c0(b, rctl, &a_sl[..dl], d, dirty);
                    b.and_u(g, a_sl[dl], rctl);
                    b.cx(g, a_sl[dl]);
                } else {
                    csub_fast(b, g, a_sl, d, dl + 1, c0, h, work_pool, dirty);
                    b.and_c(g, a_sl[dl], rctl);
                    cadd_fast(b, rctl, &a_sl[..dl], d, dl, c0, h, work_pool, dirty);
                    b.and_u(g, a_sl[dl], rctl);
                    b.cx(g, a_sl[dl]);
                }
            }
            b.free_n(&alloc_extra);
        }
        None => {
            // Zero-ancilla non-restoring in-place division (exact bit-for-bit match to restoring).
            add_unsigned(b, &a[ql - 1..ql + dl], d, true, c0, h, pool, dirty);
            for k in (0..ql - 1).rev() {
                let s = a[k + dl + 1];
                let a_sl = &a[k..k + dl + 1];
                b.x(s);
                for &w in a_sl { b.cx(s, w); }
                add_unsigned(b, a_sl, d, false, c0, h, pool, dirty);
                for &w in a_sl { b.cx(s, w); }
            }
            if h == c0 {
                cadd_zero_c0(b, a[dl], &a[..dl], d, dirty);
            } else {
                cadd_fast(b, a[dl], &a[..dl], d, dl, c0, h, pool, dirty);
            }
            b.x(a[dl]);
        }
    }
}

/// Exact inverse of `div_rem_inplace_gated` when `a[dl..dl+ql] == 0` whenever `gate == 0` (ZERO `rctl`!).
pub fn div_rem_inplace_gated_inv_zero_rctl(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    ql: usize,
    gate: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let dl = d.len();
    if ql == 0 || dl == 0 { return; }
    assert!(a.len() >= dl + ql);
    b.begin();
    if div_nr_gated() {
        let gadd = |b: &mut B, ctl: QubitId, t: &[QubitId], sub: bool| {
            if h == c0 {
                if sub { csub_zero_c0(b, ctl, t, d, dirty); } else { cadd_zero_c0(b, ctl, t, d, dirty); }
            } else if sub {
                csub_fast(b, ctl, t, d, t.len(), c0, h, pool, dirty);
            } else {
                cadd_fast(b, ctl, t, d, t.len(), c0, h, pool, dirty);
            }
        };
        gadd(b, gate, &a[ql - 1..ql + dl], true);
        for k in (0..ql - 1).rev() {
            let s = a[k + dl + 1];
            let a_sl = &a[k..k + dl + 1];
            b.cx(gate, s);
            for &w in a_sl { b.cx(s, w); }
            gadd(b, gate, a_sl, false);
            for &w in a_sl { b.cx(s, w); }
        }
        gadd(b, a[dl], &a[..dl], false);
        b.cx(gate, a[dl]);
    } else {
        for k in (0..ql).rev() {
            let a_sl = &a[k..k + dl + 1];
            if h == c0 {
                csub_zero_c0(b, gate, a_sl, d, dirty);
                cadd_zero_c0(b, a_sl[dl], &a_sl[..dl], d, dirty);
            } else {
                csub_fast(b, gate, a_sl, d, dl + 1, c0, h, pool, dirty);
                cadd_fast(b, a_sl[dl], &a_sl[..dl], d, dl, c0, h, pool, dirty);
            }
            b.cx(gate, a_sl[dl]);
        }
    }
    let rec = b.end();
    b.play(&rec, true);
}

#[inline]
fn div_nr_gated() -> bool {
    std::env::var("NC90_DIV_NR").map(|v| v != "0").unwrap_or(true)
}

/// Exact inverse of `div_rem_inplace_gated`.
pub fn div_rem_inplace_gated_inv(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    ql: usize,
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let dl = d.len();
    if ql == 0 || dl == 0 { return; }
    let mut avail: Vec<QubitId> = pool.to_vec();
    let alloc_extra = if avail.is_empty() { b.alloc_n(1) } else { vec![] };
    avail.extend_from_slice(&alloc_extra);
    b.begin();
    div_rem_inplace_gated(b, a, d, ql, gate, c0, h, &avail, dirty);
    let rec = b.end();
    b.play(&rec, true);
    b.free_n(&alloc_extra);
}

fn rotate_stage_full(b: &mut B, v: &[QubitId], ck: QubitId, step: usize) {
    let n = v.len();
    let (mut gcd, mut r) = (n, step);
    while r != 0 { (gcd, r) = (r, gcd % r); }
    for start in 0..gcd {
        let mut i = start;
        loop {
            let j = (i + step) % n;
            if j == start { break; }
            cswap_regs(b, ck, &[v[i]], &[v[j]]);
            i = j;
        }
    }
}

/// Gated cyclic barrel rotation (`down == false`: left shift, `down == true`: right shift).
pub fn barrel_rot_gated(
    b: &mut B,
    v: &[QubitId],
    amt: &[QubitId],
    down: bool,
    gate: Option<QubitId>,
    tmp: QubitId,
) {
    let n = v.len();
    if n < 2 { return; }
    match gate {
        None => barrel_rot(b, v, amt, down),
        Some(g) => {
            for (k, &ck) in amt.iter().enumerate() {
                let sh = (1usize << k) % n;
                if sh == 0 { continue; }
                let step = if down { sh } else { n - sh };
                b.and_c(g, ck, tmp);
                rotate_stage_full(b, v, tmp, step);
                b.and_u(g, ck, tmp);
            }
        }
    }
}

/// Zero-ancilla `[v >= k]` (for small `v`, e.g. 3/4/5-bit) decomposed into disjoint binary cubes via `mcx_dirty`.
pub fn ge_const_cubes_mcx(
    b: &mut B,
    v: &[QubitId],
    k: usize,
    target: QubitId,
    extra_ctrls: &[QubitId],
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let n = v.len();
    if k == 0 {
        mcx_dirty(b, extra_ctrls, target, dirty);
        return;
    }
    if k >= (1usize << n) {
        return;
    }
    let emit_cube = |b: &mut B, prefix_from: usize, val: usize| {
        let mut ctrls: Vec<QubitId> = Vec::with_capacity(extra_ctrls.len() + (n - prefix_from));
        ctrls.extend_from_slice(extra_ctrls);
        for bit in prefix_from..n {
            if ((val >> bit) & 1) == 0 { b.x(v[bit]); }
            ctrls.push(v[bit]);
        }
        mcx_dirty(b, &ctrls, target, dirty);
        for bit in prefix_from..n {
            if ((val >> bit) & 1) == 0 { b.x(v[bit]); }
        }
    };
    // Compare cube count of [v >= k] (1 + zeros(k)) vs [v < k] (1 + ones(k)):
    // e.g. k=1 has 5 cubes for [v >= 1] vs just 1 cube (v==0) for 1^[v < 1]!
    let ge_cubes = (n - k.count_ones() as usize) + 1;
    let lt_cubes = k.count_ones() as usize + 1;
    if lt_cubes < ge_cubes {
        mcx_dirty(b, extra_ctrls, target, dirty);
        for i in (0..n).rev() {
            if ((k >> i) & 1) == 1 {
                let val = k & !((1usize << (i + 1)) - 1);
                emit_cube(b, i, val);
            }
        }
        return;
    }
    for i in (0..n).rev() {
        if ((k >> i) & 1) == 0 {
            let val = (k & !((1usize << (i + 1)) - 1)) | (1usize << i);
            emit_cube(b, i, val);
        }
    }
    emit_cube(b, 0, k);
}

/// Zero-ancilla `v == val` (AND `extra_ctrls`) -> flips `target` via `mcx_dirty`.
pub fn eq_const_mcx(
    b: &mut B,
    v: &[QubitId],
    val: usize,
    target: QubitId,
    extra_ctrls: &[QubitId],
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let n = v.len();
    if val >= (1usize << n) { return; }
    let mut ctrls: Vec<QubitId> = Vec::with_capacity(extra_ctrls.len() + n);
    ctrls.extend_from_slice(extra_ctrls);
    for bit in 0..n {
        if ((val >> bit) & 1) == 0 { b.x(v[bit]); }
        ctrls.push(v[bit]);
    }
    mcx_dirty(b, &ctrls, target, dirty);
    for bit in 0..n {
        if ((val >> bit) & 1) == 0 { b.x(v[bit]); }
    }
}

/// Zero-ancilla `v1 == val1 && v2 >= k2` (AND `extra_ctrls`) -> flips `target` via `mcx_dirty`.
pub fn eq_and_ge_cubes_mcx(
    b: &mut B,
    v1: &[QubitId],
    val1: usize,
    v2: &[QubitId],
    k2: usize,
    target: QubitId,
    extra_ctrls: &[QubitId],
    dirty: &[QubitId],
) {
    let n1 = v1.len();
    if val1 >= (1usize << n1) || k2 >= (1usize << v2.len()) { return; }
    let mut ctrls: Vec<QubitId> = Vec::with_capacity(extra_ctrls.len() + n1);
    ctrls.extend_from_slice(extra_ctrls);
    for bit in 0..n1 {
        if ((val1 >> bit) & 1) == 0 { b.x(v1[bit]); }
        ctrls.push(v1[bit]);
    }
    ge_const_cubes_mcx(b, v2, k2, target, &ctrls, dirty);
    for bit in 0..n1 {
        if ((val1 >> bit) & 1) == 0 { b.x(v1[bit]); }
    }
}

/// Zero-ancilla `v1 == val1 && v2 == val2` (AND `extra_ctrls`) -> flips `target` via `mcx_dirty`.
pub fn eq_pair_mcx(
    b: &mut B,
    v1: &[QubitId],
    val1: usize,
    v2: &[QubitId],
    val2: usize,
    target: QubitId,
    extra_ctrls: &[QubitId],
    dirty: &[QubitId],
) {
    let n1 = v1.len();
    let n2 = v2.len();
    if val1 >= (1usize << n1) || val2 >= (1usize << n2) { return; }
    let mut ctrls: Vec<QubitId> = Vec::with_capacity(extra_ctrls.len() + n1 + n2);
    ctrls.extend_from_slice(extra_ctrls);
    for bit in 0..n1 {
        if ((val1 >> bit) & 1) == 0 { b.x(v1[bit]); }
        ctrls.push(v1[bit]);
    }
    eq_const_mcx(b, v2, val2, target, &ctrls, dirty);
    for bit in 0..n1 {
        if ((val1 >> bit) & 1) == 0 { b.x(v1[bit]); }
    }
}

/// ZERO-`q0` In-Place Bézout Step 0 (forward):
///   Stores `q_cap = min(q_0, q_lim)` directly into `q_reg`'s `L + 1` top zero slots + 1 wire `q0_msb`!
///   Wave 6 upgrades:
///     - `cut`: sliced-prefix offset (`s_base = 256 - cut`, 3x faster Phase 1!)
///     - Dirty-guarded `top_prod_acc_dirty_guard` (`G = 8` dirty low guard bits -> `[0, +1]` ULP!)
///     - Optional `zoom`: 2-Pass Zoom-In comparator (`2 * w_acc - 1` bits of precision for 1 Q!)
pub fn step0_zero_q0_bezout_fwd(
    b: &mut B,
    r_reg: &[QubitId],
    y_full: &[QubitId],
    q_reg: &[QubitId],
    lzt: &[QubitId],
    lzt_max: usize,
    q0_msb_opt: Option<QubitId>,
    gate: Option<QubitId>,
    w_acc: usize,
    cut: usize,
    y_hi_opt: Option<QubitId>,
    acc: &[QubitId],
    zoom: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let ti = y_full.len();
    let tprev = ti - 1;
    assert_eq!(q_reg.len(), ti);
    assert_eq!(acc.len(), w_acc + 1);
    assert!(acc.len() >= 2);
    let s_base = 256usize - cut;
    let use_dg = zoom.is_some() || w_acc < 15 || (super::lehmer_pl::lehmer_q_cap() <= 658 && w_acc < 18) || (tprev + cut == 117 && w_acc < 23) || (super::lehmer_pl::lehmer_q_cap() < 680 && super::lehmer_pl::low_lambda_mode());
    let dirty_clean: Vec<QubitId> = if let Some(z) = zoom {
        dirty.iter().copied().filter(|&q| q != z).collect()
    } else {
        dirty.to_vec()
    };
    let dirty = &dirty_clean[..];
    let use_3pass = zoom.is_some() && w_acc <= 6 && acc.len() >= 5;
    let g_fwd = if use_3pass { 12usize } else { 8usize };
    let g_skip = if use_dg && dirty.len() >= acc.len() + g_fwd + 12 && (s_base - w_acc) >= g_fwd { g_fwd } else { 0usize };
    let mcx_d = &dirty[g_skip..];
    let h_cadd = if h == c0 { acc[1] } else { h };
    let h_csub = if h == c0 { acc[2] } else { h };

    let mut y_ext: Vec<QubitId> = Vec::with_capacity(ti + usize::from(y_hi_opt.is_some()));
    y_ext.extend_from_slice(y_full);
    if let Some(yh) = y_hi_opt { y_ext.push(yh); }
    let y_ext_len = y_ext.len();

    b.begin();
    if use_dg {
        top_prod_acc_dirty_guard_g(b, acc, r_reg, y_full, s_base - w_acc, g_fwd, c0, h, pool, dirty);
    } else {
        top_prod_acc_signed(b, acc, r_reg, y_full, s_base - w_acc, false, c0, h, pool, dirty);
    }
    let prod_rec = b.end();

    let prod_fine_opt = zoom.map(|_| {
        let prec_fine = if use_3pass {
            (2 * w_acc - 2).min(s_base.saturating_sub(g_fwd + 1))
        } else {
            (2 * w_acc - 1).min(s_base.saturating_sub(g_fwd + 1))
        };
        let acc_f = if use_3pass { &acc[..w_acc] } else { acc };
        b.begin();
        top_prod_acc_dirty_guard_g(b, acc_f, r_reg, y_full, s_base - prec_fine, g_fwd, c0, h, pool, dirty);
        b.end()
    });
    let use_4pass = use_3pass && w_acc == 5 && super::lehmer_pl::lehmer_q_cap() <= 657;
    let prod_fine3_opt = if use_3pass {
        let prec3 = if use_4pass { (3 * w_acc - 5).min(22) } else { (3 * w_acc - 4).min(22) }.min(s_base.saturating_sub(g_fwd + 1));
        let dst3 = if use_4pass { &acc[..w_acc - 1] } else { &acc[..w_acc] };
        b.begin();
        top_prod_acc_dirty_guard_g(b, dst3, r_reg, y_full, s_base - prec3, g_fwd, c0, h, pool, dirty);
        Some(b.end())
    } else {
        None
    };
    let prod_fine4_opt = if use_4pass {
        let prec4 = (4 * w_acc - 8).min(22).min(s_base.saturating_sub(g_fwd + 1));
        b.begin();
        top_prod_acc_dirty_guard_g(b, &acc[..w_acc - 1], r_reg, y_full, s_base - prec4, g_fwd, c0, h, pool, dirty);
        Some(b.end())
    } else {
        None
    };

    // Helper: toggle `z ^= [gate &] (acc == 2^w - 1)` and `(acc == 2^w)` using mcx_d
    let toggle_all1 = |b: &mut B, z: QubitId| {
        b.x(acc[w_acc]);
        if let Some(g) = gate {
            let mut c = Vec::with_capacity(acc.len() + 1);
            c.push(g);
            c.extend_from_slice(acc);
            mcx_dirty(b, &c, z, mcx_d);
        } else {
            mcx_dirty(b, acc, z, mcx_d);
        }
        b.x(acc[w_acc]);
    };
    let toggle_pow2 = |b: &mut B, z: QubitId| {
        for &q in &acc[..w_acc] { b.x(q); }
        if let Some(g) = gate {
            let mut c = Vec::with_capacity(acc.len() + 1);
            c.push(g);
            c.extend_from_slice(acc);
            mcx_dirty(b, &c, z, mcx_d);
        } else {
            mcx_dirty(b, acc, z, mcx_d);
        }
        for &q in &acc[..w_acc] { b.x(q); }
    };

    // Helper: flip `q_dst` iff `extra_cond & no_overflow & [r_reg * y_full < 2^{s_base}]`
    // When `y_hi_opt == None` (Zero-`y_hi`, `-1 Q`!), `no_overflow` is exact `[a_ovf >= d_ovf]` via `ge_probe_mcx`!
    let eval_lt_and_flip = |b: &mut B, q_dst: QubitId, step_ge: Option<usize>, extra_bits: &[QubitId], a_ovf: &[QubitId], d_ovf: &[QubitId]| {
        let flip_with = |b: &mut B, flag_bits: &[QubitId]| {
            if let Some(yh) = y_hi_opt {
                b.x(yh);
                let mut c = Vec::with_capacity(flag_bits.len() + extra_bits.len() + 2);
                if let Some(g) = gate { c.push(g); }
                c.extend_from_slice(extra_bits);
                c.push(yh);
                c.extend_from_slice(flag_bits);
                if let Some(k) = step_ge {
                    ge_const_cubes_mcx(b, lzt, k, q_dst, &c, mcx_d);
                } else {
                    mcx_dirty(b, &c, q_dst, mcx_d);
                }
                b.x(yh);
            } else {
                let mut c = Vec::with_capacity(flag_bits.len() + extra_bits.len() + 1);
                if let Some(g) = gate { c.push(g); }
                c.extend_from_slice(extra_bits);
                c.extend_from_slice(flag_bits);
                let lzt_ge = step_ge.map(|k| (lzt, k));
                ge_probe_mcx(b, a_ovf, d_ovf, q_dst, &c, lzt_ge, c0, pool, mcx_d);
            }
        };
        if let (Some(z), Some(prod_fine)) = (zoom, prod_fine_opt.as_ref()) {
            // Pass 1 (coarse w_acc)
            b.play(&prod_rec, false);
            toggle_all1(b, z);
            b.x(acc[w_acc]);
            b.x(z);
            flip_with(b, &[acc[w_acc], z]);
            b.x(z);
            b.x(acc[w_acc]);
            toggle_pow2(b, z);
            b.play(&prod_rec, true);

            if let (Some(prod_fine3), Some(prod_fine4)) = (prod_fine3_opt.as_ref(), prod_fine4_opt.as_ref()) {
                // Pebble-stack 4-Pass Zoom-In (w_acc == 5 -> 13 bits precision, ZERO pebble collision!):
                // z1 = z, z2 = acc[w_acc], z3 = acc[w_acc - 1], Pass 3 & 4 into acc[..w_acc - 1]!
                let z2 = acc[w_acc];
                let z3 = acc[w_acc - 1];
                let top2 = w_acc - 1;
                let top3 = w_acc - 2;
                let acc_f3 = &acc[..w_acc - 1];
                let toggle_z2 = |b: &mut B| {
                    let mut c = Vec::with_capacity(w_acc + 1);
                    c.push(z);
                    c.extend_from_slice(&acc[..w_acc]);
                    mcx_dirty(b, &c, z2, mcx_d);
                    for &q in &acc[..w_acc] { b.x(q); }
                    mcx_dirty(b, &c, z2, mcx_d);
                    for &q in &acc[..w_acc] { b.x(q); }
                };
                let toggle_z3 = |b: &mut B| {
                    let mut c = Vec::with_capacity(w_acc);
                    c.push(z2);
                    c.extend_from_slice(acc_f3);
                    mcx_dirty(b, &c, z3, mcx_d);
                    for &q in acc_f3 { b.x(q); }
                    mcx_dirty(b, &c, z3, mcx_d);
                    for &q in acc_f3 { b.x(q); }
                };
                b.play(prod_fine, false);
                toggle_z2(b);
                b.x(z2);
                flip_with(b, &[z, acc[top2], z2]);
                b.x(z2);
                b.play(prod_fine, true);

                b.play(prod_fine3, false);
                toggle_z3(b);
                b.x(z3);
                flip_with(b, &[z2, acc[top3], z3]);
                b.x(z3);
                b.play(prod_fine3, true);

                b.play(prod_fine4, false);
                flip_with(b, &[z3, acc[top3]]);
                b.play(prod_fine4, true);

                b.play(prod_fine3, false);
                toggle_z3(b);
                b.play(prod_fine3, true);

                b.play(prod_fine, false);
                toggle_z2(b);
                b.play(prod_fine, true);
            } else if let Some(prod_fine3) = prod_fine3_opt.as_ref() {
                // 3-Pass Zoom-In: borrow z2 = acc[w_acc] on acc[..w_acc] (top bit = acc[w_acc - 1])
                let z2 = acc[w_acc];
                let top2 = w_acc - 1;
                let toggle_z2 = |b: &mut B| {
                    let mut c = Vec::with_capacity(w_acc + 1);
                    c.push(z);
                    c.extend_from_slice(&acc[..w_acc]);
                    mcx_dirty(b, &c, z2, mcx_d);
                    for &q in &acc[..w_acc] { b.x(q); }
                    mcx_dirty(b, &c, z2, mcx_d);
                    for &q in &acc[..w_acc] { b.x(q); }
                };
                b.play(prod_fine, false);
                toggle_z2(b);
                b.x(z2);
                flip_with(b, &[z, acc[top2], z2]);
                b.x(z2);
                b.play(prod_fine, true);

                b.play(prod_fine3, false);
                flip_with(b, &[z2, acc[top2]]);
                b.play(prod_fine3, true);

                b.play(prod_fine, false);
                toggle_z2(b);
                b.play(prod_fine, true);
            } else {
                // Pass 2 (fine 2*w_acc - 1 bits mod 2^{w_acc + 1})
                b.play(prod_fine, false);
                flip_with(b, &[z, acc[w_acc]]);
                b.play(prod_fine, true);
            }

            // Uncompute z
            b.play(&prod_rec, false);
            toggle_pow2(b, z);
            toggle_all1(b, z);
            b.play(&prod_rec, true);
        } else {
            b.play(&prod_rec, false);
            b.x(acc[w_acc]);
            flip_with(b, &[acc[w_acc]]);
            b.x(acc[w_acc]);
            b.play(&prod_rec, true);
        }
    };

    barrel_rot_gated(b, &q_reg[..tprev], lzt, false, gate, acc[0]);

    let do_top_bit = |b: &mut B, sh: usize, q_dst: QubitId, guard_msb: bool| {
        match gate {
            Some(g) => cadd_fast(b, g, &y_ext[sh..], &q_reg[..tprev], y_ext_len - sh, c0, h_cadd, pool, dirty),
            None => add_unsigned(b, &y_ext[sh..], &q_reg[..tprev], false, c0, h, pool, dirty),
        }
        if guard_msb {
            // Exact identity without aliasing d_ovf[m-1] inside ge_probe_mcx:
            // d[m-1]==1 && a>=d  <=>  d[m-1]==1 && a[m-1]==1 && a[..m-1]>=d[..m-1]!
            let a_sl = &y_full[sh..];
            let d_sl = &q_reg[..tprev];
            if y_hi_opt.is_none() {
                let m = a_sl.len().min(d_sl.len());
                eval_lt_and_flip(b, q_dst, None, &[d_sl[m - 1], a_sl[m - 1]], &a_sl[..m - 1], &d_sl[..m - 1]);
            } else {
                eval_lt_and_flip(b, q_dst, None, &[q_reg[tprev - 1]], a_sl, d_sl);
            }
        } else {
            eval_lt_and_flip(b, q_dst, None, &[], &y_full[sh..], &q_reg[..tprev]);
        }
        match gate {
            Some(g) => {
                b.x(q_dst);
                b.and_c(g, q_dst, acc[0]);
                csub_fast(b, acc[0], &y_ext[sh..], &q_reg[..tprev], y_ext_len - sh, c0, h_cadd, pool, dirty);
                b.and_u(g, q_dst, acc[0]);
                b.x(q_dst);
            }
            None => {
                b.x(q_dst);
                csub_fast(b, q_dst, &y_ext[sh..], &q_reg[..tprev], y_ext_len - sh, c0, h_cadd, pool, dirty);
                b.x(q_dst);
            }
        }
    };

    if let Some(q0_msb) = q0_msb_opt {
        do_top_bit(b, 1, q0_msb, false);
    } else {
        // Zero-q0_msb (-1 Q EXACT!): guard sh=1 on q_reg[tprev-1] (==1 iff clz<=lzt_max),
        // then (q_reg<<1) >= 2^{tprev} => y_full[tprev] == q0_msb identically on 100% of inputs!
        do_top_bit(b, 1, q_reg[tprev], true);
        b.cx(y_full[tprev], q_reg[tprev]);
    }
    do_top_bit(b, 0, q_reg[tprev], false);

    for step in 0..lzt_max {
        let m = tprev - step;
        if m < 2 { break; }
        match gate {
            None => ge_const_cubes_mcx(b, lzt, step + 1, acc[0], &[], dirty),
            Some(g) => ge_const_cubes_mcx(b, lzt, step + 1, acc[0], &[g], dirty),
        }
        for j in 0..m - 1 {
            cswap_regs(b, acc[0], &[q_reg[j]], &[q_reg[j + 1]]);
        }
        cadd_fast(b, acc[0], &y_ext, &q_reg[..m - 1], y_ext_len, c0, h_cadd, pool, dirty);
        match gate {
            None => ge_const_cubes_mcx(b, lzt, step + 1, acc[0], &[], dirty),
            Some(g) => ge_const_cubes_mcx(b, lzt, step + 1, acc[0], &[g], dirty),
        }

        eval_lt_and_flip(b, q_reg[m - 1], Some(step + 1), &[], y_full, &q_reg[..m - 1]);

        match gate {
            None => ge_const_cubes_mcx(b, lzt, step + 1, acc[0], &[], dirty),
            Some(g) => ge_const_cubes_mcx(b, lzt, step + 1, acc[0], &[g], dirty),
        }
        b.x(q_reg[m - 1]);
        b.and_c(acc[0], q_reg[m - 1], acc[1]);
        csub_fast(b, acc[1], &y_ext, &q_reg[..m - 1], y_ext_len, c0, h_csub, pool, dirty);
        b.and_u(acc[0], q_reg[m - 1], acc[1]);
        b.x(q_reg[m - 1]);
        match gate {
            None => ge_const_cubes_mcx(b, lzt, step + 1, acc[0], &[], dirty),
            Some(g) => ge_const_cubes_mcx(b, lzt, step + 1, acc[0], &[g], dirty),
        }
    }
}

/// ZERO-`q0` `step0_ok` test after `step0_zero_q0_bezout_fwd` (ZERO `ge_chain`, ZERO `active`, optional 2/3-Pass Zoom-In!).
/// When `y_hi_opt == None`, borrows `acc_in[w_acc]` as `y_hi` (leaving `w_ok = w_acc - 1` clean bits, 1 integer bit)!
pub fn step0_zero_q0_bezout_test_ok(
    b: &mut B,
    r_reg: &[QubitId],
    y_full: &[QubitId],
    q_reg: &[QubitId],
    lzt: &[QubitId],
    lzt_max: usize,
    step0_ok: QubitId,
    w_acc: usize,
    cut: usize,
    y_hi_opt: Option<QubitId>,
    acc_in: &[QubitId],
    zoom: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let ti = y_full.len();
    let tprev = ti - 1;
    let lo_uncond = tprev.saturating_sub(lzt_max);
    let (y_hi, w_ok, acc) = if let Some(yh) = y_hi_opt {
        (yh, w_acc, acc_in)
    } else {
        (acc_in[w_acc], w_acc - 1, &acc_in[..w_acc])
    };
    let mut y_ext: Vec<QubitId> = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_full);
    y_ext.push(y_hi);

    b.begin();
    if lo_uncond > 0 {
        add_unsigned(b, &y_ext, &q_reg[..lo_uncond], false, c0, h, pool, dirty);
    }
    for i in lo_uncond..tprev {
        let thresh = tprev - i;
        ge_const_cubes_mcx(b, lzt, thresh, acc[1], &[], dirty);
        b.x(acc[1]);
        b.and_c(acc[1], q_reg[i], acc[0]);
        add_const_u64(b, &y_ext[i..], 1, Some(acc[0]), false, dirty);
        b.and_u(acc[1], q_reg[i], acc[0]);
        b.x(acc[1]);
        ge_const_cubes_mcx(b, lzt, thresh, acc[1], &[], dirty);
    }
    let add_rec = b.end();

    let s_base = 256usize - cut;
    let use_dg = zoom.is_some() || w_ok < 16 || (super::lehmer_pl::lehmer_q_cap() <= 658 && w_ok < 18) || (super::lehmer_pl::lehmer_q_cap() < 680 && super::lehmer_pl::low_lambda_mode());
    let use_3pass_ok = zoom.is_some() && w_ok <= 6 && acc.len() >= 5;
    let g_ok = if use_3pass_ok { 12usize } else { 8usize };
    let g_skip = if use_dg && dirty.len() >= acc.len() + g_ok + 12 && (s_base - w_ok) >= g_ok { g_ok } else { 0usize };
    let mcx_d = &dirty[g_skip..];

    b.begin();
    if use_dg {
        top_prod_acc_dirty_guard_g(b, acc, r_reg, &y_ext, s_base - w_ok, g_ok, c0, h, pool, dirty);
    } else {
        top_prod_acc_signed(b, acc, r_reg, &y_ext, s_base - w_ok, false, c0, h, pool, dirty);
    }
    let ok_prod = b.end();

    b.play(&add_rec, false);
    if let Some(z) = zoom {
        let prec_fine = if use_3pass_ok {
            (2 * w_ok - 2).max(w_ok + 1).min(24).min(s_base.saturating_sub(g_ok + 1))
        } else {
            (2 * w_ok - 1).min(24).min(s_base.saturating_sub(9))
        };
        let acc_f = if use_3pass_ok { &acc[..w_ok] } else { acc };
        b.begin();
        top_prod_acc_dirty_guard_g(b, acc_f, r_reg, &y_ext, s_base - prec_fine, g_ok, c0, h, pool, dirty);
        let ok_prod_fine = b.end();

        let toggle_zone = |b: &mut B| {
            b.x(acc[w_ok]);
            mcx_dirty(b, acc, z, mcx_d);
            b.x(acc[w_ok]);
            for &q in &acc[..w_ok] { b.x(q); }
            mcx_dirty(b, acc, z, mcx_d);
            for &q in &acc[..w_ok] { b.x(q); }
        };

        b.play(&ok_prod, false);
        toggle_zone(b);
        b.x(z);
        b.ccx(z, acc[w_ok], step0_ok);
        b.x(z);
        b.play(&ok_prod, true);

        if use_3pass_ok {
            let z2 = acc[w_ok];
            let top2 = w_ok - 1;
            let use_4pass_ok = w_ok == 5 && super::lehmer_pl::lehmer_q_cap() <= 657;
            let prec3 = if use_4pass_ok { (3 * w_ok - 5).min(24) } else { (3 * w_ok - 4).min(24) }.min(s_base.saturating_sub(g_ok + 1));
            let dst3 = if use_4pass_ok { &acc[..w_ok - 1] } else { acc_f };
            b.begin();
            top_prod_acc_dirty_guard_g(b, dst3, r_reg, &y_ext, s_base - prec3, g_ok, c0, h, pool, dirty);
            let ok_prod3 = b.end();
            let toggle_z2 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_ok + 1);
                c.push(z);
                c.extend_from_slice(acc_f);
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
            };
            b.play(&ok_prod_fine, false);
            toggle_z2(b);
            b.x(acc_f[top2]);
            b.x(z2);
            mcx_dirty(b, &[z, acc_f[top2], z2], step0_ok, mcx_d);
            b.x(z2);
            b.x(acc_f[top2]);
            b.play(&ok_prod_fine, true);

            if use_4pass_ok {
                let z3 = acc[w_ok - 1];
                let top3 = w_ok - 2;
                let acc_f3 = &acc[..w_ok - 1];
                let prec4 = (4 * w_ok - 8).min(24).min(s_base.saturating_sub(g_ok + 1));
                b.begin();
                top_prod_acc_dirty_guard_g(b, acc_f3, r_reg, &y_ext, s_base - prec4, g_ok, c0, h, pool, dirty);
                let ok_prod4 = b.end();
                let toggle_z3 = |b: &mut B| {
                    let mut c = Vec::with_capacity(w_ok);
                    c.push(z2);
                    c.extend_from_slice(acc_f3);
                    mcx_dirty(b, &c, z3, mcx_d);
                    for &q in acc_f3 { b.x(q); }
                    mcx_dirty(b, &c, z3, mcx_d);
                    for &q in acc_f3 { b.x(q); }
                };

                b.play(&ok_prod3, false);
                toggle_z3(b);
                b.x(acc_f3[top3]);
                b.x(z3);
                mcx_dirty(b, &[z2, acc_f3[top3], z3], step0_ok, mcx_d);
                b.x(z3);
                b.x(acc_f3[top3]);
                b.play(&ok_prod3, true);

                b.play(&ok_prod4, false);
                b.x(acc_f3[top3]);
                b.ccx(z3, acc_f3[top3], step0_ok);
                b.x(acc_f3[top3]);
                b.play(&ok_prod4, true);

                b.play(&ok_prod3, false);
                toggle_z3(b);
                b.play(&ok_prod3, true);
            } else {
                b.play(&ok_prod3, false);
                b.x(acc_f[top2]);
                b.ccx(z2, acc_f[top2], step0_ok);
                b.x(acc_f[top2]);
                b.play(&ok_prod3, true);
            }

            b.play(&ok_prod_fine, false);
            toggle_z2(b);
            b.play(&ok_prod_fine, true);
        } else {
            b.play(&ok_prod_fine, false);
            b.x(acc[w_ok]);
            b.ccx(z, acc[w_ok], step0_ok);
            b.x(acc[w_ok]);
            b.play(&ok_prod_fine, true);
        }

        b.play(&ok_prod, false);
        toggle_zone(b);
        b.play(&ok_prod, true);
    } else {
        b.play(&ok_prod, false);
        b.cx(acc[w_ok], step0_ok);
        b.play(&ok_prod, true);
    }
    b.play(&add_rec, true);
}

/// ZERO-`q0` Phase 3 (erase-only suffix): given `y_full` and `q_reg` ALREADY advanced by
/// `step0_zero_q0_bezout_fwd` gated on `step0_ok`, erases `q0` in place and restores `q_reg = t_j`!
pub fn step0_zero_q0_bezout_erase_only(
    b: &mut B,
    y_full: &[QubitId],
    q_reg: &[QubitId],
    lzt: &[QubitId],
    lzt_max: usize,
    q0_msb: QubitId,
    step0_ok: QubitId,
    y_hi: QubitId,
    acc: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    step0_zero_q0_bezout_erase_only_ex(
        b, y_full, q_reg, lzt, lzt_max, q0_msb, step0_ok, y_hi, acc, c0, h, pool, dirty,
    );
}

/// Extended ZERO-`q0` Phase 3 erase-only suffix: erases `q0_msb`, `q_reg[tprev]`, and
/// `q_reg[tprev - lzt .. tprev]` in place using ZERO extra qubits!
/// - When `lzt_max <= acc.len()`: runs the 1-pass algorithm directly in `acc[0..lzt_max]`.
/// - When `lzt_max > acc.len()` (requires `acc.len() >= 4` and `lzt_max <= 2 * (acc.len() - 2)`):
///   runs the exact 2-pass `S = acc.len() - 2` algorithm, parking the lower `S` quotient bits in
///   `q_reg[0..S]` (which is provably `|0>` after `S` shifts) and erasing them via `(y >> d) >= t_j`!
pub fn step0_zero_q0_bezout_erase_only_ex(
    b: &mut B,
    y_full: &[QubitId],
    q_reg: &[QubitId],
    lzt: &[QubitId],
    lzt_max: usize,
    q0_msb: QubitId,
    step0_ok: QubitId,
    y_hi: QubitId,
    acc: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ti = y_full.len();
    let tprev = ti - 1;
    let active = y_hi;
    if lzt_max <= acc.len() {
        for s in (0..lzt_max).rev() {
            let m = tprev - s;
            if m < 2 { continue; }
            let slot = acc[s];
            ge_const_cubes_mcx(b, lzt, s + 1, active, &[step0_ok], dirty);

            cswap_regs(b, active, &[q_reg[m - 1]], &[slot]);
            csub_fast(b, slot, y_full, &q_reg[..m - 1], ti, c0, h, pool, dirty);
            for j in (0..m - 1).rev() {
                cswap_regs(b, active, &[q_reg[j]], &[q_reg[j + 1]]);
            }

            ge_const_cubes_mcx(b, lzt, s + 1, active, &[step0_ok], dirty);
        }
        csub_fast(b, q_reg[tprev], y_full, &q_reg[..tprev], ti, c0, h, pool, dirty);
        csub_fast(b, q0_msb, &y_full[1..], &q_reg[..tprev], ti - 1, c0, h, pool, dirty);

        barrel_rot_gated(b, &q_reg[..tprev], lzt, true, Some(step0_ok), active);
        for s in (0..lzt_max).rev() {
            let m = tprev - s;
            if m < 2 { continue; }
            let slot = acc[s];
            ge_const_cubes_mcx(b, lzt, s + 1, active, &[step0_ok], dirty);

            cadd_fast(b, slot, y_full, &q_reg[..m - 1], ti, c0, h, pool, dirty);
            ge_probe(b, y_full, &q_reg[..m - 1], slot, Some(active), c0, dirty);
            for j in (0..m - 1).rev() {
                cswap_regs(b, active, &[q_reg[j]], &[q_reg[j + 1]]);
            }

            ge_const_cubes_mcx(b, lzt, s + 1, active, &[step0_ok], dirty);
        }
        cadd_fast(b, q_reg[tprev], y_full, &q_reg[..tprev], ti, c0, h, pool, dirty);
        ge_probe(b, y_full, &q_reg[..tprev], q_reg[tprev], Some(step0_ok), c0, dirty);
        cadd_fast(b, q0_msb, &y_full[1..], &q_reg[..tprev], ti - 1, c0, h, pool, dirty);
        ge_probe(b, &y_full[1..], &q_reg[..tprev], q0_msb, Some(step0_ok), c0, dirty);

        barrel_rot_gated(b, &q_reg[..tprev], lzt, true, Some(step0_ok), active);
        return;
    }

    assert!(
        acc.len() >= 4 && lzt_max <= 2 * (acc.len() - 2),
        "step0_zero_q0_bezout_erase_only_ex 2-pass: acc.len()={} cannot cover lzt_max={}",
        acc.len(),
        lzt_max
    );
    let big = acc[0];
    let tmp = acc[1];
    let s_acc = &acc[2..];
    let s_cap = s_acc.len();

    ge_const_cubes_mcx(b, lzt, s_cap + 1, big, &[step0_ok], dirty);

    // 1a. Batch 1b (big == 1): peel the lowest s_cap bits into s_acc[0..s_cap]
    for s in (0..lzt_max).rev() {
        let m = tprev - s;
        if m < 2 { continue; }
        ge_const_cubes_mcx(b, lzt, s + 1, active, &[big], dirty);
        if s + s_cap + 1 <= lzt_max {
            ge_const_cubes_mcx(b, lzt, s + s_cap + 1, active, &[big], dirty);
        }
        for j in 0..(s_cap - 1) {
            cswap_regs(b, active, &[s_acc[j]], &[s_acc[j + 1]]);
        }
        cswap_regs(b, active, &[q_reg[m - 1]], &[s_acc[s_cap - 1]]);
        b.and_c(active, s_acc[s_cap - 1], tmp);
        csub_fast(b, tmp, y_full, &q_reg[..m - 1], ti, c0, h, pool, dirty);
        b.and_u(active, s_acc[s_cap - 1], tmp);
        for j in (0..m - 1).rev() {
            cswap_regs(b, active, &[q_reg[j]], &[q_reg[j + 1]]);
        }
        if s + s_cap + 1 <= lzt_max {
            ge_const_cubes_mcx(b, lzt, s + s_cap + 1, active, &[big], dirty);
        }
        ge_const_cubes_mcx(b, lzt, s + 1, active, &[big], dirty);
    }

    // Park s_acc[0..s_cap] -> q_reg[0..s_cap] (provably |0> when big == 1!), freeing s_acc for Batch 2!
    cswap_regs(b, big, &q_reg[..s_cap], s_acc);

    // 1b. Batch 1a (big == 0, lzt <= s_cap)
    b.x(big);
    for s in (0..s_cap).rev() {
        let m = tprev - s;
        if m < 2 { continue; }
        ge_const_cubes_mcx(b, lzt, s + 1, active, &[step0_ok, big], dirty);
        cswap_regs(b, active, &[q_reg[m - 1]], &[s_acc[s]]);
        b.and_c(active, s_acc[s], tmp);
        csub_fast(b, tmp, y_full, &q_reg[..m - 1], ti, c0, h, pool, dirty);
        b.and_u(active, s_acc[s], tmp);
        for j in (0..m - 1).rev() {
            cswap_regs(b, active, &[q_reg[j]], &[q_reg[j + 1]]);
        }
        ge_const_cubes_mcx(b, lzt, s + 1, active, &[step0_ok, big], dirty);
    }
    b.x(big);

    // 1c. Batch 2 (big == 1, lzt > s_cap)
    for s in (0..lzt_max.saturating_sub(s_cap)).rev() {
        let m = tprev - s;
        if m < s_cap + 2 { continue; }
        ge_const_cubes_mcx(b, lzt, s + s_cap + 1, active, &[big], dirty);
        cswap_regs(b, active, &[q_reg[m - 1]], &[s_acc[s]]);
        b.and_c(active, s_acc[s], tmp);
        csub_fast(b, tmp, &y_full[s_cap..], &q_reg[s_cap..m - 1], ti - s_cap, c0, h, pool, dirty);
        b.and_u(active, s_acc[s], tmp);
        for j in (s_cap..m - 1).rev() {
            cswap_regs(b, active, &[q_reg[j]], &[q_reg[j + 1]]);
        }
        ge_const_cubes_mcx(b, lzt, s + s_cap + 1, active, &[big], dirty);
    }

    // 1d. Subtract q_reg[tprev] and q0_msb
    b.x(big);
    b.and_c(big, q_reg[tprev], tmp);
    csub_fast(b, tmp, y_full, &q_reg[..tprev], ti, c0, h, pool, dirty);
    b.and_u(big, q_reg[tprev], tmp);
    b.and_c(big, q0_msb, tmp);
    csub_fast(b, tmp, &y_full[1..], &q_reg[..tprev], ti - 1, c0, h, pool, dirty);
    b.and_u(big, q0_msb, tmp);
    b.x(big);

    b.and_c(big, q_reg[tprev], tmp);
    csub_fast(b, tmp, &y_full[s_cap..], &q_reg[s_cap..tprev], ti - s_cap, c0, h, pool, dirty);
    b.and_u(big, q_reg[tprev], tmp);
    b.and_c(big, q0_msb, tmp);
    csub_fast(b, tmp, &y_full[s_cap + 1..], &q_reg[s_cap..tprev], ti - s_cap - 1, c0, h, pool, dirty);
    b.and_u(big, q0_msb, tmp);

    // 2a. Un-rotate t_j back to unshifted
    b.x(big);
    b.and_c(step0_ok, big, tmp);
    barrel_rot_gated(b, &q_reg[..tprev], lzt, true, Some(tmp), active);
    b.and_u(step0_ok, big, tmp);
    b.x(big);

    add_const_u64(b, lzt, s_cap as u64, Some(big), true, dirty);
    barrel_rot_gated(b, &q_reg[s_cap..tprev], lzt, true, Some(big), active);
    add_const_u64(b, lzt, s_cap as u64, Some(big), false, dirty);

    // 2b. Erase Batch 1a (big == 0)
    b.x(big);
    for s in (0..s_cap).rev() {
        let m = tprev - s;
        if m < 2 { continue; }
        ge_const_cubes_mcx(b, lzt, s + 1, active, &[step0_ok, big], dirty);
        b.and_c(active, s_acc[s], tmp);
        cadd_fast(b, tmp, y_full, &q_reg[..m - 1], ti, c0, h, pool, dirty);
        b.and_u(active, s_acc[s], tmp);
        ge_probe(b, y_full, &q_reg[..m - 1], s_acc[s], Some(active), c0, dirty);
        for j in (0..m - 1).rev() {
            cswap_regs(b, active, &[q_reg[j]], &[q_reg[j + 1]]);
        }
        ge_const_cubes_mcx(b, lzt, s + 1, active, &[step0_ok, big], dirty);
    }
    b.x(big);

    // 2c. Erase Batch 1b (big == 1, d = 0..s_cap)
    for d in 0..s_cap {
        b.and_c(big, q_reg[d], tmp);
        cadd_fast(b, tmp, &y_full[d..], &q_reg[s_cap..tprev], ti - d, c0, h, pool, dirty);
        b.and_u(big, q_reg[d], tmp);
        ge_probe(b, &y_full[d..], &q_reg[s_cap..tprev], q_reg[d], Some(big), c0, dirty);
    }

    // 2d. Erase Batch 2 (big == 1)
    for s in (0..lzt_max.saturating_sub(s_cap)).rev() {
        let m = tprev - s;
        if m < s_cap + 2 { continue; }
        ge_const_cubes_mcx(b, lzt, s + s_cap + 1, active, &[big], dirty);
        b.and_c(active, s_acc[s], tmp);
        cadd_fast(b, tmp, &y_full[s_cap..], &q_reg[s_cap..m - 1], ti - s_cap, c0, h, pool, dirty);
        b.and_u(active, s_acc[s], tmp);
        ge_probe(b, &y_full[s_cap..], &q_reg[s_cap..m - 1], s_acc[s], Some(active), c0, dirty);
        for j in (s_cap..m - 1).rev() {
            cswap_regs(b, active, &[q_reg[j]], &[q_reg[j + 1]]);
        }
        ge_const_cubes_mcx(b, lzt, s + s_cap + 1, active, &[big], dirty);
    }

    // 2e. Erase q_reg[tprev] and q0_msb
    b.x(big);
    b.and_c(step0_ok, big, active);
    b.and_c(active, q_reg[tprev], tmp);
    cadd_fast(b, tmp, y_full, &q_reg[..tprev], ti, c0, h, pool, dirty);
    b.and_u(active, q_reg[tprev], tmp);
    ge_probe(b, y_full, &q_reg[..tprev], q_reg[tprev], Some(active), c0, dirty);
    b.and_c(active, q0_msb, tmp);
    cadd_fast(b, tmp, &y_full[1..], &q_reg[..tprev], ti - 1, c0, h, pool, dirty);
    b.and_u(active, q0_msb, tmp);
    ge_probe(b, &y_full[1..], &q_reg[..tprev], q0_msb, Some(active), c0, dirty);
    b.and_u(step0_ok, big, active);
    b.x(big);

    b.and_c(big, q_reg[tprev], tmp);
    cadd_fast(b, tmp, &y_full[s_cap..], &q_reg[s_cap..tprev], ti - s_cap, c0, h, pool, dirty);
    b.and_u(big, q_reg[tprev], tmp);
    ge_probe(b, &y_full[s_cap..], &q_reg[s_cap..tprev], q_reg[tprev], Some(big), c0, dirty);
    b.and_c(big, q0_msb, tmp);
    cadd_fast(b, tmp, &y_full[s_cap + 1..], &q_reg[s_cap..tprev], ti - s_cap - 1, c0, h, pool, dirty);
    b.and_u(big, q0_msb, tmp);
    ge_probe(b, &y_full[s_cap + 1..], &q_reg[s_cap..tprev], q0_msb, Some(big), c0, dirty);

    // 2f. Single unified un-rotate of q_reg[0..tprev]
    barrel_rot_gated(b, &q_reg[..tprev], lzt, true, Some(step0_ok), active);

    ge_const_cubes_mcx(b, lzt, s_cap + 1, big, &[step0_ok], dirty);
}

/// Zero-slot ZERO-`q0` Phase 3 erase: works for ANY `lzt_max <= 15` using only `acc.len() >= 2`
/// (ZERO `acc` parking slots, ZERO `barrel_rot`, ZERO `cswap_regs`)!
pub fn step0_zero_q0_bezout_erase_zero_slot(
    b: &mut B,
    y_full: &[QubitId],
    q_reg: &[QubitId],
    lzt: &[QubitId],
    lzt_max: usize,
    q0_msb_opt: Option<QubitId>,
    step0_ok: QubitId,
    y_hi: QubitId,
    acc: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ti = y_full.len();
    let tprev = ti - 1;
    let active = y_hi;
    assert!(acc.len() >= if q0_msb_opt.is_none() { 3 } else { 2 });
    let h_use = if h == c0 { acc[1] } else { h };

    for lv in 0..=lzt_max {
        if lv >= tprev { break; }
        let tj_len = tprev - lv;
        let tj = &q_reg[..tj_len];
        let mut qbits: Vec<QubitId> = Vec::with_capacity(lv + 2);
        qbits.extend_from_slice(&q_reg[tj_len..tprev]);
        qbits.push(q_reg[tprev]);
        if let Some(q0_msb) = q0_msb_opt {
            qbits.push(q0_msb);
        }

        eq_const_mcx(b, lzt, lv, active, &[step0_ok], dirty);
        // Subtract q0 * t_j from y_full -> recovers t_{j-1} < t_j
        for (k, &qk) in qbits.iter().enumerate() {
            b.and_c(active, qk, acc[0]);
            csub_fast(b, acc[0], &y_full[k..], tj, ti - k, c0, h_use, pool, dirty);
            b.and_u(active, qk, acc[0]);
        }
        if q0_msb_opt.is_none() {
            let k_top = lv + 1;
            b.and_c(active, tj[tj_len - 1], acc[0]);
            b.ccx(acc[0], y_full[tprev], acc[2]);
            b.and_u(active, tj[tj_len - 1], acc[0]);
            csub_fast(b, acc[2], &y_full[k_top..], tj, ti - k_top, c0, h_use, pool, dirty);
        }
        // Add back and erase q0 from LSB k=0 up to MSB via exact restoring div_rem_inv
        for (k, &qk) in qbits.iter().enumerate() {
            b.and_c(active, qk, acc[0]);
            cadd_fast(b, acc[0], &y_full[k..], tj, ti - k, c0, h_use, pool, dirty);
            b.and_u(active, qk, acc[0]);
            ge_probe(b, &y_full[k..], tj, qk, Some(active), c0, dirty);
        }
        if q0_msb_opt.is_none() {
            let k_top = lv + 1;
            cadd_fast(b, acc[2], &y_full[k_top..], tj, ti - k_top, c0, h_use, pool, dirty);
            b.and_c(active, tj[tj_len - 1], acc[0]);
            ge_probe(b, &y_full[k_top..], tj, acc[2], Some(acc[0]), c0, dirty);
            b.and_u(active, tj[tj_len - 1], acc[0]);
        }
        eq_const_mcx(b, lzt, lv, active, &[step0_ok], dirty);
    }
}

/// ZERO-`q0` Phase 3: advances `y_full: t_{j-1} -> t_{j+1}` gated on `step0_ok` and leaves
/// `q_reg = t_j`, `q0_msb = 0`, `acc = 0`!
pub fn step0_zero_q0_bezout_advance_and_erase(
    b: &mut B,
    r_reg: &[QubitId],
    y_full: &[QubitId],
    q_reg: &[QubitId],
    lzt: &[QubitId],
    lzt_max: usize,
    q0_msb_opt: Option<QubitId>,
    step0_ok: QubitId,
    w_acc: usize,
    y_hi_opt: Option<QubitId>,
    acc: &[QubitId],
    zoom: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    step0_zero_q0_bezout_fwd(
        b, r_reg, y_full, q_reg, lzt, lzt_max, q0_msb_opt, Some(step0_ok),
        w_acc, 0, y_hi_opt, acc, zoom, c0, h, pool, dirty,
    );
    let (active_w, mut erase_acc) = if let Some(yh) = y_hi_opt {
        (yh, acc.to_vec())
    } else {
        (acc[0], acc[1..].to_vec())
    };
    if let Some(z) = zoom {
        if !dirty.contains(&z) { erase_acc.push(z); }
    }
    let can_ex = q0_msb_opt.is_some()
        && h != c0
        && (lzt_max <= erase_acc.len() || (erase_acc.len() >= 4 && lzt_max <= 2 * (erase_acc.len() - 2)));
    if can_ex {
        step0_zero_q0_bezout_erase_only_ex(
            b, y_full, q_reg, lzt, lzt_max, q0_msb_opt.unwrap(), step0_ok,
            active_w, &erase_acc, c0, h, pool, dirty,
        );
    } else {
        step0_zero_q0_bezout_erase_zero_slot(
            b, y_full, q_reg, lzt, lzt_max, q0_msb_opt, step0_ok,
            active_w, &erase_acc, c0, h, pool, dirty,
        );
    }
}

/// Wave 7 Zero-`lzt` `Zero-q0` Phase 1 (`Q = 660..662`, saves `-3 Q` vs `lzt[0..4]`!):
/// Loops `lv = 0..=lzt_max`, computing `eq_l = [clz(q_reg[..n_q]) == lv]` in 1 qubit,
/// running exact binary search + `test_ok` on unmodified `tj = &q_reg[..n_q - lv]` (with `q0[0..lv]`
/// in the already-zero high bits `q_reg[n_q - lv..n_q]`), then uncomputing both!
pub fn step0_zero_q0_bezout_zero_lzt_p1(
    b: &mut B,
    r_reg: &[QubitId],
    y_full: &[QubitId], // len ti - cut
    q_reg: &[QubitId],  // len ti - cut
    lzt_max: usize,
    eq_l: QubitId,
    step0_ok: QubitId,
    w_acc: usize,
    cut: usize,
    y_hi: QubitId,
    acc: &[QubitId],    // len w_acc + 1 (>= 5)
    zoom: QubitId,
    c0_opt: Option<QubitId>,
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let ti = y_full.len();
    let n_q = ti - 1;
    assert_eq!(q_reg.len(), ti);
    assert_eq!(acc.len(), w_acc + 1);
    assert!(acc.len() >= 5);
    let c0_loc = c0_opt.unwrap_or(acc[3]);
    let s_base = 256usize - cut;
    let g_dg = 12usize;
    let g_skip = if dirty.len() >= acc.len() + g_dg + 12 && (s_base - w_acc) >= g_dg { g_dg } else { 0usize };
    let mcx_d = &dirty[g_skip..];

    let mut y_ext: Vec<QubitId> = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_full);
    y_ext.push(y_hi);

    let emit_prod = |b: &mut B, out: &[QubitId], y_in: &[QubitId], sh: usize| {
        if let Some(c0) = c0_opt {
            top_prod_acc_dirty_guard_g(b, out, r_reg, y_in, sh, g_dg, c0, c0, &[], dirty);
        } else {
            let g_use = if dirty.len() >= out.len() + g_dg + 12 && sh >= g_dg { g_dg } else { 0usize };
            let mut buf = Vec::with_capacity(g_use + out.len());
            buf.extend_from_slice(&dirty[..g_use]);
            buf.extend_from_slice(out);
            top_prod_acc_zero_anc(b, &buf, r_reg, y_in, sh - g_use, &dirty[g_use..]);
        }
    };

    // Pre-record forward product comparators (reused across all lv!)
    // When w_acc == 5 (Q=655/656): 5-Pass Collision-Free Pebble Stack on acc_p = acc[..5] (w_p = 4) + acc_4 = acc[..4]:
    //   Pass 1 (w_p=4, acc_p) -> z1=zoom | Pass 2 (7, acc_p) -> z2=acc[5] (OUTSIDE acc_p -> ZERO collision!)
    //   Uncompute z1 via Pass 1 | Pass 3 (10, acc_p) -> z3=zoom | Pass 4 (12, acc_4) -> z4=acc[4] | Pass 5 (14, acc_4)!
    // Every single pass obeys strict 2x dirty-guard margin (next_prec <= prev_prec + width - 2) -> 14 bits exact!
    let use_3pass = w_acc <= 8 && acc.len() >= 5;
    let use_5pass = use_3pass && w_acc == 5;
    let acc_p = if use_5pass { &acc[..w_acc] } else { acc };
    let w_p = if use_5pass { w_acc - 1 } else { w_acc };
    b.begin();
    emit_prod(b, acc_p, y_full, s_base - w_p);
    let prod_rec = b.end();

    let prec_fine = if use_5pass {
        7usize.min(s_base.saturating_sub(g_dg + 1))
    } else if use_3pass {
        (2 * w_acc - 2).min(s_base.saturating_sub(g_dg + 1))
    } else {
        (2 * w_acc - 1).min(s_base.saturating_sub(g_dg + 1))
    };
    let acc_f = if use_3pass { &acc[..w_acc] } else { acc };
    b.begin();
    emit_prod(b, acc_f, y_full, s_base - prec_fine);
    let prod_fine = b.end();

    let prod_fine3 = if use_3pass {
        let prec3 = if use_5pass { 10usize } else { (3 * w_acc - 4).min(22) }.min(s_base.saturating_sub(g_dg + 1));
        b.begin();
        emit_prod(b, acc_f, y_full, s_base - prec3);
        Some(b.end())
    } else {
        None
    };
    let prod_fine4 = if use_5pass {
        let prec4 = 12usize.min(s_base.saturating_sub(g_dg + 1));
        b.begin();
        emit_prod(b, &acc[..w_acc - 1], y_full, s_base - prec4);
        Some(b.end())
    } else {
        None
    };
    let prod_fine5 = if use_5pass {
        let prec5 = 14usize.min(s_base.saturating_sub(g_dg + 1));
        b.begin();
        emit_prod(b, &acc[..w_acc - 1], y_full, s_base - prec5);
        Some(b.end())
    } else {
        None
    };

    // Pre-record test_ok product comparators: since r*y_full < 2^{s_base} and r*t_j < 2^{s_base},
    // r*y_ext = r*(y_full + t_j) < 2 * 2^{s_base}, so 1 integer bit never wraps!
    b.begin();
    emit_prod(b, acc_p, &y_ext, s_base - w_p);
    let ok_prod = b.end();
    let ok_prec2 = if use_5pass {
        7usize.min(s_base.saturating_sub(g_dg + 1))
    } else if use_3pass {
        (2 * w_acc - 2).min(22).min(s_base.saturating_sub(g_dg + 1))
    } else {
        (2 * w_acc - 1).min(22).min(s_base.saturating_sub(g_dg + 1))
    };
    b.begin();
    emit_prod(b, acc_f, &y_ext, s_base - ok_prec2);
    let ok_prod2 = b.end();
    let ok_prod3 = if use_3pass {
        let ok_prec3 = if use_5pass { 10usize } else { (3 * w_acc - 4).min(22) }.min(s_base.saturating_sub(g_dg + 1));
        b.begin();
        emit_prod(b, acc_f, &y_ext, s_base - ok_prec3);
        Some(b.end())
    } else {
        None
    };
    let ok_prod4 = if use_5pass {
        let ok_prec4 = 12usize.min(s_base.saturating_sub(g_dg + 1));
        b.begin();
        emit_prod(b, &acc[..w_acc - 1], &y_ext, s_base - ok_prec4);
        Some(b.end())
    } else {
        None
    };
    let ok_prod5 = if use_5pass {
        let ok_prec5 = 14usize.min(s_base.saturating_sub(g_dg + 1));
        b.begin();
        emit_prod(b, &acc[..w_acc - 1], &y_ext, s_base - ok_prec5);
        Some(b.end())
    } else {
        None
    };

    let toggle_all1 = |b: &mut B| {
        b.x(acc_p[w_p]);
        mcx_dirty(b, acc_p, zoom, mcx_d);
        b.x(acc_p[w_p]);
    };
    let toggle_pow2 = |b: &mut B| {
        for &q in &acc_p[..w_p] { b.x(q); }
        mcx_dirty(b, acc_p, zoom, mcx_d);
        for &q in &acc_p[..w_p] { b.x(q); }
    };
    let toggle_ok_zone = |b: &mut B| {
        toggle_all1(b);
        toggle_pow2(b);
    };

    let eval_lt = |b: &mut B, q_dst: QubitId| {
        b.play(&prod_rec, false);
        toggle_all1(b);
        b.x(y_hi); b.x(acc_p[w_p]); b.x(zoom);
        mcx_dirty(b, &[eq_l, y_hi, acc_p[w_p], zoom], q_dst, mcx_d);
        b.x(zoom); b.x(acc_p[w_p]); b.x(y_hi);
        toggle_pow2(b);
        b.play(&prod_rec, true);

        if let (Some(p3), Some(p4), Some(p5)) = (prod_fine3.as_ref(), prod_fine4.as_ref(), prod_fine5.as_ref()) {
            // 5-Pass Collision-Free Pebble Stack (w_acc == 5 -> 4 -> 7 -> 10 -> 12 -> 14 bits, 2x safe on every pass!)
            let z2 = acc[w_acc];
            let z4 = acc[w_acc - 1];
            let top2 = w_acc - 1;
            let top4 = w_acc - 2;
            let acc_4 = &acc[..w_acc - 1];
            let toggle_z2 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc + 1);
                c.push(zoom);
                c.extend_from_slice(acc_f);
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
            };
            let toggle_z3 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc + 1);
                c.push(z2);
                c.extend_from_slice(acc_f);
                mcx_dirty(b, &c, zoom, mcx_d);
                for &q in acc_f { b.x(q); }
                mcx_dirty(b, &c, zoom, mcx_d);
                for &q in acc_f { b.x(q); }
            };
            let toggle_z4 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc);
                c.push(zoom);
                c.extend_from_slice(acc_4);
                mcx_dirty(b, &c, z4, mcx_d);
                for &q in acc_4 { b.x(q); }
                mcx_dirty(b, &c, z4, mcx_d);
                for &q in acc_4 { b.x(q); }
            };
            // Pass 2 (7 bits) -> z2 = acc[5]
            b.play(&prod_fine, false);
            toggle_z2(b);
            b.x(y_hi); b.x(z2);
            mcx_dirty(b, &[eq_l, y_hi, zoom, acc_f[top2], z2], q_dst, mcx_d);
            b.x(z2); b.x(y_hi);
            b.play(&prod_fine, true);

            // Uncompute z1 = zoom via Pass 1 (acc_p = acc[..5] does NOT touch z2 = acc[5]!)
            b.play(&prod_rec, false);
            toggle_pow2(b);
            toggle_all1(b);
            b.play(&prod_rec, true);

            // Pass 3 (10 bits) -> z3 = zoom
            b.play(p3, false);
            toggle_z3(b);
            b.x(y_hi); b.x(zoom);
            mcx_dirty(b, &[eq_l, y_hi, z2, acc_f[top2], zoom], q_dst, mcx_d);
            b.x(zoom); b.x(y_hi);
            b.play(p3, true);

            // Pass 4 (12 bits, acc_4 = acc[..4]) -> z4 = acc[4]
            b.play(p4, false);
            toggle_z4(b);
            b.x(y_hi); b.x(z4);
            mcx_dirty(b, &[eq_l, y_hi, zoom, acc_4[top4], z4], q_dst, mcx_d);
            b.x(z4); b.x(y_hi);
            b.play(p4, true);

            // Pass 5 (14 bits, acc_4 = acc[..4]) -> final flip on z4
            b.play(p5, false);
            b.x(y_hi);
            mcx_dirty(b, &[eq_l, y_hi, z4, acc_4[top4]], q_dst, mcx_d);
            b.x(y_hi);
            b.play(p5, true);

            // Unwind z4 -> z3 -> restore z1 -> z2
            b.play(p4, false);
            toggle_z4(b);
            b.play(p4, true);

            b.play(p3, false);
            toggle_z3(b);
            b.play(p3, true);

            b.play(&prod_rec, false);
            toggle_all1(b);
            toggle_pow2(b);
            b.play(&prod_rec, true);

            b.play(&prod_fine, false);
            toggle_z2(b);
            b.play(&prod_fine, true);
        } else if let Some(p3) = prod_fine3.as_ref() {
            let z2 = acc[w_acc];
            let top2 = w_acc - 1;
            let toggle_z2 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc + 1);
                c.push(zoom);
                c.extend_from_slice(acc_f);
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
            };
            b.play(&prod_fine, false);
            toggle_z2(b);
            b.x(y_hi); b.x(z2);
            mcx_dirty(b, &[eq_l, y_hi, zoom, acc[top2], z2], q_dst, mcx_d);
            b.x(z2); b.x(y_hi);
            b.play(&prod_fine, true);

            b.play(p3, false);
            b.x(y_hi);
            mcx_dirty(b, &[eq_l, y_hi, z2, acc[top2]], q_dst, mcx_d);
            b.x(y_hi);
            b.play(p3, true);

            b.play(&prod_fine, false);
            toggle_z2(b);
            b.play(&prod_fine, true);
        } else {
            b.play(&prod_fine, false);
            b.x(y_hi);
            mcx_dirty(b, &[eq_l, y_hi, zoom, acc[w_acc]], q_dst, mcx_d);
            b.x(y_hi);
            b.play(&prod_fine, true);
        }

        b.play(&prod_rec, false);
        toggle_pow2(b);
        toggle_all1(b);
        b.play(&prod_rec, true);
    };

    for lv in 0..=lzt_max {
        if lv + 2 > n_q { break; }
        let tj_len = n_q - lv;
        let tj = &q_reg[..tj_len];
        let mut qbits: Vec<QubitId> = Vec::with_capacity(lv + 1);
        qbits.extend_from_slice(&q_reg[tj_len..n_q]);
        qbits.push(q_reg[n_q]);

        // eq_l ^= [clz(q_reg[..n_q]) == lv]
        let toggle_eql = |b: &mut B| {
            let mut ctrls = Vec::with_capacity(lv + 1);
            ctrls.push(q_reg[tj_len - 1]);
            for &q in &q_reg[tj_len..n_q] { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, eq_l, dirty);
            for &q in &q_reg[tj_len..n_q] { b.x(q); }
        };
        toggle_eql(b);

        b.begin();
        // Zero-q0_msb (-1 Q EXACT!): compute bit k = lv + 1 using q_reg[n_q], erase via CCX(eq_l, y_full[n_q], q_reg[n_q])!
        {
            let k_top = lv + 1;
            let q_top = q_reg[n_q];
            cadd_fast(b, eq_l, &y_ext[k_top..], tj, y_ext.len() - k_top, c0_loc, acc[1], &[], dirty);
            eval_lt(b, q_top);
            b.x(q_top);
            b.and_c(eq_l, q_top, acc[0]);
            csub_fast(b, acc[0], &y_ext[k_top..], tj, y_ext.len() - k_top, c0_loc, acc[2], &[], dirty);
            b.and_u(eq_l, q_top, acc[0]);
            b.x(q_top);
            b.ccx(eq_l, y_full[n_q], q_top);
        }
        for (k, &qk) in qbits.iter().enumerate().rev() {
            cadd_fast(b, eq_l, &y_ext[k..], tj, y_ext.len() - k, c0_loc, acc[1], &[], dirty);
            eval_lt(b, qk);
            b.x(qk);
            b.and_c(eq_l, qk, acc[0]);
            csub_fast(b, acc[0], &y_ext[k..], tj, y_ext.len() - k, c0_loc, acc[2], &[], dirty);
            b.and_u(eq_l, qk, acc[0]);
            b.x(qk);
        }
        let fwd_rec = b.end();

        b.play(&fwd_rec, false);
        // test_ok gated on eq_l: y_ext += eq_l * tj, check [r_reg * y_ext >= 2^{s_base}]!
        cadd_fast(b, eq_l, &y_ext, tj, y_ext.len(), c0_loc, acc[1], &[], dirty);
        b.play(&ok_prod, false);
        toggle_ok_zone(b);
        b.x(zoom);
        mcx_dirty(b, &[eq_l, zoom, acc_p[w_p]], step0_ok, mcx_d);
        b.x(zoom);
        b.play(&ok_prod, true);

        if let (Some(p3), Some(p4), Some(p5)) = (ok_prod3.as_ref(), ok_prod4.as_ref(), ok_prod5.as_ref()) {
            let z2 = acc[w_acc];
            let z4 = acc[w_acc - 1];
            let top2 = w_acc - 1;
            let top4 = w_acc - 2;
            let acc_4 = &acc[..w_acc - 1];
            let toggle_z2 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc + 1);
                c.push(zoom);
                c.extend_from_slice(acc_f);
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
            };
            let toggle_z3 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc + 1);
                c.push(z2);
                c.extend_from_slice(acc_f);
                mcx_dirty(b, &c, zoom, mcx_d);
                for &q in acc_f { b.x(q); }
                mcx_dirty(b, &c, zoom, mcx_d);
                for &q in acc_f { b.x(q); }
            };
            let toggle_z4 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc);
                c.push(zoom);
                c.extend_from_slice(acc_4);
                mcx_dirty(b, &c, z4, mcx_d);
                for &q in acc_4 { b.x(q); }
                mcx_dirty(b, &c, z4, mcx_d);
                for &q in acc_4 { b.x(q); }
            };
            b.play(&ok_prod2, false);
            toggle_z2(b);
            b.x(acc_f[top2]); b.x(z2);
            mcx_dirty(b, &[eq_l, zoom, acc_f[top2], z2], step0_ok, mcx_d);
            b.x(z2); b.x(acc_f[top2]);
            b.play(&ok_prod2, true);

            b.play(&ok_prod, false);
            toggle_ok_zone(b);
            b.play(&ok_prod, true);

            b.play(p3, false);
            toggle_z3(b);
            b.x(acc_f[top2]); b.x(zoom);
            mcx_dirty(b, &[eq_l, z2, acc_f[top2], zoom], step0_ok, mcx_d);
            b.x(zoom); b.x(acc_f[top2]);
            b.play(p3, true);

            b.play(p4, false);
            toggle_z4(b);
            b.x(acc_4[top4]); b.x(z4);
            mcx_dirty(b, &[eq_l, zoom, acc_4[top4], z4], step0_ok, mcx_d);
            b.x(z4); b.x(acc_4[top4]);
            b.play(p4, true);

            b.play(p5, false);
            b.x(acc_4[top4]);
            mcx_dirty(b, &[eq_l, z4, acc_4[top4]], step0_ok, mcx_d);
            b.x(acc_4[top4]);
            b.play(p5, true);

            b.play(p4, false);
            toggle_z4(b);
            b.play(p4, true);

            b.play(p3, false);
            toggle_z3(b);
            b.play(p3, true);

            b.play(&ok_prod, false);
            toggle_ok_zone(b);
            b.play(&ok_prod, true);

            b.play(&ok_prod2, false);
            toggle_z2(b);
            b.play(&ok_prod2, true);
        } else if let Some(p3) = ok_prod3.as_ref() {
            let z2 = acc[w_acc];
            let top2 = w_acc - 1;
            let toggle_z2 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc + 1);
                c.push(zoom);
                c.extend_from_slice(acc_f);
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
            };
            b.play(&ok_prod2, false);
            toggle_z2(b);
            b.x(acc_f[top2]); b.x(z2);
            mcx_dirty(b, &[eq_l, zoom, acc_f[top2], z2], step0_ok, mcx_d);
            b.x(z2); b.x(acc_f[top2]);
            b.play(&ok_prod2, true);

            b.play(p3, false);
            b.x(acc_f[top2]);
            mcx_dirty(b, &[eq_l, z2, acc_f[top2]], step0_ok, mcx_d);
            b.x(acc_f[top2]);
            b.play(p3, true);

            b.play(&ok_prod2, false);
            toggle_z2(b);
            b.play(&ok_prod2, true);
        } else {
            b.play(&ok_prod2, false);
            b.x(acc[w_acc]);
            mcx_dirty(b, &[eq_l, zoom, acc[w_acc]], step0_ok, mcx_d);
            b.x(acc[w_acc]);
            b.play(&ok_prod2, true);
        }
        b.play(&ok_prod, false);
        toggle_ok_zone(b);
        b.play(&ok_prod, true);
        csub_fast(b, eq_l, &y_ext, tj, y_ext.len(), c0_loc, acc[1], &[], dirty);

        b.play(&fwd_rec, true);
        toggle_eql(b);
    }
}

/// Wave 7 Zero-`lzt` `Zero-q0` Phase 3 (`Q = 660..662`, saves `-3 Q` vs `lzt[0..4]`!):
/// Advances `y_full: t_{j-1} -> t_{j+1}` gated on `step0_ok` and erases `q0` in place with ZERO `lzt`!
pub fn step0_zero_q0_bezout_zero_lzt_p3(
    b: &mut B,
    r_reg: &[QubitId],
    y_full: &[QubitId], // len ti
    q_reg: &[QubitId],  // len ti
    lzt_max: usize,
    eq_l: QubitId,
    step0_ok: QubitId,
    w_acc: usize,
    y_hi: QubitId,
    acc: &[QubitId],    // len w_acc + 1 (>= 5)
    zoom: QubitId,
    c0_opt: Option<QubitId>,
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let ti = y_full.len();
    let tprev = ti - 1;
    assert_eq!(q_reg.len(), ti);
    assert_eq!(acc.len(), w_acc + 1);
    assert!(acc.len() >= 5);
    let c0_loc = c0_opt.unwrap_or(acc[3]);
    let dirty_clean: Vec<QubitId> = dirty.iter().copied().filter(|&q| q != zoom).collect();
    let dirty = &dirty_clean[..];
    let g_dg = 12usize;
    let g_skip = if dirty.len() >= acc.len() + g_dg + 12 { g_dg } else { 0usize };
    let mcx_d = &dirty[g_skip..];

    let mut y_ext: Vec<QubitId> = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_full);
    y_ext.push(y_hi);

    let emit_prod = |b: &mut B, out: &[QubitId], sh: usize| {
        if let Some(c0) = c0_opt {
            top_prod_acc_dirty_guard_g(b, out, r_reg, y_full, sh, g_dg, c0, c0, &[], dirty);
        } else {
            let g_use = if dirty.len() >= out.len() + g_dg + 12 && sh >= g_dg { g_dg } else { 0usize };
            let mut buf = Vec::with_capacity(g_use + out.len());
            buf.extend_from_slice(&dirty[..g_use]);
            buf.extend_from_slice(out);
            top_prod_acc_zero_anc(b, &buf, r_reg, y_full, sh - g_use, &dirty[g_use..]);
        }
    };

    let use_3pass = w_acc <= 8 && acc.len() >= 5;
    let use_5pass = use_3pass && w_acc == 5;
    let acc_p = if use_5pass { &acc[..w_acc] } else { acc };
    let w_p = if use_5pass { w_acc - 1 } else { w_acc };
    b.begin();
    emit_prod(b, acc_p, 256 - w_p);
    let prod_rec = b.end();

    let prec_fine = if use_5pass { 7 } else if use_3pass { 2 * w_acc - 2 } else { 2 * w_acc - 1 };
    let acc_f = if use_3pass { &acc[..w_acc] } else { acc };
    b.begin();
    emit_prod(b, acc_f, 256 - prec_fine);
    let prod_fine = b.end();

    let prod_fine3 = if use_3pass {
        let prec3 = if use_5pass { 10 } else { (3 * w_acc - 4).min(22) };
        b.begin();
        emit_prod(b, acc_f, 256 - prec3);
        Some(b.end())
    } else {
        None
    };
    let prod_fine4 = if use_5pass {
        b.begin();
        emit_prod(b, &acc[..w_acc - 1], 256 - 12);
        Some(b.end())
    } else {
        None
    };
    let prod_fine5 = if use_5pass {
        b.begin();
        emit_prod(b, &acc[..w_acc - 1], 256 - 14);
        Some(b.end())
    } else {
        None
    };

    // Gate zoom toggles on eq_l (which implies step0_ok == 1, safe even if zoom borrows p_reg[a_len]!)
    let toggle_all1 = |b: &mut B| {
        b.x(acc_p[w_p]);
        let mut c = Vec::with_capacity(acc_p.len() + 1);
        c.push(eq_l);
        c.extend_from_slice(acc_p);
        mcx_dirty(b, &c, zoom, mcx_d);
        b.x(acc_p[w_p]);
    };
    let toggle_pow2 = |b: &mut B| {
        for &q in &acc_p[..w_p] { b.x(q); }
        let mut c = Vec::with_capacity(acc_p.len() + 1);
        c.push(eq_l);
        c.extend_from_slice(acc_p);
        mcx_dirty(b, &c, zoom, mcx_d);
        for &q in &acc_p[..w_p] { b.x(q); }
    };

    let eval_lt = |b: &mut B, q_dst: QubitId| {
        b.play(&prod_rec, false);
        toggle_all1(b);
        b.x(y_hi); b.x(acc_p[w_p]); b.x(zoom);
        mcx_dirty(b, &[eq_l, y_hi, acc_p[w_p], zoom], q_dst, mcx_d);
        b.x(zoom); b.x(acc_p[w_p]); b.x(y_hi);
        toggle_pow2(b);
        b.play(&prod_rec, true);

        if let (Some(p3), Some(p4), Some(p5)) = (prod_fine3.as_ref(), prod_fine4.as_ref(), prod_fine5.as_ref()) {
            let z2 = acc[w_acc];
            let z4 = acc[w_acc - 1];
            let top2 = w_acc - 1;
            let top4 = w_acc - 2;
            let acc_4 = &acc[..w_acc - 1];
            let toggle_z2 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc + 2);
                c.push(eq_l);
                c.push(zoom);
                c.extend_from_slice(acc_f);
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
            };
            let toggle_z3 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc + 2);
                c.push(eq_l);
                c.push(z2);
                c.extend_from_slice(acc_f);
                mcx_dirty(b, &c, zoom, mcx_d);
                for &q in acc_f { b.x(q); }
                mcx_dirty(b, &c, zoom, mcx_d);
                for &q in acc_f { b.x(q); }
            };
            let toggle_z4 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc + 1);
                c.push(eq_l);
                c.push(zoom);
                c.extend_from_slice(acc_4);
                mcx_dirty(b, &c, z4, mcx_d);
                for &q in acc_4 { b.x(q); }
                mcx_dirty(b, &c, z4, mcx_d);
                for &q in acc_4 { b.x(q); }
            };
            b.play(&prod_fine, false);
            toggle_z2(b);
            b.x(y_hi); b.x(z2);
            mcx_dirty(b, &[eq_l, y_hi, zoom, acc_f[top2], z2], q_dst, mcx_d);
            b.x(z2); b.x(y_hi);
            b.play(&prod_fine, true);

            b.play(&prod_rec, false);
            toggle_pow2(b);
            toggle_all1(b);
            b.play(&prod_rec, true);

            b.play(p3, false);
            toggle_z3(b);
            b.x(y_hi); b.x(zoom);
            mcx_dirty(b, &[eq_l, y_hi, z2, acc_f[top2], zoom], q_dst, mcx_d);
            b.x(zoom); b.x(y_hi);
            b.play(p3, true);

            b.play(p4, false);
            toggle_z4(b);
            b.x(y_hi); b.x(z4);
            mcx_dirty(b, &[eq_l, y_hi, zoom, acc_4[top4], z4], q_dst, mcx_d);
            b.x(z4); b.x(y_hi);
            b.play(p4, true);

            b.play(p5, false);
            b.x(y_hi);
            mcx_dirty(b, &[eq_l, y_hi, z4, acc_4[top4]], q_dst, mcx_d);
            b.x(y_hi);
            b.play(p5, true);

            b.play(p4, false);
            toggle_z4(b);
            b.play(p4, true);

            b.play(p3, false);
            toggle_z3(b);
            b.play(p3, true);

            b.play(&prod_rec, false);
            toggle_all1(b);
            toggle_pow2(b);
            b.play(&prod_rec, true);

            b.play(&prod_fine, false);
            toggle_z2(b);
            b.play(&prod_fine, true);
        } else if let Some(p3) = prod_fine3.as_ref() {
            let z2 = acc[w_acc];
            let top2 = w_acc - 1;
            let toggle_z2 = |b: &mut B| {
                let mut c = Vec::with_capacity(w_acc + 2);
                c.push(eq_l);
                c.push(zoom);
                c.extend_from_slice(acc_f);
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_f { b.x(q); }
            };
            b.play(&prod_fine, false);
            toggle_z2(b);
            b.x(y_hi); b.x(z2);
            mcx_dirty(b, &[eq_l, y_hi, zoom, acc[top2], z2], q_dst, mcx_d);
            b.x(z2); b.x(y_hi);
            b.play(&prod_fine, true);

            b.play(p3, false);
            b.x(y_hi);
            mcx_dirty(b, &[eq_l, y_hi, z2, acc[top2]], q_dst, mcx_d);
            b.x(y_hi);
            b.play(p3, true);

            b.play(&prod_fine, false);
            toggle_z2(b);
            b.play(&prod_fine, true);
        } else {
            b.play(&prod_fine, false);
            b.x(y_hi);
            mcx_dirty(b, &[eq_l, y_hi, zoom, acc[w_acc]], q_dst, mcx_d);
            b.x(y_hi);
            b.play(&prod_fine, true);
        }

        b.play(&prod_rec, false);
        toggle_pow2(b);
        toggle_all1(b);
        b.play(&prod_rec, true);
    };

    for lv in 0..=lzt_max {
        if lv + 2 > tprev { break; }
        let tj_len = tprev - lv;
        let tj = &q_reg[..tj_len];
        let mut qbits: Vec<QubitId> = Vec::with_capacity(lv + 1);
        qbits.extend_from_slice(&q_reg[tj_len..tprev]);
        qbits.push(q_reg[tprev]);

        // eq_l ^= step0_ok & [clz(q_reg[..tprev]) == lv]
        let toggle_eql = |b: &mut B| {
            let mut ctrls = Vec::with_capacity(lv + 2);
            ctrls.push(step0_ok);
            ctrls.push(q_reg[tj_len - 1]);
            for &q in &q_reg[tj_len..tprev] { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, eq_l, dirty);
            for &q in &q_reg[tj_len..tprev] { b.x(q); }
        };
        toggle_eql(b);

        // Zero-q0_msb (-1 Q EXACT!): compute bit k = lv + 1 using q_reg[tprev], erase via CCX(eq_l, y_full[tprev], q_reg[tprev])!
        let k_top = lv + 1;
        {
            let q_top = q_reg[tprev];
            cadd_fast(b, eq_l, &y_ext[k_top..], tj, y_ext.len() - k_top, c0_loc, acc[1], &[], dirty);
            eval_lt(b, q_top);
            b.x(q_top);
            b.and_c(eq_l, q_top, acc[0]);
            csub_fast(b, acc[0], &y_ext[k_top..], tj, y_ext.len() - k_top, c0_loc, acc[2], &[], dirty);
            b.and_u(eq_l, q_top, acc[0]);
            b.x(q_top);
            b.ccx(eq_l, y_full[tprev], q_top);
        }
        // Advance y_full -> t_{j+1} and compute lower q0 bits into qbits[0..=lv]
        for (k, &qk) in qbits.iter().enumerate().rev() {
            cadd_fast(b, eq_l, &y_ext[k..], tj, y_ext.len() - k, c0_loc, acc[1], &[], dirty);
            eval_lt(b, qk);
            b.x(qk);
            b.and_c(eq_l, qk, acc[0]);
            csub_fast(b, acc[0], &y_ext[k..], tj, y_ext.len() - k, c0_loc, acc[2], &[], dirty);
            b.and_u(eq_l, qk, acc[0]);
            b.x(qk);
        }
        // Erase qbits in place via exact restoring div_rem_inv (leaves q_reg[tj_len..=tprev] == 0!)
        for (k, &qk) in qbits.iter().enumerate() {
            b.and_c(eq_l, qk, acc[0]);
            csub_fast(b, acc[0], &y_full[k..], tj, ti - k, c0_loc, acc[1], &[], dirty);
            b.and_u(eq_l, qk, acc[0]);
        }
        b.ccx(eq_l, y_full[tprev], acc[2]);
        csub_fast(b, acc[2], &y_full[k_top..], tj, ti - k_top, c0_loc, acc[1], &[], dirty);
        for (k, &qk) in qbits.iter().enumerate() {
            b.and_c(eq_l, qk, acc[0]);
            cadd_fast(b, acc[0], &y_full[k..], tj, ti - k, c0_loc, acc[1], &[], dirty);
            b.and_u(eq_l, qk, acc[0]);
            ge_probe(b, &y_full[k..], tj, qk, Some(eq_l), c0_loc, dirty);
        }
        cadd_fast(b, acc[2], &y_full[k_top..], tj, ti - k_top, c0_loc, acc[1], &[], dirty);
        ge_probe(b, &y_full[k_top..], tj, acc[2], Some(eq_l), c0_loc, dirty);
        toggle_eql(b);
    }
}

fn increment_above(b: &mut B, g: QubitId, low: QubitId, out: &[QubitId], dirty: &[QubitId]) {
    let joined = [&[low][..], out].concat();
    super::frogdrop::inc_mixed(b, g, &joined, &[], dirty);
    b.cx(g, low);
}

/// Controlled round-to-nearest top-slice product accumulate on `M`-bit slices `a_hi`, `b_hi`.
pub fn c_top_prod_round_acc(
    b: &mut B,
    ctl: QubitId,
    out: &[QubitId],
    a_hi: &[QubitId],
    b_hi: &[QubitId],
    sh_loc: isize,
    and_tmp: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ma = a_hi.len();
    let mb = b_hi.len();
    if mb == 0 || sh_loc >= (ma + mb) as isize { return; }
    for k in 0..mb {
        let ki = k as isize;
        if ki >= sh_loc {
            let off = (ki - sh_loc) as usize;
            if off >= out.len() { continue; }
            b.and_c(ctl, b_hi[k], and_tmp);
            cadd_fast(b, and_tmp, &out[off..], a_hi, out.len() - off, c0, h, pool, dirty);
            b.and_u(ctl, b_hi[k], and_tmp);
        } else {
            let d = (sh_loc - ki) as usize;
            if d > ma { continue; }
            b.and_c(ctl, b_hi[k], and_tmp);
            if d < ma {
                if super::lehmer_pl::slim_staged() {
                    // The ripple conditions the *sum*, including its
                    // incoming carry. The rounding bit itself can be
                    // that carry. The old zero carry is now tail work.
                    cadd_fast(b, and_tmp, out, &a_hi[d..], out.len(), a_hi[d-1], if c0 == and_tmp { a_hi[d-1] } else { c0 }, pool, dirty);
                } else if h == c0 {
                    cadd_fast(b, and_tmp, out, &a_hi[d..], out.len(), c0, c0, pool, dirty);
                    b.and_c(and_tmp, a_hi[d - 1], c0);
                    add_const_u64(b, out, 1, Some(c0), false, dirty);
                    b.and_u(and_tmp, a_hi[d - 1], c0);
                } else {
                    b.and_c(and_tmp, a_hi[d - 1], c0);
                    cadd_fast(b, and_tmp, out, &a_hi[d..], out.len(), c0, h, pool, dirty);
                    b.and_u(and_tmp, a_hi[d - 1], c0);
                }
            } else if c0 == and_tmp && super::lehmer_pl::slim_staged() {
                increment_above(b, and_tmp, a_hi[ma-1], out, dirty);
            } else {
                b.and_c(and_tmp, a_hi[ma - 1], c0);
                add_const_u64(b, out, 1, Some(c0), false, dirty);
                b.and_u(and_tmp, a_hi[ma - 1], c0);
            }
            b.and_u(ctl, b_hi[k], and_tmp);
        }
    }
}

/// Zero-clean-ancilla controlled addition `out += ctl * src (mod 2^{out.len()})`
/// using `ttk_add` + dirty-padding subtraction (ZERO `c0`, ZERO `h`!).
pub(in crate::point_add) fn cadd_zero_c0(
    b: &mut B,
    ctl: QubitId,
    out: &[QubitId],
    src: &[QubitId],
    dirty: &[QubitId],
) {
    use super::arith::ttk_add;
    let ol = out.len();
    let n = src.len().min(ol);
    if n == 0 || ol == 0 { return; }
    if ol == 1 {
        b.ccx(ctl, src[0], out[0]);
    } else if n == ol {
        ttk_add(b, &src[..n], out, Some(ctl), None);
    } else {
        let pad = ol - n;
        let d = &dirty[..pad];
        let mut a_ext = Vec::with_capacity(ol);
        a_ext.extend_from_slice(&src[..n]);
        a_ext.extend_from_slice(d);
        ttk_add(b, &a_ext, out, Some(ctl), None);
        if pad == 1 {
            b.ccx(ctl, d[0], out[n]);
        } else {
            b.begin();
            ttk_add(b, d, &out[n..], Some(ctl), None);
            let sub_rec = b.end();
            b.play(&sub_rec, true);
        }
    }
}

/// Exact inverse of `cadd_zero_c0`: `out -= ctl * src (mod 2^{out.len()})` with ZERO clean ancilla.
pub(in crate::point_add) fn csub_zero_c0(
    b: &mut B,
    ctl: QubitId,
    out: &[QubitId],
    src: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    cadd_zero_c0(b, ctl, out, src, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Zero-`and_tmp` variant of `c_top_prod_round_acc`: folds `b_hi[k]` directly into `ctl` via `toggle_ctl_k`!
/// When `c0_opt` is `None`, uses `cadd_zero_c0` (`ttk_add` + dirty pad) with ZERO clean `c0`!
/// When `ctl_dirty` is `true` (only with `c0_opt == None`), uses 1's-complement dirty-toggle on `ctl`
/// (`cx(d, out) -> sub(d) -> toggle(d) -> add(d) -> toggle(d) -> cx(d, out)`) — 100% bit-exact with ZERO clean `ctl`!
fn c_top_prod_round_acc_dyn<F>(
    b: &mut B,
    out: &[QubitId],
    a_hi: &[QubitId],
    b_hi: &[QubitId],
    sh_loc: isize,
    ctl: QubitId,
    ctl_dirty: bool,
    mut toggle_ctl_k: F,
    c0_opt: Option<QubitId>,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) where
    F: FnMut(&mut B, QubitId, QubitId),
{
    let ma = a_hi.len();
    let mb = b_hi.len();
    if mb == 0 || sh_loc >= (ma + mb) as isize { return; }
    for k in 0..mb {
        let ki = k as isize;
        if ki >= sh_loc {
            let off = (ki - sh_loc) as usize;
            if off >= out.len() { continue; }
            if ctl_dirty {
                let sub = &out[off..];
                for &q in sub { b.cx(ctl, q); }
                csub_zero_c0(b, ctl, sub, a_hi, dirty);
                toggle_ctl_k(b, b_hi[k], ctl);
                cadd_zero_c0(b, ctl, sub, a_hi, dirty);
                toggle_ctl_k(b, b_hi[k], ctl);
                for &q in sub { b.cx(ctl, q); }
            } else {
                toggle_ctl_k(b, b_hi[k], ctl);
                if let Some(c0) = c0_opt {
                    cadd_fast(b, ctl, &out[off..], a_hi, out.len() - off, c0, h, pool, dirty);
                } else {
                    cadd_zero_c0(b, ctl, &out[off..], a_hi, dirty);
                }
                toggle_ctl_k(b, b_hi[k], ctl);
            }
        } else {
            let d = (sh_loc - ki) as usize;
            if d > ma { continue; }
            if ctl_dirty {
                for &q in out { b.cx(ctl, q); }
                if d < ma {
                    csub_zero_c0(b, ctl, out, &a_hi[d..], dirty);
                    csub_zero_c0(b, ctl, out, &[a_hi[d - 1]], dirty);
                } else {
                    csub_zero_c0(b, ctl, out, &[a_hi[ma - 1]], dirty);
                }
                toggle_ctl_k(b, b_hi[k], ctl);
                if d < ma {
                    cadd_zero_c0(b, ctl, out, &a_hi[d..], dirty);
                    cadd_zero_c0(b, ctl, out, &[a_hi[d - 1]], dirty);
                } else {
                    cadd_zero_c0(b, ctl, out, &[a_hi[ma - 1]], dirty);
                }
                toggle_ctl_k(b, b_hi[k], ctl);
                for &q in out { b.cx(ctl, q); }
            } else {
                toggle_ctl_k(b, b_hi[k], ctl);
                if let Some(c0) = c0_opt {
                    if d < ma {
                        if h == c0 {
                            cadd_fast(b, ctl, out, &a_hi[d..], out.len(), c0, c0, pool, dirty);
                            b.and_c(ctl, a_hi[d - 1], c0);
                            add_const_u64(b, out, 1, Some(c0), false, dirty);
                            b.and_u(ctl, a_hi[d - 1], c0);
                        } else {
                            b.and_c(ctl, a_hi[d - 1], c0);
                            cadd_fast(b, ctl, out, &a_hi[d..], out.len(), c0, h, pool, dirty);
                            b.and_u(ctl, a_hi[d - 1], c0);
                        }
                    } else {
                        b.and_c(ctl, a_hi[ma - 1], c0);
                        add_const_u64(b, out, 1, Some(c0), false, dirty);
                        b.and_u(ctl, a_hi[ma - 1], c0);
                    }
                } else {
                    if d < ma {
                        cadd_zero_c0(b, ctl, out, &a_hi[d..], dirty);
                        cadd_zero_c0(b, ctl, out, &[a_hi[d - 1]], dirty);
                    } else {
                        cadd_zero_c0(b, ctl, out, &[a_hi[ma - 1]], dirty);
                    }
                }
                toggle_ctl_k(b, b_hi[k], ctl);
            }
        }
    }
}

/// Variant of `c_top_prod_round_acc_dyn` for `c0_opt == None` when either `a_hi` or `b_hi`
/// omits its known-`1` MSB (e.g., `r_sl[127]` borrowed as `z1` in `erase_qsw`).
fn c_top_prod_round_acc_dyn_msb<F, G>(
    b: &mut B,
    out: &[QubitId],
    a_hi: &[QubitId],
    b_hi: &[QubitId],
    a_msb_one: bool,
    b_msb_one: bool,
    sh_loc: isize,
    ctl: QubitId,
    ctl_dirty: bool,
    mut toggle_ctl_k: F,
    mut toggle_ctl_one: G,
    c0_opt: Option<QubitId>,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) where
    F: FnMut(&mut B, QubitId, QubitId),
    G: FnMut(&mut B, QubitId),
{
    if !a_msb_one && !b_msb_one {
        c_top_prod_round_acc_dyn(b, out, a_hi, b_hi, sh_loc, ctl, ctl_dirty, toggle_ctl_k, c0_opt, h, pool, dirty);
        return;
    }
    assert!(c0_opt.is_none(), "c_top_prod_round_acc_dyn_msb expects c0_opt == None");
    assert!(!(a_msb_one && b_msb_one), "at most one operand has virtual MSB 1");
    let ma_eff = a_hi.len() + usize::from(a_msb_one);
    let mb_eff = b_hi.len() + usize::from(b_msb_one);
    if mb_eff == 0 || sh_loc >= (ma_eff + mb_eff) as isize { return; }

    let emit_a_scaled = |b: &mut B, dst: &[QubitId], d: usize, sub: bool| {
        if d == 0 {
            if !a_hi.is_empty() {
                if sub { csub_zero_c0(b, ctl, dst, a_hi, dirty); } else { cadd_zero_c0(b, ctl, dst, a_hi, dirty); }
            }
            if a_msb_one && a_hi.len() < dst.len() {
                add_const_u64(b, &dst[a_hi.len()..], 1, Some(ctl), sub, dirty);
            }
        } else if d < ma_eff {
            if d < a_hi.len() {
                if sub { csub_zero_c0(b, ctl, dst, &a_hi[d..], dirty); } else { cadd_zero_c0(b, ctl, dst, &a_hi[d..], dirty); }
            }
            if sub { csub_zero_c0(b, ctl, dst, &[a_hi[d - 1]], dirty); } else { cadd_zero_c0(b, ctl, dst, &[a_hi[d - 1]], dirty); }
            if a_msb_one && (ma_eff - 1 - d) < dst.len() {
                add_const_u64(b, &dst[ma_eff - 1 - d..], 1, Some(ctl), sub, dirty);
            }
        } else if d == ma_eff {
            if a_msb_one {
                add_const_u64(b, dst, 1, Some(ctl), sub, dirty);
            } else if sub {
                csub_zero_c0(b, ctl, dst, &[a_hi[ma_eff - 1]], dirty);
            } else {
                cadd_zero_c0(b, ctl, dst, &[a_hi[ma_eff - 1]], dirty);
            }
        }
    };

    for k in 0..mb_eff {
        let ki = k as isize;
        let is_virt = b_msb_one && k == b_hi.len();
        if ki >= sh_loc {
            let off = (ki - sh_loc) as usize;
            if off >= out.len() { continue; }
            let sub = &out[off..];
            if ctl_dirty {
                for &q in sub { b.cx(ctl, q); }
                emit_a_scaled(b, sub, 0, true);
                if is_virt { toggle_ctl_one(b, ctl); } else { toggle_ctl_k(b, b_hi[k], ctl); }
                emit_a_scaled(b, sub, 0, false);
                if is_virt { toggle_ctl_one(b, ctl); } else { toggle_ctl_k(b, b_hi[k], ctl); }
                for &q in sub { b.cx(ctl, q); }
            } else {
                if is_virt { toggle_ctl_one(b, ctl); } else { toggle_ctl_k(b, b_hi[k], ctl); }
                emit_a_scaled(b, sub, 0, false);
                if is_virt { toggle_ctl_one(b, ctl); } else { toggle_ctl_k(b, b_hi[k], ctl); }
            }
        } else {
            let d = (sh_loc - ki) as usize;
            if d > ma_eff { continue; }
            if ctl_dirty {
                for &q in out { b.cx(ctl, q); }
                emit_a_scaled(b, out, d, true);
                if is_virt { toggle_ctl_one(b, ctl); } else { toggle_ctl_k(b, b_hi[k], ctl); }
                emit_a_scaled(b, out, d, false);
                if is_virt { toggle_ctl_one(b, ctl); } else { toggle_ctl_k(b, b_hi[k], ctl); }
                for &q in out { b.cx(ctl, q); }
            } else {
                if is_virt { toggle_ctl_one(b, ctl); } else { toggle_ctl_k(b, b_hi[k], ctl); }
                emit_a_scaled(b, out, d, false);
                if is_virt { toggle_ctl_one(b, ctl); } else { toggle_ctl_k(b, b_hi[k], ctl); }
            }
        }
    }
}

/// Wave 5 Step 3.2 Part A: Tucks `y_pad[2..q0_bits]` into `r_sl[0..L_t]` and `y_sl[0..L_r]` gated on `b_sw`
/// (`delta == 0`), leaving `y_pad[2..q0_bits] == |0>` and the top 2 bits of `q_sw` in `y_pad[0..2]` (ZERO separate `q_msb`, -2 Q!).
/// Caller frees `&y_pad[2..]` immediately, then passes `q_msb = &y_pad[0..2]` to `erase_qsw_tucked_and_untuck`!
pub fn tuck_qsw_from_ypad(
    b: &mut B,
    r_sl: &[QubitId],
    q_sl: &[QubitId],
    y_sl: &[QubitId],
    y_pad: &[QubitId],
    l_t: &[QubitId],
    l_r: &[QubitId],
    b_sw: QubitId,
    tmp: QubitId,
    dirty: &[QubitId],
) -> Vec<super::builder::G> {
    let q0_bits = y_pad.len();
    assert!(q0_bits >= 8, "tuck_qsw_from_ypad requires q0_bits >= 8");
    assert_eq!(l_t.len(), l_r.len());
    let max_l = ((1usize << l_t.len()) - 1).min(q0_bits - 1);
    b.begin();
    clz_probe(b, r_sl, l_t, max_l, tmp, dirty);
    clz_probe(b, q_sl, l_r, max_l, tmp, dirty);
    let clz_rec = b.end();
    b.play(&clz_rec, false);

    barrel_rot_gated(b, r_sl, l_t, false, Some(b_sw), tmp);
    barrel_rot_gated(b, q_sl, l_r, false, Some(b_sw), tmp);
    barrel_rot_gated(b, y_sl, l_r, false, Some(b_sw), tmp);

    barrel_rot_gated(b, y_pad, l_r, true, Some(b_sw), tmp);
    for m in 1..=max_l {
        ge_const_cubes_mcx(b, l_r, m, tmp, &[b_sw], dirty);
        cswap_regs(b, tmp, &[y_pad[q0_bits - m]], &[y_sl[m - 1]]);
        ge_const_cubes_mcx(b, l_r, m, tmp, &[b_sw], dirty);
    }

    barrel_rot_gated(b, y_pad, l_t, true, Some(b_sw), tmp);
    for m in 1..=max_l {
        ge_const_cubes_mcx(b, l_t, m, tmp, &[b_sw], dirty);
        cswap_regs(b, tmp, &[y_pad[q0_bits - m]], &[r_sl[m - 1]]);
        ge_const_cubes_mcx(b, l_t, m, tmp, &[b_sw], dirty);
    }

    clz_rec
}

/// Wave 6 Step 3.2 Part B: Erases tucked `q_sw` incrementally from LSB up to MSB using ONE single `(w_acc + 1)`-bit
/// clean register + `8` dirty low guard qubits (`[0, +1]` ULP!) + automatic 2-Pass Zoom-In (`2w - 1` bits when `w_acc < 13`,
/// gated on `zoom` so 99% of shots pay ~0 extra `avg_T`!), un-rotates `(r_sl, q_sl, y_sl)`, and uncomputes `(l_t, l_r)`!
pub fn erase_qsw_tucked_and_untuck(
    b: &mut B,
    r_sl: &[QubitId],
    q_sl: &[QubitId],
    y_sl: &[QubitId],
    l_t: &[QubitId],
    l_r: &[QubitId],
    q_msb: &[QubitId],
    b_sw: QubitId,
    w_acc: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
    clz_rec: &[super::builder::G],
    tmp_rot: QubitId,
) {
    use super::mask::mcx_dirty;
    let ctl = tmp_rot;
    let raw_acc = b.alloc_n(w_acc + 1);
    let use_zoom = w_acc < 11 && w_acc >= 5 && dirty.len() >= w_acc + 28;
    let (w, acc, zoom): (usize, &[QubitId], Option<QubitId>) = if use_zoom {
        (w_acc - 1, &raw_acc[..w_acc], Some(raw_acc[w_acc]))
    } else {
        (w_acc, &raw_acc[..], None)
    };
    let prec_fine = if use_zoom { (2 * w - 1).min(20) } else { w };
    let g_bits = if use_zoom && dirty.len() >= w + 28 {
        8usize
    } else if w_acc < 12 && dirty.len() >= w + 24 {
        6usize
    } else {
        0usize
    };
    let mut buf = Vec::with_capacity(g_bits + w + 1);
    buf.extend_from_slice(&dirty[..g_bits]);
    buf.extend_from_slice(acc);
    let d_work = &dirty[g_bits..];

    let max_l = (1usize << l_t.len()) - 1;
    let m_rt = (prec_fine + g_bits + 2).min(128 - 16);
    let r_hi = &q_sl[128 - m_rt..128];
    let t_hi = &r_sl[128 - m_rt..128];
    let y_hi = &y_sl[128 - m_rt..128];
    let base_sh = (256 - 2 * m_rt) as isize;
    let d_max = (prec_fine + 1).min(2 * max_l + 1).min(17);

    let (and_tmp_opt, work_pool): (Option<QubitId>, &[QubitId]) = if !pool.is_empty() {
        (Some(pool[0]), &pool[1..])
    } else {
        (None, pool)
    };

    let load_qbit_ctrls = |b: &mut B, d: usize, dst: QubitId, base: &[QubitId]| {
        if d - 1 <= max_l {
            let mut c = Vec::with_capacity(base.len() + 1);
            c.extend_from_slice(base);
            c.push(r_sl[d - 2]);
            ge_const_cubes_mcx(b, l_t, d - 1, dst, &c, d_work);
        }
        for lt in 0..=(d - 2).min(max_l) {
            let m = d - 1 - lt;
            if m >= 1 && m <= max_l {
                let mut c = Vec::with_capacity(base.len() + 1);
                c.extend_from_slice(base);
                c.push(y_sl[m - 1]);
                eq_and_ge_cubes_mcx(b, l_t, lt, l_r, m, dst, &c, d_work);
            }
        }
    };
    let load_s_ge_ctrls = |b: &mut B, need_s: usize, dst: QubitId, base: &[QubitId]| {
        if need_s == 0 {
            mcx_dirty(b, base, dst, d_work);
            return;
        }
        if need_s <= max_l {
            ge_const_cubes_mcx(b, l_t, need_s, dst, base, d_work);
        }
        for lt in 0..need_s.min(max_l + 1) {
            let need_r = need_s - lt;
            if need_r <= max_l {
                eq_and_ge_cubes_mcx(b, l_t, lt, l_r, need_r, dst, base, d_work);
            }
        }
    };
    let flip_q_bit = |b: &mut B, d_cur: usize, flags: &[QubitId]| {
        if d_cur == 0 {
            mcx_dirty(b, flags, q_msb[1], d_work);
        } else if d_cur == 1 {
            mcx_dirty(b, flags, q_msb[0], d_work);
        } else {
            if d_cur - 1 <= max_l {
                ge_const_cubes_mcx(b, l_t, d_cur - 1, r_sl[d_cur - 2], flags, d_work);
            }
            for lt in 0..=(d_cur - 2).min(max_l) {
                let m = d_cur - 1 - lt;
                if m >= 1 && m <= max_l {
                    eq_and_ge_cubes_mcx(b, l_t, lt, l_r, m, y_sl[m - 1], flags, d_work);
                }
            }
        }
    };

    // Record builders parameterized by `(prec, extra_gate: Option<QubitId>)`
    let build_sy = |b: &mut B, prec: usize, z_opt: Option<QubitId>| -> Vec<super::builder::G> {
        let mut base = vec![b_sw];
        if let Some(z) = z_opt { base.push(z); }
        b.begin();
        for s in 0..(prec + g_bits).min(2 * max_l + 2).min(18) {
            let sh_loc = (256 + s) as isize - (prec + g_bits) as isize - base_sh;
            if sh_loc >= (2 * m_rt) as isize { continue; }
            if let (Some(and_tmp), None) = (and_tmp_opt, z_opt) {
                for lt in 0..=s.min(max_l) {
                    let lr = s - lt;
                    if lr <= max_l { eq_pair_mcx(b, l_t, lt, l_r, lr, ctl, &base, d_work); }
                }
                c_top_prod_round_acc(b, ctl, &buf, y_hi, t_hi, sh_loc, and_tmp, c0, h, work_pool, d_work);
                for lt in 0..=s.min(max_l) {
                    let lr = s - lt;
                    if lr <= max_l { eq_pair_mcx(b, l_t, lt, l_r, lr, ctl, &base, d_work); }
                }
            } else {
                c_top_prod_round_acc_dyn(
                    b, &buf, y_hi, t_hi, sh_loc, ctl, false,
                    |b, bk, dst| {
                        let mut c = base.clone();
                        c.push(bk);
                        for lt in 0..=s.min(max_l) {
                            let lr = s - lt;
                            if lr <= max_l { eq_pair_mcx(b, l_t, lt, l_r, lr, dst, &c, d_work); }
                        }
                    },
                    Some(c0), h, work_pool, d_work,
                );
            }
        }
        b.end()
    };
    let build_qd = |b: &mut B, d: usize, prec: usize, z_opt: Option<QubitId>| -> Vec<super::builder::G> {
        let mut base = vec![b_sw];
        if let Some(z) = z_opt { base.push(z); }
        let sh_loc = (255 + d) as isize - (prec + g_bits) as isize - base_sh;
        b.begin();
        if sh_loc < (2 * m_rt) as isize {
            if let (Some(and_tmp), None) = (and_tmp_opt, z_opt) {
                if d == 0 {
                    b.and_c(b_sw, q_msb[1], ctl);
                    c_top_prod_round_acc(b, ctl, &buf, r_hi, t_hi, sh_loc, and_tmp, c0, h, work_pool, d_work);
                    b.and_u(b_sw, q_msb[1], ctl);
                } else if d == 1 {
                    b.and_c(b_sw, q_msb[0], ctl);
                    c_top_prod_round_acc(b, ctl, &buf, r_hi, t_hi, sh_loc, and_tmp, c0, h, work_pool, d_work);
                    b.and_u(b_sw, q_msb[0], ctl);
                } else {
                    load_qbit_ctrls(b, d, ctl, &base);
                    c_top_prod_round_acc(b, ctl, &buf, r_hi, t_hi, sh_loc, and_tmp, c0, h, work_pool, d_work);
                    load_qbit_ctrls(b, d, ctl, &base);
                }
            } else {
                c_top_prod_round_acc_dyn(
                    b, &buf, r_hi, t_hi, sh_loc, ctl, false,
                    |b, bk, dst| {
                        let mut c = base.clone();
                        c.push(bk);
                        if d == 0 {
                            c.push(q_msb[1]);
                            mcx_dirty(b, &c, dst, d_work);
                        } else if d == 1 {
                            c.push(q_msb[0]);
                            mcx_dirty(b, &c, dst, d_work);
                        } else {
                            load_qbit_ctrls(b, d, dst, &c);
                        }
                    },
                    Some(c0), h, work_pool, d_work,
                );
            }
        }
        b.end()
    };
    let build_trial = |b: &mut B, d_cur: usize, prec: usize, z_opt: Option<QubitId>| -> Vec<super::builder::G> {
        let mut base = vec![b_sw];
        if let Some(z) = z_opt { base.push(z); }
        let sh_loc = (255 + d_cur) as isize - (prec + g_bits) as isize - base_sh;
        b.begin();
        if sh_loc < (2 * m_rt) as isize {
            if let (Some(and_tmp), None) = (and_tmp_opt, z_opt) {
                if d_cur <= 1 {
                    c_top_prod_round_acc(b, b_sw, &buf, r_hi, t_hi, sh_loc, and_tmp, c0, h, work_pool, d_work);
                } else {
                    load_s_ge_ctrls(b, d_cur - 1, ctl, &base);
                    c_top_prod_round_acc(b, ctl, &buf, r_hi, t_hi, sh_loc, and_tmp, c0, h, work_pool, d_work);
                    load_s_ge_ctrls(b, d_cur - 1, ctl, &base);
                }
            } else {
                c_top_prod_round_acc_dyn(
                    b, &buf, r_hi, t_hi, sh_loc, ctl, false,
                    |b, bk, dst| {
                        let mut c = base.clone();
                        c.push(bk);
                        if d_cur <= 1 {
                            mcx_dirty(b, &c, dst, d_work);
                        } else {
                            load_s_ge_ctrls(b, d_cur - 1, dst, &c);
                        }
                    },
                    Some(c0), h, work_pool, d_work,
                );
            }
        }
        b.end()
    };

    // 1. Accumulate coarse S_y ONCE into buf!
    let sy_rec = build_sy(b, w, None);
    b.play(&sy_rec, false);

    // 2. Accumulate coarse q_d * r_hi * t_hi for d = 0..d_max ONCE!
    let mut q_recs: Vec<Vec<super::builder::G>> = Vec::with_capacity(d_max);
    for d in 0..d_max {
        let rec = build_qd(b, d, w, None);
        b.play(&rec, false);
        q_recs.push(rec);
    }

    // Pre-record zoom-gated coarse & fine terms ONLY when `use_zoom == true`
    let zoom_recs = zoom.map(|z| {
        let sy_c = build_sy(b, w, Some(z));
        let sy_f = build_sy(b, prec_fine, Some(z));
        let q_c: Vec<_> = (0..d_max).map(|d| build_qd(b, d, w, Some(z))).collect();
        let q_f: Vec<_> = (0..d_max).map(|d| build_qd(b, d, prec_fine, Some(z))).collect();
        (z, sy_c, sy_f, q_c, q_f)
    });

    // 3. Erase q_sw from d_max down to 0!
    for d_cur in (0..=d_max).rev() {
        let trial_rec = build_trial(b, d_cur, w, None);
        b.play(&trial_rec, false);

        if let Some((z, ref sy_c, ref sy_f, ref q_c, ref q_f)) = zoom_recs {
            let mut z_all1 = vec![b_sw];
            z_all1.extend_from_slice(acc);
            // Step A: z ^= b_sw & (acc == 2^w - 1)
            b.x(acc[w]);
            mcx_dirty(b, &z_all1, z, d_work);
            // Step B: flip q_bit iff b_sw & !acc[w] & !z (definitely < 2^{256}!)
            b.x(z);
            flip_q_bit(b, d_cur, &[b_sw, acc[w], z]);
            b.x(z);
            b.x(acc[w]);
            // Step C: z ^= b_sw & (acc == 2^w) -> now z == b_sw & [acc in {2^w - 1, 2^w}]!
            for &q in &acc[..w] { b.x(q); }
            mcx_dirty(b, &z_all1, z, d_work);
            for &q in &acc[..w] { b.x(q); }

            // Step D: Pass 2 gated on z (99% of shots skip!)
            let trial_c = build_trial(b, d_cur, w, Some(z));
            let trial_f = build_trial(b, d_cur, prec_fine, Some(z));
            // Clear coarse buf on z == 1
            b.play(&trial_c, true);
            for d in (0..d_cur).rev() { b.play(&q_c[d], true); }
            b.play(sy_c, true);
            // Compute fine buf (2w - 1 bits mod 2^{w+1}) on z == 1
            b.play(sy_f, false);
            for d in 0..d_cur { b.play(&q_f[d], false); }
            b.play(&trial_f, false);
            // Flip q_bit iff b_sw & z & acc[w]
            flip_q_bit(b, d_cur, &[b_sw, z, acc[w]]);
            // Uncompute fine buf on z == 1
            b.play(&trial_f, true);
            for d in (0..d_cur).rev() { b.play(&q_f[d], true); }
            b.play(sy_f, true);
            // Restore coarse buf on z == 1
            b.play(sy_c, false);
            for d in 0..d_cur { b.play(&q_c[d], false); }
            b.play(&trial_c, false);

            // Step E: Uncompute z
            for &q in &acc[..w] { b.x(q); }
            mcx_dirty(b, &z_all1, z, d_work);
            for &q in &acc[..w] { b.x(q); }
            b.x(acc[w]);
            mcx_dirty(b, &z_all1, z, d_work);
            b.x(acc[w]);
        } else {
            b.x(acc[w]);
            flip_q_bit(b, d_cur, &[b_sw, acc[w]]);
            b.x(acc[w]);
        }

        b.play(&trial_rec, true);
        if d_cur > 0 {
            b.play(&q_recs[d_cur - 1], true);
        }
    }

    // 4. Uncompute coarse S_y ONCE -> restores d_lo == D, acc == |0>, zoom == |0>!
    b.play(&sy_rec, true);
    b.free_n(&raw_acc);

    barrel_rot_gated(b, r_sl, l_t, true, Some(b_sw), tmp_rot);
    barrel_rot_gated(b, q_sl, l_r, true, Some(b_sw), tmp_rot);
    barrel_rot_gated(b, y_sl, l_r, true, Some(b_sw), tmp_rot);
    b.play(clz_rec, true);
}

/// Wave 7 ZERO-`l_r` Step 3.2 Part A (`-3..-4 Q` vs Wave 5/6, works for ANY `q0_bits >= 8` and `l_t.len() in 1..=4`!):
/// Keeps `q_sl` (`r_j`) and `y_sl` (`r_{j+1}`) UNROTATED (NO `l_r` register, NO 128-bit rotations of `q_sl`/`y_sl`!).
/// Rotates ONLY `r_sl` (`t_j`) left by `L_t = clz(r_sl).min(l_t_max)`, tucks:
///   - `q_sw[L_t - v]` into `r_sl[v - 1]` for `1 <= v <= L_t`,
///   - `q_sw[L_t + u]` into `y_sl[127 - u]` for `0 <= u < L_r_eff = clz(q_sl).min(q0_bits - 2 - L_t)`,
/// leaving `y_pad[0..2]` holding `(q_sw[L_t + L_r_eff], q_sw[L_t + L_r_eff + 1])` and `y_pad[2..]` provably `|0>`!
pub fn tuck_qsw_from_ypad_nolr(
    b: &mut B,
    r_sl: &[QubitId],  // len 128, holds t_j
    q_sl: &[QubitId],  // len 128, holds r_j (NEVER modified!)
    y_sl: &[QubitId],  // len 128, holds r_{j+1}
    y_pad: &[QubitId], // len q0_bits >= 8, holds q_sw when b_sw == 1, 0 when b_sw == 0
    l_t: &[QubitId],   // len l_bits in 1..=4
    b_sw: QubitId,
    tmp: QubitId,
    dirty: &[QubitId],
) -> Vec<super::builder::G> {
    let q0_bits = y_pad.len();
    assert!(q0_bits >= 8, "tuck_qsw_from_ypad_nolr requires q0_bits >= 8");
    let ll_mode = super::lehmer_pl::lehmer_q_cap() < 680 && super::lehmer_pl::low_lambda_mode();
    let n_tuck = q0_bits - 2;
    let l_t_max = ((1usize << l_t.len()) - 1).min(n_tuck);
    let l_r_max = n_tuck.min(if super::lehmer_pl::slim_staged() { n_tuck } else if ll_mode { 18 } else { 15 });

    b.begin();
    clz_probe(b, r_sl, l_t, l_t_max, tmp, dirty);
    let clz_rec = b.end();
    b.play(&clz_rec, false);

    // 1. Rotate r_sl left by L_t, right-rotate y_pad by L_t, and tuck q_sw[L_t - v] -> r_sl[v - 1]!
    barrel_rot_gated(b, r_sl, l_t, false, Some(b_sw), tmp);
    barrel_rot_gated(b, y_pad, l_t, true, Some(b_sw), tmp);
    for v in 1..=l_t_max {
        ge_const_cubes_mcx(b, l_t, v, tmp, &[b_sw], dirty);
        cswap_regs(b, tmp, &[y_pad[q0_bits - v]], &[r_sl[v - 1]]);
        ge_const_cubes_mcx(b, l_t, v, tmp, &[b_sw], dirty);
    }

    // 2. Tuck y_pad[0] -> y_sl[127 - u] for u = 0..l_r_max gated on b_sw & [L_r >= u + 1] & [L_t < n_tuck - u]!
    for u in 0..l_r_max {
        let t_lim = n_tuck - u;
        let compute_tuck = |b: &mut B| {
            let mut ctrls: Vec<QubitId> = Vec::with_capacity(u + 2);
            ctrls.push(b_sw);
            for j in (127 - u)..128 {
                b.x(q_sl[j]);
                ctrls.push(q_sl[j]);
            }
            super::mask::mcx_dirty(b, &ctrls, tmp, dirty);
            if t_lim <= l_t_max {
                ge_const_cubes_mcx(b, l_t, t_lim, tmp, &ctrls, dirty);
            }
            for j in (127 - u)..128 {
                b.x(q_sl[j]);
            }
        };
        compute_tuck(b);
        cswap_regs(b, tmp, &[y_pad[0]], &[y_sl[127 - u]]);
        for i in 0..(q0_bits - 1) {
            cswap_regs(b, tmp, &[y_pad[i]], &[y_pad[i + 1]]);
        }
        compute_tuck(b);
    }

    clz_rec
}

/// Zero-`tmp` variant of `tuck_qsw_from_ypad_nolr` (`-1 Q` peak -> fits `q0_bits = 9, l_bits = 3` at `Q = 657`!).
pub fn tuck_qsw_from_ypad_nolr_zero_tmp(
    b: &mut B,
    r_sl: &[QubitId],
    q_sl: &[QubitId],
    y_sl: &[QubitId],
    y_pad: &[QubitId],
    l_t: &[QubitId],
    b_sw: QubitId,
    dirty: &[QubitId],
) -> Vec<super::builder::G> {
    use super::mask::mcx_dirty;
    let q0_bits = y_pad.len();
    assert!(q0_bits >= 8, "tuck_qsw_from_ypad_nolr_zero_tmp requires q0_bits >= 8");
    let n_tuck = q0_bits - 2;
    let lw = l_t.len();
    let l_t_max = ((1usize << lw) - 1).min(n_tuck);
    let l_r_max = if super::lehmer_pl::slim_staged() { n_tuck } else { n_tuck.min(15) };

    let cswap_mcx = |b: &mut B, ctrls: &[QubitId], u: QubitId, v: QubitId| {
        b.cx(v, u);
        let mut c = Vec::with_capacity(ctrls.len() + 1);
        c.extend_from_slice(ctrls);
        c.push(u);
        mcx_dirty(b, &c, v, dirty);
        b.cx(v, u);
    };

    // 0. Zero-tmp exact XOR-telescope clz_probe on r_sl into l_t (lw <= 3 bits)
    b.begin();
    for m in 1..=l_t_max {
        let hi = &r_sl[128 - m..128];
        let mask = (m - 1) ^ m;
        for &q in hi { b.x(q); }
        for bit in 0..lw {
            if ((mask >> bit) & 1) == 1 {
                mcx_dirty(b, hi, l_t[bit], dirty);
            }
        }
        for &q in hi { b.x(q); }
    }
    let clz_rec = b.end();
    b.play(&clz_rec, false);

    // 1. Zero-tmp gated barrel rotations of r_sl (left) and y_pad (right) by l_t
    let rot_zero_tmp = |b: &mut B, v: &[QubitId], down: bool| {
        let n = v.len();
        if n < 2 { return; }
        for (k, &ck) in l_t.iter().enumerate() {
            let sh = (1usize << k) % n;
            if sh == 0 { continue; }
            let step = if down { sh } else { n - sh };
            let (mut gcd, mut r) = (n, step);
            while r != 0 { (gcd, r) = (r, gcd % r); }
            for start in 0..gcd {
                let mut i = start;
                loop {
                    let j = (i + step) % n;
                    if j == start { break; }
                    cswap_mcx(b, &[b_sw, ck], v[i], v[j]);
                    i = j;
                }
            }
        }
    };
    rot_zero_tmp(b, r_sl, false);
    rot_zero_tmp(b, y_pad, true);

    // Helper: invoke `f(b, ctrls)` once for each disjoint prefix cube of `[l_t >= k]`
    let for_ge_cubes = |b: &mut B, k: usize, extra: &[QubitId], f: &mut dyn FnMut(&mut B, &[QubitId])| {
        if k == 0 { f(b, extra); return; }
        if k >= (1usize << lw) { return; }
        let mut emit = |b: &mut B, prefix_from: usize, val: usize| {
            let mut ctrls = Vec::with_capacity(extra.len() + (lw - prefix_from));
            ctrls.extend_from_slice(extra);
            for bit in prefix_from..lw {
                if ((val >> bit) & 1) == 0 { b.x(l_t[bit]); }
                ctrls.push(l_t[bit]);
            }
            f(b, &ctrls);
            for bit in prefix_from..lw {
                if ((val >> bit) & 1) == 0 { b.x(l_t[bit]); }
            }
        };
        for i in (0..lw).rev() {
            if ((k >> i) & 1) == 0 {
                let val = (k & !((1usize << (i + 1)) - 1)) | (1usize << i);
                emit(b, i, val);
            }
        }
        emit(b, 0, k);
    };

    // Helper: invoke `f(b, ctrls)` once for each disjoint prefix cube of `[l_t < k]`
    let for_lt_cubes = |b: &mut B, k: usize, extra: &[QubitId], f: &mut dyn FnMut(&mut B, &[QubitId])| {
        if k == 0 { return; }
        if k >= (1usize << lw) { f(b, extra); return; }
        for i in (0..lw).rev() {
            if ((k >> i) & 1) == 1 {
                let val = k & !((1usize << (i + 1)) - 1);
                let mut ctrls = Vec::with_capacity(extra.len() + (lw - i));
                ctrls.extend_from_slice(extra);
                for bit in i..lw {
                    if ((val >> bit) & 1) == 0 { b.x(l_t[bit]); }
                    ctrls.push(l_t[bit]);
                }
                f(b, &ctrls);
                for bit in i..lw {
                    if ((val >> bit) & 1) == 0 { b.x(l_t[bit]); }
                }
            }
        }
    };

    for v in 1..=l_t_max {
        for_ge_cubes(b, v, &[b_sw], &mut |b, ctrls| {
            cswap_mcx(b, ctrls, y_pad[q0_bits - v], r_sl[v - 1]);
        });
    }

    // 2. Tuck y_pad[0] -> y_sl[127 - u] for u = 0..l_r_max gated on b_sw & [L_r >= u + 1] & [L_t < n_tuck - u]!
    for u in 0..l_r_max {
        let t_lim = n_tuck - u;
        let mut base = Vec::with_capacity(u + 2);
        base.push(b_sw);
        for j in (127 - u)..128 {
            b.x(q_sl[j]);
            base.push(q_sl[j]);
        }
        for_lt_cubes(b, t_lim, &base, &mut |b, ctrls| {
            cswap_mcx(b, ctrls, y_pad[0], y_sl[127 - u]);
            for i in 0..(q0_bits - 1) {
                cswap_mcx(b, ctrls, y_pad[i], y_pad[i + 1]);
            }
        });
        for j in (127 - u)..128 {
            b.x(q_sl[j]);
        }
    }

    clz_rec
}

/// Wave 10/11 Staged Tuck (`-1 Q` EXACT vs `tuck_qsw_from_ypad_nolr_zero_tmp`, stacks with `pack_pl_256_core`!):
/// Allocates `l_t[2]` first, tucks 4 bits on `b_sw & l_t[2]`, parks `y_pad[q0_bits-1]` in `y_sl[127]`
/// on `b_sw & !l_t[2] & !q_sl[127]` (making `y_pad[q0_bits-1] == |0>` identically for ALL valid states!),
/// re-designates `y_pad[q0_bits-1]` as `l_t[0]`, allocates `l_t[1]`, finishes rotating & tucking on `y_pad[..q0_bits-1]`,
/// frees `y_pad[2..q0_bits-1]`, and returns `(l_t, clz_rec)` whose post-state is 100% bit-for-bit identical
/// to `tuck_qsw_from_ypad_nolr_zero_tmp`! Note: if `y_pad[q0_bits-1]` is borrowed (e.g. `p_reg[128]`),
/// caller frees only `&l_t[1..]` after `erase_qsw` restores `l_t[0] == |0>`!
pub fn tuck_qsw_from_ypad_nolr_staged(
    b: &mut B,
    r_sl: &[QubitId],
    q_sl: &[QubitId],
    y_sl: &[QubitId],
    y_pad: &[QubitId],
    b_sw: QubitId,
    dirty: &[QubitId],
) -> (Vec<QubitId>, Vec<super::builder::G>) {
    use super::mask::mcx_dirty;
    let q0_bits = y_pad.len();
    assert!(q0_bits >= 8, "tuck_qsw_from_ypad_nolr_staged requires q0_bits >= 8");
    let lw = if super::lehmer_pl::slim_staged() { 5usize } else { 3usize };
    let first = 1usize << (lw-1);
    let n_tuck = q0_bits - 2;
    let l_t_max = ((1usize << lw) - 1).min(n_tuck);
    let l_r_max = if lw == 5 { n_tuck } else { n_tuck.min(15) };
    let m = q0_bits - 1;

    let cswap_mcx = |b: &mut B, ctrls: &[QubitId], u: QubitId, v: QubitId| {
        b.cx(v, u);
        let mut c = Vec::with_capacity(ctrls.len() + 1);
        c.extend_from_slice(ctrls);
        c.push(u);
        mcx_dirty(b, &c, v, dirty);
        b.cx(v, u);
    };

    let rot_const = |b: &mut B, v: &[QubitId], sh: usize, down: bool, ctrls: &[QubitId]| {
        let n = v.len();
        let sh = sh % n;
        if n < 2 || sh == 0 { return; }
        let step = if down { sh } else { n - sh };
        let (mut gcd, mut r) = (n, step);
        while r != 0 { (gcd, r) = (r, gcd % r); }
        for start in 0..gcd {
            let mut i = start;
            loop {
                let j = (i + step) % n;
                if j == start { break; }
                cswap_mcx(b, ctrls, v[i], v[j]);
                i = j;
            }
        }
    };

    // Read the top bit of the count first. If set, rotate and
    // tuck a whole block. Otherwise the top digit is zero unless
    // R has leading zeros, in which case Y<R has a free slot.
    let l_t2 = b.alloc();
    {
        let hi4 = &r_sl[128-first..128];
        for &q in hi4 { b.x(q); }
        mcx_dirty(b, hi4, l_t2, dirty);
        for &q in hi4 { b.x(q); }
    }

    rot_const(b, r_sl, first, false, &[b_sw, l_t2]);
    rot_const(b, y_pad, first, true, &[b_sw, l_t2]);
    for v in 1..=first {
        cswap_mcx(b, &[b_sw, l_t2], y_pad[q0_bits - v], r_sl[v - 1]);
    }

    // 3. On b_sw & !l_t2 & !q_sl[127]: park y_pad[m] into clean y_sl[127]!
    b.x(l_t2);
    b.x(q_sl[127]);
    cswap_mcx(b, &[b_sw, l_t2, q_sl[127]], y_pad[m], y_sl[127]);
    b.x(q_sl[127]);
    b.x(l_t2);

    // 4. y_pad[m] is now provably |0> -> re-designate as l_t0 and allocate l_t1 (peak = live0 + 2)!
    let l_t0 = y_pad[m];
    let l_t1 = b.alloc();
    let mut l_t = vec![l_t0, l_t1];
    l_t.extend(b.alloc_n(lw-3));
    l_t.push(l_t2);

    // Record standard clz_rec on unrotated r_sl (returned for erase_qsw to play in reverse!).
    b.begin();
    for k in 1..=l_t_max {
        let hi = &r_sl[128 - k..128];
        let mask = (k - 1) ^ k;
        for &q in hi { b.x(q); }
        for bit in 0..lw {
            if ((mask >> bit) & 1) == 1 {
                mcx_dirty(b, hi, l_t[bit], dirty);
            }
        }
        for &q in hi { b.x(q); }
    }
    let clz_rec = b.end();

    // Recover the lower count bits on both arms.
    {
        b.x(l_t2);
        for k in 1..first {
            let hi = &r_sl[128 - k..128];
            let mask = (k - 1) ^ k;
            let mut ctrls = Vec::with_capacity(k + 2);
            ctrls.push(b_sw);
            ctrls.push(l_t2);
            for &q in hi { b.x(q); ctrls.push(q); }
            for (i,&q) in l_t[..lw-1].iter().enumerate() {
                if mask >> i & 1 != 0 { mcx_dirty(b, &ctrls, q, dirty); }
            }
            for &q in hi { b.x(q); }
        }
        b.x(l_t2);
        let sub_hi = l_t_max.saturating_sub(first);
        for k in 1..=sub_hi {
            let hi = &r_sl[128 - k..128];
            let mask = (k - 1) ^ k;
            let mut ctrls = Vec::with_capacity(k + 2);
            ctrls.push(b_sw);
            ctrls.push(l_t2);
            for &q in hi { b.x(q); ctrls.push(q); }
            for (i,&q) in l_t[..lw-1].iter().enumerate() {
                if mask >> i & 1 != 0 { mcx_dirty(b, &ctrls, q, dirty); }
            }
            for &q in hi { b.x(q); }
        }
        b.x(b_sw);
        for k in 1..=l_t_max {
            let hi = &r_sl[128 - k..128];
            let mask = (k - 1) ^ k;
            let mut ctrls = Vec::with_capacity(k + 1);
            ctrls.push(b_sw);
            for &q in hi { b.x(q); ctrls.push(q); }
            for (i,&q) in l_t[..lw-1].iter().enumerate() {
                if mask >> i & 1 != 0 { mcx_dirty(b, &ctrls, q, dirty); }
            }
            for &q in hi { b.x(q); }
        }
        b.x(b_sw);
    }

    let yp_lo = &y_pad[..m];
    if lw == 5 {
        let low = &l_t[..lw-1];
        for (i,&q) in low.iter().enumerate() {
            rot_const(b, r_sl, 1 << i, false, &[b_sw,q]);
            rot_const(b, yp_lo, 1 << i, true, &[b_sw,q]);
        }
        for count in 1..first {
            let mut gates = vec![b_sw];
            for (i,&q) in low.iter().enumerate() {
                if count >> i & 1 == 0 { b.x(q); }
                gates.push(q);
            }
            for v in 1..=count { cswap_mcx(b, &gates, yp_lo[m-v], r_sl[v-1]); }
            b.x(l_t2);
            b.x(q_sl[127]);
            gates.extend([l_t2,q_sl[127]]);
            cswap_mcx(b, &gates, yp_lo[m-count], y_sl[127]);
            b.x(q_sl[127]);
            b.x(l_t2);
            for (i,&q) in low.iter().enumerate() {
                if count >> i & 1 == 0 { b.x(q); }
            }
        }
    } else {
        // 5. Finish rotating r_sl left by (2*l_t1 + l_t0) and y_pad[..m] right by (2*l_t1 + l_t0), then tuck sub_lt bits!
        rot_const(b, r_sl, 1, false, &[b_sw, l_t0]);
        rot_const(b, r_sl, 2, false, &[b_sw, l_t1]);
        rot_const(b, yp_lo, 1, true, &[b_sw, l_t0]);
        rot_const(b, yp_lo, 2, true, &[b_sw, l_t1]);
        cswap_mcx(b, &[b_sw, l_t1], yp_lo[m - 1], r_sl[0]);
        b.x(l_t1);
        cswap_mcx(b, &[b_sw, l_t1, l_t0], yp_lo[m - 1], r_sl[0]);
        b.x(l_t1);
        cswap_mcx(b, &[b_sw, l_t1], yp_lo[m - 2], r_sl[1]);
        cswap_mcx(b, &[b_sw, l_t1, l_t0], yp_lo[m - 3], r_sl[2]);

        // 6. Unpark q_sw[m] from y_sl[127] into yp_lo[m - sub_lt] when b_sw & !l_t2 & !q_sl[127] & sub_lt >= 1!
        b.x(l_t2);
        b.x(q_sl[127]);
        b.x(l_t1);
        cswap_mcx(b, &[b_sw, l_t2, q_sl[127], l_t1, l_t0], yp_lo[m - 1], y_sl[127]);
        b.x(l_t1);
        b.x(l_t0);
        cswap_mcx(b, &[b_sw, l_t2, q_sl[127], l_t1, l_t0], yp_lo[m - 2], y_sl[127]);
        b.x(l_t0);
        cswap_mcx(b, &[b_sw, l_t2, q_sl[127], l_t1, l_t0], yp_lo[m - 3], y_sl[127]);
        b.x(q_sl[127]);
        b.x(l_t2);
    }

    // 7. Run Phase 2 (u = 0..l_r_max) on yp_lo (len m = q0_bits - 1)!
    let for_lt_cubes = |b: &mut B, k: usize, extra: &[QubitId], f: &mut dyn FnMut(&mut B, &[QubitId])| {
        if k == 0 { return; }
        if k >= (1usize << lw) { f(b, extra); return; }
        for i in (0..lw).rev() {
            if ((k >> i) & 1) == 1 {
                let val = k & !((1usize << (i + 1)) - 1);
                let mut ctrls = Vec::with_capacity(extra.len() + (lw - i));
                ctrls.extend_from_slice(extra);
                for bit in i..lw {
                    if ((val >> bit) & 1) == 0 { b.x(l_t[bit]); }
                    ctrls.push(l_t[bit]);
                }
                f(b, &ctrls);
                for bit in i..lw {
                    if ((val >> bit) & 1) == 0 { b.x(l_t[bit]); }
                }
            }
        }
    };
    for u in 0..l_r_max {
        let t_lim = n_tuck - u;
        let mut base = Vec::with_capacity(u + 2);
        base.push(b_sw);
        for j in (127 - u)..128 {
            b.x(q_sl[j]);
            base.push(q_sl[j]);
        }
        for_lt_cubes(b, t_lim, &base, &mut |b, ctrls| {
            cswap_mcx(b, ctrls, yp_lo[0], y_sl[127 - u]);
            for i in 0..(m - 1) {
                cswap_mcx(b, ctrls, yp_lo[i], yp_lo[i + 1]);
            }
        });
        for j in (127 - u)..128 {
            b.x(q_sl[j]);
        }
    }

    b.free_n(&y_pad[2..m]);
    (l_t, clz_rec)
}

/// Wave 7 ZERO-`l_r`, ZERO-`and_tmp`, `O(N)` incremental + Dirty-Guarded 2-Pass Zoom-In Step 3.2 Part B!
/// Combines:
///   - ZERO `l_r` register (`-3..-4 Q` vs Wave 5/6) & ZERO 128-bit rotations of `q_sl`/`y_sl`,
///   - `G = 8` dirty low guard qubits (`[0, +1]` ULP at ZERO clean qubits),
///   - Automatic 2-Pass Zoom-In (`prec_fine = (2*w - 1).min(20)` when `w_acc < 12`, 99% of shots skip Pass 2!),
///   - Exact `/2` anti-wrap dedicated final `q_msb[1]` step!
/// Peak with 258-Q `p_reg`: **`651 + l_t.len() + w_acc`** (e.g. `665 Q` @ `lb=3, w=11 -> 19b zoom`; `660 Q` @ `lb=2, w=7 -> 11b zoom`!).
pub fn erase_qsw_tucked_and_untuck_nolr_zoom(
    b: &mut B,
    r_sl: &[QubitId],
    q_sl: &[QubitId],
    y_sl: &[QubitId],
    l_t: &[QubitId],
    q_msb: &[QubitId],
    q0_bits: usize,
    b_sw: QubitId,
    w_acc: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
    clz_rec: &[super::builder::G],
    tmp_rot: QubitId,
) {
    erase_qsw_tucked_and_untuck_nolr_zoom_ex(
        b, r_sl, q_sl, y_sl, l_t, q_msb, q0_bits, b_sw, w_acc, None, Some(c0), h, pool, dirty, clz_rec, Some(tmp_rot),
    );
}

pub fn erase_qsw_tucked_and_untuck_nolr_zoom_ex(
    b: &mut B,
    r_sl: &[QubitId],
    q_sl: &[QubitId],
    y_sl: &[QubitId],
    l_t: &[QubitId],
    q_msb: &[QubitId],
    q0_bits: usize,
    b_sw: QubitId,
    w_acc: usize,
    zoom_ext: Option<QubitId>,
    c0_opt: Option<QubitId>,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
    clz_rec: &[super::builder::G],
    tmp_rot_opt: Option<QubitId>,
) {
    use super::mask::mcx_dirty;
    let ll_mode = super::lehmer_pl::lehmer_q_cap() < 680 && super::lehmer_pl::low_lambda_mode();
    let n_tuck = q0_bits - 2;
    let l_t_max = ((1usize << l_t.len()) - 1).min(n_tuck);
    let l_r_max = n_tuck.min(if super::lehmer_pl::slim_staged() { n_tuck } else if ll_mode { 18 } else { 15 });

    // In the tight split the product rows carry their rounding
    // directly in the factor. The trial can reuse both row controls.
    let tight = c0_opt == pool.first().copied() && c0_opt.is_some() && super::lehmer_pl::slim_staged();
    let use_zoom = !super::lehmer_pl::slim_staged() && (w_acc <= 9 || (w_acc == 10 && !pool.is_empty() && super::lehmer_pl::lehmer_q_cap() <= 664) || (ll_mode && w_acc <= 22))
        && w_acc >= 5 && dirty.len() >= w_acc + 28;
    let borrow_r127 = use_zoom && zoom_ext == Some(r_sl[127]) && pool.is_empty() && c0_opt.is_none();
    let use_4pass = use_zoom && (w_acc == 5 || (w_acc == 6 && tmp_rot_opt.is_none()))
        && (zoom_ext.is_none() || borrow_r127 || super::lehmer_pl::lehmer_q_cap() <= 657);
    let raw_acc = b.alloc_n(if use_zoom && zoom_ext.is_some() { w_acc } else { w_acc + 1 });
    let (w, acc, zoom, z2_opt): (usize, &[QubitId], Option<QubitId>, Option<QubitId>) = if use_4pass {
        if w_acc == 6 {
            // 4-Pass Pebbled Zoom-In (w_acc == 6 -> 7 clean wires total with or without zoom_ext, ZERO tmp_rot -> fits Q=656!):
            // acc = raw_acc[..5] (w = 4), z2 = raw_acc[5], z1 = zoom_ext or raw_acc[6] -> prec 4 -> 7 -> 10 -> 13 bits!
            (4usize, &raw_acc[..5], Some(zoom_ext.unwrap_or_else(|| raw_acc[6])), Some(raw_acc[5]))
        } else {
            // 4-Pass Pebbled Zoom-In (w_acc == 5 -> 6 clean wires total with or without zoom_ext, ZERO tmp_rot -> fits Q=655!):
            // acc = raw_acc[..4] (w = 3), z2 = raw_acc[4], z1 = zoom_ext or raw_acc[5] -> prec 3 -> 5 -> 7 -> 9 bits!
            (3usize, &raw_acc[..4], Some(zoom_ext.unwrap_or_else(|| raw_acc[5])), Some(raw_acc[4]))
        }
    } else if use_zoom {
        (w_acc - 1, &raw_acc[..w_acc], Some(zoom_ext.unwrap_or_else(|| raw_acc[w_acc])), None)
    } else {
        (w_acc, &raw_acc[..], None, None)
    };
    let (p1_4, p2_4, p3_4, p4_4, pm2_4, pm3_4, pm4_4) = if w == 4 {
        (4usize, 7usize, 10usize, 13usize, 6usize, 9usize, 12usize)
    } else {
        (3usize, 5usize, 7usize, 9usize, 4usize, 6usize, 8usize)
    };
    let prec_fine = if use_4pass { p4_4 } else if use_zoom { (2 * w - 1).min(if ll_mode { 24 } else { 20 }) } else { w };
    let prec_fine_m = if use_4pass { pm4_4 } else if use_zoom { (2 * w - 2).min(if ll_mode { 24 } else { 20 }).max(w) } else { w };
    let slim = super::lehmer_pl::slim_staged();
    // Specialize ranges of the leading-zero count. On a selected
    // arm its fixed high bits and the enable are known. Except at
    // saturation the normalized leading bit is also known. Other
    // arms restore even a dirty accumulator by reversing every sum.
    let grouped = slim && w < 14;
    let mut pattern = 0;
    let mut next = 0;
    while next <= l_t_max {
        let start = next;
        // Retain at least thirteen fractional places on the
        // high-probability arm by specializing more count bits.
        let low = if !grouped { l_t.len() }
            else if start >= 8 && w >= 9 || w >= 11 { 3 }
            else if start >= 4 || w >= 10 { 2 }
            else if start >= 2 || w >= 9 { 1 }
            else { 0 };
        let group = start >> low;
        let (l_t, prefix) = l_t.split_at(low);
        let l_t_max = l_t_max.min(start+(1<<low)-1);
        let r_limit = l_r_max.min(n_tuck-start);
        let lend = grouped && l_t_max < n_tuck;
        // Specialize on low, unused bits of R as well. Their value is
        // fixed on the selected arm, so they extend the accumulator.
        let extra_width = if grouped && super::lehmer_pl::sub660_staged() {
            8usize.saturating_sub(w).min(if start < 4 { 2 } else { 1 })
        } else { 0 };
        let extra_bits = &q_sl[16..16 + extra_width];
        let keys = [prefix, extra_bits].concat();
        let arm = acc[0];
        let select = |b: &mut B| {
            eq_const_mcx(b, &keys, group | pattern << prefix.len(), arm, &[b_sw], dirty);
        };
        let mut extended = Vec::new();
        if grouped {
            select(b);
            for (j, &q) in extra_bits.iter().enumerate() {
                if pattern >> j & 1 != 0 { b.x(q); }
                extended.push(q);
            }
            for (j,&q) in prefix.iter().enumerate() {
                if group >> j & 1 != 0 { b.x(q); }
                extended.push(q);
            }
            b.x(b_sw);
            extended.push(b_sw);
            if lend { b.x(r_sl[127]); extended.push(r_sl[127]); }
            extended.extend_from_slice(&acc[1..]);
        }
        let outer = b_sw;
        let b_sw = if grouped { arm } else { outer };
        let acc = if grouped { &extended[..] } else { acc };
        let w = acc.len()-1;
        let fine = slim && !use_zoom && w < 26;
        let prec_fine = if fine { 28 } else { prec_fine };
        let g_bits = if slim { if fine && super::lehmer_pl::sub660_staged() { 7 } else if fine { 6 } else { 4 } } else if dirty.len() >= w + 28 && (use_zoom || w_acc < 14 || ll_mode) {
            if use_4pass { 12usize } else { 8usize }
        } else {
            0usize
        };
        let mut buf = Vec::with_capacity(g_bits + w + 1);
        // R is unchanged throughout erasure. Use its low wires instead
        // of payload bits that can change between the paired traversals.
        buf.extend_from_slice(if slim { &q_sl[..g_bits] } else { &dirty[..g_bits] });
        buf.extend_from_slice(acc);
        let d_work_full = &dirty[g_bits..];
        let (d_ctl, d_work): (QubitId, &[QubitId]) = if let Some(t) = tmp_rot_opt {
            (t, d_work_full)
        } else {
            (d_work_full[d_work_full.len() - 1], &d_work_full[..d_work_full.len() - 1])
        };
        let ctl_for = |z_opt: Option<QubitId>| -> (QubitId, bool) {
            if let Some(t) = tmp_rot_opt {
                (t, false)
            } else if let Some(cz) = if z_opt.is_none() { z2_opt.or(zoom) } else { None } {
                // Pass 1 (z_opt == None): z2 (or zoom) is guaranteed |0> -> clean ctl at ZERO overhead!
                (cz, false)
            } else {
                (d_ctl, true)
            }
        };

        let m_t = (prec_fine + g_bits + 2).min(128 - l_r_max - 2).min(128 - 16);
        let mut normalized = r_sl[128-m_t..].to_vec();
        if lend { normalized[m_t-1]=b_sw; }
        let t_hi = &normalized[..];
        let t_hi_lo = if borrow_r127 { &t_hi[..m_t - 1] } else { t_hi };

        let (and_tmp_opt, work_pool): (Option<QubitId>, &[QubitId]) = if !pool.is_empty() && c0_opt.is_some() && tmp_rot_opt.is_some() {
            (Some(pool[0]), &pool[1..])
        } else {
            (None, pool)
        };

        let add_single_bit_t = |b: &mut B, bit_ctl: QubitId, sh_bit: isize, sub: bool| {
            if sh_bit <= 0 {
                let off = (-sh_bit) as usize;
                if off < buf.len() {
                    if let Some(c0) = c0_opt {
                        cadd_fast(b, bit_ctl, &buf[off..], t_hi, buf.len() - off, c0, h, work_pool, d_work);
                    } else {
                        if sub {
                            csub_zero_c0(b, bit_ctl, &buf[off..], t_hi_lo, d_work);
                        } else {
                            cadd_zero_c0(b, bit_ctl, &buf[off..], t_hi_lo, d_work);
                        }
                        if borrow_r127 && off + m_t - 1 < buf.len() {
                            add_const_u64(b, &buf[off + m_t - 1..], 1, Some(bit_ctl), sub, d_work);
                        }
                    }
                }
            } else {
                let d = sh_bit as usize;
                if d > m_t { return; }
                if let Some(c0) = c0_opt {
                    if d < m_t {
                        if slim {
                            cadd_fast(b, bit_ctl, &buf, &t_hi[d..], buf.len(), t_hi[d-1], if tight { t_hi[d-1] } else { c0 }, work_pool, d_work);
                        } else if h == c0 {
                            cadd_fast(b, bit_ctl, &buf, &t_hi[d..], buf.len(), c0, c0, work_pool, d_work);
                            b.and_c(bit_ctl, t_hi[d - 1], c0);
                            add_const_u64(b, &buf, 1, Some(c0), false, d_work);
                            b.and_u(bit_ctl, t_hi[d - 1], c0);
                        } else {
                            b.and_c(bit_ctl, t_hi[d - 1], c0);
                            cadd_fast(b, bit_ctl, &buf, &t_hi[d..], buf.len(), c0, h, work_pool, d_work);
                            b.and_u(bit_ctl, t_hi[d - 1], c0);
                        }
                    } else if tight {
                        increment_above(b, bit_ctl, t_hi[m_t-1], &buf, d_work);
                    } else {
                        b.and_c(bit_ctl, t_hi[m_t - 1], c0);
                        add_const_u64(b, &buf, 1, Some(c0), false, d_work);
                        b.and_u(bit_ctl, t_hi[m_t - 1], c0);
                    }
                } else if borrow_r127 {
                    if d < m_t {
                        if d < t_hi_lo.len() {
                            if sub { csub_zero_c0(b, bit_ctl, &buf, &t_hi_lo[d..], d_work); }
                            else { cadd_zero_c0(b, bit_ctl, &buf, &t_hi_lo[d..], d_work); }
                        }
                        if sub { csub_zero_c0(b, bit_ctl, &buf, &[t_hi_lo[d - 1]], d_work); }
                        else { cadd_zero_c0(b, bit_ctl, &buf, &[t_hi_lo[d - 1]], d_work); }
                        if m_t - 1 - d < buf.len() {
                            add_const_u64(b, &buf[m_t - 1 - d..], 1, Some(bit_ctl), sub, d_work);
                        }
                    } else {
                        add_const_u64(b, &buf, 1, Some(bit_ctl), sub, d_work);
                    }
                } else if sub {
                    if d < m_t {
                        csub_zero_c0(b, bit_ctl, &buf, &t_hi[d..], d_work);
                        csub_zero_c0(b, bit_ctl, &buf, &[t_hi[d - 1]], d_work);
                    } else {
                        csub_zero_c0(b, bit_ctl, &buf, &[t_hi[m_t - 1]], d_work);
                    }
                } else {
                    if d < m_t {
                        cadd_zero_c0(b, bit_ctl, &buf, &t_hi[d..], d_work);
                        cadd_zero_c0(b, bit_ctl, &buf, &[t_hi[d - 1]], d_work);
                    } else {
                        cadd_zero_c0(b, bit_ctl, &buf, &[t_hi[m_t - 1]], d_work);
                    }
                }
            }
        };

        // Every selected fine trial has u >= -lt and clz(R) >=
        // u+gain. Hence the first gain-lt bits of R and Y (< R)
        // cannot contribute, even while they hold tucked digits.
        let leading = |prec: usize, lt: usize| {
            if fine { prec.saturating_sub(w+lt) } else { 0 }
        };
        let build_sy_with_slots = |b: &mut B, slots: &[QubitId], prec: usize, sh_extra: isize, z_opt: Option<QubitId>| -> Vec<super::builder::G> {
            let (ctl, ctl_dirty) = ctl_for(z_opt);
            let mut base = vec![b_sw];
            if let Some(z) = z_opt { base.push(z); }
            let y_start = 128 - m_t;
            let y_lo = if y_start < 128 - l_r_max { &y_sl[y_start..128 - l_r_max] } else { &[] };
            let base_sh_lo = (256 - 2 * m_t) as isize;
            b.begin();
            if slim {
                // Replace the highest dirty guards by already erased
                // digits. Center only the remaining unknown low bits.
                // The inverse sum returns the guard wires to R.
                let count = slots.len().min(3);
                for (&slot, &q) in slots.iter().zip(&buf[g_bits-count..g_bits]) {
                    b.swap(slot, q);
                }
                add_const_u64(b,&buf,1<<(g_bits-count-1),None,true,d_work);
            }
            for lt in start..=l_t_max {
                let sh_y = (256 + lt) as isize + sh_extra - (prec + g_bits) as isize;
                if sh_y >= 256 { continue; }
                let sh_loc_lo = sh_y - base_sh_lo;
                if let Some(at) = and_tmp_opt {
                    eq_const_mcx(b, l_t, lt-start, ctl, &base, d_work);
                    if !y_lo.is_empty() && sh_loc_lo < (m_t + y_lo.len()) as isize {
                        c_top_prod_round_acc(b, ctl, &buf, t_hi, y_lo, sh_loc_lo, at, c0_opt.unwrap(), h, work_pool, d_work);
                    }
                    for m in 1+leading(prec, lt)..=l_r_max {
                        let sh_bit = sh_y - (256 - m - m_t) as isize;
                        if sh_bit > m_t as isize { continue; }
                        let ym = y_sl[128 - m];
                        b.and_c(ctl, ym, at);
                        let mut ctrls: Vec<QubitId> = Vec::with_capacity(m + 2);
                        ctrls.push(ctl);
                        ctrls.push(ym);
                        for j in (128 - m)..128 { b.x(q_sl[j]); ctrls.push(q_sl[j]); }
                        mcx_dirty(b, &ctrls, at, d_work);
                        for j in (128 - m)..128 { b.x(q_sl[j]); }
                        add_single_bit_t(b, at, sh_bit, false);
                        for j in (128 - m)..128 { b.x(q_sl[j]); }
                        mcx_dirty(b, &ctrls, at, d_work);
                        for j in (128 - m)..128 { b.x(q_sl[j]); }
                        b.and_u(ctl, ym, at);
                    }
                    eq_const_mcx(b, l_t, lt-start, ctl, &base, d_work);
                } else {
                    if !y_lo.is_empty() && sh_loc_lo < (m_t + y_lo.len()) as isize {
                        c_top_prod_round_acc_dyn_msb(
                            b, &buf, t_hi_lo, y_lo, borrow_r127, false, sh_loc_lo, ctl, ctl_dirty,
                            |b, bk, dst| {
                                let mut c = base.clone();
                                c.push(bk);
                                eq_const_mcx(b, l_t, lt-start, dst, &c, d_work);
                            },
                            |_, _| {},
                            c0_opt, h, work_pool, d_work,
                        );
                    }
                    for m in 1..=l_r_max {
                        let sh_bit = sh_y - (256 - m - m_t) as isize;
                        if sh_bit > m_t as isize { continue; }
                        let ym = y_sl[128 - m];
                        let toggle_ctl = |b: &mut B| {
                            let mut c0v = base.clone();
                            c0v.push(ym);
                            eq_const_mcx(b, l_t, lt-start, ctl, &c0v, d_work);
                            let mut ctrls = c0v;
                            for j in (128 - m)..128 { b.x(q_sl[j]); ctrls.push(q_sl[j]); }
                            eq_const_mcx(b, l_t, lt-start, ctl, &ctrls, d_work);
                            for j in (128 - m)..128 { b.x(q_sl[j]); }
                        };
                        if ctl_dirty {
                            let off = if sh_bit <= 0 { (-sh_bit) as usize } else { 0usize };
                            if off < buf.len() {
                                let sub = &buf[off..];
                                for &q in sub { b.cx(ctl, q); }
                                add_single_bit_t(b, ctl, sh_bit, true);
                                toggle_ctl(b);
                                add_single_bit_t(b, ctl, sh_bit, false);
                                toggle_ctl(b);
                                for &q in sub { b.cx(ctl, q); }
                            }
                        } else {
                            toggle_ctl(b);
                            add_single_bit_t(b, ctl, sh_bit, false);
                            toggle_ctl(b);
                        }
                    }
                }
            }
            b.end()
        };

        let build_sy = |b: &mut B, prec, shift, z| build_sy_with_slots(b, &[], prec, shift, z);

        // Predicate A(u): u < L_r_eff <=> L_r >= u + 1 && L_t < n_tuck - u
        let xor_pred_a = |b: &mut B, u: usize, extra: &[QubitId], dst: QubitId| {
            if u >= r_limit { return; }
            let t_lim = n_tuck - u;
            let mut ctrls: Vec<QubitId> = Vec::with_capacity(extra.len() + u + 1);
            ctrls.extend_from_slice(extra);
            for j in (127 - u)..128 { b.x(q_sl[j]); ctrls.push(q_sl[j]); }
            mcx_dirty(b, &ctrls, dst, d_work);
            if t_lim <= l_t_max { ge_const_cubes_mcx(b, l_t, t_lim.saturating_sub(start), dst, &ctrls, d_work); }
            for j in (127 - u)..128 { b.x(q_sl[j]); }
        };

        // Predicate B(u): u == L_r_eff
        let xor_pred_b = |b: &mut B, u: usize, extra: &[QubitId], dst: QubitId| {
            if u > r_limit { return; }
            {
                let mut ctrls: Vec<QubitId> = Vec::with_capacity(extra.len() + u + 1);
                ctrls.extend_from_slice(extra);
                ctrls.push(q_sl[127 - u]);
                for j in (128 - u)..128 { b.x(q_sl[j]); ctrls.push(q_sl[j]); }
                mcx_dirty(b, &ctrls, dst, d_work);
                let t_excl = n_tuck - u + 1;
                if t_excl <= l_t_max { ge_const_cubes_mcx(b, l_t, t_excl.saturating_sub(start), dst, &ctrls, d_work); }
                for j in (128 - u)..128 { b.x(q_sl[j]); }
            }
            let t_eq = n_tuck - u;
            if t_eq >= start && t_eq <= l_t_max {
                let mut ctrls: Vec<QubitId> = Vec::with_capacity(extra.len() + u + 1);
                ctrls.extend_from_slice(extra);
                for j in (127 - u)..128 { b.x(q_sl[j]); ctrls.push(q_sl[j]); }
                eq_const_mcx(b, l_t, t_eq-start, dst, &ctrls, d_work);
                for j in (127 - u)..128 { b.x(q_sl[j]); }
            }
        };

        // Predicate GE_eff(u): u <= L_r_eff
        let xor_pred_ge_eff = |b: &mut B, u: usize, extra: &[QubitId], dst: QubitId| {
            if u > r_limit { return; }
            let mut ctrls: Vec<QubitId> = Vec::with_capacity(extra.len() + u);
            ctrls.extend_from_slice(extra);
            for j in (128 - u)..128 { b.x(q_sl[j]); ctrls.push(q_sl[j]); }
            mcx_dirty(b, &ctrls, dst, d_work);
            let t_excl = n_tuck - u + 1;
            if t_excl <= l_t_max { ge_const_cubes_mcx(b, l_t, t_excl.saturating_sub(start), dst, &ctrls, d_work); }
            for j in (128 - u)..128 { b.x(q_sl[j]); }
        };

        let load_qbit_u_ext = |b: &mut B, u: isize, dst: QubitId, base: &[QubitId]| {
            if u < 0 {
                let v = (-u) as usize;
                if v <= l_t_max {
                    let mut c = Vec::with_capacity(base.len() + 1);
                    c.extend_from_slice(base);
                    c.push(r_sl[v - 1]);
                    ge_const_cubes_mcx(b, l_t, v.saturating_sub(start), dst, &c, d_work);
                }
            } else {
                let uu = u as usize;
                if uu < r_limit {
                    let mut c = Vec::with_capacity(base.len() + 1);
                    c.extend_from_slice(base);
                    c.push(y_sl[127 - uu]);
                    xor_pred_a(b, uu, &c, dst);
                }
                if uu <= r_limit {
                    let mut c = Vec::with_capacity(base.len() + 1);
                    c.extend_from_slice(base);
                    c.push(q_msb[0]);
                    xor_pred_b(b, uu, &c, dst);
                }
                if uu >= 1 && uu - 1 <= r_limit {
                    let mut c = Vec::with_capacity(base.len() + 1);
                    c.extend_from_slice(base);
                    c.push(q_msb[1]);
                    xor_pred_b(b, uu - 1, &c, dst);
                }
            }
        };

        let flip_qbit_u = |b: &mut B, u_cur: isize, flags: &[QubitId]| {
            if u_cur < 0 {
                let v_cur = (-u_cur) as usize;
                ge_const_cubes_mcx(b, l_t, v_cur.saturating_sub(start), r_sl[v_cur - 1], flags, d_work);
            } else {
                let uu = u_cur as usize;
                if uu < r_limit { xor_pred_a(b, uu, flags, y_sl[127 - uu]); }
                if uu <= r_limit { xor_pred_b(b, uu, flags, q_msb[0]); }
            }
        };

        let build_qu = |b: &mut B, u: isize, prec: usize, z_opt: Option<QubitId>| -> Vec<super::builder::G> {
            let (ctl, ctl_dirty) = ctl_for(z_opt);
            let mut base = vec![b_sw];
            if let Some(z) = z_opt { base.push(z); }
            let r_shift = if u >= 1 { (u - 1) as usize } else { 0usize };
            let r_hi = &q_sl[128 - r_shift - m_t..128 - r_shift.max(leading(prec, l_t_max))];
            let base_sh = (256 - 2 * m_t - r_shift) as isize;
            let sh_loc = (256 - (prec + g_bits) as isize - u) - base_sh;
            b.begin();
            if sh_loc < (2 * m_t) as isize {
                if let Some(at) = and_tmp_opt {
                    load_qbit_u_ext(b, u, ctl, &base);
                    c_top_prod_round_acc(b, ctl, &buf, r_hi, t_hi, sh_loc, at, c0_opt.unwrap(), h, work_pool, d_work);
                    load_qbit_u_ext(b, u, ctl, &base);
                } else {
                    c_top_prod_round_acc_dyn_msb(
                        b, &buf, r_hi, t_hi_lo, false, borrow_r127, sh_loc, ctl, ctl_dirty,
                        |b, bk, dst| {
                            let mut c = base.clone();
                            c.push(bk);
                            load_qbit_u_ext(b, u, dst, &c);
                        },
                        |b, dst| {
                            load_qbit_u_ext(b, u, dst, &base);
                        },
                        c0_opt, h, work_pool, d_work,
                    );
                }
            }
            b.end()
        };

        let build_trial_u = |b: &mut B, u_cur: isize, prec: usize, z_opt: Option<QubitId>| -> Vec<super::builder::G> {
            let (ctl, ctl_dirty) = ctl_for(z_opt);
            let mut base = vec![b_sw];
            if let Some(z) = z_opt { base.push(z); }
            b.begin();
            if slim {
                // The predicate selecting each destination is also applied
                // at the flip. Trial products need no gate on the other arms.
                let off = u_cur.max(0) as usize;
                // On every enabled fine lane clz(R) >= u + gain.
                // The trial is uncomputed before leaving that lane.
                let zeros = if fine { (u_cur + (prec-w) as isize).max(0) as usize } else { 0 };
                let den = &q_sl[128-off-m_t..128-off.max(zeros)];
                let shift = 2*m_t + (-u_cur).max(0) as usize - prec - g_bits;
                top_prod_acc_signed_general(b, &buf, den, t_hi, shift, false, c0_opt.unwrap(), h, if tight { &[] } else { pool }, dirty);
                return b.end();
            }
            if u_cur < 0 {
                let v_cur = (-u_cur) as usize;
                let r_hi = &q_sl[128 - m_t..128];
                let base_sh = (256 - 2 * m_t) as isize;
                let sh_loc = (256 - (prec + g_bits) as isize + v_cur as isize) - base_sh;
                if sh_loc < (2 * m_t) as isize {
                    if let Some(at) = and_tmp_opt {
                        ge_const_cubes_mcx(b, l_t, v_cur.saturating_sub(start), ctl, &base, d_work);
                        c_top_prod_round_acc(b, ctl, &buf, r_hi, t_hi, sh_loc, at, c0_opt.unwrap(), h, work_pool, d_work);
                        ge_const_cubes_mcx(b, l_t, v_cur.saturating_sub(start), ctl, &base, d_work);
                    } else {
                        c_top_prod_round_acc_dyn_msb(
                            b, &buf, r_hi, t_hi_lo, false, borrow_r127, sh_loc, ctl, ctl_dirty,
                            |b, bk, dst| {
                                let mut c = base.clone();
                                c.push(bk);
                                ge_const_cubes_mcx(b, l_t, v_cur.saturating_sub(start), dst, &c, d_work);
                            },
                            |b, dst| {
                                ge_const_cubes_mcx(b, l_t, v_cur.saturating_sub(start), dst, &base, d_work);
                            },
                            c0_opt, h, work_pool, d_work,
                        );
                    }
                }
            } else {
                let uu = u_cur as usize;
                let r_hi = &q_sl[128 - uu - m_t..128 - uu];
                let base_sh = (256 - 2 * m_t - uu) as isize;
                let sh_loc = (256 - (prec + g_bits) as isize - u_cur) - base_sh;
                if sh_loc < (2 * m_t) as isize {
                    if let Some(at) = and_tmp_opt {
                        xor_pred_ge_eff(b, uu, &base, ctl);
                        c_top_prod_round_acc(b, ctl, &buf, r_hi, t_hi, sh_loc, at, c0_opt.unwrap(), h, work_pool, d_work);
                        xor_pred_ge_eff(b, uu, &base, ctl);
                    } else {
                        c_top_prod_round_acc_dyn_msb(
                            b, &buf, r_hi, t_hi_lo, false, borrow_r127, sh_loc, ctl, ctl_dirty,
                            |b, bk, dst| {
                                let mut c = base.clone();
                                c.push(bk);
                                xor_pred_ge_eff(b, uu, &c, dst);
                            },
                            |b, dst| {
                                xor_pred_ge_eff(b, uu, &base, dst);
                            },
                            c0_opt, h, work_pool, d_work,
                        );
                    }
                }
            }
            b.end()
        };

        // Known-MSB borrow: after left-rotating r_sl by clz(t_j), r_sl[127] == 1 whenever b_sw == 1!
        if borrow_r127 {
            b.cx(b_sw, r_sl[127]);
        }

        // Low digit trials are unusually close to the threshold when
        // T or R is small. With u=k-clz(T), the trial differs from 1 by
        // less than 2^u R. If R has at least u+j leading zeros, use the
        // same accumulator modulo 2^(1-j) at j extra fractional bits.
        // Such digits form a prefix in increasing k. Peel that prefix
        // first, then finish in the ordinary scale. Each pass reads only
        // HIGHER digits, so the other pass needs no copy of erased bits.
        let boost = (prec_fine - w) as isize;
        let extra = boost.min(if w < 17 { 1 } else if w >= 20 { 8 } else { 5 });
        let fine_flag = |b: &mut B, u: isize, extra: isize, dst: QubitId| {
            let count = (u + extra).max(0) as usize;
            let top = &q_sl[128-count..];
            for &q in top { b.x(q); }
            mcx_dirty(b, top, dst, d_work);
            for &q in top { b.x(q); }
        };
        let bands = if fine {
            let mut levels = Vec::new();
            let mut gain = boost;
            let mut end = None;
            loop {
                levels.push((gain,end));
                if gain == extra { break; }
                end = Some(gain);
                let step = if !grouped && w < 17 { w as isize - 9 }
                    else if w < 17 { if gain > 10 { (w as isize - 7).clamp(2,5) } else { (w as isize - 11).max(2) } }
                    else { (w as isize-9).clamp(2,8) };
                gain = (gain - step).max(extra);
            }
            levels
        } else { vec![] };
        for (gain, upper) in bands {
            let prec = w + gain as usize;
            let flag = tmp_rot_opt.unwrap();
            // r_sl[v-1] stores the digit at u=-v when v <= lt.
            // If v >= upper, its gain is at least upper even for
            // clz(R)=0, so an earlier band has already cleared it.
            let first = (upper.unwrap_or(64) as usize - 1).min(start);
            let sy = build_sy_with_slots(b, &r_sl[first..start], prec, 0, None);
            b.play(&sy, false);
            let mut rows = vec![];
            // When u + upper <= 0 both flags are identically true.
            // The surviving trials read only higher quotient digits.
            let low = (-(l_t_max as isize)).max(1-upper.unwrap_or(64));
            for u in low..=r_limit as isize {
                let row = build_qu(b, u+1, prec, None);
                b.play(&row, false);
                rows.push((u,row));
            }
            for (u,row) in rows {
                // A q0_bits-wide crossing has lt+lr <= q0_bits:
                // p = R*T*(digit + Y/R + Tprev/T), both ratios < 1.
                // Keep every higher product row for lower trials.
                if u + gain + start as isize > q0_bits as isize {
                    b.play(&row, true);
                    continue;
                }
                let trial = build_trial_u(b, u, prec, None);
                b.play(&trial, false);
                fine_flag(b, u, gain, flag);
                if let Some(top) = upper { fine_flag(b, u, top, flag); }
                flip_qbit_u(b, u, &[b_sw, flag, acc[w]]);
                fine_flag(b, u, gain, flag);
                if let Some(top) = upper { fine_flag(b, u, top, flag); }
                b.play(&trial, true);
                b.play(&row, true);
            }
            b.play(&sy, true);
        }

        // 1. Accumulate coarse S_y ONCE into buf!
        let used = if fine { (extra as usize - 1).min(start) } else { start };
        let sy_rec = build_sy_with_slots(b, &r_sl[used..start], w, 0, None);
        b.play(&sy_rec, false);

        // 2. Accumulate coarse q_sw[L_t + u] * (r_j * T) ONCE for u = u_min + 1 ..= u_max + 1!
        let u_min = if fine { 1-extra } else { -(l_t_max as isize) };
        let u_max = r_limit as isize;
        let q_u_start = u_min + 1;
        let q_u_end = u_max + 1;
        let mut q_recs: Vec<Vec<super::builder::G>> = Vec::with_capacity((q_u_end - q_u_start + 1) as usize);
        for u in q_u_start..=q_u_end {
            let rec = build_qu(b, u, w, None);
            b.play(&rec, false);
            q_recs.push(rec);
        }

        let zoom_recs = if use_4pass {
            None
        } else {
            zoom.map(|z| {
                let sy_c = build_sy(b, w, 0, Some(z));
                let sy_f = build_sy(b, prec_fine, 0, Some(z));
                let q_c: Vec<_> = (q_u_start..=q_u_end).map(|u| build_qu(b, u, w, Some(z))).collect();
                let q_f: Vec<_> = (q_u_start..=q_u_end).map(|u| build_qu(b, u, prec_fine, Some(z))).collect();
                (z, sy_c, sy_f, q_c, q_f)
            })
        };
        let zoom4_recs = if use_4pass {
            let z1 = zoom.unwrap();
            let z2 = z2_opt.unwrap();
            let sy_c1 = build_sy(b, p1_4, 0, Some(z1));
            let sy_c2 = build_sy(b, p1_4, 0, Some(z2));
            let sy_p2 = build_sy(b, p2_4, 0, Some(z1));
            let sy_p3 = build_sy(b, p3_4, 0, Some(z2));
            let sy_p4 = build_sy(b, p4_4, 0, Some(z1));
            let q_c1: Vec<_> = (q_u_start..=q_u_end).map(|u| build_qu(b, u, p1_4, Some(z1))).collect();
            let q_c2: Vec<_> = (q_u_start..=q_u_end).map(|u| build_qu(b, u, p1_4, Some(z2))).collect();
            let q_p2: Vec<_> = (q_u_start..=q_u_end).map(|u| build_qu(b, u, p2_4, Some(z1))).collect();
            let q_p3: Vec<_> = (q_u_start..=q_u_end).map(|u| build_qu(b, u, p3_4, Some(z2))).collect();
            let q_p4: Vec<_> = (q_u_start..=q_u_end).map(|u| build_qu(b, u, p4_4, Some(z1))).collect();
            Some((z1, z2, sy_c1, sy_c2, sy_p2, sy_p3, sy_p4, q_c1, q_c2, q_p2, q_p3, q_p4))
        } else {
            None
        };

        // 3. Erase u_cur from u_min up to u_max (O(1) peel-off + optional 2/4-Pass Zoom-In!)
        for (step_idx, u_cur) in (u_min..=u_max).enumerate() {
            let trial_rec = build_trial_u(b, u_cur, w, None);
            b.play(&trial_rec, false);

            if let Some((z1, z2, ref sy_c1, ref sy_c2, ref sy_p2, ref sy_p3, ref sy_p4, ref q_c1, ref q_c2, ref q_p2, ref q_p3, ref q_p4)) = zoom4_recs {
                let toggle_z1 = |b: &mut B| {
                    let mut z_all = vec![b_sw];
                    z_all.extend_from_slice(acc);
                    b.x(acc[w]);
                    mcx_dirty(b, &z_all, z1, d_work);
                    b.x(acc[w]);
                    for &q in &acc[..w] { b.x(q); }
                    mcx_dirty(b, &z_all, z1, d_work);
                    for &q in &acc[..w] { b.x(q); }
                };
                let toggle_child = |b: &mut B, parent: QubitId, child: QubitId| {
                    let mut c = vec![b_sw, parent];
                    c.extend_from_slice(acc);
                    mcx_dirty(b, &c, child, d_work);
                    for &q in acc { b.x(q); }
                    mcx_dirty(b, &c, child, d_work);
                    for &q in acc { b.x(q); }
                };
                let tr_c1 = build_trial_u(b, u_cur, p1_4, Some(z1));
                let tr_c2 = build_trial_u(b, u_cur, p1_4, Some(z2));
                let tr_p2 = build_trial_u(b, u_cur, p2_4, Some(z1));
                let tr_p3 = build_trial_u(b, u_cur, p3_4, Some(z2));
                let tr_p4 = build_trial_u(b, u_cur, p4_4, Some(z1));

                // Pass 1 (prec = 3): set z1, flip outside z1
                toggle_z1(b);
                b.x(acc[w]); b.x(z1);
                flip_qbit_u(b, u_cur, &[b_sw, acc[w], z1]);
                b.x(z1); b.x(acc[w]);

                // Uncompute coarse(3) on z1 -> buf == 0 when z1 == 1
                b.play(&tr_c1, true);
                for k in (step_idx..q_c1.len()).rev() { b.play(&q_c1[k], true); }
                b.play(sy_c1, true);

                // Pass 2 (prec = 5): compute z2 = z1 & in_zone2, flip on z1 & !z2
                b.play(sy_p2, false);
                for k in step_idx..q_p2.len() { b.play(&q_p2[k], false); }
                b.play(&tr_p2, false);
                toggle_child(b, z1, z2);
                b.x(z2);
                flip_qbit_u(b, u_cur, &[b_sw, z1, acc[w], z2]);
                b.x(z2);
                b.play(&tr_p2, true);
                for k in (step_idx..q_p2.len()).rev() { b.play(&q_p2[k], true); }
                b.play(sy_p2, true);

                // Restore coarse(3) on z1 -> uncompute z1 -> z1 is free |0> pebble for z3!
                b.play(sy_c1, false);
                for k in step_idx..q_c1.len() { b.play(&q_c1[k], false); }
                b.play(&tr_c1, false);
                toggle_z1(b);

                // Uncompute coarse(3) on z2 -> buf == 0 when z2 == 1
                b.play(&tr_c2, true);
                for k in (step_idx..q_c2.len()).rev() { b.play(&q_c2[k], true); }
                b.play(sy_c2, true);

                // Pass 3 (prec = 7): compute z3 into z1 = z2 & in_zone3, flip on z2 & !z3
                b.play(sy_p3, false);
                for k in step_idx..q_p3.len() { b.play(&q_p3[k], false); }
                b.play(&tr_p3, false);
                toggle_child(b, z2, z1);
                b.x(z1);
                flip_qbit_u(b, u_cur, &[b_sw, z2, acc[w], z1]);
                b.x(z1);
                b.play(&tr_p3, true);
                for k in (step_idx..q_p3.len()).rev() { b.play(&q_p3[k], true); }
                b.play(sy_p3, true);

                // Pass 4 (prec = 9, final): flip on z3 (in z1) & acc[w]
                b.play(sy_p4, false);
                for k in step_idx..q_p4.len() { b.play(&q_p4[k], false); }
                b.play(&tr_p4, false);
                flip_qbit_u(b, u_cur, &[b_sw, z1, acc[w]]);
                b.play(&tr_p4, true);
                for k in (step_idx..q_p4.len()).rev() { b.play(&q_p4[k], true); }
                b.play(sy_p4, true);

                // Uncompute z3 (in z1)
                b.play(sy_p3, false);
                for k in step_idx..q_p3.len() { b.play(&q_p3[k], false); }
                b.play(&tr_p3, false);
                toggle_child(b, z2, z1);
                b.play(&tr_p3, true);
                for k in (step_idx..q_p3.len()).rev() { b.play(&q_p3[k], true); }
                b.play(sy_p3, true);

                // Restore coarse(3) on z2 -> recompute z1 -> uncompute coarse(3) on z1 -> uncompute z2 -> restore coarse(3) -> uncompute z1!
                b.play(sy_c2, false);
                for k in step_idx..q_c2.len() { b.play(&q_c2[k], false); }
                b.play(&tr_c2, false);
                toggle_z1(b);
                b.play(&tr_c1, true);
                for k in (step_idx..q_c1.len()).rev() { b.play(&q_c1[k], true); }
                b.play(sy_c1, true);
                b.play(sy_p2, false);
                for k in step_idx..q_p2.len() { b.play(&q_p2[k], false); }
                b.play(&tr_p2, false);
                toggle_child(b, z1, z2);
                b.play(&tr_p2, true);
                for k in (step_idx..q_p2.len()).rev() { b.play(&q_p2[k], true); }
                b.play(sy_p2, true);
                b.play(sy_c1, false);
                for k in step_idx..q_c1.len() { b.play(&q_c1[k], false); }
                b.play(&tr_c1, false);
                toggle_z1(b);
            } else if let Some((z, ref sy_c, ref sy_f, ref q_c, ref q_f)) = zoom_recs {
                let mut z_all1 = vec![b_sw];
                z_all1.extend_from_slice(acc);
                b.x(acc[w]);
                mcx_dirty(b, &z_all1, z, d_work);
                b.x(z);
                flip_qbit_u(b, u_cur, &[b_sw, acc[w], z]);
                b.x(z);
                b.x(acc[w]);
                for &q in &acc[..w] { b.x(q); }
                mcx_dirty(b, &z_all1, z, d_work);
                for &q in &acc[..w] { b.x(q); }

                let trial_c = build_trial_u(b, u_cur, w, Some(z));
                let trial_f = build_trial_u(b, u_cur, prec_fine, Some(z));
                b.play(&trial_c, true);
                for k in (step_idx..q_c.len()).rev() { b.play(&q_c[k], true); }
                b.play(sy_c, true);

                b.play(sy_f, false);
                for k in step_idx..q_f.len() { b.play(&q_f[k], false); }
                b.play(&trial_f, false);
                flip_qbit_u(b, u_cur, &[b_sw, z, acc[w]]);
                b.play(&trial_f, true);
                for k in (step_idx..q_f.len()).rev() { b.play(&q_f[k], true); }
                b.play(sy_f, true);

                b.play(sy_c, false);
                for k in step_idx..q_c.len() { b.play(&q_c[k], false); }
                b.play(&trial_c, false);

                for &q in &acc[..w] { b.x(q); }
                mcx_dirty(b, &z_all1, z, d_work);
                for &q in &acc[..w] { b.x(q); }
                b.x(acc[w]);
                mcx_dirty(b, &z_all1, z, d_work);
                b.x(acc[w]);
            } else {
                b.x(acc[w]);
                if fine {
                    let flag = tmp_rot_opt.unwrap();
                    fine_flag(b, u_cur, extra, flag);
                    b.x(flag);
                    flip_qbit_u(b, u_cur, &[b_sw, flag, acc[w]]);
                    b.x(flag);
                    fine_flag(b, u_cur, extra, flag);
                } else {
                    flip_qbit_u(b, u_cur, &[b_sw, acc[w]]);
                }
                b.x(acc[w]);
            }

            b.play(&trial_rec, true);
            b.play(&q_recs[step_idx], true);
        }

        // Uncompute coarse S_y -> buf returns to |0> (and dirty[..g_bits] restored)!
        b.play(&sy_rec, true);

        // 4. Dedicated `/2` anti-wrap final step for `q_msb[1]`!
        let build_msb_trial = |b: &mut B, prec: usize, sh_extra: isize, z_opt: Option<QubitId>| -> Vec<super::builder::G> {
            let (ctl, ctl_dirty) = ctl_for(z_opt);
            let mut base = vec![b_sw];
            if let Some(z) = z_opt { base.push(z); }
            b.begin();
            for u in 0..=r_limit {
                let r_hi = &q_sl[128 - u - m_t..128 - u];
                let base_sh = (256 - 2 * m_t - u) as isize;
                let sh_loc = (256 + sh_extra - (prec + g_bits) as isize - (u as isize + 1)) - base_sh;
                if sh_loc < (2 * m_t) as isize {
                    if let Some(at) = and_tmp_opt {
                        xor_pred_b(b, u, &base, ctl);
                        c_top_prod_round_acc(b, ctl, &buf, r_hi, t_hi, sh_loc, at, c0_opt.unwrap(), h, work_pool, d_work);
                        xor_pred_b(b, u, &base, ctl);
                    } else {
                        c_top_prod_round_acc_dyn_msb(
                            b, &buf, r_hi, t_hi_lo, false, borrow_r127, sh_loc, ctl, ctl_dirty,
                            |b, bk, dst| {
                                let mut c = base.clone();
                                c.push(bk);
                                xor_pred_b(b, u, &c, dst);
                            },
                            |b, dst| {
                                xor_pred_b(b, u, &base, dst);
                            },
                            c0_opt, h, work_pool, d_work,
                        );
                    }
                }
            }
            b.end()
        };

        // On long T shifts use a three-bit clean prefix for the half
        // trial. Keep the original rounding on short shifts.
        let cleared = if slim && start >= 2 { [&q_msb[..1], &r_sl[..start]].concat() } else { Vec::new() };
        let sy_half = build_sy_with_slots(b, &cleared, w, 1, None);
        let msb_half = build_msb_trial(b, w, 1, None);
        b.play(&sy_half, false);
        b.play(&msb_half, false);
        if use_4pass {
            // 4-Pass Pebbled Zoom-In for q_msb[1] (/2 anti-wrap -> prec 3 -> 5 -> 7 -> 9 bits!)
            let z1 = zoom.unwrap();
            let z2 = z2_opt.unwrap();
            let toggle_z1_m = |b: &mut B| {
                let mut z_all = vec![b_sw];
                z_all.extend_from_slice(acc);
                b.x(acc[w]); b.x(acc[w - 1]);
                mcx_dirty(b, &z_all, z1, d_work);
                b.x(acc[w - 1]);
                for &q in &acc[..w - 1] { b.x(q); }
                mcx_dirty(b, &z_all, z1, d_work);
                for &q in &acc[..w - 1] { b.x(q); }
                b.x(acc[w]);
            };
            let toggle_child_m = |b: &mut B, parent: QubitId, child: QubitId| {
                let mut c = vec![b_sw, parent];
                c.extend_from_slice(acc);
                mcx_dirty(b, &c, child, d_work);
                for &q in acc { b.x(q); }
                mcx_dirty(b, &c, child, d_work);
                for &q in acc { b.x(q); }
            };
            let sy_hc1 = build_sy(b, p1_4, 1, Some(z1));
            let msb_hc1 = build_msb_trial(b, p1_4, 1, Some(z1));
            let sy_hc2 = build_sy(b, p1_4, 1, Some(z2));
            let msb_hc2 = build_msb_trial(b, p1_4, 1, Some(z2));
            let sy_m2 = build_sy(b, pm2_4, 0, Some(z1));
            let msb_m2 = build_msb_trial(b, pm2_4, 0, Some(z1));
            let sy_m3 = build_sy(b, pm3_4, 0, Some(z2));
            let msb_m3 = build_msb_trial(b, pm3_4, 0, Some(z2));
            let sy_m4 = build_sy(b, pm4_4, 0, Some(z1));
            let msb_m4 = build_msb_trial(b, pm4_4, 0, Some(z1));

            toggle_z1_m(b);
            b.x(acc[w]); b.x(acc[w - 1]); b.x(z1);
            mcx_dirty(b, &[b_sw, acc[w], acc[w - 1], z1], q_msb[1], d_work);
            b.x(z1); b.x(acc[w - 1]); b.x(acc[w]);

            b.play(&msb_hc1, true); b.play(&sy_hc1, true);
            b.play(&sy_m2, false); b.play(&msb_m2, false);
            toggle_child_m(b, z1, z2);
            b.x(z2);
            mcx_dirty(b, &[b_sw, z1, acc[w], z2], q_msb[1], d_work);
            b.x(z2);
            b.play(&msb_m2, true); b.play(&sy_m2, true);

            b.play(&sy_hc1, false); b.play(&msb_hc1, false);
            toggle_z1_m(b);
            b.play(&msb_hc2, true); b.play(&sy_hc2, true);

            b.play(&sy_m3, false); b.play(&msb_m3, false);
            toggle_child_m(b, z2, z1);
            b.x(z1);
            mcx_dirty(b, &[b_sw, z2, acc[w], z1], q_msb[1], d_work);
            b.x(z1);
            b.play(&msb_m3, true); b.play(&sy_m3, true);

            b.play(&sy_m4, false); b.play(&msb_m4, false);
            mcx_dirty(b, &[b_sw, z1, acc[w]], q_msb[1], d_work);
            b.play(&msb_m4, true); b.play(&sy_m4, true);

            b.play(&sy_m3, false); b.play(&msb_m3, false);
            toggle_child_m(b, z2, z1);
            b.play(&msb_m3, true); b.play(&sy_m3, true);

            b.play(&sy_hc2, false); b.play(&msb_hc2, false);
            toggle_z1_m(b);
            b.play(&msb_hc1, true); b.play(&sy_hc1, true);
            b.play(&sy_m2, false); b.play(&msb_m2, false);
            toggle_child_m(b, z1, z2);
            b.play(&msb_m2, true); b.play(&sy_m2, true);
            b.play(&sy_hc1, false); b.play(&msb_hc1, false);
            toggle_z1_m(b);
        } else if let Some(z) = zoom {
            let mut z_all = vec![b_sw];
            z_all.extend_from_slice(acc);
            // Zone around 2^{w-1}: {2^{w-1} - 1, 2^{w-1}}
            b.x(acc[w]);
            b.x(acc[w - 1]);
            mcx_dirty(b, &z_all, z, d_work);
            b.x(z);
            mcx_dirty(b, &[b_sw, acc[w], acc[w - 1], z], q_msb[1], d_work);
            b.x(z);
            b.x(acc[w - 1]);
            for &q in &acc[..w - 1] { b.x(q); }
            mcx_dirty(b, &z_all, z, d_work);
            for &q in &acc[..w - 1] { b.x(q); }
            b.x(acc[w]);

            let sy_hc = build_sy(b, w, 1, Some(z));
            let msb_hc = build_msb_trial(b, w, 1, Some(z));
            let sy_mf = build_sy(b, prec_fine_m, 0, Some(z));
            let msb_mf = build_msb_trial(b, prec_fine_m, 0, Some(z));
            b.play(&msb_hc, true);
            b.play(&sy_hc, true);
            b.play(&sy_mf, false);
            b.play(&msb_mf, false);
            mcx_dirty(b, &[b_sw, z, acc[w]], q_msb[1], d_work);
            b.play(&msb_mf, true);
            b.play(&sy_mf, true);
            b.play(&sy_hc, false);
            b.play(&msb_hc, false);

            b.x(acc[w]);
            for &q in &acc[..w - 1] { b.x(q); }
            mcx_dirty(b, &z_all, z, d_work);
            for &q in &acc[..w - 1] { b.x(q); }
            b.x(acc[w - 1]);
            mcx_dirty(b, &z_all, z, d_work);
            b.x(acc[w - 1]);
            b.x(acc[w]);
        } else {
            b.x(acc[w]);
            b.x(acc[w - 1]);
            mcx_dirty(b, &[b_sw, acc[w], acc[w - 1]], q_msb[1], d_work);
            b.x(acc[w - 1]);
            b.x(acc[w]);
        }
        b.play(&msb_half, true);
        b.play(&sy_half, true);

        if borrow_r127 {
            b.cx(b_sw, r_sl[127]);
        }

        if grouped {
            if lend { b.x(r_sl[127]); }
            b.x(outer);
            for (j,&q) in prefix.iter().enumerate() {
                if group >> j & 1 != 0 { b.x(q); }
            }
            for (j, &q) in extra_bits.iter().enumerate() {
                if pattern >> j & 1 != 0 { b.x(q); }
            }
            select(b);
        }
        pattern += 1;
        if pattern == 1 << extra_width {
            pattern = 0;
            next += 1 << low;
        }
    }
    b.free_n(&raw_acc);

    // 5. Un-rotate ONLY `r_sl` and uncompute `l_t`!
    let tmp_rot_un = tmp_rot_opt.unwrap_or_else(|| b.alloc());
    barrel_rot_gated(b, r_sl, l_t, true, Some(b_sw), tmp_rot_un);
    if tmp_rot_opt.is_none() { b.free(tmp_rot_un); }
    b.play(clz_rec, true);
}

/// Wave 7 Zero-Tuck Incremental Midpoint Quotient Eraser (`cap < 670`):
///   - ZERO `clz_probe`, ZERO `barrel_rot`, ZERO `l_t`, ZERO `l_r`, ZERO `tuck`/`untuck`, ZERO `h`!
///   - Erases `y_pad[0..q0_bits]` from LSB (`k = 0`) up to MSB (`k = q0_bits - 1`), freeing each
///     `y_pad[k]` immediately (`+1 Q` per bit!) so higher bits enjoy progressively wider scratch!
///   - Uses ungated `S(k)` + `g_bits = 10` dirty guard + automatic 1/2/3-Pass Zoom-In reusing
///     idle `z_next` / `acc.last()` as `ctl` (`~100x` faster than tucked Zoom-In: `-19M..38M T`!).
pub fn erase_qsw_untucked(
    b: &mut B,
    r_sl: &[QubitId],  // len 128, holds t_j
    q_sl: &[QubitId],  // len 128, holds r_j
    y_sl: &[QubitId],  // len 128, holds r_{j+1}
    y_pad: &[QubitId], // len q0_bits, holds q_sw (LSB-first); ALL freed on exit!
    b_sw: QubitId,     // 1 iff delta == 0
    budget: usize,
    c0: QubitId,
    dirty: &[QubitId], // len >= 128 (e.g. p_reg)
) {
    use super::mask::mcx_dirty;
    let q0_bits = y_pad.len();
    let g_bits = 13usize;
    let d_guard = &dirty[..g_bits];
    let d_work = &dirty[g_bits..];

    for k in 0..q0_bits {
        let ovf_bits = k + 1;
        let avail = budget.saturating_sub(b.live as usize).max(ovf_bits + 2);
        let scratch = b.alloc_n(avail.min(18 + k));
        let work = &scratch[..];
        let m = work.len();
        let w_base = m - ovf_bits; // qubits available for fractional bits + zoom flags!

        // Compute S(k) = r_{j+1}*t_j + (2^k + sum_{j>k} y_pad[j]*2^j)*r_j*t_j into [d_guard, acc_sub]
        // Toggle-sign ZERO-ctl controlled add:
        //   if y_pad[j]==0: (B - P) + P == B (exact NO-OP!)
        //   if y_pad[j]==1: ~((~B) - P) + P == B + 2*P (within 2 ULPs of g_bits=13 -> <0.0003 ULP of acc[0]!)
        let run_s = |b: &mut B, acc_sub: &[QubitId], prec: usize, inv: bool| {
            let mut buf = Vec::with_capacity(g_bits + acc_sub.len());
            buf.extend_from_slice(d_guard);
            buf.extend_from_slice(acc_sub);
            let sh0 = 256usize - (prec + g_bits);
            b.begin();
            top_prod_acc_signed_general(b, &buf, y_sl, r_sl, sh0, false, c0, c0, &[], d_work);
            top_prod_acc_signed_general(b, &buf, q_sl, r_sl, sh0 - k, false, c0, c0, &[], d_work);
            for j in (k + 1)..q0_bits {
                b.begin();
                top_prod_acc_signed_general(b, &buf, q_sl, r_sl, sh0 - j + 1, false, c0, c0, &[], d_work);
                let term_rec = b.end();
                for &q in &buf { b.cx(y_pad[j], q); }
                b.play(&term_rec, true);
                for &q in &buf { b.cx(y_pad[j], q); }
                b.play(&term_rec, false);
            }
            let rec = b.end();
            b.play(&rec, inv);
        };

        if w_base >= 14 || w_base <= 2 {
            // Single-pass: acc = work (len w + ovf_bits), [S(k) < 2^256] iff work[w..m] all 0!
            let w = w_base;
            run_s(b, work, w, false);
            let hi = &work[w..m];
            let mut ctrls = Vec::with_capacity(ovf_bits + 1);
            ctrls.push(b_sw);
            for &q in hi { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, y_pad[k], d_work);
            for &q in hi { b.x(q); }
            run_s(b, work, w, true);
        } else if w_base >= 9 || w_base <= 4 {
            // 2-Pass Zoom-In: acc = work[..m-1] (len w + ovf_bits), z1 = work[m - 1]
            let z1 = work[m - 1];
            let acc = &work[..m - 1];
            let w = w_base - 1;
            let w_f = acc.len() - 1; // w + k fractional bits + 1 sign bit in Pass 2!
            let prec2 = (w + w_f - 1).max(w + 1).min(20);
            let toggle_z1 = |b: &mut B| {
                // acc == 2^w - 1: acc[0..w] all 1, acc[w..acc.len()] all 0
                for &q in &acc[w..] { b.x(q); }
                mcx_dirty(b, acc, z1, d_work);
                for &q in &acc[w..] { b.x(q); }
                // acc == 2^w: acc[0..w] all 0, acc[w] == 1, acc[w+1..acc.len()] all 0
                for &q in &acc[..w] { b.x(q); }
                for &q in &acc[w + 1..] { b.x(q); }
                mcx_dirty(b, acc, z1, d_work);
                for &q in &acc[w + 1..] { b.x(q); }
                for &q in &acc[..w] { b.x(q); }
            };
            // Pass 1 (coarse w): [S < 2^256] outside zone iff acc[w..] all 0 && z1 == 0
            run_s(b, acc, w, false);
            toggle_z1(b);
            let mut ctrls = Vec::with_capacity(ovf_bits + 2);
            ctrls.push(b_sw);
            b.x(z1);
            ctrls.push(z1);
            for &q in &acc[w..] { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, y_pad[k], d_work);
            for &q in &acc[w..] { b.x(q); }
            b.x(z1);
            run_s(b, acc, w, true);

            // Pass 2 (fine prec2 mod 2^{w_f+1}): when z1 == 1, [S < 2^256] iff acc[w_f] == 1!
            run_s(b, acc, prec2, false);
            mcx_dirty(b, &[b_sw, z1, acc[w_f]], y_pad[k], d_work);
            run_s(b, acc, prec2, true);

            // Uncompute z1
            run_s(b, acc, w, false);
            toggle_z1(b);
            run_s(b, acc, w, true);
        } else {
            // 3-Pass Zoom-In (w_base in 5..=9): acc = work[..m-2] (len w + ovf_bits), z2 = work[m-2], z1 = work[m-1]
            // Pass 1: prec = w; Pass 2: prec2 = w + w_f - 2; Pass 3: prec3 = prec2 + w_f - 2!
            let z1 = work[m - 1];
            let z2 = work[m - 2];
            let acc = &work[..m - 2];
            let w = w_base - 2;
            let w_f = acc.len() - 1; // w + k
            let prec2 = (w + w_f - 1).max(w + 1).min(20);
            let prec3 = (prec2 + w_f - 1).max(prec2 + 1).min(20);
            let toggle_z1 = |b: &mut B| {
                for &q in &acc[w..] { b.x(q); }
                mcx_dirty(b, acc, z1, d_work);
                for &q in &acc[w..] { b.x(q); }
                for &q in &acc[..w] { b.x(q); }
                for &q in &acc[w + 1..] { b.x(q); }
                mcx_dirty(b, acc, z1, d_work);
                for &q in &acc[w + 1..] { b.x(q); }
                for &q in &acc[..w] { b.x(q); }
            };
            let toggle_z2 = |b: &mut B| {
                let mut c = Vec::with_capacity(acc.len() + 1);
                c.push(z1);
                c.extend_from_slice(acc);
                // acc == 2^{w_f+1} - 1 (all 1s)
                mcx_dirty(b, &c, z2, d_work);
                // acc == 0 (all 0s)
                for &q in acc { b.x(q); }
                mcx_dirty(b, &c, z2, d_work);
                for &q in acc { b.x(q); }
            };

            // Pass 1 (coarse w)
            run_s(b, acc, w, false);
            toggle_z1(b);
            let mut ctrls = Vec::with_capacity(ovf_bits + 2);
            ctrls.push(b_sw);
            b.x(z1);
            ctrls.push(z1);
            for &q in &acc[w..] { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, y_pad[k], d_work);
            for &q in &acc[w..] { b.x(q); }
            b.x(z1);
            run_s(b, acc, w, true);

            // Pass 2 (prec2)
            run_s(b, acc, prec2, false);
            toggle_z2(b);
            b.x(z2);
            mcx_dirty(b, &[b_sw, z1, acc[w_f], z2], y_pad[k], d_work);
            b.x(z2);
            run_s(b, acc, prec2, true);

            // Pass 3 (prec3)
            run_s(b, acc, prec3, false);
            mcx_dirty(b, &[b_sw, z2, acc[w_f]], y_pad[k], d_work);
            run_s(b, acc, prec3, true);

            // Uncompute z2, then z1
            run_s(b, acc, prec2, false);
            toggle_z2(b);
            run_s(b, acc, prec2, true);

            run_s(b, acc, w, false);
            toggle_z1(b);
            run_s(b, acc, w, true);
        }

        b.free_n(&scratch);
        b.free(y_pad[k]);
    }
}

/// Zero-clean-ancilla truncated top-slice multiply-accumulate:
///   `out += sum_{k} b_reg[k] * floor(a * 2^k / 2^{s_shift}) (mod 2^{out.len()})`
/// Uses `ttk_add` + dirty-padding subtraction (`out += bk*(src + 2^n*d); out[n..] -= bk*d`)
/// so ZERO clean ancilla qubits (not even `c0`!) are required!
pub fn top_prod_acc_zero_anc(
    b: &mut B,
    out: &[QubitId],
    a: &[QubitId],
    b_reg: &[QubitId],
    s_shift: usize,
    dirty: &[QubitId],
) {
    use super::arith::ttk_add;
    let ol = out.len();
    if ol == 0 || a.is_empty() || b_reg.is_empty() { return; }
    for (k, &bk) in b_reg.iter().enumerate() {
        let (out_sub, src) = if k < s_shift {
            let off = s_shift - k;
            if off >= a.len() { continue; }
            (out, &a[off..])
        } else {
            let sh = k - s_shift;
            if sh >= ol { continue; }
            (&out[sh..], a)
        };
        let target_len = out_sub.len();
        let n = src.len().min(target_len);
        if n == 0 { continue; }
        if target_len == 1 {
            b.ccx(bk, src[0], out_sub[0]);
        } else if n == target_len {
            ttk_add(b, &src[..n], out_sub, Some(bk), None);
        } else {
            let pad = target_len - n;
            let d = &dirty[..pad];
            let mut a_ext = Vec::with_capacity(target_len);
            a_ext.extend_from_slice(&src[..n]);
            a_ext.extend_from_slice(d);
            ttk_add(b, &a_ext, out_sub, Some(bk), None);
            if pad == 1 {
                b.ccx(bk, d[0], out_sub[n]);
            } else {
                b.begin();
                ttk_add(b, d, &out_sub[n..], Some(bk), None);
                let sub_rec = b.end();
                b.play(&sub_rec, true);
            }
        }
    }
}

/// Wave 7/9 Ultra-Low-Q (`Q <= 658`) `clz(r_j)`-Sliced Untucked `q_sw` Midpoint Eraser:
///   - `y_pad` has only `p_len` bits (`6` in `SWITCH_PL` and `SWITCH_INV`, saving `-2..-3 Q`!).
///   - Uses `top_prod_acc_zero_anc` (ZERO `c0` -> frees `+1 Q`!) + 4-Pass Pebbled Zoom-In (`9+` bits at `m=6`!).
///   - For each `a = clz(r_j) in 0..=max_a`, `q_sw` (`p_len + a` bits) sits LSB-first in
///     `[y_sl[128 - a..128], y_pad[0..p_len]]`, with `r_{j+1}` in `y_sl[0..128 - a]` and
///     `r_j` unmodified in `q_sl[0..128 - a]`!
///   - Step 1 erases `y_sl[128 - a..128]` for each `a in 1..=max_a` (with `ovf_bits = 1` constant
///     because `r_j < 2^{128 - a}`, and borrowing already-erased `y_sl[128 - a]` as `z2` for `k >= 1`).
///   - Step 2 erases `y_pad[0..p_len]` (freeing `y_pad[idx]` bit-by-bit, `ovf_bits = idx + 1`!).
pub fn erase_qsw_clz_sliced(
    b: &mut B,
    r_sl: &[QubitId],  // len 128, holds t_j
    q_sl: &[QubitId],  // len 128, holds r_j (unmodified!)
    y_sl: &[QubitId],  // len 128, holds [r_{j+1} (128-a), q_sw[0..a]]
    y_pad: &[QubitId], // len p_len (6), holds q_sw[a..a+p_len]; ALL freed on exit!
    max_a: usize,
    b_sw: QubitId,
    budget: usize,
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let p_len = y_pad.len();
    let g_bits = 13usize;
    let d_guard = &dirty[..g_bits];
    let d_work = &dirty[g_bits..];

    // Helper: run 1/2/3/4-Pass Zoom-In comparator for a single bit `target` under `clz(q_sl) == a`
    // (where `q_a = &q_sl[..128-a]`, `y_a = &y_sl[..128-a]`, `rem_qbits` = higher q_sw bits `(bit_pos, qubit)`).
    let erase_bit = |b: &mut B,
                     a: usize,
                     k_pos: usize,
                     ovf_bits: usize,
                     rem_qbits: &[(usize, QubitId)],
                     target: QubitId,
                     borrow_z2: Option<QubitId>| {
        let q_a = &q_sl[..128 - a];
        let y_a = &y_sl[..128 - a];
        let avail = budget.saturating_sub(b.live as usize).max(ovf_bits + 2);
        let scratch = b.alloc_n(avail.min(18 + ovf_bits));
        let work = &scratch[..];
        let m = work.len();
        let w_base = m - ovf_bits;

        let flip_target = |b: &mut B, extra: &[QubitId]| {
            let mut ctrls = Vec::with_capacity(extra.len() + a + 2);
            ctrls.push(b_sw);
            ctrls.push(q_sl[127 - a]);
            for &q in &q_sl[128 - a..128] { b.x(q); ctrls.push(q); }
            ctrls.extend_from_slice(extra);
            mcx_dirty(b, &ctrls, target, d_work);
            for &q in &q_sl[128 - a..128] { b.x(q); }
        };

        let run_s = |b: &mut B, acc_sub: &[QubitId], prec: usize, inv: bool| {
            let mut buf = Vec::with_capacity(g_bits + acc_sub.len());
            buf.extend_from_slice(d_guard);
            buf.extend_from_slice(acc_sub);
            let sh0 = 256usize - (prec + g_bits);
            b.begin();
            top_prod_acc_zero_anc(b, &buf, y_a, r_sl, sh0, d_work);
            top_prod_acc_zero_anc(b, &buf, q_a, r_sl, sh0 - k_pos, d_work);
            for &(j_pos, qbit) in rem_qbits {
                b.begin();
                top_prod_acc_zero_anc(b, &buf, q_a, r_sl, sh0 - j_pos + 1, d_work);
                let term_rec = b.end();
                for &q in &buf { b.cx(qbit, q); }
                b.play(&term_rec, true);
                for &q in &buf { b.cx(qbit, q); }
                b.play(&term_rec, false);
            }
            let rec = b.end();
            b.play(&rec, inv);
        };

        if w_base >= 14 || w_base <= 2 {
            let w = w_base;
            run_s(b, work, w, false);
            let hi = &work[w..m];
            for &q in hi { b.x(q); }
            flip_target(b, hi);
            for &q in hi { b.x(q); }
            run_s(b, work, w, true);
        } else if w_base >= 9 || (w_base <= 4 && borrow_z2.is_none()) {
            let z1 = work[m - 1];
            let acc = &work[..m - 1];
            let w = w_base - 1;
            let w_f = acc.len() - 1;
            let prec2 = (w + w_f - 1).max(w + 1).min(20);
            let toggle_z1 = |b: &mut B| {
                for &q in &acc[w..] { b.x(q); }
                mcx_dirty(b, acc, z1, d_work);
                for &q in &acc[w..] { b.x(q); }
                for &q in &acc[..w] { b.x(q); }
                for &q in &acc[w + 1..] { b.x(q); }
                mcx_dirty(b, acc, z1, d_work);
                for &q in &acc[w + 1..] { b.x(q); }
                for &q in &acc[..w] { b.x(q); }
            };
            run_s(b, acc, w, false);
            toggle_z1(b);
            let mut ex = Vec::with_capacity(ovf_bits + 1);
            b.x(z1); ex.push(z1);
            for &q in &acc[w..] { b.x(q); ex.push(q); }
            flip_target(b, &ex);
            for &q in &acc[w..] { b.x(q); }
            b.x(z1);
            run_s(b, acc, w, true);

            run_s(b, acc, prec2, false);
            flip_target(b, &[z1, acc[w_f]]);
            run_s(b, acc, prec2, true);

            run_s(b, acc, w, false);
            toggle_z1(b);
            run_s(b, acc, w, true);
        } else {
            // 3-Pass or 4-Pass Pebbled Zoom-In:
            // If borrow_z2 is Some(bz), acc gets +1 qubit (m-1 instead of m-2)!
            let z1 = work[m - 1];
            let (z2, acc, w, gate_z2) = if let Some(bz) = borrow_z2 {
                (bz, &work[..m - 1], w_base - 1, true)
            } else {
                (work[m - 2], &work[..m - 2], w_base - 2, false)
            };
            let w_f = acc.len() - 1;
            let step = (w_f - 1).max(1);
            let prec2 = (w + step).min(20);
            let prec3 = (prec2 + step).min(20);
            let use_4pass = prec3 < 9 && step >= 2;
            let prec4 = (prec3 + step).min(20);

            let toggle_z1 = |b: &mut B| {
                for &q in &acc[w..] { b.x(q); }
                mcx_dirty(b, acc, z1, d_work);
                for &q in &acc[w..] { b.x(q); }
                for &q in &acc[..w] { b.x(q); }
                for &q in &acc[w + 1..] { b.x(q); }
                mcx_dirty(b, acc, z1, d_work);
                for &q in &acc[w + 1..] { b.x(q); }
                for &q in &acc[..w] { b.x(q); }
            };
            let toggle_child = |b: &mut B, parent: QubitId, child: QubitId| {
                let mut c = Vec::with_capacity(acc.len() + a + 3);
                if gate_z2 {
                    c.push(b_sw);
                    c.push(q_sl[127 - a]);
                    for &q in &q_sl[128 - a..128] { b.x(q); c.push(q); }
                }
                c.push(parent);
                c.extend_from_slice(acc);
                mcx_dirty(b, &c, child, d_work);
                for &q in acc { b.x(q); }
                mcx_dirty(b, &c, child, d_work);
                for &q in acc { b.x(q); }
                if gate_z2 {
                    for &q in &q_sl[128 - a..128] { b.x(q); }
                }
            };

            // Pass 1 (prec = w): compute z1, flip outside z1
            run_s(b, acc, w, false);
            toggle_z1(b);
            let mut ex = Vec::with_capacity(ovf_bits + 1);
            b.x(z1); ex.push(z1);
            for &q in &acc[w..] { b.x(q); ex.push(q); }
            flip_target(b, &ex);
            for &q in &acc[w..] { b.x(q); }
            b.x(z1);
            run_s(b, acc, w, true);

            // Pass 2 (prec = prec2): compute z2 = z1 & in_zone2, flip on z1 & !z2
            run_s(b, acc, prec2, false);
            toggle_child(b, z1, z2);
            b.x(z2);
            flip_target(b, &[z1, acc[w_f], z2]);
            b.x(z2);
            run_s(b, acc, prec2, true);

            if use_4pass {
                // Uncompute z1 -> z1 is |0> pebble for z3!
                run_s(b, acc, w, false);
                toggle_z1(b);
                run_s(b, acc, w, true);

                // Pass 3 (prec = prec3): compute z3 into z1 = z2 & in_zone3, flip on z2 & !z3
                run_s(b, acc, prec3, false);
                toggle_child(b, z2, z1);
                b.x(z1);
                flip_target(b, &[z2, acc[w_f], z1]);
                b.x(z1);
                run_s(b, acc, prec3, true);

                // Pass 4 (prec = prec4, final): flip on z3 & acc[w_f]
                run_s(b, acc, prec4, false);
                flip_target(b, &[z1, acc[w_f]]);
                run_s(b, acc, prec4, true);

                // Uncompute z3 (in z1)
                run_s(b, acc, prec3, false);
                toggle_child(b, z2, z1);
                run_s(b, acc, prec3, true);

                // Recompute z1
                run_s(b, acc, w, false);
                toggle_z1(b);
                run_s(b, acc, w, true);
            } else {
                // Pass 3 (prec = prec3, final): flip on z2 & acc[w_f]
                run_s(b, acc, prec3, false);
                flip_target(b, &[z2, acc[w_f]]);
                run_s(b, acc, prec3, true);
            }

            // Uncompute z2, then z1
            run_s(b, acc, prec2, false);
            toggle_child(b, z1, z2);
            run_s(b, acc, prec2, true);

            run_s(b, acc, w, false);
            toggle_z1(b);
            run_s(b, acc, w, true);
        }

        b.free_n(&scratch);
    };

    // 1. Erase tucked low `a` bits in y_sl[128 - a..128] for each `a = 1..=max_a` (ovf_bits = 1!)
    for a in 1..=max_a {
        for k in 0..a {
            let mut rem: Vec<(usize, QubitId)> = Vec::with_capacity((a - 1 - k) + p_len);
            for j in (k + 1)..a {
                rem.push((j, y_sl[128 - a + j]));
            }
            for idx in 0..p_len {
                rem.push((a + idx, y_pad[idx]));
            }
            let bz = if k >= 1 { Some(y_sl[128 - a]) } else { None };
            erase_bit(b, a, k, 1, &rem, y_sl[128 - a + k], bz);
        }
    }

    // 2. Erase y_pad[0..p_len] LSB-up (now ALL y_sl[128 - a..128] are |0>!) and free each y_pad[idx]!
    for idx in 0..p_len {
        for a in 0..=max_a {
            let mut rem: Vec<(usize, QubitId)> = Vec::with_capacity(p_len - 1 - idx);
            for j_idx in (idx + 1)..p_len {
                rem.push((a + j_idx, y_pad[j_idx]));
            }
            let bz = if a >= 1 { Some(y_sl[128 - a]) } else { None };
            erase_bit(b, a, a + idx, idx + 1, &rem, y_pad[idx], bz);
        }
        b.free(y_pad[idx]);
    }
}

/// Truncated schoolbook top-slice multiply-accumulate:
///   `out += (or -=) sum_{k, ia: k + ia >= s_shift} a[ia] * b_reg[k] * 2^{k + ia - s_shift} (mod 2^{out.len()})`
/// Pass `out` with `guard` extra low bits (so `s_shift = target_shift - guard`); exact on `out`.
pub fn top_prod_acc(
    b: &mut B,
    out: &[QubitId],
    a: &[QubitId],
    b_reg: &[QubitId],
    s_shift: usize,
    sub: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ol = out.len();
    for (k, &bk) in b_reg.iter().enumerate() {
        if k + a.len() <= s_shift { continue; }
        let ia_lo = s_shift.saturating_sub(k);
        let out_lo = (k + ia_lo).saturating_sub(s_shift);
        if out_lo >= ol || ia_lo >= a.len() { continue; }
        let nm = (a.len() - ia_lo).min(ol - out_lo);
        if sub {
            csub_fast(b, bk, &out[out_lo..], &a[ia_lo..ia_lo + nm], ol, c0, h, pool, dirty);
        } else {
            cadd_fast(b, bk, &out[out_lo..], &a[ia_lo..ia_lo + nm], ol, c0, h, pool, dirty);
        }
    }
}

/// Prepare the signed top product on an initially zero register, or subtract
/// it from all ones for the complemented numerator. For a live accumulator
/// use `top_prod_acc_signed_general` instead.
pub fn top_prod_acc_signed(
    b: &mut B,
    out: &[QubitId],
    a: &[QubitId],
    b_reg: &[QubitId],
    s_shift: usize,
    sub: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    // ~(0 + P) = (2^ol - 1) - P. Both cases can start the rows from zero.
    if sub { for &q in out { b.x(q); } }
    top_prod_rows(b, out, a, b_reg, s_shift, false, true, c0, h, pool, dirty);
    if sub { for &q in out { b.x(q); } }
}

/// Exact Fibonacci upper-bound bit drop `floor(log2(F_{k+1}))` for Euclid step `k`:
/// if `a_0 >= a_1 > a_2 > ...` with `a_0 < 2^W` and `q_i >= 1`, then `a_k < 2^{W - fib_drop(k)}`.
#[inline]
pub(super) fn fib_drop(k: usize) -> usize {
    const DROPS: [usize; 26] = [
        0, 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 11, 12, 12, 13, 14, 14, 15, 16, 16,
    ];
    DROPS[k.min(DROPS.len() - 1)]
}

/// Signed top product putting the shorter operand in `b_reg` so `m <= s1` triggers the
/// fast magnitude-form measured-carry path whenever possible.
pub(super) fn top_prod_min_rows(
    b: &mut B,
    out: &[QubitId],
    x: &[QubitId],
    y: &[QubitId],
    s_shift: usize,
    sub: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let (a, b_reg) = if super::lehmer_pl::lehmer_q_cap() < 665 {
        if x.len() <= y.len() { (x, y) } else { (y, x) }
    } else if x.len() >= y.len() {
        (x, y)
    } else {
        (y, x)
    };
    top_prod_acc_signed(b, out, a, b_reg, s_shift, sub, c0, h, pool, dirty);
}

/// Accumulate into an arbitrary output value, including a previous product.
pub fn top_prod_acc_signed_general(
    b: &mut B,
    out: &[QubitId],
    a: &[QubitId],
    b_reg: &[QubitId],
    s_shift: usize,
    sub: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    top_prod_rows(b, out, a, b_reg, s_shift, sub, false, c0, h, pool, dirty);
}

/// Preserve the individual truncations of the signed-binary expansion
/// 2*a*b = sum((2*b_k-1)*2^k*a) + (2^m-1)*a.
fn top_prod_rows(
    b: &mut B,
    out: &[QubitId],
    a: &[QubitId],
    b_reg: &[QubitId],
    s_shift: usize,
    sub: bool,
    fresh: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ol = out.len();
    let s1 = s_shift + 1;
    let m = b_reg.len();
    // In a fresh product with no left shifts, include the positive
    // correction R_m as one last digit. Each R_k = floor(a*2^k/2^s1)
    // is at least twice R_{k-1}, so the previous magnitude M <= R_k.
    // The next magnitude is R_k +/- M, subtracting on a sign change.
    // This also holds when all rows so far vanish. At input width n,
    // M fits n bits and the new magnitude fits n+1. A clipped register
    // simply keeps the same recurrence modulo 2^ol.
    if fresh && !sub && m <= s1 {
        let first = (s1 + 1).saturating_sub(a.len());
        if ol == 0 || a.is_empty() || first > m { return; }
        let mut work = pool.to_vec();
        for k in first..=m {
            let src = &a[s1 - k..];
            let n = src.len().min(ol);
            if k == first {
                for (&u, &v) in src.iter().zip(out) { b.cx(u, v); }
                continue;
            }
            // c0 = sign change. Complementing the old magnitude and
            // adding c0 subtracts it. In that case the new top bit
            // is the complement of the carry. The last sign is positive.
            let prev = b_reg[k - 1];
            let toggle = |b: &mut B| {
                b.cx(prev, c0);
                if k < m { b.cx(b_reg[k], c0); } else { b.x(c0); }
            };
            toggle(b);
            for &q in &out[..n] { b.cx(c0, q); }
            let end = (n + 1).min(ol);
            work.truncate(pool.len());
            work.extend_from_slice(&out[end..]);
            let action = if n < ol { AddAction::FreshCarry } else { AddAction::Sum };
            add_tail_core(b, action, c0, &out[..n], &src[..n], &out[n..end], h, &[], dirty, &work);
            if n < ol { b.cx(c0, out[n]); }
            toggle(b);
        }
        if a.len() > s1 {
            add_unsigned(b, out, &a[s1..], true, c0, h, pool, dirty);
        }
        return;
    }
    let mut active = if fresh { 0 } else { ol };
    for (k, &bk) in b_reg.iter().enumerate() {
        if k + a.len() <= s1 { continue; }
        let ia_lo = s1.saturating_sub(k);
        let out_lo = k.saturating_sub(s1);
        if out_lo >= ol { break; }
        let nm = (a.len() - ia_lo).min(ol - out_lo);

        // Row R_k = floor(a*2^k / 2^s1) satisfies R_{k+1} >= 2*R_k.
        // Thus |sum_{i<=k} +/-R_i| <= 2*R_k < 2^(out_lo+nm+1).
        // Two extra bits suffice, including the sign. The unreached high
        // wires are zero until we sign-extend into them on the next row.
        let end = out_lo + nm;
        let next = if fresh { (end + 2).min(ol) } else { ol };
        if active > 0 {
            for &q in &out[active..next] { b.cx(out[active - 1], q); }
        }
        active = next;
        let tl = &out[end..active];
        let mut work = pool.to_vec();
        work.extend_from_slice(&out[active..]);
        if tl.is_empty() && h != c0 { work.push(h); }
        let used = tl.len().saturating_sub(1).min(work.len());
        let (anc, andc) = work.split_at(used);
        if !sub { b.x(bk); }
        b.cx(bk, c0);
        add_signed_tail(b, bk, c0, &out[out_lo..end], &a[ia_lo..ia_lo + nm], tl, h, anc, dirty, andc);
        b.cx(bk, c0);
        if !sub { b.x(bk); }
    }
    if active > 0 {
        for &q in &out[active..] { b.cx(out[active - 1], q); }
    }
    // Correction term: + (2^m - 1) * a / 2^{s1} (or - if sub)
    // Both corrections are unconditional. In particular, an empty pool
    // must not trigger an allocation/free inside a recorded product.
    if m + a.len() > s1 {
        let ia_lo = s1.saturating_sub(m);
        let out_lo = m.saturating_sub(s1);
        if out_lo < ol {
            add_unsigned(b, &out[out_lo..], &a[ia_lo..], sub, c0, h, pool, dirty);
        }
    }
    if a.len() > s1 {
        add_unsigned(b, out, &a[s1..], !sub, c0, h, pool, dirty);
    }
}

/// Add or subtract s modulo the target width with no constant control wire.
/// Zero-`h` unsigned addition/subtraction (`out +=/-= src mod 2^ol`),
/// using ONLY `dirty` qubits (ZERO clean ancilla `h`!).
pub(super) fn add_unsigned_zero_h(
    b: &mut B,
    out: &[QubitId],
    src: &[QubitId],
    sub: bool,
    dirty: &[QubitId],
) {
    use super::arith::ttk_add;
    let ol = out.len();
    let n = src.len().min(ol);
    if n == 0 || ol == 0 { return; }
    if sub { b.begin(); }
    if ol == 1 {
        b.cx(src[0], out[0]);
    } else if n == ol {
        ttk_add(b, &src[..n], out, None, None);
    } else {
        let pad = ol - n;
        let d = &dirty[..pad];
        let mut a_ext = Vec::with_capacity(ol);
        a_ext.extend_from_slice(&src[..n]);
        a_ext.extend_from_slice(d);
        ttk_add(b, &a_ext, out, None, None);
        if pad == 1 {
            b.cx(d[0], out[n]);
        } else {
            b.begin();
            ttk_add(b, d, &out[n..], None, None);
            let sub_rec = b.end();
            b.play(&sub_rec, true);
        }
    }
    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

pub(super) fn add_unsigned(
    b: &mut B, t: &[QubitId], s: &[QubitId], sub: bool, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    let n = t.len().min(s.len());
    if n == 0 { return; }
    if h == c0 {
        add_unsigned_zero_h(b, t, s, sub, dirty);
        return;
    }
    let (body, tail) = t.split_at(n);
    let used = tail.len().saturating_sub(1).min(pool.len());
    let (anc, andc) = pool.split_at(used);
    if sub { b.begin(); }
    add_tail_core(b, AddAction::Sum, c0, body, &s[..n], tail, h, anc, dirty, andc);
    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Uncontrolled signed-binary carry-tail addition (1.0 Toffoli/bit on `andc` lanes, 2.0 on low ripple lanes!):
/// Computes `(t, tl) += (sig == 0 ? +s : ~s) + c_in`, leaving `sig`, `c_in`, and `s` unchanged.
/// Uses `h` (|0> in/out), `anc` (clean for tail inc), `dirty`, `andc` (clean Gidney carries).
pub fn add_signed_tail(
    b: &mut B,
    sig: QubitId,
    c_in: QubitId,
    t: &[QubitId],
    s: &[QubitId],
    tl: &[QubitId],
    h: QubitId,
    anc: &[QubitId],
    dirty: &[QubitId],
    andc: &[QubitId],
) {
    // For sig=1, ~(~target + s + !c_in) = target - s - 1 + c_in.
    // Complementing the entire retained target also handles its tail,
    // so the carry out can drive the increment without a sign correction.
    b.cx(sig, c_in);
    add_magnitude(b, sig, c_in, t, s, tl, h, anc, dirty, andc);
    b.cx(sig, c_in);
}

fn add_magnitude(
    b: &mut B, sig: QubitId, cin: QubitId, t: &[QubitId], s: &[QubitId],
    tl: &[QubitId], h: QubitId, anc: &[QubitId], dirty: &[QubitId], andc: &[QubitId],
) {
    for &q in t.iter().chain(tl) { b.cx(sig, q); }
    add_tail_core(b, AddAction::Sum, cin, t, s, tl, h, anc, dirty, andc);
    for &q in t.iter().chain(tl) { b.cx(sig, q); }
}

#[derive(Clone, Copy)]
enum AddAction {
    Sum,
    /// Single clean carry output. Inverse playback can measure it away.
    FreshCarry,
    Controlled(QubitId),
    // Only the high limb (including its single carry bit) is gated.
    Upper { g: QubitId, from: usize },
    Ratio { enable: Option<QubitId>, digit: QubitId, high: Option<QubitId> },
    /// Consume the carry-out of !A + d to finish a one-bit division.
    Trial { enable: Option<QubitId>, bit: QubitId, tmp: QubitId },
}

// The incoming digit is clean. Its gated comparison result can
// directly control the return ripple, including on disabled lanes.
// An extra dividend bit (if present) is consumed by the subtraction.
pub(super) fn ratio_trial(
    b: &mut B, a: &[QubitId], r: &[QubitId], digit: QubitId,
    enable: Option<QubitId>, carry: QubitId, pool: &[QubitId],
) {
    let (low, high) = a.split_at(r.len());
    assert!(high.len() <= 1);
    for &q in low { b.x(q); }
    let action = AddAction::Ratio { enable, digit, high: high.first().copied() };
    add_tail_core(b, action, carry, low, r, &[], carry, &[], &[], pool);
    for &q in low { b.x(q); }
}

fn add_tail_core(
    b: &mut B,
    action: AddAction,
    c_in: QubitId,
    t: &[QubitId],
    s: &[QubitId],
    tl: &[QubitId],
    h: QubitId,
    anc: &[QubitId],
    dirty: &[QubitId],
    andc: &[QubitId],
) {
    use super::arith::{down_m, up_m, Dm};
    use super::frogdrop::{inc_mixed, inc_mixed_x};
    let n = t.len();
    assert!(n >= 1 && s.len() == n);
    let gate = match action {
        AddAction::Sum | AddAction::FreshCarry => None,
        AddAction::Controlled(g) | AddAction::Upper { g, .. } => Some(g),
        AddAction::Ratio { digit, .. } => Some(digit),
        AddAction::Trial { enable, bit, tmp } => {
            debug_assert!(tl.is_empty());
            Some(if enable.is_some() { tmp } else { bit })
        }
    };
    // Only a tail or trial subtraction consumes the final carry.
    let carries = if tl.is_empty() && !matches!(action, AddAction::Trial { .. } | AddAction::Ratio { .. }) { n - 1 } else { n };
    // The final increment carry writes the top bit directly. A single
    // gated tail bit likewise needs no temporary AND. Lend the released
    // wires to the carry ladder while their source operands are live.
    let need = tl.len().saturating_sub(2);
    let (anc, spare) = anc.split_at(need.min(anc.len()));
    let free_h = gate.is_none() || tl.len() < 2;
    let mut tail_work;
    let mut body_work;
    let (anc, andc) = if free_h && h != c_in && anc.len() < need {
        tail_work = anc.to_vec();
        tail_work.push(h);
        (&tail_work[..], andc)
    } else if andc.len() < carries && (!spare.is_empty() || (free_h && h != c_in)) {
        body_work = andc.to_vec();
        body_work.extend_from_slice(spare);
        if free_h && h != c_in && !andc.contains(&h) { body_work.push(h); }
        (anc, &body_work[..])
    } else {
        (anc, andc)
    };
    // For an ungated sum the final majority can be XORed straight
    // into the highest sum bit. This releases one more clean carry
    // for the preceding ripple, including the one-bit tail case.
    let fresh = matches!(action, AddAction::FreshCarry);
    debug_assert!(!fresh || tl.len() == 1);
    let direct = fresh || (matches!(action, AddAction::Sum) && tl.len() <= 1 && carries > andc.len());
    let carries = carries - usize::from(direct);
    // Replace the two-pass low ripple by measured blocks. A block
    // uses n clean wires but holds only its boundary across the next
    // block, displacing n-1 ripple bits. The tail bank is idle here.
    // A trial learns its enable only at the top, after the low inputs
    // must have been preserved, so keep its original return pass.
    let mut from = if let AddAction::Upper { from, .. } = action { from } else { 0 };
    // Rebalance clean wires between tail `anc` and body `andc` when pool is tight so open_map_carry
    // can avoid expensive 2.0 T/bit Cuccaro ripple on the body!
    let mut rebal_vec: Vec<QubitId> = Vec::new();
    let (anc, andc) = if !matches!(action, AddAction::Trial { .. } | AddAction::Ratio { .. })
        && andc.len() < carries
        && !anc.is_empty()
        && tl.len() >= 3
        && carries >= 4
    {
        rebal_vec.reserve(anc.len() + andc.len());
        rebal_vec.extend_from_slice(anc);
        rebal_vec.extend_from_slice(andc);
        let total_p = rebal_vec.len();
        let map_half_pen = if b.is_recording() { 0usize } else { 1usize };
        let eval_split = |a_keep: usize| -> usize {
            let mut an = total_p - a_keep;
            let mut p_pos = 0usize;
            let mut fr = from;
            while an > 0 && carries - p_pos > an {
                let excess = (carries - p_pos) - an;
                let limit = if fr > 0 { fr } else { n - p_pos };
                let len = (excess + 1).min(an + a_keep).min(limit);
                if len < 2 || p_pos + len >= n { break; }
                p_pos += len;
                an -= 1;
                fr = fr.saturating_sub(len);
            }
            let l0 = (carries - p_pos).saturating_sub(an);
            let body_pen2 = p_pos * map_half_pen + 2 * l0;
            let tl_n = tl.len();
            let tail_c = if a_keep >= need {
                tl_n.saturating_sub(1)
            } else if a_keep > 0 && a_keep * (a_keep + 1) / 2 >= need {
                inc_blocks_tof(tl_n, a_keep)
            } else {
                let k = a_keep.min(tl_n.saturating_sub(1));
                let mut bt = k + if tl_n - k <= 1 { 0 } else { 4 * (tl_n - k) };
                for kk in 0..=k {
                    let suf = tl_n - kk;
                    if super::frogdrop::conditional_inc_need(suf) <= a_keep - kk {
                        bt = bt.min(kk + super::frogdrop::conditional_inc_cost(suf));
                    }
                }
                bt
            };
            body_pen2 + 2 * tail_c
        };
        let cur_a = anc.len().min(total_p);
        let mut best_a = cur_a;
        let mut best_c = eval_split(cur_a);
        for a_keep in 0..cur_a {
            let c = eval_split(a_keep);
            if c < best_c {
                best_c = c;
                best_a = a_keep;
            }
        }
        if best_a < cur_a {
            rebal_vec.split_at(best_a)
        } else {
            (anc, andc)
        }
    } else {
        (anc, andc)
    };
    let mut blocks = Vec::new();
    let mut pos = 0;
    let mut c_in = c_in;
    let mut andc = andc;
    if !matches!(action, AddAction::Trial { .. } | AddAction::Ratio { .. }) {
        while !andc.is_empty() && carries - pos > andc.len() {
            let excess = carries - pos - andc.len();
            // Never span a change of control. In div_in_place, the low
            // limb advances even on disabled shots with a dirty quotient.
            let limit = if from > 0 { from } else { n - pos };
            let len = (excess + 1).min(andc.len() + anc.len()).min(limit);
            if len < 2 || pos + len >= n { break; }
            let bank: Vec<_> = andc.iter().chain(anc).copied().take(len).collect();
            let enable = if from == 0 { gate } else { None };
            blocks.push(b.open_map_carry(&t[pos..pos + len], &s[pos..pos + len], c_in, enable, &bank));
            c_in = andc[0];
            andc = &andc[1..];
            from = from.saturating_sub(len);
            pos += len;
        }
    }
    let (t, s) = (&t[pos..], &s[pos..]);
    let n = n - pos;
    let carries = carries - pos;
    let l0 = carries.saturating_sub(andc.len());
    let up = up_m(b, &t[..l0], &s[..l0], c_in, false);
    let split = from.min(l0);
    let mid = if split == 0 { c_in } else { s[split - 1] };
    let mut dn = down_m(b, &t[split..l0], &s[split..l0], mid, gate.map_or(Dm::Sum, Dm::Cond), false);
    if split != 0 {
        dn.extend(down_m(b, &t[..split], &s[..split], c_in, Dm::Sum, false));
    }
    let cw = |i: usize| -> QubitId {
        if i == l0 {
            if l0 == 0 { c_in } else { s[l0 - 1] }
        } else {
            andc[i - 1 - l0]
        }
    };

    if l0 > 0 {
        b.play(&up, false);
    }
    for i in l0..carries {
        let c = cw(i);
        b.cx(c, t[i]);
        b.cx(c, s[i]);
        b.and_c(t[i], s[i], andc[i - l0]);
        b.cx(c, andc[i - l0]);
    }

    let cout = cw(carries);
    if let AddAction::Ratio { enable, digit, high } = action {
        // Both the Euclidean down step and the radix-two reduction
        // have a < 2r whenever enabled. The high bit is unchanged
        // on disabled steps, regardless of the ripple result.
        if let Some(top) = high {
            // top implies borrow on every enabled row, hence
            // the comparison is (!borrow XOR top) there.
            b.cx(top, cout);
        }
        b.x(cout);
        match enable {
            Some(g) => b.ccx(g, cout, digit),
            None => b.cx(cout, digit),
        }
        b.x(cout);
        if let Some(top) = high {
            b.cx(top, cout);
            b.ccx(digit, cout, top);
        }
    } else if let AddAction::Trial { enable, bit, tmp } = action {
        b.x(cout);
        if let Some(g) = enable {
            b.ccx(g, cout, bit);
            // A disabled inverse may have an arbitrary incoming quotient.
            b.and_c(g, bit, tmp);
        } else {
            b.cx(cout, bit);
        }
        b.x(cout);
    } else if direct {
        let i = carries;
        let top = if tl.is_empty() { t[n - 1] } else { tl[0] };
        // maj(t,s,c) = c XOR ((t XOR c) AND (s XOR c)).
        b.cx(cout, t[i]);
        b.cx(cout, s[i]);
        if fresh { b.and_c(t[i], s[i], top); } else { b.ccx(t[i], s[i], top); }
        b.cx(cout, top);
        b.cx(cout, s[i]);
        b.cx(s[i], t[i]);
        if tl.is_empty() { b.cx(s[n - 1], top); }
    } else if tl.is_empty() {
        // Write the final sum directly without a discarded carry.
        if let Some(g) = gate {
            b.cx(cout, s[n - 1]);
            b.ccx(g, s[n - 1], t[n - 1]);
            b.cx(cout, s[n - 1]);
        } else {
            b.cx(cout, t[n - 1]);
            b.cx(s[n - 1], t[n - 1]);
        }
    } else if let Some(g) = gate {
        if tl.len() == 1 {
            b.ccx(g, cout, tl[0]);
        } else if h == c_in && dirty.len() >= tl.len()+2 && super::lehmer_pl::slim_staged() {
            // The low sum bit toggles by g. Restore it before closing
            // the ripple, leaving the tail incremented by g AND cout.
            increment_above(b, g, cout, tl, dirty);
        } else if h == c_in {
            // c_in is dirty (holds s[0]) while up_m is live; use zero-clean-ancilla controlled increment!
            for k in (0..tl.len()).rev() {
                let mut ctrls = Vec::with_capacity(k + 2);
                ctrls.push(g);
                ctrls.push(cout);
                ctrls.extend_from_slice(&tl[..k]);
                super::mask::mcx_dirty(b, &ctrls, tl[k], dirty);
            }
        } else {
            b.and_c(g, cout, h);
            inc_mixed_x(b, h, tl, anc, dirty, &[g, cout]);
            b.and_u(g, cout, h);
        }
    } else {
        inc_mixed(b, cout, tl, anc, dirty);
    }

    for i in (l0..carries).rev() {
        let c = cw(i);
        b.cx(c, andc[i - l0]);
        b.and_u(t[i], s[i], andc[i - l0]);
        b.cx(c, t[i]);
        match gate {
            Some(g) if i >= from => b.ccx(g, s[i], t[i]),
            _ => b.cx(s[i], t[i]),
        }
        b.cx(c, s[i]);
    }
    if l0 > 0 {
        b.play(&dn, false);
    }
    for id in blocks.into_iter().rev() { b.close_map_carry(id); }
    if let AddAction::Trial { enable: Some(g), bit, tmp } = action {
        b.and_u(g, bit, tmp);
    }
}

/// Signed odd product with bit zero of a implied. Full tails give the exact
/// product mod 2^L. Shorter tails retain only the specified extra carry bits.
pub fn mul_odd_signed(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    tail: usize,
    _g_one: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let l = x.len();
    if l < 2 || a.len() <= 1 { return; }
    if a.len() == 2 {
        mul_odd_fast(b, x, a, tail, c0, h, pool, dirty);
        return;
    }
    signed_product_rows(b, x, a, tail, c0, h, pool, dirty);
    add_unsigned(b, x, &a[1..], true, c0, h, pool, dirty);
}

// Process k signed rows, highest first. All rows use the same magnitude
// A = a >> 1. With top digit at i, every nonempty prefix of the updates
// has the sign of x[i] and magnitude < 2^(i + a.len()). At that cut,
// each prefix can therefore wrap at most once, in a known direction.
//
// Retain the individual carry-outs at the cut. Their XOR is the wrap of
// the prefix, even when a later row cancels an earlier wrap. A high bit
// sees exactly the rows whose original (possibly truncated) tails reach
// it. A single propagate ladder on the original high bits serves them all.
#[inline]
fn signed_wrap_end(len: usize, width: usize, tail: usize, g: usize, row: usize) -> usize {
    let base = if g <= 1 { row } else { (row / g) * g + g - 1 };
    base.saturating_add(width - 1 + tail).min(len)
}

fn inc_blocks_tof(bits_len: usize, a: usize) -> usize {
    if bits_len <= 1 { return 0; }
    let need = bits_len - 2;
    if need <= a { return bits_len - 1; }
    let k = (need - a + 1).min(a);
    (2 * k - 1) + inc_blocks_tof(bits_len - k, a - 1)
}

/// Optimal number of low carry columns to temporarily release in `signed_row_block`.
/// Returns `Some((cols_to_release, release_plus_high_cost))`.
fn signed_block_release_plan(
    high_len: usize, k: usize, max_cols: usize, base_a: usize, all_shared: bool,
) -> Option<(usize, usize)> {
    let need = high_len.saturating_sub(2);
    if !all_shared {
        let mut cols = 0usize;
        let mut rel = 0usize;
        while base_a + rel < need {
            if cols >= max_cols { return None; }
            cols += 1;
            rel += cols.min(k);
        }
        return Some((cols, rel + 2 * high_len - 3));
    }
    let mut best: Option<(usize, usize)> = None;
    let mut rel = 0usize;
    for cols in 0..=max_cols {
        if cols > 0 { rel += cols.min(k); }
        let a = base_a + rel;
        if a * (a + 1) / 2 >= need {
            let cost = rel + inc_blocks_tof(high_len, a);
            if best.map_or(true, |(_, bc)| cost < bc) {
                best = Some((cols, cost));
            }
            if a >= need { break; }
        }
    }
    best
}

/// Optimal number of low carry columns to temporarily release in MBU-hybrid `signed_row_block`.
fn signed_mbu_release_plan(
    high_len: usize, k: usize, c_mbu_cols: usize, width: usize, base_a: usize,
) -> Option<(usize, usize)> {
    let need = high_len.saturating_sub(2);
    let max_cols = width.saturating_sub(2);
    let mut best: Option<(usize, usize)> = None;
    let mut rel = 0usize;
    for cols in 0..=max_cols {
        if cols > 0 {
            let c_rel = cols - 1;
            rel += if c_rel < c_mbu_cols { k - 1 } else { k };
        }
        let a = base_a + rel;
        if a * (a + 1) / 2 >= need {
            let cost = rel + inc_blocks_tof(high_len, a);
            if best.map_or(true, |(_, bc)| cost < bc) {
                best = Some((cols, cost));
            }
            if a >= need { break; }
        }
    }
    best
}

pub(super) fn emit_signed_row_block_mbu(
    b: &mut B, x: &[QubitId], a: &[QubitId], top: usize, k: usize, tail: usize, g: usize,
    c_mbu: usize, p: QubitId, tmp: QubitId, pool: &[QubitId], dirty: &[QubitId], inverse: bool,
) {
    if !inverse {
        signed_row_block_fwd_mbu(b, x, a, top, k, tail, g, c_mbu, p, tmp, pool, dirty);
    } else {
        signed_row_block_inv_mbu(b, x, a, top, k, tail, g, c_mbu, p, tmp, pool, dirty);
    }
}

fn signed_row_block_fwd_mbu(
    b: &mut B, x: &[QubitId], a: &[QubitId], top: usize, k: usize, tail: usize, g: usize,
    c_mbu: usize, p: QubitId, tmp: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let lo = top + 1 - k;
    let width = a.len();
    let cut = top + width;
    let mid = top + 1 + c_mbu;
    debug_assert!(k >= 2 && c_mbu >= 1 && c_mbu <= width - 2 && mid < cut);
    let block_end = signed_wrap_end(x.len(), width, tail, g, top);
    let high = &x[cut..block_end];
    debug_assert_eq!(signed_wrap_end(x.len(), width, tail, g, lo), block_end);

    let off_r = |r: usize| -> usize {
        if r == 0 { 0 } else { (width - c_mbu) + (r - 1) * (width - 1) + r * (r - 1) / 2 }
    };
    let used_fwd = off_r(k);
    let (carries, spare) = pool.split_at(used_fwd);
    let carry = |r: usize, j: usize| -> QubitId {
        if r == 0 {
            debug_assert!(j >= c_mbu + 1);
            carries[j - (c_mbu + 1)]
        } else if j == 1 {
            a[1]
        } else {
            carries[off_r(r) + j - 2]
        }
    };

    // Build bank_mbu = [mid_c0, c_mbu - 1 clean wires from suffix carries (i >= mid), spare, p, tmp].
    let mut bank_mbu: Vec<QubitId> = Vec::with_capacity(c_mbu);
    bank_mbu.push(carries[0]);
    for &q in &carries[1..width - c_mbu] {
        if bank_mbu.len() == c_mbu { break; }
        bank_mbu.push(q);
    }
    for r in 1..k {
        if bank_mbu.len() == c_mbu { break; }
        let start = off_r(r) + c_mbu + r;
        let end = off_r(r + 1);
        for &q in &carries[start..end] {
            if bank_mbu.len() == c_mbu { break; }
            bank_mbu.push(q);
        }
    }
    for &q in spare.iter().chain([&p, &tmp]) {
        if bank_mbu.len() == c_mbu { break; }
        bank_mbu.push(q);
    }
    assert_eq!(bank_mbu.len(), c_mbu, "signed_row_block_fwd_mbu: insufficient MBU bank");

    // 1. Open row r=0 on x[top+1..mid] via MBU carry, updating x[top+1..mid] in place!
    b.x(x[top]);
    for &q in &x[top + 1..mid] { b.cx(x[top], q); }
    let id0 = b.open_map_carry(&x[top + 1..mid], &a[2..2 + c_mbu], a[1], None, &bank_mbu);
    for &q in &x[top + 1..mid] { b.cx(x[top], q); }
    b.x(x[top]);

    // 2. Build carry columns i = lo+1..cut (skipping r=0 for i < mid, where x[i] already holds x + row_0).
    let mut cols = Vec::with_capacity(cut - lo - 1);
    for i in lo + 1..cut {
        b.begin();
        b.cx(x[i], p);
        if i <= top { b.cx(a[1], p); }
        for r in 0..k {
            if r == 0 && i < mid { continue; }
            let row = top - r;
            if i <= row { continue; }
            let j = i - row;
            let cin = carry(r, j);
            let cout = carry(r, j + 1);
            b.cx(cin, p);
            b.cx(x[row], p);
            b.x(p);
            b.cx(cin, tmp);
            if let Some(&s) = a.get(j + 1) { b.cx(s, tmp); }
            b.and_c(p, tmp, cout);
            b.cx(cin, cout);
            b.x(p);
            b.cx(x[row], p);
            b.cx(cin, tmp);
            if let Some(&s) = a.get(j + 1) { b.cx(s, tmp); b.cx(s, p); }
        }
        b.cx(x[i], p);
        if i <= top { b.cx(a[1], p); }
        for r in 0..k {
            if r == 0 && i < mid { continue; }
            let row = top - r;
            if i <= row { continue; }
            let j = i - row;
            b.cx(carry(r, j), p);
            if let Some(&s) = a.get(j + 1) { b.cx(s, p); }
        }
        let col = b.end();
        b.play(&col, false);
        cols.push(col);
    }

    // 3. Release low columns starting at i = top + 1 for shared high update, then rebuild.
    let mut prefix = spare.to_vec();
    prefix.push(tmp);
    let (released, _) = signed_mbu_release_plan(high.len(), k, c_mbu, width, prefix.len())
        .expect("signed_row_block_fwd_mbu: insufficient carry workspace");
    let rel_start = k - 1;
    for c_rel in 0..released {
        let i = top + 1 + c_rel;
        debug_assert!(i < cut - 1);
        for r in 0..k {
            if r == 0 && i < mid { continue; }
            let row = top - r;
            prefix.push(carry(r, i - row + 1));
        }
    }
    for col in cols[rel_start..rel_start + released].iter().rev() { b.play(col, true); }

    let flip = |b: &mut B, q| { b.x(q); b.cx(x[top], q); };
    for &q in high { flip(b, q); }
    for r in 0..k { b.cx(carries[off_r(r + 1) - 1], p); }
    super::frogdrop::inc_mixed(b, p, high, &prefix, dirty);
    for r in 0..k { b.cx(carries[off_r(r + 1) - 1], p); }
    for &q in high { flip(b, q); }

    for col in &cols[rel_start..rel_start + released] { b.play(col, false); }

    // 4. Erase suffix columns i = cut-1 down to mid and write all k row sums.
    for i in (mid..cut).rev() {
        b.play(&cols[i - lo - 1], true);
        for r in 0..k {
            let row = top - r;
            let j = i - row;
            b.cx(carry(r, j), x[i]);
            if let Some(&s) = a.get(j + 1) { b.cx(s, x[i]); }
        }
    }

    // 5. All suffix carries (i >= mid) are now |0> and x[top+1..mid] still holds x + row_0: close MBU carry!
    b.x(x[top]);
    for &q in &x[top + 1..mid] { b.cx(x[top], q); }
    b.close_map_carry(id0);
    for &q in &x[top + 1..mid] { b.cx(x[top], q); }
    b.x(x[top]);

    // 6. Erase prefix columns i = mid-1 down to lo and write r=1..k sums (plus a[1] on x[top]).
    for i in (lo..mid).rev() {
        if i > lo { b.play(&cols[i - lo - 1], true); }
        for row in lo..=top.min(i) {
            let r = top - row;
            if r == 0 && i > top { continue; }
            let j = i - row;
            if j > 0 { b.cx(carry(r, j), x[i]); }
            if let Some(&s) = a.get(j + 1) { b.cx(s, x[i]); }
        }
    }
}

fn signed_row_block_inv_mbu(
    b: &mut B, x: &[QubitId], a: &[QubitId], top: usize, k: usize, tail: usize, g: usize,
    c_mbu: usize, p: QubitId, tmp: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let lo = top + 1 - k;
    let width = a.len();
    let cut = top + width;
    let mid = lo + 1 + c_mbu;
    debug_assert!(k >= 2 && c_mbu >= 1 && c_mbu <= width - 2 && mid < cut);
    let block_end = signed_wrap_end(x.len(), width, tail, g, top);
    let high = &x[cut..block_end];
    debug_assert_eq!(signed_wrap_end(x.len(), width, tail, g, lo), block_end);

    // Row u (u = 0..k) corresponds to row = lo + u (u=0 is lo, u=k-1 is top).
    let mut off_u = vec![0usize; k + 1];
    off_u[1] = width + k - 1 - c_mbu;
    for u in 1..k {
        off_u[u + 1] = off_u[u] + (width + k - 2 - u);
    }
    let used_carries = off_u[k];
    let (carries, rest_pool) = pool.split_at(used_carries);
    let (s_extra, spare) = rest_pool.split_at(k - 2);
    let carry_inv = |u: usize, j: usize| -> QubitId {
        if u == 0 {
            debug_assert!(j >= c_mbu + 1);
            carries[j - (c_mbu + 1)]
        } else if j == 1 {
            a[1]
        } else {
            carries[off_u[u] + j - 2]
        }
    };
    let s_bit = |u: usize| -> QubitId {
        if u == 0 { x[lo] } else if u == 1 { x[lo + 1] } else { s_extra[u - 2] }
    };

    // Build bank_mbu = [mid_c0, c_mbu - 1 clean wires from suffix carries (i >= mid), spare, p, tmp].
    let mut bank_mbu: Vec<QubitId> = Vec::with_capacity(c_mbu);
    bank_mbu.push(carries[0]);
    for &q in &carries[1..off_u[1]] {
        if bank_mbu.len() == c_mbu { break; }
        bank_mbu.push(q);
    }
    for u in 1..k {
        if bank_mbu.len() == c_mbu { break; }
        let row = lo + u;
        let i_start = mid.max(row + 1);
        let j_start = i_start - row; // >= 1; cout for j_start is carries[off_u[u] + j_start - 1]
        let start = off_u[u] + (j_start - 1);
        let end = off_u[u + 1];
        for &q in &carries[start..end] {
            if bank_mbu.len() == c_mbu { break; }
            bank_mbu.push(q);
        }
    }
    for &q in spare.iter().chain([&p, &tmp]) {
        if bank_mbu.len() == c_mbu { break; }
        bank_mbu.push(q);
    }
    assert_eq!(bank_mbu.len(), c_mbu, "signed_row_block_inv_mbu: insufficient MBU bank");

    // 1. Recover original sign x[lo] = s(0) and open inverse row u=0 (R_lo^\dagger) on x[lo+1..mid].
    b.cx(a[1], x[lo]);
    for &q in &x[lo + 1..mid] { b.cx(x[lo], q); }
    let id0 = b.open_map_carry(&x[lo + 1..mid], &a[2..2 + c_mbu], a[1], None, &bank_mbu);
    for &q in &x[lo + 1..mid] { b.cx(x[lo], q); }
    // x[lo+1] now holds x_orig[lo+1] ^ a[1]; flip to recover s(1) = x_orig[lo+1].
    b.cx(a[1], x[lo + 1]);

    // 2. Build inverse carry columns i = lo+2..cut (skipping u=0 for i < mid).
    let mut cols = Vec::with_capacity(cut - (lo + 2));
    for i in lo + 2..cut {
        b.begin();
        b.cx(x[i], p);
        for u in 0..k {
            if u == 0 && i < mid { continue; }
            let row = lo + u;
            if i <= row { continue; }
            let j = i - row;
            let cin = carry_inv(u, j);
            let cout = carry_inv(u, j + 1);
            b.cx(cin, p);
            b.cx(s_bit(u), p);
            b.cx(cin, tmp);
            if let Some(&sa) = a.get(j + 1) { b.cx(sa, tmp); }
            b.and_c(p, tmp, cout);
            b.cx(cin, cout);
            b.cx(s_bit(u), p);
            b.cx(cin, tmp);
            if let Some(&sa) = a.get(j + 1) { b.cx(sa, tmp); b.cx(sa, p); }
        }
        if i <= top {
            let u_new = i - lo;
            debug_assert!(u_new >= 2 && u_new < k);
            b.cx(p, s_bit(u_new));
            b.cx(a[1], s_bit(u_new));
        }
        b.cx(x[i], p);
        for u in 0..k {
            if u == 0 && i < mid { continue; }
            let row = lo + u;
            if i <= row { continue; }
            let j = i - row;
            b.cx(carry_inv(u, j), p);
            if let Some(&sa) = a.get(j + 1) { b.cx(sa, p); }
        }
        let col = b.end();
        b.play(&col, false);
        cols.push(col);
    }

    // 3. Release columns starting at i = top + 1 (cols[k - 2..]) so s_extra stays live during high update.
    let mut prefix = spare.to_vec();
    prefix.push(tmp);
    let c_mbu_inv = c_mbu.saturating_sub(k - 1);
    let (released, _) = signed_mbu_release_plan(high.len(), k, c_mbu_inv, width, prefix.len())
        .expect("signed_row_block_inv_mbu: insufficient carry workspace");
    let rel_start = k - 2;
    for c_rel in 0..released {
        let i = top + 1 + c_rel;
        debug_assert!(i < cut - 1);
        for u in 0..k {
            if u == 0 && i < mid { continue; }
            let row = lo + u;
            prefix.push(carry_inv(u, i - row + 1));
        }
    }
    for col in cols[rel_start..rel_start + released].iter().rev() { b.play(col, true); }

    let s_top = s_bit(k - 1);
    for &q in high { b.cx(s_top, q); }
    for u in 0..k { b.cx(carries[off_u[u + 1] - 1], p); }
    super::frogdrop::inc_mixed(b, p, high, &prefix, dirty);
    for u in 0..k { b.cx(carries[off_u[u + 1] - 1], p); }
    for &q in high { b.cx(s_top, q); }

    for col in &cols[rel_start..rel_start + released] { b.play(col, false); }

    // 4. Erase suffix columns i = cut-1 down to mid and write all k inverse row sums.
    for i in (mid..cut).rev() {
        b.play(&cols[i - (lo + 2)], true);
        for u in 0..k {
            let row = lo + u;
            if i < row { continue; }
            let j = i - row;
            if j > 0 { b.cx(carry_inv(u, j), x[i]); }
            if let Some(&sa) = a.get(j + 1) { b.cx(sa, x[i]); }
        }
    }

    // 5. All suffix carries (i >= mid) are |0> and x[lo+1..mid] (with a[1] restored on x[lo+1]) holds post-R_lo^\dagger!
    b.cx(a[1], x[lo + 1]);
    for &q in &x[lo + 1..mid] { b.cx(x[lo], q); }
    b.close_map_carry(id0);
    for &q in &x[lo + 1..mid] { b.cx(x[lo], q); }
    b.cx(a[1], x[lo + 1]);

    // 6. Erase prefix columns i = mid-1 down to lo+2 and write u=1..k sums (u=0 already applied; x[lo..=lo+1] done!).
    for i in (lo + 2..mid).rev() {
        b.play(&cols[i - (lo + 2)], true);
        for u in 1..k {
            let row = lo + u;
            if i < row { continue; }
            let j = i - row;
            if j > 0 { b.cx(carry_inv(u, j), x[i]); }
            if let Some(&sa) = a.get(j + 1) { b.cx(sa, x[i]); }
        }
    }
}

// Each of the first k-1 rows has w slots, the top one has w-1.
// When tight, loan complete low columns to the increment, then rebuild
// them. With a triangular bank inc_blocks pays one AND per missing wire.
fn fold_plan(w: usize, k: usize, high: usize, pool: usize) -> Option<(usize, usize)> {
    if k < 3 || w < 3 { return None; }
    let used = k * w - 1;
    if pool < used { return None; }
    let need = high.saturating_sub(2);
    let mut loan = 0;
    for cols in 0..k + w - 2 {
        loan += cols.min(k).min(w).min(k + w - cols);
        let a = pool - used + 1 + loan;
        if a * (a + 1) / 2 >= need {
            return Some((cols, used + loan + inc_blocks_tof(high, a)));
        }
    }
    None
}

// For rows lo..=r, let A = a >> 1. Their joint signed change has sign
// x[r] (unless A=0) and magnitude at most A*(2^(r+1)-2^lo) < 2^(r+w).
// All these rows stop at the same bit. Thus at i=r+w their carry into
// the rest of x is in {0, +1} or {0, -1}. Its parity is the XOR of the
// natural carry from row r and the propagated carry of rows lo..r.
// Propagate this one bit through the current column, after all higher
// rows. The next column admits one more row into the same suffix.
//
// Each row keeps w-1 natural carries. There are k-1 suffix propagations,
// replacing k*(k-1)/2 independent extensions. Only the two final bits
// feed the high increment. Column erasure precedes writing its sum bit,
// so controls still hold the old x and all temporary ANDs admit MBU.
fn signed_row_fold(
    b: &mut B, x: &[QubitId], a: &[QubitId], top: usize, k: usize, end: usize,
    p: QubitId, tmp: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let w = a.len();
    let lo = top + 1 - k;
    let cut = top + w;
    let high = &x[cut..end];
    let (bank, work) = pool.split_at(k * w - 1);
    // Row r keeps slots j=2..=w and (except at top) one suffix carry.
    let cin = |r: usize, j: usize| if j == 1 { a[1] } else { bank[(r - lo) * w + j - 2] };
    let suffix = |b: &mut B, r: usize, q: QubitId| {
        b.cx(cin(r, w), q);
        if r > lo { b.cx(cin(r - 1, w + 1), q); }
    };
    let sum = |b: &mut B, i: usize, q: QubitId| {
        for r in i.saturating_sub(w - 1).max(lo)..=top.min(i) {
            let j = i - r;
            if j > 0 { b.cx(cin(r, j), q); }
            if j + 1 < w { b.cx(a[j + 1], q); }
        }
        if i >= lo + w { suffix(b, i - w, q); }
    };
    let mut cols = Vec::with_capacity(cut - lo - 1);
    for i in lo + 1..cut {
        b.begin();
        b.cx(x[i], p);
        if i <= top { b.cx(a[1], p); }
        for r in (i.saturating_sub(w - 1).max(lo)..=top.min(i - 1)).rev() {
            let j = i - r;
            let c = cin(r, j);
            let out = cin(r, j + 1);
            b.cx(c, p);
            b.cx(x[r], p);
            b.x(p);
            b.cx(c, tmp);
            if j + 1 < w { b.cx(a[j + 1], tmp); }
            b.and_c(p, tmp, out);
            b.cx(c, out);
            b.cx(c, tmp);
            b.x(p);
            b.cx(x[r], p);
            if j + 1 < w { b.cx(a[j + 1], tmp); b.cx(a[j + 1], p); }
        }
        if i >= lo + w {
            let r = i - w;
            suffix(b, r, tmp);
            b.cx(x[r], p);
            b.x(p);
            b.and_c(p, tmp, cin(r, w + 1));
            b.x(p);
            b.cx(x[r], p);
            b.cx(tmp, p);
            suffix(b, r, tmp);
        }
        b.cx(x[i], p);
        sum(b, i, p);
        let col = b.end();
        b.play(&col, false);
        cols.push(col);
    }
    let (release, _) = fold_plan(w, k, high.len(), pool.len()).unwrap();
    let mut prefix = work.to_vec();
    prefix.push(tmp);
    for col in cols[..release].iter().rev() { b.play(col, true); }
    for i in lo + 1..=lo + release {
        for r in i.saturating_sub(w).max(lo)..=top.min(i - 1) {
            prefix.push(cin(r, i - r + 1));
        }
    }
    for &q in high { b.x(q); b.cx(x[top], q); }
    suffix(b, top, p);
    super::frogdrop::inc_mixed(b, p, high, &prefix, dirty);
    suffix(b, top, p);
    for &q in high { b.x(q); b.cx(x[top], q); }
    for col in &cols[..release] { b.play(col, false); }
    for i in (lo..cut).rev() {
        if i > lo { b.play(&cols[i - lo - 1], true); }
        sum(b, i, x[i]);
    }
}

fn signed_row_block(
    b: &mut B, x: &[QubitId], a: &[QubitId], top: usize, k: usize, tail: usize, g: usize,
    p: QubitId, tmp: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let lo = top + 1 - k;
    let cut = top + a.len();
    let block_end = signed_wrap_end(x.len(), a.len(), tail, g, top);
    let high = &x[cut..block_end];
    let all_shared = signed_wrap_end(x.len(), a.len(), tail, g, lo) == block_end;
    let offset = |r: usize| r * (a.len() - 1) + r * r.saturating_sub(1) / 2;
    let (carries, spare) = pool.split_at(offset(k));
    let carry = |r: usize, j: usize| {
        if j == 1 { a[1] } else { carries[offset(r) + j - 2] }
    };
    // Keep x untouched. In each column p tracks the successive target
    // bits, and tmp forms the other input of the majority gate.
    let mut cols = Vec::with_capacity(cut - lo);
    for i in lo + 1..cut {
        b.begin();
        b.cx(x[i], p);
        if i <= top { b.cx(a[1], p); }
        for r in 0..k {
            let row = top - r;
            if i <= row { continue; }
            let j = i - row;
            let cin = carry(r, j);
            let cout = carry(r, j + 1);
            b.cx(cin, p);
            b.cx(x[row], p);
            b.x(p);
            b.cx(cin, tmp);
            if let Some(&s) = a.get(j + 1) { b.cx(s, tmp); }
            b.and_c(p, tmp, cout);
            b.cx(cin, cout);
            b.x(p);
            b.cx(x[row], p);
            b.cx(cin, tmp);
            if let Some(&s) = a.get(j + 1) { b.cx(s, tmp); b.cx(s, p); }
        }
        b.cx(x[i], p);
        if i <= top { b.cx(a[1], p); }
        for row in lo..=top.min(i - 1) {
            let j = i - row;
            b.cx(carry(top - row, j), p);
            if let Some(&s) = a.get(j + 1) { b.cx(s, p); }
        }
        let col = b.end();
        b.play(&col, false);
        cols.push(col);
    }

    // Only the last column (the k wrap bits) must survive the shared
    // update. Lend low columns to its prefix ladder (optimally balancing
    // rebuild cost against inc_blocks recursion when all_shared), then
    // rebuild them against unchanged x before writing any sum.
    let mut prefix = spare.to_vec();
    prefix.push(tmp);
    let max_cols = cols.len().saturating_sub(1);
    let (released, _) = signed_block_release_plan(high.len(), k, max_cols, prefix.len(), all_shared)
        .expect("signed_row_block: insufficient carry workspace");
    for c in 0..released {
        let i = lo + 1 + c;
        debug_assert!(i < cut - 1);
        for row in lo..=top.min(i - 1) {
            prefix.push(carry(top - row, i - row + 1));
        }
    }
    for col in cols[..released].iter().rev() { b.play(col, true); }

    // Complement only for the prefix test when the net change is negative.
    let flip = |b: &mut B, q| { b.x(q); b.cx(x[top], q); };
    for &q in high { flip(b, q); }
    if all_shared {
        // All k rows share the exact same upper wrap bit, so their XOR drives one increment.
        for r in 0..k { b.cx(carries[offset(r + 1) - 1], p); }
        super::frogdrop::inc_mixed(b, p, high, &prefix, dirty);
        for r in 0..k { b.cx(carries[offset(r + 1) - 1], p); }
    } else {
        let prop = |j: usize| if j == 1 { high[0] } else { prefix[j - 2] };
        for j in 2..high.len() {
            b.and_c(prop(j - 1), high[j - 1], prop(j));
        }
        let mut count = 0;
        for j in (0..high.len()).rev() {
            let active = k.min(tail - 1 - j);
            while count < active {
                b.cx(carries[offset(count + 1) - 1], p);
                count += 1;
            }
            if j == 0 {
                b.cx(p, high[j]);
            } else {
                b.ccx(p, prop(j), high[j]);
                if j >= 2 { b.and_u(prop(j - 1), high[j - 1], prop(j)); }
            }
        }
        for r in 0..count { b.cx(carries[offset(r + 1) - 1], p); }
    }
    for &q in high { flip(b, q); }

    for col in &cols[..released] { b.play(col, false); }

    // Erase each column before writing it. All remaining controls lie
    // strictly below the destination, so inverse playback is valid too.
    for i in (lo..cut).rev() {
        if i > lo { b.play(&cols[i - lo - 1], true); }
        for row in lo..=top.min(i) {
            let j = i - row;
            if j > 0 { b.cx(carry(top - row, j), x[i]); }
            if let Some(&s) = a.get(j + 1) { b.cx(s, x[i]); }
        }
    }
}

// Keep only the carry at each block boundary. Interior ANDs are free
// again before the next block, including during the final tail update.
// Close from high to low so every comparison still has its incoming bit.
fn signed_row_sum(
    b: &mut B, sign: QubitId, mut cin: QubitId, body: &[QubitId], src: &[QubitId],
    tail: &[QubitId], h: QubitId, work: &[QubitId], dirty: &[QubitId],
) {
    let mut bank = work.to_vec();
    if !bank.contains(&h) { bank.push(h); }
    let mut blocks = Vec::new();
    let mut pos = 0;
    let mut free = &bank[..];
    let need = tail.len().saturating_sub(2);
    // With zero or one tail bit the top majority writes directly into
    // the result. A no-tail sum also discards the top carry.
    let direct = usize::from(tail.len() <= 1) + usize::from(tail.is_empty());
    for &q in body.iter().chain(tail) { b.cx(sign, q); }
    let stream = b.stage_words && b.is_recording() && super::lehmer_pl::slim_staged()
        && bank.len() >= 2 && bank.len() < body.len() + tail.len();
    let input = cin;
    if stream { b.begin(); }
    // inc_mixed covers 1 + ... + (free.len() - 1) prefix carries
    // without a dirty fallback after reserving one more boundary flag.
    while free.len() > 1 && free.len() * (free.len() - 1) / 2 >= need {
        let left = body.len() - pos;
        let excess = left.saturating_sub(free.len().saturating_sub(need) + direct);
        if excess == 0 { break; }
        // A boundary consumes one wire. Charge that wire to this block,
        // so that the high adder can use the entire remaining bank.
        let n = (excess + 1).min(free.len()).min(left);
        if n < 2 || (free.len() <= need && n <= 3) { break; }
        blocks.push(b.open_map_carry(&body[pos..pos+n], &src[pos..pos+n], cin, None, &free[..n]));
        cin = free[0];
        free = &free[1..];
        pos += n;
    }
    if pos == body.len() {
        super::frogdrop::inc_mixed(b, cin, tail, free, dirty);
    } else {
        let (&last, spare) = free.split_last().unwrap();
        let (anc, andc) = spare.split_at(tail.len().saturating_sub(1).min(spare.len()));
        add_tail_core(b, AddAction::Sum, cin, &body[pos..], &src[pos..], tail, last, anc, dirty, andc);
    }
    for id in blocks.into_iter().rev() { b.close_map_carry(id); }
    if stream {
        let undo = b.end();
        b.map_sum(super::pointadd_frogdrop::MapSum {
            x: [body, tail].concat(), src: src.to_vec(), input,
            bank: [bank[0], bank[1]], undo,
        });
    }
    for &q in body.iter().chain(tail) { b.cx(sign, q); }
}

// A positive prefix length denotes a hybrid block. Reserve this value
// for a folded block, whose size determines the entire carry layout.
const FOLDED: usize = usize::MAX;

// Exact 1D DP for total signed-row expected cost (in half-Toffolis = 2*expected_T) under
// wrap alignment grid `g`. Returns `(cost2, groups)` where each `groups[top]` is `(k, c_mbu)`.
fn signed_row_groups_cost(len: usize, width: usize, tail: usize, pool: usize, g: usize) -> (usize, Vec<(usize, usize)>) {
    plan_signed_rows(len, width, tail, pool, g, false)
}

// Price folded groups for the grid and both rotation loan decisions.
// The legacy layout estimator keeps the original group representation.
fn plan_signed_rows(len: usize, width: usize, tail: usize, pool: usize, g: usize, fold: bool) -> (usize, Vec<(usize, usize)>) {
    let mbu_blk_on = std::env::var("LEHMER_MBU_ROWBLOCK").map(|v| v != "0").unwrap_or(true);
    use std::cell::RefCell;
    use std::collections::BTreeMap;
    thread_local! {
        static SRG_CACHE: RefCell<BTreeMap<(usize, usize, usize, usize, usize, bool, bool), (usize, Vec<(usize, usize)>)>> =
            RefCell::new(BTreeMap::new());
    }
    let key = (len, width, tail, pool, g, mbu_blk_on, fold);
    if let Some(hit) = SRG_CACHE.with(|c| c.borrow().get(&key).cloned()) {
        return hit;
    }
    let mut dp = vec![0usize; len + 1];
    let mut groups = vec![(1usize, 0usize); len];
    let m = width.saturating_sub(2);
    for top in 0..len {
        let body_len = m.min(len - top - 1);
        let solo2 = if body_len == 0 {
            0
        } else {
            let tl_start = top + 1 + body_len;
            let tl_len = signed_wrap_end(len, width, tail, g, top).saturating_sub(tl_start);
            let need = tl_len.saturating_sub(2);
            let direct = usize::from(tl_len <= 1) + usize::from(tl_len == 0);
            let bank_len = pool + 2;
            let solo_mbu = if bank_len > 1 && bank_len * (bank_len - 1) / 2 >= need {
                body_len.saturating_sub(bank_len.saturating_sub(need) + direct)
            } else {
                0
            };
            2 * (body_len + tl_len.saturating_sub(1)) + solo_mbu
        };
        dp[top + 1] = dp[top] + solo2;
        if tail < 5 || top + width + 2 > len { continue; }
        let cut = top + width;
        let block_end = signed_wrap_end(len, width, tail, g, top);
        let high_len = block_end.saturating_sub(cut);
        if high_len < 2 { continue; }
        let max_k = if g <= 1 { (top + 1).min(tail - 1) } else { top + 1 };
        if fold {
            // A separate scan because the old planner exits as soon as
            // the uncompressed triangle and hybrid exceed the pool.
            for k in 3..=max_k.min((pool + 1) / width) {
                let lo = top + 1 - k;
                if signed_wrap_end(len, width, tail, g, lo) != block_end { break; }
                if let Some((_, cost)) = fold_plan(width, k, high_len, pool) {
                    let cand2 = dp[lo] + 2 * cost;
                    if cand2 < dp[top + 1] {
                        dp[top + 1] = cand2;
                        groups[top] = (k, FOLDED);
                    }
                }
            }
        }
        let mut off_k = 0usize;
        for k in 1..=max_k {
            off_k += width - 2 + k;
            if k < 2 { continue; }
            let lo = top + 1 - k;
            let all_shared = signed_wrap_end(len, width, tail, g, lo) == block_end;
            if g > 1 && !all_shared { break; }
            // Option A: standard non-MBU block (c_mbu = 0).
            if off_k <= pool {
                let max_cols = (width + k).saturating_sub(3);
                if let Some((_, high_and_rel)) = signed_block_release_plan(
                    high_len, k, max_cols, pool - off_k + 1, all_shared,
                ) {
                    let cand2 = dp[lo] + 2 * (off_k + high_and_rel);
                    if cand2 < dp[top + 1] {
                        dp[top + 1] = cand2;
                        groups[top] = (k, 0);
                    }
                }
            }
            // Option B: MBU-hybrid block (c_mbu >= 1, requires all_shared && width >= 3).
            if mbu_blk_on && all_shared && width >= 3 {
                // Bank condition: k * c_mbu <= k * (width - 1) + pool - off_k - k + 4
                let rhs = k * (width - 1) + pool + 4;
                if rhs < off_k + k {
                    if off_k > pool { break; }
                    continue;
                }
                let c_max = ((rhs - off_k - k) / k).min(width - 2);
                let c_min = (off_k + (k - 2)).saturating_sub(pool).max(0) + 1;
                if c_min > c_max {
                    if off_k > pool { break; }
                    continue;
                }
                let need = high_len.saturating_sub(2);
                let mut found_mbu = false;
                for c_mbu in c_min..=c_max {
                    let used_pool = off_k - (c_mbu - 1) + (k - 2);
                    debug_assert!(used_pool <= pool);
                    let spare_len = pool - used_pool;
                    if let Some((_, high_and_rel)) = signed_mbu_release_plan(
                        high_len, k, c_mbu, width, spare_len + 1,
                    ) {
                        found_mbu = true;
                        let cand2 = dp[lo] + 2 * (off_k + high_and_rel) + (c_mbu - 1);
                        if cand2 < dp[top + 1] {
                            dp[top + 1] = cand2;
                            groups[top] = (k, c_mbu);
                        }
                    }
                    if spare_len + 1 >= need { break; }
                }
                if !found_mbu && off_k > pool { break; }
            } else if off_k > pool {
                break;
            }
        }
    }
    let res = (dp[len], groups);
    SRG_CACHE.with(|c| {
        let mut m = c.borrow_mut();
        if m.len() < 16384 {
            m.insert(key, res.clone());
        }
    });
    res
}

#[cfg(test)]
fn signed_row_groups(len: usize, width: usize, tail: usize, pool: usize) -> Vec<usize> {
    signed_row_groups_cost(len, width, tail, pool, 1).1.into_iter().map(|(k, _)| k).collect()
}

fn signed_product_rows(
    b: &mut B, x: &[QubitId], a: &[QubitId], tail: usize, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    signed_product_rows_g(b, x, a, tail, 1, c0, h, pool, dirty);
}

// With A = a >> 1, the digits (2*x_i-1) add (2*x+1)*A to x.
// This leaves the final subtraction of A to the caller.
fn signed_product_rows_g(
    b: &mut B, x: &[QubitId], a: &[QubitId], tail: usize, g: usize, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    let m = a.len() - 2;
    let mut work = pool.to_vec();
    work.push(c0);
    let fold = super::lehmer_pl::staged_v4();
    let (_, groups) = plan_signed_rows(x.len(), a.len(), tail, pool.len(), g, fold);
    let mut end = x.len();
    while end != 0 {
        end -= 1;
        let (k, c_mbu) = groups[end];
        if k > 1 {
            if c_mbu == FOLDED {
                let stop = signed_wrap_end(x.len(), a.len(), tail, g, end);
                signed_row_fold(b, x, a, end, k, stop, c0, h, pool, dirty);
            } else if c_mbu > 0 {
                b.record_signed_row_block(x, a, end, k, tail, g, c_mbu, c0, h, pool, dirty);
            } else {
                signed_row_block(b, x, a, end, k, tail, g, c0, h, pool, dirty);
            }
            end -= k - 1;
            continue;
        }
        let (body, high) = x[end + 1..].split_at(m.min(x.len() - end - 1));
        if !body.is_empty() {
            let tl_end = signed_wrap_end(x.len(), a.len(), tail, g, end);
            let tl_len = tl_end.saturating_sub(end + 1 + body.len()).min(high.len());
            let tl = &high[..tl_len];
            b.x(x[end]);
            signed_row_sum(b, x[end], a[1], body, &a[2..2 + body.len()], tl, h, &work, dirty);
            b.x(x[end]);
        }
        b.cx(a[1], x[end]);
    }
}

/// Exact inverse of `mul_odd_signed`: `x <- x / a (mod 2^L)`.
pub fn div_odd_signed(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    tail: usize,
    g_one: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    mul_odd_signed(b, x, a, tail, g_one, c0, h, pool, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Gated `mul_odd_fast`: when `gate == Some(act)` and `act == 0`, exact NO-OP!
/// Uses `g_and` (1 clean qubit) for `x[i] & act`.
pub fn mul_odd_fast_g(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    gate: Option<QubitId>,
    tail: usize,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let l = x.len();
    let m = a.len().saturating_sub(1);
    if l < 2 || m == 0 { return; }
    // With full carry propagation we can gate only the digit signs and
    // the low bit of A = a >> 1. Let A' = 2*(a >> 2) + (act & a[1]).
    // Each row adds (2*(act & x_i)-1)*A' at shift i, including the low
    // XOR on x_i. Subtract A' once. When disabled the net update is
    // -2^l * A' = 0. A truncated tail would invalidate this cancellation.
    if m >= 2 && tail >= l && !pool.is_empty() && dirty.len() > l {
        let Some(act) = gate else {
            mul_odd_signed(b, x, a, l, g_and, c0, h, pool, dirty);
            return;
        };
        let (low, work) = pool.split_first().unwrap();
        b.and_c(act, a[1], *low);
        for i in (0..l).rev() {
            if i + 1 < l {
                let n = (m - 1).min(l - i - 1);
                let (body, tl) = x[i + 1..].split_at(n);
                let (anc, andc) = work.split_at(tl.len().saturating_sub(1).min(work.len()));
                b.and_c(act, x[i], g_and);
                b.x(g_and);
                b.cx(g_and, c0);
                b.cx(*low, c0);
                add_signed_tail(b, g_and, c0, body, &a[2..2 + n], tl, h, anc, dirty, andc);
                b.cx(*low, c0);
                b.cx(g_and, c0);
                b.x(g_and);
                b.and_u(act, x[i], g_and);
            }
            b.cx(*low, x[i]);
        }
        let mut correction = a[1..].to_vec();
        correction[0] = *low;
        add_unsigned(b, x, &correction, true, c0, h, work, dirty);
        b.and_u(act, a[1], *low);
        return;
    }
    for i in (0..l - 1).rev() {
        let lo = i + 1;
        let nm = m.min(l - lo);
        match gate {
            None => cadd_fast(b, x[i], &x[lo..], &a[1..1 + nm], tail, c0, h, pool, dirty),
            Some(act) => {
                b.and_c(x[i], act, g_and);
                cadd_fast(b, g_and, &x[lo..], &a[1..1 + nm], tail, c0, h, pool, dirty);
                b.and_u(x[i], act, g_and);
            }
        }
    }
}

pub fn div_odd_fast_g(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    gate: Option<QubitId>,
    tail: usize,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    mul_odd_fast_g(b, x, a, gate, tail, g_and, c0, h, pool, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Exact in-place multiply by an odd, short factor (bit zero implied).
/// Work from high blocks to low so each overflow is added to a finished suffix.
pub fn mul_odd_small_exact(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    gate: Option<QubitId>,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if x.len() < 2 || a.len() <= 1 { return; }
    let m = a.len().min(x.len()) - 1;
    // Column i has only min(i+1, m) active rows. Pack this triangular
    // prefix so its spare wires can help propagate the overflow.
    let offset = |i: usize| {
        let k = i.min(m);
        k * (k + 1) / 2 + (i - k) * m
    };
    // When gate is None, invert a[1..=m] in place instead of reserving m clean pool wires!
    let neg_need = if gate.is_some() { m } else { 0 };
    // The top block needs no overflow. Size both blocks by the actual
    // triangular carry count, reserving signs (only if gated) and the full overflow word.
    let width = (1..=x.len()).take_while(|&n| neg_need + offset(n - 1) <= pool.len()).count();
    let chunk = (1..=width).take_while(|&n| neg_need + m + 1 + offset(n + m) <= pool.len()).count();
    if x.len() > width && chunk < 4 {
        mul_odd_fast_g(b, x, a, gate, x.len(), g_and, c0, h, pool, dirty);
        return;
    }
    // Optimal exact 1D-DP chunk planner for mul_odd_small_exact (balances fewer chunks vs leaving
    // spare wires for add_unsigned(high, ovf) without releasing/rebuilding columns). When gate is
    // None, also compare against untruncated mul_odd_signed (g=1, tail=x.len()) and dispatch to
    // the cheaper exact kernel!
    let mut dp_chunks: Option<Vec<usize>> = None;
    if x.len() > width {
        use std::cell::RefCell;
        use std::collections::BTreeMap;
        thread_local! {
            static SMALL_EXACT_DP_CACHE: RefCell<BTreeMap<(usize, usize, usize, usize), (usize, Vec<usize>)>> =
                RefCell::new(BTreeMap::new());
        }
        let key = (x.len(), m, pool.len(), neg_need);
        let (small_est, chunks_vec) = SMALL_EXACT_DP_CACHE.with(|cache| {
            if let Some(hit) = cache.borrow().get(&key) {
                return hit.clone();
            }
            let add_c = |high_len: usize, ovf_len: usize, s: usize| -> usize {
                let tl = high_len.saturating_sub(ovf_len);
                let need = tl.saturating_sub(2);
                let used = tl.saturating_sub(1).min(s);
                let anc = used.min(need);
                let sp = used - anc;
                let andc = s - used;
                if anc < need {
                    let a_tail = anc + 1;
                    let tail_c = if a_tail * (a_tail + 1) / 2 >= need {
                        inc_blocks_tof(tl, a_tail)
                    } else {
                        let k = a_tail.min(tl.saturating_sub(1));
                        let mut best_t = k + if tl - k <= 1 { 0 } else { 4 * (tl - k) };
                        for kk in 0..=k {
                            let suf = tl - kk;
                            let cn = super::frogdrop::conditional_inc_need(suf);
                            if cn <= a_tail - kk {
                                best_t = best_t.min(kk + super::frogdrop::conditional_inc_cost(suf));
                            }
                        }
                        best_t
                    };
                    2 * ovf_len + tail_c
                } else {
                    let tail_c = tl.saturating_sub(1);
                    let a_body = andc + sp + 1;
                    let body_c = if a_body >= ovf_len {
                        ovf_len
                    } else if a_body > 0 {
                        ovf_len + 2 * (ovf_len - a_body)
                    } else {
                        2 * ovf_len
                    };
                    body_c + tail_c
                }
            };
            let block_est = |n_est: usize, high_len: usize| -> Option<usize> {
                let ovf_len = (m + 1).min(high_len);
                let last_est = n_est + ovf_len - 1;
                let carries_est = offset(last_est);
                if neg_need + ovf_len + carries_est > pool.len() { return None; }
                let spare_est = pool.len() - neg_need - ovf_len - carries_est;
                if ovf_len == 0 { return Some(carries_est); }
                let mut best_c = add_c(high_len, ovf_len, spare_est);
                for r in 1..=last_est {
                    let rel = offset(r);
                    let c = rel + add_c(high_len, ovf_len, spare_est + rel);
                    if c < best_c { best_c = c; }
                    if spare_est + rel >= high_len { break; }
                }
                Some(carries_est + best_c)
            };
            let mut dp_sm = vec![usize::MAX; x.len() + 1];
            let mut prev_sm = vec![0usize; x.len() + 1];
            dp_sm[0] = 0;
            for hi in 1..=x.len() {
                for n_est in 1..=hi.min(width) {
                    let prev_hi = hi - n_est;
                    if dp_sm[prev_hi] == usize::MAX { continue; }
                    let Some(bc) = block_est(n_est, prev_hi) else { break; };
                    let cand = dp_sm[prev_hi] + bc;
                    if cand < dp_sm[hi] {
                        dp_sm[hi] = cand;
                        prev_sm[hi] = n_est;
                    }
                }
            }
            let est = dp_sm[x.len()];
            let mut v = Vec::new();
            if est < usize::MAX {
                let mut cur = x.len();
                while cur > 0 {
                    let n_est = prev_sm[cur];
                    v.push(n_est);
                    cur -= n_est;
                }
            }
            cache.borrow_mut().insert(key, (est, v.clone()));
            (est, v)
        });
        if gate.is_none() && a.len() >= 3 && dirty.len() > x.len() {
            let signed_est = signed_row_groups_cost(x.len(), a.len(), x.len(), pool.len(), 1).0 / 2 + x.len() - 1;
            if signed_est < small_est {
                mul_odd_signed(b, x, a, x.len(), g_and, c0, h, pool, dirty);
                return;
            }
        }
        if !chunks_vec.is_empty() {
            dp_chunks = Some(chunks_vec);
        }
    }

    // A = 2^m + sum_j (2*d_j - 1) * 2^j, d_j = gate & a[j+1].
    // When disabled all digits are negative, giving A=1 exactly.
    let (neg, work): (&[QubitId], &[QubitId]) = if gate.is_some() {
        pool.split_at(m)
    } else {
        (&a[1..=m], pool)
    };
    b.begin();
    if let Some(g) = gate {
        for (&q, &aj) in neg.iter().zip(&a[1..=m]) {
            b.and_c(g, aj, q);
            b.x(q);
        }
    } else {
        for &aj in neg { b.x(aj); }
    }
    let signs = b.end();
    b.play(&signs, false);

    // Put a partial block at the top. Every later overflow then traverses
    // the shortest possible high suffix for this number of blocks.
    let first = if width >= x.len() { x.len() } else {
        x.len() - (x.len() - width).div_ceil(chunk) * chunk
    };
    let mut pos = x.len();
    while pos > 0 {
        let high = &x[pos..];
        let step_n = if let Some(ref mut ch) = dp_chunks {
            ch.pop().unwrap()
        } else if high.is_empty() {
            first
        } else {
            chunk
        };
        let lo = pos - step_n;
        let block = &x[lo..pos];
        let n = block.len();
        let (ovf, rest) = work.split_at((m + 1).min(high.len()));
        let last = n + ovf.len() - 1;
        let (carries, spare) = rest.split_at(offset(last));

        // Add signed rows from shift m-1 down to 0, one column at a time.
        // Store C = physical carry XOR neg, so C starts at zero in every row.
        // For partial sum bit P and source X:
        //   C_next = C XOR ((P XOR C XOR neg) AND (X XOR C))
        //   P_next = P XOR X XOR C.
        // The latter is linear and includes the original x[i] exactly once.
        let bit = |i: usize, j: usize| i.checked_sub(j).and_then(|k| block.get(k)).copied();
        let sum = |b: &mut B, i: usize, dst: QubitId| {
            for j in 0..=m {
                if let Some(q) = bit(i, j) {
                    if q != dst { b.cx(q, dst); }
                }
                if j < m && i > j { b.cx(carries[offset(i - 1) + j], dst); }
            }
        };
        let column = |b: &mut B, i: usize| {
            if let Some(q) = bit(i, m) { b.cx(q, c0); }
            for j in (0..m.min(i + 1)).rev() {
                let out = carries[offset(i) + j];
                if i > j {
                    let c = carries[offset(i - 1) + j];
                    b.cx(c, c0);
                    b.cx(c, h);
                }
                if let Some(q) = bit(i, j) { b.cx(q, h); }
                b.cx(neg[j], c0);
                b.and_c(c0, h, out);
                b.cx(neg[j], c0);
                if i > j {
                    let c = carries[offset(i - 1) + j];
                    b.cx(c, out);
                    b.cx(c, h);
                }
                if let Some(q) = bit(i, j) {
                    b.cx(q, h);
                    b.cx(q, c0);
                }
            }
            sum(b, i, c0);
        };

        let mut columns = Vec::with_capacity(last);
        for i in 0..last {
            b.begin();
            column(b, i);
            let rec = b.end();
            b.play(&rec, false);
            columns.push(rec);
        }
        if !ovf.is_empty() {
            for (k, &q) in ovf.iter().enumerate() { sum(b, n + k, q); }
            // Partial low-column release: columns 0..r hold only offset(r) = 1+2+...+r carries,
            // so releasing a cheap triangular prefix gives add_unsigned enough clean wires to
            // avoid inc_dirty_free / conditional_inc without paying to rebuild all columns.
            let bn = ovf.len();
            let tl = high.len().saturating_sub(bn);
            let add_cost = |s: usize| -> usize {
                let need = tl.saturating_sub(2);
                let used = tl.saturating_sub(1).min(s);
                let anc = used.min(need);
                let sp = used - anc;
                let andc = s - used;
                if anc < need {
                    let a_tail = anc + 1;
                    let tail_c = if a_tail * (a_tail + 1) / 2 >= need {
                        inc_blocks_tof(tl, a_tail)
                    } else {
                        let k = a_tail.min(tl.saturating_sub(1));
                        let old_c = k + if tl - k <= 1 { 0 } else { 4 * (tl - k) };
                        let mut best_t = old_c;
                        for kk in 0..=k {
                            let suf = tl - kk;
                            let cn = super::frogdrop::conditional_inc_need(suf);
                            if cn <= a_tail - kk {
                                best_t = best_t.min(kk + super::frogdrop::conditional_inc_cost(suf));
                            }
                        }
                        best_t
                    };
                    2 * bn + tail_c
                } else {
                    let tail_c = tl.saturating_sub(1);
                    let a_body = andc + sp + 1;
                    let body_c = if a_body >= bn {
                        bn
                    } else if a_body > 0 {
                        bn + 2 * (bn - a_body)
                    } else {
                        2 * bn
                    };
                    body_c + tail_c
                }
            };
            let mut best_r = 0usize;
            let mut best_c = add_cost(spare.len());
            for r in 1..=last {
                let rel = offset(r);
                let c = rel + add_cost(spare.len() + rel);
                if c < best_c {
                    best_c = c;
                    best_r = r;
                }
                if spare.len() + rel >= high.len() { break; }
            }
            if best_r > 0 {
                for rec in columns[..best_r].iter().rev() { b.play(rec, true); }
                let scratch = [spare, &carries[..offset(best_r)]].concat();
                add_unsigned(b, high, ovf, false, c0, h, &scratch, dirty);
                for rec in &columns[..best_r] { b.play(rec, false); }
            } else {
                add_unsigned(b, high, ovf, false, c0, h, spare, dirty);
            }
            for (k, &q) in ovf.iter().enumerate() { sum(b, n + k, q); }
            for rec in columns[n..].iter().rev() { b.play(rec, true); }
        }
        // Descending order leaves every source for column i intact until
        // its ANDs are erased. Earlier columns never read bit i.
        for i in (0..n).rev() {
            if let Some(rec) = columns.get(i) { b.play(rec, true); }
            sum(b, i, block[i]);
        }
        pos = lo;
    }
    b.play(&signs, true);
}

/// Exact inverse of `mul_odd_small_exact`: `x <- x / a (mod 2^L)`.
pub fn div_odd_small_exact(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    gate: Option<QubitId>,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    mul_odd_small_exact(b, x, a, gate, g_and, c0, h, pool, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Gated `cp_minus_fast`: when `act == 0`, exact NO-OP!
pub fn cp_minus_fast_g(
    b: &mut B,
    z: &[QubitId],
    c: &[QubitId],
    m_par: QubitId,
    act: QubitId,
    tail: usize,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let mut neg_dirty = dirty.to_vec();
    if neg_dirty.len() < z.len() + 2 {
        neg_dirty.extend_from_slice(pool);
    }
    // 1. z <- -z iff act == 1
    neg_with_pool(b, z, act, pool, &neg_dirty);
    add_cp_terms(b, z, c, act, tail, c0, h, pool, dirty);
    // 3. Negate z iff act == 1 && m_par == 0 (identically 0 when m_par == act; or !m_par when g_and == m_par)
    if m_par != act {
        b.x(m_par);
        if g_and == m_par {
            neg_with_pool(b, z, m_par, pool, &neg_dirty);
        } else {
            b.and_c(act, m_par, g_and);
            neg_with_pool(b, z, g_and, pool, &neg_dirty);
            b.and_u(act, m_par, g_and);
        }
        b.x(m_par);
    }
}

/// Number of clean wires to hold every carry plus a constant one.
/// The last column discards its overflow. Summation needs one AND
/// per pair after the first input, including a possible half adder.
fn sparse_977_need(w: usize) -> usize {
    sparse_977_carries(w, false)
}

fn sparse_977_carries(w: usize, subtract_bit: bool) -> usize {
    let mut need = 1;
    let mut incoming = 0;
    for i in 0..w + 9 {
        let positive = [0, 4, 10].into_iter().filter(|&s| s <= i && i < s + w).count();
        let bits = incoming + positive + usize::from(i >= 6) + usize::from(i == 6)
            + usize::from(subtract_bit && i < 6);
        incoming = bits / 2;
        need += incoming;
    }
    need
}

/// Prepare 977*u in a fresh w+10 bit target, keeping carries for MBU.
/// Use +u +16u +1024u + (NOT u + 1)*64, complementing through the
/// top of the retained word. Each column consumes all of its inputs
/// and leaves its parity in dst. The high overflow is immaterial as
/// the exact nonnegative answer is strictly below 2^(w+10).
fn sparse_977(b: &mut B, u: &[QubitId], dst: &[QubitId], scratch: &[QubitId]) {
    sparse_977_minus(b, u, None, dst, scratch);
}

// Compute 977*u - bit. In the negative partial product, replace the
// correction 64 by (64 - bit), encoded as six copies of bit and !bit at
// position six. The caller ensures bit=1 implies u>0.
fn sparse_977_minus(
    b: &mut B, u: &[QubitId], bit: Option<QubitId>, dst: &[QubitId], scratch: &[QubitId],
) {
    debug_assert_eq!(dst.len(), u.len() + 10);
    let (&one, mut bank) = scratch.split_first().unwrap();
    b.x(one);
    let mut bits = Vec::with_capacity(8);
    for (i, &sum) in dst.iter().enumerate() {
        for shift in [0, 4, 10] {
            if i >= shift && i - shift < u.len() { bits.push(u[i - shift]); }
        }
        if let Some(q) = bit {
            if i == 6 { b.x(q); }
            if i <= 6 { bits.push(q); }
        } else if i == 6 {
            bits.push(one);
        }
        let neg = i.checked_sub(6).and_then(|j| u.get(j)).copied();
        if let Some(q) = neg { b.x(q); }
        if i >= 6 { bits.push(neg.unwrap_or(one)); }
        let count = if i + 1 == dst.len() { 0 } else { bits.len() / 2 };
        let (next, rest) = bank.split_at(count);
        bank = rest;
        super::arith::compress_column(b, &bits, sum, next);
        if i == 6 {
            if let Some(q) = bit { b.x(q); }
        }
        if let Some(q) = neg { b.x(q); }
        bits.clear();
        bits.extend_from_slice(next);
    }
    b.x(one);
    debug_assert!(bank.is_empty());
}

fn add_cp_terms(
    b: &mut B, z: &[QubitId], c: &[QubitId], act: QubitId, tail: usize, c0: QubitId,
    h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let l = z.len();
    if c.is_empty() {
        let mut cd = dirty.to_vec();
        if cd.len() < l + 3 {
            cd.extend_from_slice(pool);
        }
        add_const_u64(b, z, (1u64 << 32) + 977, Some(act), true, &cd);
        if l > 256 {
            add_const_u64(b, &z[256..], 1, Some(act), false, &cd);
        }
        return;
    }
    let bw = c.len();
    // Fused 977 * (act & c) + uncontrolled sh=32/256 additions (cuts 5 controlled adds to 2 uncontrolled + tiny 977 prep!).
    // 977 = 17 + 1024 - 64: t_buf (bw+11 bits) stays strictly in [0, 2^(bw+11)), and 977*c < 2^(bw+10) restores bit bw+10 to 0.
    let t_len = bw + 10;
    if bw >= 1 && bw <= 24 && l >= t_len + 1 && pool.len() >= 2 * bw + 13 {
        let (g_buf, rest) = pool.split_at(bw);
        let (t_buf, work) = rest.split_at(t_len + 1);
        for (&ci, &gi) in c.iter().zip(g_buf) {
            if ci == act { b.cx(act, gi); } else { b.and_c(act, ci, gi); }
        }
        let fuse_c = bw <= 22 && l > 32 && work.len() + 1 >= (32 - t_len) + 32 + bw + tail;
        if !fuse_c {
            let work_hi = [t_buf, work].concat();
            if 256 < l {
                let end = (256 + bw + tail).min(l);
                add_unsigned(b, &z[256..end], g_buf, false, c0, h, &work_hi, dirty);
            }
            if 32 < l {
                let end = (32 + bw + tail).min(l);
                add_unsigned(b, &z[32..end], g_buf, true, c0, h, &work_hi, dirty);
            }
        } else if 256 < l {
            let work_hi = [t_buf, work].concat();
            let end = (256 + bw + tail).min(l);
            add_unsigned(b, &z[256..end], g_buf, false, c0, h, &work_hi, dirty);
        }
        // Retain compressor carries only if the accumulator can still
        // run at one AND per bit with the original fusion decision.
        let need = sparse_977_need(bw);
        let add_space = if fuse_c { 32 - t_len + 32 + bw + tail } else { t_len + tail };
        let compress = super::lehmer_pl::staged_v4() && bw > 1 && work.len() >= need + add_space;
        let (heap, work) = work.split_at(if compress { need } else { 0 });
        b.begin();
        if compress {
            sparse_977(b, g_buf, &t_buf[..t_len], heap);
        } else if bw == 1 {
            for &bit in &[0usize, 4, 6, 7, 8, 9] { b.cx(g_buf[0], t_buf[bit]); }
        } else {
            // 17 * g_buf < 2^(bw + 5)
            for i in 0..bw { b.cx(g_buf[i], t_buf[i]); }
            add_unsigned(b, &t_buf[4..bw + 5], g_buf, false, c0, h, work, dirty);
            // + 1024 * g_buf < 2^(bw + 11) (for bw <= 5, t_buf[10..] is identically zero!)
            if bw <= 5 {
                for i in 0..bw { b.cx(g_buf[i], t_buf[10 + i]); }
            } else {
                add_unsigned(b, &t_buf[10..t_len + 1], g_buf, false, c0, h, work, dirty);
            }
            // - 64 * g_buf = 977 * g_buf < 2^(bw + 10) (t_buf[t_len] returns to |0>!)
            add_unsigned(b, &t_buf[6..t_len + 1], g_buf, true, c0, h, work, dirty);
        }
        let prep = b.end_carry_pair();
        b.play(&prep, false);
        if fuse_c {
            let gap = 32 - t_len;
            let work_all = [&t_buf[t_len..], work].concat();
            let (zero_gap, work_z) = work_all.split_at(gap);
            let mut comb = Vec::with_capacity(32 + bw);
            comb.extend_from_slice(&t_buf[..t_len]);
            comb.extend_from_slice(zero_gap);
            comb.extend_from_slice(g_buf);
            let end = (32 + bw + tail).min(l);
            add_unsigned(b, &z[..end], &comb, true, c0, h, work_z, dirty);
        } else {
            let end = (t_len + tail).min(l);
            let work_z = [&t_buf[t_len..], work].concat();
            add_unsigned(b, &z[..end], &t_buf[..t_len], true, c0, h, &work_z, dirty);
        }
        b.play(&prep, true);
        for (&ci, &gi) in c.iter().zip(g_buf).rev() {
            if ci == act { b.cx(act, gi); } else { b.and_u(act, ci, gi); }
        }
        return;
    }
    let terms: [(usize, bool); 6] = [
        (256, false),
        (32, true),
        (10, true),
        (6, false),
        (4, true),
        (0, true),
    ];
    for &(sh, is_sub) in &terms {
        if sh < l {
            if is_sub {
                csub_fast(b, act, &z[sh..], c, tail, c0, h, pool, dirty);
            } else {
                cadd_fast(b, act, &z[sh..], c, tail, c0, h, pool, dirty);
            }
        }
    }
}

// Compute (-1)^neg * (rows(z) - A). Inverting this same recording
// first conditionally negates, then divides. The two map negations
// therefore cost just the complement CNOTs and the correction's carry-in.
fn rot_pairs(n: usize, amt_len: usize) -> usize {
    if n < 2 { return 0; }
    let k = if n.is_power_of_two() {
        amt_len.min(n.trailing_zeros() as usize)
    } else {
        amt_len
    };
    if k == 0 { return 0; }
    let mut total = 0usize;
    for j in 0..=k {
        let weight = 1usize.checked_shl(j as u32)
            .unwrap_or_else(|| n + (0..j).fold(1, |w, _| 2 * w % n));
        if weight <= 1 {
            total += n / 2;
        } else {
            let split = (n - (weight - 1) % n) % n;
            total += split / 2 + (n - split) / 2;
        }
    }
    total
}

fn rot_pairs_discard(n: usize, amt_len: usize, discard: usize) -> usize {
    if n < 2 || discard >= n { return 0; }
    let k = if n.is_power_of_two() {
        amt_len.min(n.trailing_zeros() as usize)
    } else {
        amt_len
    };
    if k == 0 { return 0; }
    let mut total = 0usize;
    for j in 0..=k {
        let weight = 1usize.checked_shl(j as u32)
            .unwrap_or_else(|| n + (0..j).fold(1, |w, _| 2 * w % n));
        if weight <= discard + 1 {
            total += (n - (discard + 1 - weight)) / 2;
        } else {
            let split = (n - (weight - discard - 1) % n) % n;
            total += split / 2 + (n - split) / 2;
        }
    }
    total
}

fn map_product_correction(
    b: &mut B, z: &[QubitId], a: &[QubitId], neg: Option<QubitId>, c0: QubitId,
    h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let n = z.len().min(a.len() - 1);
    let (body, tl) = z.split_at(n);
    let (anc, andc) = pool.split_at(pool.len().min(tl.len().saturating_sub(1)));
    // For P = rows(z), ~(~P + A) = P - A, and ~P + A + 1 = A - P.
    for &q in z { b.x(q); }
    if let Some(ng) = neg { b.cx(ng, c0); }
    add_tail_core(b, AddAction::Sum, c0, body, &a[1..=n], tl, h, anc, dirty, andc);
    if let Some(ng) = neg { b.cx(ng, c0); }
    for &q in z {
        b.x(q);
        if let Some(ng) = neg { b.cx(ng, q); }
    }
}

/// Gated `map_cp_fast`: exact NO-OP when `act == 0`!
/// Uses UNGATED `mul_odd_signed` + `div_odd_signed` (1.0 T/bit on `andc`!) with `cswap(!act, x_new, y)` when `x_new.len() == y.len()`!
pub fn map_cp_fast_g(
    b: &mut B,
    z: &[QubitId],
    x_new: &[QubitId],
    y: &[QubitId],
    c: &[QubitId],
    m_par: QubitId,
    act: QubitId,
    emax: usize,
    tail: usize,
    ez: &[QubitId],
    tmp: QubitId,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    map_cp_bounded(b, z, x_new, y, y.len(), c, m_par, act, emax, tail,
                   ez, tmp, g_and, c0, h, pool, dirty);
}

pub fn map_cp_uncond_g(
    b: &mut B,
    z: &[QubitId],
    x_new: &[QubitId],
    y: &[QubitId],
    c: &[QubitId],
    m_par: QubitId,
    act: QubitId,
    emax: usize,
    tail: usize,
    ez: &[QubitId],
    tmp: QubitId,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    map_cp_bounded_impl(b, z, x_new, y, y.len(), c, m_par, act, None, true, emax, tail,
                        ez, tmp, g_and, c0, h, pool, dirty);
}

/// Activation/parity mode for `map_cp_zero_ez` (replaces 4-Q `ez` + 1-Q sign bit with 1-Q `eq_e`, saving `-4 Q`!).
#[derive(Clone, Copy)]
pub(super) enum ZeroEzAct {
    /// Unconditional `z <- (p - z * x_new) / y` (SWITCH Step 3.1).
    AlwaysPMinus,
    /// Gated on `act`: `z <- (-1)^{!m_par} * (p - z * x_new) / y` when `act == 1`, exact NO-OP when `act == 0`.
    /// Caller certifies either `m_par == act` (SWITCH Step 3.3) or `(!m_par) => act` (`H_inv` B == 1).
    Single { act: QubitId, m_par: QubitId },
    /// 4-state compressed `(step0_ok, m_p, e_bit)` -> `(a_bit, m_par = !m_p)` with `act = 1 ^ (!a_bit & m_par)` (`H_pl` B == 1).
    Compressed { a_bit: QubitId, m_par: QubitId },
}

/// Controlled cyclic left-shift of `v` by constant `sh` (`0 < sh < v.len()`) using 3 reversals (0 ancillas!).
fn crot_left_const(b: &mut B, ctl: QubitId, v: &[QubitId], sh: usize) {
    let n = v.len();
    if sh == 0 || sh >= n { return; }
    let rev_slice = |b: &mut B, sl: &[QubitId]| {
        let len = sl.len();
        for i in 0..(len / 2) {
            let (x, y) = (sl[i], sl[len - 1 - i]);
            b.cx(y, x);
            b.ccx(ctl, x, y);
            b.cx(y, x);
        }
    };
    rev_slice(b, &v[..n - sh]);
    rev_slice(b, &v[n - sh..]);
    rev_slice(b, v);
}

/// Multiply by a on inputs whose product shift does not wrap. The first
/// set bit in a doubles as a delimiter. For a = 0^e 1 A (LSB first),
/// reverse just A. Reading the result backwards gives A 1 0^e, i.e.
/// the odd multiplier's nonconstant bits with one extra high 1.
/// This replaces a complete triangular multiplication per valuation
/// with a single one and a short high-limb correction.
///
/// If a's MSB is the enable, it is known set whenever we multiply.
/// Keep it fixed and let the delimiter stand in for that bit instead.
/// The low lo bits may be part of z, so never read or modify them.
fn delimiter_mul(
    b: &mut B, z: &[QubitId], a: &[QubitId], enable: Option<QubitId>,
    lo: usize, hi: usize, row: QubitId, dirty: &[QubitId],
) {
    delimiter_rows(b, z, a, enable, lo, hi, row, dirty, None);
}

fn delimiter_rows(
    b: &mut B, z: &[QubitId], a: &[QubitId], enable: Option<QubitId>,
    lo: usize, hi: usize, row: QubitId, dirty: &[QubitId], spare: Option<QubitId>,
) {
    use super::mask::mcx_dirty;
    let implicit_top = enable == a.last().copied();
    let n = a.len();
    let end = n - usize::from(implicit_top);
    let extra = z.len().saturating_sub(n);
    assert!(hi < end && extra + hi < n);
    let select = |b: &mut B, e: usize| {
        let mut cc = vec![a[e]];
        cc.extend(enable);
        for &v in &a[lo..e] { b.x(v); cc.push(v); }
        mcx_dirty(b, &cc, row, dirty);
        for &v in &a[lo..e] { b.x(v); }
    };
    let reverse = |b: &mut B, e: usize| {
        let bits = &a[e+1..end];
        for (&u, &v) in bits.iter().zip(bits.iter().rev()).take(bits.len()/2) {
            b.cx(v,u);
            b.ccx(row,u,v);
            b.cx(v,u);
        }
    };
    for e in lo..=hi {
        select(b,e);
        if e > 0 { crot_left_const(b,row,z,e); }
        reverse(b,e);
        select(b,e);
    }
    let src: Vec<_> = a[lo..end].iter().rev().copied().collect();
    let rows = |b: &mut B, range: std::ops::Range<usize>| {
        for i in range.rev() {
            if let Some(g) = enable { b.ccx(g,z[i],row); } else { b.cx(z[i],row); }
            cadd_zero_c0(b,row,&z[i+1..],&src,dirty);
            if let Some(g) = enable { b.ccx(g,z[i],row); } else { b.cx(z[i],row); }
        }
    };
    let use_zeiche = std::env::var("NC90_ZEICHE_REIHE").map(|v| v != "0").unwrap_or(true);
    // Zeiche-Reihe: 1-ancilla negated-half-signed gated odd multiplication on z[start..] (2n/row vs 3n/row!).
    // Exact identity: A = 1 + 2*src_0 + 4*src_hi = (-1)^src_0 * (1 + 4*(src_0 ? ~src_hi : src_hi)) mod 2^W.
    let zeiche_rows = |b: &mut B, start: usize| {
        let z_hi = &z[start..];
        let w = z_hi.len();
        if w < 3 || src.len() < w - 1 {
            rows(b, start..z.len() - 1);
            return;
        }
        let src_0 = src[0];
        let src_hi = &src[1..1 + (w - 2)];
        for &q in src_hi { b.cx(src_0, q); }
        for i in (0..w - 2).rev() {
            if let Some(g) = enable {
                b.and_c(g, z_hi[i], row);
                for &q in &z_hi[i + 1..] { b.cx(row, q); }
                super::lehmer_pl::add_zero_c0(b, &z_hi[i + 1..], src_hi, true, dirty);
                for &q in &z_hi[i + 1..] { b.cx(row, q); }
                b.and_u(g, z_hi[i], row);
            } else {
                for &q in &z_hi[i + 1..] { b.cx(z_hi[i], q); }
                super::lehmer_pl::add_zero_c0(b, &z_hi[i + 1..], src_hi, true, dirty);
                for &q in &z_hi[i + 1..] { b.cx(z_hi[i], q); }
            }
        }
        super::lehmer_pl::add_zero_c0(b, &z_hi[1..], src_hi, true, dirty);
        b.cx(src_hi[0], z_hi[w - 1]);
        for &q in src_hi { b.cx(src_0, q); }
        if let Some(g) = enable {
            b.and_c(g, src_0, row);
            neg_mod2k(b, z_hi, Some(row), dirty);
            b.and_u(g, src_0, row);
        } else {
            neg_mod2k(b, z_hi, Some(src_0), dirty);
        }
    };
    let use_zeiche_low = std::env::var("NC90_ZEICHE_LOW").map(|v| v != "0").unwrap_or(true);
    // Zeiche-Reihe Low: exact signed-half low-row multiplier for z[0..split] (2n/row vs 3n/row).
    // Uses A = (-1)^src_0 * (1 + 4*M - src_0*2^(s+1)) mod 2^L with M = src_0 ? ~src_hi : src_hi.
    let zeiche_low = |b: &mut B, split: usize| {
        if split == 0 { return; }
        let s = src.len();
        let l = z.len();
        if !use_zeiche_low || !use_zeiche || s < 2 || split > s + 1 || split >= l
            || dirty.len() < l.saturating_sub(s - 1)
        {
            rows(b, 0..split);
            return;
        }
        let src_0 = src[0];
        let src_hi = &src[1..];
        let apply_neg_and_hi = |b: &mut B, do_hi: bool| {
            if let Some(g) = enable {
                b.and_c(g, src_0, row);
                neg_mod2k(b, if do_hi { &z[split..] } else { z }, Some(row), dirty);
                if do_hi && s + 1 < l {
                    csub_zero_c0(b, row, &z[s + 1..], &z[..split], dirty);
                }
                b.and_u(g, src_0, row);
            } else {
                neg_mod2k(b, if do_hi { &z[split..] } else { z }, Some(src_0), dirty);
                if do_hi && s + 1 < l {
                    csub_zero_c0(b, src_0, &z[s + 1..], &z[..split], dirty);
                }
            }
        };
        apply_neg_and_hi(b, true);
        for &q in src_hi { b.cx(src_0, q); }
        for i in (0..split).rev() {
            if let Some(g) = enable {
                b.and_c(g, z[i], row);
                for &q in &z[i + 1..] { b.cx(row, q); }
                super::lehmer_pl::add_zero_c0(b, &z[i + 1..], src_hi, true, dirty);
                for &q in &z[i + 1..] { b.cx(row, q); }
                b.and_u(g, z[i], row);
            } else {
                for &q in &z[i + 1..] { b.cx(z[i], q); }
                super::lehmer_pl::add_zero_c0(b, &z[i + 1..], src_hi, true, dirty);
                for &q in &z[i + 1..] { b.cx(z[i], q); }
            }
        }
        if split + 1 < l {
            super::lehmer_pl::add_zero_c0(b, &z[split + 1..], src_hi, false, dirty);
        }
        super::lehmer_pl::add_zero_c0(b, &z[1..], src_hi, true, dirty);
        for &q in src_hi { b.cx(src_0, q); }
        apply_neg_and_hi(b, false);
    };
    if let Some(carry) = spare {
        // On a disabled column both factors are identical, so the
        // two unconditional high products cancel. A possible implicit
        // leading one does not enter either source. The low rows stay
        // controlled to protect the input of the delimiter correction.
        let split = z.len().saturating_sub(end) + hi;
        let high = &z[split..];
        let odd = [&[row][..], &src].concat(); // bit zero is implicit
        mul_odd_signed(b, high, &odd, high.len(), row, carry, row, &[], dirty);
        if !implicit_top && extra > 0 {
            for e in lo..=hi {
                select(b,e);
                csub_zero_c0(b,row,&z[n..],&z[e..e+extra],dirty);
                select(b,e);
            }
        }
        zeiche_low(b, split);
    } else if !implicit_top && extra > 0 {
        // The spurious term is 2^(n-e) * (z_original << e).
        // Once the high rows have been consumed their output can be
        // corrected directly. The low source bits are still untouched.
        let split = extra + hi;
        if use_zeiche {
            zeiche_rows(b, split);
        } else {
            rows(b,split..z.len()-1);
        }
        for e in lo..=hi {
            select(b,e);
            csub_zero_c0(b,row,&z[n..],&z[e..e+extra],dirty);
            select(b,e);
        }
        zeiche_low(b, split);
    } else if use_zeiche {
        let split_z = z.len().saturating_sub(src.len() + 1);
        zeiche_rows(b, split_z);
        if split_z > 0 { zeiche_low(b, split_z); }
    } else {
        rows(b,0..z.len()-1);
    }
    for e in (lo..=hi).rev() {
        select(b,e);
        reverse(b,e);
        select(b,e);
    }
}

/// Extra precision for (p - x*z)/y at the narrowest widths. The two
/// factors cannot both be even, since p is odd. If one is divisible by
/// 16 its four low wires can temporarily extend z, with the shift by
/// four folded into the cyclic rotation. Outside that branch those
/// wires are dirty, so every operation on z must be controlled.
pub(super) fn map_cp_chart(
    b: &mut B, z: &[QubitId], x: &[QubitId], y: &[QubitId],
    gate: Option<(QubitId, QubitId)>, limit: usize, flag: QubitId, row: QubitId,
    dirty: &[QubitId],
) {
    map_cp_chart_width::<4>(b,z,x,y,gate,limit,flag,row,dirty);
}

pub(super) fn map_cp_chart_width<const K: usize>(
    b: &mut B,
    z: &[QubitId],
    x: &[QubitId],
    y: &[QubitId],
    gate: Option<(QubitId, QubitId)>,
    limit: usize,
    flag: QubitId,
    row: QubitId,
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    assert!(z.len() < 256 && x.len() > limit && y.len() > limit);
    // K = 0 selects four-bit bands. Otherwise there are two bands.
    // On the very narrow midpoint the dividend can itself use
    // most of the padding. Divide the valuation range into bands.
    // At e >= lo, the low lo factor wires are clear and extend z.
    let stride = if K == 0 { 4 } else { K };
    let select = |b: &mut B, case: usize, lo: usize, hi: usize| {
        if case == 0 {
            if let Some((act, _)) = gate {
                b.cx(act, flag);
            } else {
                b.x(flag);
            }
        }
        for (i, a) in [x, y].into_iter().enumerate() {
            if case != 0 && case != i + 1 {
                continue;
            }
            let mut toggle = |n: usize| {
                let mut cc = a[..n].to_vec();
                for &v in &a[..n] {
                    b.x(v);
                }
                if let Some((act, _)) = gate {
                    cc.push(act);
                }
                mcx_dirty(b, &cc, flag, dirty);
                for &v in &a[..n] {
                    b.x(v);
                }
            };
            if case == 0 {
                toggle(stride);
            } else {
                toggle(lo);
                if hi < limit {
                    toggle(hi + 1);
                }
            }
        }
    };
    let mut bands = vec![(0, 0, stride - 1)];
    for lo in (stride..=limit).step_by(if K == 0 { stride } else { limit + 1 }) {
        let hi = if K == 0 { limit.min(lo + stride - 1) } else { limit };
        bands.extend([(1, lo, hi), (2, lo, hi)]);
    }
    for (case, lo, hi) in bands {
        select(b, case, lo, hi);
        let mut ext = z.to_vec();
        if case == 1 {
            ext.extend_from_slice(&x[..lo]);
        }
        if case == 2 {
            ext.extend_from_slice(&y[..lo]);
        }
        let mul = |b: &mut B, a: &[QubitId], side: usize| {
            let (lo, hi) = if case == 0 || case == side { (lo, hi) } else { (0, 0) };
            delimiter_mul(b, &ext, a, Some(flag), lo, hi, row, dirty);
        };
        mul(b, x, 1);
        neg_mod2k(b, &ext, Some(flag), dirty);
        add_const_u64(b, &ext, (1u64 << 32) + 977, Some(flag), true, dirty);
        if let Some((act, par)) = gate {
            if act != par {
                b.x(par);
                b.ccx(flag, par, row);
                neg_mod2k(b, &ext, Some(row), dirty);
                b.ccx(flag, par, row);
                b.x(par);
            }
        }
        b.begin();
        mul(b, y, 2);
        let div = b.end();
        b.play(&div, true);
        select(b, case, lo, hi);
    }
}

pub(super) fn map_cp_chart_banded(
    b: &mut B,
    z: &[QubitId],
    x: &[QubitId],
    y: &[QubitId],
    gate: Option<(QubitId, QubitId)>,
    limit: usize,
    stride_x: usize,
    stride_y: usize,
    flag: QubitId,
    row: QubitId,
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    assert!(z.len() < 256 && x.len() > limit && y.len() > limit);
    let sx = stride_x.max(1);
    let sy = stride_y.max(1);
    let select = |b: &mut B, case: usize, lo: usize, hi: usize| {
        if case == 0 {
            if let Some((act, _)) = gate {
                b.cx(act, flag);
            } else {
                b.x(flag);
            }
        }
        for (i, (a, step)) in [(x, sx), (y, sy)].into_iter().enumerate() {
            if case != 0 && case != i + 1 {
                continue;
            }
            let mut toggle = |n: usize| {
                let mut cc = a[..n].to_vec();
                for &v in &a[..n] { b.x(v); }
                if let Some((act, _)) = gate { cc.push(act); }
                mcx_dirty(b, &cc, flag, dirty);
                for &v in &a[..n] { b.x(v); }
            };
            if case == 0 {
                if step <= limit {
                    toggle(step);
                }
            } else {
                toggle(lo);
                if hi < limit {
                    toggle(hi + 1);
                }
            }
        }
    };
    // Paritäts-Leihgabe: since gcd(x, y) == 1 identically, on case==1 (x even) y[0]==1
    // and on case==2 (y even) x[0]==1! Flipping that known-1 LSB to |0> via CX(flag, a[0])
    // lends +1 clean wire into ext (raising stride_1 = sx+1 and stride_2 = sy+1) while
    // multiplying by the odd operand directly via a[1..] with zero reverse/select/spurious term!
    let parity_loan = std::env::var("NC90_MAP_PARITY").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(1) != 0;
    let x_imp = Some(flag) == x.last().copied();
    let y_imp = Some(flag) == y.last().copied();
    let borrow_y0 = parity_loan && !y_imp && y.len() >= 2;
    let borrow_x0 = parity_loan && !x_imp && x.len() >= 2;
    let step_x = sx + usize::from(borrow_y0);
    let step_y = sy + usize::from(borrow_x0);

    let mut bands = vec![(0usize, 0usize, 0usize)];
    for (case, start, step) in [(1usize, sx, step_x), (2usize, sy, step_y)] {
        let mut lo = start;
        while lo <= limit {
            let hi = limit.min(lo + step - 1);
            bands.push((case, lo, hi));
            lo = hi + 1;
        }
    }
    let use_zeiche_odd = std::env::var("NC90_ZEICHE_REIHE").map(|v| v != "0").unwrap_or(true);
    let use_zeiche_low_odd = std::env::var("NC90_ZEICHE_LOW").map(|v| v != "0").unwrap_or(true);
    let mul_known_odd = |b: &mut B, ext: &[QubitId], a_rest: &[QubitId]| {
        let s = a_rest.len();
        let l = ext.len();
        let split_z = l.saturating_sub(s + 1);
        if use_zeiche_odd && s >= 2 && l >= 3 {
            let src_0 = a_rest[0];
            // High part: ext[split_z..] with len w = l - split_z <= s + 1
            let z_hi = &ext[split_z..];
            let w = z_hi.len();
            if w >= 3 && s >= w - 1 {
                let src_hi = &a_rest[1..1 + (w - 2)];
                for &q in src_hi { b.cx(src_0, q); }
                for i in (0..w - 2).rev() {
                    b.and_c(flag, z_hi[i], row);
                    for &q in &z_hi[i + 1..] { b.cx(row, q); }
                    super::lehmer_pl::add_zero_c0(b, &z_hi[i + 1..], src_hi, true, dirty);
                    for &q in &z_hi[i + 1..] { b.cx(row, q); }
                    b.and_u(flag, z_hi[i], row);
                }
                super::lehmer_pl::add_zero_c0(b, &z_hi[1..], src_hi, true, dirty);
                b.cx(src_hi[0], z_hi[w - 1]);
                for &q in src_hi { b.cx(src_0, q); }
                b.and_c(flag, src_0, row);
                neg_mod2k(b, z_hi, Some(row), dirty);
                b.and_u(flag, src_0, row);
            } else {
                for i in (split_z..l - 1).rev() {
                    b.ccx(flag, ext[i], row);
                    cadd_zero_c0(b, row, &ext[i + 1..], a_rest, dirty);
                    b.ccx(flag, ext[i], row);
                }
            }
            // Low part: ext[0..split_z]
            if split_z > 0 {
                if use_zeiche_low_odd && split_z <= s + 1 && split_z < l && dirty.len() >= l.saturating_sub(s - 1) {
                    let src_hi = &a_rest[1..];
                    b.and_c(flag, src_0, row);
                    neg_mod2k(b, &ext[split_z..], Some(row), dirty);
                    if s + 1 < l {
                        csub_zero_c0(b, row, &ext[s + 1..], &ext[..split_z], dirty);
                    }
                    b.and_u(flag, src_0, row);
                    for &q in src_hi { b.cx(src_0, q); }
                    for i in (0..split_z).rev() {
                        b.and_c(flag, ext[i], row);
                        for &q in &ext[i + 1..] { b.cx(row, q); }
                        super::lehmer_pl::add_zero_c0(b, &ext[i + 1..], src_hi, true, dirty);
                        for &q in &ext[i + 1..] { b.cx(row, q); }
                        b.and_u(flag, ext[i], row);
                    }
                    if split_z + 1 < l {
                        super::lehmer_pl::add_zero_c0(b, &ext[split_z + 1..], src_hi, false, dirty);
                    }
                    super::lehmer_pl::add_zero_c0(b, &ext[1..], src_hi, true, dirty);
                    for &q in src_hi { b.cx(src_0, q); }
                    b.and_c(flag, src_0, row);
                    neg_mod2k(b, ext, Some(row), dirty);
                    b.and_u(flag, src_0, row);
                } else {
                    for i in (0..split_z).rev() {
                        b.ccx(flag, ext[i], row);
                        cadd_zero_c0(b, row, &ext[i + 1..], a_rest, dirty);
                        b.ccx(flag, ext[i], row);
                    }
                }
            }
            return;
        }
        for i in (0..ext.len() - 1).rev() {
            b.ccx(flag, ext[i], row);
            cadd_zero_c0(b, row, &ext[i + 1..], a_rest, dirty);
            b.ccx(flag, ext[i], row);
        }
    };
    for (case, lo, hi) in bands {
        select(b, case, lo, hi);
        let mut ext = z.to_vec();
        if case == 1 { ext.extend_from_slice(&x[..lo]); }
        if case == 2 { ext.extend_from_slice(&y[..lo]); }
        let use_y0 = case == 1 && borrow_y0;
        let use_x0 = case == 2 && borrow_x0;
        if use_y0 {
            b.cx(flag, y[0]);
            ext.push(y[0]);
        }
        if use_x0 {
            b.cx(flag, x[0]);
            ext.push(x[0]);
        }
        let mul = |b: &mut B, a: &[QubitId], side: usize| {
            if side == 1 && use_x0 {
                mul_known_odd(b, &ext, &a[1..]);
                return;
            }
            if side == 2 && use_y0 {
                mul_known_odd(b, &ext, &a[1..]);
                return;
            }
            let (mlo, mhi) = if case == 0 {
                let step = if side == 1 { sx } else { sy };
                (0, limit.min(step - 1))
            } else if case == side {
                (lo, hi)
            } else {
                (0, 0)
            };
            delimiter_mul(b, &ext, a, Some(flag), mlo, mhi, row, dirty);
        };
        mul(b, x, 1);
        neg_mod2k(b, &ext, Some(flag), dirty);
        add_const_u64(b, &ext, (1u64 << 32) + 977, Some(flag), true, dirty);
        if let Some((act, par)) = gate {
            if act != par {
                b.x(par);
                b.ccx(flag, par, row);
                neg_mod2k(b, &ext, Some(row), dirty);
                b.ccx(flag, par, row);
                b.x(par);
            }
        }
        b.begin();
        mul(b, y, 2);
        let div = b.end();
        b.play(&div, true);
        if use_x0 { b.cx(flag, x[0]); }
        if use_y0 { b.cx(flag, y[0]); }
        select(b, case, lo, hi);
    }
}

/// Zero-`ez` `map_cp` using ONLY 1 clean qubit `eq_e` (instead of 4-Q `ez` + 1-Q `signed_product_rows` sign bit -> `-4 Q`!).
/// Works with `h == c0` and `pool = &[]`. Exact for all inputs with `v2(x_new) <= emax` and `v2(y) <= emax` and `z_pad >= emax`!
pub(super) fn map_cp_zero_ez(
    b: &mut B,
    z: &[QubitId],
    x_new: &[QubitId],
    y: &[QubitId],
    mode: ZeroEzAct,
    emax: usize,
    tail: usize,
    eq_e: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    map_cp_zero_ez_c(b, z, x_new, y, &[], mode, emax, tail, eq_e, c0, h, pool, dirty);
}

pub(super) fn map_cp_zero_ez_c(
    b: &mut B,
    z: &[QubitId],
    x_new: &[QubitId],
    y: &[QubitId],
    c: &[QubitId],
    mode: ZeroEzAct,
    emax: usize,
    tail: usize,
    eq_e: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;

    let toggle_v2_cond = |b: &mut B, a: &[QubitId], e: usize, extra: Option<QubitId>, dst: QubitId| {
        let mut base = Vec::with_capacity(e + 4);
        for &q in &a[..e] { b.x(q); base.push(q); }
        base.push(a[e]);
        if let Some(ex) = extra { base.push(ex); }
        match mode {
            ZeroEzAct::AlwaysPMinus => {
                if base.len() == 1 {
                    b.cx(base[0], dst);
                } else if base.len() == 2 {
                    b.ccx(base[0], base[1], dst);
                } else {
                    mcx_dirty(b, &base, dst, dirty);
                }
            }
            ZeroEzAct::Single { act, .. } => {
                base.push(act);
                if base.len() == 2 {
                    b.ccx(base[0], base[1], dst);
                } else {
                    mcx_dirty(b, &base, dst, dirty);
                }
            }
            ZeroEzAct::Compressed { a_bit, m_par } => {
                // act = 1 ^ (!a_bit & m_par) => XOR [base] then XOR [base & !a_bit & m_par]
                if base.len() == 1 {
                    b.cx(base[0], dst);
                } else if base.len() == 2 {
                    b.ccx(base[0], base[1], dst);
                } else {
                    mcx_dirty(b, &base, dst, dirty);
                }
                b.x(a_bit);
                base.push(a_bit);
                base.push(m_par);
                mcx_dirty(b, &base, dst, dirty);
                b.x(a_bit);
            }
        }
        for &q in &a[..e] { b.x(q); }
    };

    let signed = match mode {
        ZeroEzAct::Single { act, m_par } if act != m_par
            && super::lehmer_pl::slim_staged() && b.stage_words
            && x_new.len() >= 100 && y.len() == x_new.len() - usize::from(x_new.last() == Some(&act))
            && z.len() >= x_new.len() && z.len() - y.len() + emax < y.len() => Some(act),
        _ => None,
    };
    let mul_v2_dir = |b: &mut B, a: &[QubitId]| {
        if let Some(act) = signed {
            return delimiter_rows(b, z, a, Some(act), 0, emax, eq_e, dirty, Some(c0));
        }
        if (super::lehmer_pl::slim_staged() || (652..=660).contains(&super::lehmer_pl::lehmer_q_cap()))
            && a.len() >= 100 && z.len().saturating_sub(a.len()) + emax < a.len()
        {
            match mode {
                ZeroEzAct::Single { act, .. } => return delimiter_mul(b,z,a,Some(act),0,emax,eq_e,dirty),
                ZeroEzAct::AlwaysPMinus => return delimiter_mul(b,z,a,None,0,emax,eq_e,dirty),
                ZeroEzAct::Compressed { .. } => {}
            }
        }
        let lim = emax.min(a.len().saturating_sub(1));
        let (v2_cache, work_pool): (Option<QubitId>, &[QubitId]) = if !pool.is_empty() {
            (Some(pool[0]), &pool[1..])
        } else {
            (None, pool)
        };
        for e in 0..=lim {
            let a_sh = &a[e..];
            let m = a_sh.len().saturating_sub(1);
            if let Some(vc) = v2_cache {
                toggle_v2_cond(b, a, e, None, vc);
                if e > 0 { crot_left_const(b, vc, z, e); }
                if m > 0 {
                    for i in (0..z.len() - 1).rev() {
                        let lo = i + 1;
                        let nm = m.min(z.len() - lo);
                        b.and_c(vc, z[i], eq_e);
                        cadd_fast(b, eq_e, &z[lo..], &a_sh[1..1 + nm], tail, c0, h, work_pool, dirty);
                        b.and_u(vc, z[i], eq_e);
                    }
                }
                toggle_v2_cond(b, a, e, None, vc);
            } else {
                if e > 0 {
                    toggle_v2_cond(b, a, e, None, eq_e);
                    crot_left_const(b, eq_e, z, e);
                    toggle_v2_cond(b, a, e, None, eq_e);
                }
                if m > 0 {
                    for i in (0..z.len() - 1).rev() {
                        let lo = i + 1;
                        let nm = m.min(z.len() - lo);
                        toggle_v2_cond(b, a, e, Some(z[i]), eq_e);
                        cadd_fast(b, eq_e, &z[lo..], &a_sh[1..1 + nm], tail, c0, h, work_pool, dirty);
                        toggle_v2_cond(b, a, e, Some(z[i]), eq_e);
                    }
                }
            }
        }
    };

    // 1. z <- z * x_new (mod 2^{z.len()}) gated on act!
    mul_v2_dir(b, x_new);

    // 2. z <- (-1)^{!m_par} * (p - z) (mod 2^{z.len()}) gated on act!
    let mut neg_dirty = dirty.to_vec();
    if neg_dirty.len() < z.len() + 3 { neg_dirty.extend_from_slice(pool); }
    match mode {
        ZeroEzAct::AlwaysPMinus => {
            neg_mod2k(b, z, None, &neg_dirty);
            add_const_u64(b, z, (1u64 << 32) + 977, None, true, &neg_dirty);
            if z.len() > 256 { add_const_u64(b, &z[256..], 1, None, false, &neg_dirty); }
        }
        ZeroEzAct::Single { act, m_par } => {
            neg_with_pool(b, z, act, pool, &neg_dirty);
            add_cp_terms(b, z, c, act, tail, c0, h, pool, dirty);
            if m_par != act {
                b.x(m_par);
                neg_with_pool(b, z, m_par, pool, &neg_dirty);
                b.x(m_par);
            }
        }
        ZeroEzAct::Compressed { a_bit, m_par } => {
            b.x(eq_e);
            b.x(a_bit);
            b.ccx(a_bit, m_par, eq_e);
            b.x(a_bit);
            neg_with_pool(b, z, eq_e, pool, &neg_dirty);
            add_cp_terms(b, z, &[], eq_e, tail, c0, h, pool, dirty);
            b.x(a_bit);
            b.ccx(a_bit, m_par, eq_e);
            b.x(a_bit);
            b.x(eq_e);
            b.x(m_par);
            neg_with_pool(b, z, m_par, pool, &neg_dirty);
            b.x(m_par);
        }
    }

    // 3. z <- z / y (mod 2^{z.len()}) gated on act (exact reverse of mul_v2_dir(y)!)
    let exchange = |b: &mut B| {
        if let Some(act) = signed {
            b.x(act);
            cswap_regs(b, act, &x_new[..y.len()], y);
            b.x(act);
        }
    };
    exchange(b);
    b.begin();
    mul_v2_dir(b, y);
    let div_rec = b.end();
    b.play(&div_rec, true);
    exchange(b);
}

/// Compress `(step0_ok, m_p, e_bit)` into `(act_a, m_par = !m_p)` where `act = 1 ^ (!act_a & m_par)` (-1 Q!).
pub(super) fn map_cp_bounded_compressed(
    b: &mut B, z: &[QubitId], x_new: &[QubitId], y: &[QubitId], y_bits: usize,
    m_par: QubitId, act_a: QubitId, emax: usize, tail: usize,
    ez: &[QubitId], tmp: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    map_cp_bounded_impl(b, z, x_new, y, y_bits, &[], m_par, act_a, Some(act_a), false, emax, tail,
                        ez, tmp, m_par, c0, h, pool, dirty);
}

/// Full-integer remainder transport for a staged H column. The incoming
/// r has 256-tprev bits and q' has ti bits, so their product needs exactly
/// 256+B wires. Unlike an odd modular product it needs no valuation,
/// wrap grid or long carry tail on each row. Only the middle summation
/// spans the full product. A zero c makes that summation a no-op.
///
/// The determinant identity gives r*q' - c*p = (-1)^m t_j*r'.
/// After correcting the sign, r' < 2^(256-ti) and t_j < 2^tprev
/// (t_j=1 at tprev=0). Thus the high 2B product bits are already
/// zero when the division starts. When disabled, q'=t_j, m=c=0
/// and the swap supplies t_j as the divisor for the same exact division.
fn map_column_exact(
    b: &mut B, z: &[QubitId], q: &[QubitId], y: &[QubitId], tprev: usize,
    c: &[QubitId], parity: QubitId, act: QubitId, c0: QubitId, h: QubitId,
    scratch: &[QubitId], dirty: &[QubitId],
) {
    let w = c.len();
    let n = 256 - tprev;
    let ti = tprev + w;
    let all = [z, scratch].concat();
    let (product, bank) = all.split_at(n + ti);
    b.ledger(17);
    b.begin();
    divide_exact_in_place(b, product, q, None, c0, h, bank, dirty);
    let multiply = b.end();
    b.play(&multiply, true);
    b.ledger(17);

    // Fold the sign into the sparse correction: ~(v-1) = -v.
    // Parity implies c>0, so 977*c-parity needs no borrow past bit
    // B+9. For B <= 22 the two low terms occupy disjoint lanes.
    let (low, rest) = bank.split_at(32);
    b.begin();
    let work = if rest.len() >= 24 + sparse_977_carries(w, true) {
        let (heap, work) = rest.split_at(sparse_977_carries(w, true));
        sparse_977_minus(b, c, Some(parity), &low[..w+10], heap);
        work
    } else {
        // Keep the carry bank free for the long increment. The low
        // limb is 977*c-parity, so no borrow can reach bit 32.
        for shift in [0, 4, 10, 6] {
            add_unsigned(b, &low[shift..w+10], c, shift == 6, c0, h, rest, dirty);
        }
        for &q in &low[..w+10] { b.x(q); }
        super::frogdrop::inc_mixed(b, parity, &low[..w+10], rest, dirty);
        for &q in &low[..w+10] { b.x(q); }
        rest
    };
    let prep = b.end();
    b.play(&prep, false);
    add_unsigned(b, product, &[low, c].concat(), false, c0, h, work, dirty);
    b.play(&prep, true);
    add_unsigned(b, &product[256..], c, true, c0, h, bank, dirty);
    for &bit in product { b.cx(parity, bit); }

    if tprev > 1 {
        let div_len = n - w + tprev;
        let (dividend, free) = all.split_at(div_len);
        let (saved, work) = free.split_at(tprev.min(free.len().saturating_sub(tprev)));
        b.begin();
        b.x(act);
        cswap_saved(b, act, &q[..tprev], &y[..tprev], &mut saved.iter());
        b.x(act);
        let swap = b.end();
        b.play(&swap, false);
        b.ledger(18);
        divide_exact_in_place(b, dividend, &y[..tprev], None, c0, h, work, dirty);
        b.ledger(18);
        b.play(&swap, true);
    }
}

/// Matrix columns have a full B-bit coefficient and clean valuation
/// padding. Keep the generic bounded map for other call sites, including
/// switches, whose numerator need not shrink. The measured crossover
/// depends on scratch pressure in the modular signed-row alternative.
pub(super) fn map_matrix_column(
    b: &mut B, z: &[QubitId], q: &[QubitId], y: &[QubitId], tprev: usize,
    c: &[QubitId], parity: QubitId, act: QubitId, emax: usize, tail: usize,
    ez: &[QubitId], tmp: QubitId, g: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId], payload: bool,
) {
    let w = c.len();
    // The old denominator has not grown yet. Its high extension is
    // clean until the numerator update that follows this map.
    let idle = &y[tprev.max(1)..];
    let bank = (z.len() + pool.len() + ez.len() + 2 + idle.len()).saturating_sub(256 + w);
    let crossover = if super::lehmer_pl::lehmer_q_cap() < 950 { 92 } else { 80 };
    // Reserve 32 low lanes and 24 carries. The triangular increment
    // ladder then covers the entire remaining high limb (at most 224).
    let narrow = super::lehmer_pl::narrow_staged() && !payload;
    let fit = if narrow {
        // A 32-wire low limb suffices when the long increment
        // borrows a dirty suffix. Limit this to earlier columns.
        let last = if super::lehmer_pl::slim_staged() { 87 } else { 85 };
        bank >= 54 || (tprev <= last && bank >= 32)
    } else {
        tprev <= crossover && bank >= q.len().max(56 + sparse_977_carries(w, true))
    };
    if use_exact_transport(b, payload) && (3..=22).contains(&w) && fit
    {
        debug_assert_eq!(z.len(), 256 - tprev + emax);
        debug_assert_eq!(q.len(), tprev + w);
        let scratch = [pool, ez, &[tmp, g], idle].concat();
        map_column_exact(b, z, q, y, tprev, c, parity, act, c0, h, &scratch, dirty);
    } else {
        map_cp_bounded(b, z, q, y, tprev.max(1), c, parity, act, emax, tail,
                       ez, tmp, g, c0, h, pool, dirty);
    }
}

/// At a column boundary y holds t_j or t_{j-1}, both below 2^y_bits.
/// On a disabled column x_new still holds t_j, so the disabled swap
/// preserves this bound too. Other callers must supply the full width.
pub(super) fn map_cp_bounded(
    b: &mut B, z: &[QubitId], x_new: &[QubitId], y: &[QubitId], y_bits: usize,
    c: &[QubitId], m_par: QubitId, act: QubitId, emax: usize, tail: usize,
    ez: &[QubitId], tmp: QubitId, g_and: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    map_cp_bounded_impl(b, z, x_new, y, y_bits, c, m_par, act, None, false, emax, tail,
                        ez, tmp, g_and, c0, h, pool, dirty);
}

fn map_cp_bounded_impl(
    b: &mut B, z: &[QubitId], x_new: &[QubitId], y: &[QubitId], y_bits: usize,
    c: &[QubitId], m_par: QubitId, act: QubitId, act_or_a: Option<QubitId>, always_active: bool,
    emax: usize, tail: usize,
    ez: &[QubitId], tmp: QubitId, g_and: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    if x_new.len() == y.len() || (y.len() < x_new.len() && y_bits == y.len() && y.len() >= 3) {
        // tmp is clear after the valuation probe. g_and is also free
        // during the rows (unless aliased to tmp or m_par), but the inverse correction needs its sign.
        let g_and_is_free = g_and != tmp && g_and != m_par;
        let mut work = pool.to_vec();
        if tmp != c0 { work.push(tmp); }
        if g_and_is_free {
            work.push(g_and);
        }
        work.extend_from_slice(&y[y_bits.max(3).min(y.len())..]);
        let mut probe = pool.to_vec();
        if g_and_is_free {
            probe.push(g_and);
        }
        if tmp != c0 { probe.push(c0); }
        if h != c0 && h != tmp { probe.push(h); }
        let ez = count_bits(ez, emax.min(x_new.len() - 1));
        let fused = x_new.len() > 2 && z.len() >= 2;
        // Joint exact 1D-DP choice of alignment grid g in 1..=12 shared identically by mul and div
        // (guarantees exact act == 0 cancellation since width_mul + tail == n + (tail + pad)!).
        let div_n = if y_bits > 1 { Some(y_bits.max(3)) } else { None };
        let fold = super::lehmer_pl::staged_v4();
        let best_g = if fused && x_new.len() == y.len() && z.len() >= 64 && std::env::var("LEHMER_ROW_GRID").map(|v| v != "0").unwrap_or(true) {
            let min_w = div_n.map_or(x_new.len(), |n| n.min(x_new.len()));
            let max_g = (work.len() / min_w.saturating_sub(1).max(1) + 2).clamp(1, 20);
            let (mut bg, mut bc) = (1usize, usize::MAX);
            for g in 1..=max_g {
                let c_mul = plan_signed_rows(z.len(), x_new.len(), tail, work.len(), g, fold).0;
                let c_div = match div_n {
                    Some(n) => plan_signed_rows(z.len(), n, tail.saturating_add(x_new.len() - n), work.len(), g, fold).0,
                    None => 0,
                };
                if c_mul + c_div < bc { bc = c_mul + c_div; bg = g; }
            }
            bg
        } else {
            1usize
        };
        // Compute strict upper bound on pool wires actually touched by signed_product_rows_g
        // + map_product_correction, then lend ONLY untouched surplus wires to rotate_reflections.
        let max_row_need = |width: usize, tail_eff: usize, pool_len: usize| -> usize {
            let mut need = z.len().saturating_sub(width) + 4;
            let (_, groups) = signed_row_groups_cost(z.len(), width, tail_eff, pool_len, best_g);
            let mut end = z.len();
            while end != 0 {
                end -= 1;
                let (k, c_mbu) = groups[end];
                if k > 1 {
                    let off_k = k * (width - 1) + k * (k - 1) / 2;
                    let cut = end + width;
                    let blk_end = signed_wrap_end(z.len(), width, tail_eff, best_g, end);
                    let high_need = blk_end.saturating_sub(cut).saturating_sub(2);
                    if c_mbu > 0 {
                        let used_pool = off_k - (c_mbu - 1) + (k - 2);
                        let bank_extra = (c_mbu - 1).saturating_sub(k * (width - 1 - c_mbu) + 2);
                        need = need.max(used_pool + bank_extra.max(high_need));
                    } else {
                        need = need.max(off_k + high_need);
                    }
                    end -= k - 1;
                } else {
                    let body = (width - 2).min(z.len() - end - 1);
                    let tl = signed_wrap_end(z.len(), width, tail_eff, best_g, end).saturating_sub(end + 1 + body);
                    need = need.max(body + tl);
                }
            }
            need
        };
        let rot_save_on = fused && act_or_a.is_none() && std::env::var("LEHMER_MAP_ROTSAVE").map(|v| v != "0").unwrap_or(true);
        let save_x = if rot_save_on {
            let rot_x_max = rot_pairs(x_new.len(), ez.len());
            let min_x = z.len().saturating_sub(x_new.len()) + 4;
            let max_sx = work.len().saturating_sub(min_x).min(rot_x_max);
            let need_x = max_row_need(x_new.len(), tail, work.len());
            let mut cands = vec![0usize, work.len().saturating_sub(need_x).min(max_sx), max_sx];
            for k in 1..=12usize {
                let off_k = k * (x_new.len().saturating_sub(1)) + k * (k - 1) / 2;
                for extra_pad in [tail.saturating_sub(2), 16usize, 8usize, 0usize] {
                    if work.len() > off_k + extra_pad {
                        cands.push((work.len() - off_k - extra_pad).min(max_sx));
                    }
                }
            }
            cands.sort_unstable();
            cands.dedup();
            let (mut best_sx, mut best_c) = (0usize, usize::MAX);
            for sx in cands {
                let rc = plan_signed_rows(z.len(), x_new.len(), tail, work.len() - sx, best_g, fold).0;
                let tot2 = rc.saturating_sub(2 * sx);
                if tot2 < best_c { best_c = tot2; best_sx = sx; }
            }
            best_sx
        } else {
            0
        };
        // 1. Multiply and apply the first conditional negation.
        let ex_lim = emax.min(x_new.len() - 1);
        b.begin();
        v2_probe_pool(b, &x_new[..ex_lim + 1], ez, ex_lim, None, tmp, &probe, dirty);
        let px = b.end();
        b.play(&px, false);
        let act_in_xnew = act_or_a.is_none() && x_new.contains(&act);
        let (row_work_x, saved_x) = work.split_at(work.len() - save_x);
        if !saved_x.is_empty() {
            b.begin();
            rotate_reflections(b, x_new, ez, true, 0, &mut saved_x.iter());
            let rot_x = b.end();
            b.play(&rot_x, false);
            barrel_rot(b, z, ez, false);
            b.ledger(17);
            signed_product_rows_g(b, z, x_new, tail, best_g, c0, h, row_work_x, dirty);
            b.ledger(17);
            map_product_correction(b, z, x_new, if act_in_xnew { None } else { Some(act) }, c0, h, row_work_x, dirty);
            b.play(&rot_x, true);
        } else {
            barrel_rot(b, x_new, ez, true);
            barrel_rot(b, z, ez, false);
            if !fused {
                assert!(!act_in_xnew, "map_cp_bounded: act inside x_new requires fused path");
                mul_odd_fast(b, z, x_new, tail, c0, h, pool, dirty);
            } else {
                b.ledger(17);
                signed_product_rows_g(b, z, x_new, tail, best_g, c0, h, &work, dirty);
                b.ledger(17);
                if let Some(a_bit) = act_or_a {
                    // act = 1 ^ (!a_bit & m_par): compute correction inline with ZERO extra clean ancilla!
                    let n = z.len().min(x_new.len() - 1);
                    let (body, tl) = z.split_at(n);
                    let (anc, andc) = work.split_at(work.len().min(tl.len().saturating_sub(1)));
                    for &q in z { b.x(q); }
                    b.x(c0);
                    b.x(a_bit);
                    b.ccx(a_bit, m_par, c0);
                    b.x(a_bit);
                    add_tail_core(b, AddAction::Sum, c0, body, &x_new[1..=n], tl, h, anc, dirty, andc);
                    b.x(a_bit);
                    b.ccx(a_bit, m_par, c0);
                    b.x(a_bit);
                    b.x(c0);
                    // x(q) followed by cx(act, q) == q ^= (1 ^ act) == q ^= (!a_bit & m_par)!
                    b.x(a_bit);
                    for &q in z { b.ccx(a_bit, m_par, q); }
                    b.x(a_bit);
                } else {
                    map_product_correction(b, z, x_new, if act_in_xnew { None } else { Some(act) }, c0, h, &work, dirty);
                }
            }
            barrel_rot(b, x_new, ez, false);
        }
        b.play(&px, true);
        if act_in_xnew {
            let mut neg_pool = work.clone();
            neg_pool.extend_from_slice(ez);
            for &q in z { b.cx(act, q); }
            super::frogdrop::inc_mixed(b, act, z, &neg_pool, dirty);
        }

        // 2. The signed-product path folds both negations into the corrections.
        // ez has just been erased.
        if fused {
            if let Some(a_bit) = act_or_a {
                let mut cp_pool = work.clone();
                cp_pool.extend_from_slice(&ez[1..]);
                b.x(ez[0]);
                b.x(a_bit);
                b.ccx(a_bit, m_par, ez[0]);
                b.x(a_bit);
                add_cp_terms(b, z, c, ez[0], tail, c0, h, &cp_pool, dirty);
                b.x(a_bit);
                b.ccx(a_bit, m_par, ez[0]);
                b.x(a_bit);
                b.x(ez[0]);
            } else {
                let mut cp_pool = work.clone();
                cp_pool.extend_from_slice(ez);
                add_cp_terms(b, z, c, act, tail, c0, h, &cp_pool, dirty);
            }
        } else {
            let mut cp_pool = pool.to_vec();
            if g_and != tmp { cp_pool.push(tmp); }
            cp_pool.extend_from_slice(ez);
            cp_minus_fast_g(b, z, c, m_par, act, tail, g_and, c0, h, &cp_pool, dirty);
        }

        // 3. When act == 0, swap x_new[..y.len()] into y so UNGATED div_odd divides by x_new -> EXACT NO-OP!
        // Lend untouched surplus wires from `pool` to `cswap_saved` (cuts the second cswap to 0 T via MBU!).
        let ey_lim = emax.min(y.len() - 1);
        let y_limb = &y[..y_bits];
        let need_y = if rot_save_on {
            match div_n {
                Some(n) => max_row_need(n, tail.saturating_add(x_new.len() - n), work.len()),
                None => z.len(),
            }
        } else {
            pool.len()
        };
        let extra_y = work.len() - pool.len();
        let (save_y, save_sw_y) = if rot_save_on {
            let rot_y_max = rot_pairs(y_limb.len(), ez.len());
            let sw_max = if !always_active && act_or_a.is_none() { y_bits } else { 0 };
            let tot_max = rot_y_max + sw_max;
            let min_pool_y = z.len().saturating_sub(y.len()).saturating_add(4).max(ey_lim);
            let max_s = pool.len().saturating_sub(min_pool_y).min(tot_max);
            if let Some(n) = div_n {
                let tail_eff = tail.saturating_add(x_new.len() - n);
                let pool_need_y = need_y.saturating_sub(extra_y).max(min_pool_y);
                let mut cands = vec![0usize, pool.len().saturating_sub(pool_need_y).min(max_s), rot_y_max.min(max_s), max_s];
                for k in 1..=12usize {
                    let off_k = k * (n.saturating_sub(1)) + k * (k - 1) / 2;
                    for extra_pad in [tail_eff.saturating_sub(2), 16usize, 8usize, 0usize] {
                        let p_req = (off_k + extra_pad).saturating_sub(extra_y).max(min_pool_y);
                        if pool.len() > p_req {
                            cands.push((pool.len() - p_req).min(max_s));
                        }
                    }
                }
                cands.sort_unstable();
                cands.dedup();
                let (mut best_s, mut best_c) = (0usize, usize::MAX);
                for s_tot in cands {
                    let rc = plan_signed_rows(z.len(), n, tail_eff, work.len() - s_tot, best_g, fold).0;
                    let tot2 = rc.saturating_sub(2 * s_tot);
                    if tot2 < best_c { best_c = tot2; best_s = s_tot; }
                }
                let sy = best_s.min(rot_y_max);
                let ssw = best_s.saturating_sub(sy).min(sw_max);
                (sy, ssw)
            } else {
                let pool_need_y = need_y.saturating_sub(extra_y).max(min_pool_y);
                let surplus_y = pool.len().saturating_sub(pool_need_y);
                let sy = surplus_y.min(rot_y_max);
                let ssw = surplus_y.saturating_sub(sy).min(sw_max);
                (sy, ssw)
            }
        } else {
            (0, 0)
        };
        let (p3_pool, sw_saved_y) = pool.split_at(pool.len() - save_sw_y);
        let sw_y_rec = if !always_active {
            if let Some(a_bit) = act_or_a {
                b.x(a_bit);
                b.and_c(a_bit, m_par, ez[0]);
                cswap_regs(b, ez[0], &x_new[..y_bits], &y[..y_bits]);
                b.and_u(a_bit, m_par, ez[0]);
                b.x(a_bit);
                None
            } else if !sw_saved_y.is_empty() {
                b.begin();
                b.x(act);
                cswap_saved(b, act, &x_new[..y_bits], &y[..y_bits], &mut sw_saved_y.iter());
                b.x(act);
                let rec = b.end();
                b.play(&rec, false);
                Some(rec)
            } else {
                b.x(act);
                cswap_regs(b, act, &x_new[..y_bits], &y[..y_bits]);
                b.x(act);
                None
            }
        } else {
            None
        };

        let mut probe_y = p3_pool.to_vec();
        if g_and_is_free { probe_y.push(g_and); }
        if tmp != c0 { probe_y.push(c0); }
        if h != c0 && h != tmp { probe_y.push(h); }
        b.begin();
        v2_probe_pool(b, &y[..ey_lim + 1], ez, ey_lim, None, tmp, &probe_y, dirty);
        let py = b.end();
        b.play(&py, false);
        // The shifted-out bits are all zero, including for the zero
        // divisor. No reflection needs to cross the zero extension.
        let (row_pool_y, saved_y) = p3_pool.split_at(p3_pool.len() - save_y);
        let (rot_y_opt, row_work_y, corr_len_y) = if !saved_y.is_empty() {
            let mut rw = row_pool_y.to_vec();
            if tmp != c0 { rw.push(tmp); }
            if g_and_is_free { rw.push(g_and); }
            rw.extend_from_slice(&y[y_bits.max(3).min(y.len())..]);
            b.begin();
            rotate_reflections(b, y_limb, ez, true, 0, &mut saved_y.iter());
            let rot_y = b.end();
            b.play(&rot_y, false);
            (Some(rot_y), rw, row_pool_y.len() + usize::from(tmp != c0))
        } else {
            let mut rw = p3_pool.to_vec();
            if tmp != c0 { rw.push(tmp); }
            if g_and_is_free { rw.push(g_and); }
            rw.extend_from_slice(&y[y_bits.max(3).min(y.len())..]);
            barrel_rot(b, y_limb, ez, true);
            (None, rw, p3_pool.len() + usize::from(tmp != c0))
        };
        if !fused {
            div_odd_fast(b, z, y, tail, c0, h, p3_pool, dirty);
        } else {
            // Reuse the same row workspace in both directions, even
            // when inactive. Only the correction needs the sign flag.
            b.begin();
            // The right rotation wraps only trailing zeros. Keep the
            // original valuation probe (including its cap on zero).
            // A zero high coefficient is an extra carry bit, so moving
            // it into the tail preserves every individual wrap position.
            if let Some(n) = div_n {
                let pad = x_new.len() - n;
                b.ledger(18);
                signed_product_rows_g(b, z, &y[..n], tail.saturating_add(pad), best_g, c0, h, &row_work_y, dirty);
                b.ledger(18);
            }
            if m_par == act {
                map_product_correction(b, z, y, None, c0, h, &row_work_y[..corr_len_y], dirty);
            } else if g_and == m_par {
                // Caller certifies (!m_par) => act, so act & !m_par == !m_par (zero g_and allocation!).
                b.x(m_par);
                map_product_correction(b, z, y, Some(m_par), c0, h, &row_work_y[..corr_len_y], dirty);
                b.x(m_par);
            } else {
                assert_ne!(g_and, tmp, "map_cp_bounded: g_and == tmp requires m_par == act");
                b.x(m_par);
                b.and_c(act, m_par, g_and);
                // Keep the correction full width. Its source includes the
                // zero extension, so borrow only tmp and the original pool.
                map_product_correction(b, z, y, Some(g_and), c0, h, &row_work_y[..corr_len_y], dirty);
                b.and_u(act, m_par, g_and);
                b.x(m_par);
            }
            let div = b.end();
            b.play(&div, true);
        }
        barrel_rot(b, z, ez, true);
        if let Some(rot_y) = rot_y_opt {
            b.play(&rot_y, true);
        } else {
            barrel_rot(b, y_limb, ez, false);
        }
        b.play(&py, true);

        if !always_active {
            if let Some(rec) = sw_y_rec {
                b.play(&rec, true);
            } else if let Some(a_bit) = act_or_a {
                b.x(a_bit);
                b.and_c(a_bit, m_par, ez[0]);
                cswap_regs(b, ez[0], &x_new[..y_bits], &y[..y_bits]);
                b.and_u(a_bit, m_par, ez[0]);
                b.x(a_bit);
            } else {
                b.x(act);
                cswap_regs(b, act, &x_new[..y_bits], &y[..y_bits]);
                b.x(act);
            }
        }
        return;
    }

    let ex_lim = emax.min(x_new.len() - 1);
    b.begin();
    v2_probe_g(b, &x_new[..ex_lim + 1], ez, ex_lim, Some(act), tmp, dirty);
    let px = b.end();
    b.play(&px, false);
    barrel_rot(b, x_new, ez, true);
    barrel_rot(b, z, ez, false);
    mul_odd_fast_g(b, z, x_new, Some(act), tail, g_and, c0, h, pool, dirty);
    barrel_rot(b, x_new, ez, false);
    b.play(&px, true);

    cp_minus_fast_g(b, z, c, m_par, act, tail, g_and, c0, h, pool, dirty);

    let ey_lim = emax.min(y.len() - 1);
    b.begin();
    v2_probe_g(b, &y[..ey_lim + 1], ez, ey_lim, Some(act), tmp, dirty);
    let py = b.end();
    b.play(&py, false);
    barrel_rot(b, y, ez, true);
    div_odd_fast_g(b, z, y, Some(act), tail, g_and, c0, h, pool, dirty);
    barrel_rot(b, z, ez, true);
    barrel_rot(b, y, ez, false);
    b.play(&py, true);
}

/// Gated `qy_to_tj_fast`: exact NO-OP when `act == 0`!
pub fn qy_to_tj_fast_g(
    b: &mut B,
    y_reg: &[QubitId],
    q_reg: &[QubitId],
    a: &[QubitId],
    c: &[QubitId],
    m_par: QubitId,
    act: QubitId,
    tail: usize,
    ez: &[QubitId],
    tmp: QubitId,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ec_lim = c.len() - 1;
    let ez = count_bits(ez, ec_lim);
    b.begin();
    v2_probe_pool(b, c, ez, ec_lim, Some(act), tmp, pool, dirty);
    let pc = b.end();
    b.play(&pc, false);
    barrel_rot(b, c, ez, true);
    barrel_rot(b, y_reg, ez, false);
    mul_odd_small_exact(b, y_reg, c, Some(act), g_and, c0, h, pool, dirty);
    barrel_rot(b, c, ez, false);
    b.play(&pc, true);

    let yl = y_reg.len();
    for (k, &ak) in a.iter().enumerate() {
        if k >= yl { break; }
        let nm = q_reg.len().min(yl - k);
        b.and_c(ak, act, g_and);
        csub_fast(b, g_and, &y_reg[k..], &q_reg[..nm], tail, c0, h, pool, dirty);
        b.and_u(ak, act, g_and);
    }

    b.x(m_par);
    b.and_c(act, m_par, g_and);
    neg_with_pool(b, y_reg, g_and, pool, dirty);
    b.and_u(act, m_par, g_and);
    b.x(m_par);
}

/// Record one half of a shifted quotient computation. Only the quotient
/// writes are gated. The other half must replay the same arithmetic in
/// reverse, so neither a corrected remainder nor a gated adder is needed.
fn rec_div_shifted_nr(
    b: &mut B,
    rem: &[QubitId],
    d0: &[QubitId],
    sh0: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    write_q: bool,
    active: QubitId,
    sig: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) -> Vec<super::builder::G> {
    let w = d0.len();
    assert_eq!(rem.len(), w + 2);
    let qbits = q_out.len();
    let sw = sh0.len();
    let sgn = rem[w + 1];
    let (anc, andc) = pool.split_at(pool.len().min(1));

    // Toggle active on equality with a constant, optionally ignoring low bits.
    let toggle = |b: &mut B, k: usize, low: usize| {
        let mask = |b: &mut B| {
            for (i, &q) in sh0.iter().enumerate().skip(low) {
                if (k >> i) & 1 == 0 { b.x(q); }
            }
        };
        mask(b);
        // The sign and both adder temporaries have returned to zero.
        trial_mcx(b, &sh0[low..], active, &[sig, c0, h], dirty);
        mask(b);
    };

    b.begin();
    for k in (0..qbits).rev() {
        // Before activation, leave u-d after a digit of the same parity as
        // sh0 and u after the opposite parity. Only the very first digit
        // needs a conditional subtraction. At k=sh0 this gives exactly u-d.
        // Once active, q[k+1] selects -d for a nonnegative previous result.
        let parity = |b: &mut B, q| {
            if k % 2 == 0 { b.x(q); }
            if let Some(&lo) = sh0.first() { b.cx(lo, q); }
        };
        b.begin();
        parity(b, sig);
        if k + 1 < qbits {
            let next = q_out[k + 1];
            parity(b, next);
            b.ccx(active, next, sig);
            parity(b, next);
        }
        let select = b.end();
        b.play(&select, false);
        if k + 1 == qbits {
            csub_fast(b, sig, rem, d0, rem.len(), c0, h, pool, dirty);
        } else {
            b.cx(sig, c0);
            add_signed_tail(b, sig, c0, &rem[..w], d0, &rem[w..], h, anc, dirty, andc);
            b.cx(sig, c0);
        }
        b.play(&select, true);

        if k < 1 << sw { toggle(b, k, 0); }
        if write_q {
            b.x(sgn);
            if let Some(g) = gate {
                b.and_c(active, sgn, sig);
                b.ccx(g, sig, q_out[k]);
                b.and_u(active, sgn, sig);
            } else {
                b.ccx(active, sgn, q_out[k]);
            }
            b.x(sgn);
        }

        if k > 0 {
            // A skipped digit can now be negative. Leave both sign bits
            // untouched on that path so the next signed digit cancels it.
            b.ccx(active, rem[w], sgn);
            for j in (1..rem.len()).rev() {
                cswap_regs(b, active, &[rem[j]], &[rem[j - 1]]);
            }
        }
    }

    // Clear [sh0 < qbits] using the first differing bit of the comparison.
    if qbits >= 1 << sw {
        b.x(active);
    } else {
        for i in 0..sw {
            if qbits >> i & 1 != 0 { toggle(b, qbits ^ (1 << i), i); }
        }
    }
    b.end()
}

/// Classic restoring shifted division `(u0, 0) -> (u0, q_out)` using 3 fewer ancillas (`u_hi(1)` only)
/// for tight `tprev >= 115` tail columns (`w <= 22`).
fn rec_div_shifted_restoring(
    b: &mut B,
    rem: &[QubitId],
    d0: &[QubitId],
    sh0: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    write_q: bool,
    active: QubitId,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) -> Vec<super::builder::G> {
    use super::mask::mcx_dirty;
    let w = d0.len();
    let qbits = q_out.len();
    let sw = sh0.len();
    b.begin();
    for k in (0..qbits).rev() {
        if k < (1usize << sw) {
            let mut ctrls = Vec::with_capacity(sw + 1);
            if let Some(g) = gate { ctrls.push(g); }
            for i in 0..sw {
                if ((k >> i) & 1) == 0 { b.x(sh0[i]); }
                ctrls.push(sh0[i]);
            }
            mcx_dirty(b, &ctrls, active, dirty);
            for i in 0..sw {
                if ((k >> i) & 1) == 0 { b.x(sh0[i]); }
            }
        }
        if write_q {
            ge_probe_pool(b, &rem[0..w + 1], d0, q_out[k], Some(active), c0, pool, dirty);
        }
        match gate {
            None => csub_fast(b, q_out[k], &rem[0..w + 1], d0, w + 1, c0, h, pool, dirty),
            Some(g) => {
                b.and_c(g, q_out[k], g_and);
                csub_fast(b, g_and, &rem[0..w + 1], d0, w + 1, c0, h, pool, dirty);
                b.and_u(g, q_out[k], g_and);
            }
        }
        if k > 0 {
            for j in (1..w + 1).rev() {
                cswap_regs(b, active, &[rem[j]], &[rem[j - 1]]);
            }
        }
    }
    match gate { Some(g) => b.cx(g, active), None => b.x(active) }
    for target in qbits..(1usize << sw) {
        let mut ctrls = Vec::with_capacity(sw + 1);
        if let Some(g) = gate { ctrls.push(g); }
        for i in 0..sw {
            if ((target >> i) & 1) == 0 { b.x(sh0[i]); }
            ctrls.push(sh0[i]);
        }
        mcx_dirty(b, &ctrls, active, dirty);
        for i in 0..sw {
            if ((target >> i) & 1) == 0 { b.x(sh0[i]); }
        }
    }
    b.end()
}

/// Exact Non-Restoring shifted division `(u0, 0) -> (u0, q_out)` where `q_out ^= gate & floor((u0 << sh0) / d0)`.
/// Restores `u0` and `u_hi` back to initial state after computing/erasing `q_out`.
pub fn div_shifted_u0_by_d0(
    b: &mut B,
    u0: &[QubitId],
    u_hi: &[QubitId], // len 2, clean |0>
    d0: &[QubitId],
    sh0: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    erase: bool,
    active: QubitId,
    sig: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let w = u0.len();
    assert_eq!(d0.len(), w);
    assert_eq!(u_hi.len(), 2);
    let mut rem: Vec<QubitId> = Vec::with_capacity(w + 2);
    rem.extend_from_slice(u0);
    rem.extend_from_slice(u_hi);

    let r_div = rec_div_shifted_nr(b, &rem, d0, sh0, q_out, gate, true, active, sig, c0, h, pool, dirty);
    let r_rem = rec_div_shifted_nr(b, &rem, d0, sh0, q_out, gate, false, active, sig, c0, h, pool, dirty);
    if !erase {
        b.play(&r_div, false);
        b.play(&r_rem, true);
    } else {
        b.play(&r_rem, false);
        b.play(&r_div, true);
    }
}

/// Set `out ^= [x != 0]` (1 clean bit out, using `mcx_dirty`).
pub fn nz_probe(b: &mut B, x: &[QubitId], out: QubitId, gate: Option<QubitId>, dirty: &[QubitId]) {
    nz_probe_pool(b, x, out, gate, &[], dirty);
}

// Between digits the divider's carry pool is free. Compute the trial
// predicate with a temporary AND ladder, retaining only its final XOR.
// This works in either playback direction even with a dirty output.
pub(super) fn trial_mcx(
    b: &mut B, ctrl: &[QubitId], out: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    if ctrl.len() <= 2 || pool.len() < ctrl.len() - 2 {
        super::mask::mcx_dirty(b, ctrl, out, dirty);
        return;
    }
    let last = ctrl.len() - 1;
    let prefix = |i: usize| if i == 0 { ctrl[0] } else { pool[i - 1] };
    for i in 1..last { b.and_c(prefix(i - 1), ctrl[i], prefix(i)); }
    b.ccx(prefix(last - 1), ctrl[last], out);
    for i in (1..last).rev() { b.and_u(prefix(i - 1), ctrl[i], prefix(i)); }
}

pub(super) fn trial_mcx_mbu_uncomp(
    b: &mut B, ctrl: &[QubitId], out: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    b.row_measure(out);
    b.row_condition(true);
    let start = b.tof;
    mcz_phase(b, ctrl, out, pool, dirty);
    b.map_conditional_tof += b.tof - start;
    b.row_condition(false);
}

/// Fresh-target multi-controlled X (`out` MUST start `|0>`):
/// for 2 controls uses `AndC` (0 T on reverse); for >=3 controls with clean pool uses `G::TrialMcx` (MBU `-50%+` on reverse).
pub(super) fn trial_mcx_fresh(
    b: &mut B, ctrl: &[QubitId], out: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    match ctrl.len() {
        0 => b.x(out),
        1 => b.cx(ctrl[0], out),
        2 => b.and_c(ctrl[0], ctrl[1], out),
        k if pool.len() + 1 >= k - 2 => b.record_trial_mcx(ctrl, out, pool, dirty),
        _ => super::mask::mcx_dirty(b, ctrl, out, dirty),
    }
}

pub(super) fn nz_probe_pool_fresh(
    b: &mut B, x: &[QubitId], out: QubitId, gate: Option<QubitId>,
    pool: &[QubitId], dirty: &[QubitId],
) {
    let mut ctrls = Vec::with_capacity(x.len() + 1);
    if let Some(g) = gate { ctrls.push(g); }
    for &q in x { b.x(q); ctrls.push(q); }
    trial_mcx_fresh(b, &ctrls, out, pool, dirty);
    for &q in x { b.x(q); }
    match gate { Some(g) => b.cx(g, out), None => b.x(out) }
}

pub(super) fn nz_probe_pool(
    b: &mut B, x: &[QubitId], out: QubitId, gate: Option<QubitId>,
    pool: &[QubitId], dirty: &[QubitId],
) {
    match gate { Some(g) => b.cx(g, out), None => b.x(out) }
    let mut ctrls = Vec::with_capacity(x.len() + 1);
    if let Some(g) = gate { ctrls.push(g); }
    for &q in x { b.x(q); ctrls.push(q); }
    trial_mcx(b, &ctrls, out, pool, dirty);
    for &q in x { b.x(q); }
}

/// Check `ok_out ^= [tm1 + q0 * tj < 2^{ti}]` using top-truncated `acc` (exact for `tprev <= 28`, < 2^{-28} err above).
/// Read-only on `(tm1, tj, q0)`, frees all scratch!
pub fn check_t_next0_fits(
    b: &mut B,
    tm1: &[QubitId],
    tj: &[QubitId],
    q0: &[QubitId],
    ti: usize,
    ok_out: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let tprev = tm1.len();
    let outer = super::lehmer_pl::lehmer_outer_q_cap();
    // fit_keep 18 verified id-set-free at 764, 850, 900, >=1000
    // (pinned FIX_N=12800); excluded at 720/724/728/735/800. Re-certify on the W13 tree.
    let keep_default = if super::lehmer_pl::slim_staged() { 36 } else if matches!(outer, 764 | 850 | 900) || outer >= 1000 { 18usize } else if tprev >= 112 { 24usize } else { 28usize };
    let keep = std::env::var("LEHMER_FIT_KEEP").ok().and_then(|s| s.parse().ok()).unwrap_or(keep_default);
    let sh = tprev.saturating_sub(keep);
    let acc_len = ti - sh;
    let tj_sl = if sh < tj.len() { &tj[sh..] } else { &tj[..0] };
    let tm1_sl = if sh < tm1.len() { &tm1[sh..] } else { &tm1[..0] };
    let full_len = (acc_len + 1).max(tj_sl.len() + q0.len() + 1);
    let acc = b.alloc_n(full_len);

    b.begin();
    for (i, &q) in tm1_sl.iter().enumerate() {
        b.cx(q, acc[i]);
    }
    for (k, &qk) in q0.iter().enumerate() {
        if !tj_sl.is_empty() {
            cadd_fast(b, qk, &acc[k..], tj_sl, full_len, c0, h, pool, dirty);
        }
    }
    let rec = b.end_carry_pair();
    b.play(&rec, false);

    // ok_out ^= [q0 != 0] & [acc[acc_len..] == 0] (reuses idle c0 = |0> -> rejects sh0 >= qbits - 1 cleanly!)
    nz_probe(b, q0, c0, None, dirty);
    let hi = &acc[acc_len..];
    let mut ctrls = Vec::with_capacity(hi.len() + 1);
    ctrls.push(c0);
    for &q in hi { b.x(q); ctrls.push(q); }
    mcx_dirty(b, &ctrls, ok_out, dirty);
    for &q in hi { b.x(q); }
    nz_probe(b, q0, c0, None, dirty);

    b.play(&rec, true);
    b.free_n(&acc);
}

/// Sub-step 1.0 of `H_col(i)`:
/// Given `r_reg` (`a_len = 256 - tprev`), `y_reg` (`ti` bits, holds `t_{j-1} < 2^{tprev}`),
/// `q_reg` (`ti` bits, holds `t_j < 2^{tprev}`):
///   1. Computes `q0 = floor((p - r_j*t_{j-1}) / (r_j*t_j))` via left-aligned `(U0, D0)` (`w` bits each).
///   2. Uncomputes `(U0, D0)` immediately (freeing `2w` Q!).
///   3. Computes `step0_ok = [t_{j-1} + q0 * t_j < 2^{ti}]`.
///   4. Controlled on `step0_ok`:
///        - Runs `div_rem_inv(y_reg, q_reg[..tprev], q0)` -> `y_reg: t_{j-1} -> t_{j+1}` AND erases `q0` (for active shots)!
///        - Wait: for INACTIVE shots (`step0_ok == 0`), `q0` is STILL nonzero! So we must erase `q0` on inactive shots too!
///   WAIT A SECOND!! Look at that:
///   If we compute `q0` -> check `step0_ok` -> copy `q0_act = step0_ok ? q0 : 0` -> uncompute `q0` (from `(U0, D0)`? NO:
///   we only need `U0, D0` once if we check `step0_ok` while `q0` is live, then zero `q0` for inactive shots, OR:
///   check `step0_ok` BEFORE uncomputing `(U0, D0)`, copy `q0` into `q0_act` controlled on `step0_ok`, THEN uncompute `(U0, D0, q0)`!!
///   Wait: `q0` + `q0_act` would be 2*20 = 40 Q. Instead, just uncompute `(U0, D0)` AFTER checking `step0_ok`? No:
///   if `step0_ok == 0`, `(r_j, t_{j-1}, t_j)` were NOT modified, so `(U0, D0)` STILL recomputes the EXACT same `q0`!
///   SO:
///     a) Compute `q0` via `(U0, D0)` -> uncompute `(U0, D0)` (only `q0` remains!).
///     b) Compute `step0_ok = [tm1 + q0 * tj < 2^{ti}]`!
///     c) Controlled on `step0_ok`: `div_rem_inv(y_reg, q_reg[..b_len], q0)` (turns `y_reg -> t_{j+1}` AND zeroes `q0` for `step0_ok == 1`!),
///        then `cswap(step0_ok, y_reg, q_reg)`!
///     d) Now `q0` is ALREADY 0 for `step0_ok == 1`, and still holds `q0_orig` for `step0_ok == 0`!
///        Run step (a) IN REVERSE controlled on `!step0_ok` (Wait: ONLY the XOR into `q0` is controlled on `!step0_ok`!)
///        -> erases `q0` to `|0>` for ALL shots (both active AND inactive!) with ZERO extra `q0` register!!
pub fn step0_predict_q0(
    b: &mut B,
    r_reg: &[QubitId], // len a_len = 256 - tprev
    tm1: &[QubitId],   // len tprev (empty at col 1)
    tj: &[QubitId],    // len b_len = max(1, tprev)
    w: usize,
    q0_out: &[QubitId],
    gate: Option<QubitId>,
    erase: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let a_len = r_reg.len();
    let b_len = tj.len();
    let tot = a_len + b_len; // 256 (or 257 at col 1)
    let guard = 2usize;

    let lzr = b.alloc_n(5); // holds lzr, then sh0 = lzr + lzt + d0_sh - (tot - 256) in place!
    let d0_sh = b.alloc();  // 1-bit D0 normalization flag: [d0_ext[top] == 0]
    let d0_ext = b.alloc_n(w + guard);
    let tmp = b.alloc();

    let sr = a_len.min(w + 28);
    let st = b_len.min(w + 28);
    let r_top = &r_reg[a_len - sr..];
    let tj_top = &tj[b_len - st..];

    // 1. Probe lzr = clz(r_top) FIRST (before allocating u0_ext -> frees 5-bit lzt BEFORE u0_ext is allocated!)
    b.begin();
    let lzr_max = 26usize.min(sr.saturating_sub(1));
    // d0_ext and d0_sh are zero at both boundaries of step0_predict_q0_fused,
    // EXCEPT when pool.len() < 5 where clear_shift replays prep_lzr while d0_ext/d0_sh are live!
    let r_rev: Vec<_> = r_top.iter().rev().copied().collect();
    let mut probe_pool = pool.to_vec();
    if pool.len() >= 5 {
        probe_pool.extend_from_slice(&d0_ext);
        probe_pool.push(d0_sh);
    }
    probe_pool.extend_from_slice(&[c0, h]);
    v2_probe_pool(b, &r_rev, &lzr, lzr_max, None, tmp, &probe_pool, dirty);
    let prep_lzr = b.end();
    b.play(&prep_lzr, false);

    // Hoist lzt out of d0_step when surplus pool exists without demoting wide_shifted_xor or starving carries.
    let wide_req = q0_out.len() + w + guard;
    let hoist_lzt = st > 1
        && (pool.len() >= wide_req + 2 || (pool.len() >= w + guard + 5 && pool.len() + 3 < wide_req));
    let (lzt_hoisted, pool) = if hoist_lzt { pool.split_at(5) } else { (&[][..], pool) };
    let lzt_max = 26usize.min(st.saturating_sub(1));
    let prep_lzt_h = if hoist_lzt {
        b.begin();
        let t_rev: Vec<_> = tj_top.iter().rev().copied().collect();
        let mut scratch = pool.to_vec();
        scratch.extend_from_slice(&d0_ext);
        scratch.push(d0_sh);
        scratch.extend_from_slice(&[c0, h]);
        v2_probe_pool(b, &t_rev, lzt_hoisted, lzt_max, None, tmp, &scratch, dirty);
        let rec = b.end();
        b.play(&rec, false);
        Some(rec)
    } else {
        None
    };

    // 2. Compute 1-bit left-aligned D0 (signed-binary zero-mean) and sh0 = lzr + lzt + d0_sh - (tot - 256)!
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;
    let div_flags = if b.live as usize + w + guard + 3 <= super::lehmer_pl::lehmer_q_cap() { 3 } else { 2 };
    let (d0_aux, d0_lzt_rec, d0_body_rec) = {
        // The U register and division flags are idle throughout D preparation
        // and its inverse. Use the same budget for lzt and clean adder carries.
        let aux = b.alloc_n((w + guard + div_flags).max(5));
        let (lzt_local, spare) = if hoist_lzt { (&[][..], &aux[..]) } else { aux.split_at(5) };
        let lzt = if hoist_lzt { lzt_hoisted } else { lzt_local };
        let mut carry_pool = pool.to_vec();
        carry_pool.extend_from_slice(spare);
        b.begin();
        if !hoist_lzt && st > 1 {
            let t_rev: Vec<_> = tj_top.iter().rev().copied().collect();
            // The count straddles the D operation. Only the spare carries
            // are clean on both sides, and tmp is the prefix seed.
            let mut scratch = pool.to_vec();
            scratch.extend_from_slice(spare);
            scratch.extend_from_slice(&[c0, h]);
            v2_probe_pool(b, &t_rev, lzt, lzt_max, None, tmp, &scratch, dirty);
        }
        let p_lzt = b.end();
        b.play(&p_lzt, false);
        carry_pool.push(tmp);

        b.begin();
        let s_d = (sr + st).saturating_sub(w + guard);
        let (cut_r, cut_t) = product_cuts(s_d, sr, st, true);
        b.begin();
        let (carries, spare_rot) = carry_pool.split_at(d0_ext.len().min(carry_pool.len()));
        let mut saved = spare_rot.iter();
        rotate_reflections(b, r_top, count_bits(&lzr, lzr_max), false, cut_r, &mut saved);
        if st > 1 {
            rotate_reflections(b, tj_top, count_bits(lzt, lzt_max), false, cut_t, &mut saved);
        }
        let align = b.end();
        b.play(&align, false);
        top_prod_acc_signed(b, &d0_ext, r_top, tj_top, s_d, false, c0, h, carries, dirty);
        b.play(&align, true);
        // 1-bit D0 left-alignment so D0 >= 2^{w-1} ALWAYS (+1 full bit of q0 range & D0 precision!)
        let top_i = w + guard - 1;
        b.x(d0_ext[top_i]);
        b.cx(d0_ext[top_i], d0_sh);
        b.x(d0_ext[top_i]);
        for j in (1..w + guard).rev() {
            cswap_regs(b, d0_sh, &[d0_ext[j]], &[d0_ext[j - 1]]);
        }
        add_mod2k_c(b, &lzr, lzt, None, tmp, dirty);
        add_const_u64(b, &lzr, 1, Some(d0_sh), false, dirty);
        if tot > 256 {
            add_const_u64(b, &lzr, (tot - 256) as u64, None, true, dirty);
        }
        let p_body = b.end_carry_pair();
        b.play(&p_body, false);

        b.play(&p_lzt, true);
        b.free_n(&aux);
        (aux, p_lzt, p_body)
    };

    // 3. Allocate u0_ext NOW (after lzt is freed!), compute U0, divide, uncompute U0, free u0_ext!
    {
        let u0_ext = b.alloc_n(w + guard);
        // Both directions of prep_u run with the divider workspace clean.
        let flags = b.alloc_n(div_flags);
        let mut carry_pool = pool.to_vec();
        carry_pool.extend_from_slice(&flags);
        carry_pool.push(tmp);
        b.begin();
        if !tm1.is_empty() {
            let s_u = 256 - w - guard;
            top_prod_min_rows(b, &u0_ext, r_reg, tm1, s_u, false, c0, h, &carry_pool, dirty);
        }
        for &q in &u0_ext { b.x(q); }
        let prep_u = b.end_carry_pair();
        b.play(&prep_u, false);

        let drop_g = 0usize;
        if div_flags == 3 && q0_out.len() >= 3 && pool.len() >= q0_out.len() + w + guard - 3 {
            let extra = q0_out.len() - 2;
            let (pad, rem_pool) = pool.split_at(extra);
            let mut rem = Vec::with_capacity(w + guard + q0_out.len());
            rem.extend_from_slice(&u0_ext);
            rem.extend_from_slice(&flags[..2]);
            rem.extend_from_slice(pad);
            let (div_pool, saved) = rem_pool.split_at((w + guard).min(rem_pool.len()));
            let active = flags[2];
            let w_ext = d0_ext.len();
            let m = q0_out.len();
            b.begin();
            rotate_reflections(b, &rem, &lzr, false, 0, &mut saved.iter());
            for k in (0..m).rev() {
                let n = w_ext + k;
                let sign = if k + 1 == m { tmp } else { rem[n + 1] };
                b.x(sign);
                add_magnitude(b, sign, c0, &rem[k..n], &d0_ext, &rem[n..n + 1], h, &[], dirty, div_pool);
                b.x(sign);
            }
            let fwd_div = b.end_carry_pair();
            b.play(&fwd_div, false);
            b.begin();
            if m >= 1 << lzr.len() {
                b.x(active);
            } else {
                for k in 0..lzr.len() {
                    if m >> k & 1 == 0 { continue; }
                    for j in k..lzr.len() {
                        if j == k || m >> j & 1 == 0 { b.x(lzr[j]); }
                    }
                    trial_mcx(b, &lzr[k..], active, div_pool, dirty);
                    for j in k..lzr.len() {
                        if j == k || m >> j & 1 == 0 { b.x(lzr[j]); }
                    }
                }
            }
            let check = b.end();
            b.play(&check, false);
            let write = if let Some(g) = gate {
                b.and_c(active, g, tmp);
                tmp
            } else { active };
            for (&sign, &digit) in rem[w_ext..].iter().zip(q0_out) {
                b.cx(write, digit);
                b.ccx(write, sign, digit);
            }
            if let Some(g) = gate { b.and_u(active, g, tmp); }
            b.play(&check, true);
            b.play(&fwd_div, true);
        } else if div_flags == 3 {
            let u_hi = &flags[..2];
            let active = flags[2];
            div_shifted_u0_by_d0(
                b, &u0_ext[drop_g..], u_hi, &d0_ext[drop_g..], &lzr, q0_out,
                gate, erase, active, tmp, c0, h, pool, dirty,
            );
        } else {
            let u_hi = &flags[..1];
            let active = flags[1];
            let mut rem: Vec<QubitId> = Vec::with_capacity(w + guard - drop_g + 1);
            rem.extend_from_slice(&u0_ext[drop_g..]);
            rem.extend_from_slice(u_hi);
            let r_div = rec_div_shifted_restoring(b, &rem, &d0_ext[drop_g..], &lzr, q0_out, gate, true, active, tmp, c0, h, pool, dirty);
            let r_rem = rec_div_shifted_restoring(b, &rem, &d0_ext[drop_g..], &lzr, q0_out, gate, false, active, tmp, c0, h, pool, dirty);
            if !erase {
                b.play(&r_div, false);
                b.play(&r_rem, true);
            } else {
                b.play(&r_rem, false);
                b.play(&r_div, true);
            }
        }

        b.play(&prep_u, true);
        b.free_n(&flags);
        b.free_n(&u0_ext);
    }

    // 4. Uncompute D0, sh0 -> lzr, then lzt/lzr!
    {
        let aux_rev = b.alloc_n(d0_aux.len());
        assert_eq!(aux_rev, d0_aux);
        b.play(&d0_lzt_rec, false);
        b.play(&d0_body_rec, true);
        b.play(&d0_lzt_rec, true);
        b.free_n(&aux_rev);
    }
    b.allow_rec_free = prev_allow;
    if let Some(rec) = prep_lzt_h { b.play(&rec, true); }
    b.play(&prep_lzr, true);

    b.free(tmp);
    b.free_n(&d0_ext);
    b.free(d0_sh);
    b.free_n(&lzr);
}

/// Ultra-lean in-place check `ok_out ^= [q0 != 0] & [tm1 + q0 * tj < 2^{ti}]` using only 7 ancillas!
/// Temporarily accumulates into `[tm1[sh..], y_ovf[0..b_step], ovf_cnt(6)]` and restores them bit-for-bit.
pub fn check_t_next0_fits_inplace(
    b: &mut B,
    tm1: &[QubitId],
    y_ovf: &[QubitId], // len ti - tm1.len(), clean |0> on entry/exit!
    tj: &[QubitId],
    q0: &[QubitId],
    ti: usize,
    ok_out: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ovf_cnt_v = b.alloc_n(6);
    let ovf_cnt = [ovf_cnt_v[0], ovf_cnt_v[1], ovf_cnt_v[2], ovf_cnt_v[3], ovf_cnt_v[4], ovf_cnt_v[5]];
    check_t_next0_fits_inplace_buf(b, tm1, y_ovf, tj, q0, ti, ok_out, &ovf_cnt, c0, h, pool, dirty);
    b.free_n(&ovf_cnt_v);
}

/// Exactly one leaf is selected for a nonzero q. At [lo, hi) the
/// control includes q[hi..] == 0 and t[width-lo..] == 0. Descending
/// left rules out higher q bits. Descending right rules out higher t
/// bits. Thus the winning leaf k also requires t*2^k < 2^width.
pub(super) fn fit_leading_digit(
    b: &mut B, q: &[QubitId], t: &[QubitId], width: usize, lo: usize, hi: usize,
    ctrl: QubitId, out: QubitId, work: &[QubitId], dirty: &[QubitId],
) {
    let cut = |k| width.saturating_sub(k).min(t.len());
    if hi <= lo { return; }
    if hi == lo + 1 {
        b.ccx(ctrl, q[lo], out);
        return;
    }
    // Scan candidate positions low to high. Live is ctrl AND all
    // t[cut(i)..cut(lo)] zero. The most recent set q bit wins, so
    // hit' = hit XOR q[i] * (live XOR hit). Store the prefix and
    // hit wires until the final XOR into out, then measure them away.
    // At n digits this takes n + cut(lo) - cut(hi-1) ANDs, at most 2n-1.
    let n = hi - lo;
    let drops = cut(lo) - cut(hi - 1);
    if super::lehmer_pl::staged_v4() && n >= 3 && work.len() >= n - 1 + drops {
        let (hits, prefix) = work.split_at(n - 1);
        let mut live = ctrl;
        let mut count = 0;
        b.begin();
        b.and_c(live, q[lo], hits[0]);
        for i in lo + 1..hi {
            if cut(i) < cut(i - 1) {
                let bit = t[cut(i)];
                b.x(bit);
                b.and_c(live, bit, prefix[count]);
                b.x(bit);
                live = prefix[count];
                count += 1;
            }
            let prev = hits[i - lo - 1];
            if i + 1 == hi {
                let rec = b.end();
                b.play(&rec, false);
                b.cx(prev, out);
                b.cx(prev, live);
                b.ccx(q[i], live, out);
                b.cx(prev, live);
                b.play(&rec, true);
                return;
            }
            let next = hits[i - lo];
            b.cx(prev, live);
            b.and_c(q[i], live, next);
            b.cx(prev, live);
            b.cx(prev, next);
        }
        unreachable!();
    }
    if work.is_empty() {
        // A wider-than-usual quotient can exhaust the recursion stack.
        for k in lo..hi {
            let mut lits = vec![(ctrl, false), (q[k], false)];
            lits.extend(q[k + 1..hi].iter().chain(&t[cut(k)..cut(lo)]).map(|&v| (v, true)));
            super::mask::mc_xor(b, &lits, out, work, dirty);
        }
        return;
    }
    let mid = (lo + hi) / 2;
    for (a, z, zeros) in [(lo, mid, &q[mid..hi]), (mid, hi, &t[cut(mid)..cut(lo)])] {
        if zeros.is_empty() {
            fit_leading_digit(b, q, t, width, a, z, ctrl, out, work, dirty);
            continue;
        }
        let (next, rest) = work.split_first().unwrap();
        if zeros.len() == 1 {
            b.begin();
            b.x(zeros[0]);
            b.and_c(ctrl, zeros[0], *next);
            b.x(zeros[0]);
            let pred = b.end();
            b.play(&pred, false);
            fit_leading_digit(b, q, t, width, a, z, *next, out, rest, dirty);
            b.play(&pred, true);
        } else if rest.len() >= zeros.len() {
            let m = zeros.len();
            let (chain, sub_rest) = rest.split_at(m - 1);
            b.begin();
            for &v in zeros { b.x(v); }
            b.and_c(ctrl, zeros[0], chain[0]);
            for j in 1..m - 1 {
                b.and_c(chain[j - 1], zeros[j], chain[j]);
            }
            b.and_c(chain[m - 2], zeros[m - 1], *next);
            for &v in zeros { b.x(v); }
            let pred = b.end();
            b.play(&pred, false);
            fit_leading_digit(b, q, t, width, a, z, *next, out, sub_rest, dirty);
            b.play(&pred, true);
        } else if !rest.is_empty() {
            let mut ctrls = Vec::with_capacity(1 + zeros.len());
            ctrls.push(ctrl);
            for &v in zeros { b.x(v); ctrls.push(v); }
            b.begin();
            trial_mcx_fresh(b, &ctrls, *next, rest, dirty);
            let pred = b.end();
            b.play(&pred, false);
            for &v in zeros { b.x(v); }
            fit_leading_digit(b, q, t, width, a, z, *next, out, rest, dirty);
            for &v in zeros { b.x(v); }
            b.play(&pred, true);
            for &v in zeros { b.x(v); }
        } else {
            b.begin();
            let mut lits = vec![(ctrl, false)];
            lits.extend(zeros.iter().map(|&v| (v, true)));
            super::mask::mc_xor(b, &lits, *next, rest, dirty);
            let pred = b.end();
            b.play(&pred, false);
            fit_leading_digit(b, q, t, width, a, z, *next, out, rest, dirty);
            b.play(&pred, true);
        }
    }
}

pub(super) fn check_t_next0_fits_inplace_buf(
    b: &mut B,
    tm1: &[QubitId],
    y_ovf: &[QubitId],
    tj: &[QubitId],
    q0: &[QubitId],
    ti: usize,
    ok_out: QubitId,
    ovf_cnt: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let tprev = tm1.len();
    assert_eq!(y_ovf.len(), ti - tprev);
    let outer = super::lehmer_pl::lehmer_outer_q_cap();
    // fit_keep 18 verified id-set-free at 764, 850, 900, >=1000
    // (pinned FIX_N=12800); excluded at 720/724/728/735/800. Re-certify on the W13 tree.
    let keep_default = if super::lehmer_pl::slim_staged() { 36 } else if matches!(outer, 764 | 850 | 900) || outer >= 1000 { 18usize } else if tprev >= 112 { 24usize } else { 28usize };
    let keep = std::env::var("LEHMER_FIT_KEEP").ok().and_then(|s| s.parse().ok()).unwrap_or(keep_default);
    let sh = tprev.saturating_sub(keep);
    let acc_len = ti - sh;
    let tj_sl = if sh < tj.len() { &tj[sh..] } else { &tj[..0] };
    let tm1_sl = if sh < tm1.len() { &tm1[sh..] } else { &tm1[..0] };

    if q0.is_empty() { return; }
    assert!(tj_sl.len() <= acc_len);
    // Keep just two overflow bits. For k = floor(log2(q)), any t with
    // t*2^k >= 2^acc_len fails regardless of the low sum. Otherwise
    // q*t < 2^(acc_len+1), so the sum cannot wrap modulo 2^(acc_len+2).
    // In the fused predictor tm1 <= tj, also after the common low
    // cut. If the leading digit k passes, then
    // tm1 + q*tj <= (q+1)*tj <= 2^(k+1)*tj < 2^(acc_len+1).
    // One bit suffices. Keep two for the unrestricted public check.
    let count = ovf_cnt.len().min(2);
    // A private low limb makes the *entire* fit accumulator a fresh
    // word. The paired traversal can measure it after the predicate and
    // restore its phase on reconstruction. The same high slice is used.
    let private = b.stage_words && super::lehmer_pl::narrow_staged() && count == 1
        && pool.len() >= tm1_sl.len() + tj_sl.len() + 2;
    let (copy, pool) = pool.split_at(if private { tm1_sl.len() } else { 0 });
    let mut acc = if private { copy } else { tm1_sl }.to_vec();
    acc.extend_from_slice(y_ovf);
    acc.extend_from_slice(&ovf_cnt[..count]);
    let mut work = pool.to_vec();
    work.extend_from_slice(&ovf_cnt[count..]);

    // q = (q[0]-1) + 2^(Q-1) + sum_{i=1..Q-1} (2*q[i]-1)*2^(i-1).
    // Signed rows make the carry ladder unconditional. Because y_ovf + ovf_cnt start
    // identically |0> on all shots, run the signed rows BEFORE adding 2^(Q-1)*tj_sl and
    // sign-extend acc progressively (each row needs at most 2 tail bits instead of B+1!).
    b.begin();
    for (&src, &dst) in tm1_sl.iter().zip(copy) { b.cx(src, dst); }
    if !tj_sl.is_empty() {
        let s = tj_sl.len();
        let mut active = (s + 1).min(acc.len());
        b.x(q0[0]);
        csub_fast(b, q0[0], &acc[..active], tj_sl, active, c0, h, &work, dirty);
        b.x(q0[0]);
        for (pos, &digit) in q0[1..].iter().take(acc.len()).enumerate() {
            let n = (acc.len() - pos).min(s);
            let end = pos + n;
            let next = (end + 2).min(acc.len());
            if next > active {
                for &q in &acc[active..next] { b.cx(acc[active - 1], q); }
                active = next;
            }
            let row = &acc[pos..active];
            let (body, tail) = row.split_at(n);
            let mut row_work = work.clone();
            row_work.extend_from_slice(&acc[active..]);
            let (anc, andc) = row_work.split_at(row_work.len().min(tail.len().saturating_sub(2)));
            b.x(digit);
            add_magnitude(b, digit, c0, body, &tj_sl[..n], tail, h, anc, dirty, andc);
            b.x(digit);
        }
        if active < acc.len() {
            for &q in &acc[active..] { b.cx(acc[active - 1], q); }
        }
        let top = q0.len() - 1;
        if top < acc.len() { add_unsigned(b, &acc[top..], tj_sl, false, c0, h, &work, dirty); }
    }
    let rec = if private { b.end_fresh_word(&acc) } else { b.end_carry_pair() };
    b.play(&rec, false);

    work.push(c0);
    b.x(ovf_cnt[0]);
    if count == 1 {
        work.push(h);
        fit_leading_digit(b, q0, tj_sl, acc_len, 0, q0.len(), ovf_cnt[0], ok_out, &work, dirty);
    } else {
        b.x(ovf_cnt[1]);
        b.and_c(ovf_cnt[0], ovf_cnt[1], h);
        fit_leading_digit(b, q0, tj_sl, acc_len, 0, q0.len(), h, ok_out, &work, dirty);
        b.and_u(ovf_cnt[0], ovf_cnt[1], h);
        b.x(ovf_cnt[1]);
    }
    b.x(ovf_cnt[0]);
    b.play(&rec, true);
}

/// Fused prediction observes the quotient alone. When there is room
/// for all its sign bits, align the numerator once instead of moving
/// the remainder by one on every digit. For shift < m, u < 2*d implies
/// u << shift < d << m. The remainder after digit k is in
/// [-d*2^k, d*2^k), so bit w+k is its sign. Later, narrower rows never
/// touch it. The row signs are private and independent of quotient writes.
/// For shift >= m no quotient is written and the whole rotation cancels.
fn wide_shifted_trial(
    b: &mut B, ext: &[QubitId], d: &[QubitId], shift: &[QubitId], q: &[QubitId],
    gate: Option<QubitId>, valid: QubitId, tmp: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId], saved: &[QubitId], release: bool,
) -> Vec<super::builder::G> {
    let (w, m) = (d.len(), q.len());
    assert_eq!(ext.len(), w + m);
    b.begin();
    if release { b.begin(); }
    rotate_reflections(b, ext, shift, false, 0, &mut saved.iter());
    for k in (0..m).rev() {
        let n = w + k;
        // The first trial subtracts. Later trials add for a negative
        // preceding remainder and subtract for a nonnegative one.
        let sign = if k + 1 == m { tmp } else { ext[n + 1] };
        b.x(sign);
        add_magnitude(b, sign, c0, &ext[k..n], d, &ext[n..n+1], h, &[], dirty, pool);
        b.x(sign);
    }
    if release {
        // Only the validity flag and digit writes need a gated inverse.
        // All row signs, the remainder and saved rotation bits are dead
        // once those writes finish. Their dual recreates them together.
        b.end_trial_step(&[ext, saved].concat());
    }
    b.begin();
    if m >= 1 << shift.len() {
        b.x(valid);
    } else {
        // Pick the cheaper of disjoint prefixes for `shift < m` vs complement `shift >= m`.
        let sl = shift.len();
        let cost_lt: usize = (0..sl).filter(|&k| (m >> k) & 1 != 0).map(|k| (sl - k).saturating_sub(1)).sum();
        let comp = (1usize << sl) - m;
        let cost_ge: usize = (0..sl).filter(|&k| (comp >> k) & 1 != 0).map(|k| (sl - k).saturating_sub(1)).sum();
        if cost_ge < cost_lt {
            b.x(valid);
            let mm = m - 1;
            for k in 0..sl {
                if (mm >> k) & 1 != 0 { continue; }
                for j in k + 1..sl {
                    if (mm >> j) & 1 == 0 { b.x(shift[j]); }
                }
                trial_mcx(b, &shift[k..], valid, pool, dirty);
                for j in k + 1..sl {
                    if (mm >> j) & 1 == 0 { b.x(shift[j]); }
                }
            }
        } else {
            // Disjoint prefixes for shift < m.
            for k in 0..sl {
                if m >> k & 1 == 0 { continue; }
                for j in k..sl {
                    if j == k || m >> j & 1 == 0 { b.x(shift[j]); }
                }
                trial_mcx(b, &shift[k..], valid, pool, dirty);
                for j in k..sl {
                    if j == k || m >> j & 1 == 0 { b.x(shift[j]); }
                }
            }
        }
    }
    let check = b.end();
    b.play(&check, false);
    let write = if let Some(g) = gate {
        b.and_c(valid, g, tmp);
        tmp
    } else { valid };
    for (&sign, &digit) in ext[w..].iter().zip(q) {
        b.cx(write, digit);
        b.ccx(write, sign, digit);
    }
    if let Some(g) = gate { b.and_u(valid, g, tmp); }
    b.play(&check, true);
    b.end()
}

/// Generate digits of u/d in order from the binary point. Stop writing
/// after digit s, but keep moving the remainder. All subsequent operations
/// on that remainder are private and replay backwards before it is read.
/// Thus a doubling is a free change of wire order plus one XOR, even on
/// the discarded suffix. Digit i goes to slot -i mod m. One final rotation
/// by s puts the written prefix at its usual weights s, ..., 0.
fn prefix_shifted_trial(
    b: &mut B, rem: &[QubitId], d: &[QubitId], shift: &[QubitId], q: &[QubitId],
    gate: Option<QubitId>, active: QubitId, tmp: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) -> Vec<super::builder::G> {
    prefix_shifted_rows(b, rem, d, shift, q, gate, active, tmp, c0, h, pool, dirty, true)
}

// A clean destination can lend its unwritten suffix to the adder.
// The compact caller instead supplies already rotated, borrowed slots
// and handles both rotations outside the digit record.
pub(super) fn prefix_shifted_rows(
    b: &mut B, rem: &[QubitId], d: &[QubitId], shift: &[QubitId], q: &[QubitId],
    gate: Option<QubitId>, active: QubitId, tmp: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId], clean: bool,
) -> Vec<super::builder::G> {
    let (w, m) = (d.len(), q.len());
    let short = rem.len() == w + 1;
    assert!(short || rem.len() == w + 2);
    assert!(m > 0);
    let mut r = rem.to_vec();
    let toggle = |b: &mut B, val: usize, start: usize| {
        let lits: Vec<_> = shift.iter().enumerate().skip(start)
            .map(|(k, &bit)| (bit, (val >> k) & 1 == 0)).collect();
        let mc_ws: &[QubitId] = if c0 == h { &[tmp, c0] } else { &[tmp, c0, h] };
        super::mask::mc_xor(b, &lits, active, mc_ws, dirty);
    };
    b.begin();
    // active = [s < m]. Out-of-window shifts never write a digit.
    let range = 1usize << shift.len();
    if m >= range {
        b.x(active);
    } else {
        for k in 0..shift.len() {
            if m >> k & 1 != 0 { toggle(b, m ^ (1 << k), k); }
        }
    }
    let mut previous = tmp;
    for i in 0..m {
        let slot = (m-i) % m;
        let mut work = pool.to_vec();
        // Only the forward pass can promise that unwritten digits are
        // clean. During playback some quotient bits will be retained.
        if clean && gate.is_none() { work.extend_from_slice(&q[1..=m-i-1]); }
        if i == 0 { b.x(tmp); } else { work.push(tmp); }
        add_magnitude(b, previous, c0, &r[..w], d, &r[w..], h, &[], dirty, &work);
        if i == 0 { b.x(tmp); }
        let sign = *r.last().unwrap();
        b.x(sign);
        if let Some(g) = gate {
            b.and_c(active, sign, tmp);
            b.ccx(g, tmp, q[slot]);
            b.and_u(active, sign, tmp);
        } else {
            b.ccx(active, sign, q[slot]);
        }
        b.x(sign);
        if i < range { toggle(b, i, 0); }
        if i+1 < m {
            if short {
                // The digit complements the sign on every retained row.
                // Doubling modulo 2^(w+1) preserves the next residual.
                // Skipped rows see the same arbitrary slots on return.
                b.x(sign);
                b.cx(q[slot], sign);
            } else {
                b.cx(r[w], sign);
            }
            r.rotate_right(1);
        }
        previous = q[slot];
    }
    if clean { barrel_rot(b, q, shift, false); }
    b.end()
}

/// The high quotient slots are borrowed and may be dirty. Rotate
/// them down by s before generating digits. For i <= s < m, slot
/// -i mod m then holds the clean bit s-i. Every subsequent row may
/// read arbitrary digits, but its write is disabled. Undo those rows
/// with the very same digits before rotating the slots back.
pub(super) fn compact_division(
    b: &mut B, u: &[QubitId], hi: &[QubitId], d: &[QubitId], shift: &[QubitId],
    q: &[QubitId], gate: Option<QubitId>, active: QubitId, tmp: QubitId,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let mut r = [u, hi].concat();
    let (w, m) = (d.len(), q.len());
    let short = hi.len() == 1;
    let digits = prefix_shifted_rows(b, &r, d, shift, q, gate, active, tmp, c0, h, pool, dirty, false);
    // This half of the pair knows all the digits. It needs no
    // active predicate, and can use that wire for the adder.
    b.begin();
    barrel_rot(b, q, shift, true);
    let mut work = [pool, &[active]].concat();
    let mut previous = tmp;
    for i in 0..m {
        if i == 0 { b.x(tmp); }
        add_magnitude(b, previous, c0, &r[..w], d, &r[w..], h, &[], dirty, &work);
        if i == 0 { b.x(tmp); work.push(tmp); }
        if i + 1 < m {
            if short {
                b.x(r[w]);
                b.cx(q[(m - i) % m], r[w]);
            } else {
                b.cx(r[w], r[w+1]);
            }
            r.rotate_right(1);
        }
        previous = q[(m-i) % m];
    }
    let rows = b.end();
    // On erase the rejected quotient is cleared from low to high.
    // Its preceding digit is still available for each inverse row.
    let erase = gate.is_some();
    if !erase {
        barrel_rot(b, q, shift, true);
        b.play(&digits, false);
        b.play(&rows, true);
    } else {
        b.play(&rows, false);
        b.play(&digits, true);
        barrel_rot(b, q, shift, false);
    }
}

/// Fused single-pass Step 0 predictor (cuts `top_prod_acc` and `div_shifted` by 2x!):
/// Computes `step0_ok = [tm1 + q0 * tj < 2^{ti}]` and `q0_act = step0_ok ? q0 : 0` in ONE `(D0, U0)` pass
/// and ONE forward+inverse `r_div` pass, leaving ALL internal scratch (`q0`, `U0`, `D0`, `lzr`, `y_ovf`) at `|0>`!
pub fn step0_predict_q0_fused(
    b: &mut B,
    r_reg: &[QubitId],  // len a_len = 256 - tprev
    tm1: &[QubitId],    // len tprev
    y_ovf: &[QubitId],  // len ti - tprev, clean |0> on entry/exit!
    tj: &[QubitId],     // len b_len = max(1, tprev)
    ti: usize,
    w: usize,
    q0_act: &[QubitId], // len q0_bits, |0> -> step0_ok ? q0 : 0
    step0_ok: QubitId,  // |0> -> step0_ok
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let a_len = r_reg.len();
    let b_len = tj.len();
    let tot = a_len + b_len;
    // Column zero has no shared product. Give its normalized divisor the
    // same precision as the later columns that reuse u.
    let room = super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize);
    let guard = if super::lehmer_pl::left_staged() && room < 2 * (w + 3) + 9 {
        2
    } else { super::lehmer_pl::shared_step0_guard() };
    let q0_bits = q0_act.len();

    let sr = a_len.min(w + 28);
    let st = b_len.min(w + 28);
    let r_top = &r_reg[a_len - sr..];
    let tj_top = &tj[b_len - st..];
    // At tprev == 0 (tm1 empty, tj == 1), allow q0_bits + 1 so clz(r_1) == q0_bits is never clipped.
    let lzr_max = if tm1.is_empty() {
        (q0_bits + 1).min(26).min(sr.saturating_sub(1))
    } else {
        26usize.min(sr.saturating_sub(1))
    };
    let lzt_max = 26usize.min(st.saturating_sub(1));

    let lzr = b.alloc_n(5);
    let d0_sh = b.alloc();
    let d0_ext = b.alloc_n(w + guard);
    let tmp = b.alloc();

    // Normalization changes lzr, so its opening includes the
    // leading-zero probes as well as the product and shift. Only
    // these private words survive until the quotient is ready.
    let pair = b.stage_words && super::lehmer_pl::narrow_staged();
    if pair { b.begin(); }
    b.begin();
    // The fit check leaves the shift live. D is clean at both probes.
    let r_rev: Vec<_> = r_top.iter().rev().copied().collect();
    let mut probe_pool = pool.to_vec();
    probe_pool.extend_from_slice(&d0_ext);
    probe_pool.push(d0_sh);
    probe_pool.extend_from_slice(&[c0, h]);
    v2_probe_pool(b, &r_rev, count_bits(&lzr, lzr_max), lzr_max, None, tmp, &probe_pool, dirty);
    let prep_lzr = b.end();
    b.play(&prep_lzr, false);

    // Hoist lzt out of d0_step when surplus pool exists without demoting wide_shifted_trial.
    let wide_req = q0_bits + w + guard;
    let hoist_lzt = st > 1
        && (pool.len() >= wide_req + 2 || (pool.len() >= 10 && pool.len() + 3 < wide_req));
    let (lzt_hoist, pool) = if hoist_lzt { pool.split_at(5) } else { (&[][..], pool) };
    let prep_lzt_h = if hoist_lzt {
        b.begin();
        let t_rev: Vec<_> = tj_top.iter().rev().copied().collect();
        let mut scratch = pool.to_vec();
        scratch.extend_from_slice(&d0_ext);
        scratch.push(d0_sh);
        scratch.extend_from_slice(&[c0, h]);
        v2_probe_pool(b, &t_rev, count_bits(lzt_hoist, lzt_max), lzt_max, None, tmp, &scratch, dirty);
        let rec = b.end();
        b.play(&rec, false);
        Some(rec)
    } else {
        None
    };

    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;
    let div_flags = 2;
    let (d0_aux, d0_lzt_rec, d0_body_rec) = {
        // The U register and division flags are idle throughout D preparation
        // and its inverse. Use the same budget for lzt and clean adder carries.
        let aux = b.alloc_n((w + guard + div_flags).max(5));
        let (lzt_loc, spare) = if hoist_lzt {
            (&[][..], &aux[..])
        } else {
            aux.split_at(5)
        };
        let lzt = if hoist_lzt { lzt_hoist } else { lzt_loc };
        let mut carry_pool = pool.to_vec();
        carry_pool.extend_from_slice(spare);
        carry_pool.extend_from_slice(y_ovf);
        b.begin();
        if st > 1 && !hoist_lzt {
            let t_rev: Vec<_> = tj_top.iter().rev().copied().collect();
            // The count straddles the D operation. Only the spare carries
            // are clean on both sides, and tmp is the prefix seed.
            let mut scratch = pool.to_vec();
            scratch.extend_from_slice(spare);
            scratch.extend_from_slice(&[c0, h]);
            v2_probe_pool(b, &t_rev, lzt, lzt_max, None, tmp, &scratch, dirty);
        }
        let p_lzt = b.end();
        b.play(&p_lzt, false);
        carry_pool.push(tmp);

        b.begin();
        let s_d = (sr + st).saturating_sub(w + guard);
        let (cut_r, cut_t) = product_cuts(s_d, sr, st, true);
        b.begin();
        // The product never needs more carry wires than output bits.
        let (carries, spare) = carry_pool.split_at(d0_ext.len().min(carry_pool.len()));
        let mut saved = spare.iter();
        rotate_reflections(b, r_top, count_bits(&lzr, lzr_max), false, cut_r, &mut saved);
        if st > 1 {
            rotate_reflections(b, tj_top, count_bits(lzt, lzt_max), false, cut_t, &mut saved);
        }
        let align = b.end();
        b.play(&align, false);
        top_prod_acc_signed(b, &d0_ext, r_top, tj_top, s_d, false, c0, h, carries, dirty);
        b.play(&align, true);
        let top_i = w + guard - 1;
        b.x(d0_ext[top_i]);
        b.cx(d0_ext[top_i], d0_sh);
        b.x(d0_ext[top_i]);
        for j in (1..w + guard).rev() {
            cswap_regs(b, d0_sh, &[d0_ext[j]], &[d0_ext[j - 1]]);
        }
        if st > 1 {
            add_mod2k_c(b, &lzr, lzt, None, tmp, dirty);
        }
        add_const_u64(b, &lzr, 1, Some(d0_sh), false, dirty);
        if tot > 256 {
            add_const_u64(b, &lzr, (tot - 256) as u64, None, true, dirty);
        }
        let p_body = b.end_carry_pair();
        b.play(&p_body, false);

        b.play(&p_lzt, true);
        b.free_n(&aux);
        (aux, p_lzt, p_body)
    };

    let normalized = if pair {
        let out = [&lzr[..], &d0_ext, &[d0_sh], lzt_hoist].concat();
        let rec = b.end_fresh_word(&out);
        b.play(&rec, false);
        Some(rec)
    } else { None };

    {
        let u0_ext = b.alloc_n(w + guard);
        let flags = b.alloc_n(div_flags);
        // When the base work pool already covers w + guard carries, pair forward+reverse
        // prep_u with end_carry_pair() (zero cmp_phase); otherwise borrow q0_act on forward.
        let base_work = [pool, &flags, y_ovf, &[tmp]].concat();
        let paired_u = if base_work.len() >= w + guard || (b.stage_words && super::lehmer_pl::narrow_staged()) {
            b.begin();
            if !tm1.is_empty() {
                top_prod_min_rows(b, &u0_ext, r_reg, tm1, 256 - w - guard,
                                  false, c0, h, &base_work, dirty);
            }
            for &q in &u0_ext { b.x(q); }
            let rec = if pair { b.end_fresh_word(&u0_ext) } else { b.end_carry_pair() };
            b.play(&rec, false);
            Some(rec)
        } else {
            let mut work = base_work.clone();
            work.extend_from_slice(q0_act);
            work.push(step0_ok);
            b.begin();
            if !tm1.is_empty() {
                top_prod_min_rows(b, &u0_ext, r_reg, tm1, 256 - w - guard,
                                  false, c0, h, &work, dirty);
            }
            for &q in &u0_ext { b.x(q); }
            let rec = b.end();
            b.play(&rec, false);
            None
        };

        let u_hi = &flags[..2];
        let mut rem = u0_ext.clone();
        rem.extend_from_slice(u_hi);
        // Alignment needs m-2 extra wires. The staged narrow path
        // can block the ripple when the remaining bank is short.
        let wide = q0_act.len() >= 3 && pool.len() >= q0_act.len() +
            if b.stage_words && super::lehmer_pl::narrow_staged() { 5 } else { w + guard - 3 };
        let extra = if wide { q0_act.len() - 2 } else { 0 };
        let (pad, pool) = pool.split_at(extra);
        rem.extend_from_slice(pad);
        // The saved swaps span both trials and the intervening fit
        // check. Reserve the wider of its accumulator and the divisor.
        let outer = super::lehmer_pl::lehmer_outer_q_cap();
    let fit_keep_default = if matches!(outer, 764 | 850 | 900) || outer >= 1000 { 18usize } else { 28usize };
        let fit_keep = std::env::var("LEHMER_FIT_KEEP").ok().and_then(|s| s.parse().ok()).unwrap_or(fit_keep_default);
        let keep = (w + guard).max(ti - tm1.len().saturating_sub(fit_keep) + 1);
        let (pool, saved) = pool.split_at(if wide { keep.min(pool.len()) } else { pool.len() });
        let divide = |b: &mut B, gate: Option<QubitId>| {
            let mut work = [pool, &y_ovf[1..]].concat();
            if gate.is_none() { work.push(step0_ok); }
            if wide {
                wide_shifted_trial(b, &rem, &d0_ext, &lzr, q0_act, gate,
                                   y_ovf[0], tmp, c0, h, &work, dirty, saved, false)
            } else {
                prefix_shifted_trial(b, &rem, &d0_ext, &lzr, q0_act, gate,
                                   y_ovf[0], tmp, c0, h, &work, dirty)
            }
        };
        let forward = divide(b, None);
        b.play(&forward, false);

        check_t_next0_fits_inplace_buf(b, tm1, y_ovf, tj, q0_act, ti, step0_ok,
                                      &[tmp], c0, h, pool, dirty);

        let reverse = divide(b, Some(step0_ok));
        b.x(step0_ok);
        b.play(&reverse, true);
        b.x(step0_ok);
        // Reverse playback also undid the output permutation.
        if !wide { barrel_rot(b, q0_act, &lzr, false); }

        if let Some(rec) = paired_u {
            b.play(&rec, true);
        } else {
            b.begin();
            if !tm1.is_empty() {
                top_prod_min_rows(b, &u0_ext, r_reg, tm1, 256 - w - guard,
                                  false, c0, h, &base_work, dirty);
            }
            for &q in &u0_ext { b.x(q); }
            let rec = b.end();
            b.play(&rec, true);
        }
        b.free_n(&flags);
        b.free_n(&u0_ext);
    }

    if let Some(rec) = normalized {
        b.play(&rec, true);
    } else {
        let aux_rev = b.alloc_n(d0_aux.len());
        assert_eq!(aux_rev, d0_aux);
        b.play(&d0_lzt_rec, false);
        b.play(&d0_body_rec, true);
        b.play(&d0_lzt_rec, true);
        b.free_n(&aux_rev);
        if let Some(rec) = prep_lzt_h { b.play(&rec, true); }
        b.play(&prep_lzr, true);
    }
    b.allow_rec_free = prev_allow;
    b.free(tmp);
    b.free_n(&d0_ext);
    b.free(d0_sh);
    b.free_n(&lzr);
}

/// Fused Step-0 quotient predictor reusing an already-computed `u_shared = top_prod_min_rows(r_reg, tj, 256 - n)`:
/// eliminates `d0_ext`, `v2_probe(r_top)`, `v2_probe(tj_top)`, `barrel_rot(r_top, tj_top)`, and `d0_sh`!
/// `u_shared` is restored bit-identically on exit so `common_trial` reuses it directly.
pub fn step0_predict_q0_from_u(
    b: &mut B,
    r_reg: &[QubitId],
    tm1: &[QubitId],
    y_ovf: &[QubitId],
    tj: &[QubitId],
    u_shared: &[QubitId],
    ti: usize,
    w: usize,
    q0_act: &[QubitId],
    step0_ok: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let n = u_shared.len();
    // Match the fused predictor and its scratch reservation.
    let guard = super::lehmer_pl::shared_step0_guard();
    let wg = w + guard;
    let q0_bits = q0_act.len();
    assert!(n >= wg && !tm1.is_empty());
    let lzu_max = (q0_bits + 1).min(30).min(n.saturating_sub(1));

    let lzu = b.alloc_n(5);
    let tmp = b.alloc();
    let u0_ext = b.alloc_n(wg);
    let flags = b.alloc_n(2);

    let lzu_bits = count_bits(&lzu, lzu_max);
    let u_top_len = (lzu_max + 1).min(n);
    b.begin();
    let u_rev: Vec<_> = u_shared[n - u_top_len..].iter().rev().copied().collect();
    let mut probe_pool = pool.to_vec();
    probe_pool.extend_from_slice(&u0_ext);
    probe_pool.extend_from_slice(&flags);
    probe_pool.extend_from_slice(&[c0, h]);
    v2_probe_pool(b, &u_rev, lzu_bits, lzu_max, None, tmp, &probe_pool, dirty);
    let history = b.stage_words && super::lehmer_pl::staged_v4();
    let prep_lzu = if history { b.end_fresh_word(lzu_bits) } else { b.end() };
    b.play(&prep_lzu, false);

    // Rotate u_shared left by lzu (discarding low n - wg bits, restored on reverse playback).
    // Reserve saved swaps only from surplus pool above what wide_shifted_trial + fit check need.
    let outer = super::lehmer_pl::lehmer_outer_q_cap();
    let fit_keep_default = if matches!(outer, 764 | 850 | 900) || outer >= 1000 { 18usize } else { 28usize };
    let fit_keep = std::env::var("LEHMER_FIT_KEEP").ok().and_then(|s| s.parse().ok()).unwrap_or(fit_keep_default);
    // Reserve both the private copy and a ripple bank before lending
    // the surplus to either of the two rotations.
    let fit_bank = if history && super::lehmer_pl::narrow_staged() { 2 * tm1.len().min(fit_keep) + 2 } else { 0 };
    let wide_need = q0_bits.saturating_sub(2) + wg.max(ti - tm1.len().saturating_sub(fit_keep) + 1).max(fit_bank);
    let rot_u_need = rot_pairs_discard(n, lzu_bits.len(), n - wg);
    let (pool_main, rot_saved) = if pool.len() > wide_need {
        let take_rot = (pool.len() - wide_need).min(rot_u_need);
        pool.split_at(pool.len() - take_rot)
    } else {
        (pool, &[][..])
    };
    b.begin();
    rotate_reflections(b, u_shared, lzu_bits, false, n - wg, &mut rot_saved.iter());
    let rot_u = b.end();
    b.play(&rot_u, false);
    let d_norm = &u_shared[n - wg..];

    let base_work = [pool_main, &flags, y_ovf, &[tmp]].concat();
    let narrow = history && super::lehmer_pl::narrow_staged();
    let paired_u = if base_work.len() >= wg || narrow {
        b.begin();
        top_prod_min_rows(b, &u0_ext, r_reg, tm1, 256 - wg, false, c0, h, &base_work, dirty);
        for &q in &u0_ext { b.x(q); }
        let rec = if history { b.end_fresh_word(&u0_ext) } else { b.end_carry_pair() };
        b.play(&rec, false);
        Some(rec)
    } else {
        let mut work = base_work.clone();
        work.extend_from_slice(q0_act);
        work.push(step0_ok);
        b.begin();
        top_prod_min_rows(b, &u0_ext, r_reg, tm1, 256 - wg, false, c0, h, &work, dirty);
        for &q in &u0_ext { b.x(q); }
        let rec = b.end();
        b.play(&rec, false);
        None
    };

    let mut rem = u0_ext.clone();
    rem.extend_from_slice(&flags);
    // A packed remainder needs only q0_bits-2 pad wires. Leave a
    // small ripple bank for the fit check and borrow y_ovf for the
    // remaining additions instead of repeating the prefix division.
    let wide = q0_bits >= 3 && pool_main.len() >= q0_bits + if narrow { 5 } else { wg - 3 };
    let extra = if wide { q0_bits - 2 } else { 0 };
    let (pad, pool_div) = pool_main.split_at(extra);
    rem.extend_from_slice(pad);
    let keep = wg.max(ti - tm1.len().saturating_sub(fit_keep) + 1).max(fit_bank);
    let (pool_div, saved) = pool_div.split_at(if wide { keep.min(pool_div.len()) } else { pool_div.len() });
    let release = history && wide && paired_u.is_some();
    let divide = |b: &mut B, gate: Option<QubitId>| {
        let mut work = [pool_div, &y_ovf[1..]].concat();
        if gate.is_none() && !release { work.push(step0_ok); }
        if wide {
            wide_shifted_trial(b, &rem, d_norm, &lzu, q0_act, gate, y_ovf[0], tmp, c0, h, &work, dirty, saved, release)
        } else {
            prefix_shifted_trial(b, &rem, d_norm, &lzu, q0_act, gate, y_ovf[0], tmp, c0, h, &work, dirty)
        }
    };
    let forward = divide(b, None);
    b.play(&forward, false);

    check_t_next0_fits_inplace_buf(b, tm1, y_ovf, tj, q0_act, ti, step0_ok, &[tmp], c0, h, pool_div, dirty);

    let reverse = divide(b, Some(step0_ok));
    b.x(step0_ok);
    b.play(&reverse, true);
    b.x(step0_ok);
    if !wide { barrel_rot(b, q0_act, &lzu, false); }

    if let Some(rec) = paired_u {
        if release { b.close_after_trial(&rec, &[]); } else { b.play(&rec, true); }
    } else {
        b.begin();
        top_prod_min_rows(b, &u0_ext, r_reg, tm1, 256 - wg, false, c0, h, &base_work, dirty);
        for &q in &u0_ext { b.x(q); }
        let rec = b.end();
        b.play(&rec, true);
    }

    b.play(&rot_u, true);
    b.play(&prep_lzu, true);

    b.free_n(&flags);
    b.free_n(&u0_ext);
    b.free(tmp);
    b.free_n(&lzu);
}

/// Complete Sub-step 1.0 of `H_col(i)`:
///   - Computes `step0_ok = [t_{j-1} + q0 * t_j < 2^{ti}]`
///   - If `step0_ok == 1`: advances `(y_reg, q_reg)` from `(t_{j-1}, t_j)` to `(t_j, t_{j+1})` IN PLACE!
///   - Leaves ALL scratch (`q0`, `U0`, `D0`, `lzr`, `lzt`) at `|0>` (100% uncomputed)!
pub fn step0_predict_and_advance(
    b: &mut B,
    r_reg: &[QubitId],  // len 256 - tprev
    y_reg: &[QubitId],  // len ti (bits 0..tprev hold t_{j-1}, tprev..ti are |0>)
    q_reg: &[QubitId],  // len ti (bits 0..b_len hold t_j, rest |0>)
    tprev: usize,
    ti: usize,
    w: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let b_len = tprev.max(1);
    let q0 = b.alloc_n(q0_bits);
    // 1. Predict q0 (all shots)
    step0_predict_q0(b, r_reg, &y_reg[..tprev], &q_reg[..b_len], w, &q0, None, false, c0, h, pool, dirty);
    // 2. Check step0_ok = [tm1 + q0 * tj < 2^{ti}]
    check_t_next0_fits(b, &y_reg[..tprev], &q_reg[..b_len], &q0, ti, step0_ok, c0, h, pool, dirty);
    // 3. Controlled on step0_ok: div_rem_inv(y_reg, q_reg[..b_len], q0) -> y_reg becomes t_{j+1} AND q0 erased on active shots!
    div_rem_inv(b, y_reg, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, pool, dirty);
    cswap_regs(b, step0_ok, y_reg, q_reg);
    // 4. Erase q0 on INACTIVE shots (`step0_ok == 0`, where y_reg/q_reg were NOT modified!)
    b.x(step0_ok);
    step0_predict_q0(b, r_reg, &y_reg[..tprev], &q_reg[..b_len], w, &q0, Some(step0_ok), true, c0, h, pool, dirty);
    b.x(step0_ok);
    b.free_n(&q0);
}

/// Update the two consecutive denominators and consume an accepted digit.
/// At the second digit the previous denominator is one, even when the
/// current denominator is also one. Removing it makes the remainder strict.
pub(super) fn advance_denominators(
    b: &mut B, s: usize, ok: QubitId, prev: &[QubitId], cur: &[QubitId],
    q: &[QubitId], c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    if s == 0 {
        cswap_regs(b, ok, prev, q);
    } else {
        if s == 1 { b.cx(ok, prev[0]); }
        if pool.len() >= q.len() + 2 {
            div_rem_nr_inv(b, prev, cur, q, Some(ok), c0, h, pool, dirty);
        } else {
            div_rem_inv(b, prev, cur, q, Some(ok), c0, h, pool, dirty);
        }
        if s == 1 { super::frogdrop::inc_mixed(b, ok, prev, pool, dirty); }
    }
    cswap_regs(b, ok, prev, cur);
}

/// Prepare U, V and (for a fused payload trial) dw from one pair of
/// leading-zero probes. U and V share R's alignment. U and dw share T's. When
/// low_v is available, retain the full V product until inverse playback.
/// Otherwise U serves as V's temporary product before its own computation.
pub(super) fn prepare_prediction_inputs(
    b: &mut B, r_top: &[QubitId], tj_top: &[QubitId], q_reg: &[QubitId],
    b_len: usize, lzt_max: usize, step0_ok: QubitId, u: &[QubitId], v: &[QubitId],
    low_v: &[QubitId], payload: Option<(&[QubitId], &[QubitId])>, inverse: bool, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    let w = v.len();
    let guard = u.len() - w;
    let keep = !low_v.is_empty();
    let lzr = b.alloc_n(5);
    let lzt = b.alloc_n(5);
    let tmp = b.alloc();
    // Until the dw product, dw is clean. Borrow its low end to extend
    // V's temporary product, and return it before touching dw itself.
    // In reverse, undo dw first so that the same borrowing order holds.
    let pad_len = if keep { 0 } else { lzt_max };
    let borrowed = payload.map_or(&[][..], |(_, dw)| &dw[..dw.len().min(pad_len)]);
    // Copy the high part first when the normalized V product would
    // exceed the cap. Its low output slots are still clean, so lend
    // them to the product. Recompute the remaining part modulo the
    // smaller radix using exactly the same signed rows and binary point.
    let split = if !keep && payload.is_none() && super::lehmer_pl::narrow_staged() {
        (b.live as usize + pad_len).saturating_sub(super::lehmer_pl::lehmer_q_cap())
            .min(w / 2).min(pad_len)
    } else { 0 };
    let pad = b.alloc_n(pad_len - borrowed.len() - split);
    let product = if keep { [low_v, v].concat() } else { [u, borrowed, &pad, &v[..split]].concat() };
    assert_eq!(product.len(), u.len() + lzt_max);
    let free = super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize);
    let extra = b.alloc_n(free.min((product.len() + 8).saturating_sub(pool.len())));
    let work = [pool, &extra].concat();
    // Lend the rest of dw to V, then its full width to U. Both
    // products return their clean carry wires before the next product.
    let buffer = payload.map_or(&[][..], |(_, dw)| dw);
    let v_pool = if keep { [u, buffer, &work].concat() }
                 else { [&buffer[borrowed.len()..], &work].concat() };
    let (carries, spare) = work.split_at(u.len().min(work.len()));
    let u_pool = [carries, buffer, &pad].concat();

    // R is shared by both products. Keep the union of their read sets.
    let shift_v = (r_top.len() + b_len).saturating_sub(product.len());
    let shift_u = (r_top.len() + tj_top.len()).saturating_sub(u.len());
    let (cut_u, cut_t) = product_cuts(shift_u, r_top.len(), tj_top.len(), true);
    let (a, d, cut_v) = if q_reg.len() >= r_top.len() {
        (q_reg, r_top, product_cuts(shift_v, q_reg.len(), r_top.len(), true).1)
    } else {
        (r_top, q_reg, product_cuts(shift_v, r_top.len(), q_reg.len(), true).0)
    };
    let lr = 26.min(r_top.len() - 1);
    let cr = count_bits(&lzr, lr);
    let ct = count_bits(&lzt, lzt_max);
    b.begin();
    let rev_r: Vec<_> = r_top.iter().rev().copied().collect();
    let rev_t: Vec<_> = tj_top.iter().rev().copied().collect();
    v2_probe_pool(b, &rev_r, cr, lr, Some(step0_ok), tmp, &work, dirty);
    v2_probe_pool(b, &rev_t, ct, lzt_max, Some(step0_ok), tmp, &work, dirty);
    barrel_high(b, r_top, cr, cut_v.min(cut_u));
    let normalize = b.end();

    b.begin();
    top_prod_acc_signed(b, &product, a, d, shift_v, false, c0, h, &v_pool, dirty);
    for &q in &product { b.x(q); }
    // Preserve low_v as well when its contents survive this call.
    if keep {
        barrel_high(b, &product[guard..], ct, 0);
    } else {
        // Only a copy into v separates this alignment from its inverse.
        rotate_reflections(b, &product[guard..], ct, false, lzt_max, &mut v_pool.iter());
    }
    // Saved reflection differences occupy the carry bank too. Include
    // them in the fresh word for both the full and low product.
    let paired_v = !keep && b.stage_words && payload.is_none() && super::lehmer_pl::slim_staged();
    let make_v = if keep { b.end() } else if paired_v { b.end_fresh_word(&[&product[..], &v_pool].concat()) } else { b.end_carry_pair() };

    b.begin();
    b.play(&make_v, false);
    if !keep {
        for (&src, &dst) in product[guard + lzt_max + split..].iter().zip(&v[split..]) {
            b.cx(src, dst);
        }
        b.play(&make_v, true);
        if split != 0 {
            let low = &product[..guard + lzt_max + split];
            let bank = [&v_pool[..], &product[low.len()..product.len()-split]].concat();
            b.begin();
            top_prod_acc_signed(b, low, a, d, shift_v, false, c0, h, &bank, dirty);
            for &q in low { b.x(q); }
            rotate_reflections(b, &low[guard..], ct, false, lzt_max, &mut bank.iter());
            let rec = if paired_v { b.end_fresh_word(&[low, &bank].concat()) } else { b.end_carry_pair() };
            b.play(&rec, false);
            for (&src, &dst) in low[guard + lzt_max..].iter().zip(v) { b.cx(src, dst); }
            b.play(&rec, true);
        }
    }
    b.begin();
    // T stays aligned across both products. The nested D alignment
    // uses only the remaining wires, then unwinds first.
    let mut saved = spare.iter();
    rotate_reflections(b, tj_top, ct, false, cut_t, &mut saved);
    let align_t = b.end();
    b.play(&align_t, false);
    top_prod_acc_signed(b, u, r_top, tj_top, shift_u, false, c0, h, &u_pool, dirty);
    if let Some((d_top, dw)) = payload {
        assert_eq!(r_top.len(), d_top.len());
        assert_eq!(u.len(), dw.len());
        b.begin();
        rotate_reflections(b, d_top, cr, false, cut_u, &mut saved);
        let align_d = b.end();
        b.play(&align_d, false);
        top_prod_acc_signed(b, dw, d_top, tj_top, shift_u, false, c0, h, carries, dirty);
        b.play(&align_d, true);
    }
    b.play(&align_t, true);
    let products = b.end();

    b.play(&normalize, false);
    b.play(&products, inverse);
    b.play(&normalize, true);
    b.free_n(&extra);
    b.free_n(&pad);
    b.free(tmp);
    b.free_n(&lzt);
    b.free_n(&lzr);
}

/// Shared read-only Lehmer trial for payload Pass 1 and inverse Part A.
/// The first rejection freezes the denominators and parity. Both operand
/// pairs and the trial quotient are private until inverse replay. Alternate
/// their views unconditionally, since only a still-active step reads them.
pub(super) fn predict_denominators(
    b: &mut B, u: &[QubitId], v: &[QubitId], th_prev: &[QubitId], th_cur: &[QubitId],
    step0_ok: QubitId, m_lim: usize, a_col: &[QubitId], c_col: &[QubitId],
    cp: &[QubitId], m_par_col: QubitId, c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    predict_trial(b, u, v, th_prev, th_cur, step0_ok, m_lim, a_col, c_col, cp,
                  m_par_col, c0, h, pool, dirty, None, super::lehmer_pl::lehmer_local_tape_enabled());
}

/// Local quotient storage is private to the recorded computation. The
/// first two digits use zero matrix entries, so only s >= 2 needs space.
pub(super) fn history_width(width: usize, steps: usize) -> usize {
    (2..steps).map(|s| super::lehmer_pl::fib_e_bits(width, s)).sum()
}

pub(super) fn history_width_rev(width: usize, steps: usize) -> usize {
    (2..steps)
        .map(|s| super::lehmer_pl::fib_e_bits(width, s))
        .filter(|&eb| eb > 1)
        .sum()
}

pub(super) fn alloc_history(b: &mut B, width: usize, steps: usize) -> Vec<Vec<QubitId>> {
    (0..steps).map(|s| if s < 2 { vec![] } else {
        b.alloc_n(super::lehmer_pl::fib_e_bits(width, s))
    }).collect()
}

pub(super) fn alloc_history_rev(b: &mut B, width: usize, steps: usize) -> Vec<Vec<QubitId>> {
    (0..steps).map(|s| {
        let eb = super::lehmer_pl::fib_e_bits(width, s);
        if s < 2 || eb <= 1 { vec![] } else { b.alloc_n(eb) }
    }).collect()
}

/// Fresh non-restoring division. With unequal widths the caller must
/// guarantee A < 2^m D when enabled. Equal widths also allow saturation.
/// A disabled input can be arbitrary, including D=0.
fn fresh_division_fit(
    b: &mut B, a: &[QubitId], d: &[QubitId], q: &[QubitId], enable: QubitId,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let (dn, m) = (d.len(), q.len());
    let n = a.len().min(dn + m);
    let split = n.saturating_sub(dn);
    // Each clamped input has a retained delta. Only the remaining
    // ripple bank can be blocked, just as for an equal-width word.
    let need = if split == 0 { 3 } else if b.stage_words && super::lehmer_pl::narrow_staged() { split + 2 + if super::lehmer_pl::slim_staged() { 1 } else { dn.min(8) } } else { n + 2 };
    if dn == 0 || dn > n || m < 2 || pool.len() < need {
        fresh_division_fixed_top(b, a, d, q, enable, c0, h, pool, dirty);
        return;
    }
    let (flags, work) = pool.split_at(split + 2);
    let (&d_flag, a_flags) = flags.split_last().unwrap();
    let y = d[dn - 1];
    // On disabled lanes force bits dn-1..n of A to ones, and the
    // top bit of D to zero. Keep the deltas until after restoration.
    b.x(enable);
    for (&x, &flag) in a[dn - 1..n].iter().zip(a_flags) {
        b.x(x);
        b.and_c(enable, x, flag);
        b.x(x);
        b.cx(flag, x);
    }
    b.and_c(enable, y, d_flag);
    b.cx(d_flag, y);
    b.x(enable);

    // Initially -2^(dn-1) <= A'-2^n < 0 when disabled. After row k,
    // A'-2^n-2^k D' lies in [-2^(dn+k),0), so every digit is zero.
    // Active rows have -2^k D <= R < 2^k D by the quotient bound.
    // Even on saturation with dn=n the upper bound R <= A suffices.
    let ext = [&a[..n], &q[split..]].concat();
    for &bit in &q[split..(m - 1).max(split)] { b.x(bit); b.cx(enable, bit); }
    for k in (0..m).rev() {
        let (body, top) = ext[k..=dn+k].split_at(dn);
        let flip = |b: &mut B| {
            for &bit in body {
                if k + 1 < m { b.cx(q[k + 1], bit); } else { b.x(bit); }
            }
        };
        // Complementing the target on both sides changes +D to -D.
        // The two complements on the top carry cancel. For the first
        // row the top wire is fresh if it lies above the dividend.
        flip(b);
        if k + 1 == m && k >= split {
            add_tail_core(b, AddAction::FreshCarry, c0, body, d, top, h, &[], dirty, work);
            b.cx(enable, top[0]);
        } else {
            add_tail_core(b, AddAction::Sum, c0, body, d, top, h, &[], dirty, work);
            if k < split {
                // Move the sign to q[k], leaving zero on active lanes
                // and the clamped one on disabled lanes.
                b.cx(top[0], q[k]);
                b.cx(q[k], top[0]);
                b.x(top[0]);
                b.cx(enable, top[0]);
            }
            b.x(q[k]);
        }
        flip(b);
    }
    b.x(q[0]);
    cadd_fast(b, q[0], &a[..dn], d, dn, c0, h, work, dirty);
    b.x(q[0]);

    // The original masked inputs have returned on every disabled
    // lane. Active deltas are zero whatever the remainder.
    b.x(enable);
    b.cx(d_flag, y);
    b.and_u(enable, y, d_flag);
    for (&x, &flag) in a[dn - 1..n].iter().zip(a_flags) {
        b.cx(flag, x);
        b.x(x);
        b.and_u(enable, x, flag);
        b.x(x);
    }
    b.x(enable);
}

/// Preserve saturation for general calls without a quotient bound.
pub(super) fn fresh_division(
    b: &mut B, a: &[QubitId], d: &[QubitId], q: &[QubitId], enable: QubitId,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    if super::lehmer_pl::staged_v4() && a.len() == d.len() {
        fresh_division_fit(b, a, d, q, enable, c0, h, pool, dirty);
    } else {
        fresh_division_fixed_top(b, a, d, q, enable, c0, h, pool, dirty);
    }
}

/// Divide equal words into a fresh, initially zero quotient. The row
/// at weight 2^k needs just two high bits past the shifted divisor.
/// One scratch wire below q lets the high sign land directly in q[k].
/// If disabled, sign-extend A - 2^n. After row k the value is then
/// A - 2^n - 2^k D, always negative even for D=0, and each digit is
/// zero. The final correction leaves just the disabled sign to erase.
fn fresh_division_fixed_top(
    b: &mut B, a: &[QubitId], d: &[QubitId], q: &[QubitId], enable: QubitId,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let n = a.len();
    let dn = d.len();
    if dn == 0 || dn > n || q.len() < 2 || pool.is_empty() {
        div_rem_fixed(b, a, d, q, Some(enable), c0, h, pool, dirty);
        return;
    }
    if dn < n && pool.len() >= 2 {
        let (signs, work) = pool.split_at(2);
        let (sign0, sign1) = (signs[0], signs[1]);
        let split = n - dn;
        let m = q.len();
        let mut ext = Vec::with_capacity(n + 2 + m.saturating_sub(split + 1));
        ext.extend_from_slice(a);
        ext.push(sign0);
        ext.push(sign1);
        if split + 1 < m {
            ext.extend_from_slice(&q[split + 1..]);
        }
        for &bit in &ext[n..] { b.x(bit); b.cx(enable, bit); }
        for k in (0..m).rev() {
            let top_k = (n + 2).max(k + dn + 2);
            let row = &ext[k..top_k];
            let flip = |b: &mut B| {
                for &bit in row {
                    if k + 1 < m { b.cx(q[k + 1], bit); } else { b.x(bit); }
                }
            };
            flip(b);
            let (body, tl) = row.split_at(dn);
            let used_anc = tl.len().saturating_sub(2).min(work.len());
            let (anc, andc) = work.split_at(used_anc);
            add_tail_core(b, AddAction::Sum, c0, body, d, tl, h, anc, dirty, andc);
            flip(b);
            if k <= split {
                b.cx(sign1, q[k]);
            }
            b.x(q[k]);
        }
        b.cx(q[0], sign1);
        b.x(sign1);
        b.x(q[0]);
        let mut rest_work = work.to_vec();
        rest_work.push(sign1);
        cadd_fast(b, q[0], &ext[..n + 1], d, n + 1, c0, h, &rest_work, dirty);
        b.x(q[0]);
        b.x(sign0);
        b.cx(enable, sign0);
        return;
    }
    let (sign, work) = pool.split_first().unwrap();
    let ext = [a, &pool[..1], q].concat();
    for &bit in &ext[n..] { b.x(bit); b.cx(enable, bit); }
    for k in (0..q.len()).rev() {
        let row = &ext[k..k+n+2];
        let flip = |b: &mut B| {
            for &bit in row {
                if k+1 < q.len() { b.cx(q[k+1], bit); } else { b.x(bit); }
            }
        };
        flip(b);
        if dn == n {
            add_tail_core(b, AddAction::Sum, c0, &row[..n], d, &row[n..], h, &[], dirty, work);
        } else {
            let (body, tl) = row.split_at(dn);
            let used_anc = tl.len().saturating_sub(2).min(work.len());
            let (anc, andc) = work.split_at(used_anc);
            add_tail_core(b, AddAction::Sum, c0, body, d, tl, h, anc, dirty, andc);
        }
        flip(b);
        b.x(q[k]);
    }
    b.x(q[0]);
    cadd_fast(b, q[0], &ext[..=n], d, n+1, c0, h, work, dirty);
    b.x(q[0]);
    b.x(*sign);
    b.cx(enable, *sign);
}

/// Unrestored variant of `fresh_division` for the penultimate Euclid step:
/// leaves `sign0_out` live and omits the final `cadd_fast` restoration (`~3*dn` T saved per call,
/// reversed cleanly when the enclosing `end_carry_pair()` plays backward).
/// On `enable == 1 && q[0] == 1`, `a[0..n] = r`; on `enable == 1 && q[0] == 0`, `a[0..n] = 2^n + r - d`.
pub(super) fn fresh_division_unrestored(
    b: &mut B, a: &[QubitId], d: &[QubitId], q: &[QubitId], enable: QubitId,
    sign0_out: QubitId, c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) -> bool {
    let n = a.len();
    let dn = d.len();
    if dn == 0 || dn > n || q.len() < 2 || (dn < n && pool.is_empty()) {
        return false;
    }
    if dn < n {
        let (&sign1, work) = pool.split_first().unwrap();
        let sign0 = sign0_out;
        let split = n - dn;
        let m = q.len();
        let mut ext = Vec::with_capacity(n + 2 + m.saturating_sub(split + 1));
        ext.extend_from_slice(a);
        ext.push(sign0);
        ext.push(sign1);
        if split + 1 < m {
            ext.extend_from_slice(&q[split + 1..]);
        }
        for &bit in &ext[n..] { b.x(bit); b.cx(enable, bit); }
        for k in (0..m).rev() {
            let top_k = (n + 2).max(k + dn + 2);
            let row = &ext[k..top_k];
            let flip = |b: &mut B| {
                for &bit in row {
                    if k + 1 < m { b.cx(q[k + 1], bit); } else { b.x(bit); }
                }
            };
            flip(b);
            let (body, tl) = row.split_at(dn);
            let used_anc = tl.len().saturating_sub(2).min(work.len());
            let (anc, andc) = work.split_at(used_anc);
            add_tail_core(b, AddAction::Sum, c0, body, d, tl, h, anc, dirty, andc);
            flip(b);
            if k <= split {
                b.cx(sign1, q[k]);
            }
            b.x(q[k]);
        }
        b.cx(q[0], sign1);
        b.x(sign1);
        return true;
    }
    let ext = [a, &[sign0_out], q].concat();
    for &bit in &ext[n..] { b.x(bit); b.cx(enable, bit); }
    for k in (0..q.len()).rev() {
        let row = &ext[k..k + n + 2];
        let flip = |b: &mut B| {
            for &bit in row {
                if k + 1 < q.len() { b.cx(q[k + 1], bit); } else { b.x(bit); }
            }
        };
        flip(b);
        add_tail_core(b, AddAction::Sum, c0, &row[..n], d, &row[n..], h, &[], dirty, pool);
        flip(b);
        b.x(q[k]);
    }
    true
}

/// Two-bit binary Euclidean tape for the non-payload columns. The
/// ordinary divider remains available when it costs less or space is tight.
/// One digit q takes 2*floor(log2(q))+1 steps: double the divisor, take
/// the leading one and descend through the remaining binary places.
///
/// For 0<=r<=1, (q+r+1/3)/(1+r/3) >= 2^((2*floor(log2(q))+1)/2.5).
/// Check the two endpoints for q=1,2,4,8; thereafter doubling q at
/// least multiplies the smaller endpoint by 2^0.8. Thus T+P/3 grows
/// (or U+V/3 decreases) fast enough for ceil(5B/2)+1 steps. A final
/// incomplete digit never enters the matrix.
fn linear_steps(width: usize) -> usize { (5 * width + 1) / 2 + 1 }

fn linear_enabled(width: usize) -> bool {
    width >= 8 && super::lehmer_pl::lehmer_local_tape_enabled()
        && std::env::var("LEHMER_LINEAR_MIN_B").ok()
            .and_then(|s| s.parse::<usize>().ok()).unwrap_or(20) <= width
}

/// With z>=0 the divisor is climbing. A turn maps z to -z.
/// Otherwise advance z by one, descending when the old z was negative.
/// The signed depth after this operation tells us which shift to apply.
/// At zero the quotient is complete and the two words exchange roles.
fn binary_depth(
    b: &mut B, z: &[QubitId], turn: QubitId, one: QubitId, work: &[QubitId], dirty: &[QubitId],
) {
    for &bit in z { b.cx(turn, bit); }
    super::frogdrop::inc_mixed(b, one, z, work, dirty);
}

fn binary_motion(
    b: &mut B, z: &[QubitId], run: QubitId, flags: &[QubitId],
    work: &[QubitId], dirty: &[QubitId],
) -> Vec<super::builder::G> {
    let (up, down, end) = (flags[0], flags[1], flags[2]);
    b.begin();
    nz_probe_pool(b, z, up, Some(run), work, dirty);
    b.cx(run, end);
    b.cx(up, end);
    b.ccx(run, z[z.len()-1], down);
    b.cx(down, up);
    b.end()
}

fn binary_move(b: &mut B, a: &[QubitId], c: &[QubitId], flags: &[QubitId]) {
    super::arith::cshift(b, flags[0], c, true);
    super::arith::cshift(b, flags[1], c, false);
    cswap_regs(b, flags[2], a, c);
}

/// Forward: test the denominator bound on private high slices. Reverse:
/// stop when V falls below the cutoff. Only the tape survives to the
/// matrix pass, and both passes are erased after copying the outputs.
fn linear_euclid(
    b: &mut B, u: &[QubitId], v: &[QubitId], active: QubitId,
    bounds: Option<(&[QubitId], &[QubitId])>, cutoff: usize,
    a: &[QubitId], c: &[QubitId], cp: &[QubitId], parity: QubitId,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) -> bool {
    let width = a.len();
    let count = linear_steps(width);
    let bits = |n: usize| (usize::BITS - n.leading_zeros()) as usize;
    // A live ascent cannot exceed B doublings. A forward trial
    // parks on overflow, and the reverse divisor starts above cutoff.
    let dz = bits(width) + 1;
    let dc = bits(count + 1) + 1;
    let forward = bounds.is_some();
    let replay_len = if forward { dz } else { 0 };
    let count_len = if forward { dc } else { 0 };
    let need = 2*count + 4*width + dz + replay_len + count_len + 2 + 10;
    let free = super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize);
    if need > free + pool.len() { return false; }
    let extra = b.alloc_n(free.min(need + u.len()));
    let store = [pool, &extra].concat();
    let (tape, rest) = store.split_at(2*count);
    let (z, rest) = rest.split_at(dz);
    let (replay, rest) = rest.split_at(replay_len);
    let (remaining, rest) = rest.split_at(count_len);
    let (prev, rest) = rest.split_at(width);
    let (cur, rest) = rest.split_at(width);
    let (left, rest) = rest.split_at(width);
    let (right, rest) = rest.split_at(width);
    let (pad, rest) = rest.split_at(2);
    let (f, work) = rest.split_at(10);
    let (one, valid, run, asc, desc, accept, selected) = (f[0],f[1],f[2],f[3],f[4],f[5],f[6]);
    let motion = &f[7..];
    let high = bounds.map(|(p,t)| ([p,&pad[..1]].concat(),[t,&pad[1..]].concat()));
    let trial_work = [work, prev, cur, left, right, replay].concat();
    let scratch = if forward { &trial_work[..] } else { work };
    b.begin();
    b.x(one);
    if forward {
        ge_probe_pool(b, u, v, valid, Some(active), c0, scratch, dirty);
    } else {
        b.cx(active, cur[0]); b.cx(active, left[0]);
    }
    for digit in tape.chunks_exact(2) {
        let (turn, take) = (digit[0],digit[1]);
        b.begin();
        if let Some((p,t)) = &high {
            let (x,y) = (p[p.len()-1], t[t.len()-1]);
            b.x(x); b.x(y);
            trial_mcx(b, &[valid,x,y], run, scratch, dirty);
            b.x(y); b.x(x);
        } else {
            nz_probe_pool(b, &v[cutoff..], run, Some(active), scratch, dirty);
        }
        let enabled = b.end();
        b.play(&enabled, false);
        let neg = z[dz-1];
        b.and_c(run, neg, desc);
        b.cx(desc, asc); b.cx(run, asc);
        // On ascent u>=v already. The leading one is due iff u<2v.
        b.cx(asc, take);
        ge_probe_pool(b, &u[1..], v, take, Some(asc), c0, scratch, dirty);
        ge_probe_pool(b, u, v, take, Some(desc), c0, scratch, dirty);
        b.ccx(asc, take, turn);
        b.cx(run, asc); b.cx(desc, asc);
        b.and_u(run, neg, desc);
        // Reserve 10 for a parked step. The two bits then recover
        // the old enable even after its source operands have changed.
        b.x(turn); b.cx(run, turn);
        b.play(&enabled, true);
        b.x(take); b.and_c(turn, take, run); b.x(take); b.x(run);
        binary_depth(b, z, turn, one, scratch, dirty);
        let moves = binary_motion(b, z, run, motion, scratch, dirty);
        b.play(&moves, false);
        csub_fast(b, take, u, v, u.len(), c0, h, scratch, dirty);
        binary_move(b, u, v, motion);
        if let Some((p,t)) = &high {
            cadd_fast(b, take, p, t, p.len(), c0, h, scratch, dirty);
            binary_move(b, p, t, motion);
            // After the exchange T contains the candidate denominator.
            let top = t[t.len()-1];
            b.x(top); b.and_c(motion[2], top, accept);
            super::arith::inc(b, accept, remaining, scratch);
            b.and_u(motion[2], top, accept); b.x(top);
        } else {
            // The reverse cutoff is tested before starting a quotient.
            // The scaled divisor cannot go below it during that digit.
            // Fold the matrix into this pass, without a second scan.
            for (p,t) in [(prev,cur),(left,right)] {
                cadd_fast(b, take, p, t, width, c0, h, work, dirty);
                binary_move(b, p, t, motion);
            }
            b.cx(motion[2], accept);
        }
        b.play(&moves, true);
        b.x(run); b.x(take); b.and_u(turn, take, run); b.x(take);
    }

    if forward {
        // Replay through the final accepted boundary only. Bias by -1
        // so that a single sign bit disables any partial/overflowing suffix.
        for &bit in remaining { b.x(bit); }
        super::frogdrop::inc_mixed(b, one, remaining, work, dirty);
        for &bit in remaining { b.x(bit); }
        b.cx(active, cur[0]); b.cx(active, left[0]);
        for digit in tape.chunks_exact(2) {
            binary_depth(b, replay, digit[0], one, work, dirty);
            let sign = remaining[dc-1];
            b.x(sign);
            let moves = binary_motion(b, replay, sign, motion, work, dirty);
            b.play(&moves, false);
            b.and_c(sign, digit[1], selected);
            for (p,t) in [(prev,cur),(left,right)] {
                cadd_fast(b, selected, p, t, width, c0, h, work, dirty);
                binary_move(b, p, t, motion);
            }
            b.and_u(sign, digit[1], selected);
            b.cx(motion[2], accept);
            b.play(&moves, true);
            b.x(sign);
            // Decrement on every boundary, including the unused suffix.
            // The signed counter has room for all count+1 decrements.
            b.begin();
            b.x(run);
            nz_probe_pool(b, replay, run, None, work, dirty);
            let boundary = b.end();
            b.play(&boundary, false);
            for &bit in remaining { b.x(bit); }
            super::frogdrop::inc_mixed(b, run, remaining, work, dirty);
            for &bit in remaining { b.x(bit); }
            b.play(&boundary, true);
        }
    }
    let program = b.end_carry_pair();
    b.play(&program,false);
    let (out_a, out_cp) = if high.is_some() { (prev,right) } else { (right,prev) };
    for (src,dst) in [(out_a,a),(cur,c),(out_cp,cp)] {
        for (&x,&y) in src.iter().zip(dst) { b.cx(x,y); }
    }
    b.cx(active, parity);
    b.cx(accept, parity);
    b.play(&program,true);
    b.free_n(&extra);
    true
}


/// Fused trial. The output needed by the
/// v18 map is the current complementary coefficient cp. Keep it directly.
/// Multi-threshold sub-block partition for Stage 1.1 forward Euclid (`predict_trial_multithresh`).
/// Breaks the `O(B^2)` quotient-bit sum down to ~`O(B * sqrt(B))` / near-linear with exact power-of-2
/// intermediate thresholds `2^{tprev + cum}`.
fn s11_multithresh_blocks(width: usize, mode: usize) -> Vec<usize> {
    if mode == 2 {
        // 2-block split (fewer bridges & fewer non-last ge_probe calls).
        return match width {
            0..=5 => vec![width],
            6 => vec![3, 3],
            7 => vec![3, 4],
            8 => vec![4, 4],
            9 => vec![4, 5],
            10 => vec![5, 5],
            11 => vec![5, 6],
            12 => vec![6, 6],
            13 => vec![6, 7],
            14 => vec![7, 7],
            n => vec![n / 2, n - n / 2],
        };
    }
    if mode == 3 {
        // Compact 2-block split minimizing non-last q_hist qubits (only 8 Q non-last!) for tight Q caps.
        return if width >= 6 { vec![3, width - 3] } else { vec![width] };
    }
    // Reverted sub-1000 {3,5} partition switch back to W9 partitions per the Batch 2 audit
    // (removes id 6479 at Q=764 AND saves T at 719/720/764).
    match width {
        0..=5 => vec![width],
        6 => vec![3, 3],
        7 => vec![3, 4],
        8 => vec![3, 2, 3],
        9 => vec![3, 3, 3],
        10 => vec![3, 3, 4],
        11 => vec![4, 3, 4],
        12 => vec![3, 3, 3, 3],
        13 => vec![3, 3, 3, 4],
        14 => vec![3, 3, 4, 4],
        15 => vec![4, 3, 4, 4],
        16 => vec![3, 3, 3, 3, 4],
        17 => vec![3, 3, 3, 4, 4],
        18 => vec![3, 3, 3, 3, 3, 3],
        n => {
            let mut v = Vec::new();
            let mut r = n;
            while r > 5 {
                v.push(3);
                r -= 3;
            }
            if r > 0 { v.push(r); }
            v
        }
    }
}

/// Exact clean-qubit need for full-taped `direct_ac` `predict_trial_multithresh` (`s11_multithresh_blocks(width, 0)`).
pub(super) fn multithresh_direct_ac_need(width: usize, has_cp: bool) -> usize {
    if width < 6 { return usize::MAX / 4; }
    let blocks = s11_multithresh_blocks(width, 0);
    let mut cum = 0usize;
    let mut ok_col_alloc_n = 0usize;
    let mut non_last_steps = 0usize;
    let mut ok_sub_count = 0usize;
    let mut q_hist_q = 0usize;
    for (b_idx, &b_sub) in blocks.iter().enumerate() {
        cum += b_sub;
        let is_last_block = b_idx + 1 == blocks.len();
        let m_sub = super::lehmer_pl::m_lim_for_b(b_sub) + usize::from(b_idx > 0);
        for s_loc in 0..m_sub {
            let eb = if b_idx > 0 {
                if s_loc == 0 { cum } else { super::lehmer_pl::fib_e_bits(b_sub, s_loc - 1) }
            } else {
                super::lehmer_pl::fib_e_bits(b_sub, s_loc)
            }.min(width);
            let unit = eb == 1 && s_loc >= 2;
            let guaranteed_in_col = !is_last_block && s_loc >= 1 && cum + eb <= width;
            if !guaranteed_in_col { ok_col_alloc_n += 1; }
            if !unit { q_hist_q += eb; }
            if !is_last_block {
                non_last_steps += 1;
                if s_loc + 1 < m_sub { ok_sub_count += 1; }
            }
        }
    }
    let n_bridges = blocks.len().saturating_sub(1);
    let common_need = 2 + ok_col_alloc_n + non_last_steps + ok_sub_count + 2 * n_bridges + q_hist_q;
    let mat_q = if has_cp { width } else { 0 };
    common_need + mat_q
}

/// Minimum total clean qubits needed inside `predict_trial_multithresh` (`direct_ac` full-taped or compact 2-block hybrid).
pub(super) fn multithresh_min_need(width: usize) -> usize {
    if width < 6 { return usize::MAX / 4; }
    // Direct-in-place `(a_col, c_col)` with 1-bit overflow + Bezout `a_p` erasure!
    let compact_hyb = 5 * width + 19 + super::lehmer_pl::m_lim_for_b(width - 3);
    let direct_est = 2 * width + 19 + 3 * super::lehmer_pl::m_lim_for_b(width / 2);
    compact_hyb.min(direct_est)
}

/// Minimum clean qubits needed inside `predict_trial_multithresh` when `cp` is deferred (`cp = &[]`, no `left/right`).
pub(super) fn multithresh_min_need_nocp(width: usize) -> usize {
    if width < 6 { return usize::MAX / 4; }
    let compact_hyb = 3 * width + 20 + super::lehmer_pl::m_lim_for_b(width - 3);
    let direct_est = width + 19 + 3 * super::lehmer_pl::m_lim_for_b(width / 2);
    compact_hyb.min(direct_est)
}

/// A fresh m-bit nonrestoring quotient saturates at 2^m-1. If every
/// all-ones quotient already fails the cofactor bound we can let the
/// private remainder saturate as well, without testing A < 2^m D.
///
/// Step 0 of a restart either rejects or crosses the preceding threshold
/// L. In units of L, (p,t) >= (0,1) before step 1, then each accepted
/// positive digit advances the componentwise bound to (t,p+t). The
/// final threshold is L * 2^block. Earlier blocks need the actual
/// remainder at a restart, so this shortcut is for the last block only.
fn trial_saturation_rejects(block: usize, step: usize, bits: usize) -> bool {
    if step < 2 || bits < 2 { return false; }
    let (mut p, mut t) = (0u128, 1u128);
    for _ in 1..step { (p, t) = (t, p + t); }
    p + ((1u128 << bits) - 1) * t >= 1u128 << block
}

/// Divide unconditionally into a fresh quotient. Only the masked digits
/// are read outside the last trial block. Disabled lanes need no sentinel
/// and no identity action, so each nonrestoring row can drop one sign bit.
/// For row k, -2^k D <= R_k <= A. The bound follows by adding 2^k D
/// to a negative R_{k+1} or subtracting it from a nonnegative one.
/// After extracting the sign, lower rows need only the remaining bits.
fn private_trial_division(
    b: &mut B, a: &[QubitId], d: &[QubitId], q: &[QubitId], restore: bool,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    private_rows(b, a, d, q, restore, c0, h, pool, dirty, None);
}

fn private_rows(
    b: &mut B, a: &[QubitId], d: &[QubitId], q: &[QubitId], restore: bool,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId], pair: Option<bool>,
) {
    let (n, dn, m) = (a.len(), d.len(), q.len());
    assert!(dn > 0 && dn <= n && m >= 2 && m <= n);
    let split = n - dn;
    let (sign, work) = pool.split_at(usize::from(split != 0));
    let first = if split == 0 { 0 } else { (split + 1).min(m) };
    let ext = [a, sign, &q[first..]].concat();
    for k in (0..m).rev() {
        let row = &ext[k..=n.max(k + dn)];
        let flip = |b: &mut B| {
            for &bit in row {
                if k + 1 < m { b.cx(q[k + 1], bit); } else { b.x(bit); }
            }
        };
        flip(b);
        let (body, tail) = row.split_at(dn);
        let (anc, andc) = work.split_at(tail.len().saturating_sub(2).min(work.len()));
        // Only the intact suffix tapes have a guaranteed matching
        // traversal. Prefer the ordinary carry blocks if they already
        // cover at least half the row. A borrowed h can alias c0.
        let add = |b: &mut B| add_tail_core(b, AddAction::Sum, c0, body, d, tail, h, anc, dirty, andc);
        let free = work.len() + usize::from(c0 != h);
        if let Some(inverse) = pair.filter(|_| free > 0 && free * (free + 1) < dn) {
            let aux = if c0 == h { work[0] } else { h };
            b.begin();
            add(b);
            let undo = b.end();
            super::pointadd_frogdrop::paired_sum(b, row, d, [c0, aux], inverse, undo);
        } else {
            add(b);
        }
        flip(b);
        if k < first { b.cx(sign[0], q[k]); }
        b.x(q[k]);
    }
    if split != 0 {
        b.cx(q[0], sign[0]);
        b.x(sign[0]);
    }
    if restore {
        // A negative final residual is in [-D,0), hence every bit
        // above the divisor is one. Clear those copies of the sign.
        b.x(q[0]);
        for &bit in &a[dn..] { b.cx(q[0], bit); }
        cadd_fast(b, q[0], &a[..dn], d, dn, c0, h, pool, dirty);
        b.x(q[0]);
    }
}

/// Fuse the final two denominator tests, for a trial digit q followed
/// by a possible unit step. M = 2^n and W = P + q*T. The normal path
/// materializes W mod 2M, then tests (W mod M) + T < M. Instead leave
/// V = P + (q | 1)*T on the private tape. For even q, W = V - T and
/// the unit step fits iff this subtraction has no low-word borrow.
/// For odd q, W = V and it fits iff adding T has no low-word carry.
/// One comparison (complement V_low for odd q) therefore supplies both
/// the correction to bit n and the unit-step predicate. This works
/// modulo 2M even on rejected digits. The original leading-digit check
/// still decides whether bit n alone suffices to certify acceptance.
///
/// Only the corrected high bit and unit_fits are read afterwards. Replay
/// of the trial tape restores the private low word and the fresh flag.
fn trial_terminal_pair(
    b: &mut B, acc: &[QubitId], t: &[QubitId], q: &[QubitId], unit_fits: QubitId,
    c0: QubitId, h: QubitId, work: &[QubitId], dirty: &[QubitId],
) {
    let n = t.len();
    let m = q.len();
    assert!(m >= 2 && m <= n && acc.len() == n + 1);
    // q | 1 = 2^(m-1) + sum_{j=0}^{m-2} (2*q[j+1] - 1)*2^j.
    add_unsigned(b, &acc[m - 1..], t, false, c0, h, work, dirty);
    for (j, &digit) in q[1..].iter().enumerate() {
        let row = &acc[j..];
        let len = row.len().min(n);
        b.x(digit);
        add_magnitude(b, digit, c0, &row[..len], &t[..len], &row[len..], h, &[], dirty, work);
        b.x(digit);
    }
    let low = &acc[..n];
    for &bit in low { b.cx(q[0], bit); }
    ge_probe_pool_fresh(b, low, t, unit_fits, None, c0, work, dirty);
    for &bit in low { b.cx(q[0], bit); }
    b.x(q[0]);
    b.x(unit_fits);
    b.ccx(q[0], unit_fits, acc[n]);
    b.x(unit_fits);
    b.x(q[0]);
}

/// Exact multi-threshold forward Euclid trial (`S1.1`, supports both `INV` and `PL`!).
/// Partitions `[2^{tprev}, 2^{tprev + width})` into intermediate power-of-2 thresholds `2^{tprev + cum}`.
/// Supports full-taped, hybrid-taped (reusing `trial` on the final sub-block), and compact-hybrid
/// (also reusing `trial` on all `guaranteed_in_col` non-last steps via `div_rem_nr_inv`, fitting `T2/T3`!).
pub(super) fn predict_trial_multithresh(
    b: &mut B, u: &[QubitId], v: &[QubitId], th_prev: &[QubitId], th_cur: &[QubitId],
    step0_ok: QubitId, a_col: &[QubitId], c_col: &[QubitId],
    cp: &[QubitId], m_par_col: QubitId, c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
    payload: Option<(&[QubitId], &[QubitId], &[QubitId])>, allow_tape: bool, unshifted: bool,
    force_mode: u8, // 0 = auto, 1 = force hybrid, 2 = force compact_nl hybrid
    release_uv: Option<&mut bool>,
) -> bool {
    use super::lehmer_pl::{fib_e_bits, lehmer_q_cap, m_lim_for_b};
    let width = a_col.len();
    let th_len = th_prev.len();
    if (3..=5).contains(&width) && allow_tape && super::lehmer_pl::slim_staged() && b.stage_words
        && cp.is_empty() && payload.is_none() && pool.is_empty() && u.len() == v.len()
        && u.len() >= 2 * width && th_len == th_cur.len() && th_len >= width
        && release_uv.is_some() && lehmer_q_cap() >= b.live as usize
        && direct_trial(b, u, v, th_prev, th_cur, step0_ok, a_col, c_col, m_par_col,
                        c0, h, dirty, !unshifted)
    {
        *release_uv.unwrap() = true;
        b.col_sig.1.extend([61, width as u64]);
        return true;
    }
    if width == 5 && allow_tape && super::lehmer_pl::narrow_staged() && b.stage_words
        && cp.is_empty() && payload.is_none() && pool.is_empty() && u.len() == v.len()
        && u.len() >= 2 * width && th_len == th_cur.len() && th_len >= width
        && lehmer_q_cap() >= b.live as usize + prefix_trial_space(width, 2)
    {
        if let Some(retired) = release_uv {
            split_trial(b, u, v, th_prev, th_cur, step0_ok, a_col, c_col, m_par_col,
                        c0, h, dirty, 2, !unshifted);
            *retired = true;
            return true;
        }
    }
    if width < 6 || !allow_tape || th_len != th_cur.len() || th_len < width || u.len() <= width + 2 {
        return false;
    }
    if std::env::var("LEHMER_S11_MT").map(|v| v == "0").unwrap_or(false) {
        return false;
    }
    let can_hybrid = true;
    let need_par_acc = cp.is_empty();
    let cap = lehmer_q_cap();
    let free = cap.saturating_sub(b.live as usize);
    let total_avail = free + pool.len();

    // Build plan for a given `(blocks, last_taped, compact_nl)` and compute exact qubit footprint.
    struct Plan {
        // Per-block vec of (cum_prev, cum_b, eb, guaranteed_in_col)
        sub_specs: Vec<Vec<(usize, usize, usize, bool)>>,
        last_taped: bool,
        compact_nl: bool,
        direct_ac: bool,
        bezout_cp: bool,
        bezout_in_base: bool,
        last_gated: bool,
        ok_col_alloc_n: usize,
        sq_count: usize,
        ok_sub_count: usize,
        need: usize,
        min_pool: usize,
    }
    let bezout_on = std::env::var("LEHMER_BEZOUT_AP").map(|v| v != "0").unwrap_or(true);
    let build_plan = |blocks: &[usize], last_taped: bool, compact_nl: bool| -> Option<Plan> {
        if blocks.len() < 2 { return None; }
        let direct_ac = last_taped && !compact_nl
            && std::env::var("LEHMER_DIRECT_AC").map(|v| v != "0").unwrap_or(true);
        let bezout_cp = bezout_on && direct_ac && !cp.is_empty() && width >= 6 && total_avail >= 3 * width + 4;
        let mut sub_specs: Vec<Vec<(usize, usize, usize, bool)>> = Vec::with_capacity(blocks.len());
        let mut cum = 0usize;
        let mut total_steps = 0usize;
        let mut ok_col_alloc_n = 0usize;
        let mut non_last_steps = 0usize;
        let mut ok_sub_count = 0usize;
        let mut q_hist_q = 0usize;
        let mut e_hist_q = 0usize;
        for (b_idx, &b_sub) in blocks.iter().enumerate() {
            let cum_prev = cum;
            cum += b_sub;
            let is_last_block = b_idx + 1 == blocks.len();
            let m_sub = m_lim_for_b(b_sub) + usize::from(b_idx > 0);
            let mut specs = Vec::with_capacity(m_sub);
            for s_loc in 0..m_sub {
                let eb = if b_idx > 0 {
                    if s_loc == 0 { cum } else { fib_e_bits(b_sub, s_loc - 1) }
                } else {
                    fib_e_bits(b_sub, s_loc)
                };
                let eb = eb.min(width);
                let unit = eb == 1 && s_loc >= 2;
                let guaranteed_in_col = !is_last_block && s_loc >= 1 && cum + eb <= width;
                if !guaranteed_in_col {
                    ok_col_alloc_n += 1;
                }
                let step_taped = if is_last_block { last_taped } else { !(compact_nl && guaranteed_in_col) };
                if !unit && step_taped {
                    q_hist_q += eb;
                }
                if payload.is_some() && total_steps > 0 {
                    e_hist_q += eb;
                }
                if !is_last_block {
                    non_last_steps += 1;
                    if s_loc + 1 < m_sub {
                        ok_sub_count += 1;
                    }
                }
                specs.push((cum_prev, cum, eb, guaranteed_in_col));
                total_steps += 1;
            }
            sub_specs.push(specs);
        }
        let n_bridges = blocks.len() - 1;
        let payload_q = if payload.is_some() { 2 * width + e_hist_q } else { 0 };
        let trial_q = if direct_ac { 0 } else { width };
        let common_need = 2
            + ok_col_alloc_n + non_last_steps + ok_sub_count + 2 * n_bridges
            + q_hist_q + trial_q + payload_q;
        // If `base` has >= 3*width + 6 wires without taking `a_p` out of `base`, run Bezout `a_p` erasure
        // inside `base` BEFORE `steps_rev`, giving `steps` +B more carry wires (eliminates LO MBU overhead!).
        let bezout_in_base = bezout_cp && common_need + 3 * width + 6 <= total_avail;
        let (mat_q, par_q, min_pool) = if bezout_in_base {
            (0usize, 0usize, 3 * width + 6)
        } else if bezout_cp {
            // Direct in-place (a_col, c_col) + 1-pass (a_p, cp) erased via exact unimodular Bezout after `steps` uncompute!
            (cp.len(), 0usize, 4usize)
        } else if direct_ac {
            // Direct in-place (a_col, c_col) eliminates prev/cur (-2*width Q) and overlaps (left, right) with base_work!
            (0usize, 0usize, (2 * cp.len() + 2).max(4))
        } else {
            (2 * cp.len() + 2 * width, usize::from(need_par_acc), 4usize)
        };
        let base_need = mat_q + par_q + common_need;
        let last_steps = sub_specs.last().unwrap().len();
        let last_gated = direct_ac
            && std::env::var("LEHMER_LAST_GATED").map(|v| v != "0").unwrap_or(true)
            && base_need + last_steps - 1 + min_pool.max(4) <= total_avail;
        let sq_count = if last_gated { non_last_steps + last_steps } else { non_last_steps };
        let need = if last_gated { base_need + last_steps - 1 } else { base_need };
        Some(Plan { sub_specs, last_taped, compact_nl, direct_ac, bezout_cp, bezout_in_base, last_gated, ok_col_alloc_n, sq_count, ok_sub_count, need, min_pool })
    };

    // Candidate ladder: prefer full-taped direct_ac primary, then 2-block/compact full-taped, then hybrid/compact-hybrid.
    let mut candidates: Vec<(Vec<usize>, bool, bool)> = Vec::new();
    let primary = s11_multithresh_blocks(width, 0);
    let two_blk = s11_multithresh_blocks(width, 2);
    let compact = s11_multithresh_blocks(width, 3);
    if force_mode == 0 {
        candidates.push((primary.clone(), true, false));
        if two_blk != primary { candidates.push((two_blk.clone(), true, false)); }
        if width >= 10 {
            let tri_compact = vec![3, 3, width - 6];
            if tri_compact != primary && tri_compact != two_blk {
                candidates.push((tri_compact, true, false));
            }
        }
        if width >= 11 {
            let tri_34 = vec![3, 4, width - 7];
            if tri_34 != primary && tri_34 != two_blk {
                candidates.push((tri_34, true, false));
            }
        }
    }
    if can_hybrid {
        if force_mode <= 1 {
            candidates.push((primary.clone(), false, false));
        }
        candidates.push((primary.clone(), false, true));
        if width >= 10 {
            let tri_compact = vec![3, 3, width - 6];
            if tri_compact != primary {
                candidates.push((tri_compact, false, true));
            }
        }
        if two_blk != primary { candidates.push((two_blk.clone(), false, true)); }
        if compact != primary && compact != two_blk { candidates.push((compact, false, true)); }
    }

    let mut chosen: Option<Plan> = None;
    let mut best_score = usize::MAX;
    for (idx, (bl, lt, cnl)) in candidates.into_iter().enumerate() {
        if let Some(plan) = build_plan(&bl, lt, cnl) {
            if plan.need + plan.min_pool <= total_avail {
                let base_w = total_avail - plan.need;
                // If the primary full-taped candidate fits with a full carry pool, take it immediately!
                if idx == 0 && base_w >= u.len() {
                    chosen = Some(plan);
                    break;
                }
                // Otherwise price division + matrix-erase + carry-pool shortfall so we don't starve into Cuccaro!
                let mut div_bits = 0usize;
                let mut erase_bits = 0usize;
                let mut last_div_bits = 0usize;
                for (bi, specs) in plan.sub_specs.iter().enumerate() {
                    let is_last = bi + 1 == plan.sub_specs.len();
                    for (sl, &(_, _, eb, guar)) in specs.iter().enumerate() {
                        let unit = eb == 1 && sl >= 2;
                        let st = if is_last { plan.last_taped } else { !(plan.compact_nl && guar) };
                        let db = if unit { 2 } else { eb + 3 };
                        div_bits += db;
                        if is_last { last_div_bits += db; }
                        if !st && !unit { erase_bits += eb + 3; }
                    }
                }
                let u_w = u.len();
                let cuccaro_pen = u_w.saturating_sub(base_w) * last_div_bits;
                let direct_bonus = if plan.direct_ac {
                    0
                } else {
                    (1 + usize::from(!cp.is_empty())) * div_bits * width / 2 + 2 * width * width
                };
                let score = div_bits * (u_w + th_len) + erase_bits * (3 * width) + cuccaro_pen + direct_bonus;
                if score < best_score {
                    best_score = score;
                    chosen = Some(plan);
                }
            }
        }
    }
    let plan = match chosen {
        Some(p) => p,
        None => {
            if super::lehmer_pl::narrow_staged() && b.stage_words && cp.is_empty() && payload.is_none()
                && pool.is_empty() && width <= 14 && u.len() == v.len() && u.len() >= 2 * width
            {
                if let Some(retired) = release_uv {
                    let split = if unshifted && width == 8 { 3 } else { width / 2 };
                    if super::lehmer_pl::slim_staged() && direct_trial(b, u, v, th_prev, th_cur, step0_ok, a_col, c_col, m_par_col,
                                    c0, h, dirty, !unshifted) {
                        b.col_sig.1.extend([61, width as u64]);
                        *retired = true;
                        return true;
                    }
                    if free >= prefix_trial_space(width, split) {
                        split_trial(b, u, v, th_prev, th_cur, step0_ok, a_col, c_col, m_par_col,
                                    c0, h, dirty, split, !unshifted);
                        *retired = true;
                        return true;
                    }
                }
            }
            return false;
        }
    };

    let sub_specs = plan.sub_specs;
    let last_taped = plan.last_taped;
    let compact_nl = plan.compact_nl;
    let direct_ac = plan.direct_ac;
    let bezout_cp = plan.bezout_cp;
    let bezout_in_base = plan.bezout_in_base;
    let last_gated = plan.last_gated;
    let n_bridges = sub_specs.len() - 1;
    let total_steps: usize = sub_specs.iter().map(|v| v.len()).sum();

    let s11_sw_total: usize = sub_specs.iter().take(n_bridges).enumerate().map(|(bi, specs)| {
        let bcp = specs[0].0;
        let sw_uv = if unshifted && bi > 0 { u.len().saturating_sub(bcp.saturating_sub(1)).max(1) } else { u.len() };
        sw_uv + th_len
    }).sum();
    let keep_s11 = u.len().max(3 * width + 6) + 8;
    // A private threshold pair lets the trial consume the two products
    // together with the entire quotient history. Keep V4's narrower
    // digit-only retirement whenever the two copies would starve a plan.
    let joint = b.products.joint && b.stage_words && super::lehmer_pl::staged_v4()
        && release_uv.is_some() && unshifted && payload.is_none() && pool.is_empty()
        && free >= 2 * th_len + plan.need + plan.min_pool;
    let copies = b.alloc_n(if joint { 2 * th_len } else { 0 });
    let free = free - copies.len();
    let extra_n = free.min((plan.need + (keep_s11 + s11_sw_total).max(plan.min_pool.max(160))).saturating_sub(pool.len()));
    let extra = b.alloc_n(extra_n);
    let store = [pool, &extra].concat();
    let (left, right, prev, cur, rest) = if bezout_cp && !bezout_in_base {
        let (left, rest) = store.split_at(cp.len());
        (left, &store[..0], &store[..0], &store[..0], rest)
    } else if direct_ac {
        (&store[..0], &store[..0], &store[..0], &store[..0], &store[..])
    } else {
        let (left, rest) = store.split_at(cp.len());
        let (right, rest) = rest.split_at(cp.len());
        let (prev, rest) = rest.split_at(width);
        let (cur, rest) = rest.split_at(width);
        (left, right, prev, cur, rest)
    };
    let (ok_col_alloc, rest) = rest.split_at(plan.ok_col_alloc_n);
    let (small_q, rest) = rest.split_at(plan.sq_count);
    let (ok_sub, rest) = rest.split_at(plan.ok_sub_count);
    let (block_run, rest) = rest.split_at(n_bridges);
    let (par_sub, rest) = rest.split_at(n_bridges);
    let (high_sl, rest) = rest.split_at(1);
    let high_bit = high_sl[0];
    let (ovf_sl, rest) = rest.split_at(if last_gated { 0 } else { 1 });
    let overflow_opt = ovf_sl.first().copied();
    let (par_acc_sl, rest) = rest.split_at(if direct_ac { 0 } else { usize::from(need_par_acc) });
    let par_acc_opt = par_acc_sl.first().copied();
    let (trial, rest) = rest.split_at(if direct_ac { 0 } else { width });
    let (aa, rest) = rest.split_at(if payload.is_some() { width } else { 0 });
    let (bb, mut rest) = rest.split_at(if payload.is_some() { width } else { 0 });
    let mut q_hist: Vec<&[QubitId]> = Vec::with_capacity(total_steps);
    let mut e_hist: Vec<&[QubitId]> = Vec::with_capacity(total_steps);
    let mut flat_idx = 0usize;
    for (b_idx, specs) in sub_specs.iter().enumerate() {
        let is_last_block = b_idx + 1 == sub_specs.len();
        for (s_loc, &(_, _, eb, guaranteed_in_col)) in specs.iter().enumerate() {
            let unit = eb == 1 && s_loc >= 2;
            let step_taped = if is_last_block { last_taped } else { !(compact_nl && guaranteed_in_col) };
            if unit || !step_taped {
                q_hist.push(&[]);
            } else {
                let (s, r) = rest.split_at(eb);
                q_hist.push(s);
                rest = r;
            }
            if payload.is_some() && flat_idx > 0 {
                let (s, r) = rest.split_at(eb);
                e_hist.push(s);
                rest = r;
            } else {
                e_hist.push(&[]);
            }
            flat_idx += 1;
        }
    }
    let sw_avail = rest.len().saturating_sub(keep_s11).min(s11_sw_total);
    let (base_raw, sw_saved_sl) = rest.split_at(rest.len() - sw_avail);
    let mut sw_saved_iter = sw_saved_sl.iter();
    let s11_unrest = {
        let lb = sub_specs.last().unwrap();
        let min_keep = if bezout_in_base {
            3 * width + 6
        } else if direct_ac && !bezout_cp && !cp.is_empty() {
            2 * cp.len() + 2
        } else {
            4
        };
        last_gated && last_taped && payload.is_none() && total_steps >= 2 && lb.len() >= 3
            && base_raw.len() >= (min_keep + 2).max(32)
            && lb[lb.len() - 2].2 >= 2 && lb[lb.len() - 1].2 == 1
            && std::env::var("LEHMER_S11_UNREST").map(|v| v != "0").unwrap_or(true)
    };
    let (s11_unrest_sl, base) = if s11_unrest { base_raw.split_at(2) } else { (&base_raw[..0], base_raw) };
    let mut s11_unrest_m = 0usize;
    // These transformations operate on the last, private block only.
    // Every subsequent matrix read masks its digit on rejection.
    let compact_last = !last_gated && direct_ac && payload.is_none() && (720..=850).contains(&cap)
        && super::lehmer_pl::staged_v4() && release_uv.is_some();
    let private_trial = super::lehmer_pl::staged_v4() && payload.is_none() && last_gated;
    let fuse_pair = private_trial && s11_unrest && c0 != h;

    // Only the fused caller has promised that U and V can be released.
    // The full tape leaves every digit available, including rejected ones.
    // At a threshold crossing, the swap of the live denominators stays
    // on the tape even when the private remainder swap can disappear.
    let retire = !joint && release_uv.is_some() && b.stage_words && (private_trial || compact_last)
        && direct_ac && last_taped && !compact_nl && (!s11_unrest || fuse_pair);
    if let Some(released) = release_uv { *released = retire || joint; }

    let mut all_ok: Vec<QubitId> = Vec::with_capacity(total_steps);
    let mut step_meta: Vec<(usize, usize, usize, usize, bool, bool)> = Vec::with_capacity(total_steps);
    b.begin();
    let (th_prev, th_cur) = if joint {
        for (&src, &dst) in th_prev.iter().chain(th_cur).zip(&copies) { b.cx(src, dst); }
        copies.split_at(th_len)
    } else { (th_prev, th_cur) };
    if !direct_ac {
        b.cx(step0_ok, cur[0]);
        if !cp.is_empty() {
            b.cx(step0_ok, left[0]);
        }
    }

    let mut g_idx = 0usize;
    let mut oc_idx = 0usize;
    let mut sq_idx = 0usize;
    let mut os_idx = 0usize;
    let mut prev_max_out = 1usize;
    for (b_idx, specs) in sub_specs.iter().enumerate() {
        let is_last_block = b_idx + 1 == sub_specs.len();
        let cur_block_run = if b_idx == 0 { step0_ok } else { block_run[b_idx - 1] };
        if !is_last_block {
            b.cx(cur_block_run, block_run[b_idx]);
        }
        let mut prev_sub: Option<QubitId> = None;
        let mut prev_ok: Option<QubitId> = None;
        let mut block_cum_prev = 0usize;
        let mut block_max_out = prev_max_out;
        for (s_loc, &(cum_prev, cum_b, eb, guaranteed_in_col)) in specs.iter().enumerate() {
            if s_loc == 0 { block_cum_prev = cum_prev; }
            let is_last_in_block = s_loc + 1 == specs.len();
            let has_ok_sub = !is_last_block && !is_last_in_block;
            let unit = eb == 1 && s_loc >= 2;
            let run = if s_loc == 0 {
                cur_block_run
            } else if !is_last_block {
                prev_sub.unwrap()
            } else {
                prev_ok.unwrap()
            };

            let step_taped = if is_last_block { last_taped } else { !(compact_nl && guaranteed_in_col) };
            let mut work = base.to_vec();
            work.extend_from_slice(&ok_col_alloc[oc_idx + usize::from(!guaranteed_in_col)..]);
            // The last sq wire holds the second threshold predicate
            // starting one step early. Keep it out of that step's pool.
            let pair_start = fuse_pair && g_idx + 2 == total_steps;
            let reserved = usize::from(!is_last_block || last_gated) + usize::from(pair_start);
            work.extend_from_slice(&small_q[sq_idx + reserved..]);
            work.extend_from_slice(&ok_sub[os_idx + usize::from(has_ok_sub)..]);
            let next_br = (b_idx + 1).min(n_bridges);
            work.extend_from_slice(&block_run[next_br..]);
            work.extend_from_slice(&par_sub[next_br..]);
            if !is_last_block {
                if let Some(ovf) = overflow_opt { work.push(ovf); }
                if !trial.is_empty() {
                    if step_taped || unit {
                        work.extend_from_slice(trial);
                    } else {
                        work.extend_from_slice(&trial[eb..]);
                    }
                }
            }
            for reg in q_hist.iter().skip(g_idx + 1).chain(e_hist.iter().skip(g_idx + 1)) {
                work.extend_from_slice(reg);
            }

            let (num, den, p, t) = if s_loc % 2 == 0 {
                (u, v, th_prev, th_cur)
            } else {
                (v, u, th_cur, th_prev)
            };
            let drop = if unshifted && b_idx > 0 && s_loc >= 1 {
                cum_prev.saturating_sub(1) + fib_drop(s_loc - 1)
            } else {
                fib_drop(s_loc)
            };
            let len_num = num.len().saturating_sub(drop).max(eb + 1).min(num.len());
            let drop_den = if unshifted && b_idx > 0 {
                if s_loc == 0 { cum_prev.saturating_sub(1) } else { cum_prev.saturating_sub(1) + fib_drop(s_loc) }
            } else {
                fib_drop(s_loc + 1)
            };
            let len_den = den.len().saturating_sub(drop_den).max(1).min(len_num);

            let ok_q: QubitId;
            if !is_last_block {
                let sq = small_q[sq_idx];
                ge_probe_pool_fresh(b, &num[eb..len_num], &den[..len_den], sq, Some(run), c0, &work, dirty);
                b.cx(run, sq);
                if guaranteed_in_col {
                    // Proven: p, t < 2^{sub_len} and q < 2^{eb} with cum_b + eb <= width => t_next < T_col!
                    let sub_len = th_len - width + cum_b;
                    let acc_sub = &p[..sub_len + eb];
                    let t_sub = &t[..sub_len];
                    if unit {
                        if retire { b.begin(); }
                        csub_fast(b, sq, &num[..len_num], &den[..len_den], len_num, c0, h, &work, dirty);
                        if retire { b.end_trial_step(&[]); }
                        cadd_fast(b, sq, acc_sub, t_sub, acc_sub.len(), c0, h, &work, dirty);
                    } else {
                        let q = if step_taped { q_hist[g_idx] } else { &trial[..eb] };
                        if retire { b.begin(); }
                        fresh_division(b, &num[..len_num], &den[..len_den], q, sq, c0, h, &work, dirty);
                        if retire { b.end_trial_step(q); }
                        short_mac(b, acc_sub, t_sub, q, false, c0, h, &work, dirty);
                    }
                    ok_q = sq;
                    if has_ok_sub {
                        let mut s_ctrls = Vec::with_capacity(1 + eb);
                        s_ctrls.push(ok_q);
                        for &bit in &p[sub_len..sub_len + eb] { b.x(bit); s_ctrls.push(bit); }
                        trial_mcx_fresh(b, &s_ctrls, ok_sub[os_idx], &work, dirty);
                        for &bit in &p[sub_len..sub_len + eb] { b.x(bit); }
                        prev_sub = Some(ok_sub[os_idx]);
                        os_idx += 1;
                    }
                } else {
                    let acc = [p, &[high_bit]].concat();
                    ok_q = ok_col_alloc[oc_idx];
                    oc_idx += 1;
                    if unit {
                        if retire { b.begin(); }
                        csub_fast(b, sq, &num[..len_num], &den[..len_den], len_num, c0, h, &work, dirty);
                        if retire { b.end_trial_step(&[]); }
                        cadd_fast(b, sq, &acc, t, acc.len(), c0, h, &work, dirty);
                        b.x(high_bit);
                        b.and_c(sq, high_bit, ok_q);
                        b.x(high_bit);
                    } else {
                        let q = &q_hist[g_idx][..];
                        if retire { b.begin(); }
                        fresh_division(b, &num[..len_num], &den[..len_den], q, sq, c0, h, &work, dirty);
                        if retire { b.end_trial_step(q); }
                        short_mac(b, &acc, t, q, false, c0, h, &work, dirty);
                        let (&fit_ctrl, fit_work) = work.split_first().unwrap();
                        b.x(high_bit);
                        b.and_c(sq, high_bit, fit_ctrl);
                        b.x(high_bit);
                        fit_leading_digit(b, q, t, th_len, 0, eb, fit_ctrl, ok_q, fit_work, dirty);
                        b.x(high_bit);
                        b.and_u(sq, high_bit, fit_ctrl);
                        b.x(high_bit);
                    }
                    if has_ok_sub {
                        let sub_len = th_len - width + cum_b;
                        let mut s_ctrls = Vec::with_capacity(1 + (th_len - sub_len));
                        s_ctrls.push(ok_q);
                        for &bit in &p[sub_len..th_len] { b.x(bit); s_ctrls.push(bit); }
                        trial_mcx_fresh(b, &s_ctrls, ok_sub[os_idx], &work, dirty);
                        for &bit in &p[sub_len..th_len] { b.x(bit); }
                        prev_sub = Some(ok_sub[os_idx]);
                        os_idx += 1;
                    }
                    b.cx(sq, block_run[b_idx]);
                    b.cx(ok_q, block_run[b_idx]);
                }
                sq_idx += 1;
            } else if last_gated {
                // Last sub-block gated by `sq = run & [num < 2^eb * den]`: uses narrowed `den[..len_den]` + fixed-top `fresh_division` + 1-bit overflow!
                let sq = small_q[sq_idx];
                sq_idx += 1;
                let acc = [p, &[high_bit]].concat();
                ok_q = ok_col_alloc[oc_idx];
                oc_idx += 1;
                if s11_unrest && g_idx + 1 == total_steps {
                    // Unrestored last step: `num[..m]` is `d_prev`, `den[..m]` is `r_prev` (if q0==1) or `2^m + r_prev - d_prev` (if q0==0).
                    // Single ge_probe_pool_fresh: sq = run & !(Z >= den[..m]), where Z = d_prev[1..m] (q0==1) or
                    // [~d_prev[1..m] + !d_prev[0], 1] (q0==0). Reversed cleanly by `b.play(&steps, true)`!
                    if retire { b.begin(); }
                    let m = s11_unrest_m;
                    let g0 = s11_unrest_sl[1];
                    let q0_prev = q_hist[g_idx - 1][0];
                    b.x(q0_prev);
                    b.and_c(run, q0_prev, g0);
                    b.x(q0_prev);
                    for &bit in &num[1..m] { b.cx(g0, bit); }
                    let (&g0_even, inc_work) = work.split_first().unwrap();
                    b.x(num[0]);
                    b.and_c(g0, num[0], g0_even);
                    b.x(num[0]);
                    super::frogdrop::inc_mixed(b, g0_even, &num[1..m], inc_work, dirty);
                    b.x(num[0]);
                    b.and_u(g0, num[0], g0_even);
                    b.x(num[0]);
                    let mut z_reg = Vec::with_capacity(m);
                    z_reg.extend_from_slice(&num[1..m]);
                    z_reg.push(g0);
                    if fuse_pair {
                        // sq is already the denominator predicate. Combine
                        // it with run before probing the unrestored remainder.
                        b.and_c(run, sq, h);
                        ge_probe_pool_fresh(b, &z_reg, &den[..m], ok_q, Some(h), c0, &work, dirty);
                        b.cx(h, ok_q);
                        b.and_u(run, sq, h);
                        if retire { b.end_trial_step(&[g0, ok_q]); }
                    } else {
                        ge_probe_pool_fresh(b, &z_reg, &den[..m], sq, Some(run), c0, &work, dirty);
                        b.cx(run, sq);
                        for &q in p { b.x(q); }
                        ge_probe_pool_fresh(b, p, t, ok_q, Some(sq), c0, &work, dirty);
                        for &q in p { b.x(q); }
                    }
                } else {
                    // With A >= (2^eb-1)D (also D=0), every signed
                    // subtraction succeeds. The all-ones result fails
                    // fit_leading_digit or the high-bit test below.
                    // After a rejection every remaining digit is masked.
                    if !(private_trial && trial_saturation_rejects(cum_b - cum_prev, s_loc, eb)) {
                        ge_probe_pool_fresh(b, &num[eb..len_num], &den[..len_den], sq, Some(run), c0, &work, dirty);
                    }
                    b.cx(run, sq);
                    if unit {
                        if is_last_in_block {
                            // Last step of entire trial: p is never read again; ok_q = sq & [p + t < 2^th_len] = sq & [~p >= t].
                            // Replaces 2*th_len T add_unsigned (fwd+rev) with 1*th_len fwd + 0.5*th_len MBU rev!
                            for &q in p { b.x(q); }
                            ge_probe_pool_fresh(b, p, t, ok_q, Some(sq), c0, &work, dirty);
                            for &q in p { b.x(q); }
                        } else {
                            if retire { b.begin(); }
                            add_unsigned(b, &num[..len_num], &den[..len_den], true, c0, h, &work, dirty);
                            if retire { b.end_trial_step(&[]); }
                            add_unsigned(b, &acc, t, false, c0, h, &work, dirty);
                            b.x(high_bit);
                            b.and_c(sq, high_bit, ok_q);
                            b.x(high_bit);
                        }
                    } else {
                        let q = &q_hist[g_idx][..];
                        let unrestored = s11_unrest && g_idx + 2 == total_steps;
                        if retire { b.begin(); }
                        if private_trial && eb >= 2 {
                            private_trial_division(b, &num[..len_num], &den[..len_den], q,
                                !unrestored, c0, h, &work, dirty);
                            if unrestored { s11_unrest_m = len_den; }
                        } else if unrestored {
                            let ok_u = fresh_division_unrestored(
                                b, &num[..len_num], &den[..len_den], q, sq, s11_unrest_sl[0], c0, h, &work, dirty,
                            );
                            assert!(ok_u);
                            s11_unrest_m = len_den;
                        } else {
                            fresh_division(b, &num[..len_num], &den[..len_den], q, sq, c0, h, &work, dirty);
                        }
                        if retire { b.end_trial_step(q); }
                        if pair_start {
                            trial_terminal_pair(b, &acc, t, q, small_q[sq_idx], c0, h, &work, dirty);
                        } else {
                            short_mac(b, &acc, t, q, false, c0, h, &work, dirty);
                        }
                        let (&fit_ctrl, fit_work) = work.split_first().unwrap();
                        b.x(high_bit);
                        b.and_c(sq, high_bit, fit_ctrl);
                        b.x(high_bit);
                        fit_leading_digit(b, q, t, th_len, 0, eb, fit_ctrl, ok_q, fit_work, dirty);
                        b.x(high_bit);
                        b.and_u(sq, high_bit, fit_ctrl);
                        b.x(high_bit);
                    }
                }
            } else if compact_last {
                // Only a continuing branch can affect the matrix. Its
                // accumulated overflow bit is zero on entry. Once a
                // quotient overflows, run stays false until the end of
                // this final block, so later XORs can reuse that bit.
                let overflow = overflow_opt.unwrap();
                ok_q = ok_col_alloc[oc_idx];
                oc_idx += 1;
                if retire { b.begin(); }
                if !trial_saturation_rejects(cum_b - cum_prev, s_loc, eb) {
                    ge_probe_pool(b, &num[eb..len_num], &den[..len_den], overflow, None, c0, &work, dirty);
                }
                let q = q_hist[g_idx];
                if unit {
                    if !is_last_in_block {
                        add_unsigned(b, &num[..len_num], &den[..len_den], true, c0, h, &work, dirty);
                    }
                } else {
                    private_trial_division(b, &num[..len_num], &den[..len_den], q, true, c0, h, &work, dirty);
                }
                if retire { b.end_trial_step(q); }
                let acc = [p, &[high_bit]].concat();
                if !unit {
                    short_mac(b, &acc, t, q, false, c0, h, &work, dirty);
                } else if !is_last_in_block {
                    add_unsigned(b, &acc, t, false, c0, h, &work, dirty);
                }
                // The threshold word is public and must be restored
                // even when both remainder registers are retired.
                if retire { b.begin(); }
                b.x(overflow);
                b.and_c(run, overflow, work[0]);
                b.x(overflow);
                if unit && is_last_in_block {
                    for &bit in p { b.x(bit); }
                    ge_probe_pool_fresh(b, p, t, ok_q, Some(work[0]), c0, &work[1..], dirty);
                    for &bit in p { b.x(bit); }
                } else if unit {
                    b.x(high_bit);
                    b.and_c(work[0], high_bit, ok_q);
                    b.x(high_bit);
                } else {
                    b.x(high_bit);
                    b.and_c(work[0], high_bit, work[1]);
                    b.x(high_bit);
                    fit_leading_digit(b, q, t, th_len, 0, eb, work[1], ok_q, &work[2..], dirty);
                    b.x(high_bit);
                    b.and_u(work[0], high_bit, work[1]);
                    b.x(high_bit);
                }
                b.x(overflow);
                b.and_u(run, overflow, work[0]);
                b.x(overflow);
                if retire { b.end_trial_step(&[ok_q]); }
            } else {
                // Last sub-block: ungated trial division with 1-bit overflow + `fit_leading_digit`.
                let overflow = overflow_opt.unwrap();
                let acc = [p, &[high_bit]].concat();
                ok_q = ok_col_alloc[oc_idx];
                oc_idx += 1;
                if unit {
                    if is_last_in_block && !work.is_empty() {
                        // Last step of entire trial: p is never read again; replace add_unsigned with ge_probe_pool_fresh!
                        ge_probe_pool(b, &num[1..len_num], &den[..len_den], overflow, Some(run), c0, &work, dirty);
                        let (&fit_ctrl, fit_work) = work.split_first().unwrap();
                        b.x(overflow);
                        b.and_c(run, overflow, fit_ctrl);
                        b.x(overflow);
                        for &q in p { b.x(q); }
                        ge_probe_pool_fresh(b, p, t, ok_q, Some(fit_ctrl), c0, fit_work, dirty);
                        for &q in p { b.x(q); }
                        b.x(overflow);
                        b.and_u(run, overflow, fit_ctrl);
                        b.x(overflow);
                    } else {
                        if is_last_in_block {
                            ge_probe_pool(b, &num[1..len_num], &den[..len_den], overflow, Some(run), c0, &work, dirty);
                        } else {
                            add_unsigned(b, &num[..len_num], &den[..len_den], true, c0, h, &work, dirty);
                            ge_probe_pool(b, &num[..len_num], &den[..len_den], overflow, Some(run), c0, &work, dirty);
                        }
                        add_unsigned(b, &acc, t, false, c0, h, &work, dirty);
                        b.x(overflow);
                        b.x(high_bit);
                        trial_mcx_fresh(b, &[run, overflow, high_bit], ok_q, &work, dirty);
                        b.x(high_bit);
                        b.x(overflow);
                    }
                } else {
                    let q = if last_taped { &q_hist[g_idx][..] } else { &trial[..eb] };
                    let extended = [q, &[overflow]].concat();
                    div_rem_fixed(b, &num[..len_num], &den[..len_num], &extended, None, c0, h, &work, dirty);
                    short_mac(b, &acc, t, q, false, c0, h, &work, dirty);
                    let (fc2, fit_work) = work.split_at(2);
                    b.x(overflow);
                    b.and_c(run, overflow, fc2[0]);
                    b.x(overflow);
                    b.x(high_bit);
                    b.and_c(fc2[0], high_bit, fc2[1]);
                    b.x(high_bit);
                    fit_leading_digit(b, q, t, th_len, 0, eb, fc2[1], ok_q, fit_work, dirty);
                    b.x(high_bit);
                    b.and_u(fc2[0], high_bit, fc2[1]);
                    b.x(high_bit);
                    b.x(overflow);
                    b.and_u(run, overflow, fc2[0]);
                    b.x(overflow);
                }
            }
            all_ok.push(ok_q);
            prev_ok = Some(ok_q);

            if let Some((dw, _, _)) = payload {
                let e = if g_idx == 0 { &bb[..eb] } else { &e_hist[g_idx][..] };
                if is_last_block && is_last_in_block && eb == 1 {
                    ge_probe_pool_fresh(b, &dw[..len_num], &den[..len_num], e[0], Some(ok_q), c0, &work, dirty);
                } else {
                    fresh_division(b, &dw[..len_num], &den[..len_num], e, ok_q, c0, h, &work, dirty);
                }
                if g_idx > 0 {
                    add_unsigned(b, bb, e, false, c0, h, &work, dirty);
                }
            }

            let (w_in, w_out) = if s_loc == 0 {
                (prev_max_out.min(width), (prev_max_out + eb).min(width))
            } else if !is_last_block {
                (cum_b.min(width), (cum_b + eb).min(width))
            } else {
                (width, width)
            };
            block_max_out = block_max_out.max(w_out);
            let w_cp_in = w_in.min(cp.len());
            let w_cp_out = w_out.min(cp.len());
            step_meta.push((g_idx, eb, w_in, w_out, unit, guaranteed_in_col));

            if direct_ac {
                if payload.is_some() {
                    if g_idx == 0 {
                        cswap_regs(b, ok_q, &aa[..eb], &bb[..eb]);
                    } else {
                        if unit {
                            short_mac(b, bb, aa, &[ok_q], false, c0, h, &work, dirty);
                        } else {
                            let q = q_hist[g_idx];
                            if guaranteed_in_col {
                                short_mac(b, bb, aa, q, false, c0, h, &work, dirty);
                            } else if work.len() >= eb {
                                let (digits, scratch) = work.split_at(eb);
                                for (&d, &bit) in digits.iter().zip(q) { b.and_c(ok_q, bit, d); }
                                short_mac(b, bb, aa, digits, false, c0, h, scratch, dirty);
                                for (&d, &bit) in digits.iter().zip(q).rev() { b.and_u(ok_q, bit, d); }
                            } else {
                                let (masked, rest) = work.split_first().unwrap();
                                for (k, &bit) in q.iter().enumerate() {
                                    b.and_c(ok_q, bit, *masked);
                                    cadd_fast(b, *masked, &bb[k..], aa, width, c0, h, rest, dirty);
                                    b.and_u(ok_q, bit, *masked);
                                }
                            }
                        }
                        cswap_regs(b, ok_q, aa, bb);
                    }
                }
                if !is_last_block {
                    b.cx(ok_q, par_sub[b_idx]);
                }
                g_idx += 1;
                continue;
            }

            if g_idx == 0 {
                let q = q_hist[0];
                for (&qbit, &pbit) in q.iter().zip(prev) {
                    b.ccx(ok_q, qbit, pbit);
                }
            } else {
                let apply = |b: &mut B, digits: &[QubitId], scratch: &[QubitId]| {
                    if payload.is_some() {
                        short_mac(b, bb, aa, digits, false, c0, h, scratch, dirty);
                    }
                    if !cp.is_empty() {
                        if g_idx == 1 {
                            for (&d, &l) in digits.iter().zip(left) { b.cx(d, l); }
                        } else {
                            short_mac(b, &left[..w_cp_out], &right[..w_cp_in], digits, false, c0, h, scratch, dirty);
                        }
                    }
                    if step_taped || unit {
                        short_mac(b, &prev[..w_out], &cur[..w_in], digits, false, c0, h, scratch, dirty);
                    }
                };
                if unit {
                    apply(b, &[ok_q], &work);
                } else {
                    let q = if step_taped { q_hist[g_idx] } else { &trial[..eb] };
                    if guaranteed_in_col {
                        // ok_q == sq and fresh_division leaves q == 0 when sq == 0 -> no masking needed!
                        apply(b, q, &work);
                    } else if work.len() >= eb {
                        let (digits, scratch) = work.split_at(eb);
                        for (&d, &bit) in digits.iter().zip(q) { b.and_c(ok_q, bit, d); }
                        apply(b, digits, scratch);
                        for (&d, &bit) in digits.iter().zip(q).rev() { b.and_u(ok_q, bit, d); }
                    } else {
                        let (masked, rest) = work.split_first().unwrap();
                        for (k, &bit) in q.iter().enumerate() {
                            b.and_c(ok_q, bit, *masked);
                            let row = |b: &mut B, dst: &[QubitId], src: &[QubitId]| {
                                cadd_fast(b, *masked, &dst[k..], src, width, c0, h, rest, dirty);
                            };
                            if payload.is_some() { row(b, bb, aa); }
                            if !cp.is_empty() { row(b, left, right); }
                            if step_taped { row(b, prev, cur); }
                            b.and_u(ok_q, bit, *masked);
                        }
                    }
                }
            }
            if !step_taped && !unit {
                // Hybrid-taped / compact_nl: advance (prev, cur) AND erase q back to |0> simultaneously!
                // When ok_q == 1, prev == cur == 1 iff right[0] == 1 && cur[1..w_in] == 0.
                let q = &trial[..eb];
                let (&eq1, rem_work) = work.split_first().unwrap();
                let mut eq_ctrls = Vec::with_capacity(w_in + 1);
                eq_ctrls.push(ok_q);
                eq_ctrls.push(par_acc_opt.unwrap_or_else(|| right[0]));
                for &bit in &cur[1..w_in] { b.x(bit); eq_ctrls.push(bit); }
                b.begin();
                trial_mcx_fresh(b, &eq_ctrls, eq1, rem_work, dirty);
                let eq_rec = b.end();
                b.play(&eq_rec, false);
                for &bit in &cur[1..w_in] { b.x(bit); }
                b.cx(eq1, prev[0]);
                if rem_work.len() >= eb + 2 {
                    div_rem_nr_inv(b, &prev[..w_out], &cur[..w_in], q, Some(ok_q), c0, h, rem_work, dirty);
                } else {
                    div_rem_inv(b, &prev[..w_out], &cur[..w_in], q, Some(ok_q), c0, h, rem_work, dirty);
                }
                super::frogdrop::inc_mixed(b, eq1, &prev[..w_out], rem_work, dirty);
                for &bit in &cur[1..w_in] { b.x(bit); }
                b.play(&eq_rec, true);
                for &bit in &cur[1..w_in] { b.x(bit); }
            }
            if let Some(pa) = par_acc_opt {
                b.cx(ok_q, pa);
            }
            if g_idx == 0 {
                if !cp.is_empty() { cswap_regs(b, ok_q, &left[..1], &right[..1]); }
                cswap_regs(b, ok_q, &prev[..eb], &cur[..eb]);
                if payload.is_some() { cswap_regs(b, ok_q, &aa[..eb], &bb[..eb]); }
            } else {
                if !cp.is_empty() { cswap_regs(b, ok_q, &left[..w_cp_out], &right[..w_cp_out]); }
                cswap_regs(b, ok_q, &prev[..w_out], &cur[..w_out]);
                if payload.is_some() { cswap_regs(b, ok_q, aa, bb); }
            }
            if !is_last_block {
                b.cx(ok_q, par_sub[b_idx]);
            }
            g_idx += 1;
        }
        prev_max_out = block_max_out;
        if !is_last_block {
            let swap_uv = if unshifted && b_idx > 0 {
                u.len().saturating_sub(block_cum_prev.saturating_sub(1)).max(1)
            } else {
                u.len()
            };
            let before = sw_saved_iter.as_slice();
            if retire { b.begin(); }
            cswap_saved(b, par_sub[b_idx], &u[..swap_uv], &v[..swap_uv], &mut sw_saved_iter);
            if retire { b.end_trial_step(&before[..before.len() - sw_saved_iter.len()]); }
            cswap_saved(b, par_sub[b_idx], th_prev, th_cur, &mut sw_saved_iter);
        }
    }
    let steps = if joint {
        // The Bezout limb is erased separately. All remaining private
        // storage, including the swap and unrestored suffix, is fresh.
        let skip = if bezout_cp && !bezout_in_base { left.len() } else { 0 };
        let transcript = &store[skip..store.len() - rest.len()];
        b.end_fresh_word(&[&copies[..], transcript, sw_saved_sl, s11_unrest_sl].concat())
    } else { b.end_carry_pair() };
    b.ledger(19);
    b.play(&steps, false);
    b.ledger(19);
    if direct_ac {
        // The threshold test can stop and later restart only between
        // sub-blocks. A rejected q may be nonzero here, so keep the same
        // digit masks as before. Canonicalize once at the widest output
        // touched in each sub-block, even if its last digit was narrower.
        let mut runs = Vec::with_capacity(total_steps);
        for block in &sub_specs {
            let lo = runs.len();
            let hi = lo + block.len();
            let w = step_meta[lo..hi].iter().map(|m| m.3).max().unwrap();
            if b.stage_words && super::lehmer_pl::staged_v4() {
                runs.resize(hi, (lo, hi, w));
            } else {
                // A one-slot run gives the original exchange after every digit.
                runs.extend((lo..hi).map(|i| (i, i + 1, step_meta[i].3)));
            }
        }
        if bezout_cp {
            // Fused Phase 2+3: build (a_col, c_col) AND (left_cp, cp) in ONE pass (sharing masked digits)!
            let (left_cp, cp_work) = if bezout_in_base {
                base.split_at(cp.len())
            } else {
                (left, base)
            };
            b.cx(step0_ok, c_col[0]);
            b.cx(step0_ok, left_cp[0]);
            for &(gi, eb, w_in, w_out, unit, guaranteed_in_col) in &step_meta {
                let ok_q = all_ok[gi];
                let (lo, hi, w) = runs[gi];
                let (a_col, c_col) = if gi >= 1 && (gi - lo.max(1)) % 2 == 1 {
                    (c_col, a_col)
                } else { (a_col, c_col) };
                let (left_cp, cp) = if gi >= 2 && (gi - lo.max(2)) % 2 == 1 {
                    (cp, left_cp)
                } else { (left_cp, cp) };
                let w_cp_in = w_in.min(cp.len());
                let w_cp_out = w_out.min(cp.len());
                if gi == 0 {
                    let q = q_hist[0];
                    // Before gi==0: a_col=0, c_col=step0_ok, left_cp=step0_ok, cp=0, and ok_q => step0_ok.
                    // After gi==0: a_col[0]=ok_q, c_col[0]=step0_ok ^ (ok_q & !q[0]), c_col[1..]=ok_q & q[1..],
                    //              left_cp[0]=step0_ok ^ ok_q, cp[0]=ok_q -> ZERO cswap_regs!
                    b.cx(ok_q, a_col[0]);
                    b.x(q[0]);
                    b.ccx(ok_q, q[0], c_col[0]);
                    b.x(q[0]);
                    for k in 1..eb.min(c_col.len()) { b.ccx(ok_q, q[k], c_col[k]); }
                    b.cx(ok_q, left_cp[0]);
                    b.cx(ok_q, cp[0]);
                } else {
                    if unit {
                        short_mac(b, &a_col[..w_out], &c_col[..w_in], &[ok_q], false, c0, h, cp_work, dirty);
                        if gi == 1 {
                            // Zero-cswap gi==1: left_cp[0] ^= ok_q, cp unchanged (cp[0] ^= ok_q ^ ok_q).
                            b.cx(ok_q, left_cp[0]);
                        } else {
                            short_mac(b, &left_cp[..w_cp_out], &cp[..w_cp_in], &[ok_q], false, c0, h, cp_work, dirty);
                        }
                    } else {
                        let q = q_hist[gi];
                        if guaranteed_in_col {
                            short_mac(b, &a_col[..w_out], &c_col[..w_in], q, false, c0, h, cp_work, dirty);
                            if gi == 1 {
                                b.cx(ok_q, left_cp[0]);
                                b.cx(ok_q, cp[0]);
                                for (&d, &dst) in q.iter().zip(cp) { b.cx(d, dst); }
                            } else {
                                short_mac(b, &left_cp[..w_cp_out], &cp[..w_cp_in], q, false, c0, h, cp_work, dirty);
                            }
                        } else if cp_work.len() >= eb {
                            let (digits, scratch) = cp_work.split_at(eb);
                            for (&d, &bit) in digits.iter().zip(q) { b.and_c(ok_q, bit, d); }
                            short_mac(b, &a_col[..w_out], &c_col[..w_in], digits, false, c0, h, scratch, dirty);
                            if gi == 1 {
                                b.cx(ok_q, left_cp[0]);
                                b.cx(ok_q, cp[0]);
                                for (&d, &dst) in digits.iter().zip(cp) { b.cx(d, dst); }
                            } else {
                                short_mac(b, &left_cp[..w_cp_out], &cp[..w_cp_in], digits, false, c0, h, scratch, dirty);
                            }
                            for (&d, &bit) in digits.iter().zip(q).rev() { b.and_u(ok_q, bit, d); }
                        } else {
                            let (masked, rest) = cp_work.split_first().unwrap();
                            if gi == 1 {
                                b.cx(ok_q, left_cp[0]);
                                b.cx(ok_q, cp[0]);
                            }
                            for (k, &bit) in q.iter().enumerate() {
                                b.and_c(ok_q, bit, *masked);
                                cadd_fast(b, *masked, &a_col[k..w_out], &c_col[..w_in], w_out - k, c0, h, rest, dirty);
                                if gi == 1 {
                                    if k < cp.len() { b.cx(*masked, cp[k]); }
                                } else {
                                    cadd_fast(b, *masked, &left_cp[k..w_cp_out], &cp[..w_cp_in], w_cp_out - k, c0, h, rest, dirty);
                                }
                                b.and_u(ok_q, bit, *masked);
                            }
                        }
                    }
                    if gi + 1 == hi {
                        finish_quotient_run(b, &all_ok[lo.max(1)..hi], &a_col[..w], &c_col[..w]);
                        finish_quotient_run(b, &all_ok[lo.max(2)..hi], &left_cp[..w], &cp[..w]);
                    }
                }
            }
        } else {
        // Phase 2: Build (a_col, c_col) directly in-place ONCE (never uncomputed -> -50% MAC/cswap & -2*B Q!).
        b.cx(step0_ok, c_col[0]);
        for &(gi, eb, w_in, w_out, unit, guaranteed_in_col) in &step_meta {
            let ok_q = all_ok[gi];
            let (lo, hi, w) = runs[gi];
            let (a_col, c_col) = if gi >= 1 && (gi - lo.max(1)) % 2 == 1 {
                (c_col, a_col)
            } else { (a_col, c_col) };
            if gi == 0 {
                let q = q_hist[0];
                b.ccx(ok_q, q[0], a_col[0]);
                for k in 1..eb.min(a_col.len()) { b.ccx(ok_q, q[k], c_col[k]); }
                cswap_regs(b, ok_q, &a_col[..1], &c_col[..1]);
            } else {
                if unit {
                    short_mac(b, &a_col[..w_out], &c_col[..w_in], &[ok_q], false, c0, h, base, dirty);
                } else {
                    let q = q_hist[gi];
                    if guaranteed_in_col {
                        short_mac(b, &a_col[..w_out], &c_col[..w_in], q, false, c0, h, base, dirty);
                    } else if base.len() >= eb {
                        let (digits, scratch) = base.split_at(eb);
                        for (&d, &bit) in digits.iter().zip(q) { b.and_c(ok_q, bit, d); }
                        short_mac(b, &a_col[..w_out], &c_col[..w_in], digits, false, c0, h, scratch, dirty);
                        for (&d, &bit) in digits.iter().zip(q).rev() { b.and_u(ok_q, bit, d); }
                    } else {
                        let (masked, rest) = base.split_first().unwrap();
                        for (k, &bit) in q.iter().enumerate() {
                            b.and_c(ok_q, bit, *masked);
                            cadd_fast(b, *masked, &a_col[k..w_out], &c_col[..w_in], w_out - k, c0, h, rest, dirty);
                            b.and_u(ok_q, bit, *masked);
                        }
                    }
                }
                if gi + 1 == hi {
                    finish_quotient_run(b, &all_ok[lo.max(1)..hi], &a_col[..w], &c_col[..w]);
                }
            }
        }
        // Phase 3: Compute cp via borrowed cp_rec when bezout_cp is inactive.
        if !cp.is_empty() {
            let (left_cp, rest_cp) = base.split_at(cp.len());
            let (right_cp, cp_work) = rest_cp.split_at(cp.len());
            b.begin();
            b.cx(step0_ok, left_cp[0]);
            for &(gi, eb, w_in, w_out, unit, guaranteed_in_col) in &step_meta {
                let ok_q = all_ok[gi];
                let (lo, hi, w) = runs[gi];
                let (left_cp, right_cp) = if gi >= 2 && (gi - lo.max(2)) % 2 == 1 {
                    (right_cp, left_cp)
                } else { (left_cp, right_cp) };
                let w_cp_in = w_in.min(cp.len());
                let w_cp_out = w_out.min(cp.len());
                if gi == 0 {
                    b.cx(ok_q, left_cp[0]);
                    b.cx(ok_q, right_cp[0]);
                } else if gi == 1 {
                    b.cx(ok_q, left_cp[0]);
                    if !unit {
                        b.cx(ok_q, right_cp[0]);
                        if guaranteed_in_col {
                            for (&d, &r) in q_hist[1].iter().zip(right_cp) { b.cx(d, r); }
                        } else {
                            for (&d, &r) in q_hist[1].iter().zip(right_cp) { b.ccx(ok_q, d, r); }
                        }
                    }
                } else {
                    if unit {
                        short_mac(b, &left_cp[..w_cp_out], &right_cp[..w_cp_in], &[ok_q], false, c0, h, cp_work, dirty);
                    } else {
                        let q = q_hist[gi];
                        if guaranteed_in_col {
                            short_mac(b, &left_cp[..w_cp_out], &right_cp[..w_cp_in], q, false, c0, h, cp_work, dirty);
                        } else if cp_work.len() >= eb {
                            let (digits, scratch) = cp_work.split_at(eb);
                            for (&d, &bit) in digits.iter().zip(q) { b.and_c(ok_q, bit, d); }
                            short_mac(b, &left_cp[..w_cp_out], &right_cp[..w_cp_in], digits, false, c0, h, scratch, dirty);
                            for (&d, &bit) in digits.iter().zip(q).rev() { b.and_u(ok_q, bit, d); }
                        } else {
                            let (masked, rest) = cp_work.split_first().unwrap();
                            for (k, &bit) in q.iter().enumerate() {
                                b.and_c(ok_q, bit, *masked);
                                cadd_fast(b, *masked, &left_cp[k..w_cp_out], &right_cp[..w_cp_in], w_cp_out - k, c0, h, rest, dirty);
                                b.and_u(ok_q, bit, *masked);
                            }
                        }
                    }
                    if gi + 1 == hi {
                        let w = w.min(cp.len());
                        finish_quotient_run(b, &all_ok[lo.max(2)..hi], &left_cp[..w], &right_cp[..w]);
                    }
                }
            }
            let cp_rec = b.end_carry_pair();
            b.play(&cp_rec, false);
            for (&r, &dst) in right_cp.iter().zip(cp) { b.cx(r, dst); }
            b.play(&cp_rec, true);
        }
        }
        if let Some((_, a, d)) = payload {
            for j in 0..width {
                b.cx(aa[j], a[j]);
                b.cx(bb[j], d[j]);
            }
        }
    } else {
        for j in 0..width {
            b.cx(prev[j], a_col[j]);
            b.cx(cur[j], c_col[j]);
            if let Some((_, a, d)) = payload {
                b.cx(aa[j], a[j]);
                b.cx(bb[j], d[j]);
            }
        }
        for (&r, &dst) in right.iter().zip(cp) { b.cx(r, dst); }
    }
    for &bit in &all_ok { b.cx(bit, m_par_col); }
    b.cx(step0_ok, m_par_col);
    if bezout_in_base {
        let (left_cp, bz_pool) = base.split_at(cp.len());
        b.begin();
        bezout_ap_from_accp(b, a_col, c_col, cp, m_par_col, step0_ok, left_cp, c0, h, bz_pool, dirty);
        let bz_rec = if b.stage_words && super::lehmer_pl::staged_v4() {
            b.end_fresh_word(left_cp)
        } else { b.end() };
        b.play(&bz_rec, true);
    }
    if retire || joint {
        // A zero-length recording marks the point where both private
        // remainders die. Their dual has just reconstructed the exact
        // contents, including arbitrary data from rejected trials.
        b.begin();
        let mut dead = [u, v].concat();
        if retire && compact_last { dead.push(overflow_opt.unwrap()); }
        let release = b.end_fresh_word(&dead);
        b.play(&release, true);
    }
    b.ledger(19);
    b.play(&steps, true);
    b.ledger(19);
    if bezout_cp && !bezout_in_base {
        let bz_pool = &store[cp.len()..];
        b.begin();
        bezout_ap_from_accp(b, a_col, c_col, cp, m_par_col, step0_ok, left, c0, h, bz_pool, dirty);
        let bz_rec = if b.stage_words && super::lehmer_pl::staged_v4() {
            b.end_fresh_word(left)
        } else { b.end() };
        b.play(&bz_rec, true);
    }

    b.free_n(&extra);
    b.free_n(&copies);
    true
}

// Reserve the prefix count, two running flags and w digit
// wires. On the tightest columns the overflow occupies h until
// the bridge is undone. No suffix addition needs a gated tail.
// The suffix count can use the high bits of the matrix outputs.
pub(super) fn packed_space(w: usize) -> usize {
    use super::lehmer_pl::m_lim_for_b;
    let bits = |x: usize| (usize::BITS - x.leading_zeros()) as usize;
    // At B=3 the last counter borrows two matrix bits and needs
    // one external bit in addition to the two acceptance flags.
    if w == 3 { 8 } else { w + 2 + bits(m_lim_for_b(w / 2)) }
}

// Used only when recovering the companion after releasing both inputs.
// The caller interchanges the off-diagonal entries after recovery.
pub(super) fn try_packed_trial(
    b: &mut B,
    u: &[QubitId],
    v: &[QubitId],
    p: &[QubitId],
    t: &[QubitId],
    active: QubitId,
    a: &[QubitId],
    c: &[QubitId],
    parity: QubitId,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
    normalized: bool,
) -> bool {
    let w = a.len();
    let free = super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize);
    if !b.stage_words
        || !super::lehmer_pl::slim_staged()
        || !(3..=14).contains(&w)
        || u.len() != v.len()
        || u.len() < 2 * w
        || p.len() != t.len()
        || p.len() <= w
        || free < packed_space(w)
        || free >= prefix_trial_space(w, w / 2)
    {
        return false;
    }
    packed_trial(b, u, v, p, t, active, a, c, parity, c0, h, dirty, normalized);
    b.col_sig.1.extend([62, w as u64]);
    true
}

// The first block consumes each quotient into the denominator pair.
// At the restart the next denominator is at least 2^limit, either
// by crossing the threshold or by the Fibonacci bound on the first
// rejected digit. After that bridge, the remaining continuant is less
// than 2^(w-split). Thus its high lanes are clean until the bridge
// itself is applied on the way back. No precision windows change.
fn packed_trial(
    b: &mut B,
    u: &[QubitId],
    v: &[QubitId],
    p: &[QubitId],
    t: &[QubitId],
    active: QubitId,
    a: &[QubitId],
    c: &[QubitId],
    parity: QubitId,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
    normalized: bool,
) {
    use super::lehmer_pl::{fib_e_bits, lehmer_q_cap, m_lim_for_b};
    let w = a.len();
    // These two asymmetric splits save a quotient slot or a counter bit.
    // Neither moves the final threshold or changes the input windows.
    let split = match w {
        8 => 3,
        12 => 5,
        _ => w / 2,
    };
    let n = p.len();
    let limit = n - w + split;
    let early = m_lim_for_b(split);
    let late = 1 + m_lim_for_b(w - split);
    let bank = b.alloc_n(lehmer_q_cap() - b.live as usize);
    let bits = |n: usize| (usize::BITS - n.leading_zeros()) as usize;
    let (prefix, rest) = bank.split_at(bits(early));
    // The suffix produces at most w-split bits in either coefficient.
    // Its counter is zero again before the bridge expands them to w bits.
    // Prefer external wires if they leave one free for the matrix update.
    let borrow = rest.len() == w + 2;
    let extra = rest.len().saturating_sub(w + 3);
    let external = if w == 3 { 1 } else { bits(late).min(extra.saturating_sub(1)) };
    let (private, rest) = rest.split_at(external);
    let high = [&a[w - split..], &c[w - split..]].concat();
    let (loan, upper) = high.split_at(bits(late) - external);
    let suffix_bits = [private, loan].concat();
    let suffix = &suffix_bits[..];
    let (flags, rest) = rest.split_at(2);
    let mut digits = rest.to_vec();
    if borrow { digits.push(h); }
    let mut tape = Vec::new();
    for i in 0..early + late {
        let first = i < early;
        let s = if first { i } else { i - early };
        let eb = if first {
            fib_e_bits(split, s)
        } else if s == 0 {
            w
        } else {
            fib_e_bits(w - split, s - 1)
        };
        let (x, y, z, d) = if s % 2 == 0 { (u, v, p, t) } else { (v, u, t, p) };
        let ok = flags[i % 2];
        let run = if s == 0 { active } else { flags[1 - i % 2] };
        let count = if first { prefix } else { suffix };
        let len = u.len()
            - if first || normalized {
                fib_drop(s)
            } else if s == 0 {
                0
            } else {
                split - 1 + fib_drop(s - 1)
            };
        let unit = eb == 1;
        let extra = usize::from(!first && !unit && !trial_saturation_rejects(w - split, s, eb));
        // A rejected suffix can leave all w+1 wires dirty. Keep them
        // out of the bank even when the next digit is shorter.
        let (q, work) = digits.split_at(if unit { 0 } else { eb + extra });
        let work = if first {
            &work[..work.len() - usize::from(borrow)]
        } else {
            &digits[w + 1..]
        };
        let h = if !first && borrow { c0 } else { h };
        let bridge = i == early;
        let mut bank = work.to_vec();
        if first {
            bank.extend_from_slice(private);
        } else if bridge {
            // Both flags were cleared at the end of the first block.
            bank.push(flags[1 - i % 2]);
        } else {
            bank.extend_from_slice(upper);
        }
        let (width, depth) = if first {
            (w, i)
        } else if bridge {
            (w, 0)
        } else {
            (w - split, s - 1)
        };
        let l = width.saturating_sub(fib_drop(depth)).max(1);
        // Removing depth positive quotients divides the bound on
        // the remaining continuant by at least F_(depth+1). After
        // a suffix miss there are no more hits, so (a,c) remains
        // (0,active). A prefix miss can still lead to a full bridge
        // digit. Only lend these high bits in the suffix.
        if !first {
            bank.extend_from_slice(&a[l..width]);
            bank.extend_from_slice(&c[l..width]);
        }
        let work = bank.as_slice();
        let clear = |b: &mut B, v: usize, flag: QubitId| {
            for (k, &bit) in count.iter().enumerate() {
                if v >> k & 1 == 0 {
                    b.x(bit);
                }
            }
            b.begin();
            trial_mcx_fresh(b, count, flag, work, dirty);
            let pred = b.end();
            b.play(&pred, true);
            for (k, &bit) in count.iter().enumerate() {
                if v >> k & 1 == 0 {
                    b.x(bit);
                }
            }
        };
        // The suffix counter is <= s before the increment and after
        // its undo. Exclude the bridge, where its high wires overlap
        // the full matrix. The counter logic itself uses the old bank.
        let mut arithmetic = bank.clone();
        if super::lehmer_pl::slim_staged() && !first && !bridge { arithmetic.extend_from_slice(&suffix[bits(s)..]); }
        let work = arithmetic.as_slice();
        b.begin();
        if first {
            b.begin();
            // Before the first denominator update the extension of p
            // is still zero, including on a disabled column. The test
            // and the remainder division both finish before that update.
            let mut div_bank = bank.clone();
            if i == 0 { div_bank.extend_from_slice(&z[n - w..]); }
            // Before step s the prefix length is at most s. The
            // counter is restored before either tape is unwound.
            let count_bits = bits(s);
            div_bank.extend_from_slice(&prefix[count_bits..]);
            if i == 0 { div_bank.push(flags[1]); }
            let work = &div_bank[..];
            let (&go, scratch) = work.split_first().unwrap();
            b.begin();
            nz_probe_pool_fresh(b, &d[limit..], go, Some(run), scratch, dirty);
            b.cx(run, go);
            let under = b.end();
            b.play(&under, false);
            ge_probe_pool_fresh(b, &x[eb..len], &y[..len], ok, Some(go), c0, &[scratch, q].concat(), dirty);
            b.cx(go, ok);
            b.play(&under, true);
            if unit {
                csub_fast(b, ok, &x[..len], &y[..len], len, c0, h, work, dirty);
            } else {
                fresh_division_fit(b, &x[..len], &y[..len], q, ok, c0, h, work, dirty);
            }
            b.end_trial_step(&[q, &[ok]].concat());
        } else if unit {
            let (&over, temp) = work.split_first().unwrap_or((&h, &[]));
            b.begin();
            ge_probe_pool_fresh(b, &x[1..len], &y[..len], over, Some(run), c0, temp, dirty);
            b.cx(run, over);
            let small = b.end();
            b.play(&small, false);
            for &bit in z {
                b.x(bit);
            }
            ge_probe_pool_fresh(b, z, d, ok, Some(over), c0, temp, dirty);
            for &bit in z {
                b.x(bit);
            }
            b.play(&small, true);
            if i + 1 < early + late {
                // Only an accepted unit lets the next test read these
                // values. All other lanes unwind the same private tape.
                add_unsigned(b, &x[..len], &y[..len], true, c0, h, work, dirty);
                add_unsigned(b, z, d, false, c0, h, work, dirty);
            }
        } else {
            if s == 0 {
                b.begin();
            }
            // At entry and after undoing the matrix update, the
            // acceptance bit and the current flag are clean.
            let mut div_bank = arithmetic.clone();
            if bridge {
                div_bank.extend_from_slice(private);
                // After canonicalization z is the old divisor of the
                // last accepted digit, or the unchanged predecessor.
                // Both lie strictly below the restart threshold.
                div_bank.extend_from_slice(&z[limit..]);
            }
            div_bank.push(ok);
            private_rows(b, &x[..len], &y[..len], q, true, c0, h, &div_bank, dirty, (!bridge && super::lehmer_pl::slim_staged()).then_some(false));
            if s == 0 {
                b.end_trial_step(q);
            }
        }
        // Both arithmetic tapes are replayed intact when recovering
        // this digit. Pair their local carry measurements even in the
        // opaque matrix producer. Private trial words stay opaque.
        let div = b.end_carry_pair();
        b.play(&div, false);
        let mut mac_bank = arithmetic;
        let next_l = width.saturating_sub(fib_drop(depth + 1)).max(1);
        // The denominator update is undone before the matrix gains
        // this digit, so it can also borrow the next pair of zeroes.
        if !first && !bridge && next_l < l {
            mac_bank.extend_from_slice(&a[next_l..l]);
            mac_bank.extend_from_slice(&c[next_l..l]);
        }
        if bridge {
            mac_bank.extend_from_slice(&high);
            mac_bank.extend_from_slice(private);
        }
        b.begin();
        if first {
            mac_bank.extend_from_slice(&prefix[bits(s)..]);
            if i == 0 { mac_bank.push(flags[1]); }
            let work = &mac_bank[..];
            if unit {
                cadd_fast(b, ok, &z[..limit + 1], &d[..limit], limit + 1, c0, h, work, dirty);
            } else {
                if i == 1 {
                    for &bit in &z[..limit] {
                        b.x(bit);
                    }
                    super::frogdrop::inc_mixed(b, ok, &z[..limit], work, dirty);
                    for &bit in &z[..limit] {
                        b.x(bit);
                    }
                }
                b.begin();
                fresh_division_fit(b, &z[..limit + eb], &d[..limit], q, ok, c0, h, work, dirty);
                let mac = b.end();
                b.play(&mac, true);
                if i == 1 {
                    super::frogdrop::inc_mixed(b, ok, &z[..limit + eb], work, dirty);
                }
            }
        } else if !unit {
            // The inverse packed divider maps (z,q) to z+q*d, with
            // its high limb on q. For z=d use z-1 as the remainder,
            // then increment the entire result. Equality can occur
            // only just after the first accepted digit (a clipped
            // predecessor and a unit quotient). The same adjustment
            // is safe on any positive z below d.
            let work = &mac_bank[..];
            let adjust = match s {
                0 => Some(prefix[0]),
                1 => Some(run),
                _ => None,
            };
            if let Some(g) = adjust {
                for &bit in z {
                    b.x(bit);
                }
                super::frogdrop::inc_mixed(b, g, z, work, dirty);
                for &bit in z {
                    b.x(bit);
                }
            }
            b.begin();
            private_rows(b, z, d, q, true, c0, h, work, dirty, super::lehmer_pl::slim_staged().then_some(true));
            let mac = b.end();
            b.play(&mac, true);
            if let Some(g) = adjust {
                super::frogdrop::inc_mixed(b, g, &[z, q].concat(), work, dirty);
            }
        }
        let mac = b.end_carry_pair();
        b.play(&mac, false);
        if !first && !unit {
            let work = &mac_bank[..];
            for &bit in q {
                b.x(bit);
            }
            trial_mcx_fresh(b, &[q, &[run]].concat(), ok, work, dirty);
            for &bit in q {
                b.x(bit);
            }
        }
        let work = bank.as_slice();
        b.begin();
        if s != 0 {
            clear(b, s, run);
        }
        super::frogdrop::inc_mixed(b, ok, count, work, dirty);
        if i + 1 == early || i + 1 == early + late {
            clear(b, s + 1, ok);
        }
        if i + 1 == early {
            b.begin();
            cswap_regs(b, prefix[0], u, v);
            b.end_trial_step(&[]);
            cswap_regs(b, prefix[0], p, t);
        }
        let ctr = b.end();
        b.play(&ctr, false);
        tape.push((div, mac, ctr, ok, eb, q, bank, first, h, l));
    }
    b.cx(active, parity);
    b.cx(prefix[0], parity);
    b.cx(suffix[0], parity);
    // Each quotient matrix is symmetric. Walking the digits backwards
    // builds the transposed matrix once, as the threshold tape unwinds.
    b.cx(active, c[0]);
    for (i, (div, mac, ctr, ok, eb, q, work, first, h, l)) in tape.into_iter().enumerate().rev() {
        b.play(&ctr, true);
        let mut work = work;
        if first {
            work.extend_from_slice(&prefix[bits(i)..]);
            if i == 0 { work.push(flags[1]); }
        }
        if i == early {
            work.extend_from_slice(private);
        } else if !first && super::lehmer_pl::slim_staged() {
            work.extend_from_slice(&suffix[bits(i - early)..]);
        }
        let work = &work[..];
        let (a, c) = (&a[..l], &c[..l]);
        if !first && eb > 1 {
            // Retain ok across MAC reversal, then erase it from the
            // updated continuant. No second copy or inverse test.
            let accept = ok;
            b.play(&mac, true);
            // A rejected digit can be dirty, but then there are no
            // later hits. Mask the unit coefficient instead of every
            // quotient bit. The source survives the multiply unchanged.
            b.cx(active, c[0]);
            b.cx(accept, c[0]);
            short_mac(b, a, c, &q[..eb], false, c0, h, work, dirty);
            b.cx(accept, c[0]);
            b.cx(active, c[0]);
            cswap_regs(b, accept, a, c);
            // A miss implies no later accepted digits, hence a=0.
            // A hit just moved a positive continuant into a.
            nz_probe_pool(b, a, accept, None, work, dirty);
        } else {
            b.play(&mac, true);
            if eb == 1 {
                cadd_fast(b, ok, a, c, w, c0, h, work, dirty);
            } else {
                short_mac(b, a, c, q, false, c0, h, work, dirty);
            }
            cswap_regs(b, ok, a, c);
        }
        if i == early {
            b.begin();
            // On the dual the bridge division must reconstruct the
            // remainders before their phase correction is applied.
            let dead = b.end_fresh_word(&[u, v].concat());
            b.play(&dead, true);
        }
        b.play(&div, true);
    }
    b.free_n(&bank);
}

// Write (a,c) directly. Only the private remainders, threshold updates
// and control bookkeeping go on the cleanup tape. The caller supplies
// fresh matrix outputs and a separate producer for both remainders.
//
// In the first block, z + q*d encodes both z and q when z < d.
// Use an inverse divider for this update so every early step can reuse
// the same digit wires. At the restart a rejected digit can be arbitrary.
// Give each explicit suffix digit its own slot and mask the matrix update.
fn direct_trial(
    b: &mut B,
    u: &[QubitId],
    v: &[QubitId],
    p: &[QubitId],
    t: &[QubitId],
    active: QubitId,
    a: &[QubitId],
    c: &[QubitId],
    parity: QubitId,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
    normalized: bool,
) -> bool {
    use super::lehmer_pl::{fib_e_bits, lehmer_q_cap, m_lim_for_b};
    let w = a.len();
    let avail = lehmer_q_cap().saturating_sub(b.live as usize);
    let bits_for = |n: usize| (usize::BITS - n.leading_zeros()) as usize;
    let space = |cut: usize| {
        let m = m_lim_for_b(w - cut);
        w + (0..m).map(|s| fib_e_bits(w - cut, s)).filter(|&e| e > 1).sum::<usize>()
            + bits_for(m_lim_for_b(cut)) + bits_for(m) + 4
    };
    // Prefer a half-width restart. Two divisor ranges suffice up
    // through 2w/3. Larger cuts trade extra probes for a shorter tape.
    let mut split = 2 * w / 3;
    if w >= 4 && avail >= space(w / 2) { split = w / 2; }
    if avail < space(split) && w >= 4 {
        split = (split + 1..w).find(|&cut| avail >= space(cut)).unwrap_or(split);
    }
    let n = p.len();
    let limit = n - w + split;
    let early = m_lim_for_b(split);
    let late = 1 + m_lim_for_b(w - split);
    let bits = |i| {
        if i < early {
            fib_e_bits(split, i)
        } else if i == early {
            w
        } else {
            fib_e_bits(w - split, i - early - 1)
        }
    };
    let slots: usize = (early..early + late).map(bits).filter(|&e| e > 1).sum();
    // Two running flags and two overflow bits. The last digit can use an empty carry bank.
    let total = bits_for(early) + bits_for(late - 1) + 2;
    if avail < slots + total + 2 {
        return false;
    }
    // Retain the individual enables if that still leaves a carry bank.
    let unary = avail >= slots + early + late + n + 3;
    let bank = b.alloc_n(avail);
    let (prefix, rest) = bank.split_at(if unary { 0 } else { bits_for(early) });
    let (suffix, rest) = rest.split_at(if unary { 0 } else { bits_for(late - 1) });
    let (flags, rest) = rest.split_at(if unary { early + late } else { 2 });
    let ok: Vec<_> = flags.iter().copied().cycle().take(early + late).collect();
    let (high, overflow, par) = (rest[0], rest[1], if unary { rest[2] } else { prefix[0] });
    let mut used = if unary { 3 } else { 2 };
    let mut steps = Vec::with_capacity(2 * (early + late));
    b.cx(active, c[0]);
    for i in 0..early + late {
        let first = i < early;
        let s = if first { i } else { i - early };
        let eb = bits(i);
        let run = if s == 0 { active } else { ok[i - 1] };
        let (x, y, z, d) = if s % 2 == 0 { (u, v, p, t) } else { (v, u, t, p) };
        let len = u.len()
            - if first || normalized {
                fib_drop(s)
            } else if s == 0 {
                0
            } else {
                split - 1 + fib_drop(s - 1)
            };
        let (q, work) = rest[used..].split_at(if eb == 1 { 0 } else { eb });
        // Reserve a comparison bit across the final digit and its
        // unit successor. They have the same unused suffix of rest.
        let pair = i + 2 >= ok.len() && bits(ok.len() - 2) >= 2
            && bits(ok.len() - 1) == 1 && work.len() >= 4;
        let (unit, work) = work.split_at(usize::from(pair));
        let scratch;
        let work = if first { scratch = [work, &[high,overflow]].concat(); &scratch[..] } else { work };
        let count = if first { prefix } else { suffix };
        // Each block accepts a prefix. Before step s the previous
        // enable is exactly [count == s]. Clear the final enable
        // after counting it, using the same identity at s + 1.
        let clear = |b: &mut B, len: usize, flag: QubitId| {
            for (k, &bit) in count.iter().enumerate() {
                if len >> k & 1 == 0 {
                    b.x(bit);
                }
            }
            trial_mcx(b, count, flag, work, dirty);
            for (k, &bit) in count.iter().enumerate() {
                if len >> k & 1 == 0 {
                    b.x(bit);
                }
            }
        };
        b.begin();
        if first {
            b.begin();
            let (&go, scratch) = work.split_first().unwrap();
            b.begin();
            nz_probe_pool_fresh(b, &d[limit..], go, Some(run), scratch, dirty);
            b.cx(run, go);
            let under = b.end();
            b.play(&under, false);
            if limit + eb > n && 3 * split > 2 * w {
                // A divisor in [2^(n-k-1), 2^(n-k)) allows k bits
                // of digit without overflow. A longer digit crosses
                // 2^(n-1), so it is safe to defer it to the restart.
                let (big, pad) = scratch.split_first().unwrap();
                for k in w-split..=eb {
                    b.begin();
                    if k == eb {
                        nz_probe_pool(b, &d[n-k..limit], *big, Some(go), pad, dirty);
                        b.cx(go, *big);
                    } else {
                        for &bit in &d[n-k..limit] { b.x(bit); }
                        trial_mcx(b, &[&[go][..], &d[n-k-1..limit]].concat(), *big, pad, dirty);
                        for &bit in &d[n-k..limit] { b.x(bit); }
                    }
                    let pred = b.end();
                    b.play(&pred, false);
                    ge_probe_pool(b, &x[k..len], &y[..len], ok[i], Some(*big), c0, pad, dirty);
                    b.play(&pred, true);
                }
            } else if limit + eb > n {
                let (big, pad) = scratch.split_first().unwrap();
                b.begin();
                nz_probe_pool_fresh(b, &d[n-split..limit], *big, Some(go), pad, dirty);
                let pred = b.end();
                b.play(&pred, false);
                b.cx(*big, go);
                ge_probe_pool(b, &x[eb..len], &y[..len], ok[i], Some(go), c0, pad, dirty);
                ge_probe_pool(b, &x[w-split..len], &y[..len], ok[i], Some(*big), c0, pad, dirty);
                b.cx(*big, go);
                b.play(&pred, true);
            } else {
                ge_probe_pool_fresh(b, &x[eb..len], &y[..len], ok[i], Some(go), c0, scratch, dirty);
            }
            b.cx(go, ok[i]);
            b.play(&under, true);
            if eb == 1 {
                csub_fast(b, ok[i], &x[..len], &y[..len], len, c0, h, work, dirty);
            } else {
                fresh_division_fit(b, &x[..len], &y[..len], q, ok[i], c0, h, work, dirty);
            }
            b.end_trial_step(&[q, &[ok[i]]].concat());
        } else {
            // Only a continuing branch can affect the matrix. On
            // that branch both overflow bits are zero on entry.
            used += q.len();
            b.begin();
            if eb == 1 {
                ge_probe_pool(b, &x[1..len], &y[..len], overflow, Some(run), c0, work, dirty);
                if i + 1 < ok.len() {
                    add_unsigned(b, &x[..len], &y[..len], true, c0, h, work, dirty);
                }
            } else {
                let capped = trial_saturation_rejects(w - split, s, eb);
                let ext = [q, &[overflow][..usize::from(!capped)]].concat();
                private_trial_division(b, &x[..len], &y[..len], &ext, true, c0, h, work, dirty);
            }
            b.end_trial_step(q);
            let acc = [z, &[high]].concat();
            if eb == 1 {
                if i + 1 < ok.len() {
                    add_unsigned(b, &acc, d, false, c0, h, work, dirty);
                }
            } else if pair {
                trial_terminal_pair(b, &acc, d, q, unit[0], c0, h, work, dirty);
            } else {
                short_mac(b, &acc, d, q, false, c0, h, work, dirty);
            }
            b.begin();
            b.x(high);
            b.x(overflow);
            if eb == 1 {
                if pair {
                    trial_mcx_fresh(b, &[run, overflow, unit[0]], ok[i], work, dirty);
                } else if i + 1 == ok.len() {
                    b.and_c(run, overflow, h);
                    for &bit in z {
                        b.x(bit);
                    }
                    ge_probe_pool_fresh(b, z, d, ok[i], Some(h), c0, work, dirty);
                    for &bit in z {
                        b.x(bit);
                    }
                    b.and_u(run, overflow, h);
                } else {
                    trial_mcx_fresh(b, &[run, high, overflow], ok[i], work, dirty);
                }
            } else {
                b.and_c(run, overflow, h);
                b.and_c(h, high, c0);
                fit_leading_digit(b, q, d, n, 0, eb, c0, ok[i], work, dirty);
                b.and_u(h, high, c0);
                b.and_u(run, overflow, h);
            }
            b.x(overflow);
            b.x(high);
            b.end_trial_step(&[ok[i]]);
        }
        let step = b.end();
        b.play(&step, false);
        steps.push(step);
        // Keep this update outside the recordings. A rejected early
        // quotient is already zero. Later digits need explicit masking.
        // Every enabled step follows an enabled prefix. Alternate
        // the two matrix lanes statically, then canonicalize just once
        // at each block boundary with the accepted prefix parity.
        let (a, c) = if s % 2 == 0 { (a, c) } else { (c, a) };
        if i == 0 {
            // The first source is one when enabled, and the clamped
            // quotient is zero when disabled.
            if eb == 1 { b.cx(ok[i], a[0]); }
            for (&bit, &dst) in q.iter().zip(a) { b.cx(bit, dst); }
        } else if eb == 1 {
            cadd_fast(b, ok[i], a, c, w, c0, h, work, dirty);
        } else if first {
            short_mac(b, a, c, q, false, c0, h, work, dirty);
        } else if eb >= 4 && work.len() >= w + eb {
            let (digit, pool) = work.split_at(eb);
            for (&bit, &masked) in q.iter().zip(digit) {
                b.and_c(ok[i], bit, masked);
            }
            short_mac(b, a, c, digit, false, c0, h, pool, dirty);
            for (&bit, &masked) in q.iter().zip(digit) {
                b.and_u(ok[i], bit, masked);
            }
        } else {
            let bit = h;
            for (j, &digit) in q.iter().enumerate() {
                b.and_c(ok[i], digit, bit);
                cadd_fast(b, bit, &a[j..], c, w, c0, c0, work, dirty);
                b.and_u(ok[i], digit, bit);
            }
        }
        b.begin();
        if !unary && s != 0 {
            clear(b, s, run);
        }
        if first {
            if eb == 1 {
                cadd_fast(b, ok[i], &z[..limit + 1], &d[..limit], limit + 1, c0, h, work, dirty);
            } else {
                // At i=1, z is the first active divisor and so is
                // positive, but truncation may have left z==d.
                if i == 1 {
                    for &bit in &z[..limit] {
                        b.x(bit);
                    }
                    super::frogdrop::inc_mixed(b, ok[i], &z[..limit], work, dirty);
                    for &bit in &z[..limit] {
                        b.x(bit);
                    }
                }
                b.begin();
                let (zw, dw) = if limit + eb > n { (n, n) } else { (limit + eb, limit) };
                fresh_division_fit(b, &z[..zw], &d[..dw], q, ok[i], c0, h, work, dirty);
                let mul = b.end();
                b.play(&mul, true);
                if i == 1 {
                    super::frogdrop::inc_mixed(b, ok[i], &z[..zw], work, dirty);
                }
            }
        }
        if unary {
            b.cx(ok[i], par);
        } else {
            super::frogdrop::inc_mixed(b, ok[i], count, work, dirty);
            if i + 1 == early {
                clear(b, s + 1, ok[i]);
            }
        }

        if i + 1 == early {
            b.begin();
            cswap_regs(b, par, u, v);
            b.end_trial_step(&[]);
            cswap_regs(b, par, p, t);
        }
        let step = b.end();
        b.play(&step, false);
        steps.push(step);
        if i + 1 == early || i + 1 == early + late {
            if unary {
                finish_quotient_run(b, &ok[i - s..=i], a, c);
            } else {
                cswap_regs(b, count[0], a, c);
            }
        }
    }
    b.cx(active, parity);
    b.cx(par, parity);
    if !unary {
        b.cx(suffix[0], parity);
    }
    b.begin();
    // The empty tape marks where the private outputs expire. The
    // paired adjoint restores them by replaying the original steps.
    // Threshold words are public and always receive the full inverse.
    let end = b.end_fresh_word(&[u, v, &[overflow]].concat());
    b.play(&end, true);
    for step in steps.iter().rev() {
        b.play(step, true);
    }
    b.free_n(&bank);
    true
}

// Within each half the accepted digits form a prefix. Retain just
// the two lengths and a rolling pair of flags. The low bit of each
// length also supplies the corresponding exchange parity.
fn prefix_trial_space(w: usize, split: usize) -> usize {
    use super::lehmer_pl::m_lim_for_b;
    let bits = |n: usize| (usize::BITS - n.leading_zeros()) as usize;
    // Two flags, high sum bit, overflow, and two scratch wires
    // (the equal-denominator predicate and gated inverse divider).
    3 * w + bits(m_lim_for_b(split)) + bits(m_lim_for_b(w - split) + 1) + 6
}

// Divide the trial in two. The first block accepts a quotient only
// while both denominators are below the interior bound. A quotient
// outside the Fibonacci budget is left for the restart. On the last
// block no restart is possible and a miss can simply poison the private
// dividend. Accumulate the matrix column in place so digits need not
// be retained between steps.
fn split_trial(
    b: &mut B,
    u: &[QubitId],
    v: &[QubitId],
    p: &[QubitId],
    t: &[QubitId],
    active: QubitId,
    a: &[QubitId],
    c: &[QubitId],
    parity: QubitId,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
    split: usize,
    normalized: bool,
) {
    use super::lehmer_pl::{fib_e_bits, lehmer_q_cap, m_lim_for_b};
    let w = a.len();
    b.col_sig.1.extend([56, split as u64]);
    let early = m_lim_for_b(split);
    let late = 1 + m_lim_for_b(w - split);
    let bank = b.alloc_n(lehmer_q_cap() - b.live as usize);
    let (prev, rest) = bank.split_at(w);
    let (cur, rest) = rest.split_at(w);
    let (trial, rest) = rest.split_at(w);
    let compact = bank.len() < 3 * w + early + late + 7;
    let bits = |n: usize| (usize::BITS - n.leading_zeros()) as usize;
    let (prefix, rest) = rest.split_at(if compact { bits(early) } else { 0 });
    let (suffix, rest) = rest.split_at(if compact { bits(late) } else { 0 });
    let (flags, rest) = rest.split_at(if compact { 2 } else { early + late });
    let ok: Vec<_> = flags.iter().copied().cycle().take(early + late).collect();
    let (high, overflow) = (rest[0], rest[1]);
    let par = if compact { prefix[0] } else { rest[2] };
    let n = p.len();
    let limit = n - w + split;
    b.begin();
    b.cx(active, cur[0]);
    for i in 0..early + late {
        let first = i < early;
        let s = if first { i } else { i - early };
        let eb = if first {
            fib_e_bits(split, s)
        } else if s == 0 {
            w
        } else {
            fib_e_bits(w - split, s - 1)
        };
        let q = &trial[..eb];
        // A rejected digit can leave nonzero high bits throughout
        // the final block. Never use those bits for clean carries.
        let mut work = if compact {
            let mut free = rest[2..].to_vec();
            if first { free.extend_from_slice(suffix); }
            free
        } else {
            [&rest[3..], &ok[i + 1..]].concat()
        };
        if first { work.extend_from_slice(&trial[eb..]); }
        let count = if first { prefix } else { suffix };
        // Before step s, run iff the count reached s. After the
        // last step, its own flag is equivalent to reaching s + 1.
        let clear = |b: &mut B, len: usize, flag: QubitId| {
            for (k, &bit) in count.iter().enumerate() {
                if len >> k & 1 == 0 { b.x(bit); }
            }
            trial_mcx(b, count, flag, &rest[2..], dirty);
            for (k, &bit) in count.iter().enumerate() {
                if len >> k & 1 == 0 { b.x(bit); }
            }
        };
        let (x, y, z, d) = if s % 2 == 0 { (u, v, p, t) } else { (v, u, t, p) };
        let run = if s == 0 { active } else { ok[i - 1] };
        let len = u.len()
            // The common scale permits a drop at the crossing.
            // Independently normalized inputs only have the local
            // Fibonacci bound, starting over at each block.
            - if first || normalized {
                fib_drop(s)
            } else if s == 0 {
                0
            } else {
                split.saturating_sub(1) + fib_drop(s - 1)
            };
        if first {
            b.begin();
            let (&go, scratch) = work.split_first().unwrap();
            b.begin();
            nz_probe_pool_fresh(b, &d[limit..], go, Some(run), scratch, dirty);
            b.cx(run, go);
            let under = b.end();
            b.play(&under, false);
            ge_probe_pool_fresh(b, &x[eb..len], &y[..len], ok[i], Some(go), c0, scratch, dirty);
            b.cx(go, ok[i]);
            b.play(&under, true);
            if eb == 1 {
                csub_fast(b, ok[i], &x[..len], &y[..len], len, c0, h, &work, dirty);
                b.end_trial_step(&[ok[i]]);
                cadd_fast(b, ok[i], &z[..limit + 1], &d[..limit], limit + 1, c0, h, &work, dirty);
            } else {
                fresh_division_fit(b, &x[..len], &y[..len], q, ok[i], c0, h, &work, dirty);
                b.end_trial_step(&[q, &[ok[i]]].concat());
                short_mac(b, &z[..limit + eb], &d[..limit], q, false, c0, h, &work, dirty);
            }
        } else {
            let acc = [z, &[high]].concat();
            if eb == 1 {
                ge_probe_pool(b, &x[1..len], &y[..len], overflow, Some(run), c0, &work, dirty);
                if i + 1 < ok.len() {
                    add_unsigned(b, &x[..len], &y[..len], true, c0, h, &work, dirty);
                }
                add_unsigned(b, &acc, d, false, c0, h, &work, dirty);
            } else {
                let capped = trial_saturation_rejects(w - split, s, eb);
                let ext = [q, &[overflow][..usize::from(!capped)]].concat();
                // At the restart the previous block has consumed every
                // accepted digit. This first division still has a fresh
                // destination, including its overflow bit. Later rejects
                // can leave a dirty digit, so undo those steps first.
                if s == 0 { b.begin(); }
                private_trial_division(b, &x[..len], &y[..len], &ext, true, c0, h, &work, dirty);
                if s == 0 {
                    b.end_trial_step(&ext);
                    b.begin();
                    let dead = b.end_fresh_word(&[u, v].concat());
                    b.play(&dead, false);
                }
                short_mac(b, &acc, d, q, false, c0, h, &work, dirty);
            }
            b.x(high);
            b.x(overflow);
            if eb == 1 {
                trial_mcx_fresh(b, &[run, high, overflow], ok[i], &work, dirty);
            } else {
                b.and_c(run, overflow, h);
                b.and_c(h, high, work[0]);
                fit_leading_digit(b, q, d, n, 0, eb, work[0], ok[i], &work[1..], dirty);
                b.and_u(h, high, work[0]);
                b.and_u(run, overflow, h);
            }
            b.x(overflow);
            b.x(high);
        }
        if compact && s != 0 { clear(b, s, run); }
        if eb == 1 {
            cadd_fast(b, ok[i], prev, cur, w, c0, h, &work, dirty);
            cswap_regs(b, ok[i], prev, cur);
        } else if first {
            // The small quotient is zero when disabled. Reverse the
            // clamped divider directly to absorb it into the matrix.
            if i == 0 {
                cswap_regs(b, ok[i], &prev[..eb], q);
            } else {
                if i == 1 {
                    b.cx(ok[i], prev[0]);
                }
                b.begin();
                fresh_division_fit(b, prev, cur, q, ok[i], c0, h, &work, dirty);
                let absorb = b.end();
                b.play(&absorb, true);
                if i == 1 {
                    super::frogdrop::inc_mixed(b, ok[i], prev, &work, dirty);
                }
            }
            cswap_regs(b, ok[i], prev, cur);
        } else if s < 2 {
            // prev == cur is possible only after one unit quotient.
            let (&eq, scratch) = work.split_first().unwrap();
            // Include the first restart digit in the running parity.
            if compact && s == 1 { b.cx(suffix[0], par); }
            let ctrls = [&[ok[i], par][..], &cur[1..]].concat();
            b.begin();
            for &x in &cur[1..] {
                b.x(x);
            }
            trial_mcx_fresh(b, &ctrls, eq, scratch, dirty);
            for &x in &cur[1..] {
                b.x(x);
            }
            let pred = b.end();
            b.play(&pred, false);
            b.cx(eq, prev[0]);
            if scratch.len() >= eb + 2 {
                div_rem_nr_inv(b, prev, cur, q, Some(ok[i]), c0, h, scratch, dirty);
            } else {
                div_rem_inv(b, prev, cur, q, Some(ok[i]), c0, h, scratch, dirty);
            }
            super::frogdrop::inc_mixed(b, eq, prev, scratch, dirty);
            b.play(&pred, true);
            if compact && s == 1 { b.cx(suffix[0], par); }
            cswap_regs(b, ok[i], prev, cur);
        } else {
            advance_denominators(b, i, ok[i], prev, cur, q, c0, h, &work, dirty);
        }
        if compact {
            super::frogdrop::inc_mixed(b, ok[i], count, &work, dirty);
            if i + 1 == early || i + 1 == early + late { clear(b, s + 1, ok[i]); }
        } else {
            b.cx(ok[i], par);
        }
        if i + 1 == early {
            b.begin();
            cswap_regs(b, par, u, v);
            b.end_trial_step(&[]);
            cswap_regs(b, par, p, t);
        }
    }
    let steps = b.end_carry_pair();
    b.play(&steps, false);
    for (&src, &dst) in prev.iter().chain(cur).zip(a.iter().chain(c)) {
        b.cx(src, dst);
    }
    b.cx(active, parity);
    b.cx(par, parity);
    if compact { b.cx(suffix[0], parity); }
    b.play(&steps, true);
    b.free_n(&bank);
}

/// Common-trial entry point (unshifted top-slices `u, v` from `r*y`, `-r*q`).
pub(super) fn predict_trial_common(
    b: &mut B, u: &[QubitId], v: &[QubitId], th_prev: &[QubitId], th_cur: &[QubitId],
    step0_ok: QubitId, m_lim: usize, a_col: &[QubitId], c_col: &[QubitId],
    cp: &[QubitId], m_par_col: QubitId, c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
    payload: Option<(&[QubitId], &[QubitId], &[QubitId])>, allow_tape: bool,
) {
    if predict_trial_multithresh(b, u, v, th_prev, th_cur, step0_ok, a_col, c_col, cp,
                                 m_par_col, c0, h, pool, dirty, payload, allow_tape, true, 0, None) {
        return;
    }
    predict_trial(b, u, v, th_prev, th_cur, step0_ok, m_lim, a_col, c_col, cp,
                  m_par_col, c0, h, pool, dirty, payload, allow_tape);
}

/// On rejection the private trial digit may be nonzero. Freeze every
/// observable matrix and payload entry, then erase the trial by replay.
pub(super) fn predict_trial(
    b: &mut B, u: &[QubitId], v: &[QubitId], th_prev: &[QubitId], th_cur: &[QubitId],
    step0_ok: QubitId, m_lim: usize, a_col: &[QubitId], c_col: &[QubitId],
    cp: &[QubitId], m_par_col: QubitId, c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
    payload: Option<(&[QubitId], &[QubitId], &[QubitId])>, allow_tape: bool,
) {
    use super::lehmer_pl::{fib_e_bits, lehmer_q_cap};
    let width = a_col.len();
    if payload.is_none() && cp.len() == width && allow_tape && linear_enabled(width)
        && linear_euclid(b, u, v, step0_ok, Some((th_prev, th_cur)), 0, a_col, c_col, cp,
                         m_par_col, c0, h, pool, dirty) {
        return;
    }
    if predict_trial_multithresh(b, u, v, th_prev, th_cur, step0_ok, a_col, c_col, cp,
                                 m_par_col, c0, h, pool, dirty, payload, allow_tape, false, 0, None) {
        return;
    }
    let left = b.alloc_n(cp.len());
    let right = b.alloc_n(cp.len());
    let prev = b.alloc_n(width);
    let cur = b.alloc_n(width);
    let ok = b.alloc_n(m_lim);
    let compact = b.stage_words && super::lehmer_pl::narrow_staged()
        && (super::lehmer_pl::lehmer_outer_q_cap() >= 724 || super::lehmer_pl::left_staged())
        && payload.is_none() && cp.is_empty() && width >= 3;
    let high = b.alloc_n(if compact { 1 } else { width });
    let overflow = b.alloc();
    let (aa, bb, e_hist) = if payload.is_some() {
        (b.alloc_n(width), b.alloc_n(width), alloc_history(b, width, m_lim))
    } else {
        (vec![], vec![], vec![])
    };
    let hist = history_width_rev(width, m_lim);
    let free = lehmer_q_cap().saturating_sub(b.live as usize);
    let taped = allow_tape && cp.len() == width && m_lim > 0 &&
        (hist <= width || free >= hist + (width + 3).saturating_sub(pool.len()));
    if !b.count_only && std::env::var_os("LEHMER_PROF").is_some() {
        eprintln!("S2B trial B={width} fused={} tape={taped} history={hist} free={free}", payload.is_some());
    }
    let q_hist = if taped { alloc_history_rev(b, width, m_lim) } else { vec![] };
    let trial = b.alloc_n(if taped { 0 } else { width });
    let available = lehmer_q_cap().saturating_sub(b.live as usize);
    let extra = b.alloc_n(available.min(160).max(usize::from(pool.is_empty())));
    let base = [pool, &extra].concat();
    b.begin();
    b.cx(step0_ok, cur[0]);
    for s in 0..m_lim {
        let run = if s == 0 { step0_ok } else { ok[s - 1] };
        let eb = fib_e_bits(width, s);
        // Later acceptance flags and later digit slots are still zero.
        // In reverse they have already been cleared. Only internal
        // history is borrowed, never the outputs copied between plays.
        let mut work = base.clone();
        work.extend_from_slice(&ok[s + 1..]);
        for reg in q_hist.iter().skip(s + 1).chain(e_hist.iter().skip(s + 1)) {
            work.extend_from_slice(reg);
        }
        let divide = |b: &mut B, x: &[QubitId], y: &[QubitId], q: &[QubitId], run| {
            fresh_division(b, x, y, q, run, c0, h, &work, dirty);
        };
        let q = match (taped, s) {
            (false, _) => &trial[..eb],
            (true, 0) => &prev[..eb],
            (true, 1) => &left[..eb],
            (true, _) => &q_hist[s][..],
        };
        // Once stopped, all remaining updates are private until replay.
        // Until then, alternating the views equals swapping on acceptance.
        let (num, den, p, t) = if s % 2 == 0 {
            (u, v, th_prev, th_cur)
        } else {
            (v, u, th_cur, th_prev)
        };
        let high = &high[..eb.min(high.len())];
        let acc = [p, high].concat();
        let len_num = num.len().saturating_sub(fib_drop(s)).max(2);
        let len_den = den.len().saturating_sub(fib_drop(s + 1)).max(1);
        // After one accepted step num > den. A one-bit accepted
        // digit must be 1. Testing num >= 2*den also rejects den=0.
        // A stopped branch's private remainder and sum need no rollback.
        let unit = s >= 2 && eb == 1;
        if unit {
            if s + 1 == m_lim {
                ge_probe_pool(b, &num[1..len_num], &den[..len_den.min(len_num - 1)], overflow, Some(run), c0, &work, dirty);
            } else {
                add_unsigned(b, &num[..len_num], &den[..len_den], true, c0, h, &work, dirty);
                ge_probe_pool(b, &num[..len_num], &den[..len_den], overflow, Some(run), c0, &work, dirty);
            }
            if !compact || s + 1 < m_lim {
                add_unsigned(b, &acc, t, false, c0, h, &work, dirty);
            }
        } else {
            // Step zero already crossed the previous threshold, so
            // the Fibonacci bound here starts one slot after a restart.
            // If all ones must fail, saturation and overflow both stop
            // the trial. Later digits on that branch are private.
            let capped = compact && trial_saturation_rejects(width, s + 1, eb);
            let extended = [q, &[overflow][..usize::from(!capped)]].concat();
            if compact {
                // On a continuing path the preceding accepted digit
                // was consumed in advance_denominators. Its slots and
                // the overflow bit are zero. On a rejected path those
                // slots may be dirty, but the matrix stays frozen and
                // only inverse replay needs to restore the trial words.
                private_trial_division(b, &num[..len_num], &den[..len_num], &extended,
                                       true, c0, h, &work, dirty);
            } else {
                div_rem_fixed(b, &num[..len_num], &den[..len_num], &extended, None, c0, h, &work, dirty);
            }
            short_mac(b, &acc, t, q, false, c0, h, &work, dirty);
        }
        let mut ctrls = vec![run, overflow];
        if s == 0 && !compact {
            nz_probe_pool(b, q, c0, None, &work, dirty);
            ctrls.push(c0);
        }
        ctrls.extend_from_slice(high);
        b.x(overflow);
        for &bit in high { b.x(bit); }
        if compact && unit && s + 1 == m_lim {
            // Only the no-carry predicate of the final p+t survives.
            b.and_c(run, overflow, h);
            for &bit in p { b.x(bit); }
            ge_probe_pool_fresh(b, p, t, ok[s], Some(h), c0, &work, dirty);
            for &bit in p { b.x(bit); }
            b.and_u(run, overflow, h);
        } else if compact && !unit {
            // After the leading-digit check, p <= t implies p+q*t
            // fits in one extra bit. fit_leading_digit rejects q=0.
            b.and_c(run, overflow, h);
            b.and_c(h, high[0], work[0]);
            fit_leading_digit(b, q, t, p.len(), 0, eb, work[0], ok[s], &work[1..], dirty);
            b.and_u(h, high[0], work[0]);
            b.and_u(run, overflow, h);
        } else {
            trial_mcx_fresh(b, &ctrls, ok[s], &work, dirty);
        }
        for &bit in high { b.x(bit); }
        b.x(overflow);
        if s == 0 && !compact { nz_probe_pool(b, q, c0, None, &work, dirty); }

        // The payload divisor is still den. Its quotient can be written
        // straight into the zero accumulator on the first two steps.
        if let Some((dw, _, _)) = payload {
            let e = if s < 2 { &bb[..eb] } else { &e_hist[s] };
            if s + 1 == m_lim && eb == 1 {
                ge_probe_pool_fresh(b, &dw[..len_num], &den[..len_num], e[0], Some(ok[s]), c0, &work, dirty);
            } else {
                divide(b, &dw[..len_num], &den[..len_num], e, ok[s]);
            }
            if s >= 2 { add_unsigned(b, &bb, e, false, c0, h, &work, dirty); }
        }

        // Only an accepted q can contribute to a surviving row. Share
        // one masked digit across all multiply-accumulates in this step.
        if s > 0 && (!compact || unit) {
            let apply = |b: &mut B, digits: &[QubitId], scratch: &[QubitId]| {
                if payload.is_some() {
                    short_mac(b, &bb, &aa, digits, false, c0, h, scratch, dirty);
                }
                if !cp.is_empty() && s >= 2 {
                    short_mac(b, &left, &right, digits, false, c0, h, scratch, dirty);
                }
                if taped || unit {
                    short_mac(b, &prev, &cur, digits, false, c0, h, scratch, dirty);
                }
            };
            if unit {
                apply(b, &ok[s..=s], &work);
            } else if work.len() >= eb {
                let (digits, scratch) = work.split_at(eb);
                for (&d, &bit) in digits.iter().zip(q) { b.and_c(ok[s], bit, d); }
                apply(b, digits, scratch);
                for (&d, &bit) in digits.iter().zip(q).rev() { b.and_u(ok[s], bit, d); }
            } else {
                let (masked, rest) = work.split_first().unwrap();
                for (k, &bit) in q.iter().enumerate() {
                    b.and_c(ok[s], bit, *masked);
                    let row = |b: &mut B, dst: &[QubitId], src: &[QubitId]| {
                        cadd_fast(b, *masked, &dst[k..], src, width, c0, h, rest, dirty);
                    };
                    if payload.is_some() { row(b, &bb, &aa); }
                    if !cp.is_empty() && s >= 2 { row(b, &left, &right); }
                    if taped { row(b, &prev, &cur); }
                    b.and_u(ok[s], bit, *masked);
                }
            }
        }
        if !cp.is_empty() {
            if s == 0 {
                b.cx(ok[0], right[0]);
            } else {
                if s == 1 && !taped {
                    for (&d, &r) in q.iter().zip(&left) { b.ccx(ok[s], d, r); }
                }
                cswap_regs(b, ok[s], &left, &right);
            }
        }
        if taped || unit {
            cswap_regs(b, ok[s], &prev, &cur);
        } else {
            advance_denominators(b, s, ok[s], &prev, &cur, q, c0, h, &work, dirty);
        }
        if payload.is_some() { cswap_regs(b, ok[s], &aa, &bb); }
    }
    let steps = b.end_carry_pair();
    b.play(&steps, false);
    for j in 0..width {
        // A rejected first q can remain in prev only on the taped path.
        if taped { b.ccx(ok[0], prev[j], a_col[j]); } else { b.cx(prev[j], a_col[j]); }
        b.cx(cur[j], c_col[j]);
        if let Some((_, a, d)) = payload {
            b.cx(aa[j], a[j]);
            b.cx(bb[j], d[j]);
        }
    }
    for (&r, &dst) in right.iter().zip(cp) { b.cx(r, dst); }
    for &bit in &ok { b.cx(bit, m_par_col); }
    b.cx(step0_ok, m_par_col);
    b.play(&steps, true);
    b.free_n(&extra);
    b.free_n(&trial);
    for reg in q_hist.iter().rev() { b.free_n(reg); }
    for reg in e_hist.iter().rev() { b.free_n(reg); }
    b.free_n(&bb);
    b.free_n(&aa);
    b.free(overflow);
    b.free_n(&high);
    b.free_n(&ok);
    b.free_n(&cur);
    b.free_n(&prev);
    b.free_n(&right);
    b.free_n(&left);
}

/// Advance the two rows of the reverse Euclid matrix. Initially the rows
/// are (0,1) and (1,0). The first two digits can move directly into a
/// zero entry. From the third digit on, the first row has prev < cur,
/// so inverse division updates that row and erases the quotient together.
pub(super) fn reverse_matrix_step(
    b: &mut B, s: usize, ok: QubitId, q: &[QubitId],
    prev: &[QubitId], cur: &[QubitId], other_prev: &[QubitId], other_cur: &[QubitId],
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    match s {
        0 => cswap_regs(b, ok, &prev[..q.len()], q),
        1 => {
            short_mac(b, prev, cur, q, false, c0, h, pool, dirty);
            cswap_regs(b, ok, &other_prev[..q.len()], q);
        }
        _ => {
            short_mac(b, other_prev, other_cur, q, false, c0, h, pool, dirty);
            div_rem_nr_inv(b, prev, cur, q, Some(ok), c0, h, pool, dirty);
        }
    }
    cswap_regs(b, ok, prev, cur);
    cswap_regs(b, ok, other_prev, other_cur);
}

/// Tiny `B`-bit uncomputer of `(a_p, c_p)` from `(b_p, d_p, m_par_p)` (all `< 2^B`, active when `step0_ok == 1`).
/// Satisfies `a_p * d_p - b_p * c_p = (-1)^{m_par_p}` with `0 <= a_p <= b_p <= d_p`, `0 <= c_p <= d_p`.
/// Recover both coefficients from the penultimate Euclid row, then reverse the computation.
/// Fast multi-threshold 1-pass `cp` recovery from `(a_col, c_col, m_par_col, step0_ok)` when `need_a == false`.
/// Exploits `s1 == c_col` at Euclid termination to erase `s1` in `bw` Toffolis (`ccx(d_gt1, c_col[i], s1[i])`),
/// building `cp` directly in 1 pass outside `euclid_rec` (~1,200 T at B=10, ~1,550 T at B=12 vs 6.5k-10k T!).
fn recover_cp_from_ac_multithresh(
    b: &mut B,
    c_p: &[QubitId],
    b_p: &[QubitId],
    d_p: &[QubitId],
    m_par_p: QubitId,
    step0_ok: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) -> bool {
    let bw = d_p.len();
    if bw < 6 || !super::lehmer_pl::lehmer_local_tape_enabled() {
        return false;
    }
    let blocks = s5_multithresh_blocks(bw);
    let mut sub_specs: Vec<Vec<(usize, usize, usize, usize, usize, usize)>> = Vec::with_capacity(blocks.len());
    let mut block_prev_tops: Vec<usize> = Vec::with_capacity(blocks.len());
    let mut rem = bw;
    let mut total_steps = 0usize;
    let mut hist_q = 0usize;
    for (idx, &b_sub) in blocks.iter().enumerate() {
        let prev_top = rem;
        let w_prev = (bw - rem).min(bw);
        block_prev_tops.push(prev_top);
        rem -= b_sub;
        let thresh_hi = rem;
        let w_mat = (bw - rem).min(bw);
        let m_sub = super::lehmer_pl::m_lim_for_b(b_sub) + usize::from(idx > 0);
        let mut specs = Vec::with_capacity(m_sub);
        for s in 0..m_sub {
            let eb = if idx > 0 {
                if s == 0 { bw - rem } else { super::lehmer_pl::fib_e_bits(b_sub, s - 1) }
            } else {
                super::lehmer_pl::fib_e_bits(b_sub, s)
            }.min(bw);
            let (ul_raw, vl_raw) = if idx == 0 {
                (bw.saturating_sub(fib_drop(s)), bw.saturating_sub(fib_drop(s + 1)))
            } else if s == 0 {
                (bw, prev_top)
            } else {
                (prev_top.saturating_sub(fib_drop(s - 1)), prev_top.saturating_sub(fib_drop(s)))
            };
            let vl = vl_raw.max(thresh_hi + 1).min(bw);
            let ul = ul_raw.max(vl).min(bw);
            let w_in = if idx > 0 && s == 0 { w_prev.max(1) } else { w_mat };
            if eb > 1 { hist_q += eb; }
            specs.push((thresh_hi, eb, ul, vl, w_in, w_mat));
            total_steps += 1;
        }
        sub_specs.push(specs);
    }

    let cap = super::lehmer_pl::lehmer_q_cap();
    let n_br = blocks.len().saturating_sub(1);
    // The last restart reads only the low limb of v. Its high
    // wires can hold the second entry during companion recovery.
    let live_v = if b.stage_words && super::lehmer_pl::slim_staged() {
        *block_prev_tops.last().unwrap()
    } else { bw };
    let need = 2 * bw + live_v + 4 + total_steps + n_br + hist_q;
    if b.live as usize + need + 4usize.saturating_sub(pool.len()) > cap {
        return false;
    }

    let u = b.alloc_n(bw);
    let v = b.alloc_n(bw);
    let owned = b.alloc_n(live_v);
    let s1 = [&owned[..], &v[live_v..]].concat();
    let d_gt1 = b.alloc();
    let d_eq1 = b.alloc();
    let par = b.alloc();
    let do_flip = b.alloc();
    let ok = b.alloc_n(total_steps);
    let par_sub = b.alloc_n(n_br);
    let mut q_hist: Vec<Vec<QubitId>> = Vec::with_capacity(total_steps);
    let mut flat_meta: Vec<(usize, usize, usize)> = Vec::with_capacity(total_steps);
    for specs in &sub_specs {
        for &(_, eb, _, _, w_in, w_mat) in specs {
            if eb == 1 { q_hist.push(vec![]); } else { q_hist.push(b.alloc_n(eb)); }
            flat_meta.push((eb, w_in, w_mat));
        }
    }
    let rcp_sw_total: usize = block_prev_tops.iter().take(n_br).sum();
    let keep_rcp = bw + 8;
    let extra_n = cap.saturating_sub(b.live as usize).min((keep_rcp + rcp_sw_total).max(64).saturating_sub(pool.len()));
    let extra = b.alloc_n(extra_n);
    let mut base_work_all = pool.to_vec();
    base_work_all.extend_from_slice(&extra);
    let rcp_sw_avail = base_work_all.len().saturating_sub(keep_rcp).min(rcp_sw_total);
    let (base_work_raw, rcp_sw_saved) = base_work_all.split_at(base_work_all.len() - rcp_sw_avail);
    let mut rcp_sw_iter = rcp_sw_saved.iter();
    let rcp_unrest = {
        let lb = sub_specs.last().unwrap();
        if total_steps >= 2 && lb.len() >= 2 && base_work_raw.len() >= 6 {
            let (th_p, eb_p, ul_p, vl_p, _, _) = lb[lb.len() - 2];
            let (th_l, eb_l, _, vl_l, _, _) = lb[lb.len() - 1];
            eb_p >= 2 && eb_l == 1 && th_l == 0 && th_p == 0 && vl_l == 1 && vl_p <= ul_p && vl_p >= 1
        } else {
            false
        }
    };
    let (rcp_unrest_sl, base_work) = if rcp_unrest { base_work_raw.split_at(2) } else { (&base_work_raw[..0], base_work_raw) };

    b.begin();
    nz_probe_pool_fresh(b, &d_p[1..], d_gt1, Some(step0_ok), base_work, dirty);
    b.x(d_gt1);
    b.and_c(step0_ok, d_gt1, d_eq1);
    b.x(d_gt1);
    // When d_gt1 == 0, d_p <= 1 and b_p <= d_p => bits 1..bw of both d_p and b_p are already |0>!
    b.and_c(d_gt1, d_p[0], u[0]);
    b.and_c(d_gt1, b_p[0], v[0]);
    for i in 1..bw {
        b.cx(d_p[i], u[i]);
        b.cx(b_p[i], v[i]);
    }
    let mut g_idx = 0usize;
    for (b_idx, specs) in sub_specs.iter().enumerate() {
        let is_last_block = b_idx + 1 == sub_specs.len();
        for (s_loc, &(thresh_hi, eb, ul, vl, _, _)) in specs.iter().enumerate() {
            let mut step_work = base_work.to_vec();
            for reg in q_hist.iter().skip(g_idx + 1) { step_work.extend_from_slice(reg); }
            step_work.extend_from_slice(&ok[g_idx + 1..]);
            step_work.extend_from_slice(&par_sub[b_idx + usize::from(!is_last_block)..]);
            step_work.push(do_flip);
            let (num, den) = if s_loc % 2 == 0 { (&u[..], &v[..]) } else { (&v[..], &u[..]) };
            let run = if s_loc == 0 { None } else { Some(ok[g_idx - 1]) };
            if rcp_unrest && g_idx + 1 == total_steps {
                let g0 = rcp_unrest_sl[1];
                let r_prev = ok[g_idx - 1];
                let q0_prev = q_hist[g_idx - 1][0];
                b.x(q0_prev);
                b.and_c(r_prev, q0_prev, g0);
                b.x(q0_prev);
                b.ccx(g0, num[0], ok[g_idx]);
                b.ccx(r_prev, den[0], ok[g_idx]);
            } else {
                nz_probe_pool_fresh(b, &den[thresh_hi..vl], ok[g_idx], run, &step_work, dirty);
                if eb == 1 {
                    if g_idx + 1 < total_steps {
                        if is_last_block {
                            add_unsigned(b, &num[..ul], &den[..vl], true, c0, h, &step_work, dirty);
                        } else {
                            csub_fast(b, ok[g_idx], &num[..ul], &den[..vl], ul, c0, h, &step_work, dirty);
                        }
                    }
                } else if rcp_unrest && g_idx + 2 == total_steps {
                    let ok_u = fresh_division_unrestored(
                        b, &num[..ul], &den[..vl], &q_hist[g_idx], ok[g_idx], rcp_unrest_sl[0], c0, h, &step_work, dirty,
                    );
                    assert!(ok_u);
                } else {
                    let divide = if super::lehmer_pl::staged_v4() { fresh_division_fit } else { fresh_division };
                    divide(b, &num[..ul], &den[..vl], &q_hist[g_idx], ok[g_idx], c0, h, &step_work, dirty);
                }
            }
            if !is_last_block { b.cx(ok[g_idx], par_sub[b_idx]); }
            b.cx(ok[g_idx], par);
            g_idx += 1;
        }
        if !is_last_block {
            let sw_len = block_prev_tops[b_idx];
            cswap_saved(b, par_sub[b_idx], &u[..sw_len], &v[..sw_len], &mut rcp_sw_iter);
        }
    }
    // The Euclidean operands here are already private copies. The
    // matrix only reads their history, so the whole tape can be
    // measured at the end of the forward cofactor computation.
    let staged = b.stage_words && super::lehmer_pl::staged_v4();
    let euclid_rec = if staged {
        let mut outputs = [&u[..], &v, &[d_gt1, d_eq1, par], &ok, &par_sub,
                           rcp_sw_saved, rcp_unrest_sl].concat();
        for digit in &q_hist { outputs.extend_from_slice(digit); }
        b.end_fresh_word(&outputs)
    } else { b.end_carry_pair() };
    b.play(&euclid_rec, false);
    if staged {
        // The initial (0,d_gt1) absorbs the first quotient with CNOTs.
        b.cx(d_gt1, s1[0]);
        b.cx(ok[0], c_p[0]);
        b.cx(ok[0], s1[0]);
        for (&q, &dst) in q_hist[0].iter().zip(&s1) { b.cx(q, dst); }
        matrix_from_tape(b, c_p, &s1, 1, &flat_meta, &ok, &q_hist, c0, h, base_work, dirty);
    } else {
        // 1-pass direct build of (c_p, s1) -> (s0, c_col), then erase s1 in bw Toffolis!
        b.cx(d_gt1, s1[0]);
        for gi in 0..total_steps {
            let (eb, w_in, w_mat) = flat_meta[gi];
            let q_s: &[QubitId] = if eb == 1 { &ok[gi..gi + 1] } else { &q_hist[gi][..] };
            if gi == 0 {
                b.cx(ok[0], c_p[0]);
                b.cx(ok[0], s1[0]);
                for k in 0..q_s.len().min(s1.len()) { b.cx(q_s[k], s1[k]); }
            } else {
                short_mac(b, &c_p[..w_mat], &s1[..w_in], q_s, false, c0, h, base_work, dirty);
                cswap_regs(b, ok[gi], &c_p[..w_mat], &s1[..w_mat]);
            }
        }
    }
    // At termination (u = 1, v = 0), s1 == d_p when d_gt1 == 1 and 0 when d_gt1 == 0!
    // Since d_p[1..] == 0 when d_gt1 == 0, bits 1..bw erase with pure CNOTs (0 T)!
    b.ccx(d_gt1, d_p[0], s1[0]);
    for i in 1..bw {
        b.cx(d_p[i], s1[i]);
    }
    // Adjust sign when (par ^ m_par_p) == 1 & d_gt1 == 1: c_p <- d_p - c_p.
    // Reuse s1[0] as g_tmp (s1 is now completely |0>!).
    let g_tmp = s1[0];
    let flip_work = [base_work, &s1[1..]].concat();
    b.cx(par, g_tmp);
    b.cx(m_par_p, g_tmp);
    b.and_c(d_gt1, g_tmp, do_flip);
    for &bit in c_p { b.cx(do_flip, bit); }
    b.x(c0);
    cadd_fast(b, do_flip, c_p, d_p, bw, c0, h, &flip_work, dirty);
    b.x(c0);
    b.and_u(d_gt1, g_tmp, do_flip);
    b.cx(m_par_p, g_tmp);
    b.cx(par, g_tmp);
    b.ccx(d_eq1, b_p[0], c_p[0]);

    b.play(&euclid_rec, true);

    b.free_n(&extra);
    for qh in q_hist.iter().rev() { b.free_n(qh); }
    b.free_n(&par_sub);
    b.free_n(&ok);
    b.free(do_flip);
    b.free(par);
    b.free(d_eq1);
    b.free(d_gt1);
    b.free_n(&owned);
    b.free_n(&v);
    b.free_n(&u);
    true
}

pub fn uncompute_ac_from_bd(
    b: &mut B,
    a_p: &[QubitId],
    c_p: &[QubitId],
    b_p: &[QubitId],
    d_p: &[QubitId],
    m_par_p: QubitId,
    step0_ok: QubitId,
    m_lim: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let bw = b_p.len();
    let need_a = !a_p.is_empty();
    if !need_a && recover_cp_from_ac_multithresh(b, c_p, b_p, d_p, m_par_p, step0_ok, c0, h, pool, dirty) {
        return;
    }
    let u = b.alloc_n(bw);
    let v = b.alloc_n(bw);
    let s0 = b.alloc_n(bw);
    let s1 = b.alloc_n(bw);
    let ok = b.alloc_n(m_lim);
    let par = b.alloc();
    let d_gt1 = b.alloc();
    let d_eq1 = b.alloc();
    let g_tmp = b.alloc();
    let do_flip = b.alloc();
    let digits = ReverseDigits::new(b, bw, m_lim, bw + 6 + if need_a { 2 * bw } else { 0 });
    let skip_t = !need_a && digits.scratch.is_empty();
    let eb1 = if m_lim > 1 { super::lehmer_pl::fib_e_bits(bw, 1).min(bw) } else { 0 };
    let t0 = b.alloc_n(if skip_t { eb1 } else { bw });
    let t1 = b.alloc_n(if skip_t { 0 } else { bw });
    let mut work = pool.to_vec();
    let nr_pad = b.alloc_n(if digits.scratch.is_empty() { 4 } else { bw + 2 });
    work.extend_from_slice(&nr_pad);

    b.begin();
    // d_gt1 = step0_ok & [d_p > 1] = step0_ok & [d_p[1..] != 0]
    nz_probe_pool_fresh(b, &d_p[1..], d_gt1, Some(step0_ok), &work, dirty);
    // d_eq1 = step0_ok & !d_gt1
    b.x(d_gt1);
    b.and_c(step0_ok, d_gt1, d_eq1);
    b.x(d_gt1);

    // Initialize Euclid on (u = d_p, v = b_p), (s0, s1) = (0, 1), (t0, t1) = (1, 0) when d_gt1 == 1
    // When d_gt1 == 0, d_p <= 1 and b_p <= d_p => bits 1..bw of both d_p and b_p are already |0>!
    b.ccx(d_gt1, d_p[0], u[0]);
    b.ccx(d_gt1, b_p[0], v[0]);
    for i in 1..bw {
        b.cx(d_p[i], u[i]);
        b.cx(b_p[i], v[i]);
    }
    b.cx(d_gt1, s1[0]);
    if !skip_t {
        b.cx(d_gt1, t0[0]);
    }

    for s in 0..m_lim {
        let eb = super::lehmer_pl::fib_e_bits(bw, s).min(bw);
        let ul = bw.saturating_sub(fib_drop(s)).max(1);
        let vl = bw.saturating_sub(fib_drop(s + 1)).max(1).min(ul);
        let mut step_work = work.clone();
        step_work.extend_from_slice(&ok[s + 1..]);
        digits.lend_future(s, &mut step_work);
        if skip_t && s == 0 {
            step_work.extend_from_slice(&t0);
        }
        // ok[s] = d_gt1 & [v != 0] (note: when d_gt1 == 0, v == 0 already so [v != 0] == 0!)
        nz_probe_pool_fresh(b, &v[..vl], ok[s], None, &step_work, dirty);
        let q_s = if s >= 2 && eb == 1 {
            &ok[s..s + 1]
        } else if digits.scratch.is_empty() {
            if s == 0 {
                &s0[..eb]
            } else if s == 1 {
                // After step 0, t0[0] == d_gt1 ^ ok[0]. Since ok[0] == d_gt1 (b_p > 0 when d_gt1), t0[0] == 0!
                &t0[..eb]
            } else {
                &digits.hist[s]
            }
        } else {
            &digits.scratch[..eb]
        };
        if s >= 2 && eb == 1 {
            if q_s[0] != ok[s] { b.cx(ok[s], q_s[0]); }
            if s + 1 < m_lim {
                // When ok[s] == 0, v == 0 already, so ungated subtract is an exact NO-OP!
                add_unsigned(b, &u[..ul], &v[..vl], true, c0, h, &step_work, dirty);
            }
        } else {
            fresh_division(b, &u[..ul], &v[..vl], q_s, ok[s], c0, h, &step_work, dirty);
        }
        cswap_regs(b, ok[s], &u[..ul], &v[..ul]);
        if !digits.scratch.is_empty() && !(s >= 2 && eb == 1) {
            reverse_matrix_step(b, s, ok[s], q_s, &s0, &s1, &t0, &t1, c0, h, &step_work, dirty);
        } else {
            if s >= 1 { short_mac(b, &s0, &s1, q_s, false, c0, h, &step_work, dirty); }
            if !skip_t && s >= 2 { short_mac(b, &t0, &t1, q_s, false, c0, h, &step_work, dirty); }
            cswap_regs(b, ok[s], &s0, &s1);
            if !skip_t {
                cswap_regs(b, ok[s], &t0, &t1);
            }
        }
        b.cx(ok[s], par);
    }

    // Euclid leaves t0*d_p - s0*b_p = (-1)^par for coprime inputs.
    // The other determinant sign uses (b_p-t0, d_p-s0). This recovers
    // both coefficients without forming b_p*c_res or dividing it by d_p.
    b.cx(par, g_tmp);
    b.cx(m_par_p, g_tmp);
    b.and_c(d_gt1, g_tmp, do_flip);
    if !skip_t {
        for &bit in &t0 { b.cx(do_flip, bit); }
        b.x(c0);
        cadd_fast(b, do_flip, &t0, b_p, bw, c0, h, &work, dirty);
        b.x(c0);
    }
    for &bit in &s0 { b.cx(do_flip, bit); }
    b.x(c0);
    cadd_fast(b, do_flip, &s0, d_p, bw, c0, h, &work, dirty);
    b.x(c0);

    // For d=1 the only pairs are (b,d)=(0,1) and (1,1).
    if !skip_t {
        b.x(b_p[0]);
        b.ccx(d_eq1, b_p[0], t0[0]);
        b.x(b_p[0]);
    }
    b.ccx(d_eq1, b_p[0], s0[0]);

    let rec = b.end_carry_pair();
    b.play(&rec, false);

    // A tight column may request only the second coefficient.
    if need_a {
        for (&t, &dst) in t0.iter().zip(a_p) { b.cx(t, dst); }
    }
    for (&s, &dst) in s0.iter().zip(c_p) { b.cx(s, dst); }
    b.play(&rec, true);
    b.free_n(&nr_pad);
    b.free_n(&t1);
    b.free_n(&t0);
    digits.free(b);
    b.free(do_flip);
    b.free(g_tmp);
    b.free(d_eq1);
    b.free(d_gt1);
    b.free(par);
    b.free_n(&ok);
    b.free_n(&s1);
    b.free_n(&s0);
    b.free_n(&v);
    b.free_n(&u);
}

/// Accumulate a short unsigned factor times x, modulo the target width.
/// For m bits, A = 2^(m-1) - !A[0] + sum((2*A[j+1]-1)*2^j).
/// One controlled correction replaces all but one of the controlled rows.
/// Three-digit products can amortize the signed correction even with
/// a short bank when measured blocks cover the low carry ladder.
pub(super) fn short_mac(
    b: &mut B, target: &[QubitId], x: &[QubitId], factor: &[QubitId], sub: bool,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    // At a threshold bridge the quotient can be wider than the
    // preceding row. With full carries, transpose a gap of at least
    // three bits to save more signed rows than the longer correction.
    let (x, factor) = if super::lehmer_pl::staged_v4()
        && factor.len().min(target.len()) >= x.len() + 3 && pool.len() >= target.len() {
        (factor, x)
    } else {
        (x, factor)
    };
    let m = factor.len().min(target.len());
    if m == 0 || x.is_empty() { return; }
    if sub { b.begin(); }
    let bank = pool.len() + 1;
    if m < 3 || (m == 3 && bank * (bank + 1) / 2 < x.len()) {
        for (j, &digit) in factor[..m].iter().enumerate() {
            cadd_fast(b, digit, &target[j..], x, target.len(), c0, h, pool, dirty);
        }
    } else {
        b.x(factor[0]);
        csub_fast(b, factor[0], target, x, target.len(), c0, h, pool, dirty);
        b.x(factor[0]);
        for (j, &digit) in factor[1..m].iter().enumerate() {
            let n = x.len().min(target.len() - j);
            let (body, tail) = target[j..].split_at(n);
            let (anc, andc) = pool.split_at(tail.len().saturating_sub(1).min(pool.len()));
            b.x(digit);
            b.cx(digit, c0);
            add_signed_tail(b, digit, c0, body, &x[..n], tail, h, anc, dirty, andc);
            b.cx(digit, c0);
            b.x(digit);
        }
        add_unsigned(b, &target[m-1..], x, false, c0, h, pool, dirty);
    }
    if sub {
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Divide a B+n bit multiple by the nonzero B-bit c, leaving its n-bit
/// quotient at the low end and B clean high wires. In reverse this is
/// a full product, even for an even multiplier. A disabled column has
/// c=0 and substitutes one without gating any row.
///
/// At digit i the signed remainder R from the previous digit is in
/// [-c,c). Its sign is !q[i+1], so 2R+bit +/- c is again in [-c,c).
/// Modulo 2^(B+1) the dropped sign of R contributes nothing. The new
/// sign replaces the consumed high wire, leaving all n digits in place
/// above the B-bit residual. Exact divisibility leaves just 0 or -c.
fn divide_exact_in_place(
    b: &mut B, word: &[QubitId], c: &[QubitId], act: Option<QubitId>,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let w = c.len();
    debug_assert!(w > 0 && word.len() > w);
    let n = word.len() - w;
    if let Some(en) = act { b.x(c[0]); b.cx(en, c[0]); }
    for i in (0..n).rev() {
        let row = &word[i..=i+w];
        let flip = |b: &mut B| {
            for &q in row {
                if i + 1 == n { b.x(q); } else { b.cx(word[i+w+1], q); }
            }
        };
        flip(b);
        add_tail_core(b, AddAction::Sum, c0, &row[..w], c, &row[w..], h, &[], dirty, pool);
        flip(b);
        b.x(row[w]);
    }
    if super::lehmer_pl::slim_staged() {
        // Exact division leaves 0 or -c. Adding c gives a copy of
        // the divisor masked by the last digit, suitable for AND†.
        add_unsigned(b, &word[..w], c, false, c0, h, pool, dirty);
        for (&x, &d) in word.iter().zip(c) { b.and_u(word[w], d, x); }
    } else {
        b.x(word[w]);
        cadd_fast(b, word[w], &word[..w], c, w, c0, h, pool, dirty);
        b.x(word[w]);
    }
    for i in 0..n { b.swap(word[i], word[i+w]); }
    if let Some(en) = act { b.cx(en, c[0]); b.x(c[0]); }
}

// Only the staged word traversal and the wide PL columns have the
// matrix and clean padding contracts used by the exact kernels.
fn use_exact_transport(b: &B, payload: bool) -> bool {
    if payload {
        super::lehmer_pl::lehmer_q_cap() >= 850
    } else {
        b.stage_words && super::lehmer_pl::staged_v4()
    }
}

/// One normalization for both columns of the update. Before the map,
/// scale q and d. Afterwards divide the two exact numerators in y and d.
/// On a disabled step c is zero, the shift is zero and the implicit low
/// bit of the odd multiplier makes it one. No per-row enable is needed.
pub(super) fn scale_cofactors(
    b: &mut B, x: &[QubitId], c: &[QubitId], act: QubitId, divide: bool,
    ez: &[QubitId], tmp: QubitId, g: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
    payload: Option<(&[QubitId], &[QubitId], &[QubitId])>,
) {
    // In a staged column q' = c*q + cp*y < 2^ti with nonnegative
    // summands, and the exact numerator is c*y' with y' < 2^ti.
    // Thus the extra product wires are clean again after multiplication
    // and the numerator already includes the B wires needed for division.
    let w = c.len();
    if use_exact_transport(b, payload.is_some()) && w >= 3
        && x.len() >= w + usize::from(divide) && pool.len() >= 2 * w
    {
        if divide {
            divide_exact_in_place(b, x, c, Some(act), c0, h, pool, dirty);
        } else {
            let (pad, bank) = pool.split_at(w);
            b.begin();
            divide_exact_in_place(b, &[x, pad].concat(), c, Some(act), c0, h, bank, dirty);
            let rec = b.end();
            b.play(&rec, true);
        }
        if let Some((d, _, d_dirty)) = payload {
            // d_ext already includes B high zeros before multiplication.
            // At the second call its contents equal c*d' exactly.
            b.begin();
            divide_exact_in_place(b, d, c, Some(act), c0, h, pool, d_dirty);
            let rec = b.end();
            b.play(&rec, !divide);
        }
        return;
    }
    let limit = c.len() - 1;
    let bits = count_bits(ez, limit);
    let work = [pool, &ez[bits.len()..], &[tmp]].concat();
    b.begin();
    v2_probe_pool(b, c, bits, limit, Some(act), tmp, pool, dirty);
    let probe = b.end();
    b.play(&probe, false);
    let rot_c_need = rot_pairs(c.len(), bits.len());
    let save_c = if rot_c_need > 0 && work.len() >= rot_c_need + c.len() * 12 + 32 {
        rot_c_need
    } else {
        0
    };
    let (scale_work, saved_c) = work.split_at(work.len() - save_c);
    let rot_c_opt = if !saved_c.is_empty() {
        b.begin();
        rotate_reflections(b, c, bits, true, 0, &mut saved_c.iter());
        let rec = b.end();
        b.play(&rec, false);
        Some(rec)
    } else {
        barrel_rot(b, c, bits, true);
        None
    };
    let scale = |b: &mut B, word: &[QubitId], scratch: &[QubitId], borrowed: &[QubitId]| {
        if divide {
            div_odd_small_exact(b, word, c, None, g, c0, h, scratch, borrowed);
            barrel_rot(b, word, bits, true);
        } else {
            barrel_rot(b, word, bits, false);
            mul_odd_small_exact(b, word, c, None, g, c0, h, scratch, borrowed);
        }
    };
    scale(b, x, scale_work, dirty);
    if let Some((d, y_pad, d_dirty)) = payload {
        // Before the map y has not grown yet. After dividing y its
        // high padding has returned to zero, including on inactive inputs.
        scale(b, d, &[scale_work, y_pad].concat(), d_dirty);
    }
    if let Some(rot_c) = rot_c_opt {
        b.play(&rot_c, true);
    } else {
        barrel_rot(b, c, bits, false);
    }
    b.play(&probe, true);
}

/// Once q' = cp*y + c*q and the map has consumed y, the determinant
/// gives c*y' = a*q' + (-1)^(m+1)*y. The padded accumulator is wide
/// enough for the exact numerator. Disabled columns have a=0, m=0.
/// `y_live_bits` is an upper bound on the active width of `y` on entry (all higher bits of `y` are |0> on all shots).
pub(super) fn cofactor_numerator_bounded(
    b: &mut B, y: &[QubitId], y_live_bits: usize, q: &[QubitId], a: &[QubitId], parity: QubitId,
    act: QubitId, c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let yl = y.len();
    let live = y_live_bits.min(yl);
    let m = a.len().min(yl);
    let neg_w = (live + 1).min(yl);
    b.cx(act, parity);
    let mut neg_pool = pool.to_vec();
    neg_pool.extend_from_slice(&y[neg_w..]);
    neg_with_pool(b, &y[..neg_w], parity, &neg_pool, dirty);
    b.cx(act, parity);
    // Progressive sign-extended short_mac when y[q.len()+2..] starts as pure sign extension.
    // Note: y_signed in (-2^live, 2^live) and subtracting q < 2^ql gives y_1 in (-2^(ql+1), 2^ql),
    // which requires ql+2 signed bits; after step j, y in (-(2^(j+1)+1)*2^ql, 2^(j+1)*2^ql), which
    // always fits in j+ql+3 signed bits (2^(j+1)+1 <= 2^(j+2) for all j >= 0).
    let ql = q.len();
    let bank = pool.len() + 1;
    if m >= 3 && !(m == 3 && bank * (bank + 1) / 2 < ql) && live <= ql && ql + 2 < yl {
        let mut active = (ql + 2).min(yl);
        if active > neg_w {
            for &bit in &y[neg_w..active] { b.cx(y[neg_w - 1], bit); }
        }
        let mut work_c = pool.to_vec();
        work_c.extend_from_slice(&y[active..]);
        b.x(a[0]);
        csub_fast(b, a[0], &y[..active], q, active, c0, h, &work_c, dirty);
        b.x(a[0]);
        for (j, &digit) in a[1..m].iter().enumerate() {
            let n = ql.min(yl - j);
            let end = j + n;
            let next = (end + 3).min(yl);
            if next > active {
                for &bit in &y[active..next] { b.cx(y[active - 1], bit); }
                active = next;
            }
            let (body, tail) = y[j..active].split_at(n);
            let mut row_work = pool.to_vec();
            row_work.extend_from_slice(&y[active..]);
            let (anc, andc) = row_work.split_at(tail.len().saturating_sub(1).min(row_work.len()));
            b.x(digit);
            b.cx(digit, c0);
            add_signed_tail(b, digit, c0, body, &q[..n], tail, h, anc, dirty, andc);
            b.cx(digit, c0);
            b.x(digit);
        }
        if active < yl {
            for &bit in &y[active..] { b.cx(y[active - 1], bit); }
        }
        add_unsigned(b, &y[m - 1..], q, false, c0, h, pool, dirty);
        return;
    }
    if neg_w < yl {
        for &bit in &y[neg_w..] { b.cx(y[neg_w - 1], bit); }
    }
    short_mac(b, y, q, a, false, c0, h, pool, dirty);
}

pub(super) fn cofactor_numerator(
    b: &mut B, y: &[QubitId], q: &[QubitId], a: &[QubitId], parity: QubitId,
    act: QubitId, c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    cofactor_numerator_bounded(b, y, y.len(), q, a, parity, act, c0, h, pool, dirty);
}

/// Align both factors before cutting the normalized trial products.
/// V used to shift after rounding a longer product. This changes its
/// low rounding, but preserves the scale and the full w+2 signed rows.
/// Only the w high bits enter the trial, freeing both guard wires.
fn narrow_products(
    b: &mut B,
    r: &[QubitId],
    t: &[QubitId],
    q: &[QubitId],
    n: usize,
    lt: usize,
    ok: QubitId,
    u: &[QubitId],
    v: &[QubitId],
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    // Charge the planner for both five-bit probes, one temporary and
    // the two low guard bits even on candidates that exceed the cap.
    // After the probes, tmp is clear and can hold a third guard.
    // At the minimum normalized width, round both products before
    // dropping those guards. V is complemented, hence its bias is
    // minus half a unit, whereas U receives plus half a unit.
    let round = v.len() == 26;
    let g = if round { 3 } else { 2 };
    let bank = b.alloc_n(super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize).max(13));
    let (sr, rest) = bank.split_at(5);
    let (st, rest) = rest.split_at(5);
    let (&tmp, work) = rest.split_first().unwrap();
    let width = v.len() + g;
    let lr = 26.min(r.len() - 1);
    let rev = |x: &[QubitId]| x.iter().copied().rev().collect::<Vec<_>>();
    b.begin();
    v2_probe_pool(b, &rev(r), sr, lr, Some(ok), tmp, work, dirty);
    v2_probe_pool(b, &rev(t), st, lt, Some(ok), tmp, work, dirty);
    barrel_high(b, r, sr, r.len().saturating_sub(width + lt + q.len() - n));
    let norm = b.end();
    b.play(&norm, false);
    // Keep the binary point n bits into q. A left shift of at most
    // lt consumes only the appended zeroes, even if q is full width.
    // U is still empty and supplies that extension and both guards.
    let (zero, spare) = u.split_at(lt);
    let word = [&q[n.saturating_sub(width + lt)..], zero].concat();
    b.begin();
    barrel_high(b, &word, st, lt.min(n.saturating_sub(width)));
    let align = b.end();
    b.play(&align, false);
    let (guard, spare) = spare.split_at(g);
    let dst = [guard, v].concat();
    let pads = [work, spare, &[tmp]].concat();
    let shift = r.len() + n - n.saturating_sub(width + lt) - width;
    top_prod_acc_signed(b, &dst, &word, r, shift, false, c0, h, &pads, dirty);
    for &bit in v {
        b.x(bit);
    }
    if round {
        b.x(guard[g-1]);
        super::frogdrop::inc_mixed(b, guard[g-1], v, &pads, dirty);
        b.x(guard[g-1]);
    }
    // The low g bits of the same signed rows are independent of
    // higher carries. Undo just those bits to hand the bank back.
    b.begin();
    top_prod_acc_signed(b, guard, &word, r, shift, false, c0, h, &pads, dirty);
    let low = b.end();
    b.play(&low, true);
    b.play(&align, true);
    b.begin();
    barrel_high(b, t, st, t.len().saturating_sub(width));
    let shift_t = b.end();
    b.play(&shift_t, false);
    let space = [work, &[tmp]].concat();
    let (guard, pad) = space.split_at(g);
    let shift = r.len() + t.len() - width;
    top_prod_acc_signed(b, &[guard, u].concat(), r, t, shift, false, c0, h, pad, dirty);
    if round { super::frogdrop::inc_mixed(b, guard[g-1], u, pad, dirty); }
    b.begin();
    top_prod_acc_signed(b, guard, r, t, shift, false, c0, h, pad, dirty);
    let low = b.end();
    b.play(&low, true);

    b.play(&shift_t, true);
    b.play(&norm, true);
    b.free_n(&bank);
}

/// S1.1 leaves t_j in y and the complementary coefficient in cp.
pub fn substep11_predict_for_map(
    b: &mut B,
    r_reg: &[QubitId],   // len a_len = 256 - tprev
    y_reg: &[QubitId],   // len ti
    q_reg: &[QubitId],   // len ti
    tprev: usize,
    ti: usize,
    b_step: usize,
    w: usize,
    m_lim: usize,
    step0_ok: QubitId,
    a_col: &[QubitId],   // len b_step, |0> -> a_col
    c_col: &[QubitId],   // len b_step, |0> -> c_col
    cp: &[QubitId],
    m_par_col: QubitId,  // |0> -> m_par_col
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    // At 18 bits above the squared continuant bound the independent
    // product roundings can disagree on the last unit digit (Shot 5552).
    let w = if super::lehmer_pl::left_staged() { w.max(2 * b_step + 19) } else { w };
    let w = if super::lehmer_pl::slim_staged() && b_step == 3 { w.max(26) } else { w };
    let a_len = r_reg.len();
    let b_len = tprev.max(1);
    let guard = 2usize;
    let lzt_hi = if super::lehmer_pl::lehmer_q_cap() >= 728 { 21usize } else { 19usize };
    let lzt_max = (if tprev < 64 { 22usize } else if tprev < 92 { 20usize } else { lzt_hi }).min(b_len.saturating_sub(1));
    let sr = a_len.min(w + 28);
    let st = b_len.min(w + 26);
    let r_top = &r_reg[a_len - sr..];
    let tj_top = &y_reg[b_len - st..b_len];

    // Carry a second row when it fits. At the tightest columns (or when deferring cp
    // unlocks predict_trial_multithresh!), recover cp once U and V have been released.
    let cap = super::lehmer_pl::lehmer_q_cap();
    let reserve = 2 * w + guard + 6 * b_step + m_lim + 1 + usize::from(pool.is_empty());
    let avail_total = cap.saturating_sub(b.live as usize) + pool.len();
    let mt_in = 2 * w + guard + multithresh_min_need(b_step) + 4;
    let mt_no = 2 * w + guard + multithresh_min_need_nocp(b_step) + 4;
    let defer_for_mt = b_step >= 6
        && super::lehmer_pl::lehmer_local_tape_enabled()
        && avail_total < mt_in
        && avail_total >= mt_no;
    // cp is still zero on the deferred path. Return its wires to
    // the trial and allocate them again for determinant recovery.
    let slim = super::lehmer_pl::staged_v4() && ((710..=850).contains(&cap) || super::lehmer_pl::deep_staged())
        && (b_step >= 6 || (super::lehmer_pl::narrow_staged() && b_step >= 3)) && pool.is_empty();
    let inline = !slim && !defer_for_mt && (b.live as usize + reserve <= cap);
    let transpose;
    if slim { b.free_n(cp); }
    let avail_total = avail_total + if slim { cp.len() } else { 0 };
    {
        // A retained V can displace optional quotient history. Leave
        // enough space for the reusable digit and the divider control,
        // and enough for both normalization counters during preparation.
        let need = lzt_max + guard;
        let loan = need.min(pool.len().saturating_sub(b_step + 3));
        let headroom = cap.saturating_sub(b.live as usize);
        let mt_floor = if b_step >= 6 && super::lehmer_pl::lehmer_local_tape_enabled() {
            if inline { mt_in } else { mt_no }
        } else {
            0
        };
        let keep_hurts_mt = mt_floor > 0 && avail_total >= mt_floor && avail_total < mt_floor + need;
        let keep = !keep_hurts_mt && (reserve.max(2 * w + guard + 11) + need - loan <= headroom);
        let (borrowed, work) = pool.split_at(if keep { loan } else { 0 });
        let held = b.alloc_n(if keep { need - loan } else { 0 });
        let low_v = [borrowed, &held].concat();
        let v_reg = b.alloc_n(w);
        let direct = slim && b.stage_words && !keep && tprev >= 64
            && super::lehmer_pl::slim_staged();
        let guard = if direct { 0 } else { guard };
        let u_ext = b.alloc_n(w + guard);
        let prepare = |b: &mut B, inverse: bool| {
            if direct {
                return narrow_products(b, r_top, tj_top, q_reg, b_len, lzt_max, step0_ok,
                                       &u_ext, &v_reg, c0, h, dirty);
            }
            prepare_prediction_inputs(b, r_top, tj_top, q_reg, b_len, lzt_max, step0_ok,
                                      &u_ext, &v_reg, &low_v, None, inverse, c0, h, work, dirty);
        };
        let private = slim && b.stage_words;
        // The threshold pair has not yet advanced. Its upper predecessor
        // bits are still clear, both here and after undoing the trial.
        let loan = if private && super::lehmer_pl::slim_staged() {
            &y_reg[b_len..]
        } else { &[] };
        // Only the opening may also borrow the zero matrix. When
        // closing, a/c/parity carry the trial result. Record the
        // same products with a smaller scratch bank for that side.
        // Splitting V changes neither its rows nor its binary point.
        let opening = if !loan.is_empty() {
            let idle = [loan, a_col, c_col, &[m_par_col]].concat();
            b.free_n(&idle);
            b.begin();
            prepare(b, false);
            assert_eq!(b.alloc_n(idle.len()), idle);
            Some(b.end_fresh_word(&[&u_ext[..], &v_reg, &low_v].concat()))
        } else { None };
        if !loan.is_empty() { b.free_n(loan); }
        if private { b.begin(); }
        prepare(b, false);
        if !loan.is_empty() { assert_eq!(b.alloc_n(loan.len()), loan); }
        let product = if private {
            let rec = b.end_fresh_word(&[&u_ext[..], &v_reg, &low_v].concat());
            b.play(opening.as_ref().unwrap_or(&rec), false);
            rec
        } else { vec![] };
        let ck_sh = ti.saturating_sub((24 + b_step).max(28));
        let mut retired = false;
        transpose = private && try_packed_trial(b, &u_ext[guard..], &v_reg, &y_reg[ck_sh..ti],
            &q_reg[ck_sh..ti], step0_ok, a_col, c_col, m_par_col, c0, h, dirty, true);
        if transpose {
            retired = true;
        } else if !private || !predict_trial_multithresh(b, &u_ext[guard..], &v_reg, &y_reg[ck_sh..ti],
            &q_reg[ck_sh..ti], step0_ok, a_col, c_col, &[], m_par_col, c0, h, work, dirty,
            None, true, false, 0, Some(&mut retired)) {
            predict_denominators(b, &u_ext[guard..], &v_reg, &y_reg[ck_sh..ti], &q_reg[ck_sh..ti],
                                 step0_ok, m_lim, a_col, c_col, if inline { cp } else { &[] },
                                 m_par_col, c0, h, work, dirty);
        }
        if retired { b.close_after_trial(&product, &[&u_ext[..guard], &low_v].concat()); }
        else if private { b.play(&product, true); }
        else { prepare(b, true); }
        b.free_n(&u_ext);
        b.free_n(&v_reg);
        b.free_n(&held);
    }
    if slim { assert_eq!(b.alloc_n(cp.len()), cp); }
    if !inline {
        b.cx(step0_ok, m_par_col);
        // The previous denominator extension is clear again after trial reversal.
        let loan = if slim && b.stage_words && super::lehmer_pl::slim_staged() && tprev > 0 { &y_reg[tprev..] } else { &[] };
        b.free_n(loan);
        uncompute_ac_from_bd(b, &[], cp, a_col, c_col, m_par_col, step0_ok, m_lim,
                             c0, h, pool, dirty);
        let mut expected = loan.to_vec();
        expected.sort_by_key(|q| q.0);
        assert_eq!(b.alloc_n(loan.len()), expected);
        b.cx(step0_ok, m_par_col);
    }
    if transpose {
        for (&x, &y) in a_col.iter().zip(cp) { b.swap(x, y); }
    }
}

/// Reverse Euclid uses alternating views of the two scratch operands.
/// Once a step stops, the remaining quotients are zero, even if a later
/// view exposes the larger operand again. If the Fibonacci bound is one,
/// an accepted quotient must be one. Its final remainder is never read.
pub(super) fn reverse_digit(
    b: &mut B, u: &[QubitId], v: &[QubitId], cutoff: usize, ok: &[QubitId],
    s: usize, q: &[QubitId], c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let run = s.checked_sub(1).map(|prev| ok[prev]);
    nz_probe_pool_fresh(b, &v[cutoff..], ok[s], run, pool, dirty);
    if q.len() == 1 {
        if q[0] != ok[s] { b.cx(ok[s], q[0]); }
        if s + 1 < ok.len() {
            // Only another accepted step observes this remainder.
            add_unsigned(b, u, v, true, c0, h, pool, dirty);
        }
    } else {
        // The two words have equal width. Use the fresh quotient
        // slots as the high signed limb instead of a separate pad.
        fresh_division(b, u, v, q, ok[s], c0, h, pool, dirty);
    }
}

/// Stage 5 keeps accepted quotients until inverse replay when the
/// Fibonacci-sized history fits. The first two use zero entries of
/// the reverse matrix, and 1-bit tail quotients alias `ok[s]` directly.
/// Otherwise a single reusable divider word suffices.
pub(super) struct ReverseDigits {
    scratch: Vec<QubitId>,
    hist: Vec<Vec<QubitId>>,
}

impl ReverseDigits {
    pub(super) fn new(b: &mut B, width: usize, steps: usize, reserve: usize) -> Self {
        let need = history_width_rev(width, steps);
        let taped = super::lehmer_pl::lehmer_local_tape_enabled()
            && (need <= width || b.live as usize + need + reserve <= super::lehmer_pl::lehmer_q_cap());
        if !b.count_only && std::env::var_os("LEHMER_PROF").is_some() {
            eprintln!("S2B reverse B={width} tape={taped} history={need}");
        }
        if taped {
            let hist = (0..steps).map(|s| {
                let eb = super::lehmer_pl::fib_e_bits(width, s);
                if s < 2 || eb == 1 { vec![] } else { b.alloc_n(eb) }
            }).collect();
            Self { scratch: vec![], hist }
        } else {
            Self { scratch: b.alloc_n(width), hist: vec![] }
        }
    }

    pub(super) fn lend_future(&self, s: usize, work: &mut Vec<QubitId>) {
        for reg in self.hist.iter().skip(s + 1) { work.extend_from_slice(reg); }
    }

    pub(super) fn free(self, b: &mut B) {
        b.free_n(&self.scratch);
        for reg in self.hist.iter().rev() { b.free_n(reg); }
    }

    pub(super) fn slot<'a>(
        &'a self, b: &mut B, s: usize, eb: usize, ok: &'a [QubitId],
        prev: &'a [QubitId], other_prev: &'a [QubitId],
    ) -> &'a [QubitId] {
        if !self.scratch.is_empty() { return &self.scratch[..eb]; }
        match s {
            0 => &prev[..eb],
            1 => {
                // After step zero other_prev equals !ok[0]. Temporarily
                // clear its low bit even on inputs which already stopped.
                b.x(other_prev[0]);
                b.cx(ok[0], other_prev[0]);
                &other_prev[..eb]
            }
            _ if eb == 1 => &ok[s..s + 1],
            _ => &self.hist[s],
        }
    }

    pub(super) fn update(
        &self, b: &mut B, s: usize, ok: &[QubitId], q: &[QubitId],
        prev: &[QubitId], cur: &[QubitId], other_prev: &[QubitId], other_cur: &[QubitId],
        c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
    ) {
        if !self.scratch.is_empty() {
            reverse_matrix_step(b, s, ok[s], q, prev, cur, other_prev, other_cur, c0, h, pool, dirty);
            return;
        }
        if s >= 1 { short_mac(b, prev, cur, q, false, c0, h, pool, dirty); }
        if s == 1 {
            b.cx(ok[0], other_prev[0]);
            b.x(other_prev[0]);
        } else if s >= 2 {
            short_mac(b, other_prev, other_cur, q, false, c0, h, pool, dirty);
        }
        cswap_regs(b, ok[s], prev, cur);
        cswap_regs(b, ok[s], other_prev, other_cur);
    }
}

/// Optimal multi-threshold partition for Stage 5 reverse Euclid (cuts quotient-bit sum 1.3x–2.0x!).
/// Out-of-place signed-binary multiplication into a guaranteed-`|0>` destination `prod` (len `2*B`):
/// `prod <- a * cp` where `a.len() == cp.len() == B >= 3`.
/// Uses progressive 1-bit sign extension so every row has `tl.len() <= 2` (1 T tail!), saving `B*(B-1)/2` T!
fn short_mac_fresh_dst(
    b: &mut B,
    prod: &[QubitId],
    a: &[QubitId],
    cp: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let bw = a.len();
    debug_assert_eq!(cp.len(), bw);
    debug_assert_eq!(prod.len(), 2 * bw);
    if bw < 3 {
        short_mac(b, prod, a, cp, false, c0, h, pool, dirty);
        return;
    }
    // Step 0: prod[0..bw+1] <- -(!cp[0]) * a (exact (bw+1)-bit signed two's complement, prod[bw] = sign)
    b.x(cp[0]);
    csub_fast(b, cp[0], &prod[..bw + 1], a, bw + 1, c0, h, pool, dirty);
    b.x(cp[0]);
    // Steps j = 0..bw-1: sign-extend prod[bw+j] -> prod[bw+j+1], then add (2*cp[j+1]-1)*(a << j) with 2-bit tail!
    for j in 0..bw - 1 {
        let digit = cp[j + 1];
        b.cx(prod[bw + j], prod[bw + j + 1]);
        let body = &prod[j..j + bw];
        let tail = &prod[j + bw..j + bw + 2];
        let (anc, andc) = pool.split_at(1usize.min(pool.len()));
        b.x(digit);
        b.cx(digit, c0);
        add_signed_tail(b, digit, c0, body, a, tail, h, anc, dirty, andc);
        b.cx(digit, c0);
        b.x(digit);
    }
    // Final correction: prod[bw-1..2*bw] += a (restores non-negative a*cp in [0, 2^{2*bw}) with 1-bit tail!)
    add_unsigned(b, &prod[bw - 1..2 * bw], a, false, c0, h, pool, dirty);
}

/// Sliding-window exact division `prod / d -> q` (remainder guaranteed 0, `prod == d == 0` when `act == 0`).
/// Keeps every non-restoring step at fixed width `B + 2` (`tl.len() = 2` -> 1 T tail!), saving `B*(B+1)/2` T!
fn exact_div_2b_by_b(
    b: &mut B,
    prod: &[QubitId], // len 2*B, holds d * q when act==1, 0 when act==0 -> returns |0>
    d: &[QubitId],    // len B, >= 1 when act==1, 0 when act==0
    q: &[QubitId],    // len B, |0> -> quotient when act==1, |0> when act==0
    act: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let bw = d.len();
    debug_assert_eq!(prod.len(), 2 * bw);
    debug_assert_eq!(q.len(), bw);
    if bw < 2 || pool.is_empty() {
        fresh_division(b, prod, d, q, act, c0, h, pool, dirty);
        return;
    }
    let (&sign0, work) = pool.split_first().unwrap();
    let mut ext = Vec::with_capacity(2 * bw + 1);
    ext.extend_from_slice(prod);
    ext.push(sign0);

    for k in (0..bw).rev() {
        let top = k + bw + 1;
        // Inject sign = 1 on disabled lanes (`act == 0`) while preserving live sign `!q[k+1]` on active lanes.
        b.x(ext[top]);
        b.cx(act, ext[top]);
        let row = &ext[k..=top];
        let flip = |b: &mut B| {
            for &bit in row {
                if k + 1 < bw { b.cx(q[k + 1], bit); } else { b.x(bit); }
            }
        };
        flip(b);
        add_tail_core(b, AddAction::Sum, c0, &row[..bw], d, &row[bw..], h, &[], dirty, work);
        flip(b);
        // Extract q[k] = !ext[top] (0 when act == 0 since ext[top] == 1).
        b.cx(ext[top], q[k]);
        b.x(q[k]);
        // For k > 0, ext[top] == !q[k] on BOTH act==1 and act==0, so erase ext[top] -> |0> immediately!
        if k > 0 {
            b.cx(q[k], ext[top]);
            b.x(ext[top]);
        }
    }
    // Restore negative remainder (only on act==1, q[0]==0 -> ext[0..bw+2] becomes 0; on act==0, d==0 -> unchanged).
    b.x(q[0]);
    cadd_fast(b, q[0], &ext[..bw + 2], d, bw + 2, c0, h, work, dirty);
    b.x(q[0]);
    // Erase remaining disabled sign bit ext[bw + 1] (1 on act==0, 0 on act==1).
    b.x(ext[bw + 1]);
    b.cx(act, ext[bw + 1]);
}

/// Compute a*cp + delta in a fresh 2B-bit word. On active inputs
/// delta is +1 for odd parity and -1 otherwise. Both bits are zero
/// when inactive. Seed delta before the first signed multiplication
/// row, so the correction costs no extra arithmetic pass.
fn bezout_product(
    b: &mut B, prod: &[QubitId], a: &[QubitId], cp: &[QubitId],
    parity: QubitId, active: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    let bw = a.len();
    debug_assert_eq!(cp.len(), bw);
    debug_assert_eq!(prod.len(), 2 * bw);
    debug_assert!(bw >= 3);
    b.cx(active, prod[0]);
    for &bit in &prod[1..=bw] {
        b.cx(active, bit);
        b.cx(parity, bit);
    }
    // delta - (!cp[0])*a is in [-2^B,1]. After j more signed
    // rows its magnitude is at most 1 + 2^j*(2^B-1), so extension
    // from the current B+j+1 bits preserves the signed value.
    b.x(cp[0]);
    csub_fast(b, cp[0], &prod[..bw + 1], a, bw + 1, c0, h, pool, dirty);
    b.x(cp[0]);
    // Steps j = 0..bw-1: sign-extend prod[bw+j] -> prod[bw+j+1], then add (2*cp[j+1]-1)*(a << j) with 2-bit tail!
    for j in 0..bw - 1 {
        let digit = cp[j + 1];
        b.cx(prod[bw + j], prod[bw + j + 1]);
        let body = &prod[j..j + bw];
        let tail = &prod[j + bw..j + bw + 2];
        let (anc, andc) = pool.split_at(1usize.min(pool.len()));
        b.x(digit);
        b.cx(digit, c0);
        add_signed_tail(b, digit, c0, body, a, tail, h, anc, dirty, andc);
        b.cx(digit, c0);
        b.x(digit);
    }
    // Final correction: prod[bw-1..2*bw] += a (restores non-negative a*cp in [0, 2^{2*bw}) with 1-bit tail!)
    add_unsigned(b, &prod[bw - 1..2 * bw], a, false, c0, h, pool, dirty);
}

/// Exact d*q -> q with d retained. For a non-restoring residual
/// -d <= r < d, the next digit gives 2r + bit +/- d in [-d,d).
/// B+1 low bits therefore determine the new sign, even when 2r
/// would overflow before the signed addition. Disabled rows have
/// d = prod = 0 and remain zero.
fn divide_determinant(
    b: &mut B, prod: &[QubitId], d: &[QubitId], q: &[QubitId],
    act: QubitId, c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let bw = d.len();
    debug_assert_eq!(prod.len(), 2 * bw);
    debug_assert_eq!(q.len(), bw);
    for k in (0..bw).rev() {
        let row = &prod[k..=k + bw];
        let flip = |b: &mut B| {
            for &bit in row {
                if k + 1 < bw { b.cx(q[k + 1], bit); } else { b.x(bit); }
            }
        };
        flip(b);
        // The low quotient slots and discarded sign bits are clean.
        let bank = [pool, &q[..k], &prod[k + bw + 1..]].concat();
        add_tail_core(b, AddAction::Sum, c0, &row[..bw], d, &row[bw..], h, &[], dirty, &bank);
        flip(b);
        // q[k] = act XOR sign. Move the sign into its fresh slot
        // and clear it from the top of the sliding window.
        b.cx(row[bw], q[k]);
        b.cx(q[k], row[bw]);
        b.cx(act, q[k]);
    }
    // Exactness leaves either zero or -d modulo 2^B. At act=0,
    // q[0] is zero too, but the addend d vanishes.
    b.x(q[0]);
    let bank = [pool, &prod[bw..]].concat();
    cadd_fast(b, q[0], &prod[..bw], d, bw, c0, h, &bank, dirty);
    b.x(q[0]);
}

/// Exact unimodular Bezout companion recovery: given `(a_col, c_col, cp, m_par_col, act)` with
/// `c_col * a_p = a_col * cp + (2 * m_par_col - 1)` when `act == 1` (and all 0 when `act == 0`),
/// computes `a_p` (initially `|0>`, len `B`) cleanly with zero garbage and zero phase!
/// Play in reverse (`b.play(&rec, true)`) to erase `a_p -> |0>`.
fn bezout_ap_from_accp(
    b: &mut B,
    a_col: &[QubitId],
    c_col: &[QubitId],
    cp: &[QubitId],
    m_par_col: QubitId,
    act: QubitId,
    a_p: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let bw = a_col.len();
    debug_assert_eq!(c_col.len(), bw);
    debug_assert_eq!(cp.len(), bw);
    debug_assert_eq!(a_p.len(), bw);
    assert!(pool.len() >= 2 * bw + 2, "bezout_ap_from_accp: need >= {} pool wires, got {}", 2 * bw + 2, pool.len());
    let (prod, work) = pool.split_at(2 * bw);
    if super::lehmer_pl::staged_v4() && bw >= 3 {
        let bank = [work, a_p].concat();
        bezout_product(b, prod, a_col, cp, m_par_col, act, c0, h, &bank, dirty);
        divide_determinant(b, prod, c_col, a_p, act, c0, h, work, dirty);
        return;
    }
    // 1. prod <- a_col * cp (< 2^{2*bw}; 0 when act == 0) using progressive sign extension!
    short_mac_fresh_dst(b, prod, a_col, cp, c0, h, work, dirty);
    // 2. prod += (2 * m_par_col - 1) when act == 1 (exact no-op when act == 0)
    b.x(m_par_col);
    for &q in prod { b.cx(m_par_col, q); }
    super::frogdrop::inc_mixed(b, act, prod, work, dirty);
    for &q in prod { b.cx(m_par_col, q); }
    b.x(m_par_col);
    // 3. Sliding-window exact division prod / c_col -> quotient in a_p, remainder 0 in prod!
    exact_div_2b_by_b(b, prod, c_col, a_p, act, c0, h, work, dirty);
}

fn s5_multithresh_blocks(ev_lim: usize) -> Vec<usize> {
    if super::lehmer_pl::lehmer_w9_3reg() {
        match ev_lim {
            0..=5 => vec![ev_lim],
            6 => vec![3, 3],
            7 => vec![3, 4],
            8 => vec![2, 3, 3],
            9 => vec![3, 3, 3],
            10 => vec![3, 3, 4],
            11 => vec![2, 3, 3, 3],
            12 => vec![3, 3, 3, 3],
            13 => vec![3, 3, 3, 4],
            14 => vec![2, 3, 3, 3, 3],
            15 => vec![3, 3, 3, 3, 3],
            16 => vec![3, 3, 3, 3, 4],
            n => {
                let mut v = Vec::new();
                let mut r = n;
                while r > 5 {
                    v.push(3);
                    r -= 3;
                }
                if r > 0 { v.push(r); }
                v
            }
        }
    } else {
        // Reverted sub-1000 {3,5} partition switch back to W9 partitions per the Batch 2 audit
        // (removes id 6479 at Q=764 AND saves T at 719/720/764).
        match ev_lim {
            0..=5 => vec![ev_lim],
            6 => vec![3, 3],
            7 => vec![3, 4],
            8 => vec![3, 3, 2],
            9 => vec![3, 3, 3],
            10 => vec![3, 3, 4],
            11 => vec![2, 2, 3, 4],
            12 => vec![3, 2, 3, 4],
            13 => vec![3, 3, 3, 4],
            14 => vec![2, 2, 3, 3, 4],
            15 => vec![3, 2, 3, 3, 4],
            16 => vec![3, 3, 3, 3, 4],
            n => {
                let mut v = Vec::new();
                let mut r = n;
                while r > 5 {
                    v.push(3);
                    r -= 3;
                }
                if r > 0 { v.push(r); }
                v
            }
        }
    }
}

/// A threshold admits a prefix of its slots. For each accepted digit q,
/// (p,t) -> (t,p+qt). Alternate the destination of the shear instead of
/// swapping after it. Rejected slots have q=0, so all remaining shears
/// are identities. Only the parity of the accepted prefix matters at exit.
/// Temporarily fold the flags into their first wire, after the final MAC
/// (a one-bit digit may alias that flag). No extra scratch is needed.
fn finish_quotient_run(b: &mut B, flags: &[QubitId], p: &[QubitId], t: &[QubitId]) {
    let Some((&parity, tail)) = flags.split_first() else { return };
    for &bit in tail { b.cx(bit, parity); }
    cswap_regs(b, parity, p, t);
    for &bit in tail.iter().rev() { b.cx(bit, parity); }
}

/// Apply the matrix digits after the specialized initial entries. Each
/// threshold raises w_mat strictly, including the last threshold, so a
/// change of width starts a new run. The first digit in a run can have
/// a shorter source (w_in) inherited from the preceding threshold.
fn matrix_from_tape(
    b: &mut B, p: &[QubitId], t: &[QubitId], start: usize,
    meta: &[(usize, usize, usize)], flags: &[QubitId], hist: &[Vec<QubitId>],
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let mut lo = start;
    while lo < meta.len() {
        let width = meta[lo].2;
        let mut hi = lo;
        while hi < meta.len() && meta[hi].2 == width {
            let (eb, w_in, _) = meta[hi];
            let q = if eb == 1 { &flags[hi..hi + 1] } else { &hist[hi][..] };
            let (dst, src) = if (hi - lo) % 2 == 0 { (p, t) } else { (t, p) };
            short_mac(b, &dst[..width], &src[..w_in], q, false, c0, h, pool, dirty);
            hi += 1;
        }
        finish_quotient_run(b, &flags[lo..hi], &p[..width], &t[..width]);
        lo = hi;
    }
}

/// Multi-threshold in-place Stage 5 reverse Euclid uncomputer (`INV`, 100% bit-for-bit exact!).
/// Unwinds through intermediate power-of-2 thresholds (`2^{tprev+rem}`), using `fresh_division`,
/// `b.end_carry_pair()`, `fib_drop`, zero-alloc `eb == 1` (`&ok[g_idx..g_idx+1]`) & `g_idx == 0` (`&rc[..eb]`).
fn stage5_reverse_euclid_multithresh(
    b: &mut B,
    q_reg: &[QubitId],
    y_reg: &[QubitId],
    tprev: usize,
    b_step: usize,
    a_col: &[QubitId],
    c_col: &[QubitId],
    cp: &[QubitId],
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) -> bool {
    let tprev_cut = if tprev > 0 { tprev } else { 1 };
    let win_on = std::env::var("LEHMER_S5_WIN").map(|v| v != "0").unwrap_or(true);
    let s5_default = if super::lehmer_pl::lehmer_w9_3reg() { 16usize } else { 26usize };
    let s5_guard = std::env::var("LEHMER_S5_GUARD").ok().and_then(|s| s.parse().ok()).unwrap_or(s5_default);
    let s5_shift = if win_on && tprev > 0 { tprev.saturating_sub(b_step + s5_guard) } else { 0 };
    let q_hi = &q_reg[s5_shift..];
    let y_hi = &y_reg[s5_shift..];
    let tprev_cut_hi = tprev_cut - s5_shift;
    let m = q_hi.len();
    let ev_lim = m.saturating_sub(tprev_cut_hi);
    if ev_lim < 6 || !super::lehmer_pl::lehmer_local_tape_enabled() {
        return false;
    }
    // At eleven bits the 3/3/3/2 partition shortens the final
    // threshold block. At seven bits a 2/2/3 partition saves rows
    // once the entire guarded window is in use. Both retain the same
    // input window and use Fibonacci bounds for each restart.
    let blocks = if b.stage_words && super::lehmer_pl::slim_staged() {
        match ev_lim {
            11 => vec![3, 3, 3, 2],
            7 if s5_shift > 0 => vec![2, 2, 3],
            _ => s5_multithresh_blocks(ev_lim),
        }
    } else {
        s5_multithresh_blocks(ev_lim)
    };

    // Build per-sub-block step specs: (thresh_hi, eb, ul, vl, w_in, w_out) using exact threshold & Fibonacci bounds!
    let mut sub_specs: Vec<Vec<(usize, usize, usize, usize, usize, usize)>> = Vec::with_capacity(blocks.len());
    let mut block_prev_tops: Vec<usize> = Vec::with_capacity(blocks.len());
    let mut rem = ev_lim;
    let mut total_steps = 0usize;
    let mut hist_q = 0usize;
    for (idx, &b_sub) in blocks.iter().enumerate() {
        let prev_top = (tprev_cut_hi + rem).min(m);
        let w_prev = (ev_lim - rem).min(b_step);
        block_prev_tops.push(prev_top);
        rem -= b_sub;
        let thresh_hi = tprev_cut_hi + rem;
        let w_mat = (ev_lim - rem).min(b_step);
        let m_sub = super::lehmer_pl::m_lim_for_b(b_sub) + usize::from(idx > 0);
        let mut specs = Vec::with_capacity(m_sub);
        for s in 0..m_sub {
            let eb = if idx > 0 {
                if s == 0 { ev_lim - rem } else { super::lehmer_pl::fib_e_bits(b_sub, s - 1) }
            } else {
                super::lehmer_pl::fib_e_bits(b_sub, s)
            };
            let eb = eb.min(b_step);
            let (ul_raw, vl_raw) = if idx == 0 {
                (m.saturating_sub(fib_drop(s)), m.saturating_sub(fib_drop(s + 1)))
            } else if s == 0 {
                (m, prev_top)
            } else {
                (prev_top.saturating_sub(fib_drop(s - 1)), prev_top.saturating_sub(fib_drop(s)))
            };
            let vl = vl_raw.max(thresh_hi + 1).min(m);
            let ul = ul_raw.max(vl).min(m);
            let w_in = if idx > 0 && s == 0 { w_prev.max(1) } else { w_mat };
            if eb > 1 {
                hist_q += eb;
            }
            specs.push((thresh_hi, eb, ul, vl, w_in, w_mat));
            total_steps += 1;
        }
        sub_specs.push(specs);
    }

    let cap = super::lehmer_pl::lehmer_q_cap();
    // Direct in-place (cp, c_col) erasure + (ra, rb) reusing cleared (cp, c_col): eliminates ALL 4*B matrix regs!
    let need = 1 + total_steps + blocks.len().saturating_sub(1) + hist_q;
    let min_pool_need = 4usize.saturating_sub(pool.len());
    if b.live as usize + need + min_pool_need > cap {
        return false;
    }

    let q_ge = b.alloc();
    let ok = b.alloc_n(total_steps);
    let par_sub = b.alloc_n(blocks.len().saturating_sub(1));
    let mut q_hist: Vec<Vec<QubitId>> = Vec::with_capacity(total_steps);
    let mut flat_meta: Vec<(usize, usize, usize)> = Vec::with_capacity(total_steps);
    for specs in &sub_specs {
        for &(_, eb, _, _, w_in, w_mat) in specs {
            if eb == 1 {
                q_hist.push(vec![]);
            } else {
                q_hist.push(b.alloc_n(eb));
            }
            flat_meta.push((eb, w_in, w_mat));
        }
    }
    // Private copies let the dual consume the quotient history without
    // restoring either live denominator in the outward traversal. Keep
    // enough carry wires for the widest division and the determinant.
    let history = b.stage_words && super::lehmer_pl::staged_v4()
        && cap.saturating_sub(b.live as usize) + pool.len() >= 2 * m + (3 * b_step + 6).max(m + 4);
    let copies = b.alloc_n(if history { 2 * m } else { 0 });
    let s5_sw_total: usize = block_prev_tops.iter().take(blocks.len().saturating_sub(1)).sum();
    let keep_s5 = (3 * b_step + 6).max(m + 4);
    let s5_want = (keep_s5 + s5_sw_total).max(256);
    let s5_extra_n = cap.saturating_sub(b.live as usize).min(s5_want.saturating_sub(pool.len()));
    let s5_extra = b.alloc_n(s5_extra_n);
    let mut base_work_all = pool.to_vec();
    base_work_all.extend_from_slice(&s5_extra);
    let s5_sw_avail = base_work_all.len().saturating_sub(keep_s5).min(s5_sw_total);
    let (base_work_raw, s5_sw_saved) = base_work_all.split_at(base_work_all.len() - s5_sw_avail);
    let mut s5_sw_iter = s5_sw_saved.iter();
    let s5_unrest = {
        let lb = sub_specs.last().unwrap();
        let has_room = base_work_raw.len() >= 3 * b_step + 6
            || (base_work_raw.len() < 3 * b_step + 4 && base_work_raw.len() >= 6);
        if total_steps >= 2 && lb.len() >= 2 && has_room
            && std::env::var("LEHMER_S5_UNREST").map(|v| v != "0").unwrap_or(true)
        {
            let (th_p, eb_p, ul_p, vl_p, _, _) = lb[lb.len() - 2];
            let (th_l, eb_l, _, vl_l, _, _) = lb[lb.len() - 1];
            eb_p >= 2 && eb_l == 1 && th_l == th_p && vl_l == th_l + 1 && vl_p <= ul_p && vl_p > th_l
        } else {
            false
        }
    };
    let (s5_unrest_sl, base_work) = if s5_unrest { base_work_raw.split_at(2) } else { (&base_work_raw[..0], base_work_raw) };

    b.begin();
    nz_probe_pool_fresh(b, &q_reg[tprev_cut..], q_ge, None, base_work, dirty);
    // The high limbs and quotient history are private already in V4.
    // Let the outer dual producer also reconstruct their nonzero flag.
    let qge_rec = if history && b.products.cofactor { b.end_fresh_word(&[q_ge]) } else { b.end() };
    b.play(&qge_rec, false);
    b.begin();

    let (q_hi, y_hi) = if history {
        for (&q, &d) in q_hi.iter().chain(y_hi).zip(&copies) { b.cx(q, d); }
        copies.split_at(m)
    } else { (q_hi, y_hi) };
    let mut g_idx = 0usize;
    for (b_idx, specs) in sub_specs.iter().enumerate() {
        let is_last_block = b_idx + 1 == sub_specs.len();
        for (s_loc, &(thresh_hi, eb, ul, vl, _w_in, _w_mat)) in specs.iter().enumerate() {
            let mut step_work = base_work.to_vec();
            for reg in q_hist.iter().skip(g_idx + 1) {
                step_work.extend_from_slice(reg);
            }
            step_work.extend_from_slice(&ok[g_idx + 1..]);
            step_work.extend_from_slice(&par_sub[b_idx + usize::from(!is_last_block)..]);
            if b.stage_words && super::lehmer_pl::slim_staged() {
                // Swap deltas start clean and close in block order.
                // The unrestored division uses its flags only at the end.
                step_work.extend_from_slice(s5_sw_iter.as_slice());
                if g_idx + 2 < total_steps { step_work.extend_from_slice(s5_unrest_sl); }
            }
            let (u, v) = if s_loc % 2 == 0 { (q_hi, y_hi) } else { (y_hi, q_hi) };
            let run = if s_loc == 0 { None } else { Some(ok[g_idx - 1]) };
            if s5_unrest && g_idx + 1 == total_steps {
                let g0 = s5_unrest_sl[1];
                let r_prev = ok[g_idx - 1];
                let q0_prev = q_hist[g_idx - 1][0];
                b.x(q0_prev);
                b.and_c(r_prev, q0_prev, g0);
                b.x(q0_prev);
                if thresh_hi > 0 {
                    for &q in &v[..thresh_hi] { b.x(q); }
                    ge_probe_pool_fresh(b, &v[..thresh_hi], &u[..thresh_hi], ok[g_idx], Some(g0), c0, &step_work, dirty);
                    for &q in &v[..thresh_hi] { b.x(q); }
                    b.cx(g0, ok[g_idx]);
                }
                b.ccx(g0, u[thresh_hi], ok[g_idx]);
                b.ccx(r_prev, v[thresh_hi], ok[g_idx]);
            } else {
                nz_probe_pool_fresh(b, &v[thresh_hi..vl], ok[g_idx], run, &step_work, dirty);
                if eb == 1 {
                    if g_idx + 1 < total_steps {
                        if is_last_block {
                            add_unsigned(b, &u[..ul], &v[..vl], true, c0, h, &step_work, dirty);
                        } else {
                            csub_fast(b, ok[g_idx], &u[..ul], &v[..vl], ul, c0, h, &step_work, dirty);
                        }
                    }
                } else if s5_unrest && g_idx + 2 == total_steps {
                    let ok_u = fresh_division_unrestored(
                        b, &u[..ul], &v[..vl], &q_hist[g_idx], ok[g_idx], s5_unrest_sl[0], c0, h, &step_work, dirty,
                    );
                    assert!(ok_u);
                } else {
                    let divide = if super::lehmer_pl::staged_v4() { fresh_division_fit } else { fresh_division };
                    divide(b, &u[..ul], &v[..vl], &q_hist[g_idx], ok[g_idx], c0, h, &step_work, dirty);
                }
            }
            if !is_last_block {
                b.cx(ok[g_idx], par_sub[b_idx]);
            }
            g_idx += 1;
        }
        if !is_last_block {
            // Canonicalize (q_hi, y_hi) -> (u_next, v_next) before entering the next threshold block!
            // Whenever par_sub[b_idx] == 1, s_loc=0 reduced u mod v (< 2^prev_top), so both fit in prev_top bits!
            let sw_len = block_prev_tops[b_idx];
            cswap_saved(b, par_sub[b_idx], &q_hi[..sw_len], &y_hi[..sw_len], &mut s5_sw_iter);
        }
    }
    let s5_rec = if history {
        let mut outputs = copies.clone();
        outputs.extend_from_slice(&ok);
        outputs.extend_from_slice(&par_sub);
        for digit in &q_hist { outputs.extend_from_slice(digit); }
        outputs.extend_from_slice(s5_sw_saved);
        outputs.extend_from_slice(s5_unrest_sl);
        b.end_fresh_word(&outputs)
    } else { b.end_carry_pair() };
    b.ledger(20);
    b.play(&s5_rec, false);
    b.ledger(20);
    if b.stage_words && super::lehmer_pl::staged_v4() {
        let use_bezout_s5 = b_step >= 6
            && base_work.len() >= 3 * b_step + 4
            && std::env::var("LEHMER_BEZOUT_AP").map(|v| v != "0").unwrap_or(true);
        let (a_p, bz_pool) = base_work.split_at(if use_bezout_s5 { b_step } else { 0 });
        if use_bezout_s5 {
            // The adjoint is the producer of the Step 5 matrix. Its
            // determinant cleanup is a nested whole-word erasure.
            b.begin();
            bezout_ap_from_accp(b, a_col, c_col, cp, m_par_col, q_ge, a_p, c0, h, bz_pool, dirty);
            let bz = b.end_fresh_word(a_p);
            b.play(&bz, false);
        }

        // Undo (cp,c_col), with digit zero handled by the initial (0,q_ge).
        b.begin();
        matrix_from_tape(b, cp, c_col, 1, &flat_meta, &ok, &q_hist, c0, h, bz_pool, dirty);
        let cp_rec = b.end();
        b.play(&cp_rec, true);
        b.cx(ok[0], cp[0]);
        for (&q, &c) in q_hist[0].iter().zip(c_col) { b.cx(q, c); }
        b.cx(ok[0], c_col[0]);
        b.cx(q_ge, c_col[0]);

        // The other column starts at (q_ge,0). After two slots its values
        // are (q_ge ^ ok0 ^ ok1, ok0 ^ ok1 ^ q1), including an empty prefix.
        // Build this map once, then either invert it on the Bezout pair or
        // copy its second entry out and undo it in the cleared (cp,c_col).
        let (p, t) = if use_bezout_s5 { (a_p, a_col) } else { (cp, c_col) };
        let mut work = bz_pool.to_vec();
        if use_bezout_s5 {
            work.extend_from_slice(cp);
            work.extend_from_slice(c_col);
        }
        b.begin();
        b.cx(q_ge, p[0]);
        for &bit in &ok[..2] {
            b.cx(bit, p[0]);
            b.cx(bit, t[0]);
        }
        let q1 = if flat_meta[1].0 == 1 { &ok[1..2] } else { &q_hist[1][..] };
        for (&q, &dst) in q1.iter().zip(t) { b.cx(q, dst); }
        matrix_from_tape(b, p, t, 2, &flat_meta, &ok, &q_hist, c0, h, &work, dirty);
        if use_bezout_s5 {
            let ap_rec = b.end();
            b.play(&ap_rec, true);
        } else {
            let ap_rec = b.end_carry_pair();
            b.play(&ap_rec, false);
            for (&q, &dst) in t.iter().zip(a_col) { b.cx(q, dst); }
            b.play(&ap_rec, true);
        }

    } else {
        let use_bezout_s5 = b_step >= 6
            && base_work.len() >= 3 * b_step + 4
            && std::env::var("LEHMER_BEZOUT_AP").map(|v| v != "0").unwrap_or(true);
        if use_bezout_s5 {
            let (a_p, bz_pool) = base_work.split_at(b_step);
            // Recover a_p from (a_col, c_col, cp, m_par_col) via exact Bezout identity BEFORE erasing (cp, c_col)!
            bezout_ap_from_accp(b, a_col, c_col, cp, m_par_col, q_ge, a_p, c0, h, bz_pool, dirty);
            // Phase 2: Direct in-place inverse (cp, c_col) -> (0, 0) (1 pass!).
            for gi in (0..total_steps).rev() {
                let (eb, w_in, w_mat) = flat_meta[gi];
                let q_s: &[QubitId] = if eb == 1 { &ok[gi..gi + 1] } else { &q_hist[gi][..] };
                if gi > 0 {
                    cswap_regs(b, ok[gi], &cp[..w_mat], &c_col[..w_mat]);
                    short_mac(b, &cp[..w_mat], &c_col[..w_in], q_s, true, c0, h, bz_pool, dirty);
                } else {
                    // Zero-Toffoli gi==0: before rev, cp=ok[0], c_col=q_ge if !ok[0] else q_0.
                    b.cx(ok[0], cp[0]);
                    for k in 0..q_s.len().min(c_col.len()) { b.cx(q_s[k], c_col[k]); }
                    b.cx(ok[0], c_col[0]);
                }
            }
            b.cx(q_ge, c_col[0]);
            // Phase 3: Direct in-place inverse (a_p, a_col) -> (0, 0) (1 pass, reusing now-zeroed cp, c_col in pool!).
            let ap_work = [cp, c_col, bz_pool].concat();
            for gi in (0..total_steps).rev() {
                let (eb, w_in, w_mat) = flat_meta[gi];
                let q_s: &[QubitId] = if eb == 1 { &ok[gi..gi + 1] } else { &q_hist[gi][..] };
                if gi == 0 {
                    b.cx(ok[0], a_col[0]);
                    b.cx(ok[0], a_p[0]);
                } else if gi == 1 {
                    // Zero-Toffoli gi==1: a_p[0]=q_ge^ok[0]^ok[1], a_col=(ok[0]^ok[1]) XOR q_1.
                    for k in 0..q_s.len().min(a_col.len()) { b.cx(q_s[k], a_col[k]); }
                    b.cx(ok[1], a_col[0]);
                    b.cx(ok[1], a_p[0]);
                } else {
                    cswap_regs(b, ok[gi], &a_p[..w_mat], &a_col[..w_mat]);
                    short_mac(b, &a_p[..w_mat], &a_col[..w_in], q_s, true, c0, h, &ap_work, dirty);
                }
            }
            b.cx(q_ge, a_p[0]);
        } else {
            // Phase 2: Direct in-place inverse (cp, c_col) -> (0, 0) (runs ONCE, never uncomputed -> -50% MAC/cswap!).
            for gi in (0..total_steps).rev() {
                let (eb, w_in, w_mat) = flat_meta[gi];
                let q_s: &[QubitId] = if eb == 1 { &ok[gi..gi + 1] } else { &q_hist[gi][..] };
                if gi > 0 {
                    cswap_regs(b, ok[gi], &cp[..w_mat], &c_col[..w_mat]);
                    short_mac(b, &cp[..w_mat], &c_col[..w_in], q_s, true, c0, h, base_work, dirty);
                } else {
                    b.cx(ok[0], cp[0]);
                    for k in 0..q_s.len().min(c_col.len()) { b.cx(q_s[k], c_col[k]); }
                    b.cx(ok[0], c_col[0]);
                }
            }
            b.cx(q_ge, c_col[0]);

            // Phase 3: Reuse now-zeroed (cp, c_col) as (ra, rb) to erase a_col (full base_work available as carry pool!).
            {
                let ra = cp;
                let rb = c_col;
                let rab_work = base_work;
                b.begin();
                for gi in 1..total_steps {
                    let (eb, w_in, w_mat) = flat_meta[gi];
                    let q_s: &[QubitId] = if eb == 1 { &ok[gi..gi + 1] } else { &q_hist[gi][..] };
                    if gi == 1 {
                        for (&qbit, &rabit) in q_s.iter().zip(ra) { b.cx(qbit, rabit); }
                        b.cx(ok[0], rb[0]);
                        b.x(ra[0]);
                        b.cx(ok[0], ra[0]);
                    } else {
                        short_mac(b, &ra[..w_mat], &rb[..w_in], q_s, false, c0, h, rab_work, dirty);
                    }
                    cswap_regs(b, ok[gi], &ra[..w_mat], &rb[..w_mat]);
                }
                let rab_rec = b.end_carry_pair();
                b.play(&rab_rec, false);
                for i in 0..b_step {
                    b.cx(rb[i], a_col[i]);
                }
                b.play(&rab_rec, true);
            }
        }

    }
    b.cx(q_ge, m_par_col);
    for &ok_g in &ok { b.cx(ok_g, m_par_col); }

    b.ledger(20);
    b.play(&s5_rec, true);
    b.ledger(20);
    b.play(&qge_rec, true);

    b.free_n(&s5_extra);
    b.free_n(&copies);
    for qh in q_hist.iter().rev() { b.free_n(qh); }
    b.free_n(&par_sub);
    b.free_n(&ok);
    b.free(q_ge);
    true
}

/// Stage 5 of `H_col(i)`: exact in-place reverse Euclid on `(q_reg = t_{jp}, y_reg = t_{jp-1})`
/// stopping when `y_reg < Tprev` (`2^{tprev}` or `2` at col 1) -> erases `(a_col, c_col, m_par_col)` to `|0>`
/// and plays backwards to restore `(q_reg, y_reg)`!
pub fn stage5_reverse_euclid_uncompute(
    b: &mut B,
    q_reg: &[QubitId], // len ti, holds t_{jp}
    y_reg: &[QubitId], // len ti, holds t_{jp-1}
    tprev: usize,
    b_step: usize,
    m_lim: usize,
    a_col: &[QubitId],
    c_col: &[QubitId],
    cp: &[QubitId],
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let tprev_cut = if tprev > 0 { tprev } else { 1 }; // Tprev = 2^{tprev} (or 2 at col 1)
    let win_on = std::env::var("LEHMER_S5_WIN").map(|v| v != "0").unwrap_or(true);
    let s5_default = if super::lehmer_pl::lehmer_w9_3reg() { 16usize } else { 26usize };
    let s5_guard = std::env::var("LEHMER_S5_GUARD").ok().and_then(|s| s.parse().ok()).unwrap_or(s5_default);
    let s5_shift = if win_on && tprev > 0 { tprev.saturating_sub(b_step + s5_guard) } else { 0 };
    let q_hi = &q_reg[s5_shift..];
    let y_hi = &y_reg[s5_shift..];
    let tprev_cut_hi = tprev_cut - s5_shift;
    if linear_enabled(b_step) && cp.len() == b_step {
        let active = b.alloc();
        nz_probe(b, &q_reg[tprev_cut..], active, None, dirty);
        let used = linear_euclid(b, q_hi, y_hi, active, None, tprev_cut_hi, a_col, c_col, cp,
                                 m_par_col, c0, h, pool, dirty);
        nz_probe(b, &q_reg[tprev_cut..], active, None, dirty);
        b.free(active);
        if used { return; }
    }
    if std::env::var("LEHMER_S5_MT").map(|v| v != "0").unwrap_or(true)
        && cp.len() == b_step
        && stage5_reverse_euclid_multithresh(b, q_reg, y_reg, tprev, b_step, a_col, c_col, cp, m_par_col, c0, h, pool, dirty)
    {
        return;
    }
    if b_step == 2 && m_lim == 3 && cp.len() == 2 && std::env::var("NC90_B2_CORE").map(|v| v != "0").unwrap_or(true) {
        let q_ge = b.alloc();
        let ok = b.alloc_n(3);
        let r0 = b.alloc_n(2);
        let r1 = b.alloc_n(2);
        let extra_n = super::lehmer_pl::lehmer_q_cap()
            .saturating_sub(b.live as usize)
            .min(64usize.saturating_sub(pool.len()));
        let extra = b.alloc_n(extra_n);
        let work = [pool, &extra].concat();

        b.begin();
        nz_probe_pool_fresh(b, &q_reg[tprev_cut..], q_ge, None, &work, dirty);
        let qge_rec = b.end();
        b.play(&qge_rec, false);

        b.begin();
        let w0 = [&work[..], &r1, &ok[1..]].concat();
        reverse_digit(b, q_hi, y_hi, tprev_cut_hi, &ok, 0, &r0, c0, h, &w0, dirty);
        let w1 = [&work[..], &ok[2..]].concat();
        reverse_digit(b, y_hi, q_hi, tprev_cut_hi, &ok, 1, &r1, c0, h, &w1, dirty);
        reverse_digit(b, q_hi, y_hi, tprev_cut_hi, &ok, 2, &[ok[2]], c0, h, &work, dirty);
        let s5_rec = b.end_carry_pair();
        b.play(&s5_rec, false);

        // Exact 9-row readout for b=2 (m_lim=3):
        //   par   ^= q_ge ^ ok[0] ^ ok[1] ^ ok[2]
        //   a[1]  ^= r1[1] ^ ok[2];      a[0]  ^= ok[0] ^ r1[1] ^ ok[2]
        //   cp[1] ^= ok[2] ^ (r0[1]&r1[0]); cp[0] ^= ok[0] ^ ok[2] ^ (r0[1]&r1[0])
        //   c[0]  ^= q_ge ^ ok[0] ^ r0[0] ^ r1[0] ^ ok[2]
        //   c[1]  ^= r0[1] ^ r1[1] ^ (r0[0]&r1[0])
        b.cx(q_ge, m_par_col);
        b.cx(ok[0], m_par_col);
        b.cx(ok[1], m_par_col);
        b.cx(ok[2], m_par_col);

        b.cx(r1[1], a_col[1]);
        b.cx(ok[2], a_col[1]);
        b.cx(ok[0], a_col[0]);
        b.cx(r1[1], a_col[0]);
        b.cx(ok[2], a_col[0]);

        b.cx(ok[2], cp[1]);
        b.ccx(r0[1], r1[0], cp[1]);
        b.cx(ok[0], cp[0]);
        b.cx(ok[2], cp[0]);
        b.ccx(r0[1], r1[0], cp[0]);

        b.cx(q_ge, c_col[0]);
        b.cx(ok[0], c_col[0]);
        b.cx(r0[0], c_col[0]);
        b.cx(r1[0], c_col[0]);
        b.cx(ok[2], c_col[0]);

        b.cx(r0[1], c_col[1]);
        b.cx(r1[1], c_col[1]);
        b.ccx(r0[0], r1[0], c_col[1]);

        b.play(&s5_rec, true);
        b.play(&qge_rec, true);

        b.free_n(&extra);
        b.free_n(&r1);
        b.free_n(&r0);
        b.free_n(&ok);
        b.free(q_ge);
        return;
    }
    let ra = b.alloc_n(b_step);
    let rb = b.alloc_n(b_step);
    let rc = b.alloc_n(b_step);
    let rd = b.alloc_n(b_step);
    let m_par_s5 = b.alloc();
    let ok = b.alloc_n(m_lim);
    let digits = ReverseDigits::new(b, b_step, m_lim, b_step + 3);
    let q_ge = b.alloc();
    let nr_pad = b.alloc_n(b_step + 2);
    let s5_extra_n = super::lehmer_pl::lehmer_q_cap()
        .saturating_sub(b.live as usize)
        .min(256usize.saturating_sub(pool.len()));
    let s5_extra = b.alloc_n(s5_extra_n);
    let mut work = pool.to_vec();
    work.extend_from_slice(&nr_pad);
    work.extend_from_slice(&s5_extra);

    // Capture the block activity before alternating the register views.
    b.begin();
    nz_probe_pool_fresh(b, &q_reg[tprev_cut..], q_ge, None, &work, dirty);
    let qge_rec = b.end();
    b.play(&qge_rec, false);
    b.begin();
    // Init R = [[1, 0], [0, 1]]
    b.x(ra[0]);
    b.x(rd[0]);

    let ti_hi = q_hi.len();
    for s in 0..m_lim {
        let eb = super::lehmer_pl::fib_e_bits(b_step, s);
        let mut scratch = work.clone();
        digits.lend_future(s, &mut scratch);
        scratch.extend_from_slice(&ok[s+1..]);
        let work = scratch;
        let q_s = digits.slot(b, s, eb, &ok, &rc, &ra);
        let (u, v) = if s % 2 == 0 { (q_hi, y_hi) } else { (y_hi, q_hi) };
        let len_u = ti_hi.saturating_sub(fib_drop(s)).max(tprev_cut_hi + 1).min(ti_hi);
        let (u_s, v_s) = if eb == 1 { (u, v) } else { (&u[..len_u], &v[..len_u]) };
        reverse_digit(b, u_s, v_s, tprev_cut_hi, &ok, s, q_s, c0, h, &work, dirty);
        digits.update(b, s, &ok, q_s, &rc, &rd, &ra, &rb, c0, h, &work, dirty);
        b.cx(ok[s], m_par_s5);
    }
    let s5_rec = b.end_carry_pair();
    b.play(&s5_rec, false);

    for i in 0..b_step {
        b.ccx(q_ge, rb[i], a_col[i]);
        b.ccx(q_ge, rd[i], c_col[i]);
        b.cx(rc[i], cp[i]);
    }
    b.cx(q_ge, m_par_col);
    b.ccx(q_ge, m_par_s5, m_par_col);

    // Play s5_rec backwards -> restores (q_reg, y_reg) and zeroes all Stage 5 scratch!
    b.play(&s5_rec, true);
    b.play(&qge_rec, true);

    b.free_n(&s5_extra);
    b.free_n(&nr_pad);
    b.free(q_ge);
    digits.free(b);
    b.free_n(&ok);
    b.free(m_par_s5);
    b.free_n(&rd);
    b.free_n(&rc);
    b.free_n(&rb);
    b.free_n(&ra);
}

/// Complete single macro-column `H_col(i)` (all 5 stages!) in place on `(ring, q_reg)`:
///   - Entry: `ring[0 .. 256 - tprev]` holds `r_j`, `ring[N - 1 - k]` (`0 <= k < tprev`) holds `t_{j-1}`,
///            `q_reg[0 .. tprev.max(1)]` holds `t_j`.
///   - Exit:  `ring[0 .. 256 - ti]` holds `r_{jp}`, `ring[N - 1 - k]` (`0 <= k < ti`) holds `t_{jp-1}`,
///            `q_reg[0 .. ti]` holds `t_{jp}`, `sign_lane ^= m_par` (total step parity)!
///   - ZERO persistent ancilla, ZERO history tape, exact dirty restoration!
pub fn h_col(
    b: &mut B,
    ring: &[QubitId], // len >= 256 + b_step
    q_reg: &[QubitId], // len >= ti
    tprev: usize,
    ti: usize,
    b_step: usize,
    w: usize,
    q0_bits: usize,
    m_lim: usize,
    emax: usize,
    tail: usize,
    sign_lane: QubitId,
    dirty: &[QubitId],
) {
    let n_ring = ring.len();
    assert!(n_ring >= 256 + b_step && q_reg.len() >= ti);
    let r_sl: Vec<QubitId> = ring[0..256 - tprev].to_vec();
    let y_sl: Vec<QubitId> = (0..ti).map(|k| ring[n_ring - 1 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();

    let c0 = b.alloc();
    let h = b.alloc();
    let pool = b.alloc_n(4);
    let step0_ok = b.alloc();

    // Stage 1.0: Step 0 prediction + advance (y_sl, q_sl) -> (t_j, t_{j+1})
    let t0 = b.tof; let p0 = b.peak;
    let w0 = w.max(20);
    step0_predict_and_advance(b, &r_sl, &y_sl, &q_sl, tprev, ti, w0, q0_bits, step0_ok, c0, h, &pool, dirty);
    let t1 = b.tof; let p1 = b.peak;

    let a_col = b.alloc_n(b_step);
    let c_col = b.alloc_n(b_step);
    let m_par_col = b.alloc();

    let cp = b.alloc_n(b_step);
    // Stage 1.1: compute the three map coefficients.
    substep11_predict_for_map(
        b, &r_sl, &y_sl, &q_sl, tprev, ti, b_step, w, m_lim,
        step0_ok, &a_col, &c_col, &cp, m_par_col, c0, h, &pool, dirty,
    );
    let t2 = b.tof; let p2 = b.peak;

    // Update global parity sign_lane ^= m_par_col
    b.cx(m_par_col, sign_lane);

    // Stage 2–4: advance q, map, then recover y.
    {
        let pool_map = b.alloc_n(20); // extra logical-AND carries when Stage 1 scratch is all freed!
        let mut full_pool = pool.clone();
        full_pool.extend_from_slice(&pool_map);
        let ez = b.alloc_n(5); // supports emax up to 31
        let tmp = b.alloc();
        let g_and = b.alloc();
        let y_pad = b.alloc_n(b_step);
        let z_pad = b.alloc_n(emax);
        let mut y_ext = Vec::with_capacity(ti + b_step);
        y_ext.extend_from_slice(&y_sl);
        y_ext.extend_from_slice(&y_pad);
        let mut z_ext = Vec::with_capacity(r_sl.len() + emax);
        z_ext.extend_from_slice(&r_sl);
        z_ext.extend_from_slice(&z_pad);

        // Build clean dirty slice of length >= z_ext.len() + 2 (using dirty + unused q_reg if needed)
        let mut map_dirty: Vec<QubitId> = dirty.to_vec();
        if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
            map_dirty.extend_from_slice(&q_reg[ti..]);
        }

        scale_cofactors(b, &q_sl, &c_col, step0_ok, false, &ez, tmp, g_and, c0, h,
                        &full_pool, &map_dirty, None);
        short_mac(b, &q_sl, &y_sl[..tprev.max(1)], &cp, false, c0, h, &full_pool, &map_dirty);
        map_cp_fast_g(b, &z_ext, &q_sl, &y_ext, &c_col, m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
        cofactor_numerator(b, &y_ext, &q_sl, &a_col, m_par_col, step0_ok, c0, h, &full_pool, &map_dirty);
        scale_cofactors(b, &y_ext, &c_col, step0_ok, true, &ez, tmp, g_and, c0, h,
                        &full_pool, &map_dirty, None);

        b.free_n(&z_pad);
        b.free_n(&y_pad);
        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
        b.free_n(&pool_map);
    }
    let t3 = b.tof; let p3 = b.peak;

    // Uncompute step0_ok = [c_col != 0] before Stage 5 erases c_col!
    nz_probe(b, &c_col, step0_ok, None, dirty);
    b.free(step0_ok);

    // Stage 5: Exact in-place reverse Euclid uncomputes (a_col, c_col, m_par_col) to |0>!
    stage5_reverse_euclid_uncompute(b, &q_sl, &y_sl, tprev, b_step, m_lim, &a_col, &c_col, &cp, m_par_col, c0, h, &pool, dirty);
    b.free_n(&cp);
    let t4 = b.tof; let p4 = b.peak;
    if std::env::var("LEHMER_PROF").is_ok() {
        eprintln!(
            "    [PROF tprev={}->{} B={}] S1.0={}T(pk={}) | S1.1={}T(pk={}) | S2-4={}T(pk={}) | S5={}T(pk={})",
            tprev, ti, b_step, t1 - t0, p1, t2 - t1, p2, t3 - t2, p3, t4 - t3, p4
        );
    }
    let _ = p0;

    b.free(m_par_col);
    b.free_n(&c_col);
    b.free_n(&a_col);
    b.free_n(&pool);
    b.free(h);
    b.free(c0);
}

/// Column specification for the tapered-B half-traversal `H`.
#[derive(Clone, Copy, Debug)]
pub struct ColSpec {
    pub tprev: usize,
    pub ti: usize,
    pub b_step: usize,
    pub w: usize,
    pub q0_bits: usize,
    pub m_lim: usize,
    pub emax: usize,
    pub tail: usize,
}

/// Tapered-B 26-column schedule (t = 0 -> 128) keeping peak_Q <= ~735 (with 259-Q passenger live!):
///   - t =   0.. 24: B=8 (3 cols)
///   - t =  24.. 60: B=6 (6 cols)
///   - t =  60..104: B=4 (11 cols)
///   - t = 104..128: B=2 (12 cols? No: 104..116 B=4 (3 cols) + 116..128 B=2 (6 cols)!)
pub fn tapered_schedule_24() -> Vec<ColSpec> {
    let mut v = Vec::new();
    let mut cur = 0usize;
    for _ in 0..3 {
        v.push(ColSpec { tprev: cur, ti: cur + 8, b_step: 8, w: 26, q0_bits: 18, m_lim: 11, emax: 16, tail: 26 });
        cur += 8;
    }
    for _ in 0..6 {
        v.push(ColSpec { tprev: cur, ti: cur + 6, b_step: 6, w: 22, q0_bits: 17, m_lim: 9, emax: 16, tail: 26 });
        cur += 6;
    }
    for _ in 0..13 {
        v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w: 20, q0_bits: 16, m_lim: 6, emax: 16, tail: 26 });
        cur += 4;
    }
    for _ in 0..8 {
        v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w: 16, q0_bits: 15, m_lim: 3, emax: 16, tail: 26 });
        cur += 2;
    }
    assert_eq!(cur, 128);
    v
}

/// Exact self-inverse midpoint involution `SWITCH` at `t_j < 2^{128} <= t_{j+1}`:
///   - Entry: `r_sl = r_j (< 2^{128})`, `y_sl = t_{j-1} (< 2^{128})`, `q_sl = t_j (< 2^{128})`.
///   - Case `delta = 0` (`r_{j-1} >= 2^{128}`): `(r_j, t_{j-1}, t_j) -> (t_j, r_{j+1}, r_j)`.
///   - Case `delta = 1` (`r_{j-1} <  2^{128}`): `(r_j, t_{j-1}, t_j) -> (t_{j-1}, r_j, r_{j-1})`, `sign_lane ^= 1`.
pub fn switch_midpoint(
    b: &mut B,
    ring: &[QubitId],  // len >= 264
    q_reg: &[QubitId], // len >= 128
    q0_bits: usize,
    emax: usize,
    tail: usize,
    sign_lane: QubitId,
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let n_ring = ring.len();
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[n_ring - 1 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();

    let c0 = b.alloc();
    let h = b.alloc();
    let pool = b.alloc_n(16);
    let ez = b.alloc_n(5);
    let tmp = b.alloc();
    let g_and = b.alloc();
    let one = b.alloc();
    let b_sw = b.alloc();

    let y_pad = b.alloc_n(q0_bits);
    let y_v2 = b.alloc_n(emax);
    let mut y_ext = Vec::with_capacity(128 + q0_bits + emax);
    y_ext.extend_from_slice(&y_sl);
    y_ext.extend_from_slice(&y_pad);
    y_ext.extend_from_slice(&y_v2);

    // Step 1 (ALL shots): y_ext <- (p - t_{j-1} * r_j) / t_j = r_{j-1} (< 2^{128 + q0_bits}, y_v2 returns |0>!)
    b.x(one);
    map_cp_fast_g(b, &y_ext, &r_sl, &q_sl, &[one], one, one, emax, tail, &ez, tmp, g_and, c0, h, &pool, dirty);
    b.x(one);
    b.free_n(&y_v2);

    // Step 2: b_sw = [y_pad == 0] (= [r_{j-1} < 2^{128}] = delta, 100% EXACT!)
    {
        let mut ctrls = Vec::with_capacity(q0_bits);
        for &q in &y_pad { b.x(q); ctrls.push(q); }
        mcx_dirty(b, &ctrls, b_sw, dirty);
        for &q in &y_pad { b.x(q); }
    }
    b.cx(b_sw, sign_lane);

    // Step 3A (if b_sw == 0, delta = 0):
    //   div_rem_fixed([y_sl, y_pad], r_sl, q_sw) -> y_sl = r_{j+1}, y_pad returns |0>!
    //   swap(r_sl, q_sl) -> (t_j, r_{j+1}, r_j)
    //   erase q_sw via step0_predict_q0(r_reg = r_sl (t_j), tm1 = y_sl (r_{j+1}), tj = q_sl (r_j), erase=true)!
    {
        let q_sw = b.alloc_n(q0_bits);
        let mut y_div = Vec::with_capacity(128 + q0_bits);
        y_div.extend_from_slice(&y_sl);
        y_div.extend_from_slice(&y_pad);

        b.x(b_sw); // b_sw == 1 now means delta == 0!
        div_rem_fixed(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &pool, dirty);
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        // Free y_pad BEFORE calling step0_predict_q0 to keep peak_Q minimal!
        b.free_n(&y_pad);

        step0_predict_q0(b, &r_sl, &y_sl, &q_sl, 24, &q_sw, Some(b_sw), true, c0, h, &pool[..4], dirty);
        b.x(b_sw); // restore b_sw == delta!
        b.free_n(&q_sw);
    }

    // Step 3B (if b_sw == 1, delta = 1):
    //   Currently holding (r_sl = r_j, y_sl = r_{j-1}, q_sl = t_j).
    //   1. map_cp_fast_g on [q_sl, q_v2]: q_sl <- (p - t_j * r_{j-1}) / r_j = t_{j-1}!
    //   2. Permute (r_j, r_{j-1}, t_{j-1}) -> (t_{j-1}, r_j, r_{j-1}) via 2 cswaps!
    {
        let q_v2 = b.alloc_n(emax);
        let mut q_ext = Vec::with_capacity(128 + emax);
        q_ext.extend_from_slice(&q_sl);
        q_ext.extend_from_slice(&q_v2);
        b.x(one);
        map_cp_fast_g(b, &q_ext, &y_sl, &r_sl, &[one], one, b_sw, emax, tail, &ez, tmp, g_and, c0, h, &pool, dirty);
        b.x(one);
        b.free_n(&q_v2);

        // (r_sl=r_j, y_sl=r_{j-1}, q_sl=t_{j-1}) -> swap(r_sl, q_sl) -> (t_{j-1}, r_{j-1}, r_j)
        // -> swap(y_sl, q_sl) -> (t_{j-1}, r_j, r_{j-1})!
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        cswap_regs(b, b_sw, &y_sl, &q_sl);
    }

    // Step 4: Uncompute b_sw using top-28-bit test `p - A * B < (C << 128)`!
    //   Here (A, B, C) = (r_sl, y_sl, q_sl):
    //     delta=0: (p - t_j * r_{j+1}) / r_j = t_{j+1} >= 2^{128}  => p - A*B >= C << 128
    //     delta=1: (p - t_{j-1} * r_j) / r_{j-1} = t_j < 2^{128}   => p - A*B <  C << 128
    {
        let w_ck = 28usize;
        let guard = 3usize;
        let u_ck = b.alloc_n(w_ck + guard);
        b.begin();
        for &q in &u_ck { b.x(q); }
        top_prod_acc(b, &u_ck, &r_sl, &y_sl, 256 - w_ck - guard, true, c0, h, &pool[..4], dirty);
        let u_rec = b.end();
        b.play(&u_rec, false);
        // b_sw ^= [u_ck[guard..] < q_sl[128 - w_ck..128]] = 1 ^ [u_ck[guard..] >= q_sl[128 - w_ck..128]]
        b.x(b_sw);
        ge_probe(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, dirty);
        b.play(&u_rec, true);
        b.free_n(&u_ck);
    }

    b.free(b_sw);
    b.free(one);
    b.free(g_and);
    b.free(tmp);
    b.free_n(&ez);
    b.free_n(&pool);
    b.free(h);
    b.free(c0);
}

/// Complete Self-Dual Bounded-Overshoot Lehmer 3-of-4 Euclid Inverter:
///   `F = H^{-1} o SWITCH o H : |x>|0> -> |y>|sign_lane>|0>`
/// where `0 < x <= p/2`, `0 < y <= p/2`, and `x * y === (-1)^{sign_lane} (mod p)`!
/// NOTE: `ring[0..256]` holds `x` on entry and `y` on exit; `ring[256..]` is `|0>` on entry and exit.
pub fn f_self_dual_inv(
    b: &mut B,
    ring: &[QubitId], // len >= 264
    sign_lane: QubitId,
    sched: &[ColSpec],
    dirty: &[QubitId],
) {
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut col_recs: Vec<(usize, Vec<super::builder::G>)> = Vec::with_capacity(sched.len());

    // Forward half H: grow q_reg lazily col by col (so early cols have huge free headroom!)
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;
    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 {
            // Init t_1 = 1 in q_reg[0]
            b.x(q_reg[0]);
        }
        b.begin();
        h_col(b, ring, &q_reg, cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim, cs.emax, cs.tail, sign_lane, dirty);
        let rec = b.end();
        b.play(&rec, false);
        col_recs.push((grow, rec));
    }
    b.allow_rec_free = prev_allow;

    // Midpoint self-inverse involution SWITCH at t < 2^{128}
    let last = sched.last().unwrap();
    switch_midpoint(b, ring, &q_reg, 20, last.emax, last.tail, sign_lane, dirty);

    // Inverse half H^{-1}: exact gate-for-gate inverse of every column in reverse order, freeing q_reg lazily!
    for (idx, (grow, rec)) in col_recs.into_iter().enumerate().rev() {
        b.play(&rec, true);
        if idx == 0 {
            // Uncompute t_1 = 1 in q_reg[0]
            b.x(q_reg[0]);
        }
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    assert!(q_reg.is_empty());
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::frogdrop_sched::{p, N};
    use super::super::tests_frogdrop::{run, Rng};

    fn put_n(w: &mut [u64], qs: &[QubitId], shot: usize, v: &N) {
        for (i, &q) in qs.iter().enumerate() {
            if v.bit(i) { w[q.0 as usize] |= 1 << shot } else { w[q.0 as usize] &= !(1 << shot) }
        }
    }
    fn get_n(w: &mut [u64], qs: &[QubitId], shot: usize) -> N {
        let mut v = N::ZERO;
        for (i, &q) in qs.iter().enumerate() {
            if (w[q.0 as usize] >> shot) & 1 == 1 { v |= N::from(1u64) << i; }
        }
        v
    }

    // Check every wire, including borrowed and released scratch, in 64-shot batches.
    fn check_euclid_cases(
        b: &B, dirty: &[QubitId], cases: usize,
        fill: impl Fn(usize, usize, &mut [u64], &mut [u64]),
    ) {
        let mut rng = Rng::new(37);
        for start in (0..cases).step_by(64) {
            let mut input = vec![0; b.width() as usize];
            for q in dirty { input[q.0 as usize] = rng.next(); }
            let mut output = input.clone();
            for shot in 0..64 {
                fill((start + shot) % cases, shot, &mut input, &mut output);
            }
            let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
            assert_eq!(sim.phase, 0, "phase at batch {start}");
            for (i, (&got, want)) in sim.q.iter().zip(output).enumerate() {
                assert_eq!(got, want, "wire {i}, case {}", start + (got ^ want).trailing_zeros() as usize);
            }
        }
    }

    #[test]
    fn exact_transport_division_exhaustive() {
        for (n, w) in [(1, 1), (2, 5), (5, 5), (8, 3)] {
            for inverse in [false, true] {
                let mut b = B::new();
                let word = b.alloc_n(n + w);
                let c = b.alloc_n(w);
                let (en, c0, h) = (b.alloc(), b.alloc(), b.alloc());
                let pool = b.alloc_n(w);
                let dirty = b.alloc_n(n + w + 2);
                b.begin();
                divide_exact_in_place(&mut b, &word, &c, Some(en), c0, h, &pool, &dirty);
                let rec = b.end();
                b.play(&rec, inverse);
                b.flush_dependency();
                check_euclid_cases(&b, &dirty, 1 << (n+w), |i, shot, input, output| {
                    let d = i >> n;
                    let q = i & ((1 << n) - 1);
                    let prod = q * d.max(1);
                    for reg in [&mut *input, &mut *output] {
                        put_n(reg, &c, shot, &N::from(d));
                        put_n(reg, &[en], shot, &N::from(usize::from(d != 0)));
                    }
                    put_n(input, &word, shot, &N::from(if inverse { q } else { prod }));
                    put_n(output, &word, shot, &N::from(if inverse { prod } else { q }));
                });
            }
        }
    }

    #[test]
    fn exact_transport_map_euclid_walks() {
        let one = N::from(1u64);
        let mut rng = Rng::new(20261215);
        for (tprev, w, bank) in [(0, 8, 160), (1, 9, 140), (17, 12, 260),
                                (52, 12, 192), (80, 16, 136), (88, 11, 116)] {
            let ti = tprev + w;
            let mut cases = Vec::new();
            for shot in 0..64 {
                let (mut u, mut v) = (p(), rng.below(255) | one);
                let (mut a, mut d) = (N::ZERO, one);
                while a + (u / v) * d < one << tprev {
                    (a, d) = (d, a + (u / v) * d);
                    (u, v) = (v, u % v);
                }
                let (old_r, old_t, old_prev) = (v, d, a);
                let (mut prev, mut c, mut m) = (one, N::ZERO, 0usize);
                while a + (u / v) * d < one << ti {
                    let digit = u / v;
                    (prev, c) = (c, prev + digit * c);
                    (a, d) = (d, a + digit * d);
                    (u, v) = (v, u % v);
                    m += 1;
                }
                assert!(c < one << w && old_r < one << (256-tprev) && v < one << (256-ti));
                if shot % 4 == 0 {
                    // Force disabled columns, including even divisors.
                    cases.push((v, v, old_t, old_prev, N::ZERO, 0));
                } else {
                    cases.push((old_r, v, d, if m == 0 { old_prev } else { old_t }, c, m));
                }
            }
            for inverse in [false, true] {
                let mut b = B::new();
                let z = b.alloc_n(256 - tprev + 22);
                let q = b.alloc_n(ti);
                let y = b.alloc_n(ti);
                let c = b.alloc_n(w);
                let (par, act, c0, h) = (b.alloc(), b.alloc(), b.alloc(), b.alloc());
                let scratch = b.alloc_n(bank + ti - 22);
                let dirty = b.alloc_n(256);
                b.begin();
                map_column_exact(&mut b, &z, &q, &y, tprev, &c, par, act, c0, h, &scratch, &dirty);
                let rec = b.end();
                b.play(&rec, inverse);
                b.flush_dependency();
                check_euclid_cases(&b, &dirty, cases.len(), |i, shot, input, output| {
                    let (old, new, qv, yv, cv, m) = cases[i];
                    for reg in [&mut *input, &mut *output] {
                        put_n(reg, &q, shot, &qv);
                        put_n(reg, &y, shot, &yv);
                        put_n(reg, &c, shot, &cv);
                        put_n(reg, &[par], shot, &N::from(m & 1));
                        put_n(reg, &[act], shot, &N::from(usize::from(m != 0)));
                    }
                    put_n(input, &z, shot, &if inverse { new } else { old });
                    put_n(output, &z, shot, &if inverse { old } else { new });
                });
            }
        }
    }

    #[test]
    fn euclid_trial_saturation_exact() {
        // Unlike the ordinary caller, deliberately enable overflow and
        // zero divisors. The incomplete remainder must be reversible even
        // on lanes on which it can no longer be used for another digit.
        for (n, dn, m) in [(5, 5, 2), (6, 4, 3), (6, 3, 4), (7, 6, 3), (7, 3, 2)] {
            for (private, unrestored) in [(false, false), (false, true), (true, false), (true, true)] {
                let mut b = B::new();
                let a = b.alloc_n(n);
                let d = b.alloc_n(dn);
                let q = b.alloc_n(m);
                let flags = b.alloc_n(4);
                let pool = b.alloc_n(n + 4);
                let dirty = b.alloc_n(n + 2);
                b.begin();
                if private {
                    private_trial_division(&mut b, &a, &d, &q, !unrestored, flags[1], flags[2], &pool, &dirty);
                } else if unrestored {
                    assert!(fresh_division_unrestored(&mut b, &a, &d, &q, flags[0],
                        flags[3], flags[1], flags[2], &pool, &dirty));
                } else {
                    fresh_division(&mut b, &a, &d, &q, flags[0], flags[1], flags[2], &pool, &dirty);
                }
                let rec = b.end_carry_pair();
                for inverse in [false, true] {
                    b.ops.clear();
                    b.play(&rec, inverse);
                    b.flush_dependency();
                    check_euclid_cases(&b, &dirty, 1 << (n + dn + 1), |i, shot, input, output| {
                        let (before, after) = if inverse { (output, input) } else { (input, output) };
                        let x = i & ((1 << n) - 1);
                        let y = (i >> n) & ((1 << dn) - 1);
                        let en = i >> (n + dn);
                        let max_q = (1 << m) - 1;
                        let enabled = if private { 1 } else { en };
                        let z = enabled * x.checked_div(y).unwrap_or(max_q).min(max_q);
                        let r = x - z * y;
                        let raw = if unrestored {
                            r.wrapping_sub((1 - (z & 1)) * y).wrapping_sub((1 - enabled) << n)
                        } else { r };
                        for w in [&mut *before, &mut *after] {
                            put_n(w, &d, shot, &N::from(y));
                            put_n(w, &flags[..1], shot, &N::from(en));
                        }
                        put_n(before, &a, shot, &N::from(x));
                        put_n(after, &a, shot, &N::from(raw & ((1 << n) - 1)));
                        if !private { put_n(after, &flags[3..], shot, &N::from((raw >> n) & 1)); }
                        put_n(after, &q, shot, &N::from(z));
                    });
                }
            }
        }
    }

    #[test]
    fn euclid_terminal_pair_exact() {
        // Arbitrary accumulator high bit, zero and oversized quotients,
        // nonmonotone cofactors and both directions with dirty spectators.
        for (n, m) in [(3, 2), (4, 2), (4, 3), (5, 4)] {
            let mut b = B::new();
            let acc = b.alloc_n(n + 1);
            let t = b.alloc_n(n);
            let q = b.alloc_n(m);
            let flags = b.alloc_n(3);
            let pool = b.alloc_n(n + 3);
            let dirty = b.alloc_n(n + 5);
            let peak = b.peak;
            b.begin();
            trial_terminal_pair(&mut b, &acc, &t, &q, flags[0], flags[1], flags[2], &pool, &dirty);
            let rec = b.end_carry_pair();
            let mask = (1usize << n) - 1;
            for inverse in [false, true] {
                b.ops.clear();
                b.play(&rec, inverse);
                b.flush_dependency();
                assert_eq!(b.peak, peak);
                check_euclid_cases(&b, &dirty, 1 << (2*n + 1 + m), |i, shot, input, output| {
                    let p = i & (2*mask + 1);
                    let d = (i >> (n + 1)) & mask;
                    let digit = i >> (2*n + 1);
                    let w = p + digit * d;
                    let low = (p + (digit | 1) * d) & mask;
                    let high = w & (mask + 1);
                    let fits = usize::from((w & mask) + d <= mask);
                    let (before, after) = if inverse { (output, input) } else { (input, output) };
                    for state in [&mut *before, &mut *after] {
                        put_n(state, &t, shot, &N::from(d));
                        put_n(state, &q, shot, &N::from(digit));
                    }
                    put_n(before, &acc, shot, &N::from(p));
                    put_n(after, &acc, shot, &N::from(high | low));
                    put_n(after, &flags[..1], shot, &N::from(fits));
                });
            }
        }
    }

    #[test]
    fn delimiter_multiplier_preserves_factor_and_dirty_wires() {
        for kind in 0..3 {
            let mut b = B::new();
            b.peep = false;
            let a = b.alloc_n(128);
            let z = b.alloc_n(143);
            let row = b.alloc();
            let dirty = b.alloc_n(256);
            let gate = match kind {
                0 => None,
                1 => Some(b.alloc()),
                _ => Some(a[127]),
            };
            let mut rng = Rng::new(45488);
            let mut input = vec![0u64; b.width() as usize];
            for v in &dirty { input[v.0 as usize] = rng.next(); }
            let mut want = input.clone();
            for shot in 0..64 {
                let e = shot % 16;
                let av = (rng.below(128-e) | N::from(1u64)) << e;
                let zv = rng.below(128);
                let take = match kind { 0 => true, 1 => shot < 32, _ => av.bit(127) };
                for w in [&mut input, &mut want] {
                    put_n(w, &a, shot, &av);
                    if let Some(bit) = gate {
                        if take { w[bit.0 as usize] |= 1u64 << shot; }
                    }
                }
                put_n(&mut input, &z, shot, &zv);
                put_n(&mut want, &z, shot, &if take { av*zv } else { zv });
            }
            delimiter_mul(&mut b,&z,&a,gate,0,15,row,&dirty);
            b.flush_dependency();
            let sim = run(&b.ops,input.len(),&|w| w.copy_from_slice(&input));
            assert_eq!(sim.phase,0);
            for (i,(&got,&expected)) in sim.q.iter().zip(&want).enumerate() {
                assert_eq!(got,expected,"kind {kind} wire {i} shots {:x}",got^expected);
            }
        }
    }

    #[test]
    fn lehmer_linear_fresh_division() {
        for bits in 2..=5 {
            for room in [1,10] {
                let mut b=B::new();
                let a=b.alloc_n(5);
                let d=b.alloc_n(5);
                let q=b.alloc_n(bits);
                let f=b.alloc_n(3);
                let pool=b.alloc_n(room);
                let dirty=b.alloc_n(16);
                fresh_division(&mut b,&a,&d,&q,f[0],f[1],f[2],&pool,&dirty);
                b.flush_dependency();
                check_euclid_cases(&b,&dirty,2048,|i,shot,input,output| {
                    let (x,y)=(i&31,(i>>5)&31);
                    let en=usize::from(i>=1024 && x < (y<<bits));
                    for (word,val) in [(&a[..],x),(&d,y),(&f[..1],en)] {
                        for w in [&mut *input,&mut *output] { put_n(w,word,shot,&N::from(val)); }
                    }
                    if en!=0 {
                        for bit in &a { output[bit.0 as usize] &= !(1<<shot); }
                        put_n(output,&a,shot,&N::from(x%y));
                        put_n(output,&q,shot,&N::from(x/y));
                    }
                });
            }
        }
    }

    #[test]
    fn lehmer_fresh_division_fit_exhaustive() {
        // Include m below, at and above the width difference. All
        // disabled pairs are legal, including a zero divisor. Equal
        // words also test active saturation, including division by zero.
        for n in 2..=6 {
            for dn in 1..=n {
                for m in 2..=n {
                    let mut b = B::new();
                    let a = b.alloc_n(n);
                    let d = b.alloc_n(dn);
                    let q = b.alloc_n(m);
                    let f = b.alloc_n(3);
                    let pool = b.alloc_n(n + 2);
                    let dirty = b.alloc_n(n + 4);
                    fresh_division_fit(&mut b, &a, &d, &q, f[0], f[1], f[2], &pool, &dirty);
                    b.flush_dependency();
                    let split = (n - dn).min(m);
                    assert_eq!(b.tof as usize, m * dn + 2 * dn - 1 + split + 2);
                    check_euclid_cases(&b, &dirty, 1 << (n + dn + 1), |i, shot, input, output| {
                        let x = i & ((1 << n) - 1);
                        let y = (i >> n) & ((1 << dn) - 1);
                        let active = i >> (n + dn) != 0 && (n == dn || x < y << m);
                        let digit = if active {
                            x.checked_div(y).unwrap_or(usize::MAX).min((1 << m) - 1)
                        } else { 0 };
                        for w in [&mut *input, &mut *output] {
                            put_n(w, &d, shot, &N::from(y));
                            put_n(w, &f[..1], shot, &N::from(usize::from(active)));
                        }
                        put_n(input, &a, shot, &N::from(x));
                        put_n(output, &a, shot, &N::from(x - y * digit));
                        put_n(output, &q, shot, &N::from(digit));
                    });
                }
            }
        }
    }

    #[test]
    fn lehmer_quotient_run_exchange() {
        // All 4-bit pairs and every pattern of three flags. The isolated
        // exchange works even for flags outside the Euclidean support.
        let mut b = B::new();
        let p = b.alloc_n(4);
        let t = b.alloc_n(4);
        let flags = b.alloc_n(3);
        finish_quotient_run(&mut b, &flags, &p, &t);
        b.flush_dependency();
        assert_eq!(b.tof, 4);
        assert_eq!(b.peak, 11);
        check_euclid_cases(&b, &[], 2048, |i, shot, input, output| {
            let (x, y, mask) = (i & 15, (i >> 4) & 15, i >> 8);
            let (u, v) = if mask.count_ones() % 2 == 1 { (y, x) } else { (x, y) };
            for (word, before, after) in [(&p, x, u), (&t, y, v), (&flags, mask, mask)] {
                put_n(input, word, shot, &N::from(before));
                put_n(output, word, shot, &N::from(after));
            }
        });
    }

    #[test]
    fn lehmer_reverse_threshold_matrix() {
        for width in [6usize, 7, 8, 9, 10, 11, 12, 15, 16] {
            let mut b = B::new();
            let u = b.alloc_n(width + 1);
            let v = b.alloc_n(width + 1);
            let a = b.alloc_n(width);
            let c = b.alloc_n(width);
            let cp = b.alloc_n(width);
            let f = b.alloc_n(3);
            let dirty = b.alloc_n(64);
            assert!(stage5_reverse_euclid_multithresh(
                &mut b, &u, &v, 1, width, &a, &c, &cp, f[0], f[1], f[2], &[], &dirty,
            ));
            b.flush_dependency();
            let mask = (1usize << (width + 1)) - 1;
            let count = if width == 6 { 128 * 128 } else { 512 };
            check_euclid_cases(&b, &dirty, count, |i, shot, input, output| {
                let (mut x, mut y) = if width == 6 { (i / 128, i % 128) } else {
                    ((i * 0x94182d) & mask, (i * 0x4110c1) & mask)
                };
                if x < y { std::mem::swap(&mut x, &mut y); }
                for w in [&mut *input, &mut *output] {
                    put_n(w, &u, shot, &N::from(x));
                    put_n(w, &v, shot, &N::from(y));
                }
                let en = usize::from(x >= 2);
                let (mut p, mut t, mut r, mut s, mut par) = (0, en, en, 0, en);
                while y >= 2 {
                    let q = x / y;
                    (x, y) = (y, x % y);
                    (p, t, r, s) = (t, p + q * t, s, r + q * s);
                    par ^= 1;
                }
                for (word, val) in [(&a[..], s), (&c, t), (&cp, p), (&f[..1], par)] {
                    put_n(input, word, shot, &N::from(val));
                }
            });
        }
    }

    #[test]
    fn lehmer_linear_matrix() {
        for reverse in [false,true] {
            for width in [3usize,8,12,16,20,24] {
                let n = width + 2;
                let mut b = B::new();
                let u = b.alloc_n(n);
                let v = b.alloc_n(n);
                let p = b.alloc_n(n);
                let t = b.alloc_n(n);
                let a = b.alloc_n(width);
                let c = b.alloc_n(width);
                let cp = b.alloc_n(width);
                let f = b.alloc_n(4);
                let dirty = b.alloc_n(64);
                let bounds = if reverse { None } else { Some((&p[..], &t[..])) };
                assert!(linear_euclid(&mut b, &u, &v, f[0], bounds, 2, &a, &c, &cp, f[1],
                                      f[2], f[3], &[], &dirty));
                b.flush_dependency();
                let mask = (1usize << n) - 1;
                let size = if width == 3 { 8192 } else { 512 };
                check_euclid_cases(&b, &dirty, size, |i, shot, input, output| {
                    let (mut x, mut y, mut en) = if width == 3 {
                        (i & 31, (i>>5)&31, (i>>10)&1)
                    } else {
                        let mut x = (i.wrapping_mul(0x94182d) ^ (i<<14)) & mask;
                        let mut y = (i.wrapping_mul(0x4110c1) ^ (i<<7)) & mask;
                        if i % 9 == 0 { x = mask; y = 4; }
                        if i % 9 == 1 { x = mask; y = 1; }
                        if i % 9 == 2 { x = mask; y = 0; }
                        if i % 9 == 3 {
                            x = 4; y = 9;
                            while 2*y+x <= mask { (x,y) = (y,2*y+x); }
                        }
                        (x,y,usize::from(i%17 != 0))
                    };
                    if reverse && x < y { std::mem::swap(&mut x, &mut y); }
                    if reverse && x < 4 { en=0; }
                    let (mut low,mut high) = [(0,4),(1,4),(2,7),(3,17)][(i >> 11)&3];
                    for (word,val) in [(&u[..],x),(&v,y),(&p,low),(&t,high),(&f[..1],en)] {
                        for w in [&mut *input,&mut *output] { put_n(w,word,shot,&N::from(val)); }
                    }
                    let (mut a0,mut c0,mut b0,mut d0,mut sign) = (0,en,en,0,en);
                    while en!=0 && y>0 && x>=y {
                        let q=x/y;
                        if reverse && y<4 || !reverse && low+q*high>mask { break; }
                        if !reverse { (low,high)=(high,low+q*high); }
                        (x,y)=(y,x%y);
                        (a0,c0,b0,d0)=(c0,a0+q*c0,d0,b0+q*d0);
                        sign ^= 1;
                    }
                    if reverse { std::mem::swap(&mut a0,&mut d0); }
                    for (word,val) in [(&a[..],a0),(&c,c0),(&cp,d0),(&f[1..2],sign)] {
                        put_n(output,word,shot,&N::from(val));
                    }
                });
            }
        }
    }

    #[test]
    fn lehmer_stage2c_reverse_fused_digit() {
        for carry in [false, true] {
            for bits in [2usize, 3, 4] {
                let mut b = B::new();
                let w = b.alloc_n(7);
                let v = b.alloc_n(4);
                let e = b.alloc_n(bits);
                let out = b.alloc_n(w.len());
                let copy = b.alloc_n(bits);
                let f = b.alloc_n(5);
                let pool = b.alloc_n(12);
                let dirty = b.alloc_n(20);
                b.begin();
                reverse_payload_digit(&mut b, &w, &v, &e, f[0], carry, f[1], f[2], f[3], f[4], &pool, &dirty);
                let rec = b.end();
                b.play(&rec, false);
                for (&src, &dst) in w.iter().zip(&out) { b.ccx(f[0], src, dst); }
                for (&src, &dst) in e.iter().zip(&copy) { b.cx(src, dst); }
                b.play(&rec, true);
                b.flush_dependency();
                let mut cases = Vec::new();
                for d in 1..16i64 {
                    for z in -63..64 {
                        for run in [0,1] {
                            if run == 0 || z < d << bits { cases.push((z,d,run)); }
                        }
                    }
                }
                check_euclid_cases(&b, &dirty, cases.len(), |i, shot, input, output| {
                    let (z,d,run) = cases[i];
                    let q = run * (z / d).max(0);
                    let next = run * (!(z-q*d) + d + i64::from(carry));
                    for (word,val) in [(&w[..],z&127),(&v,d),(&f[..1],run)] {
                        for buf in [&mut *input, &mut *output] { put_n(buf,word,shot,&N::from(val as u64)); }
                    }
                    put_n(output,&copy,shot,&N::from(q as u64));
                    put_n(output,&out,shot,&N::from((next & 127) as u64));
                });
            }
        }
    }

    #[test]
    fn lehmer_stage2c_direct_cofactors() {
        // Generate every small continued-fraction prefix independently.
        // The scalar transition is (y,q) -> (q,y+d*q), with no division.
        let mut cases = Vec::new();
        for y in 0..8usize {
            for q in 8..16usize {
                cases.push((y,q,0,0,0,0,0,y,q));
                let mut states = vec![(0,1,1,0,1,y,q)];
                while let Some((a,c,ap,cp,par,u,v)) = states.pop() {
                    cases.push((y,q,a,c,cp,par,1,u,v));
                    for d in 1..=(15-a)/c {
                        states.push((c,a+d*c,cp,ap+d*cp,par^1,v,u+d*v));
                    }
                }
            }
        }
        for size in [2, 64] {
            for inverse in [false, true] {
                let mut b = B::new();
                // Both coefficients can reach 15, so 15*15 + 14*7 needs nine bits.
                let q = b.alloc_n(9);
                let y = b.alloc_n(13);
                let c = b.alloc_n(4);
                let a = b.alloc_n(4);
                let cp = b.alloc_n(4);
                let flags = b.alloc_n(6);
                let (par,act,c0,h,t,g) = (flags[0],flags[1],flags[2],flags[3],flags[4],flags[5]);
                let ez = b.alloc_n(5);
                let pool = b.alloc_n(size);
                let dirty = b.alloc_n(32);
                b.begin();
                scale_cofactors(&mut b, &q, &c, act, false, &ez, t, g, c0, h, &pool, &dirty, None);
                short_mac(&mut b, &q, &y[..3], &cp, false, c0, h, &pool, &dirty);
                cofactor_numerator(&mut b, &y, &q, &a, par, act, c0, h, &pool, &dirty);
                scale_cofactors(&mut b, &y, &c, act, true, &ez, t, g, c0, h, &pool, &dirty, None);
                let rec = b.end();
                b.play(&rec,inverse);
                b.flush_dependency();
                check_euclid_cases(&b, &dirty, cases.len(), |i, shot, input, output| {
                    let (x,z,aa,cc,k,p,en,u,v) = cases[i];
                    for (bits,value) in [(&a[..],aa),(&c,cc),(&cp,k),(&[par],p),(&[act],en)] {
                        for w in [&mut *input,&mut *output] { put_n(w,bits,shot,&N::from(value)); }
                    }
                    for (bits,old,new) in [(&y,x,u),(&q,z,v)] {
                        put_n(input,bits,shot,&N::from(if inverse {new} else {old}));
                        put_n(output,bits,shot,&N::from(if inverse {old} else {new}));
                    }
                });
            }
        }
    }

    #[test]
    fn lehmer_transport_short_mac() {
        for (n, m, scratch) in [(5, 2, 1), (5, 3, 8), (6, 4, 0), (6, 5, 12), (7, 7, 8)] {
            for sub in [false, true] {
                let mut b = B::new();
                let acc = b.alloc_n(n);
                let x = b.alloc_n(4);
                let factor = b.alloc_n(m);
                let c0 = b.alloc();
                let h = b.alloc();
                let pool = b.alloc_n(scratch);
                let dirty = b.alloc_n(12);
                short_mac(&mut b, &acc, &x, &factor, sub, c0, h, &pool, &dirty);
                b.flush_dependency();
                let mask = (1 << n) - 1;
                check_euclid_cases(&b, &dirty, 1 << (n + 4 + m), |i, shot, input, output| {
                    let (a, v, f) = (i & mask, (i >> n) & 15, i >> (n + 4));
                    for w in [&mut *input, &mut *output] {
                        put_n(w, &x, shot, &N::from(v));
                        put_n(w, &factor, shot, &N::from(f));
                    }
                    put_n(input, &acc, shot, &N::from(a));
                    let z = if sub { a.wrapping_sub(v*f) } else { a + v*f };
                    put_n(output, &acc, shot, &N::from(z & mask));
                });
            }
        }
    }

    #[test]
    fn lehmer_transport_determinant_bound() {
        // Exhaust reachable digit strings up to six bits. Each state
        // carries the untruncated coefficients and the signed determinant.
        let mut states = vec![(0i64, 1i64, 0i64, 0i64)];
        while let Some((a, c, x, y)) = states.pop() {
            let k = x*a - y*c;
            assert!((-a..=c).contains(&k));
            for q in 1..=(63-a)/c {
                for e in 0..=q {
                    let (na, nc, nx, ny) = (c, a + q*c, y + q*x + e, x);
                    let nk = nx*na - ny*nc;
                    assert_eq!(nk, e*c - k);
                    assert_eq!((nk << 57) >> 57, nk);
                    states.push((na, nc, nx, ny));
                }
            }
        }
    }

    #[test]
    fn lehmer_trial_shared_inputs() {
        for fused in [false, true] { check_shared_inputs(fused); }
    }

    fn check_shared_inputs(fused: bool) {
        // Independent scalar model of the signed rows and their truncation.
        let product = |a: i64, d: i64, n: usize, shift: usize| {
            let mut p = ((a << n) >> (shift + 1)) - (a >> (shift + 1));
            for k in 0..n {
                p += (2 * ((d >> k) & 1) - 1) * ((a << k) >> (shift + 1));
            }
            p
        };
        for retained in [false, true] {
            for q_bits in [6, 8] {
                for inverse in [false, true] {
                    let mut b = B::new();
                    let r = b.alloc_n(7);
                    let d = b.alloc_n(7);
                    let dw = b.alloc_n(7);
                    let t = b.alloc_n(4);
                    let q = b.alloc_n(q_bits);
                    let g = b.alloc();
                    let u = b.alloc_n(7);
                    let v = b.alloc_n(5);
                    let low = b.alloc_n(if retained { 5 } else { 0 });
                    let c0 = b.alloc();
                    let h = b.alloc();
                    let dirty = b.alloc_n(20);
                    // Force a two-bit split in the narrow staged test.
                    // Eleven normalization wires leave one free pad bit.
                    let split = !fused && !retained && crate::point_add::lehmer_pl::narrow_staged();
                    if split {
                        b.alloc_n(crate::point_add::lehmer_pl::lehmer_q_cap() - b.live as usize - 12);
                    }
                    prepare_prediction_inputs(&mut b, &r, &t, &q, 4, 3, g, &u, &v, &low,
                                              fused.then_some((&d[..], &dw[..])), inverse, c0, h, &[], &dirty);
                    if split {
                        assert_eq!(b.peak as usize, crate::point_add::lehmer_pl::lehmer_q_cap());
                    }
                    b.flush_dependency();
                    check_euclid_cases(&b, &dirty, 4096, |i, shot, input, output| {
                        let (x, y, gate) = (i & 127, (i >> 7) & 15, i >> 11);
                        let z = (i * 137 + (i >> 4)) & ((1 << q_bits) - 1);
                        let payload = (i * 73 + (i >> 3)) % (x + 1);
                        for (qs, val) in [(&r[..], x), (&d, payload), (&t, y), (&q, z), (&[g], gate)] {
                            for w in [&mut *input, &mut *output] { put_n(w, qs, shot, &N::from(val)); }
                        }
                        let sr = gate * (6 - (x | 1).ilog2() as usize);
                        let st = gate * (3 - (y | 1).ilog2() as usize);
                        let xr = (x << sr) as i64;
                        let tu = product(xr, (y << st) as i64, 4, 4);
                        let tv = if q_bits == 8 { product(z as i64, xr, 7, 1) }
                                 else { product(xr, z as i64, 6, 1) };
                        let flipped = !tv as usize & 1023;
                        let rotated = ((flipped >> 2) as u8).rotate_left(st as u32) as usize;
                        let v_full = (rotated << 2) | (flipped & 3);
                        let w = if inverse { input } else { output };
                        if fused {
                            let td = product((payload << sr) as i64, (y << st) as i64, 4, 4);
                            put_n(w, &dw, shot, &N::from((td & 127) as u64));
                        }
                        put_n(w, &u, shot, &N::from((tu & 127) as u64));
                        put_n(w, &v, shot, &N::from(v_full >> 5));
                        put_n(w, &low, shot, &N::from(v_full & 31));
                    });
                }
            }
        }
    }

    #[test]
    fn lehmer_stage2b_joint_trial() {
        // Compare both history choices against an integer recurrence.
        // Include a rejected first digit, exact division and a rejection
        // after a non-empty prefix. The payload starts at most u.
        for tape in [false, true] {
            let mut b = B::new();
            let u = b.alloc_n(5);
            let v = b.alloc_n(5);
            let dw = b.alloc_n(5);
            let prev = b.alloc_n(5);
            let cur = b.alloc_n(5);
            let g = b.alloc();
            let a = b.alloc_n(3);
            let c = b.alloc_n(3);
            let cp = b.alloc_n(3);
            let pa = b.alloc_n(3);
            let pb = b.alloc_n(3);
            let par = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let dirty = b.alloc_n(24);
            predict_trial(&mut b, &u, &v, &prev, &cur, g, 4, &a, &c, &cp, par,
                          c0, h, &[], &dirty, Some((&dw, &pa, &pb)), tape);
            b.flush_dependency();
            let cofactors = [(0, 4), (1, 4), (2, 7), (3, 17)];
            check_euclid_cases(&b, &dirty, 2048 * 4 * cofactors.len(), |i, shot, input, output| {
                let (mut x, mut y, enabled) = (i & 31, (i >> 5) & 31, (i >> 10) & 1);
                let mut z = [0, x, x / 2, x.saturating_sub(1)][(i >> 11) & 3];
                let (mut p, mut t) = cofactors[i >> 13];
                for (qs, val) in [(&u[..], x), (&v, y), (&dw, z), (&prev, p), (&cur, t), (&[g], enabled)] {
                    for w in [&mut *input, &mut *output] { put_n(w, qs, shot, &N::from(val)); }
                }
                let (mut left, mut right, mut parity) = (0, enabled, enabled);
                let (mut ap, mut cp_ref) = (enabled, 0);
                let (mut aa, mut bb) = (0, 0);
                for _ in 0..4 {
                    if enabled == 0 || y == 0 || x < y { break; }
                    let q = x / y;
                    if p + q * t >= 32 { break; }
                    (aa, bb) = (bb + q * aa + z / y, aa);
                    z %= y;
                    (x, y) = (y, x % y);
                    (p, t) = (t, p + q * t);
                    (left, right) = (right, left + q * right);
                    (ap, cp_ref) = (cp_ref, ap + q * cp_ref);
                    parity ^= 1;
                }
                for (qs, val) in [(&a[..], left), (&c, right), (&cp, cp_ref), (&pa, aa), (&pb, bb), (&[par], parity)] {
                    put_n(output, qs, shot, &N::from(val));
                }
            });
        }
    }

    #[test]
    fn lehmer_stage2b_multithresh_exact() {
        // Exhaustively verify `predict_trial_multithresh` across 2-block (`B=6,8`) and 3-block (`B=9`)
        // partitions, BOTH full-taped and hybrid-taped, and BOTH `INV` (no payload) and `PL` (payload).
        for &(width, with_pl, force_mode) in &[
            (6usize, false, 0u8),
            (6, true, 1),
            (8, false, 0),
            (8, false, 1),
            (8, false, 2),
            (8, true, 2),
            (9, false, 0),
            (9, false, 1),
            (9, false, 2),
        ] {
            let n = width + 4;
            let th_len = width + 2; // tprev = 2 => Tprev = 4, Tcol = 1 << th_len
            let t_col = 1usize << th_len;
            let u_mask = (1usize << n) - 1;
            let mut b = B::new();
            let u = b.alloc_n(n);
            let v = b.alloc_n(n);
            let dw = b.alloc_n(if with_pl { n } else { 0 });
            let prev = b.alloc_n(th_len);
            let cur = b.alloc_n(th_len);
            let g = b.alloc();
            let a = b.alloc_n(width);
            let c = b.alloc_n(width);
            let cp = b.alloc_n(width);
            let pa = b.alloc_n(if with_pl { width } else { 0 });
            let pb = b.alloc_n(if with_pl { width } else { 0 });
            let par = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let dirty = b.alloc_n(28);
            let ok_run = predict_trial_multithresh(
                &mut b, &u, &v, &prev, &cur, g, &a, &c, &cp, par, c0, h, &[], &dirty,
                with_pl.then_some((&dw[..], &pa[..], &pb[..])), true, false, force_mode, None,
            );
            assert!(ok_run, "predict_trial_multithresh did not fire for B={width} pl={with_pl} mode={force_mode}");
            b.flush_dependency();
            let cofactors = [(0usize, 4usize), (1, 4), (2, 7), (3, 19), (1, 67)];
            check_euclid_cases(&b, &dirty, 512, |i, shot, input, output| {
                let mut st = (i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15) ^ ((width as u64) << 17);
                let mut next = || -> usize {
                    st ^= st >> 12;
                    st ^= st << 25;
                    st ^= st >> 27;
                    st.wrapping_mul(0x2545f4914f6cdd1d) as usize
                };
                let enabled = usize::from(i % 8 != 0);
                let (mut x, mut y) = match i % 16 {
                    1 => (next() & u_mask, 0), // v == 0
                    2 => { let v0 = (next() & u_mask).max(1); (v0.saturating_sub(1), v0) } // u < v (q=0)
                    3 => { let v0 = (next() & 7).max(1); ((v0 * ((1 << (width - 1)) + 3)) & u_mask, v0) } // big jump crossing sub-blocks
                    4 => { // Fibonacci worst-case q=1 chain (hits eq1: q_0 == 1!)
                        let mut f0 = 1usize; let mut f1 = 1usize;
                        while f0 + f1 <= u_mask { let f2 = f0 + f1; f0 = f1; f1 = f2; }
                        (f1, f0)
                    }
                    _ => {
                        let xv = (next() & u_mask).max(1);
                        let yv = if i % 5 == 0 { (next() & 15).max(1) } else { (next() % xv).max(1) };
                        (xv, yv)
                    }
                };
                let mut z = if with_pl {
                    match i % 4 { 0 => 0, 1 => x, 2 => x / 2, _ => next() % (x + 1) }
                } else { 0 };
                let (mut p, mut t) = cofactors[i % cofactors.len()];
                for (qs, val) in [(&u[..], x), (&v, y), (&prev, p), (&cur, t), (&[g], enabled)] {
                    for w in [&mut *input, &mut *output] { put_n(w, qs, shot, &N::from(val)); }
                }
                if with_pl {
                    for w in [&mut *input, &mut *output] { put_n(w, &dw, shot, &N::from(z)); }
                }
                let (mut left, mut right, mut parity) = (0usize, enabled, enabled);
                let (mut ap, mut cp_ref) = (enabled, 0usize);
                let (mut aa, mut bb) = (0usize, 0usize);
                loop {
                    if enabled == 0 || y == 0 || x < y { break; }
                    let q = x / y;
                    if p + q * t >= t_col { break; }
                    if with_pl {
                        (aa, bb) = (bb + q * aa + z / y, aa);
                        z %= y;
                    }
                    (x, y) = (y, x % y);
                    (p, t) = (t, p + q * t);
                    (left, right) = (right, left + q * right);
                    (ap, cp_ref) = (cp_ref, ap + q * cp_ref);
                    parity ^= 1;
                }
                for (qs, val) in [(&a[..], left), (&c, right), (&cp, cp_ref), (&[par], parity)] {
                    put_n(output, qs, shot, &N::from(val));
                }
                if with_pl {
                    for (qs, val) in [(&pa[..], aa), (&pb, bb)] {
                        put_n(output, qs, shot, &N::from(val));
                    }
                }
            });
        }
    }

    #[test]
    fn staged_signed_row_pair() {
        if !super::super::lehmer_pl::slim_staged() { return; }
        for inverse in [false, true] {
            let mut b = B::new();
            b.stage_words = true;
            let x = b.alloc_n(16);
            let y = b.alloc_n(11);
            let (sign, cin, c, tmp) = (b.alloc(), b.alloc(), b.alloc(), b.alloc());
            let copy = b.alloc_n(16);
            let dirty = b.alloc_n(40);
            b.begin();
            signed_row_sum(&mut b, sign, cin, &x[..11], &y, &x[11..], c, &[tmp], &dirty);
            let row = b.end();
            assert!(row.iter().any(|g| matches!(g, super::super::builder::G::MapSum(..))));
            b.begin();
            b.play(&row, inverse);
            b.play(&row, !inverse);
            b.play(&row, inverse);
            let pair = b.play_staged_pair(false);
            for (&src, &dst) in x.iter().zip(&copy) { b.cx(src, dst); }
            b.undo_staged_pair(pair);
            b.flush_dependency();
            for op in &b.ops { op.try_validate().unwrap(); }
            check_euclid_cases(&b, &dirty, 512, |idx, lane, input, output| {
                let (u, v, s, carry) = ((idx * 7919) & 65535, (idx * 179) & 2047, idx % 2, idx / 2 % 2);
                for reg in [&mut *input, &mut *output] {
                    for (bits, n) in [(&x[..],u), (&y[..],v), (&[sign],s), (&[cin],carry)] {
                        put_n(reg, bits, lane, &N::from(n));
                    }
                }
                let z = if inverse ^ (s != 0) { u.wrapping_sub(v+carry) } else { u+v+carry };
                put_n(output, &copy, lane, &N::from(z & 65535));
            });
        }
    }

    #[test]
    fn narrow_product_rows() {
        use super::super::lehmer_pl::{lehmer_q_cap, slim_staged};
        if !slim_staged() {
            return;
        }
        // Sum floor(A*2^k/2^(s+1)) with signed binary digits of D
        // and the leading correction. The products fit a scalar u128.
        fn signed(a: u128, d: u128, m: usize, s: usize) -> u128 {
            let mut sum = a >> (s + 1 - m);
            for k in 0..m {
                let row = a >> (s + 1 - k);
                if (d >> k) & 1 == 1 {
                    sum += row;
                } else {
                    sum -= row;
                }
            }
            sum - (a >> (s + 1))
        }
        let (w, n, lt) = (31usize, 64usize, 21usize);
        for room in [13usize, 40] {
            let mut b = B::new();
            let (r, t, q) = (b.alloc_n(59), b.alloc_n(57), b.alloc_n(n + 6));
            let (ok, c, h) = (b.alloc(), b.alloc(), b.alloc());
            let (u, v) = (b.alloc_n(w), b.alloc_n(w));
            let dirty = b.alloc_n(lehmer_q_cap() - b.live as usize - room);
            narrow_products(&mut b, &r, &t, &q, n, lt, ok, &u, &v, c, h, &dirty);
            b.flush_dependency();
            assert!(b.peak as usize <= lehmer_q_cap());
            check_euclid_cases(&b, &dirty, 27 * 22 * 2, |idx, lane, input, output| {
                let gate = idx % 2;
                let sr = idx / 2 % 27;
                let st = idx / 54;
                let seed = (idx as u128 + 1) * 0x9e3779b97f4a7c15;
                let x = ((1u128 << 58) | (seed % (1 << 58))) >> sr;
                let y = ((1u128 << 56) | ((seed * 37) % (1 << 56))) >> st;
                let z = (seed * 117) % (1 << 70);
                for reg in [&mut *input, &mut *output] {
                    for (bits, value) in [(&r[..], x), (&t[..], y), (&q[..], z), (&[ok], gate as u128)] {
                        put_n(reg, bits, lane, &N::from(value));
                    }
                }
                let xn = x << (sr * gate);
                let yn = y << (st * gate);
                let zn = z << (st * gate);
                let a = signed(xn, yn, t.len(), r.len() + t.len() - w - 2);
                let d = signed(zn, xn, r.len(), r.len() + n - w - 2);
                put_n(output, &u, lane, &N::from(a >> 2));
                put_n(output, &v, lane, &N::from(!(d >> 2)));
            });
        }
    }

    // Pin the normalized predictor independently of the schedule DP.
    // The exact digit prefix is [3,2,1,4,1]. At w=30 the rounded
    // ratio instead rejects the final unit digit and leaves c=47.
    #[test]
    fn shot_5552_normalized_matrix() {
        use super::super::lehmer_pl::{lehmer_q_cap, slim_staged, set_lehmer_q_cap};
        if !slim_staged() { return; }
        let cap = lehmer_q_cap();
        set_lehmer_q_cap(723);
        let mut b = B::new();
        let r = b.alloc_n(161);
        let mut prev = b.alloc_n(95);
        let dirty = b.alloc_n(256);
        let _sign = b.alloc();
        let cur = b.alloc_n(101);
        let (c0, h, ok) = (b.alloc(), b.alloc(), b.alloc());
        prev.extend(b.alloc_n(6));
        let (a, c, parity, cp) = (b.alloc_n(6), b.alloc_n(6), b.alloc(), b.alloc_n(6));
        b.allow_rec_free = true;
        b.stage_words = true;
        b.begin();
        substep11_predict_for_map(&mut b, &r, &prev, &cur, 95, 101, 6, 30, 9,
            ok, &a, &c, &cp, parity, c0, h, &[], &dirty);
        let trial = b.end();
        b.play(&trial, false);
        b.flush_dependency();
        set_lehmer_q_cap(cap);
        assert!(b.peak <= 723);
        let rem = N::from_str_radix("1d1b09b19fc90110686b62a2497029d79c2e5cce1", 16).unwrap();
        check_euclid_cases(&b, &dirty, 64, |_, shot, input, output| {
            for word in [&mut *input, &mut *output] {
                put_n(word, &r, shot, &rem);
                put_n(word, &prev, shot, &N::from(0x2b81297237d1f2c952cb200u128));
                put_n(word, &cur, shot, &N::from(0x8beb1a4dcad05a7855c7ef0fu128));
                put_n(word, &[ok], shot, &N::from(1));
            }
            put_n(output, &a, shot, &N::from(47));
            put_n(output, &c, shot, &N::from(57));
            put_n(output, &cp, shot, &N::from(17));
        });
    }

    // Check both the two-range and the per-bit restarts, including a
    // final suffix counter that wraps on the last accepted unit digit.
    #[test]
    fn narrow_restart_thresholds() {
        use super::super::lehmer_pl::{lehmer_q_cap, m_lim_for_b, set_lehmer_q_cap};
        let cap = lehmer_q_cap();
        for width in 3..=9 {
            let min = width + (usize::BITS - m_lim_for_b(width - 1).leading_zeros()) as usize + 5;
            for bank in [min, min + 3, min + 8, 64] {
                let mut b = B::new();
                let (u, v) = (b.alloc_n(2 * width), b.alloc_n(2 * width));
                let n = width + 2;
                let (p, t) = (b.alloc_n(n), b.alloc_n(n));
                let (a, c) = (b.alloc_n(width), b.alloc_n(width));
                let (g, par, c0, h) = (b.alloc(), b.alloc(), b.alloc(), b.alloc());
                let dirty = b.alloc_n(32);
                set_lehmer_q_cap(b.live as usize + bank);
                b.allow_rec_free = true;
                b.stage_words = true;
                b.begin();
                assert!(direct_trial(&mut b, &u, &v, &p, &t, g, &a, &c, par, c0, h, &dirty, true));
                let trial = b.end();
                b.play(&trial, false);
                b.flush_dependency();
                assert_eq!(b.peak as usize, lehmer_q_cap());
                set_lehmer_q_cap(cap);
                check_euclid_cases(&b, &dirty, 8192, |i, shot, input, output| {
                    let (mut x, mut y) = (i & 63, (i >> 6) & 63);
                    let enabled = (i >> 12) & 1;
                    if x < y { std::mem::swap(&mut x, &mut y); }
                    let mut prev = (i ^ (i >> 4)) & 3;
                    let mut cur = 4 + ((i * 31 + i / 33) % ((1 << n) - 4));
                    for (word, value) in [(&u[..], x), (&v, y), (&p, prev), (&t, cur), (&[g], enabled)] {
                        for w in [&mut *input, &mut *output] { put_n(w, word, shot, &N::from(value)); }
                    }
                    let (mut left, mut right, mut sign) = (0, enabled, enabled);
                    while enabled != 0 && y > 0 {
                        let q = x / y;
                        if prev + q * cur >= 1 << n { break; }
                        (x, y) = (y, x % y);
                        (prev, cur) = (cur, prev + q * cur);
                        (left, right) = (right, left + q * right);
                        sign ^= 1;
                    }
                    put_n(output, &a, shot, &N::from(left));
                    put_n(output, &c, shot, &N::from(right));
                    put_n(output, &[par], shot, &N::from(sign));
                });
            }
        }
    }

    #[test]
    fn lehmer_trial_denominators() {
        // All five-bit ratios, including v=0, saturation, exact division,
        // equal first denominators, and a rejected digit followed by idle steps.
        for scarce in [false, true] {
            let mut b = B::new();
            let u = b.alloc_n(5);
            let v = b.alloc_n(5);
            let prev = b.alloc_n(5);
            let cur = b.alloc_n(5);
            let g = b.alloc();
            let a = b.alloc_n(3);
            let c = b.alloc_n(3);
            let par = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let dirty = b.alloc_n(20);
            if scarce {
                // Leave one clean wire after the four steps, cp and 6B+1 scratch.
                let cap = super::super::lehmer_pl::lehmer_q_cap();
                b.alloc_n(cap.saturating_sub(b.live as usize + 4 + 22 + 1));
            }
            let cp = b.alloc_n(3);
            predict_denominators(&mut b, &u, &v, &prev, &cur, g, 4, &a, &c, &cp, par, c0, h, &[], &dirty);
            b.flush_dependency();
            let cofactors = [(0, 4), (1, 4), (2, 7), (3, 17)];
            check_euclid_cases(&b, &dirty, 2048 * cofactors.len(), |i, shot, input, output| {
                let (mut x, mut y, enabled) = (i & 31, (i >> 5) & 31, (i >> 10) & 1);
                let (mut p, mut t) = cofactors[i >> 11];
                for (qs, val) in [(&u[..], x), (&v, y), (&prev, p), (&cur, t), (&[g], enabled)] {
                    for w in [&mut *input, &mut *output] { put_n(w, qs, shot, &N::from(val)); }
                }
                let (mut left, mut right, mut parity) = (0, enabled, enabled);
                let (mut ap, mut cp_ref) = (enabled, 0);
                for _ in 0..4 {
                    if enabled == 0 || y == 0 || x < y { break; }
                    let q = x / y;
                    if p + q * t >= 32 { break; }
                    (x, y) = (y, x % y);
                    (p, t) = (t, p + q * t);
                    (left, right) = (right, left + q * right);
                    (ap, cp_ref) = (cp_ref, ap + q * cp_ref);
                    parity ^= 1;
                }
                put_n(output, &a, shot, &N::from(left));
                put_n(output, &c, shot, &N::from(right));
                put_n(output, &cp, shot, &N::from(cp_ref));
                put_n(output, &[par], shot, &N::from(parity));
            });
        }
    }

    #[test]
    fn lehmer_trial_bezout_coefficients() {
        let mut b = B::new();
        let a = b.alloc_n(5);
        let c = b.alloc_n(5);
        let bp = b.alloc_n(5);
        let dp = b.alloc_n(5);
        let par = b.alloc();
        let g = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let dirty = b.alloc_n(20);
        uncompute_ac_from_bd(&mut b, &a, &c, &bp, &dp, par, g, 8, c0, h, &[], &dirty);
        b.flush_dependency();
        // Enumerate both determinant signs independently of the Euclid recurrence.
        let mut cases = vec![(0, 0, 0, 0, 0, 0), (0, 1, 0, 1, 1, 0), (1, 1, 1, 1, 0, 1)];
        for d in 2..32usize {
            for x in 1..d {
                for parity in 0..=1 {
                    for z in 1..d {
                        let prod = x * z + 1 - 2 * parity;
                        if prod % d == 0 { cases.push((x, d, parity, 1, prod / d, z)); }
                    }
                }
            }
        }
        check_euclid_cases(&b, &dirty, cases.len(), |i, shot, input, output| {
            let (x, d, parity, active, y, z) = cases[i];
            for (qs, val) in [(&bp[..], x), (&dp, d), (&[par], parity), (&[g], active)] {
                for w in [&mut *input, &mut *output] { put_n(w, qs, shot, &N::from(val)); }
            }
            put_n(input, &a, shot, &N::from(y));
            put_n(input, &c, shot, &N::from(z));
        });
    }

    #[test]
    fn lehmer_direct_ac_and_defer_cp_gate() {
        // 1. Test uncompute_ac_from_bd on bw=9 and bw=12 in BOTH taped and untaped (scarce) modes!
        for &(bw, ml, scarce) in &[(9usize, 13usize, false), (9, 13, true), (12, 17, false), (12, 17, true)] {
            let mut b = B::new();
            let c = b.alloc_n(bw);
            let bp = b.alloc_n(bw);
            let dp = b.alloc_n(bw);
            let par = b.alloc();
            let g = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let dirty = b.alloc_n(32);
            let pad = if scarce {
                let cap = super::super::lehmer_pl::lehmer_q_cap();
                b.alloc_n(cap.saturating_sub(b.live as usize + 7 * bw + ml + 14))
            } else { vec![] };
            uncompute_ac_from_bd(&mut b, &[], &c, &bp, &dp, par, g, ml, c0, h, &[], &dirty);
            b.free_n(&pad);
            b.flush_dependency();
            let mut cases = vec![(0usize, 0usize, 0usize, 0usize, 0usize), (0, 1, 0, 1, 0), (1, 1, 1, 1, 1)];
            let mut st = 0x1234_5678_9abc_def1u64 ^ ((bw as u64) << 8) ^ u64::from(scarce);
            let mut next = || -> usize {
                st ^= st >> 12; st ^= st << 25; st ^= st >> 27;
                st.wrapping_mul(0x2545f4914f6cdd1d) as usize
            };
            let max_v = (1usize << bw) - 1;
            // Include Fibonacci worst-case pairs & b=1 & b=d-1
            let specials = [(1, 2), (1, max_v), (max_v - 1, max_v), (233.min(max_v - 1), 377.min(max_v))];
            for &(x, d) in &specials {
                for parity in 0..=1 {
                    let mut u = d; let mut v = x; let mut p0 = 0usize; let mut p1 = 1usize; let mut step = 0usize;
                    while v > 0 { let q = u / v; let r = u % v; u = v; v = r; let np = p0 + q * p1; p0 = p1; p1 = np; step ^= 1; }
                    if u == 1 {
                        let z = if step == parity { p0 } else { d - p0 };
                        cases.push((x, d, parity, 1, z));
                    }
                }
            }
            while cases.len() < 256 {
                let d = 2 + (next() % (max_v - 1));
                let x = 1 + (next() % (d - 1));
                let mut u = d; let mut v = x; let mut p0 = 0usize; let mut p1 = 1usize; let mut step = 0usize;
                while v > 0 { let q = u / v; let r = u % v; u = v; v = r; let np = p0 + q * p1; p0 = p1; p1 = np; step ^= 1; }
                if u != 1 { continue; }
                let parity = next() & 1;
                let z = if step == parity { p0 } else { d - p0 };
                cases.push((x, d, parity, 1, z));
            }
            check_euclid_cases(&b, &dirty, cases.len(), |i, shot, input, output| {
                let (x, d, parity, active, z) = cases[i];
                for (qs, val) in [(&bp[..], x), (&dp, d), (&[par], parity), (&[g], active)] {
                    for w in [&mut *input, &mut *output] { put_n(w, qs, shot, &N::from(val)); }
                }
                put_n(output, &c, shot, &N::from(z));
            });
            eprintln!("uncompute_ac_from_bd bw={bw} scarce={scarce}: PASS {}/{}", cases.len(), cases.len());
        }
        // 2. Test predict_trial_multithresh with direct_ac + cp=&[] + scarce pool!
        for &(width, scarce) in &[(9usize, true), (12, true)] {
            let n = width + 4;
            let th_len = width + 2;
            let t_col = 1usize << th_len;
            let u_mask = (1usize << n) - 1;
            let mut b = B::new();
            let u = b.alloc_n(n);
            let v = b.alloc_n(n);
            let prev = b.alloc_n(th_len);
            let cur = b.alloc_n(th_len);
            let g = b.alloc();
            let a = b.alloc_n(width);
            let c = b.alloc_n(width);
            let par = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let dirty = b.alloc_n(28);
            let cap = super::super::lehmer_pl::lehmer_q_cap();
            let pad = if scarce {
                let keep = if width == 9 { 70 } else { 90 };
                b.alloc_n(cap.saturating_sub(b.live as usize + keep))
            } else { vec![] };
            let ok_run = predict_trial_multithresh(
                &mut b, &u, &v, &prev, &cur, g, &a, &c, &[], par, c0, h, &[], &dirty, None, true, false, 0, None,
            );
            assert!(ok_run, "direct_ac cp=[] did not fire for B={width}");
            b.free_n(&pad);
            b.flush_dependency();
            let cofactors = [(0usize, 4usize), (1, 4), (2, 7), (3, 19), (1, 67)];
            check_euclid_cases(&b, &dirty, 512, |i, shot, input, output| {
                let mut st = (i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15) ^ ((width as u64) << 17);
                let mut next = || -> usize {
                    st ^= st >> 12; st ^= st << 25; st ^= st >> 27;
                    st.wrapping_mul(0x2545f4914f6cdd1d) as usize
                };
                let enabled = usize::from(i % 8 != 0);
                let (mut x, mut y) = match i % 16 {
                    1 => (next() & u_mask, 0),
                    2 => { let v0 = (next() & u_mask).max(1); (v0.saturating_sub(1), v0) }
                    3 => { let v0 = (next() & 7).max(1); ((v0 * ((1 << (width - 1)) + 3)) & u_mask, v0) }
                    _ => { let xv = (next() & u_mask).max(1); let yv = (next() % xv).max(1); (xv, yv) }
                };
                let (mut p, mut t) = cofactors[i % cofactors.len()];
                for (qs, val) in [(&u[..], x), (&v, y), (&prev, p), (&cur, t), (&[g], enabled)] {
                    for w in [&mut *input, &mut *output] { put_n(w, qs, shot, &N::from(val)); }
                }
                let (mut left, mut right, mut parity) = (0usize, enabled, enabled);
                loop {
                    if enabled == 0 || y == 0 || x < y { break; }
                    let q = x / y;
                    if p + q * t >= t_col { break; }
                    (x, y) = (y, x % y);
                    (p, t) = (t, p + q * t);
                    (left, right) = (right, left + q * right);
                    parity ^= 1;
                }
                put_n(output, &a, shot, &N::from(left));
                put_n(output, &c, shot, &N::from(right));
                put_n(output, &[par], shot, &N::from(parity));
            });
            eprintln!("direct_ac cp=[] B={width} scarce={scarce}: PASS 512/512");
        }
    }

    #[test]
    fn lehmer_trial_midpoint_quotient() {
        for pool_len in [0, 10] {
            let mut b = B::new();
            let a = b.alloc_n(6);
            let d = b.alloc_n(3);
            let q = b.alloc_n(3);
            let gate = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let pool = b.alloc_n(pool_len);
            let pad = b.alloc_n(2);
            let dirty = b.alloc_n(16);
            erase_midpoint_quotient(&mut b, &a, &d, &q, gate, c0, h, &pool, &dirty, &pad);
            b.flush_dependency();
            let mut cases = vec![];
            for divisor in 1..8usize {
                for x in 0..8 * divisor { cases.push((x, divisor, x / divisor, 1)); }
            }
            for x in 0..64 { cases.push((x, x % 8, x / 8, 0)); }
            check_euclid_cases(&b, &dirty, cases.len(), |i, shot, input, output| {
                let (x, divisor, digit, active) = cases[i];
                for (qs, val) in [(&a[..], x), (&d, divisor), (&[gate], active)] {
                    for w in [&mut *input, &mut *output] { put_n(w, qs, shot, &N::from(val)); }
                }
                put_n(input, &q, shot, &N::from(digit));
                if active == 0 { put_n(output, &q, shot, &N::from(digit)); }
            });
        }
    }

    #[test]
    fn lehmer_wave3_increment() {
        for n in 0..=48usize {
            for size in [0, 1, 2, 3, 5, 8, n / 2, n.saturating_sub(2), n] {
                for invert in [false, true] {
                    let mut b = B::new();
                    let ctrl = b.alloc();
                    let x = b.alloc_n(n);
                    let pool = b.alloc_n(size);
                    let dirty = b.alloc_n(n + 4);
                    b.begin();
                    super::super::frogdrop::inc_mixed(&mut b, ctrl, &x, &pool, &dirty);
                    let rec = b.end();
                    b.play(&rec, invert);
                    b.flush_dependency();
                    let mut init = vec![0u64; b.width() as usize];
                    for (j, q) in dirty.iter().enumerate() {
                        init[q.0 as usize] = 0x98ab_4d91_e173_356bu64.rotate_left(j as u32);
                    }
                    init[ctrl.0 as usize] = !0u64 << 8;
                    let mut want = init.clone();
                    let mask = (1u64 << n) - 1;
                    for shot in 0..64 {
                        let run = ((1u64 << (shot % (n + 1))) - 1) & mask;
                        let v = if invert { mask ^ run } else { run };
                        let w = if shot < 8 { v } else if invert { v.wrapping_sub(1) } else { v + 1 };
                        put_n(&mut init, &x, shot, &N::from(v));
                        put_n(&mut want, &x, shot, &N::from(w & mask));
                    }
                    let sim = run(&b.ops, init.len(), &|w| w.copy_from_slice(&init));
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, want, "n={n} pool={size} inverse={invert}");
                    if size >= n.saturating_sub(2) {
                        assert!(b.tof <= n.saturating_sub(1) as u64, "n={n} pool={size} T={}", b.tof);
                    }
                }
            }
        }
    }

    #[test]
    fn lehmer_wave2_nr_widths() {
        // Cover the moving sign, the point where the width stops shrinking,
        // and the original full-width path. Inactive q may be arbitrary.
        for (al, dl, ql) in [(2, 3, 4), (3, 3, 4), (4, 2, 4), (4, 2, 3), (4, 2, 2), (4, 2, 1)] {
            for inverse in [false, true] {
                for gated in [false, true] {
                    for available in [0, 12] {
                        let mut b = B::new();
                        let a = b.alloc_n(al);
                        let d = b.alloc_n(dl);
                        let q = b.alloc_n(ql);
                        let g = b.alloc();
                        let c0 = b.alloc();
                        let h = b.alloc();
                        let pool = b.alloc_n(available);
                        let dirty = b.alloc_n(16);
                        let op = if inverse { div_rem_nr_inv } else { div_rem_nr };
                        op(&mut b, &a, &d, &q, gated.then_some(g), c0, h, &pool, &dirty);
                        b.flush_dependency();
                        let mut cases = Vec::new();
                        for av in 0..1u64 << al {
                            for dv in 0..1u64 << dl {
                                if dv != 0 && av < dv << ql {
                                    cases.push((av, dv, 0, true));
                                }
                                if gated {
                                    for qv in 0..1u64 << ql { cases.push((av, dv, qv, false)); }
                                }
                            }
                        }
                        for batch in cases.chunks(64) {
                            let mut init = vec![0u64; b.width() as usize];
                            for (idx, wire) in dirty.iter().enumerate() {
                                init[wire.0 as usize] = 0x9cab_2983_bed4_da01u64.rotate_left(idx as u32);
                            }
                            let mut want = init.clone();
                            for shot in 0..64 {
                                let (av, dv, qv, active) = batch[shot % batch.len()];
                                if gated && active { init[g.0 as usize] |= 1 << shot; }
                                want[g.0 as usize] = init[g.0 as usize];
                                let (r, z) = if active { (av % dv, av / dv) } else { (av, qv) };
                                for (wires, before, after) in [(&a, av, r), (&d, dv, dv), (&q, qv, z)] {
                                    put_n(&mut init, wires, shot, &N::from(if inverse { after } else { before }));
                                    put_n(&mut want, wires, shot, &N::from(if inverse { before } else { after }));
                                }
                            }
                            let sim = run(&b.ops, init.len(), &|w| w.copy_from_slice(&init));
                            assert_eq!(sim.phase, 0);
                            assert_eq!(sim.q, want, "NR ({al},{dl},{ql}) gated={gated} inverse={inverse} pool={available}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn lehmer_wave4_ordered_fit() {
        for available in [0, 2, 8] {
            let mut b = B::new();
            let m = b.alloc_n(4);
            let y = b.alloc_n(1);
            let t = b.alloc_n(4);
            let q = b.alloc_n(6);
            let ok = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let pool = b.alloc_n(available);
            let dirty = b.alloc_n(16);
            let overflow = b.alloc();
            check_t_next0_fits_inplace_buf(&mut b, &m, &y, &t, &q, 5, ok, &[overflow], c0, h, &pool, &dirty);
            b.flush_dependency();
            for mv in 0..16u64 {
                for tv in mv..16u64 {
                    let mut initial = vec![0u64; b.width() as usize];
                    for (idx, wire) in dirty.iter().enumerate() {
                        initial[wire.0 as usize] = 0xb3ac_19ea_87b6_d5f3u64.rotate_left(idx as u32);
                    }
                    let mut mask = 0u64;
                    for shot in 0..64 {
                        put_n(&mut initial, &m, shot, &N::from(mv));
                        put_n(&mut initial, &t, shot, &N::from(tv));
                        put_n(&mut initial, &q, shot, &N::from(shot as u64));
                        if shot != 0 && mv + tv * (shot as u64) < 32 { mask |= 1u64 << shot; }
                    }
                    let sim = run(&b.ops, initial.len(), &|w| w.copy_from_slice(&initial));
                    initial[ok.0 as usize] = mask;
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, initial, "m={mv} t={tv} pool={available}");
                }
            }
        }
    }

    #[test]
    fn lehmer_wave2_overflow_probe() {
        for available in [0, 2, 8] {
            let mut b = B::new();
            let m = b.alloc_n(4);
            let y = b.alloc_n(1);
            let t = b.alloc_n(4);
            let q = b.alloc_n(6);
            let ok = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let pool = b.alloc_n(available);
            let dirty = b.alloc_n(16);
            check_t_next0_fits_inplace(&mut b, &m, &y, &t, &q, 5, ok, c0, h, &pool, &dirty);
            b.flush_dependency();
            for mv in 0..16u64 {
                for tv in 0..16u64 {
                    let mut initial = vec![0u64; b.width() as usize];
                    for (idx, wire) in dirty.iter().enumerate() {
                        initial[wire.0 as usize] = 0xb3ac_19ea_87b6_d5f3u64.rotate_left(idx as u32);
                    }
                    let mut mask = 0u64;
                    for shot in 0..64 {
                        put_n(&mut initial, &m, shot, &N::from(mv));
                        put_n(&mut initial, &t, shot, &N::from(tv));
                        put_n(&mut initial, &q, shot, &N::from(shot as u64));
                        if shot != 0 && mv + tv * (shot as u64) < 32 { mask |= 1u64 << shot; }
                    }
                    let sim = run(&b.ops, initial.len(), &|w| w.copy_from_slice(&initial));
                    initial[ok.0 as usize] = mask;
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, initial, "m={mv} t={tv} pool={available}");
                }
            }
        }
    }

    /// Replay the original v15 signed rows as integers. Each retained row
    /// wraps at its own endpoint, even when a later correction is wider.
    #[test]
    fn lehmer_v15_odd_integer_replay() {
        fn mask(n: usize) -> N { (N::from(1u64) << n) - N::from(1u64) }
        fn reference(mut x: N, a: N, n: usize, w: usize, tail: usize, inv: bool) -> N {
            if w < 2 || n < 2 { return x; }
            let corr = a >> 1usize;
            if inv && w > 2 { x = x.wrapping_add(corr) & mask(n); }
            for step in 0..n {
                let i = if inv { step } else { n - 1 - step };
                let flip = if w > 2 && a.bit(1) { N::from(1u64) << i } else { N::ZERO };
                if inv { x ^= flip; }
                let lo = i + 1;
                let width = (n - lo).min(w.saturating_sub(2).max(1) + tail);
                let row = if w == 2 {
                    if x.bit(i) { corr } else { N::ZERO }
                } else {
                    (a >> 2usize) + N::from(a.bit(1) as u64)
                };
                let sub = (w > 2 && !x.bit(i)) ^ inv;
                let old = x >> lo;
                let new = if sub { old.wrapping_sub(row) } else { old.wrapping_add(row) };
                x ^= ((new ^ old) & mask(width)) << lo;
                if !inv { x ^= flip; }
            }
            if !inv && w > 2 { x = x.wrapping_sub(corr) & mask(n); }
            x
        }
        let mut rng = Rng::new(0xe541);
        let mut cases = Vec::new();
        for n in 1..=7 {
            for w in 1..=6 {
                for tail in [0, 1, 3, n] {
                    for np in [0, 2, 9, 200] { cases.push((n, w, tail, np)); }
                }
            }
        }
        for np in 0..=200 { cases.push((7, 5, np % 6, np)); }
        for (n, w) in [(19, 8), (65, 27), (149, 128), (214, 69), (278, 5)] {
            for np in [0, 4, 24, 100, 136, 200] {
                for tail in [3, 31, n] { cases.push((n, w, tail, np)); }
            }
        }
        for (n, w, tail, np) in cases {
            for inv in [false, true] {
                let mut b = B::new();
                let x = b.alloc_n(n);
                let a = b.alloc_n(w);
                let (g, c0, h) = (b.alloc(), b.alloc(), b.alloc());
                let pool = b.alloc_n(np);
                let dirty = b.alloc_n(n + 2);
                let peak = b.peak;
                let apply = if inv { div_odd_signed } else { mul_odd_signed };
                apply(&mut b, &x, &a, tail, g, c0, h, &pool, &dirty);
                b.flush_dependency();
                assert_eq!(b.peak, peak);
                let small = n <= 7;
                let count = if small { 1 << (n + w - 1) } else { 64 };
                for base in (0..count).step_by(64) {
                    let mut init = vec![0u64; b.width() as usize];
                    for q in &dirty { init[q.0 as usize] = rng.next(); }
                    let mut want = init.clone();
                    for shot in 0..64 {
                        let (z, factor) = if small {
                            let j = base + shot;
                            (N::from(j) & mask(n), (N::from(j >> n) << 1usize | N::from(1u64)) & mask(w))
                        } else if shot < 4 {
                            (if shot & 1 == 0 { N::ZERO } else { mask(n) },
                             if shot < 2 { mask(w) } else { N::from(1u64) })
                        } else { (rng.below(n), rng.below(w) | N::from(1u64)) };
                        let value = reference(z, factor, n, w, tail, inv);
                        for v in [&mut init, &mut want] { put_n(v, &a, shot, &factor); }
                        put_n(&mut init, &x, shot, &z);
                        put_n(&mut want, &x, shot, &value);
                    }
                    let sim = run(&b.ops, init.len(), &|v| v.copy_from_slice(&init));
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, want, "n={n} w={w} tail={tail} pool={np} inv={inv} base={base}");
                }
            }
        }
    }

    #[test]
    fn lehmer_long_carry_tail() {
        let mut rng = Rng::new(0xc4a7);
        for (n, width, np) in [(24, 2, 6), (59, 3, 10), (151, 23, 30), (256, 128, 64)] {
            let mask = (N::from(1u64) << n) - N::from(1u64);
            for gated in [false, true] {
                for sub in [false, true] {
                    let mut b = B::new();
                    let z = b.alloc_n(n);
                    let a = b.alloc_n(width);
                    let (g, c0, h) = (b.alloc(), b.alloc(), b.alloc());
                    let pool = b.alloc_n(np);
                    let dirty = b.alloc_n(n + 1);
                    if gated {
                        let add = if sub { csub_fast } else { cadd_fast };
                        add(&mut b, g, &z, &a, n, c0, h, &pool, &dirty);
                    } else {
                        add_unsigned(&mut b, &z, &a, sub, c0, h, &pool, &dirty);
                    }
                    b.flush_dependency();
                    let mut init = vec![0u64; b.width() as usize];
                    for q in &dirty { init[q.0 as usize] = rng.next(); }
                    let mut want = init.clone();
                    for shot in 0..64 {
                        let on = shot & 1 != 0;
                        let x = if shot < 2 { N::ZERO } else if shot < 4 { mask } else { rng.below(n) };
                        let y = if shot < 4 { N::from(1u64) } else { rng.below(width) };
                        let v = if gated && !on { x } else if sub { x.wrapping_sub(y) & mask }
                                else { x.wrapping_add(y) & mask };
                        for w in [&mut init, &mut want] {
                            if on { w[g.0 as usize] |= 1 << shot; }
                            put_n(w, &a, shot, &y);
                        }
                        put_n(&mut init, &z, shot, &x);
                        put_n(&mut want, &z, shot, &v);
                    }
                    let sim = run(&b.ops, init.len(), &|w| w.copy_from_slice(&init));
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, want, "n={n}, gated={gated}, sub={sub}");
                }
            }
        }
    }

    #[test]
    fn lehmer_negation_blocks() {
        let mut rng = Rng::new(0x2ac1);
        for n in (1..=9).chain([21, 22, 56, 129, 257]) {
            let mask = (N::from(1u64) << n) - N::from(1u64);
            for np in [0, 1, 2, 3, 5, 6, 12, 24, n / 2, n + 1] {
                let mut b = B::new();
                let z = b.alloc_n(n);
                let ctrl = b.alloc();
                let pool = b.alloc_n(np);
                let dirty = b.alloc_n(n + 1);
                neg_with_pool(&mut b, &z, ctrl, &pool, &dirty);
                b.flush_dependency();
                for base in (0..2usize << n.min(9)).step_by(64) {
                    let mut init = vec![0u64; b.width() as usize];
                    for q in &dirty { init[q.0 as usize] = rng.next(); }
                    let mut want = init.clone();
                    for shot in 0..64 {
                        let on = (base + shot) & 1 != 0;
                        let x = if n <= 9 { N::from((base + shot) >> 1) & mask }
                                else if shot < 2 { N::ZERO }
                                else if shot < 4 { mask }
                                else if shot < 8 { N::from(1u64) << (n - 1) }
                                else { rng.below(n) };
                        let y = if on { N::ZERO.wrapping_sub(x) & mask } else { x };
                        if on {
                            init[ctrl.0 as usize] |= 1 << shot;
                            want[ctrl.0 as usize] |= 1 << shot;
                        }
                        put_n(&mut init, &z, shot, &x);
                        put_n(&mut want, &z, shot, &y);
                    }
                    let sim = run(&b.ops, init.len(), &|w| w.copy_from_slice(&init));
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, want, "n={n}, pool={np}");
                }
            }
        }
    }

    #[test]
    fn lehmer_bounded_map_replay() {
        let mut rng = Rng::new(0x37195);
        for (l, w, keep, tail, np) in [
            (12, 5, 1, 2, 0), (13, 6, 2, 2, 4), (16, 8, 3, 6, 12),
            (23, 9, 5, 31, 0), (64, 27, 20, 9, 120), (159, 120, 116, 31, 32),
            (169, 112, 104, 31, 200), (278, 12, 1, 31, 160),
        ] {
            let mut b = B::new();
            let z = b.alloc_n(l);
            let x = b.alloc_n(w);
            let y = b.alloc_n(w);
            let c = b.alloc_n(4);
            let f = b.alloc_n(6);
            let ez = b.alloc_n(5);
            let pool = b.alloc_n(np);
            let dirty = b.alloc_n(l + 5);
            let peak = b.peak;
            map_cp_fast_g(&mut b, &z, &x, &y, &c, f[0], f[1], 22, tail,
                          &ez, f[2], f[3], f[4], f[5], &pool, &dirty);
            b.flush_dependency();
            let mid = b.ops.len();
            map_cp_bounded(&mut b, &z, &x, &y, keep, &c, f[0], f[1], 22, tail,
                           &ez, f[2], f[3], f[4], f[5], &pool, &dirty);
            b.flush_dependency();
            assert_eq!(b.peak, peak);
            let mut input = vec![0u64; b.width() as usize];
            for &q in &dirty { input[q.0 as usize] = rng.next(); }
            for j in 0..64 {
                let active = j & 1;
                let width = if active == 1 { w } else { keep };
                let xv = if j < 4 { N::ZERO } else { rng.below(width) };
                let yv = if j < 8 { N::ZERO } else { rng.below(keep) };
                put_n(&mut input, &x, j, &xv);
                put_n(&mut input, &y, j, &yv);
                put_n(&mut input, &z, j, &rng.below(l));
                put_n(&mut input, &c, j, &rng.below(4));
                put_n(&mut input, &f[..2], j, &N::from((active * 2 + (j >> 1 & 1)) as u64));
            }
            let old = run(&b.ops[..mid], input.len(), &|v| v.copy_from_slice(&input));
            let new = run(&b.ops[mid..], input.len(), &|v| v.copy_from_slice(&input));
            assert_eq!((old.phase, new.phase), (0, 0));
            assert_eq!(new.q, old.q, "l={l} w={w} keep={keep} np={np}");
        }
    }

    /// Replay the original v17 signed rows as integers. Each retained row
    /// wraps at its own endpoint, even when a later correction is wider.
    #[test]
    fn lehmer_v17_odd_integer_replay() {
        fn mask(n: usize) -> N { (N::from(1u64) << n) - N::from(1u64) }
        fn reference(mut x: N, a: N, n: usize, w: usize, tail: usize, inv: bool) -> N {
            if w < 2 || n < 2 { return x; }
            let corr = a >> 1usize;
            if inv && w > 2 { x = x.wrapping_add(corr) & mask(n); }
            for step in 0..n {
                let i = if inv { step } else { n - 1 - step };
                let flip = if w > 2 && a.bit(1) { N::from(1u64) << i } else { N::ZERO };
                if inv { x ^= flip; }
                let lo = i + 1;
                let width = (n - lo).min(w.saturating_sub(2).max(1) + tail);
                let row = if w == 2 {
                    if x.bit(i) { corr } else { N::ZERO }
                } else {
                    (a >> 2usize) + N::from(a.bit(1) as u64)
                };
                let sub = (w > 2 && !x.bit(i)) ^ inv;
                let old = x >> lo;
                let new = if sub { old.wrapping_sub(row) } else { old.wrapping_add(row) };
                x ^= ((new ^ old) & mask(width)) << lo;
                if !inv { x ^= flip; }
            }
            if !inv && w > 2 { x = x.wrapping_sub(corr) & mask(n); }
            x
        }
        let mut rng = Rng::new(0xe541);
        let mut cases = Vec::new();
        for n in 1..=7 {
            for w in 1..=6 {
                for tail in [0, 1, 3, n] {
                    for np in [0, 2, 9, 200] { cases.push((n, w, tail, np)); }
                }
            }
        }
        for np in 0..=200 { cases.push((7, 5, np % 6, np)); }
        for (n, w) in [(19, 8), (65, 27), (149, 128), (214, 69), (278, 5)] {
            for np in [0, 4, 24, 100, 136, 200] {
                for tail in [3, 31, n] { cases.push((n, w, tail, np)); }
            }
        }
        for (n, w, tail, np) in cases {
            for inv in [false, true] {
                let mut b = B::new();
                let x = b.alloc_n(n);
                let a = b.alloc_n(w);
                let (g, c0, h) = (b.alloc(), b.alloc(), b.alloc());
                let pool = b.alloc_n(np);
                let dirty = b.alloc_n(n + 2);
                let peak = b.peak;
                let apply = if inv { div_odd_signed } else { mul_odd_signed };
                apply(&mut b, &x, &a, tail, g, c0, h, &pool, &dirty);
                b.flush_dependency();
                assert_eq!(b.peak, peak);
                let small = n <= 7;
                let count = if small { 1 << (n + w - 1) } else { 64 };
                for base in (0..count).step_by(64) {
                    let mut init = vec![0u64; b.width() as usize];
                    for q in &dirty { init[q.0 as usize] = rng.next(); }
                    let mut want = init.clone();
                    for shot in 0..64 {
                        let (z, factor) = if small {
                            let j = base + shot;
                            (N::from(j) & mask(n), (N::from(j >> n) << 1usize | N::from(1u64)) & mask(w))
                        } else if shot < 4 {
                            (if shot & 1 == 0 { N::ZERO } else { mask(n) },
                             if shot < 2 { mask(w) } else { N::from(1u64) })
                        } else { (rng.below(n), rng.below(w) | N::from(1u64)) };
                        let value = reference(z, factor, n, w, tail, inv);
                        for v in [&mut init, &mut want] { put_n(v, &a, shot, &factor); }
                        put_n(&mut init, &x, shot, &z);
                        put_n(&mut want, &x, shot, &value);
                    }
                    let sim = run(&b.ops, init.len(), &|v| v.copy_from_slice(&init));
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, want, "n={n} w={w} tail={tail} pool={np} inv={inv} base={base}");
                }
            }
        }
    }

    #[test]
    fn lehmer_wave6_carry_controls() {
        // Exhaust both enable values, incoming carry, all operands and
        // dirty upper bits. An inactive division still adds below "from".
        for from in [0, 1, 3, 5, 6] {
            let mut b = B::new();
            let x = b.alloc_n(7);
            let a = b.alloc_n(6);
            let f = b.alloc_n(5);
            let peak = b.peak;
            let mode = if from == 0 { AddAction::Controlled(f[0]) }
                       else { AddAction::Upper { g: f[0], from } };
            b.begin();
            add_tail_core(&mut b, mode, f[1], &x[..6], &a, &x[6..], f[2], &[], &[], &f[3..]);
            let row = b.end();
            b.play(&row, false);
            b.flush_dependency();
            let mid = b.ops.len();
            if from != 1 { assert!(b.map_conditional_tof > 0); }
            b.play(&row, true);
            b.flush_dependency();
            assert_eq!(b.peak, peak);
            for batch in 0..512u64 {
                let mut input = vec![0u64; b.width() as usize];
                let mut output = input.clone();
                for shot in 0..64 {
                    let v = (batch << 6) + shot as u64;
                    let (old, src, ctrl) = (v & 127, (v >> 7) & 63, v >> 13);
                    let mask = if ctrl & 1 != 0 { 127 } else { (1 << from) - 1 };
                    let sum = old + src + (ctrl >> 1);
                    for w in [&mut input, &mut output] {
                        put_n(w, &a, shot, &N::from(src));
                        put_n(w, &f[..2], shot, &N::from(ctrl));
                    }
                    put_n(&mut input, &x, shot, &N::from(old));
                    put_n(&mut output, &x, shot, &N::from(old ^ ((old ^ sum) & mask)));
                }
                let fwd = run(&b.ops[..mid], input.len(), &|w| w.copy_from_slice(&input));
                let rev = run(&b.ops[mid..], input.len(), &|w| w.copy_from_slice(&output));
                assert_eq!((fwd.phase, rev.phase), (0, 0));
                assert_eq!(fwd.q, output);
                assert_eq!(rev.q, input);
            }
        }
    }

    #[test]
    fn lehmer_map_carry() {
        // A two-row block uses all seven wires for carries. The five
        // interior cells must be released and rebuilt around the prefix.
        assert_eq!(signed_row_groups(12, 4, 9, 7)[1], 2);

        // Two nested boundaries, followed by a two-bit tail.
        // Exhaust every target, source, sign and incoming bit. Play the
        // same recording both ways, including nested inverse recording.
        let mut b = B::new();
        let x = b.alloc_n(8);
        let a = b.alloc_n(6);
        let f = b.alloc_n(5);
        let peak = b.peak;
        b.begin();
        signed_row_sum(&mut b, f[0], f[1], &x[..6], &a, &x[6..], f[2], &f[3..], &[]);
        let rec = b.end();
        b.play(&rec, false);
        b.flush_dependency();
        let mid = b.ops.len();
        assert_eq!(b.map_conditional_tof, 3);
        b.begin();
        b.play(&rec, true);
        let inverse = b.end();
        b.play(&inverse, false);
        b.flush_dependency();
        assert_eq!(b.map_conditional_tof, 6);
        assert_eq!(b.peak, peak);
        for packed in 0..1024u64 {
            let mut init = vec![0; b.width() as usize];
            let mut want = init.clone();
            for shot in 0..64 {
                let bits = (packed << 6) + shot as u64;
                let sign = bits >> 15;
                let cin = (bits >> 14) & 1;
                let src = (bits >> 8) & 63;
                let v = bits & 255;
                let delta = src + cin;
                let sum = if sign == 0 { v + delta } else { v.wrapping_sub(delta) };
                for w in [&mut init, &mut want] {
                    put_n(w, &a, shot, &N::from(src));
                    put_n(w, &f[..2], shot, &N::from(sign + 2 * cin));
                }
                put_n(&mut init, &x, shot, &N::from(v));
                put_n(&mut want, &x, shot, &N::from(sum & 255));
            }
            let fwd = run(&b.ops[..mid], init.len(), &|w| w.copy_from_slice(&init));
            let rev = run(&b.ops[mid..], init.len(), &|w| w.copy_from_slice(&want));
            assert_eq!((fwd.phase, rev.phase), (0, 0));
            assert_eq!(fwd.q, want);
            assert_eq!(rev.q, init);
        }
    }

    #[test]
    fn leading_digit_scan_exact() {
        let outer = super::super::lehmer_pl::lehmer_outer_q_cap();
        super::super::lehmer_pl::set_lehmer_outer_q_cap(1080);
        for (lo, hi, width, tlen) in [(0, 5, 4, 4), (1, 6, 3, 4), (0, 5, 9, 4), (1, 6, 7, 4)] {
            let mut b = B::new();
            let q = b.alloc_n(hi);
            let t = b.alloc_n(tlen);
            let ctrl = b.alloc();
            let out = b.alloc();
            let cut = |k| usize::saturating_sub(width, k).min(tlen);
            let cost = hi - lo + cut(lo) - cut(hi - 1);
            let work = b.alloc_n(cost - 1);
            let dirty = b.alloc_n(5);
            b.begin();
            fit_leading_digit(&mut b, &q, &t, width, lo, hi, ctrl, out, &work, &dirty);
            let rec = b.end();
            for inv in [false, true] {
                b.play(&rec, inv);
                b.flush_dependency();
                assert_eq!(b.tof as usize, cost);
                check_euclid_cases(&b, &dirty, 1 << (hi + tlen + 2), |i, shot, before, after| {
                    let v = i & ((1 << hi) - 1);
                    let y = (i >> hi) & ((1 << tlen) - 1);
                    let en = (i >> (hi + tlen)) & 1;
                    let z = i >> (hi + tlen + 1);
                    let selected = (lo..hi).rev().find(|&k| v >> k & 1 != 0);
                    let fits = selected.is_some_and(|k| (cut(k)..cut(lo)).all(|j| y >> j & 1 == 0));
                    for state in [&mut *before, &mut *after] {
                        put_n(state, &q, shot, &N::from(v));
                        put_n(state, &t, shot, &N::from(y));
                        put_n(state, &[ctrl], shot, &N::from(en));
                    }
                    put_n(before, &[out], shot, &N::from(z));
                    put_n(after, &[out], shot, &N::from(z ^ (en & usize::from(fits))));
                });
                b.ops.clear();
                b.tof = 0;
            }
        }
        super::super::lehmer_pl::set_lehmer_outer_q_cap(outer);
    }

    #[test]
    fn sparse_977_exact() {
        for w in 2..=24 {
            let mut b = B::new();
            let u = b.alloc_n(w);
            let out = b.alloc_n(w + 10);
            let scratch = b.alloc_n(sparse_977_need(w));
            let copy = b.alloc_n(out.len());
            b.begin();
            sparse_977(&mut b, &u, &out, &scratch);
            let rec = b.end();
            b.play(&rec, false);
            for (&q, &dst) in out.iter().zip(&copy) { b.cx(q, dst); }
            b.play(&rec, true);
            b.flush_dependency();
            assert_eq!(b.tof as usize, scratch.len() - 1);
            let mut rng = Rng::new(977);
            let mask = (1usize << w) - 1;
            let cases = (1usize << w).min(8192);
            let values: Vec<_> = (0..cases).map(|i| {
                if w <= 13 { i } else if i < 64 { mask - i } else { rng.next() as usize & mask }
            }).collect();
            check_euclid_cases(&b, &[], cases, |i, shot, input, expected| {
                let v = values[i];
                put_n(input, &u, shot, &N::from(v));
                put_n(expected, &u, shot, &N::from(v));
                put_n(expected, &copy, shot, &N::from(977 * v));
            });
        }
    }

    #[test]
    fn signed_row_fold_exact() {
        // Independent per-row integer updates, including carries of
        // opposite sign and wrapped, nonzero spectator bits above end.
        for (w, k, lo, high) in [(3,3,0,2), (3,5,0,2), (4,4,1,2), (5,8,0,7), (3,11,2,17), (10,4,0,32),
                                (12,7,2,30), (16,12,3,24), (24,8,0,26)] {
            let top = lo + k - 1;
            let end = top + w + high;
            let len = end + 1;
            let mut b = B::new();
            let x = b.alloc_n(len);
            let a = b.alloc_n(w);
            let p = b.alloc();
            let tmp = b.alloc();
            let extra = if high == 17 || high == 32 { 0 } else { high.saturating_sub(3) };
            let bank = b.alloc_n(k * w - 1 + extra);
            let dirty = b.alloc_n(8);
            b.begin();
            signed_row_fold(&mut b, &x, &a, top, k, end, p, tmp, &bank, &dirty);
            let rec = b.end();
            b.play(&rec, false);
            b.flush_dependency();
            assert_eq!(b.tof as usize, fold_plan(w, k, high, bank.len()).unwrap().1);
            if extra > 0 { assert_eq!(b.tof as usize, k * w - 1 + high - 1); }
            let mid = b.ops.len();
            b.play(&rec, true);
            b.flush_dependency();
            let mut rng = Rng::new(763);
            let exhaustive = len + w <= 16;
            let batches = if exhaustive { 1 << (len + w - 6) } else { 128 };
            let mask = (1u64 << end) - 1;
            for batch in 0..batches {
                let mut input = vec![0u64; b.width() as usize];
                for &q in &dirty { input[q.0 as usize] = rng.next(); }
                let mut expected = input.clone();
                for shot in 0..64 {
                    let packed = (batch * 64 + shot) as u64;
                    let factor = (if exhaustive { packed >> len } else { rng.next() }) & ((1 << w) - 1);
                    let mut z = (if exhaustive { packed } else { rng.next() }) & ((1 << len) - 1);
                    for v in [&mut input, &mut expected] { put_n(v, &a, shot, &N::from(factor)); }
                    put_n(&mut input, &x, shot, &N::from(z));
                    for r in (lo..=top).rev() {
                        let delta = (factor >> 1) << r;
                        let next = if z >> r & 1 == 1 { z.wrapping_add(delta) } else { z.wrapping_sub(delta) };
                        z = (z & !mask) | (next & mask);
                    }
                    put_n(&mut expected, &x, shot, &N::from(z));
                }
                let fwd = run(&b.ops[..mid], input.len(), &|v| v.copy_from_slice(&input));
                let rev = run(&b.ops[mid..], input.len(), &|v| v.copy_from_slice(&expected));
                assert_eq!((fwd.phase, rev.phase), (0, 0));
                assert_eq!(fwd.q, expected, "w={w} k={k} batch={batch}");
                assert_eq!(rev.q, input, "w={w} k={k} batch={batch}");
            }
        }
    }

    #[test]
    fn lehmer_signed_row_blocks() {
        // Integer replay of the original per-row cut, including negative
        // wraps, canceled wraps and full precision. Exercise both directions.
        for (len, bw, tail, np) in [(11, 3, 5, 48), (12, 4, 7, 64), (13, 4, 13, 48),
                                     (12, 4, 9, 7), (49, 5, 31, 40),
                                     (49, 5, 31, 99), (56, 12, 31, 136), (56, 37, 31, 12)] {
            let mut rng = Rng::new(1234);
            let mask = (1u64 << len) - 1;
            let mut b = B::new();
            let x = b.alloc_n(len);
            let a = b.alloc_n(bw);
            let f = b.alloc_n(3);
            let pool = b.alloc_n(np);
            let dirty = b.alloc_n(len + 2);
            mul_odd_signed(&mut b, &x, &a, tail, f[0], f[1], f[2], &pool, &dirty);
            b.flush_dependency();
            let mid = b.ops.len();
            div_odd_signed(&mut b, &x, &a, tail, f[0], f[1], f[2], &pool, &dirty);
            b.flush_dependency();
            let batches = if len <= 13 { 1 << (len + bw - 7) } else { 16 };
            for batch in 0..batches {
                let mut init = vec![0u64; b.width() as usize];
                for &q in &dirty { init[q.0 as usize] = rng.next(); }
                let mut expected = init.clone();
                for shot in 0..64 {
                    let v = if len <= 13 { (batch * 64 + shot) as u64 } else { rng.next() };
                    let factor = if len <= 13 { (v >> len << 1) | 1 } else {
                        (rng.next() & ((1 << bw) - 1)) | 1
                    };
                    let mut z = v & mask;
                    put_n(&mut init, &x, shot, &N::from(z));
                    for w in [&mut init, &mut expected] { put_n(w, &a, shot, &N::from(factor)); }
                    for i in (0..len).rev() {
                        let kept = (1u64 << len.min(i + bw - 1 + tail)) - 1;
                        let d = (factor >> 1) << i;
                        let sum = if z >> i & 1 == 1 { z.wrapping_add(d) } else { z.wrapping_sub(d) };
                        z = (z & !kept) | (sum & kept);
                    }
                    z = z.wrapping_sub(factor >> 1) & mask;
                    if tail >= len { assert_eq!(z, v.wrapping_mul(factor) & mask); }
                    put_n(&mut expected, &x, shot, &N::from(z));
                }
                let fwd = run(&b.ops[..mid], init.len(), &|w| w.copy_from_slice(&init));
                assert_eq!(fwd.phase, 0);
                assert_eq!(fwd.q, expected, "len={len} bw={bw} tail={tail} batch={batch}");
                let rev = run(&b.ops[mid..], init.len(), &|w| w.copy_from_slice(&expected));
                assert_eq!(rev.phase, 0);
                assert_eq!(rev.q, init);
            }
        }
    }

    #[test]
    fn lehmer_increment_blocks() {
        use super::super::frogdrop::inc_mixed;
        // Test the last fully covered size and its neighbors. Include
        // propagation through the complete register and every shorter run.
        for p in 0..=23 {
            let limit = p * (p + 1) / 2 + 1;
            for n in [limit - 1, limit, limit + 1] {
                let mut b = B::new();
                let ctrl = b.alloc();
                let x = b.alloc_n(n);
                let pool = b.alloc_n(p);
                let dirty = b.alloc_n(n + 2);
                b.begin();
                inc_mixed(&mut b, ctrl, &x, &pool, &dirty);
                let rec = b.end();
                b.play(&rec, false);
                b.flush_dependency();
                let mid = b.ops.len();
                b.play(&rec, true);
                b.flush_dependency();
                for base in (0..=n).step_by(32) {
                    let mut input = vec![0u64; b.width() as usize];
                    input[ctrl.0 as usize] = 0xaaaa_aaaa_aaaa_aaaa;
                    for (j, q) in dirty.iter().enumerate() {
                        input[q.0 as usize] = 0x389a_c180_4771_b3a2u64.rotate_left(j as u32);
                    }
                    let mut expected = input.clone();
                    for shot in 0..64 {
                        let ones = (base + shot / 2).min(n);
                        for (j, q) in x.iter().enumerate() {
                            let old = j < ones || (j > ones && j % 3 == 0);
                            let flip = shot % 2 == 1 && j <= ones;
                            input[q.0 as usize] |= (old as u64) << shot;
                            expected[q.0 as usize] |= ((old ^ flip) as u64) << shot;
                        }
                    }
                    let fwd = run(&b.ops[..mid], input.len(), &|w| w.copy_from_slice(&input));
                    assert_eq!(fwd.phase, 0);
                    assert_eq!(fwd.q, expected, "n={n} p={p}");
                    let rev = run(&b.ops[mid..], input.len(), &|w| w.copy_from_slice(&expected));
                    assert_eq!(rev.phase, 0);
                    assert_eq!(rev.q, input);
                }
            }
        }
    }

    #[test]
    fn lehmer_wave2_signed_difference() {
        for capped in [0, 1, 7] {
            for shift in [false, true] {
                for empty in [false, true] {
                    for invert in [false, true] {
                        let mut b = B::new();
                        let l = b.alloc_n(6);
                        let a = b.alloc_n(if empty { 0 } else { 2 });
                        let d = b.alloc_n(2);
                        let f = b.alloc_n(6);
                        let pool = b.alloc_n(capped);
                        let dirty = b.alloc_n(12);
                        signed_difference(&mut b, f[0], &l, f[1], &a, &d, shift,
                                          Some((f[2], invert)), f[3], f[4], f[5], &pool, &dirty);
                        b.flush_dependency();
                        for case in 0..128 {
                            let av = if empty { 0 } else { (case >> 3) & 3 };
                            let dv = (case >> 5) & 3;
                            let mut init = vec![0u64; b.width() as usize];
                            for j in 0..3 {
                                if case >> j & 1 != 0 { init[f[j].0 as usize] = !0; }
                            }
                            for (j, bit) in dirty.iter().enumerate() {
                                init[bit.0 as usize] = 0x1f3e_da01_bbaa_9826u64.rotate_left(j as u32);
                            }
                            for shot in 0..64 {
                                put_n(&mut init, &l, shot, &N::from(shot as u64));
                                put_n(&mut init, &a, shot, &N::from(av as u64));
                                put_n(&mut init, &d, shot, &N::from(dv as u64));
                            }
                            let mut expected = init.clone();
                            if case & 1 != 0 {
                                for shot in 0..64 {
                                    let z = if case & 2 != 0 { -(shot as i32) } else { shot as i32 };
                                    let tie = ((case & 4 != 0) ^ invert) as i32;
                                    let w = (z - av + (dv << (shift as usize)) - tie) & 63;
                                    put_n(&mut expected, &l, shot, &N::from(w as u64));
                                }
                            }
                            let sim = run(&b.ops, init.len(), &|w| w.copy_from_slice(&init));
                            assert_eq!(sim.phase, 0);
                            assert_eq!(sim.q, expected, "pool={capped} shift={shift} empty={empty} invert={invert} case={case}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn lehmer_wave2_tail_truth_table() {
        // All six target bits vary across shots, including carries through
        // every tail bit. Check both carry inputs and restore every wire.
        for width in 1..=6 {
            for clean in [0, 1, 3, 8] {
                for signed in [false, true] {
                    let mut b = B::new();
                    let t = b.alloc_n(6);
                    let s = b.alloc_n(width);
                    let ctrl = b.alloc();
                    let c0 = b.alloc();
                    let h = b.alloc();
                    let pool = b.alloc_n(clean);
                    let dirty = b.alloc_n(12);
                    let used = (6usize - width).saturating_sub(1).min(clean);
                    let (anc, carries) = pool.split_at(used);
                    if signed {
                        add_signed_tail(&mut b, ctrl, c0, &t[..width], &s,
                                        &t[width..], h, anc, &dirty, carries);
                    } else {
                        cadd_fast(&mut b, ctrl, &t, &s, 6, c0, h, &pool, &dirty);
                    }
                    b.flush_dependency();
                    for val in 0..1i64 << width {
                        for flags in 0..if signed { 4 } else { 2 } {
                            let high = flags & 1 != 0;
                            let cin = (flags >> 1) as i64;
                            let delta = match (signed, high) {
                                (true, true) => -val - 1 + cin,
                                (true, false) => val + cin,
                                (false, true) => val,
                                _ => 0,
                            };
                            let mut init = vec![0u64; b.width() as usize];
                            if high { init[ctrl.0 as usize] = !0; }
                            if cin == 1 { init[c0.0 as usize] = !0; }
                            for (j, q) in dirty.iter().enumerate() {
                                init[q.0 as usize] = 0x2790_a5a3_8156_ac60u64.rotate_left(j as u32);
                            }
                            for shot in 0..64 {
                                put_n(&mut init, &s, shot, &N::from(val as u64));
                                put_n(&mut init, &t, shot, &N::from(shot as u64));
                            }
                            let mut expected = init.clone();
                            for shot in 0..64 {
                                let v = ((shot as i64 + delta) & 63) as u64;
                                put_n(&mut expected, &t, shot, &N::from(v));
                            }
                            let sim = run(&b.ops, init.len(), &|w| w.copy_from_slice(&init));
                            assert_eq!(sim.phase, 0);
                            assert_eq!(sim.q, expected, "s={val} w={width} pool={clean} signed={signed} flags={flags}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn lehmer_wave4_aligned_quotients() {
        for m in [3usize, 4, 5, 17, 23, 32] {
            for clean in [0, 8] {
                let mut b = B::new();
                let ext = b.alloc_n(3 + m);
                let d = b.alloc_n(3);
                let shift = b.alloc_n(5);
                let q = b.alloc_n(m);
                let clear = b.alloc();
                let tmp = b.alloc();
                let active = b.alloc();
                let c0 = b.alloc();
                let h = b.alloc();
                let pool = b.alloc_n(clean);
                let dirty = b.alloc_n(16);
                let saved = b.alloc_n(clean);
                let forward = wide_shifted_trial(&mut b, &ext, &d, &shift, &q, None,
                                                 active, tmp, c0, h, &pool, &dirty, &saved, false);
                let reverse = wide_shifted_trial(&mut b, &ext, &d, &shift, &q, Some(clear),
                                                 active, tmp, c0, h, &pool, &dirty, &saved, false);
                b.play(&forward, false);
                b.play(&reverse, true);
                b.flush_dependency();
                // Exhaust every normalized three-bit divisor, numerator,
                // five-bit shift and keep/clear choice, including shift >= m.
                check_euclid_cases(&b, &dirty, 32 * 8 * 4 * 2, |i, shot, input, output| {
                    let (s, a, v, erase) = (i & 31, i >> 5 & 7, 4 + (i >> 8 & 3), i >> 10);
                    for w in [&mut *input, &mut *output] {
                        put_n(w, &ext, shot, &N::from(a));
                        put_n(w, &d, shot, &N::from(v));
                        put_n(w, &shift, shot, &N::from(s));
                        put_n(w, &[clear], shot, &N::from(erase));
                    }
                    let val = if s < m && erase == 0 { (a << s) / v } else { 0 };
                    put_n(output, &q, shot, &N::from(val));
                });
            }
        }
    }

    #[test]
    fn lehmer_wave4_prefix_quotients() {
        for m in [1usize, 2, 3, 4, 5, 17, 23, 32] {
            for clean in [0, 8] {
                let mut b = B::new();
                let ext = b.alloc_n(5);
                let d = b.alloc_n(3);
                let shift = b.alloc_n(5);
                let q = b.alloc_n(m);
                let clear = b.alloc();
                let tmp = b.alloc();
                let active = b.alloc();
                let c0 = b.alloc();
                let h = b.alloc();
                let pool = b.alloc_n(clean);
                let dirty = b.alloc_n(16);
                let forward = prefix_shifted_trial(&mut b, &ext, &d, &shift, &q, None,
                                                 active, tmp, c0, h, &pool, &dirty);
                let reverse = prefix_shifted_trial(&mut b, &ext, &d, &shift, &q, Some(clear),
                                                 active, tmp, c0, h, &pool, &dirty);
                b.play(&forward, false);
                b.play(&reverse, true);
                barrel_rot(&mut b, &q, &shift, false);
                b.flush_dependency();
                // Exhaust every normalized three-bit divisor, numerator,
                // five-bit shift and keep/clear choice, including shift >= m.
                check_euclid_cases(&b, &dirty, 32 * 8 * 4 * 2, |i, shot, input, output| {
                    let (s, a, v, erase) = (i & 31, i >> 5 & 7, 4 + (i >> 8 & 3), i >> 10);
                    for w in [&mut *input, &mut *output] {
                        put_n(w, &ext, shot, &N::from(a));
                        put_n(w, &d, shot, &N::from(v));
                        put_n(w, &shift, shot, &N::from(s));
                        put_n(w, &[clear], shot, &N::from(erase));
                    }
                    let val = if s < m && erase == 0 { (a << s) / v } else { 0 };
                    put_n(output, &q, shot, &N::from(val));
                });
            }
        }
    }

    #[test]
    fn compact_dirty_digits() {
        for m in [3usize, 4, 17, 21, 23, 26] {
            for clean in [0, 8] {
                let mut b = B::new();
                let u = b.alloc_n(3);
                let hi = b.alloc_n(2);
                let d = b.alloc_n(3);
                let shift = b.alloc_n(5);
                let q = b.alloc_n(m);
                let clear = b.alloc();
                let f = b.alloc_n(4);
                let pool = b.alloc_n(clean);
                let dirty = b.alloc_n(16);
                for gate in [None, Some(clear)] {
                    compact_division(&mut b, &u, &hi, &d, &shift, &q, gate,
                        f[0], f[1], f[2], f[3], &pool, &dirty);
                }
                b.flush_dependency();
                // Fill the unwritten suffix with unrelated data, even
                // on out-of-window shifts where every bit is borrowed.
                check_euclid_cases(&b, &dirty, 32 * 8 * 4 * 2, |i, shot, input, output| {
                    let (s, a, v, erase) = (i & 31, i >> 5 & 7, 4 + (i >> 8 & 3), i >> 10);
                    for w in [&mut *input, &mut *output] {
                        put_n(w, &u, shot, &N::from(a));
                        put_n(w, &d, shot, &N::from(v));
                        put_n(w, &shift, shot, &N::from(s));
                        put_n(w, &[clear], shot, &N::from(erase));
                    }
                    let start = if s < m { s + 1 } else { 0 };
                    let parked = ((i * 0x145d3b) & ((1usize << m) - 1)) >> start << start;
                    let digit = if s < m && erase == 0 { (a << s) / v } else { 0 };
                    put_n(input, &q, shot, &N::from(parked));
                    put_n(output, &q, shot, &N::from(parked | digit));
                });
            }
        }
    }

    #[test]
    fn lehmer_shifted_nr_gate_test() {
        // u < 2*d. Include each 5-bit shift, disabled and out-of-window
        // inputs, odd/even windows, and both empty and ample carry pools.
        for qbits in [1, 4, 18, 23, 32] {
            for pool_len in [0, 8] {
                for enabled in [None, Some(false), Some(true)] {
                    let mut b = B::new();
                    let rem = b.alloc_n(5);
                    let d = b.alloc_n(3);
                    let shift = b.alloc_n(5);
                    let q = b.alloc_n(qbits);
                    let g = b.alloc();
                    let f = b.alloc_n(6);
                    let pool = b.alloc_n(pool_len);
                    let dirty = b.alloc_n(16);
                    let rec = rec_div_shifted_nr(&mut b, &rem, &d, &shift, &q,
                        enabled.map(|_| g), true, f[0], f[1], f[4], f[5], &pool, &dirty);
                    b.play(&rec, false);
                    b.flush_dependency();
                    let forward_end = b.ops.len();
                    b.play(&rec, true);
                    b.flush_dependency();
                    for div in 4..8u64 {
                        for lo in (0..8u64).step_by(2) {
                            let mut initial = vec![0u64; b.width() as usize];
                            for (i, wire) in dirty.iter().enumerate() {
                                initial[wire.0 as usize] = 0xb2d3_ba51_8c6e_19d7u64.rotate_left(i as u32);
                            }
                            if enabled == Some(true) { initial[g.0 as usize] = u64::MAX; }
                            for shot in 0..64 {
                                put_n(&mut initial, &rem, shot, &N::from(lo + (shot / 32) as u64));
                                put_n(&mut initial, &d, shot, &N::from(div));
                                put_n(&mut initial, &shift, shot, &N::from((shot % 32) as u64));
                            }
                            let mut expected = initial.clone();
                            for shot in 0..64 {
                                let sh = shot % 32;
                                let u = lo + (shot / 32) as u64;
                                // This is a recorded half, before remainder restoration.
                                // An even quotient leaves x % d - d on the signed remainder.
                                let raw = if sh >= qbits {
                                    // Skipped digits alternate u-d and u, ending at k=0.
                                    if sh % 2 == 0 { u.wrapping_sub(div) } else { u }
                                } else if enabled == Some(false) {
                                    // Only quotient writes are masked. With all digits zero,
                                    // each active shift after u-d is followed by +d.
                                    let mut r = u.wrapping_sub(div) & 31;
                                    for _ in 0..sh {
                                        let low = ((r >> 4) ^ (r >> 3)) & 1;
                                        r = ((r << 1) + low + div) & 31;
                                    }
                                    r
                                } else {
                                    let x = u << sh;
                                    let quotient = x / div;
                                    put_n(&mut expected, &q, shot, &N::from(quotient));
                                    (x % div).wrapping_sub(if quotient % 2 == 0 { div } else { 0 })
                                };
                                put_n(&mut expected, &rem, shot, &N::from(raw & 31));
                            }
                            let sim = run(&b.ops[..forward_end], initial.len(), &|w| w.copy_from_slice(&initial));
                            assert_eq!(sim.phase, 0);
                            let undo = run(&b.ops[forward_end..], initial.len(), &|w| w.copy_from_slice(&sim.q));
                            assert_eq!(undo.phase, 0);
                            assert_eq!(undo.q, initial);
                            assert_eq!(sim.q, expected, "qbits={qbits} enabled={enabled:?} d={div} lo={lo}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn lehmer_small_odd_product_gate_test() {
        let mut rng = Rng::new(0x5a11);
        // Single block, one-bit bottom block, multiple blocks, short pool
        // fallback, and long carry propagation into an all-ones suffix.
        for (len, bw, np) in [(6, 4, 18), (6, 4, 0), (6, 4, 1), (13, 2, 8), (11, 3, 17),
                              (29, 5, 41), (37, 6, 64), (73, 8, 108), (67, 8, 24), (97, 2, 48), (266, 5, 115)] {
            let mask = (N::from(1u64) << len) - N::from(1u64);
            for gated in [false, true] {
                for inverse in [false, true] {
                    let mut b = B::new();
                    let x = b.alloc_n(len);
                    let a = b.alloc_n(bw);
                    let gate = b.alloc();
                    let g_and = b.alloc();
                    let c0 = b.alloc();
                    let h = b.alloc();
                    let pool = b.alloc_n(np);
                    let dirty = b.alloc_n(len + 2);
                    let op = if inverse { div_odd_small_exact } else { mul_odd_small_exact };
                    op(&mut b, &x, &a, gated.then_some(gate), g_and, c0, h, &pool, &dirty);
                    b.flush_dependency();
                    let batches = if len == 6 { 16 } else { 2 };
                    for batch in 0..batches {
                        let mut input = vec![0u64; b.width() as usize];
                        for q in &dirty { input[q.0 as usize] = rng.next(); }
                        let mut expected = input.clone();
                        for shot in 0..64 {
                            let on = batch % 2 == 1;
                            let (u, factor) = if len == 6 {
                                (N::from(shot as u64), N::from((batch | 1) as u64))
                            } else if shot < 2 {
                                (if shot == 0 { mask } else { N::ZERO }, N::from((1u64 << bw) - 1))
                            } else {
                                (rng.below(len), rng.below(bw) | N::from(1u64))
                            };
                            let v = if !gated || on { u.wrapping_mul(factor) & mask } else { u };
                            for w in [&mut input, &mut expected] {
                                if on { w[gate.0 as usize] |= 1 << shot; }
                                put_n(w, &a, shot, &factor);
                            }
                            put_n(&mut input, &x, shot, if inverse { &v } else { &u });
                            put_n(&mut expected, &x, shot, if inverse { &u } else { &v });
                        }
                        let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
                        assert_eq!(sim.phase, 0);
                        assert_eq!(sim.q, expected, "len={len} bw={bw} np={np} inv={inverse} gated={gated} batch={batch}");
                    }
                }
            }
        }
    }

    #[test]
    fn lehmer_signed_top_product_widths() {
        let mut rng = Rng::new(0x519e);
        // The live signed sum may reverse sign on every row. Include
        // leading zeros, both cuts, a partial final row and dirty scratch.
        for (al, bl, ol, shift) in [(3, 3, 8, 1), (3, 3, 8, 2), (3, 3, 8, 3),
                                    (3, 3, 1, 2), (3, 3, 3, 4), (3, 3, 6, 5),
                                    (5, 1, 9, 0), (8, 5, 10, 4), (4, 5, 4, 6), (7, 4, 2, 0),
                                    (3, 9, 14, 4), (4, 2, 5, 9), (56, 54, 49, 61),
                                    (112, 145, 29, 228), (122, 134, 23, 233)] {
            for np in [0, 1, 8, 64] {
                for sub in [false, true] {
                    let mut b = B::new();
                    let a = b.alloc_n(al);
                    let y = b.alloc_n(bl);
                    let out = b.alloc_n(ol);
                    let c0 = b.alloc();
                    let h = b.alloc();
                    let pool = b.alloc_n(np);
                    let dirty = b.alloc_n(ol + 2);
                    let peak = b.peak;
                    b.begin();
                    top_prod_acc_signed(&mut b, &out, &a, &y, shift, sub, c0, h, &pool, &dirty);
                    let rec = b.end();
                    assert_eq!(b.peak, peak);
                    let mask = (N::from(1u64) << ol) - N::from(1u64);
                    let mut input = vec![0u64; b.width() as usize];
                    for q in &dirty { input[q.0 as usize] = rng.next(); }
                    let mut expected = input.clone();
                    for shot in 0..64 {
                        let ones = |w: usize| (N::from(1u64) << w) - N::from(1u64);
                        let (x, z) = match shot {
                            _ if al + bl == 6 => (N::from(shot & 7), N::from(shot >> 3)),
                            0 => (N::ZERO, ones(bl)),
                            1 => (ones(al), N::ZERO),
                            2 => (ones(al), ones(bl)),
                            3 => (ones(al), ones(bl) / N::from(3u64)),
                            _ => (rng.below(al), rng.below(bl)),
                        };
                        let row = |k: usize| (x << k) >> (shift + 1);
                        let mut product = row(bl).wrapping_sub(row(0));
                        for k in 0..bl {
                            product = if z.bit(k) { product.wrapping_add(row(k)) }
                                      else { product.wrapping_sub(row(k)) };
                        }
                        for w in [&mut input, &mut expected] {
                            put_n(w, &a, shot, &x);
                            put_n(w, &y, shot, &z);
                        }
                        let init = if sub { mask } else { N::ZERO };
                        let value = (product & mask) ^ init;
                        put_n(&mut input, &out, shot, &init);
                        put_n(&mut expected, &out, shot, &value);
                    }
                    for inverse in [false, true] {
                        b.play(&rec, inverse);
                        b.flush_dependency();
                        let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
                        assert_eq!(sim.phase, 0);
                        assert_eq!(sim.q, expected, "al={al} bl={bl} ol={ol} np={np} sub={sub} inverse={inverse}");
                        std::mem::swap(&mut input, &mut expected);
                        b.ops.clear();
                    }
                }
            }
        }
    }

    #[test]
    fn lehmer_recorded_product_correction() {
        for sub in [false, true] {
            for pool_len in [0, 2, 16] {
                let mut b = B::new();
                let a = b.alloc_n(3);
                let y = b.alloc_n(3);
                let out = b.alloc_n(5);
                let c0 = b.alloc();
                let h = b.alloc();
                let pool = b.alloc_n(pool_len);
                let dirty = b.alloc_n(16);
                let peak = b.peak;
                b.begin();
                top_prod_acc_signed_general(&mut b, &out, &a, &y, 1, sub, c0, h, &pool, &dirty);
                let rec = b.end();
                assert_eq!(peak, b.peak);
                b.play(&rec, false);
                b.flush_dependency();
                let mut initial = vec![0u64; b.width() as usize];
                for (i, q) in dirty.iter().enumerate() {
                    initial[q.0 as usize] = 0x68fd_555a_f502_ac78u64.rotate_left(i as u32);
                }
                for shot in 0..64 {
                    put_n(&mut initial, &a, shot, &N::from((shot % 8) as u64));
                    put_n(&mut initial, &y, shot, &N::from((shot / 8) as u64));
                    put_n(&mut initial, &out, shot, &N::from((shot % 32) as u64));
                }
                let mut expected = initial.clone();
                for shot in 0..64 {
                    let x = (shot % 8) as i64;
                    let y = (shot / 8) as i64;
                    // Compare the existing row-wise truncation at s_shift+1.
                    let mut delta = ((x << 3) >> 2) - (x >> 2);
                    for k in 0..3 {
                        delta += (2 * ((y >> k) & 1) - 1) * ((x << k) >> 2);
                    }
                    let v = (shot as i64 + if sub { -delta } else { delta }) & 31;
                    put_n(&mut expected, &out, shot, &N::from(v as u64));
                }
                let sim = run(&b.ops, initial.len(), &|w| w.copy_from_slice(&initial));
                assert_eq!(sim.phase, 0);
                assert_eq!(sim.q, expected, "sub={sub} pool={pool_len}");
            }
        }
    }

    #[test]
    fn lehmer_saved_reflections() {
        let mut rng = Rng::new(0x3ef1);
        for (n, k) in [(7, 3), (8, 5), (19, 6), (41, 5), (11, 64), (13, 65)] {
            for discard in [0, 1, n / 2, n - 1] {
                for down in [false, true] {
                    for budget in [0, 1, n, n * (k + 1)] {
                        let mut b = B::new();
                        let v = b.alloc_n(n);
                        let shift = b.alloc_n(k);
                        let out = b.alloc_n(n - discard);
                        let pool = b.alloc_n(budget);
                        let peak = b.peak;
                        // Mirror a partial view to read the low slice
                        // after a downward rotation. Full views run
                        // both orders of the reflection network directly.
                        let mirror = down && discard != 0;
                        let mut view = v.clone();
                        if mirror { view.reverse(); }
                        let mut saved = pool.iter();
                        b.begin();
                        rotate_reflections(&mut b, &view, &shift, down && !mirror, discard, &mut saved);
                        let align = b.end();
                        let used = budget - saved.len();
                        b.play(&align, false);
                        b.flush_dependency();
                        let forward = b.tof as usize;
                        for (&x, &y) in view[discard..].iter().zip(&out) { b.cx(x, y); }
                        b.flush_dependency();
                        b.play(&align, true);
                        b.flush_dependency();
                        assert_eq!(b.peak, peak);
                        assert_eq!(b.tof as usize, 2 * forward - used);
                        let mut input = vec![0; b.width() as usize];
                        for q in v.iter().chain(&shift).chain(&out) { input[q.0 as usize] = rng.next(); }
                        let mut expected = input.clone();
                        for shot in 0..64 {
                            let s = shift.iter().rev().fold(0, |r, q| {
                                (2 * r + ((input[q.0 as usize] >> shot) & 1) as usize) % n
                            });
                            for (i, q) in out.iter().enumerate() {
                                let dst = if mirror { n - 1 - discard - i } else { discard + i };
                                let src = if down { (dst + s) % n } else { (dst + n - s) % n };
                                expected[q.0 as usize] ^= input[v[src].0 as usize] & (1u64 << shot);
                            }
                        }
                        let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
                        assert_eq!(sim.phase, 0);
                        assert_eq!(sim.q, expected, "n={n} k={k} cut={discard} down={down} pool={budget}");
                    }
                }
            }
        }
    }

    #[test]
    fn lehmer_barrel_reflections() {
        let mut rng = Rng::new(0x9ace);
        for n in (0..=34).chain([47, 63, 64, 65, 128, 153, 256, 278]) {
            for k in 0..=6 {
                for down in [false, true] {
                    let mut b = B::new();
                    let v = b.alloc_n(n);
                    let amt = b.alloc_n(k);
                    let peak = b.peak;
                    barrel_rot(&mut b, &v, &amt, down);
                    b.flush_dependency();
                    assert_eq!(b.peak, peak);
                    let old: usize = (0..k).map(|j| {
                        let (mut a, mut r) = (n, 1usize << j);
                        while r != 0 { (a, r) = (r, a % r); }
                        n.saturating_sub(a)
                    }).sum();
                    assert!(b.tof as usize <= old, "n={n} k={k}");
                    let mut input = vec![0; n + k];
                    for x in &mut input[..n] { *x = rng.next(); }
                    for shot in 0..64 { put_n(&mut input, &amt, shot, &N::from(shot)); }
                    let mut expected = input.clone();
                    for shot in 0..64 {
                        let shift = shot & ((1 << k) - 1);
                        for i in 0..n {
                            let src = if down { (i + shift) % n } else { (i + n - shift % n) % n };
                            let mask = 1u64 << shot;
                            expected[i] = (expected[i] & !mask) | (input[src] & mask);
                        }
                    }
                    let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, expected, "n={n} k={k} down={down}");
                }
            }
        }
    }

    #[test]
    fn lehmer_barrel_high_slice() {
        let mut rng = Rng::new(0x1eaf);
        for n in (1..=20).chain([31, 32, 33, 47, 56, 61]) {
            for cut in 0..=n {
                let mut b = B::new();
                let v = b.alloc_n(n);
                let amt = b.alloc_n(6);
                b.begin();
                barrel_high(&mut b, &v, &amt, cut);
                let rot = b.end();
                b.play(&rot, false);
                b.flush_dependency();
                let end = b.ops.len();
                b.play(&rot, true);
                b.flush_dependency();
                let mut init = vec![0u64; n + 6];
                for word in &mut init[..n] { *word = rng.next(); }
                for shot in 0..64 { put_n(&mut init, &amt, shot, &N::from(shot)); }
                let sim = run(&b.ops[..end], init.len(), &|w| w.copy_from_slice(&init));
                assert_eq!(sim.phase, 0);
                assert_eq!(&sim.q[n..], &init[n..]);
                for shot in 0..64 {
                    for i in cut..n {
                        let j = (i + n - shot % n) % n;
                        assert_eq!((sim.q[i] ^ init[j]) >> shot & 1, 0, "n={n} cut={cut} shift={shot}");
                    }
                }
                let undo = run(&b.ops[end..], init.len(), &|w| w.copy_from_slice(&sim.q));
                assert_eq!(undo.q, init);
                assert_eq!(undo.phase, 0);
            }
        }
    }

    #[test]
    fn lehmer_zero_prefix_gate_test() {
        for (width, cap, borrowed) in [(6, 0, 8), (6, 6, 8), (27, 26, 8), (27, 26, 26),
                                       (27, 31, 26), (33, 33, 32)] {
            for (gated, clean) in [(false, 0), (true, 0), (false, 32), (true, 32)] {
                let mut b = B::new();
                let x = b.alloc_n(width);
                let ez = b.alloc_n(5);
                let tmp = b.alloc();
                let g = b.alloc();
                let dirty = b.alloc_n(borrowed);
                let pool = b.alloc_n(clean);
                let bits = count_bits(&ez, cap.min(width));
                v2_probe_pool(&mut b, &x, bits, cap, gated.then_some(g), tmp, &pool, &dirty);
                b.flush_dependency();
                let mut initial = vec![0u64; b.width() as usize];
                for (i, q) in dirty.iter().enumerate() {
                    initial[q.0 as usize] = 0xbd89_407c_22af_54c3u64.rotate_left(i as u32);
                }
                initial[g.0 as usize] = 0xffff_ffff_0000_0000;
                let mut expected = initial.clone();
                for shot in 0..64 {
                    // First nonzero bit at each position, including the all-zero case.
                    let r = (shot % 32).min(width);
                    let v = (0b10101u64 << r) & ((1u64 << width) - 1);
                    put_n(&mut initial, &x, shot, &N::from(v));
                    put_n(&mut expected, &x, shot, &N::from(v));
                    let count = if gated && shot < 32 { 0 } else { r.min(cap).min(31) };
                    put_n(&mut expected, &ez, shot, &N::from(count as u64));
                }
                let sim = run(&b.ops, initial.len(), &|w| w.copy_from_slice(&initial));
                assert_eq!(sim.phase, 0);
                assert_eq!(sim.q, expected, "cap={cap} gated={gated} borrowed={borrowed}");
            }
        }
    }

    #[test]
    fn lehmer_trial_control_ladder() {
        for n in 1usize..=8 {
            for size in [0, n.saturating_sub(3), n.saturating_sub(2), n] {
                let mut b = B::new();
                let ctrls = b.alloc_n(n);
                let out = b.alloc();
                let pool = b.alloc_n(size);
                let dirty = b.alloc_n(8);
                trial_mcx(&mut b, &ctrls, out, &pool, &dirty);
                b.flush_dependency();
                check_euclid_cases(&b, &dirty, 2 << n, |i, shot, input, output| {
                    let x = i >> 1;
                    let bit = i & 1;
                    for w in [&mut *input, &mut *output] { put_n(w, &ctrls, shot, &N::from(x)); }
                    put_n(input, &[out], shot, &N::from(bit));
                    put_n(output, &[out], shot, &N::from(bit ^ usize::from(x == (1 << n) - 1)));
                });
            }
        }
    }

    #[test]
    fn lehmer_compact_division_exhaustive() {
        for (n, m) in [(1, 1), (4, 1), (4, 2), (5, 3), (4, 4)] {
            for (gated, np) in [(false, 0), (false, 16), (true, 1), (true, 3), (true, 16)] {
                for inverse in [false, true] {
                    let mut b = B::new();
                    let a = b.alloc_n(n);
                    let d = b.alloc_n(n);
                    let q = b.alloc_n(m);
                    let g = b.alloc();
                    let (c0, h) = (b.alloc(), b.alloc());
                    let pool = b.alloc_n(np);
                    let dirty = b.alloc_n(16);
                    let op = if inverse { div_rem_inv } else { div_rem_fixed };
                    op(&mut b, &a, &d, &q, gated.then_some(g), c0, h, &pool, &dirty);
                    b.flush_dependency();
                    // One clean active quotient and every inactive quotient.
                    let states = 1 + if gated { 1 << m } else { 0 };
                    check_euclid_cases(&b, &dirty, states << (2 * n), |i, shot, input, output| {
                        let (from, to) = if inverse { (output, input) } else { (input, output) };
                        let mode = i % states;
                        let x = (i / states) & ((1 << n) - 1);
                        let y = (i / states) >> n;
                        let limit = (1 << m) - 1;
                        let digit = x.checked_div(y).unwrap_or(limit).min(limit);
                        for w in [&mut *from, &mut *to] {
                            put_n(w, &[g], shot, &N::from(usize::from(mode == 0)));
                            put_n(w, &d, shot, &N::from(y));
                        }
                        put_n(from, &a, shot, &N::from(x));
                        if mode == 0 {
                            put_n(to, &a, shot, &N::from(x - digit * y));
                            put_n(to, &q, shot, &N::from(digit));
                        } else {
                            put_n(to, &a, shot, &N::from(x));
                            put_n(from, &q, shot, &N::from(mode - 1));
                            put_n(to, &q, shot, &N::from(mode - 1));
                        }
                    });
                }
            }
        }
    }

    // Disabled division must also preserve a nonzero quotient: step 0 can
    // feed the inverse an unmasked prediction on the non-fused path.
    #[test]
    fn lehmer_nr_guard_exhaustive() {
        for (al, dl, ql) in [(1, 1, 1), (3, 5, 1), (5, 5, 1), (6, 5, 1), (6, 4, 1),
                              (3, 5, 3), (4, 3, 4), (6, 3, 3), (7, 2, 2)] {
            for np in [0, 3, 16] {
                let mut b = B::new();
                let a = b.alloc_n(al);
                let d = b.alloc_n(dl);
                let q = b.alloc_n(ql);
                let g = b.alloc();
                let (c0, h) = (b.alloc(), b.alloc());
                let pool = b.alloc_n(np);
                let dirty = b.alloc_n(16);
                div_rem_nr(&mut b, &a, &d, &q, Some(g), c0, h, &pool, &dirty);
                b.flush_dependency();
                let split = b.ops.len();
                div_rem_nr_inv(&mut b, &a, &d, &q, Some(g), c0, h, &pool, &dirty);
                b.flush_dependency();
                for base in (0..1usize << (al + dl + ql)).step_by(64) {
                    for active in [false, true] {
                        let mut init = vec![0u64; b.width() as usize];
                        for (i, wire) in dirty.iter().enumerate() {
                            init[wire.0 as usize] = 0x6b35_8ef1_970a_a4b2u64.rotate_left(i as u32);
                        }
                        let mut want = init.clone();
                        for shot in 0..64 {
                            let bits = base + shot;
                            let x = bits & ((1 << al) - 1);
                            let y = (bits >> al) & ((1 << dl) - 1);
                            let z = (bits >> (al + dl)) & ((1 << ql) - 1);
                            if active && (y == 0 || x >= y << ql || z != 0) { continue; }
                            for w in [&mut init, &mut want] {
                                if active { w[g.0 as usize] |= 1 << shot; }
                                put_n(w, &d, shot, &N::from(y));
                            }
                            put_n(&mut init, &a, shot, &N::from(x));
                            put_n(&mut init, &q, shot, &N::from(z));
                            put_n(&mut want, &a, shot, &N::from(if active { x % y } else { x }));
                            put_n(&mut want, &q, shot, &N::from(if active { x / y } else { z }));
                        }
                        for (ops, from, to) in [(&b.ops[..split], &init, &want), (&b.ops[split..], &want, &init)] {
                            let sim = run(ops, from.len(), &|w| w.copy_from_slice(from));
                            assert_eq!(sim.phase, 0);
                            assert_eq!(&sim.q, to, "al={al} dl={dl} ql={ql} np={np} active={active}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn lehmer_wave4_digit_scratch() {
        for inv in [false, true] {
            for clean in [0, 4, 16] {
                let mut b = B::new();
                let a = b.alloc_n(5);
                let d = b.alloc_n(3);
                let q = b.alloc_n(4);
                let g = b.alloc();
                let c0 = b.alloc();
                let h = b.alloc();
                let pool = b.alloc_n(clean);
                let dirty = b.alloc_n(16);
                step0_division(&mut b, &a, &d, &q, g, c0, h, &pool, &dirty, &[], inv);
                b.flush_dependency();
                check_euclid_cases(&b, &dirty, 512, |i, shot, input, output| {
                    let (x, v) = (i & 31, i >> 5 & 7);
                    let on = i >= 256 && x < v*16;
                    let (r, digit) = if on { (x % v, x / v) } else { (x, 0) };
                    for state in [&mut *input, &mut *output] {
                        put_n(state, &d, shot, &N::from(v));
                        put_n(state, &[g], shot, &N::from(on as u64));
                    }
                    let (full, split) = if inv { (output, input) } else { (input, output) };
                    put_n(full, &a, shot, &N::from(x));
                    put_n(split, &a, shot, &N::from(r));
                    put_n(split, &q, shot, &N::from(digit));
                });
            }
        }
    }

    #[test]
    fn lehmer_div_rem_nr_inactive_dirty_quotient() {
        for inverse in [false, true] {
            for pool_len in [0, 16] {
                let mut b = B::new();
                let a = b.alloc_n(3);
                let d = b.alloc_n(2);
                let q = b.alloc_n(3);
                let g = b.alloc();
                let c0 = b.alloc();
                let h = b.alloc();
                let pool = b.alloc_n(pool_len);
                let dirty = b.alloc_n(16);
                let op = if inverse { div_rem_nr_inv } else { div_rem_nr };
                op(&mut b, &a, &d, &q, Some(g), c0, h, &pool, &dirty);
                b.flush_dependency();
                for dv in 0..4u64 {
                    let mut initial = vec![0u64; b.width() as usize];
                    for shot in 0..64 {
                        put_n(&mut initial, &a, shot, &N::from((shot & 7) as u64));
                        put_n(&mut initial, &q, shot, &N::from((shot >> 3) as u64));
                        put_n(&mut initial, &d, shot, &N::from(dv));
                    }
                    for (idx, wire) in dirty.iter().enumerate() {
                        initial[wire.0 as usize] = 0xb3ac_19ea_87b6_d5f3u64.rotate_left(idx as u32);
                    }
                    let sim = run(&b.ops, initial.len(), &|w| w.copy_from_slice(&initial));
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, initial, "disabled NR inverse={inverse} d={dv}");
                }
            }
        }
    }

    /// Gate-level 64-shot exact quantum test of `map_cp_fixed` + `qy_to_tj_inplace` on real secp256k1 B=8 Lehmer macro-steps!
    #[test]
    fn lehmer_map_and_qy_gate_test() {
        let pp = p();
        let mut rng = Rng::new(2026);
        let b_step = 8usize;
        let col_i = 8usize; // midpoint-ish HR column: bl(t_j) ~ 56..64, bl(r_j) ~ 192..200!
        let ti = N::from(1u64) << (b_step * col_i);

        // Generate 64 real secp256k1 B=8 macro-steps at column col_i = 8!
        struct Case { z: N, x_old: N, y_old: N, z_new: N, x_new: N, y_new: N, a: u64, c: u64, m_par: u64 }
        let mut cases = Vec::new();
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let (mut r, mut t) = (vec![pp, xr], vec![N::ZERO, N::from(1u64)]);
            while !r[r.len() - 1].is_zero() {
                let n = r.len();
                let q = r[n - 2] / r[n - 1];
                let rn = r[n - 2] - q * r[n - 1];
                let tn = t[n - 2] + q * t[n - 1];
                r.push(rn); t.push(tn);
            }
            let nn = r.len() - 1;
            let tprev = N::from(1u64) << (b_step * (col_i - 1));
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < tprev { j += 1; }
            let mut jp = j;
            let (mut a, mut c) = (1u64, 0u64);
            while jp + 1 < nn && t[jp + 1] < ti {
                let q = (r[jp - 1] / r[jp]).as_limbs()[0];
                let na = c;
                let nc = a + q * c;
                a = na; c = nc;
                jp += 1;
            }
            let m = jp - j;
            if m == 0 || c == 0 || c >= (1 << b_step) || a >= (1 << b_step) { continue; }
            // Check v2 <= 15 for fixed emax=15 test
            if t[jp].trailing_zeros() > 15 || t[j].trailing_zeros() > 15 { continue; }
            cases.push(Case {
                z: r[j], x_old: t[j - 1], y_old: t[j],
                z_new: r[jp], x_new: t[jp], y_new: t[jp - 1],
                a, c, m_par: (m & 1) as u64,
            });
        }

        // Build reversible circuit:
        //   1. Start with y_reg = t_{jp-1} (y_new), q_reg = t_{jp} (x_new), z = r_j (z), a, c, m_par
        //   2. qy_to_tj_inplace: transforms y_reg from t_{jp-1} -> t_j (y_old) IN PLACE!
        //   3. map_cp_fixed: transforms z from r_j -> r_{jp} (z_new) IN PLACE using (q_reg = t_{jp}, y_reg = t_j, c, m_par)!
        //   4. Inverse qy_to_tj_inplace: restores y_reg from t_j -> t_{jp-1} (y_new) IN PLACE!
        let l_z = 220usize;   // >= max(bl(r_j) + v2(x_new), bl(r_jp) + v2(y)) at col 8 (~200 + 15)
        let l_q = 64usize;    // t_{jp} < 2^64 at col 8!
        let l_y = 72usize;    // holds c * t_{jp-1} (< 2^72) during qy_to_tj_inplace!
        let emax = 15usize;

        let mut b = B::new();
        let z_reg = b.alloc_n(l_z);
        let q_reg = b.alloc_n(l_q);
        let y_reg = b.alloc_n(l_y);
        let a_reg = b.alloc_n(b_step);
        let c_reg = b.alloc_n(b_step);
        let m_par = b.alloc();
        let ez = b.alloc_n(4);
        let epre = b.alloc_n(4);
        let tmp = b.alloc();
        let cflag = b.alloc();
        let dirty = b.alloc_n(256); // simulates y_ec dirty qubits!

        let tof0 = b.tof;
        b.begin();
        qy_to_tj_inplace(&mut b, &y_reg, &q_reg, &a_reg, &c_reg, m_par, &ez, &epre, tmp, cflag, &dirty);
        let qy_rec = b.end();
        b.play(&qy_rec, false);
        let tof_qy1 = b.tof - tof0;

        map_cp_fixed(&mut b, &z_reg, &q_reg, &y_reg, &c_reg, m_par, emax, &ez, &epre, tmp, cflag, &dirty);
        let tof_map = b.tof - tof0 - tof_qy1;

        b.play(&qy_rec, true);
        let tof_qy2 = b.tof - tof0 - tof_qy1 - tof_map;
        b.flush_dependency();

        eprintln!(
            "LEHMER COL-8 (B=8) GATE TEST: peak_Q={} | qy_fwd={} T | map_cp={} T | qy_inv={} T | TOTAL_MAP_STAGE={} T",
            b.peak, tof_qy1, tof_map, tof_qy2, b.tof
        );

        let mut init_dirty = vec![N::ZERO; 64];
        for s in 0..64 { init_dirty[s] = rng.below(256); }
        let do_init = |w: &mut Vec<u64>| {
            for (s, cs) in cases.iter().enumerate() {
                put_n(w, &z_reg, s, &cs.z);
                put_n(w, &q_reg, s, &cs.x_new);
                put_n(w, &y_reg, s, &cs.y_new);
                put_n(w, &a_reg, s, &N::from(cs.a));
                put_n(w, &c_reg, s, &N::from(cs.c));
                if cs.m_par == 1 { w[m_par.0 as usize] |= 1 << s; }
                put_n(w, &dirty, s, &init_dirty[s]);
            }
        };
        let mut sim = run(&b.ops, b.peak as usize, &do_init);

        assert_eq!(sim.phase, 0, "PHASE ERROR: {:016x}", sim.phase);
        for (s, cs) in cases.iter().enumerate() {
            let gz = get_n(&mut sim.q, &z_reg, s);
            let gq = get_n(&mut sim.q, &q_reg, s);
            let gy = get_n(&mut sim.q, &y_reg, s);
            let ga = get_n(&mut sim.q, &a_reg, s);
            let gc = get_n(&mut sim.q, &c_reg, s);
            let gd = get_n(&mut sim.q, &dirty, s);
            let gez = get_n(&mut sim.q, &ez, s);
            let gep = get_n(&mut sim.q, &epre, s);
            assert_eq!(gz, cs.z_new, "shot {s}: z_new mismatch");
            assert_eq!(gq, cs.x_new, "shot {s}: q_reg (t_jp) corrupted");
            assert_eq!(gy, cs.y_new, "shot {s}: y_reg (t_{{jp-1}}) corrupted");
            assert_eq!(ga, N::from(cs.a), "shot {s}: a corrupted");
            assert_eq!(gc, N::from(cs.c), "shot {s}: c corrupted");
            assert_eq!(gd, init_dirty[s], "shot {s}: dirty register corrupted!");
            assert!(gez.is_zero() && gep.is_zero(), "shot {s}: clean ancilla not zero! ez={gez} epre={gep} c={} v2c={} v2x={} v2y={}", cs.c, cs.c.trailing_zeros(), cs.x_new.trailing_zeros(), cs.y_old.trailing_zeros());
            assert_eq!((sim.q[tmp.0 as usize] >> s) & 1, 0, "shot {s}: tmp not zero!");
            assert_eq!((sim.q[cflag.0 as usize] >> s) & 1, 0, "shot {s}: cflag not zero!");
        }
        eprintln!("ALL 64 REAL SECP256K1 B=8 MACRO-STEPS PASSED 100.000% (ZERO PHASE, ZERO ANCILLA, EXACT DIRTY RESTORE)!");
    }

    #[test]
    fn lehmer_fast_col_bench_test() {
        let pp = p();
        let mut rng = Rng::new(2026);
        let b_step = 8usize;
        let col_i = 8usize;
        let ti = N::from(1u64) << (b_step * col_i);

        struct Case { z: N, y_old: N, z_new: N, x_new: N, y_new: N, a: u64, c: u64, m_par: u64 }
        let mut cases = Vec::new();
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let (mut r, mut t) = (vec![pp, xr], vec![N::ZERO, N::from(1u64)]);
            while !r[r.len() - 1].is_zero() {
                let n = r.len();
                let q = r[n - 2] / r[n - 1];
                let rn = r[n - 2] - q * r[n - 1];
                let tn = t[n - 2] + q * t[n - 1];
                r.push(rn); t.push(tn);
            }
            let nn = r.len() - 1;
            let tprev = N::from(1u64) << (b_step * (col_i - 1));
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < tprev { j += 1; }
            let mut jp = j;
            let (mut a, mut c) = (1u64, 0u64);
            while jp + 1 < nn && t[jp + 1] < ti {
                let q = (r[jp - 1] / r[jp]).as_limbs()[0];
                let na = c;
                let nc = a + q * c;
                a = na; c = nc;
                jp += 1;
            }
            let m = jp - j;
            if m == 0 || c == 0 || c >= (1 << b_step) || a >= (1 << b_step) { continue; }
            if t[jp].trailing_zeros() > 15 || t[j].trailing_zeros() > 15 { continue; }
            cases.push(Case {
                z: r[j], y_old: t[j], z_new: r[jp], x_new: t[jp], y_new: t[jp - 1],
                a, c, m_par: (m & 1) as u64,
            });
        }

        let l_z = 220usize;
        let l_q = 64usize;
        let l_y = 72usize;
        let emax = 15usize;
        let tail = 28usize;

        let mut b = B::new();
        let z_reg = b.alloc_n(l_z);
        let q_reg = b.alloc_n(l_q);
        let y_reg = b.alloc_n(l_y);
        let a_reg = b.alloc_n(b_step);
        let c_reg = b.alloc_n(b_step);
        let m_par = b.alloc();
        let ez = b.alloc_n(4);
        let tmp = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let pool = b.alloc_n(28);
        let dirty = b.alloc_n(256);

        let tof0 = b.tof;
        b.begin();
        qy_to_tj_fast(&mut b, &y_reg, &q_reg, &a_reg, &c_reg, m_par, 256, &ez, tmp, c0, h, &pool, &dirty);
        let qy_rec = b.end();
        b.play(&qy_rec, false);
        let tof_qy1 = b.tof - tof0;

        map_cp_fast(&mut b, &z_reg, &q_reg, &y_reg, &c_reg, m_par, emax, tail, &ez, tmp, c0, h, &pool, &dirty);
        let tof_map = b.tof - tof0 - tof_qy1;

        b.play(&qy_rec, true);
        let tof_qy2 = b.tof - tof0 - tof_qy1 - tof_map;
        b.flush_dependency();

        eprintln!(
            "FAST COL-8 (B=8, tail={}, pool={}): peak_Q={} | qy_fwd={} T | map_cp={} T | qy_inv={} T | TOTAL={} T",
            tail, pool.len(), b.peak, tof_qy1, tof_map, tof_qy2, b.tof
        );

        let mut init_dirty = vec![N::ZERO; 64];
        for s in 0..64 { init_dirty[s] = rng.below(256); }
        let do_init = |w: &mut Vec<u64>| {
            for (s, cs) in cases.iter().enumerate() {
                put_n(w, &z_reg, s, &cs.z);
                put_n(w, &q_reg, s, &cs.x_new);
                put_n(w, &y_reg, s, &cs.y_new);
                put_n(w, &a_reg, s, &N::from(cs.a));
                put_n(w, &c_reg, s, &N::from(cs.c));
                if cs.m_par == 1 { w[m_par.0 as usize] |= 1 << s; }
                put_n(w, &dirty, s, &init_dirty[s]);
            }
        };
        let mut sim = run(&b.ops, b.peak as usize, &do_init);
        assert_eq!(sim.phase, 0, "PHASE ERROR: {:016x}", sim.phase);
        for (s, cs) in cases.iter().enumerate() {
            assert_eq!(get_n(&mut sim.q, &z_reg, s), cs.z_new, "shot {s}: z_new mismatch");
            assert_eq!(get_n(&mut sim.q, &q_reg, s), cs.x_new, "shot {s}: q_reg corrupted");
            assert_eq!(get_n(&mut sim.q, &y_reg, s), cs.y_new, "shot {s}: y_reg corrupted");
            assert_eq!(get_n(&mut sim.q, &dirty, s), init_dirty[s], "shot {s}: dirty corrupted");
            assert!(get_n(&mut sim.q, &ez, s).is_zero(), "shot {s}: ez not zero");
            assert!(get_n(&mut sim.q, &pool, s).is_zero(), "shot {s}: pool not zero");
        }
        eprintln!("ALL 64 FAST COL-8 SHOTS PASSED 100.000%!");

        // Now measure exact Toffoli sum across ALL 16 B=8 columns (half-traversal H map stage)!
        let mut total_h_maps = 0u64;
        for ci in 1..=16usize {
            let lz = (256 - 8 * (ci - 1) + 16).min(264);
            let lq = 8 * ci;
            let ly = lq + 8;
            let mut bc = B::new();
            let zr = bc.alloc_n(lz);
            let qr = bc.alloc_n(lq);
            let yr = bc.alloc_n(ly);
            let ar = bc.alloc_n(8);
            let cr = bc.alloc_n(8);
            let mp = bc.alloc();
            let ezz = bc.alloc_n(4);
            let tt = bc.alloc();
            let cc0 = bc.alloc();
            let hh = bc.alloc();
            let ppool = bc.alloc_n(28);
            let dd = bc.alloc_n(268);
            bc.begin();
            qy_to_tj_fast(&mut bc, &yr, &qr, &ar, &cr, mp, 256, &ezz, tt, cc0, hh, &ppool, &dd);
            let qr_rec = bc.end();
            bc.play(&qr_rec, false);
            map_cp_fast(&mut bc, &zr, &qr, &yr, &cr, mp, 15, tail, &ezz, tt, cc0, hh, &ppool, &dd);
            bc.play(&qr_rec, true);
            bc.flush_dependency();
            total_h_maps += bc.tof;
            eprintln!("  col {:2}: l_z={:3} l_q={:3} -> {:6} T", ci, lz, lq, bc.tof);
        }
        eprintln!(
            "EXACT SUM OF ALL 16 B=8 MAP STAGES: H={} T | F (=2H)={} T | 4*F (FULL EC POINT ADD MAPS)={} T!",
            total_h_maps, total_h_maps * 2, total_h_maps * 8
        );
    }

    /// 64-shot exact quantum gate test of `step0_predict_and_advance` (including BOTH active AND m=0 NO-OP real secp256k1 shots!).
    #[test]
    fn lehmer_step0_gate_test() {
        let pp = p();
        let mut rng = Rng::new(777);
        let b_step = 8usize;
        let col_i = 8usize;
        let tprev = b_step * (col_i - 1); // 56
        let ti = b_step * col_i;          // 64
        let tprev_lim = N::from(1u64) << tprev;
        let ti_lim = N::from(1u64) << ti;

        struct S0Case { rj: N, tm1: N, tj: N, ok: bool, exp_y: N, exp_q: N }
        let mut cases = Vec::new();
        let mut n_noop = 0usize;
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let (mut r, mut t) = (vec![pp, xr], vec![N::ZERO, N::from(1u64)]);
            while !r[r.len() - 1].is_zero() {
                let n = r.len();
                let q = r[n - 2] / r[n - 1];
                let rn = r[n - 2] - q * r[n - 1];
                let tn = t[n - 2] + q * t[n - 1];
                r.push(rn); t.push(tn);
            }
            let nn = r.len() - 1;
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < tprev_lim { j += 1; }
            let ok = j + 1 < nn && t[j + 1] < ti_lim;
            // Ensure we test at least 8 real m=0 NO-OP shots!
            if !ok { n_noop += 1; } else if cases.len() >= 56 && n_noop < 8 { continue; }
            let (exp_y, exp_q) = if ok { (t[j], t[j + 1]) } else { (t[j - 1], t[j]) };
            cases.push(S0Case { rj: r[j], tm1: t[j - 1], tj: t[j], ok, exp_y, exp_q });
        }

        let mut b = B::new();
        let r_reg = b.alloc_n(256 - tprev);
        let y_reg = b.alloc_n(ti);
        let q_reg = b.alloc_n(ti);
        let step0_ok = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let pool = b.alloc_n(16);
        let dirty = b.alloc_n(256);

        let tof0 = b.tof;
        step0_predict_and_advance(&mut b, &r_reg, &y_reg, &q_reg, tprev, ti, 28, 20, step0_ok, c0, h, &pool, &dirty);
        b.flush_dependency();
        eprintln!(
            "STEP 1.0 GATE TEST (col=8, B=8, w=28, {} active + {} noop): peak_Q={} (excl dirty={}) | tof={} T",
            64 - n_noop, n_noop, b.peak, b.peak - 256, b.tof - tof0
        );

        let mut init_dirty = vec![N::ZERO; 64];
        for s in 0..64 { init_dirty[s] = rng.below(256); }
        let mut sim = run(&b.ops, b.peak as usize, &|w| {
            for (s, cs) in cases.iter().enumerate() {
                put_n(w, &r_reg, s, &cs.rj);
                put_n(w, &y_reg, s, &cs.tm1);
                put_n(w, &q_reg, s, &cs.tj);
                put_n(w, &dirty, s, &init_dirty[s]);
            }
        });
        assert_eq!(sim.phase, 0, "PHASE ERROR: {:016x}", sim.phase);
        for (s, cs) in cases.iter().enumerate() {
            let g_ok = ((sim.q[step0_ok.0 as usize] >> s) & 1) == 1;
            let gy = get_n(&mut sim.q, &y_reg, s);
            let gq = get_n(&mut sim.q, &q_reg, s);
            let gr = get_n(&mut sim.q, &r_reg, s);
            let gd = get_n(&mut sim.q, &dirty, s);
            assert_eq!(g_ok, cs.ok, "shot {s}: step0_ok mismatch");
            assert_eq!(gy, cs.exp_y, "shot {s}: y_reg mismatch (ok={})", cs.ok);
            assert_eq!(gq, cs.exp_q, "shot {s}: q_reg mismatch (ok={})", cs.ok);
            assert_eq!(gr, cs.rj, "shot {s}: r_reg corrupted");
            assert_eq!(gd, init_dirty[s], "shot {s}: dirty corrupted");
            assert!(get_n(&mut sim.q, &pool, s).is_zero(), "shot {s}: pool not zero");
        }
        eprintln!("ALL 64 STEP 1.0 SHOTS ({} ACTIVE + {} NOOP) PASSED 100.000%!", 64 - n_noop, n_noop);
    }

    /// 64-shot exact quantum gate test of a FULL `h_col` (ALL 5 STAGES!) on real secp256k1 B=8 col-8
    /// AND B=4 col-16 inputs (including BOTH active AND m=0 NO-OP shots)!
    #[test]
    fn lehmer_full_h_col_gate_test() {
        let pp = p();
        let mut rng = Rng::new(2026);
        for &(label, tprev, ti, b_step, w, q0_bits, m_lim, emax, tail, n_ring) in &[
            ("COL-8  (B=8)", 56usize, 64usize, 8usize, 26usize, 18usize, 11usize, 16usize, 28usize, 264usize),
            ("COL-14 (B=4)", 112usize, 116usize, 4usize, 20usize, 16usize, 6usize, 16usize, 28usize, 260usize),
            ("COL-16 (B=2)", 126usize, 128usize, 2usize, 16usize, 15usize, 3usize, 16usize, 28usize, 258usize),
        ] {
            let tprev_lim = N::from(1u64) << tprev;
            let ti_lim = N::from(1u64) << ti;

            struct HCase { rj: N, tm1: N, tj: N, r_exp: N, y_exp: N, q_exp: N, m_par: u64 }
            let mut cases = Vec::new();
            let mut n_noop = 0usize;
            while cases.len() < 64 {
                let mut xr = rng.below(256);
                if xr.is_zero() || xr >= pp { continue; }
                if xr > (pp >> 1) { xr = pp - xr; }
                let (mut r, mut t) = (vec![pp, xr], vec![N::ZERO, N::from(1u64)]);
                while !r[r.len() - 1].is_zero() {
                    let n = r.len();
                    let q = r[n - 2] / r[n - 1];
                    let rn = r[n - 2] - q * r[n - 1];
                    let tn = t[n - 2] + q * t[n - 1];
                    r.push(rn); t.push(tn);
                }
                let nn = r.len() - 1;
                let mut j = 1usize;
                while j + 1 < nn && t[j + 1] < tprev_lim { j += 1; }
                let mut jp = j;
                while jp + 1 < nn && t[jp + 1] < ti_lim { jp += 1; }
                let m = jp - j;
                if m == 0 { n_noop += 1; } else if cases.len() >= 56 && n_noop < 8 { continue; }
                if t[j].trailing_zeros() > emax || t[jp].trailing_zeros() > emax { continue; }
                if m > 0 && (r[j - 1] / r[j]).bit_len() > q0_bits { continue; }
                cases.push(HCase {
                    rj: r[j], tm1: t[j - 1], tj: t[j],
                    r_exp: r[jp], y_exp: t[jp - 1], q_exp: t[jp],
                    m_par: (m & 1) as u64,
                });
            }

            let mut b = B::new();
            let ring = b.alloc_n(n_ring);
            let q_reg = b.alloc_n(ti); // only ti bits live at this col!
            let sign_lane = b.alloc();
            let dirty = b.alloc_n(259); // exact NP = 259 passenger qubits!

            let tof0 = b.tof;
            h_col(&mut b, &ring, &q_reg, tprev, ti, b_step, w, q0_bits, m_lim, emax, tail, sign_lane, &dirty);
            b.flush_dependency();
            eprintln!(
                "FULL {} GATE TEST ({} active + {} noop): peak_Q={} | live_end={} | TOTAL_COL_TOF={} T",
                label, 64 - n_noop, n_noop, b.peak, b.live, b.tof - tof0
            );

            let mut init_dirty = vec![N::ZERO; 64];
            for s in 0..64 { init_dirty[s] = rng.below(256); }
            let y_in_sl: Vec<QubitId> = (0..tprev).map(|k| ring[n_ring - 1 - k]).collect();
            let y_out_sl: Vec<QubitId> = (0..ti).map(|k| ring[n_ring - 1 - k]).collect();

            let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
                for (s, cs) in cases.iter().enumerate() {
                    put_n(w_sim, &ring[0..256 - tprev], s, &cs.rj);
                    put_n(w_sim, &y_in_sl, s, &cs.tm1);
                    put_n(w_sim, &q_reg[0..tprev], s, &cs.tj);
                    put_n(w_sim, &dirty, s, &init_dirty[s]);
                }
            });
            assert_eq!(sim.phase, 0, "{label}: PHASE ERROR {:016x}", sim.phase);
            for (s, cs) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &ring[0..256 - ti], s);
                let gmid = get_n(&mut sim.q, &ring[256 - ti..n_ring - ti], s);
                let gy = get_n(&mut sim.q, &y_out_sl, s);
                let gq = get_n(&mut sim.q, &q_reg, s);
                let gp = (sim.q[sign_lane.0 as usize] >> s) & 1;
                let gd = get_n(&mut sim.q, &dirty, s);
                assert_eq!(gr, cs.r_exp, "{label} shot {s}: r_jp mismatch");
                assert!(gmid.is_zero(), "{label} shot {s}: ring gap not zero ({gmid})!");
                assert_eq!(gy, cs.y_exp, "{label} shot {s}: y_jp mismatch");
                assert_eq!(gq, cs.q_exp, "{label} shot {s}: q_jp mismatch");
                assert_eq!(gp, cs.m_par, "{label} shot {s}: sign_lane parity mismatch");
                assert_eq!(gd, init_dirty[s], "{label} shot {s}: dirty corrupted!");
            }
            eprintln!("  >>> ALL 64 SHOTS OF FULL {} PASSED 100.000% (ZERO PHASE, ZERO GARBAGE, EXACT DIRTY RESTORE)!", label);
        }
    }

    /// 64-shot exact quantum gate test of the ENTIRE 256-bit secp256k1 Self-Dual Modular Inverter
    /// `F = H^{-1} o SWITCH o H : |x>|0> -> |y>|sign>|0>` verifying `x * y === (-1)^sign (mod p)`!
    #[test]
    fn lehmer_full_f_inv_gate_test() {
        let pp = p();
        let mut rng = Rng::new(202612);
        let sched = tapered_schedule_24();

        // Generate 64 random 256-bit secp256k1 inputs x in (0, p/2]
        let mut xs = Vec::new();
        while xs.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            xs.push(xr);
        }

        let mut b = B::new();
        let ring = b.alloc_n(264);
        let sign_lane = b.alloc();
        let dirty = b.alloc_n(259); // exact NP = 259 passenger qubits!

        let tof0 = b.tof;
        f_self_dual_inv(&mut b, &ring, sign_lane, &sched, &dirty);
        b.flush_dependency();
        eprintln!(
            "=== FULL 256-BIT SECP256K1 SELF-DUAL INVERTER F = H^-1 o SWITCH o H ===\n  cols={} | peak_Q={} | live_end={} | TOTAL_F_TOF={} T | ops={}",
            sched.len(), b.peak, b.live, b.tof - tof0, b.ops.len()
        );

        let mut init_dirty = vec![N::ZERO; 64];
        for s in 0..64 { init_dirty[s] = rng.below(256); }
        let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
            for (s, x) in xs.iter().enumerate() {
                put_n(w_sim, &ring[0..256], s, x);
                put_n(w_sim, &dirty, s, &init_dirty[s]);
            }
        });

        let mut mm = 0usize;
        let mut dirty_err = 0usize;
        let mut gap_err = 0usize;
        for (s, &x) in xs.iter().enumerate() {
            let y = get_n(&mut sim.q, &ring[0..256], s);
            let gap = get_n(&mut sim.q, &ring[256..264], s);
            let par = (sim.q[sign_lane.0 as usize] >> s) & 1;
            let gd = get_n(&mut sim.q, &dirty, s);
            // Verify x * y === (-1)^par (mod p)!
            let prod = x.mul_mod(y, pp);
            let exp_prod = if par == 0 { N::from(1u64) } else { pp - N::from(1u64) };
            if prod != exp_prod {
                mm += 1;
                if mm <= 5 {
                    eprintln!("  SHOT {s} MISMATCH: par={par} prod={prod} exp={exp_prod} y={y}");
                }
            }
            if !gap.is_zero() { gap_err += 1; }
            if gd != init_dirty[s] { dirty_err += 1; }
        }
        eprintln!(
            "=== 64-SHOT EXACT QUANTUM RESULT: mm={}/64 | phase={:016x} | gap_err={} | dirty_err={} ===",
            mm, sim.phase, gap_err, dirty_err
        );
        assert_eq!(sim.phase, 0, "PHASE ERROR: {:016x}", sim.phase);
        assert_eq!(mm, 0, "MODULAR INVERSE MISMATCHES: {mm}/64");
        assert_eq!(gap_err, 0, "RING GAP GARBAGE: {gap_err}");
        assert_eq!(dirty_err, 0, "DIRTY CORRUPTION: {dirty_err}");
    }

    /// 64-shot exact quantum gate test of `div_rem_nr` and `div_rem_nr_inv` (ungated & gated, fwd & inv)
    /// plus direct Toffoli comparison against restoring `div_rem_fixed`!
    #[test]
    fn lehmer_div_rem_nr_test() {
        let mut rng = Rng::new(20260711);
        for &(al, dl, ql, gated) in &[
            (65usize, 64usize, 1usize, false),
            (65usize, 64usize, 1usize, true),
            (147usize, 128usize, 19usize, false),
            (147usize, 128usize, 19usize, true),
            (128usize, 128usize, 4usize, true),
            (96usize, 80usize, 24usize, true),
            (32usize, 32usize, 6usize, false),
        ] {
            let mut cases: Vec<(N, N, u64)> = Vec::with_capacity(64);
            for s in 0..64 {
                let d = {
                    let mut x = rng.below(dl);
                    if x.is_zero() { x = N::from(1u64); }
                    x
                };
                let g = if gated { (s & 1) as u64 } else { 1u64 };
                let a = if s == 0 {
                    N::ZERO
                } else if s == 1 {
                    d - N::from(1u64)
                } else if s == 2 {
                    d
                } else {
                    let q_lim = (N::from(1u64) << ql) - N::from(1u64);
                    let mut q = rng.below(ql);
                    if q > q_lim { q = q_lim; }
                    let r = rng.below(dl) % d;
                    let prod = q * d + r;
                    if prod.bit_len() <= al { prod } else { r }
                };
                cases.push((a, d, g));
            }

            // 1. Compare Toffoli count against restoring `div_rem_fixed`
            let tof_old = {
                let mut b = B::new();
                let a = b.alloc_n(al); let d = b.alloc_n(dl); let q = b.alloc_n(ql);
                let gq = if gated { Some(b.alloc()) } else { None };
                let c0 = b.alloc(); let h = b.alloc();
                let pool = b.alloc_n(48); let dirty = b.alloc_n(256);
                div_rem_fixed(&mut b, &a, &d, &q, gq, c0, h, &pool, &dirty);
                b.tof
            };

            // 2. Build and simulate `div_rem_nr`
            let mut b = B::new();
            let a = b.alloc_n(al); let d = b.alloc_n(dl); let q = b.alloc_n(ql);
            let gq = if gated { Some(b.alloc()) } else { None };
            let c0 = b.alloc(); let h = b.alloc();
            let pool = b.alloc_n(48); let dirty = b.alloc_n(256);
            div_rem_nr(&mut b, &a, &d, &q, gq, c0, h, &pool, &dirty);
            let tof_nr = b.tof;
            let pk_nr = b.peak;
            b.flush_dependency();

            let mut sim = run(&b.ops, pk_nr as usize, &|w| {
                for (s, (av, dv, gv)) in cases.iter().enumerate() {
                    put_n(w, &a, s, av);
                    put_n(w, &d, s, dv);
                    if let Some(gg) = gq {
                        if *gv == 1 { w[gg.0 as usize] |= 1 << s; }
                    }
                }
            });
            assert_eq!(sim.phase, 0, "div_rem_nr phase error ({al},{dl},{ql},{gated})");
            for (s, (av, dv, gv)) in cases.iter().enumerate() {
                let ga = get_n(&mut sim.q, &a, s);
                let gd = get_n(&mut sim.q, &d, s);
                let gq_v = get_n(&mut sim.q, &q, s);
                assert_eq!(gd, *dv, "d mutated shot {s}");
                if *gv == 1 {
                    assert_eq!(ga, *av % *dv, "rem mismatch shot {s} ({al},{dl},{ql},{gated})");
                    assert_eq!(gq_v, *av / *dv, "quot mismatch shot {s} ({al},{dl},{ql},{gated})");
                } else {
                    assert_eq!(ga, *av, "inactive a mutated shot {s}");
                    assert!(gq_v.is_zero(), "inactive q nonzero shot {s}");
                }
            }
            // Verify ALL ancillas returned to 0!
            let keep: std::collections::BTreeSet<u64> = a.iter().chain(d.iter()).chain(q.iter())
                .chain(gq.iter()).map(|x| x.0).collect();
            for wi in 0..pk_nr as usize {
                if !keep.contains(&(wi as u64)) {
                    assert_eq!(sim.q[wi], 0, "ancilla garbage on wire {wi} ({al},{dl},{ql},{gated})");
                }
            }

            // 3. Also test `div_rem_nr_inv` round-trip!
            let mut b2 = B::new();
            let a2 = b2.alloc_n(al); let d2 = b2.alloc_n(dl); let q2 = b2.alloc_n(ql);
            let gq2 = if gated { Some(b2.alloc()) } else { None };
            let c02 = b2.alloc(); let h2 = b2.alloc();
            let pool2 = b2.alloc_n(48); let dirty2 = b2.alloc_n(256);
            div_rem_nr_inv(&mut b2, &a2, &d2, &q2, gq2, c02, h2, &pool2, &dirty2);
            b2.flush_dependency();
            let mut sim2 = run(&b2.ops, b2.peak as usize, &|w| {
                for (s, (av, dv, gv)) in cases.iter().enumerate() {
                    if *gv == 1 {
                        put_n(w, &a2, s, &(*av % *dv));
                        put_n(w, &q2, s, &(*av / *dv));
                    } else {
                        put_n(w, &a2, s, av);
                    }
                    put_n(w, &d2, s, dv);
                    if let Some(gg) = gq2 {
                        if *gv == 1 { w[gg.0 as usize] |= 1 << s; }
                    }
                }
            });
            assert_eq!(sim2.phase, 0, "div_rem_nr_inv phase error");
            for (s, (av, _, _)) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim2.q, &a2, s), *av, "inv a mismatch shot {s}");
                assert!(get_n(&mut sim2.q, &q2, s).is_zero(), "inv q not erased shot {s}");
            }

            eprintln!(
                "div_rem_nr({al:3},{dl:3},{ql:2}, gated={gated:5}): old={tof_old:7} T -> nr={tof_nr:7} T ({:.2}x speedup!) PASS 64/64",
                tof_old as f64 / tof_nr as f64
            );
        }
    }

    #[test]
    fn lehmer_inplace_div() {
        let mut rng = Rng::new(20261214);
        // 1. Test div_rem_nr_inplace & div_rem_nr_inplace_inv (ungated, zero q_out)
        for &(al, dl, ql) in &[(142, 128, 13), (145, 128, 16), (150, 128, 21), (149, 128, 21), (153, 128, 22)] {
            let mut cases = Vec::with_capacity(64);
            for _ in 0..64 {
                let mut d = rng.below(dl);
                if d.is_zero() { d = N::from(1u64); }
                let mut q = rng.below(ql);
                if q >= (N::from(1u64) << ql) { q = N::ZERO; }
                let r = rng.below(dl) % d;
                let a = r + q * d;
                assert!(a.bit_len() <= al);
                cases.push((a, d, r, q));
            }
            let mut b = B::new();
            let a = b.alloc_n(al); let d = b.alloc_n(dl);
            let c0 = b.alloc(); let h = b.alloc();
            let pool = b.alloc_n(4); let dirty = b.alloc_n(200);
            div_rem_nr_inplace(&mut b, &a, &d, ql, c0, h, &pool, &dirty);
            b.flush_dependency();
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, (av, dv, _, _)) in cases.iter().enumerate() {
                    put_n(w, &a, s, av); put_n(w, &d, s, dv);
                }
            });
            assert_eq!(sim.phase, 0, "nr_inplace phase err");
            for (s, (_, dv, rv, qv)) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &d, s), *dv);
                assert_eq!(get_n(&mut sim.q, &a[..dl], s), *rv, "nr_inplace rem shot {s}");
                assert_eq!(get_n(&mut sim.q, &a[dl..dl+ql], s), *qv, "nr_inplace quot shot {s}");
                assert!(get_n(&mut sim.q, &a[dl+ql..], s).is_zero());
            }
            // Inverse roundtrip
            let mut b2 = B::new();
            let a2 = b2.alloc_n(al); let d2 = b2.alloc_n(dl);
            let c02 = b2.alloc(); let h2 = b2.alloc();
            let pool2 = b2.alloc_n(4); let dirty2 = b2.alloc_n(200);
            div_rem_nr_inplace_inv(&mut b2, &a2, &d2, ql, c02, h2, &pool2, &dirty2);
            b2.flush_dependency();
            let mut sim2 = run(&b2.ops, b2.peak as usize, &|w| {
                for (s, (_, dv, rv, qv)) in cases.iter().enumerate() {
                    put_n(w, &a2[..dl], s, rv);
                    put_n(w, &a2[dl..dl+ql], s, qv);
                    put_n(w, &d2, s, dv);
                }
            });
            assert_eq!(sim2.phase, 0, "nr_inplace_inv phase err");
            for (s, (av, _, _, _)) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim2.q, &a2, s), *av, "nr_inplace_inv a shot {s}");
            }
            eprintln!("div_rem_nr_inplace({al},{dl},{ql}): PASS 64/64! peak_extra={}", b.peak as usize - (al + dl + 2 + 4 + 200));
        }

    }

    #[test]
    fn test_zero_q0_bezout() {
        let pp = p();
        let mut rng = Rng::new(20261216);
        let tprev = 127usize;
        let ti = 128usize;
        // Test standard (w_acc=16), Q=665 (w_acc=7 + zoom), AND Q=664..660 (h=c0, erase_zero_slot, 3-Pass Zoom-In!)
        for &(lzt_w, w_acc, lzt_max, use_zoom, use_slice, free_h) in &[
            (4usize, 16usize, 15usize, false, true, false),
            (4, 7, 9, true, true, false),
            (4, 6, 12, true, true, true),
            (4, 5, 12, true, true, true),
        ] {
            let lim_prev = N::from(1u64) << tprev;
            let lim_ti = N::from(1u64) << ti;
            let mut cases = Vec::new();
            while cases.len() < 64 {
                let mut xr = rng.below(256);
                if xr.is_zero() || xr >= pp { continue; }
                if xr > (pp >> 1) { xr = pp - xr; }
                let (mut r, mut t) = (vec![pp, xr], vec![N::ZERO, N::from(1u64)]);
                while !r[r.len() - 1].is_zero() {
                    let n = r.len();
                    let q = r[n - 2] / r[n - 1];
                    let rn = r[n - 2] - q * r[n - 1];
                    let tn = t[n - 2] + q * t[n - 1];
                    r.push(rn); t.push(tn);
                }
                let nn = r.len() - 1;
                let mut j = 1usize;
                while j + 1 < nn && t[j + 1] < lim_prev { j += 1; }
                if tprev - t[j].bit_len() > lzt_max { continue; }
                let q0 = r[j - 1] / r[j];
                let ok = t[j - 1] + q0 * t[j] < lim_ti;
                cases.push((r[j], t[j - 1], t[j], ok, t[j - 1] + q0 * t[j]));
            }

            let mut b = B::new();
            b.allow_rec_free = true;
            let r_reg = b.alloc_n(256 - tprev);
            let y_base = b.alloc_n(tprev);
            let q_reg = b.alloc_n(ti);
            let ok_q = b.alloc();
            let c0 = b.alloc(); let h = b.alloc();
            let dirty = b.alloc_n(259);
            b.peak = b.live;

            let y_ovf = b.alloc();
            let mut y_full = y_base.clone();
            y_full.push(y_ovf);
            let lzt = b.alloc_n(lzt_w);
            let q0_msb_opt = if use_zoom && free_h { None } else { Some(b.alloc()) };
            let y_hi_opt = if use_zoom && (free_h || lzt_max > w_acc + 1) { None } else { Some(b.alloc()) };
            let acc = b.alloc_n(w_acc + 1);
            let zoom_opt = if use_zoom { Some(b.alloc()) } else { None };
            let pool: Vec<QubitId> = vec![];
            let clz_tmp = y_hi_opt.unwrap_or(acc[0]);

            let h_use = if free_h { c0 } else { h };
            let prec = if use_zoom { if w_acc <= 6 { 3 * w_acc - 4 } else { 2 * w_acc - 1 } } else { w_acc };
            let cut = if use_slice { tprev.saturating_sub(prec + lzt_max + 14) } else { 0 };
            let mut y_sl = y_base[cut..].to_vec();
            y_sl.push(y_ovf);
            let q_sl = &q_reg[cut..];

            b.begin();
            clz_probe(&mut b, &q_reg[..tprev], &lzt, lzt_max, clz_tmp, &dirty);
            let clz_rec = b.end();
            b.play(&clz_rec, false);

            b.begin();
            step0_zero_q0_bezout_fwd(
                &mut b, &r_reg, &y_sl, q_sl, &lzt, lzt_max, q0_msb_opt, None,
                w_acc, cut, y_hi_opt, &acc, zoom_opt, c0, h_use, &pool, &dirty,
            );
            let bs_rec = b.end();
            b.play(&bs_rec, false);
            step0_zero_q0_bezout_test_ok(
                &mut b, &r_reg, &y_sl, q_sl, &lzt, lzt_max, ok_q,
                w_acc, cut, y_hi_opt, &acc, zoom_opt, c0, h_use, &pool, &dirty,
            );
            b.play(&bs_rec, true);

            step0_zero_q0_bezout_advance_and_erase(
                &mut b, &r_reg, &y_full, &q_reg, &lzt, lzt_max, q0_msb_opt, ok_q,
                w_acc, y_hi_opt, &acc, zoom_opt, c0, h_use, &pool, &dirty,
            );

            b.play(&clz_rec, true);
            if let Some(z) = zoom_opt { b.free(z); }
            b.free_n(&acc);
            if let Some(yh) = y_hi_opt { b.free(yh); }
            if let Some(qm) = q0_msb_opt { b.free(qm); }
            b.free_n(&lzt);
            cswap_regs(&mut b, ok_q, &y_full, &q_reg);
            b.free(y_ovf);
            b.flush_dependency();

            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, (rj, tm1, tjv, _, _)) in cases.iter().enumerate() {
                    put_n(w, &r_reg, s, rj);
                    put_n(w, &y_base, s, tm1);
                    put_n(w, &q_reg[..tprev], s, tjv);
                    // Put non-zero dirty pattern in dirty[..8] to prove dirty-guard exact restoration!
                    for i in 0..8 {
                        if ((s + i) & 1) == 1 { w[dirty[i].0 as usize] |= 1u64 << s; }
                    }
                }
            });
            assert_eq!(sim.phase, 0, "zero_q0_bezout(lw={lzt_w},w={w_acc},zoom={use_zoom}) phase err {:016x}", sim.phase);
            for (s, (_, tm1, tjv, ok, tnext)) in cases.iter().enumerate() {
                let gok = (sim.q[ok_q.0 as usize] >> s) & 1 == 1;
                let gy = get_n(&mut sim.q, &y_base, s);
                let gq = get_n(&mut sim.q, &q_reg, s);
                assert_eq!(gok, *ok, "zero_q0_bezout(lw={lzt_w},w={w_acc},zoom={use_zoom}) ok shot {s}");
                if *ok {
                    assert_eq!(gy, *tjv, "zero_q0_bezout y_base shot {s}");
                    assert_eq!(gq, *tnext, "zero_q0_bezout q_reg shot {s}");
                } else {
                    assert_eq!(gy, *tm1, "zero_q0_bezout inactive y_base shot {s}");
                    assert_eq!(gq, *tjv, "zero_q0_bezout inactive q_reg shot {s}");
                }
                for i in 0..8 {
                    let got = (sim.q[dirty[i].0 as usize] >> s) & 1;
                    let exp = ((s + i) & 1) as u64;
                    assert_eq!(got, exp, "dirty[{i}] corrupted shot {s}");
                }
            }
            eprintln!("ZERO-Q0 BEZOUT (lw={lzt_w}, w={w_acc}, zoom={use_zoom}, cut={cut}, lzt_max={lzt_max}): PASS 64/64! T={}", b.tof);
        }
    }

    #[test]
    fn test_erase_qsw_zero_pad() {
        let pp = p();
        let mut rng = Rng::new(20261217);
        let lim128 = N::from(1u64) << 128;
        // Test Q=675 fast (lb=4, w=14 + and_tmp), Q=672 (lb=3, w=14), AND Q=665 2-Pass Zoom-In (lb=3, q0=10, w=7 -> 11-bit exact)!
        for &(l_bits, q0_bits, w_acc, give_pool) in &[
            (4usize, 16usize, 14usize, true),
            (3, 15, 14, false),
            (3, 10, 7, false),
        ] {
            let max_l = ((1usize << l_bits) - 1).min(q0_bits - 1);
            let mut cases = Vec::new();
            while cases.len() < 64 {
                let mut xr = rng.below(256);
                if xr.is_zero() || xr >= pp { continue; }
                if xr > (pp >> 1) { xr = pp - xr; }
                let (mut r0, mut r1) = (pp, xr);
                let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
                while !r1.is_zero() {
                    let q = r0 / r1;
                    let rn = r0 - q * r1;
                    let tn = t0 + q * t1;
                    if tn >= lim128 {
                        let delta0 = r0 >= lim128;
                        if delta0 {
                            let lt = 128 - t1.bit_len();
                            let lr = 128 - r1.bit_len();
                            if lt <= max_l && lr <= max_l && lt + lr + 2 <= q0_bits && q.bit_len() <= q0_bits {
                                cases.push((t1, r1, rn, q, true));
                            }
                        } else {
                            cases.push((t1, r1, r0, N::ZERO, false));
                        }
                        break;
                    }
                    r0 = r1; r1 = rn;
                    t0 = t1; t1 = tn;
                }
            }
            let mut b = B::new();
            b.allow_rec_free = true;
            let r_sl = b.alloc_n(128);
            let q_sl = b.alloc_n(128);
            let y_sl = b.alloc_n(128);
            let b_sw = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let dirty = b.alloc_n(259);
            let base_live = b.live as usize;
            b.peak = b.live;

            let y_pad = b.alloc_n(q0_bits);
            let l_t = b.alloc_n(l_bits);
            let l_r = b.alloc_n(l_bits);
            let tmp = b.alloc();
            let clz_rec = tuck_qsw_from_ypad(&mut b, &r_sl, &q_sl, &y_sl, &y_pad, &l_t, &l_r, b_sw, tmp, &dirty);
            b.free_n(&y_pad[2..]);
            let p_sw = if give_pool { b.alloc_n(1) } else { vec![] };
            erase_qsw_tucked_and_untuck(&mut b, &r_sl, &q_sl, &y_sl, &l_t, &l_r, &y_pad[0..2], b_sw, w_acc, c0, h, &p_sw, &dirty, &clz_rec, tmp);
            b.free_n(&p_sw);
            b.free(tmp);
            b.free_n(&y_pad[0..2]);
            b.free_n(&l_r);
            b.free_n(&l_t);

            let pk_extra = b.peak as usize - base_live;
            b.flush_dependency();
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, (tj, rj, rjp1, qsw, act)) in cases.iter().enumerate() {
                    put_n(w, &r_sl, s, tj);
                    put_n(w, &q_sl, s, rj);
                    put_n(w, &y_sl, s, rjp1);
                    put_n(w, &y_pad, s, qsw);
                    if *act { w[b_sw.0 as usize] |= 1u64 << s; }
                    for i in 0..8 {
                        if ((s + i) & 1) == 1 { w[dirty[i].0 as usize] |= 1u64 << s; }
                    }
                }
            });
            assert_eq!(sim.phase, 0, "erase_qsw_zero_pad(lb={l_bits},q0={q0_bits},w={w_acc}) phase err {:016x}", sim.phase);
            for (s, (tj, rj, rjp1, qsw, act)) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &r_sl, s);
                let gq = get_n(&mut sim.q, &q_sl, s);
                let gy = get_n(&mut sim.q, &y_sl, s);
                if gr != *tj || gq != *rj || gy != *rjp1 {
                    let lt = 128 - tj.bit_len();
                    let lr = 128 - rj.bit_len();
                    panic!("erase_qsw(lb={l_bits},q0={q0_bits},w={w_acc}) shot {s} act={act} lt={lt} lr={lr} qbl={} r_ok={} q_ok={} y_ok={}",
                        qsw.bit_len(), gr == *tj, gq == *rj, gy == *rjp1);
                }
                for i in 0..8 {
                    let got = (sim.q[dirty[i].0 as usize] >> s) & 1;
                    let exp = ((s + i) & 1) as u64;
                    assert_eq!(got, exp, "erase_qsw dirty[{i}] corrupted shot {s}");
                }
            }
            eprintln!("ZERO-PAD Q_SW ERASER (lb={l_bits}, q0={q0_bits}, w_acc={w_acc}, pool={give_pool}): PASS 64/64! pk_extra={pk_extra} (Q_SW={}) emitted_T={}", 648 + pk_extra, b.tof);
        }
    }

    #[test]
    fn test_erase_qsw_untucked() {
        let pp = p();
        let mut rng = Rng::new(77771);
        for &(q0_bits, cap_extra) in &[(11usize, 21usize), (9usize, 18usize), (9usize, 17usize)] {
            let mut cases = Vec::new();
            while cases.len() < 64 {
                let x = rng.below(256);
                if x.is_zero() || x >= pp { continue; }
                let (mut r0, mut r1) = (pp, x);
                let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
                while !r1.is_zero() {
                    let q = r0 / r1;
                    let rn = r0 - q * r1;
                    let tn = t0 + q * t1;
                    if tn.bit_len() > 128 {
                        let delta = r0 < (N::from(1u64) << 128);
                        if !delta && q.bit_len() <= q0_bits {
                            cases.push((t1, r1, rn, q, true));
                        } else if delta && cases.len() % 3 == 0 {
                            cases.push((t1, r1, r0 & ((N::from(1u64) << 128) - N::from(1u64)), N::ZERO, false));
                        }
                        break;
                    }
                    r0 = r1; r1 = rn;
                    t0 = t1; t1 = tn;
                }
            }
            let mut b = B::new();
            b.allow_rec_free = true;
            let r_sl = b.alloc_n(128);
            let q_sl = b.alloc_n(128);
            let y_sl = b.alloc_n(128);
            let b_sw = b.alloc();
            let c0 = b.alloc();
            let dirty = b.alloc_n(259);
            let base_live = b.live as usize; // corresponds to 647 in SWITCH_PL (646 pers + c0)
            b.peak = b.live;
            let budget = base_live + cap_extra;
            let y_pad = b.alloc_n(q0_bits);
            erase_qsw_untucked(&mut b, &r_sl, &q_sl, &y_sl, &y_pad, b_sw, budget, c0, &dirty);
            let pk_extra = b.peak as usize - base_live;
            b.flush_dependency();
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, (tj, rj, rjp1, qsw, act)) in cases.iter().enumerate() {
                    put_n(w, &r_sl, s, tj);
                    put_n(w, &q_sl, s, rj);
                    put_n(w, &y_sl, s, rjp1);
                    put_n(w, &y_pad, s, qsw);
                    if *act { w[b_sw.0 as usize] |= 1u64 << s; }
                    for i in 0..10 {
                        if ((s + i) & 1) == 1 { w[dirty[i].0 as usize] |= 1u64 << s; }
                    }
                }
            });
            assert_eq!(sim.phase, 0, "erase_qsw_untucked(q0={q0_bits},cap_extra={cap_extra}) phase err {:016x}", sim.phase);
            let mut ypad_bad = 0usize;
            for (k, &q) in y_pad.iter().enumerate() {
                let m = sim.q[q.0 as usize];
                if m != 0 {
                    eprintln!("  UNTUCKED y_pad[{k}] NON-ZERO mask={m:#018x} pop={}", m.count_ones());
                    ypad_bad += 1;
                }
            }
            assert_eq!(ypad_bad, 0, "erase_qsw_untucked left garbage in y_pad!");
            for (s, (tj, rj, rjp1, qsw, act)) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &r_sl, s);
                let gq = get_n(&mut sim.q, &q_sl, s);
                let gy = get_n(&mut sim.q, &y_sl, s);
                assert!(gr == *tj && gq == *rj && gy == *rjp1, "untucked shot {s} act={act} qbl={}", qsw.bit_len());
                for i in 0..10 {
                    assert_eq!((sim.q[dirty[i].0 as usize] >> s) & 1, ((s + i) & 1) as u64, "dirty[{i}] corrupted");
                }
            }
            eprintln!("UNTUCKED Q_SW ERASER (q0={q0_bits}, Q_SW={}): PASS 64/64! pk_extra={pk_extra} emitted_T={}", 647 + cap_extra, b.tof);
        }
        // Equivalence test: tuck_qsw_from_ypad_nolr_zero_tmp == tuck_qsw_from_ypad_nolr on all 64 cases!
        {
            let q0_bits = 9usize;
            let mut cases = Vec::new();
            let mut rng_eq = Rng::new(99123);
            while cases.len() < 64 {
                let x = rng_eq.below(256);
                if x.is_zero() || x >= pp { continue; }
                let (mut r0, mut r1) = (pp, x);
                let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
                while !r1.is_zero() {
                    let q = r0 / r1;
                    let rn = r0 - q * r1;
                    let tn = t0 + q * t1;
                    if tn.bit_len() > 128 {
                        let delta = r0 < (N::from(1u64) << 128);
                        if !delta && q.bit_len() <= q0_bits {
                            cases.push((t1, r1, rn, q, true));
                        } else if delta && cases.len() % 3 == 0 {
                            cases.push((t1, r1, r0 & ((N::from(1u64) << 128) - N::from(1u64)), N::ZERO, false));
                        }
                        break;
                    }
                    r0 = r1; r1 = rn;
                    t0 = t1; t1 = tn;
                }
            }
            let mut b = B::new();
            b.allow_rec_free = true;
            let r_sl = b.alloc_n(128);
            let q_sl = b.alloc_n(128);
            let y_sl = b.alloc_n(128);
            let b_sw = b.alloc();
            let dirty = b.alloc_n(258);
            let y_pad = b.alloc_n(q0_bits);
            let l_t = b.alloc_n(3);
            let _ = tuck_qsw_from_ypad_nolr_zero_tmp(&mut b, &r_sl, &q_sl, &y_sl, &y_pad, &l_t, b_sw, &dirty);
            let tmp = b.alloc();
            b.begin();
            let _ = tuck_qsw_from_ypad_nolr(&mut b, &r_sl, &q_sl, &y_sl, &y_pad, &l_t, b_sw, tmp, &dirty);
            let orig_rec = b.end();
            b.play(&orig_rec, true);
            b.free(tmp);
            b.flush_dependency();
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, (tj, rj, rjp1, qsw, act)) in cases.iter().enumerate() {
                    put_n(w, &r_sl, s, tj);
                    put_n(w, &q_sl, s, rj);
                    put_n(w, &y_sl, s, rjp1);
                    put_n(w, &y_pad, s, qsw);
                    if *act { w[b_sw.0 as usize] |= 1u64 << s; }
                }
            });
            let mut diff = 0usize;
            for (s, (tj, rj, rjp1, qsw, act)) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &r_sl, s);
                let gq = get_n(&mut sim.q, &q_sl, s);
                let gy = get_n(&mut sim.q, &y_sl, s);
                let gyp = get_n(&mut sim.q, &y_pad, s);
                let glt = get_n(&mut sim.q, &l_t, s);
                if gr != *tj || gq != *rj || gy != *rjp1 || gyp != *qsw || !glt.is_zero() {
                    eprintln!("  TUCK_EQ DIFF shot {s} act={act} clz_t={} clz_r={} qbl={} r_ok={} q_ok={} y_ok={} yp_ok={} lt={glt:?}",
                        128 - tj.bit_len(), 128 - rj.bit_len(), qsw.bit_len(), gr == *tj, gq == *rj, gy == *rjp1, gyp == *qsw);
                    diff += 1;
                }
            }
            eprintln!("TUCK_EQ (zero_tmp vs orig): diff={diff}/64 phase={:#x}", sim.phase);
            assert_eq!(diff, 0);
            assert_eq!(sim.phase, 0);
        }
        // Also test Q=657 exact Step 3.2 on the SAME 64 cases for BOTH w_er=6 (2-pass) and w_er=5 (4-pass)!
        {
            let q0_bits = 9usize;
            let mut cases = Vec::new();
            while cases.len() < 64 {
                let x = rng.below(256);
                if x.is_zero() || x >= pp { continue; }
                let (mut r0, mut r1) = (pp, x);
                let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
                while !r1.is_zero() {
                    let q = r0 / r1;
                    let rn = r0 - q * r1;
                    let tn = t0 + q * t1;
                    if tn.bit_len() > 128 {
                        let delta = r0 < (N::from(1u64) << 128);
                        if !delta && q.bit_len() <= q0_bits {
                            cases.push((t1, r1, rn, q, true));
                        } else if delta && cases.len() % 3 == 0 {
                            cases.push((t1, r1, r0 & ((N::from(1u64) << 128) - N::from(1u64)), N::ZERO, false));
                        }
                        break;
                    }
                    r0 = r1; r1 = rn;
                    t0 = t1; t1 = tn;
                }
            }
            for &(use_zt, w_er, tag) in &[(true, 6usize, "ZT+w6(13b)")] {
                let mut b = B::new();
                b.allow_rec_free = true;
                let r_sl = b.alloc_n(128);
                let q_sl = b.alloc_n(128);
                let y_sl = b.alloc_n(128);
                let b_sw = b.alloc();
                let dirty = b.alloc_n(258);
                let base_live = b.live as usize;
                b.peak = b.live;
                let y_pad = b.alloc_n(q0_bits);
                let l_t = b.alloc_n(3);
                let (clz_rec, tmp_opt) = if use_zt {
                    let cr = tuck_qsw_from_ypad_nolr_zero_tmp(&mut b, &r_sl, &q_sl, &y_sl, &y_pad, &l_t, b_sw, &dirty);
                    b.free_n(&y_pad[2..]);
                    (cr, None)
                } else {
                    let t = b.alloc();
                    let cr = tuck_qsw_from_ypad_nolr(&mut b, &r_sl, &q_sl, &y_sl, &y_pad, &l_t, b_sw, t, &dirty);
                    b.free_n(&y_pad[2..]);
                    (cr, Some(t))
                };
                erase_qsw_tucked_and_untuck_nolr_zoom_ex(
                    &mut b, &r_sl, &q_sl, &y_sl, &l_t, &y_pad[0..2], q0_bits, b_sw, w_er, None, None, b_sw, &[], &dirty, &clz_rec, tmp_opt,
                );
                if let Some(tmp) = tmp_opt { b.free(tmp); }
                b.free_n(&y_pad[0..2]);
                b.free_n(&l_t);
                let pk_extra = b.peak as usize - base_live;
                b.flush_dependency();
                let mut sim = run(&b.ops, b.peak as usize, &|w| {
                    for (s, (tj, rj, rjp1, qsw, act)) in cases.iter().enumerate() {
                        put_n(w, &r_sl, s, tj);
                        put_n(w, &q_sl, s, rj);
                        put_n(w, &y_sl, s, rjp1);
                        put_n(w, &y_pad, s, qsw);
                        if *act { w[b_sw.0 as usize] |= 1u64 << s; }
                        for i in 0..16 {
                            if ((s + i) & 1) == 1 { w[dirty[i].0 as usize] |= 1u64 << s; }
                        }
                    }
                });
                let mut bad = 0usize;
                for (s, (tj, rj, rjp1, qsw, act)) in cases.iter().enumerate() {
                    let gr = get_n(&mut sim.q, &r_sl, s);
                    let gq = get_n(&mut sim.q, &q_sl, s);
                    let gy = get_n(&mut sim.q, &y_sl, s);
                    if gr != *tj || gq != *rj || gy != *rjp1 {
                        eprintln!("  [{tag}] shot {s} FAIL act={act} qbl={} clz_t={} clz_r={} r_ok={} q_ok={} y_ok={}", qsw.bit_len(), 128 - tj.bit_len(), 128 - rj.bit_len(), gr == *tj, gq == *rj, gy == *rjp1);
                        bad += 1;
                    }
                }
                eprintln!("[{tag}] Q_SW={}: bad={bad}/64 phase={:#x} pk_extra={pk_extra} emitted_T={}", 645 + pk_extra, sim.phase, b.tof);
                assert_eq!(bad, 0);
                assert_eq!(sim.phase, 0);
            }
        }
    }

    #[test]
    fn test_map_cp_zero_ez() {
        let pp = p();
        let mut rng = Rng::new(202609);
        struct Case { z: N, x_new: N, y: N, exp: N, act: bool, m_par: bool, e_bit: bool }
        let mut cases = Vec::new();
        while cases.len() < 64 {
            let mut x = rng.below(256);
            if x.is_zero() || x >= pp { continue; }
            if x > (pp >> 1) { x = pp - x; }
            let (mut r0, mut r1) = (pp, x);
            let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
            let mut r = vec![r0, r1];
            let mut t = vec![t0, t1];
            while !r1.is_zero() {
                let q = r0 / r1;
                let rn = r0 - q * r1;
                let tn = t0 + q * t1;
                r.push(rn); t.push(tn);
                r0 = r1; r1 = rn; t0 = t1; t1 = tn;
            }
            let mut j = 0usize;
            while j + 1 < t.len() && t[j + 1].bit_len() <= 123 { j += 1; }
            if j < 2 || j + 2 >= r.len() { continue; }
            let act = (cases.len() % 5) != 0;
            let m_par = !act || ((cases.len() & 1) == 0);
            let e_bit = act && !m_par && ((cases.len() & 2) != 0);
            let (x_new, exp) = if !act {
                (t[j], r[j])
            } else if m_par {
                (t[j + 1], r[j + 1])
            } else {
                let t_sum = t[j] + t[j + 1];
                if t_sum.bit_len() > 124 || r[j] < r[j + 1] { continue; }
                (t_sum, r[j] - r[j + 1])
            };
            let v2_n = |v: &N| -> usize {
                let mut k = 0usize;
                while k < 64 && !v.bit(k) { k += 1; }
                k
            };
            if v2_n(&x_new) > 10 || v2_n(&t[j]) > 10 { continue; }
            if x_new.bit_len() > 124 || r[j].bit_len() > 133 || exp.bit_len() > 133 { continue; }
            cases.push(Case { z: r[j], x_new, y: t[j], exp, act, m_par, e_bit });
        }

        for mode_idx in 0..3 {
            let mut b = B::new();
            b.allow_rec_free = true;
            let a_len = 133usize;
            let emax = 10usize;
            let z = b.alloc_n(a_len + emax);
            let x_new = b.alloc_n(124);
            let y = b.alloc_n(123);
            let act_q = b.alloc();
            let m_par_q = b.alloc();
            let eq_e = b.alloc();
            let c0 = b.alloc();
            let dirty = b.alloc_n(258);
            let mode = match mode_idx {
                0 => ZeroEzAct::AlwaysPMinus,
                1 => ZeroEzAct::Single { act: act_q, m_par: m_par_q },
                _ => ZeroEzAct::Compressed { a_bit: act_q, m_par: m_par_q },
            };
            let t0 = b.tof;
            // Test with h == c0 and pool = &[] (strictest ultra-low-Q mode!)
            map_cp_zero_ez(&mut b, &z, &x_new, &y, mode, emax, 31, eq_e, c0, c0, &[], &dirty);
            let tof = b.tof - t0;
            b.flush_dependency();
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    if mode_idx == 0 && (!c.act || !c.m_par) {
                        let x0 = cases[2].x_new; let y0 = cases[2].y; let z0 = cases[2].z;
                        put_n(w, &z[..a_len], s, &z0);
                        put_n(w, &x_new, s, &x0);
                        put_n(w, &y, s, &y0);
                    } else {
                        put_n(w, &z[..a_len], s, &c.z);
                        put_n(w, &x_new, s, &c.x_new);
                        put_n(w, &y, s, &c.y);
                        if mode_idx == 1 {
                            if c.act { w[act_q.0 as usize] |= 1u64 << s; }
                            if c.m_par { w[m_par_q.0 as usize] |= 1u64 << s; }
                        } else {
                            let a_bit = c.act ^ (!c.m_par) ^ c.e_bit;
                            if a_bit { w[act_q.0 as usize] |= 1u64 << s; }
                            if c.m_par { w[m_par_q.0 as usize] |= 1u64 << s; }
                        }
                    }
                    for i in 0..8 {
                        if ((s + i) & 1) == 1 { w[dirty[i].0 as usize] |= 1u64 << s; }
                    }
                }
            });
            for (s, c) in cases.iter().enumerate() {
                let gz = get_n(&mut sim.q, &z, s);
                let exp = if mode_idx == 0 && (!c.act || !c.m_par) { cases[2].exp } else { c.exp };
                if gz != exp {
                    let v2n = |v: &N| -> usize { let mut k = 0; while k < 64 && !v.bit(k) { k += 1; } k };
                    eprintln!("  FAIL mode={mode_idx} s={s}: act={} m_par={} v2x={} v2y={} zbl={} xbl={} ybl={} expbl={} gotbl={}",
                        c.act, c.m_par, v2n(&c.x_new), v2n(&c.y), c.z.bit_len(), c.x_new.bit_len(), c.y.bit_len(), exp.bit_len(), gz.bit_len());
                }
            }
            assert_eq!(sim.phase, 0, "map_cp_zero_ez(mode={mode_idx}) phase={:016x}", sim.phase);
            assert_eq!(sim.q[eq_e.0 as usize], 0, "eq_e dirty!");
            assert_eq!(sim.q[c0.0 as usize], 0, "c0 dirty!");
            for k in a_len..a_len + emax {
                assert_eq!(sim.q[z[k].0 as usize], 0, "z_pad[{k}] dirty!");
            }
            for (s, c) in cases.iter().enumerate() {
                let gz = get_n(&mut sim.q, &z[..a_len], s);
                let exp = if mode_idx == 0 && (!c.act || !c.m_par) { cases[2].exp } else { c.exp };
                assert_eq!(gz, exp, "map_cp_zero_ez(mode={mode_idx}) shot {s} mismatch (act={}, m_par={})", c.act, c.m_par);
            }
            eprintln!("MAP_CP_ZERO_EZ (mode={mode_idx}, emax={emax}, h==c0, pool=0): PASS 64/64! T={tof}");
        }
    }

    #[test]
    fn test_cofactor_numerator_bounded_exact() {
        let mut rng = Rng::new(0xC0FAC70Au64);
        for &(ql, live, yl, m, pool_n) in &[
            (16usize, 16usize, 26usize, 5usize, 10usize),
            (16, 15, 24, 4, 4),
            (20, 12, 32, 8, 12),
            (18, 18, 28, 3, 8),
        ] {
            let mut b = B::new();
            let y = b.alloc_n(yl);
            let q = b.alloc_n(ql);
            let a = b.alloc_n(m);
            let parity = b.alloc();
            let act = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let pool = b.alloc_n(pool_n);
            let dirty = b.alloc_n(yl + 4);
            cofactor_numerator_bounded(&mut b, &y, live, &q, &a, parity, act, c0, h, &pool, &dirty);
            b.flush_dependency();

            let mut cases = Vec::with_capacity(64);
            let y_mask = (1u128 << live) - 1;
            let q_mask = (1u128 << ql) - 1;
            let a_mask = (1u128 << m) - 1;
            // Corner cases: max y, max q, parity^act == 1 (negated y), a[0] == 0!
            cases.push((y_mask, q_mask, a_mask & !1u128, true, false));
            cases.push((y_mask, q_mask, 0u128, false, true));
            cases.push((1u128 << (live - 1), q_mask, 2u128, true, false));
            cases.push((0u128, q_mask, a_mask, true, false));
            while cases.len() < 64 {
                let yv = rng.next() as u128 & y_mask;
                let qv = rng.next() as u128 & q_mask;
                let av = rng.next() as u128 & a_mask;
                let pv = (rng.next() & 1) != 0;
                let actv = (rng.next() & 1) != 0;
                cases.push((yv, qv, av, pv, actv));
            }
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, &(yv, qv, av, pv, actv)) in cases.iter().enumerate() {
                    put_n(w, &y[..live], s, &N::from(yv as u64));
                    put_n(w, &q, s, &N::from(qv as u64));
                    put_n(w, &a, s, &N::from(av as u64));
                    if pv { w[parity.0 as usize] |= 1u64 << s; }
                    if actv { w[act.0 as usize] |= 1u64 << s; }
                    for (k, &dq) in dirty.iter().enumerate() {
                        if ((s + k) & 1) == 1 { w[dq.0 as usize] |= 1u64 << s; }
                    }
                }
            });
            assert_eq!(sim.phase, 0, "cofactor_numerator_bounded phase err {:016x}", sim.phase);
            let mod_mask = (1u128 << yl) - 1;
            for (s, &(yv, qv, av, pv, actv)) in cases.iter().enumerate() {
                let got = get_n(&mut sim.q, &y, s).as_limbs()[0] as u128;
                let neg = pv ^ actv;
                let y_signed = if neg { (0u128).wrapping_sub(yv) } else { yv };
                let exp = y_signed.wrapping_add(av.wrapping_mul(qv)) & mod_mask;
                assert_eq!(got, exp, "cofactor_numerator_bounded mismatch shot={s} ql={ql} live={live} yl={yl} m={m} y={yv:#x} q={qv:#x} a={av:#x} neg={neg}");
            }
            for &anc in [c0, h].iter().chain(pool.iter()) {
                assert_eq!(sim.q[anc.0 as usize], 0, "ancilla dirty");
            }
        }
    }

    #[test]
    fn test_fixed_top_fresh_and_inplace_div_exact() {
        let mut rng = Rng::new(0xD1715100u64);
        for &(n, dn, m, pool_n) in &[
            (20usize, 14usize, 6usize, 24usize),  // m-1+dn = 19 <= n
            (20, 14, 10, 24),                     // m-1+dn = 23 > n (crosses split!)
            (18, 12, 8, 8),                       // tight pool
            (16, 15, 5, 20),                      // dn = n - 1
        ] {
            // 1. Test fresh_division (gated, enable in {0, 1})
            {
                let mut b = B::new();
                let a = b.alloc_n(n);
                let d = b.alloc_n(dn);
                let q = b.alloc_n(m);
                let en = b.alloc();
                let c0 = b.alloc();
                let h = b.alloc();
                let pool = b.alloc_n(pool_n);
                let dirty = b.alloc_n(n + 4);
                fresh_division(&mut b, &a, &d, &q, en, c0, h, &pool, &dirty);
                b.flush_dependency();
                let mut cases = Vec::with_capacity(64);
                let a_mask = (1u64 << n) - 1;
                let d_mask = (1u64 << dn) - 1;
                let q_cap = 1u64 << m;
                // Corner cases: d == 0 (en=0,1), max a / max d, saturated q, en=0 with max a & d
                cases.push((a_mask, 0u64, false));
                cases.push((a_mask, 0u64, true));
                cases.push((a_mask, d_mask, false));
                cases.push((a_mask, d_mask, true));
                cases.push((a_mask, 1u64, true));
                cases.push((0u64, d_mask, true));
                while cases.len() < 64 {
                    let en_v = (rng.next() & 1) != 0;
                    let dv = (rng.next() & d_mask).max(1);
                    let av = if en_v && (rng.next() & 3) != 0 {
                        let qv = rng.next() % q_cap;
                        let rv = rng.next() % dv;
                        (qv.saturating_mul(dv).saturating_add(rv)) & a_mask
                    } else {
                        rng.next() & a_mask
                    };
                    cases.push((av, dv, en_v));
                }
                let mut sim = run(&b.ops, b.peak as usize, &|w| {
                    for (s, &(av, dv, en_v)) in cases.iter().enumerate() {
                        put_n(w, &a, s, &N::from(av));
                        put_n(w, &d, s, &N::from(dv));
                        if en_v { w[en.0 as usize] |= 1u64 << s; }
                        for (k, &dq) in dirty.iter().enumerate() {
                            if ((s + k) & 1) == 1 { w[dq.0 as usize] |= 1u64 << s; }
                        }
                    }
                });
                assert_eq!(sim.phase, 0, "fresh_division(n={n},dn={dn},m={m}) phase {:016x}", sim.phase);
                for (s, &(av, dv, en_v)) in cases.iter().enumerate() {
                    let ga = get_n(&mut sim.q, &a, s).as_limbs()[0];
                    let gd = get_n(&mut sim.q, &d, s).as_limbs()[0];
                    let gq = get_n(&mut sim.q, &q, s).as_limbs()[0];
                    assert_eq!(gd, dv);
                    if !en_v {
                        assert_eq!((ga, gq), (av, 0), "fresh_division disabled mismatch s={s} n={n} dn={dn} m={m} a={av} d={dv}");
                    } else if dv > 0 && av / dv < q_cap {
                        assert_eq!((ga, gq), (av % dv, av / dv), "fresh_division mismatch s={s} n={n} dn={dn} m={m} a={av} d={dv}");
                    }
                }
                for &anc in [c0, h].iter().chain(pool.iter()) {
                    assert_eq!(sim.q[anc.0 as usize], 0, "fresh_division anc dirty n={n} dn={dn} m={m}");
                }
            }
            // 2. Test div_rem_fixed (ungated, gate = None)
            {
                let mut b = B::new();
                let a = b.alloc_n(n);
                let d = b.alloc_n(dn);
                let q = b.alloc_n(m);
                let c0 = b.alloc();
                let h = b.alloc();
                let pool = b.alloc_n(pool_n);
                let dirty = b.alloc_n(n + 4);
                div_rem_fixed(&mut b, &a, &d, &q, None, c0, h, &pool, &dirty);
                b.flush_dependency();
                let mut cases = Vec::with_capacity(64);
                let a_mask = (1u64 << n) - 1;
                let d_mask = (1u64 << dn) - 1;
                let q_cap = 1u64 << m;
                cases.push((a_mask, 0u64));
                cases.push((a_mask, d_mask));
                cases.push((0u64, d_mask));
                while cases.len() < 64 {
                    let dv = (rng.next() & d_mask).max(1);
                    let qv = rng.next() % q_cap;
                    let rv = rng.next() % dv;
                    let av = (qv.saturating_mul(dv).saturating_add(rv)) & a_mask;
                    cases.push((av, dv));
                }
                let mut sim = run(&b.ops, b.peak as usize, &|w| {
                    for (s, &(av, dv)) in cases.iter().enumerate() {
                        put_n(w, &a, s, &N::from(av));
                        put_n(w, &d, s, &N::from(dv));
                        for (k, &dq) in dirty.iter().enumerate() {
                            if ((s + k) & 1) == 1 { w[dq.0 as usize] |= 1u64 << s; }
                        }
                    }
                });
                assert_eq!(sim.phase, 0, "div_rem_fixed(n={n},dn={dn},m={m}) phase {:016x}", sim.phase);
                for (s, &(av, dv)) in cases.iter().enumerate() {
                    let ga = get_n(&mut sim.q, &a, s).as_limbs()[0];
                    let gd = get_n(&mut sim.q, &d, s).as_limbs()[0];
                    let gq = get_n(&mut sim.q, &q, s).as_limbs()[0];
                    assert_eq!(gd, dv);
                    if dv > 0 && av / dv < q_cap {
                        assert_eq!((ga, gq), (av % dv, av / dv), "div_rem_fixed mismatch s={s} n={n} dn={dn} m={m} a={av} d={dv}");
                    }
                }
                for &anc in [c0, h].iter().chain(pool.iter()) {
                    assert_eq!(sim.q[anc.0 as usize], 0, "div_rem_fixed anc dirty n={n} dn={dn} m={m}");
                }
            }
        }
    }

    #[test]
    fn test_signed_row_block_mbu_exact() {
        let mut rng = Rng::new(0x51a9_eed1_c0de_2026);
        for &(len, width, tail, g, k, c_mbu, extra_spare) in &[
            (24usize, 8usize, 12usize, 2usize, 2usize, 1usize, 0usize),
            (24, 8, 12, 2, 2, 3, 2),
            (24, 8, 12, 2, 2, 5, 0),
            (28, 8, 12, 3, 3, 1, 0),
            (28, 8, 12, 3, 3, 2, 1),
            (28, 8, 12, 3, 3, 4, 0),
            (32, 9, 14, 4, 4, 1, 0),
            (32, 9, 14, 4, 4, 3, 1),
            (32, 9, 14, 4, 4, 5, 0),
            (26, 7, 26, 1, 2, 3, 0),
            (28, 7, 28, 1, 3, 2, 2),
        ] {
            let off_k = k * (width - 1) + k * (k - 1) / 2;
            let used_pool = off_k - (c_mbu - 1) + (k - 2);
            let pool_n = used_pool + extra_spare;
            let top = if g > 1 { g - 1 } else { k };
            assert!(top + 1 >= k && top + width + 2 <= len);
            let blk_end = signed_wrap_end(len, width, tail, g, top);
            assert_eq!(signed_wrap_end(len, width, tail, g, top + 1 - k), blk_end);

            let mut b_ref = B::new();
            let xr = b_ref.alloc_n(len);
            let ar = b_ref.alloc_n(width);
            let pr = b_ref.alloc();
            let tr = b_ref.alloc();
            let pool_r = b_ref.alloc_n(off_k + 20);
            let dr = b_ref.alloc_n(len + 4);
            signed_row_block(&mut b_ref, &xr, &ar, top, k, tail, g, pr, tr, &pool_r, &dr);
            b_ref.flush_dependency();

            let mut b_fwd = B::new();
            let xf = b_fwd.alloc_n(len);
            let af = b_fwd.alloc_n(width);
            let pf = b_fwd.alloc();
            let tf = b_fwd.alloc();
            let pool_f = b_fwd.alloc_n(pool_n);
            let df = b_fwd.alloc_n(len + 4);
            b_fwd.record_signed_row_block(&xf, &af, top, k, tail, g, c_mbu, pf, tf, &pool_f, &df);
            b_fwd.flush_dependency();

            let mut b_rt = B::new();
            let xt = b_rt.alloc_n(len);
            let at = b_rt.alloc_n(width);
            let pt = b_rt.alloc();
            let tt = b_rt.alloc();
            let pool_t = b_rt.alloc_n(pool_n);
            let dt = b_rt.alloc_n(len + 4);
            b_rt.begin();
            b_rt.record_signed_row_block(&xt, &at, top, k, tail, g, c_mbu, pt, tt, &pool_t, &dt);
            let rec = b_rt.end();
            b_rt.play(&rec, false);
            b_rt.play(&rec, true);
            b_rt.flush_dependency();

            let x_mask = (1u64 << len) - 1;
            let a_mask = (1u64 << width) - 1;
            let mut cases = Vec::with_capacity(64);
            for _ in 0..64 {
                cases.push((rng.next() & x_mask, (rng.next() & a_mask) | 1));
            }
            let init_fn = |w: &mut [u64], xq: &[QubitId], aq: &[QubitId], dq: &[QubitId]| {
                for (s, &(xv, av)) in cases.iter().enumerate() {
                    put_n(w, xq, s, &N::from(xv));
                    put_n(w, aq, s, &N::from(av));
                    for (j, &q) in dq.iter().enumerate() {
                        if ((s + j) & 1) == 1 { w[q.0 as usize] |= 1u64 << s; }
                    }
                }
            };
            let mut sim_ref = run(&b_ref.ops, b_ref.peak as usize, &|w| init_fn(w, &xr, &ar, &dr));
            let mut sim_fwd = run(&b_fwd.ops, b_fwd.peak as usize, &|w| init_fn(w, &xf, &af, &df));
            let mut sim_rt = run(&b_rt.ops, b_rt.peak as usize, &|w| init_fn(w, &xt, &at, &dt));
            assert_eq!(sim_ref.phase, 0);
            assert_eq!(sim_fwd.phase, 0, "fwd_mbu phase err k={k} c={c_mbu} g={g}: {:016x}", sim_fwd.phase);
            assert_eq!(sim_rt.phase, 0, "rt_mbu phase err k={k} c={c_mbu} g={g}: {:016x}", sim_rt.phase);
            for s in 0..64 {
                let r_x = get_n(&mut sim_ref.q, &xr, s).as_limbs()[0];
                let f_x = get_n(&mut sim_fwd.q, &xf, s).as_limbs()[0];
                let t_x = get_n(&mut sim_rt.q, &xt, s).as_limbs()[0];
                assert_eq!(f_x, r_x, "fwd_mbu value mismatch s={s} k={k} c={c_mbu} g={g}");
                assert_eq!(t_x, cases[s].0, "rt_mbu inverse mismatch s={s} k={k} c={c_mbu} g={g}");
            }
            for &anc in [pf, tf].iter().chain(pool_f.iter()) {
                assert_eq!(sim_fwd.q[anc.0 as usize], 0, "fwd_mbu anc dirty k={k} c={c_mbu}");
            }
            for &anc in [pt, tt].iter().chain(pool_t.iter()) {
                assert_eq!(sim_rt.q[anc.0 as usize], 0, "rt_mbu anc dirty k={k} c={c_mbu}");
            }
        }
    }

    #[test]
    fn test_bezout_ap_exact() {
        let mut rng = Rng::new(0xbe20_07a9_2026_u64);
        for &bw in &[6usize, 7, 8, 12, 16] {
            let lim = 1u64 << bw;
            let mut cases: Vec<(u64, u64, u64, u64, bool, bool)> = Vec::with_capacity(64);
            // Edge cases: act=false (all 0), m=0 (a=0,c=1,ap=1,cp=0,mpar=1), m=1 (a=1,c=q0,ap=0,cp=1,mpar=0)
            cases.push((0, 0, 0, 0, false, false));
            cases.push((0, 1, 1, 0, true, true));
            cases.push((1, 1, 0, 1, false, true));
            cases.push((1, lim - 1, 0, 1, false, true));
            while cases.len() < 64 {
                if cases.len() % 11 == 0 {
                    cases.push((0, 0, 0, 0, false, false));
                    continue;
                }
                let mut a = 0u64;
                let mut c = 1u64;
                let mut ap = 1u64;
                let mut cp = 0u64;
                let mut mpar = true; // m=0 -> 1
                let steps = (rng.next() % 12) as usize;
                for _ in 0..steps {
                    let q = 1 + (rng.next() % 7);
                    let nc = a + q * c;
                    let ncp = ap + q * cp;
                    if nc >= lim || ncp >= lim { break; }
                    a = c; c = nc;
                    ap = cp; cp = ncp;
                    mpar = !mpar;
                }
                cases.push((a, c, ap, cp, mpar, true));
            }
            // Test forward compute + inverse round-trip!
            let mut b = B::new();
            let aq = b.alloc_n(bw);
            let cq = b.alloc_n(bw);
            let cpq = b.alloc_n(bw);
            let mpq = b.alloc();
            let actq = b.alloc();
            let apq = b.alloc_n(bw);
            let c0 = b.alloc();
            let h = b.alloc();
            let pool = b.alloc_n(2 * bw + 12);
            let dirty = b.alloc_n(2 * bw + 6);
            bezout_ap_from_accp(&mut b, &aq, &cq, &cpq, mpq, actq, &apq, c0, h, &pool, &dirty);
            b.flush_dependency();

            let mut b_rt = B::new();
            let aq2 = b_rt.alloc_n(bw);
            let cq2 = b_rt.alloc_n(bw);
            let cpq2 = b_rt.alloc_n(bw);
            let mpq2 = b_rt.alloc();
            let actq2 = b_rt.alloc();
            let apq2 = b_rt.alloc_n(bw);
            let c02 = b_rt.alloc();
            let h2 = b_rt.alloc();
            let pool2 = b_rt.alloc_n(2 * bw + 12);
            let dirty2 = b_rt.alloc_n(2 * bw + 6);
            b_rt.begin();
            bezout_ap_from_accp(&mut b_rt, &aq2, &cq2, &cpq2, mpq2, actq2, &apq2, c02, h2, &pool2, &dirty2);
            let rec = b_rt.end();
            b_rt.play(&rec, false);
            b_rt.play(&rec, true);
            b_rt.flush_dependency();

            let init_fn = |w: &mut [u64], a_r: &[QubitId], c_r: &[QubitId], cp_r: &[QubitId], m_r: QubitId, ac_r: QubitId, d_r: &[QubitId]| {
                for (s, &(av, cv, _apv, cpv, mpv, actv)) in cases.iter().enumerate() {
                    put_n(w, a_r, s, &N::from(av));
                    put_n(w, c_r, s, &N::from(cv));
                    put_n(w, cp_r, s, &N::from(cpv));
                    if mpv { w[m_r.0 as usize] |= 1u64 << s; }
                    if actv { w[ac_r.0 as usize] |= 1u64 << s; }
                    for (j, &dq) in d_r.iter().enumerate() {
                        if ((s + j) & 1) == 1 { w[dq.0 as usize] |= 1u64 << s; }
                    }
                }
            };
            let mut sim = run(&b.ops, b.peak as usize, &|w| init_fn(w, &aq, &cq, &cpq, mpq, actq, &dirty));
            let mut sim_rt = run(&b_rt.ops, b_rt.peak as usize, &|w| init_fn(w, &aq2, &cq2, &cpq2, mpq2, actq2, &dirty2));
            assert_eq!(sim.phase, 0, "bezout fwd phase bw={bw}");
            assert_eq!(sim_rt.phase, 0, "bezout rt phase bw={bw}");
            for (s, &(_, _, apv, _, _, _)) in cases.iter().enumerate() {
                let got = get_n(&mut sim.q, &apq, s).as_limbs()[0];
                let got_rt = get_n(&mut sim_rt.q, &apq2, s).as_limbs()[0];
                assert_eq!(got, apv, "bezout fwd mismatch bw={bw} s={s}");
                assert_eq!(got_rt, 0, "bezout rt mismatch bw={bw} s={s}");
            }
            for &anc in [c0, h].iter().chain(pool.iter()) {
                assert_eq!(sim.q[anc.0 as usize], 0, "bezout fwd anc dirty bw={bw}");
            }
            for &anc in [c02, h2].iter().chain(pool2.iter()) {
                assert_eq!(sim_rt.q[anc.0 as usize], 0, "bezout rt anc dirty bw={bw}");
            }
        }
    }

    #[test]
    fn test_recover_cp_from_ac_multithresh_exact() {
        let mut rng = Rng::new(0x55AA_1234_9876_CAFE);
        super::super::lehmer_pl::set_lehmer_q_cap(1100);
        for &bw in &[6usize, 8, 9, 10, 11, 12, 16] {
            let lim = 1u64 << bw;
            let mut cases: Vec<(u64, u64, u64, bool, bool)> = Vec::with_capacity(64);
            // Edge cases: disabled, d=1 b=0, d=1 b=1, huge quotient b=1, b=d-1, Fibonacci worst cases
            cases.push((0, 0, 0, false, false));
            cases.push((0, 0, 0, true, false));
            cases.push((0, 1, 0, false, true)); // a=0, c=1, m_par_in = m_par_col^step0_ok = 0 => cp=0
            cases.push((1, 1, 1, true, true));  // a=1, c=1, m_par_in = 1 => cp=1
            // Huge quotient: a*cp = c*ap + (1 - 2*m_par_col) = c*ap + (2*m_par_in - 1) when act==1
            cases.push((1, lim - 1, 1, true, true));
            cases.push((1, lim - 1, lim - 2, false, true));
            cases.push((lim - 2, lim - 1, lim - 2, true, true));
            cases.push((lim - 2, lim - 1, 1, false, true));
            while cases.len() < 64 {
                let mut a = 0u64;
                let mut c = 1u64;
                let mut ap = 1u64;
                let mut cp = 0u64;
                let mut mpar_col = true; // m=0 -> 1
                let steps = 1 + (rng.next() % 18) as usize;
                for _ in 0..steps {
                    let q = if cases.len() < 16 { 1 } else { 1 + (rng.next() % 9) };
                    let nc = a + q * c;
                    let ncp = ap + q * cp;
                    if nc >= lim || ncp >= lim { break; }
                    a = c; c = nc;
                    ap = cp; cp = ncp;
                    mpar_col = !mpar_col;
                }
                // Caller passes m_par_in = mpar_col ^ step0_ok = !mpar_col
                cases.push((a, c, cp, !mpar_col, true));
            }
            let mut b = B::new();
            let aq = b.alloc_n(bw);
            let cq = b.alloc_n(bw);
            let cpq = b.alloc_n(bw);
            let mpq = b.alloc();
            let actq = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let dirty = b.alloc_n(2 * bw + 8);
            let ok_mt = recover_cp_from_ac_multithresh(&mut b, &cpq, &aq, &cq, mpq, actq, c0, h, &[], &dirty);
            assert!(ok_mt, "recover_cp_from_ac_multithresh returned false for bw={bw}");
            b.flush_dependency();

            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, &(av, cv, _cpv, mpv, actv)) in cases.iter().enumerate() {
                    put_n(w, &aq, s, &N::from(av));
                    put_n(w, &cq, s, &N::from(cv));
                    if mpv { w[mpq.0 as usize] |= 1u64 << s; }
                    if actv { w[actq.0 as usize] |= 1u64 << s; }
                    for (j, &dq) in dirty.iter().enumerate() {
                        if ((s + j) & 1) == 1 { w[dq.0 as usize] |= 1u64 << s; }
                    }
                }
            });
            assert_eq!(sim.phase, 0, "recover_cp phase err bw={bw}");
            for (s, &(av, cv, cpv, mpv, actv)) in cases.iter().enumerate() {
                let got_cp = get_n(&mut sim.q, &cpq, s).as_limbs()[0];
                let got_a = get_n(&mut sim.q, &aq, s).as_limbs()[0];
                let got_c = get_n(&mut sim.q, &cq, s).as_limbs()[0];
                assert_eq!(got_a, av, "a mutated bw={bw} s={s}");
                assert_eq!(got_c, cv, "c mutated bw={bw} s={s}");
                assert_eq!(got_cp, cpv, "cp mismatch bw={bw} s={s} (a={av} c={cv} mp={mpv} act={actv})");
            }
            for wi in (dirty.last().unwrap().0 as usize + 1)..b.peak as usize {
                assert_eq!(sim.q[wi], 0, "recover_cp ancilla garbage wire {wi} bw={bw}");
            }
            assert_eq!(sim.q[c0.0 as usize], 0, "c0 dirty bw={bw}");
            assert_eq!(sim.q[h.0 as usize], 0, "h dirty bw={bw}");
        }
    }

    #[test]
    fn test_ge_probe_mbu_blocked_exact() {
        let mut rng = Rng::new(0xA5A5_1337_900D_F00D);
        for &(al, dl, plen, gated) in &[
            (16usize, 16usize, 4usize, false),
            (16, 16, 6, true),
            (20, 16, 5, true),
            (16, 20, 5, true),
            (24, 22, 8, true),
            (18, 18, 3, true),
        ] {
            let mut cases: Vec<(u64, u64, bool)> = Vec::with_capacity(64);
            let am = (1u64 << al) - 1;
            let dm = (1u64 << dl) - 1;
            cases.push((0, 0, true));
            cases.push((0, 1, true));
            cases.push((1, 0, true));
            cases.push((am, dm, true));
            cases.push((am, am & dm, true));
            cases.push(((am & dm).saturating_sub(1), am & dm, true));
            cases.push((am, dm, false));
            cases.push((0, dm, false));
            while cases.len() < 64 {
                let av = rng.next() & am;
                let dv = if cases.len() < 24 { av & dm } else { rng.next() & dm };
                let gv = !gated || (rng.next() & 3) != 0;
                cases.push((av, dv, gv));
            }
            let mut b = B::new();
            let aq = b.alloc_n(al);
            let dq = b.alloc_n(dl);
            let out = b.alloc();
            let check = b.alloc();
            let gq = b.alloc();
            let c0 = b.alloc();
            let pool = b.alloc_n(plen);
            let dirty = b.alloc_n(al.max(dl) + 4);
            let gate = if gated { Some(gq) } else { None };
            // Compute via ge_probe_pool_fresh inside end_carry_pair, copy to check, then MBU-uncompute!
            b.begin();
            ge_probe_pool_fresh(&mut b, &aq, &dq, out, gate, c0, &pool, &dirty);
            let rec = b.end_carry_pair();
            b.play(&rec, false);
            b.cx(out, check);
            b.play(&rec, true);
            b.flush_dependency();

            let sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, &(av, dv, gv)) in cases.iter().enumerate() {
                    put_n(w, &aq, s, &N::from(av));
                    put_n(w, &dq, s, &N::from(dv));
                    if gv { w[gq.0 as usize] |= 1u64 << s; }
                    for (j, &q) in dirty.iter().enumerate() {
                        if ((s + j) & 1) == 1 { w[q.0 as usize] |= 1u64 << s; }
                    }
                }
            });
            assert_eq!(sim.phase, 0, "ge_mbu_blk phase err al={al} dl={dl} plen={plen} g={gated}");
            assert_eq!(sim.q[out.0 as usize], 0, "out not uncomputed al={al} dl={dl} plen={plen}");
            assert_eq!(sim.q[c0.0 as usize], 0, "c0 dirty");
            for &pq in &pool {
                assert_eq!(sim.q[pq.0 as usize], 0, "pool dirty al={al} dl={dl} plen={plen}");
            }
            for (s, &(av, dv, gv)) in cases.iter().enumerate() {
                let want = u64::from((!gated || gv) && av >= dv);
                let got = (sim.q[check.0 as usize] >> s) & 1;
                assert_eq!(got, want, "ge_mbu_blk mismatch s={s} a={av} d={dv} g={gv} al={al} dl={dl} plen={plen}");
            }
        }
    }

}
