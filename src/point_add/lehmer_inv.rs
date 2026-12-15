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
use super::frogdrop::cadd_tail_and_mixed;
use super::modp_frogdrop::inc_dirty_free;
use crate::circuit::QubitId;

/// Clean-pool multi-controlled X (`target ^= AND(ctrls)`):
/// Uses `n - 1` Toffolis (1.0 T/bit via `and_c`/`and_u` ladder!) when `pool.len() >= n - 2`,
/// hybrid `4*n - 3*k - 8` Toffolis for partial `pool`, falling back to `mcx_dirty` when `pool` is empty.
pub fn mcx_pool(
    b: &mut B,
    ctrls: &[QubitId],
    target: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let n = ctrls.len();
    match n {
        0 => b.x(target),
        1 => b.cx(ctrls[0], target),
        2 => b.ccx(ctrls[0], ctrls[1], target),
        _ if pool.len() >= n - 2 => {
            b.and_c(ctrls[0], ctrls[1], pool[0]);
            for i in 1..n - 2 {
                b.and_c(pool[i - 1], ctrls[i + 1], pool[i]);
            }
            b.ccx(pool[n - 3], ctrls[n - 1], target);
            for i in (1..n - 2).rev() {
                b.and_u(pool[i - 1], ctrls[i + 1], pool[i]);
            }
            b.and_u(ctrls[0], ctrls[1], pool[0]);
        }
        _ if !pool.is_empty() => {
            let k = pool.len();
            b.and_c(ctrls[0], ctrls[1], pool[0]);
            for i in 1..k {
                b.and_c(pool[i - 1], ctrls[i + 1], pool[i]);
            }
            let mut rem = Vec::with_capacity(n - k);
            rem.push(pool[k - 1]);
            rem.extend_from_slice(&ctrls[k + 1..]);
            mcx_dirty(b, &rem, target, dirty);
            for i in (1..k).rev() {
                b.and_u(pool[i - 1], ctrls[i + 1], pool[i]);
            }
            b.and_u(ctrls[0], ctrls[1], pool[0]);
        }
        _ => mcx_dirty(b, ctrls, target, dirty),
    }
}

/// Clean-pool nonzero probe: `out ^= (gate ? gate : 1) & [x != 0]` at 1.0 T/bit (vs 4.0 T/bit `mcx_dirty`!).
pub fn nz_probe_pool(
    b: &mut B,
    x: &[QubitId],
    out: QubitId,
    gate: Option<QubitId>,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    match gate { Some(g) => b.cx(g, out), None => b.x(out) }
    let mut ctrls = Vec::with_capacity(x.len() + 1);
    if let Some(g) = gate { ctrls.push(g); }
    for &q in x { b.x(q); ctrls.push(q); }
    mcx_pool(b, &ctrls, out, pool, dirty);
    for &q in x { b.x(q); }
}

/// Exact, ultra-cheap trailing-zero count: `ez ^= v2(x)` for `v2(x) <= emax < 2^{ez.len()}`.
/// Clean thermometer prefix-AND cuts `v2_probe_g` by ~40x (`~1,040 T -> 25 T` for `emax = 26`!) using `pool`.
/// Supports single-block (1.0 T/bit), chunked multi-block (~1.6 T/bit), and `mcx_pool` fallback.
pub fn v2_probe_pool(
    b: &mut B,
    x: &[QubitId],
    ez: &[QubitId],
    emax: usize,
    gate: Option<QubitId>,
    tmp: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let w = ez.len();
    let lim = emax.min(x.len()).min((1usize << w) - 1);
    if lim == 0 { return; }
    if lim == 1 {
        b.x(x[0]);
        match gate {
            None => b.cx(x[0], ez[0]),
            Some(g) => b.ccx(g, x[0], ez[0]),
        }
        b.x(x[0]);
        return;
    }

    let need1 = if gate.is_some() { lim } else { lim - 1 };
    fn run_block(
        b: &mut B,
        x_blk: &[QubitId],
        start_k: usize,
        run_in: Option<QubitId>,
        ez: &[QubitId],
        a: &[QubitId],
        save_to: Option<QubitId>,
        do_xor: bool,
    ) {
        let c = x_blk.len();
        let w = ez.len();
        debug_assert!(c >= 1);
        match run_in {
            None => {
                // Thermometer bit 0 is x_blk[0] itself; bits 1..c sit in a[0..c-1]
                if c >= 2 {
                    b.and_c(x_blk[0], x_blk[1], a[0]);
                    for i in 2..c {
                        b.and_c(a[i - 2], x_blk[i], a[i - 1]);
                    }
                }
                if do_xor {
                    let d0 = (start_k + 1) ^ start_k;
                    for bit in 0..w { if ((d0 >> bit) & 1) == 1 { b.cx(x_blk[0], ez[bit]); } }
                    for i in 1..c {
                        let k = start_k + i;
                        let diff = (k + 1) ^ k;
                        let tk = a[i - 1];
                        for bit in 0..w { if ((diff >> bit) & 1) == 1 { b.cx(tk, ez[bit]); } }
                    }
                }
                if let Some(dst) = save_to {
                    let last = if c == 1 { x_blk[0] } else { a[c - 2] };
                    b.cx(last, dst);
                }
                if c >= 2 {
                    for i in (2..c).rev() {
                        b.and_u(a[i - 2], x_blk[i], a[i - 1]);
                    }
                    b.and_u(x_blk[0], x_blk[1], a[0]);
                }
            }
            Some(g) => {
                b.and_c(g, x_blk[0], a[0]);
                for i in 1..c {
                    b.and_c(a[i - 1], x_blk[i], a[i]);
                }
                if do_xor {
                    for i in 0..c {
                        let k = start_k + i;
                        let diff = (k + 1) ^ k;
                        let tk = a[i];
                        for bit in 0..w { if ((diff >> bit) & 1) == 1 { b.cx(tk, ez[bit]); } }
                    }
                }
                if let Some(dst) = save_to {
                    b.cx(a[c - 1], dst);
                }
                for i in (1..c).rev() {
                    b.and_u(a[i - 1], x_blk[i], a[i]);
                }
                b.and_u(g, x_blk[0], a[0]);
            }
        }
    }

    // Min recursion depth (0 = 1-level, 1 = 2-level, ...) for exact XOR-involution chunked thermometer.
    fn best_split(len: usize, p: usize, gated: bool) -> Option<(usize, usize)> {
        let need1 = if gated { len } else { len.saturating_sub(1) };
        if p >= need1 { return Some((0, 1)); }
        if len <= 1 || p < 2 { return None; }
        let mut best: Option<(usize, usize)> = None;
        for nb in 2..=len.min(p) {
            let c = (len + nb - 1) / nb;
            let actual_nb = (len + c - 1) / c;
            if actual_nb < 2 || actual_nb - 1 >= p { continue; }
            if let Some((sub_d, _)) = best_split(c, p - (actual_nb - 1), true) {
                let cand = (sub_d + 1, nb);
                if best.map_or(true, |b0| cand.0 < b0.0) {
                    best = Some(cand);
                }
            }
        }
        best
    }

    fn run_rec(
        b: &mut B,
        x_blk: &[QubitId],
        start_k: usize,
        run_in: Option<QubitId>,
        ez: &[QubitId],
        fp: &[QubitId],
        save_to: Option<QubitId>,
        do_xor: bool,
    ) {
        let len = x_blk.len();
        let need1 = if run_in.is_some() { len } else { len.saturating_sub(1) };
        if fp.len() >= need1 {
            run_block(b, x_blk, start_k, run_in, ez, fp, save_to, do_xor);
            return;
        }
        let (_, nb) = best_split(len, fp.len(), run_in.is_some()).expect("run_rec fit");
        let c = (len + nb - 1) / nb;
        let mut ranges: Vec<(usize, usize)> = Vec::with_capacity(nb);
        let mut s = 0usize;
        while s < len {
            let e = (s + c).min(len);
            ranges.push((s, e));
            s = e;
        }
        let actual_nb = ranges.len();
        let blk_ok = &fp[..actual_nb - 1];
        let sub_fp = &fp[actual_nb - 1..];
        for bi in 0..actual_nb {
            let (lo, hi) = ranges[bi];
            let r_in = if bi == 0 { run_in } else { Some(blk_ok[bi - 1]) };
            let sub_save = if bi + 1 < actual_nb { Some(blk_ok[bi]) } else { save_to };
            run_rec(b, &x_blk[lo..hi], start_k + lo, r_in, ez, sub_fp, sub_save, do_xor);
        }
        for bi in (0..actual_nb - 1).rev() {
            let (lo, hi) = ranges[bi];
            let r_in = if bi == 0 { run_in } else { Some(blk_ok[bi - 1]) };
            run_rec(b, &x_blk[lo..hi], start_k + lo, r_in, ez, sub_fp, Some(blk_ok[bi]), false);
        }
    }

    // `tmp` is a guaranteed clean |0> qubit unused by `run_block` — append it to `pool` for +1 free clean wire!
    let mut full_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + 1);
    full_pool.extend_from_slice(pool);
    full_pool.push(tmp);
    let _ = need1;
    if best_split(lim, full_pool.len(), gate.is_some()).is_some() {
        for k in 0..lim { b.x(x[k]); }
        run_rec(b, &x[..lim], 0, gate, ez, &full_pool, None, true);
        for k in 0..lim { b.x(x[k]); }
        return;
    }

    // Ultra-tight exact XOR-involution fallback (only when pool.len() <= 4 at lim=26):
    // Computes ez ^= min(v2(x), lim) independently of initial ez (safe across ANY pool sizes!).
    let safe_dirty: Vec<QubitId> = dirty
        .iter()
        .copied()
        .filter(|q| !x[..lim].contains(q) && !ez.contains(q) && Some(*q) != gate && *q != tmp)
        .collect();
    for k in 0..lim { b.x(x[k]); }
    let mut ctrls: Vec<QubitId> = Vec::with_capacity(lim + 1);
    for k in 0..lim {
        ctrls.clear();
        if let Some(g) = gate { ctrls.push(g); }
        ctrls.extend_from_slice(&x[..=k]);
        let d = k ^ (k + 1);
        if d.count_ones() == 1 {
            let bit = d.trailing_zeros() as usize;
            mcx_pool(b, &ctrls, ez[bit], pool, &safe_dirty);
        } else {
            mcx_pool(b, &ctrls, tmp, pool, &safe_dirty);
            for i in 0..w {
                if ((d >> i) & 1) == 1 { b.cx(tmp, ez[i]); }
            }
            mcx_pool(b, &ctrls, tmp, pool, &safe_dirty);
        }
    }
    for k in 0..lim { b.x(x[k]); }
}

/// Clean-pool exact leading-zero count: `lz ^= clz(x)` up to `lmax` (~40x cheaper than `clz_probe`!).
pub fn clz_probe_pool(
    b: &mut B,
    x: &[QubitId],
    lz: &[QubitId],
    lmax: usize,
    gate: Option<QubitId>,
    tmp: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let rev: Vec<QubitId> = x.iter().rev().copied().collect();
    v2_probe_pool(b, &rev, lz, lmax, gate, tmp, pool, dirty);
}

/// Exact, ultra-cheap trailing-zero count: `ez ^= v2(x)` for `v2(x) <= emax < 2^{ez.len()}`.
/// Optional `gate`: when `Some(g)`, only counts when `g == 1` (leaves `ez = 0` when `g == 0`).
pub fn v2_probe(b: &mut B, x: &[QubitId], ez: &[QubitId], emax: usize, tmp: QubitId, dirty: &[QubitId]) {
    v2_probe_g(b, x, ez, emax, None, tmp, dirty);
}

pub fn v2_probe_g(
    b: &mut B,
    x: &[QubitId],
    ez: &[QubitId],
    emax: usize,
    gate: Option<QubitId>,
    tmp: QubitId,
    dirty: &[QubitId],
) {
    use super::mask::mcx_dirty;
    let w = ez.len();
    let lim = emax.min(x.len()).min((1usize << w) - 1);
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

/// Exact leading-zero count: `lz ^= clz(x)` up to `lmax`.
pub fn clz_probe(b: &mut B, x: &[QubitId], lz: &[QubitId], lmax: usize, tmp: QubitId, dirty: &[QubitId]) {
    let rev: Vec<QubitId> = x.iter().rev().copied().collect();
    v2_probe_g(b, &rev, lz, lmax, None, tmp, dirty);
}

/// Negate `z` modulo 2^L in place (two's complement: ~z + 1), optionally controlled by `ctl`.
/// Uses `dirty` (>= z.len() + 1 wires disjoint from z and ctl) for zero-clean-ancilla increment.
pub fn neg_mod2k(b: &mut B, z: &[QubitId], ctl: Option<QubitId>, dirty: &[QubitId]) {
    if z.is_empty() { return; }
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

/// Clean-pool two's-complement negation `z <- -z (mod 2^L)` (`~z + 1`, 1.0 T/bit via `inc_mixed_x` instead of 4.0 T/bit!).
pub fn neg_mod2k_pool(
    b: &mut B,
    z: &[QubitId],
    ctl: Option<QubitId>,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if z.is_empty() { return; }
    if z.len() <= 2 || pool.is_empty() {
        neg_mod2k(b, z, ctl, dirty);
        return;
    }
    let used_anc = pool.len().min(z.len().saturating_sub(2));
    let anc = &pool[..used_anc];
    let mut inc_dirty = dirty.to_vec();
    if inc_dirty.len() < z.len() + 2 && used_anc < pool.len() {
        inc_dirty.extend_from_slice(&pool[used_anc..]);
    }
    match ctl {
        None => {
            for &q in z { b.x(q); }
            if super::devsw_d2::on(4) {
                super::frogdrop::inc_mixed_x(b, z[0], &z[1..], anc, &inc_dirty, &[]);
            } else {
                super::frogdrop::inc_mixed(b, z[0], &z[1..], anc, &inc_dirty);
            }
            b.x(z[0]);
        }
        Some(c) => {
            for &q in z { b.cx(c, q); }
            if super::devsw_d2::on(4) {
                super::frogdrop::inc_mixed_x(b, c, z, anc, &inc_dirty, &[]);
            } else {
                super::frogdrop::inc_mixed(b, c, z, anc, &inc_dirty);
            }
        }
    }
}

/// Clean-pool increment/decrement `t += 1` (`!sub`) or `t -= 1` (`sub`) mod `2^n` (1.0 T/bit via `inc_mixed_x`!).
pub fn add_const_1_pool(
    b: &mut B,
    t: &[QubitId],
    ctl: Option<QubitId>,
    sub: bool,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if t.is_empty() { return; }
    if t.len() <= 2 || pool.is_empty() {
        add_const_u64(b, t, 1, ctl, sub, dirty);
        return;
    }
    let used_anc = pool.len().min(t.len().saturating_sub(2));
    let anc = &pool[..used_anc];
    let mut inc_dirty = dirty.to_vec();
    if inc_dirty.len() < t.len() + 2 && used_anc < pool.len() {
        inc_dirty.extend_from_slice(&pool[used_anc..]);
    }
    if sub { for &q in t { b.x(q); } }
    match ctl {
        None => {
            if super::devsw_d2::on(4) {
                super::frogdrop::inc_mixed_x(b, t[0], &t[1..], anc, &inc_dirty, &[]);
            } else {
                super::frogdrop::inc_mixed(b, t[0], &t[1..], anc, &inc_dirty);
            }
            b.x(t[0]);
        }
        Some(c) => {
            if super::devsw_d2::on(4) {
                super::frogdrop::inc_mixed_x(b, c, t, anc, &inc_dirty, &[]);
            } else {
                super::frogdrop::inc_mixed(b, c, t, anc, &inc_dirty);
            }
        }
    }
    if sub { for &q in t { b.x(q); } }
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
/// Uses Dihedral Gray-code Reflection network (`(m + 1) * floor(n/2)` Fredkins, 0 ancillas -> ~40% fewer T for 5-bit `amt`!).
pub fn barrel_rot(b: &mut B, v: &[QubitId], amt: &[QubitId], down: bool) {
    let n = v.len();
    if n < 2 || amt.is_empty() { return; }
    let mut active: Vec<(QubitId, usize)> = Vec::with_capacity(amt.len());
    for (k, &ck) in amt.iter().enumerate() {
        let sh = (1usize << k) % n;
        if sh == 0 { continue; }
        let step = if down { sh } else { n - sh };
        active.push((ck, step));
    }
    let m = active.len();
    if m == 0 { return; }
    if m == 1 {
        let (ck, step) = active[0];
        let mut vis = vec![false; n];
        for start in 0..n {
            if vis[start] { continue; }
            let mut cyc = vec![];
            let mut cur = start;
            while !vis[cur] {
                vis[cur] = true;
                cyc.push(cur);
                cur = (cur + step) % n;
            }
            if cyc.len() < 2 { continue; }
            for j in 0..cyc.len() - 1 {
                cswap_regs(b, ck, &[v[cyc[j]]], &[v[cyc[j + 1]]]);
            }
        }
        return;
    }
    // Suffix sums: a[k] - a[k+1] === step_k (mod n), a[m] = 0 (or 1 when n is even and +1 yields more even offsets).
    let mut a = vec![0usize; m + 1];
    for k in (0..m).rev() {
        a[k] = (a[k + 1] + active[k].1) % n;
    }
    if n % 2 == 0 {
        let ev0 = a.iter().filter(|&&x| x % 2 == 0).count();
        let ev1 = a.iter().filter(|&&x| (x + 1) % 2 == 0).count();
        if ev1 > ev0 {
            for x in &mut a { *x = (*x + 1) % n; }
        }
    }
    let apply_refl = |b: &mut B, ctrl: QubitId, ak: usize| {
        for i in 0..n {
            let j = (ak + n - i) % n;
            if i < j {
                b.cswap(ctrl, v[i], v[j]);
            }
        }
    };
    // y_0 = c_0, y_k = c_{k-1} ^ c_k (1 <= k < m), y_m = c_{m-1} (in-place Gray controls, 0 ancillas!)
    apply_refl(b, active[0].0, a[0]);
    for k in 1..m {
        b.cx(active[k - 1].0, active[k].0);
        apply_refl(b, active[k].0, a[k]);
        b.cx(active[k - 1].0, active[k].0);
    }
    apply_refl(b, active[m - 1].0, a[m]);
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

/// Optimal split of clean `pool` between `inc_mixed_x` tail-carry `anc` (saves ~2 T/qubit)
/// and adder `andc` carries (saves 1 T/qubit), minimizing exact Toffoli cost.
#[inline]
pub(crate) fn opt_anc_split(nm: usize, nt: usize, pool_len: usize, extra_e: usize) -> usize {
    if nt <= 2 || pool_len == 0 { return 0; }
    let max_a = (nt - 2).min(pool_len);
    if pool_len >= nm + max_a { return max_a; }
    let mut best_a = 0usize;
    let mut best_cost = usize::MAX;
    for a in 0..=max_a {
        let old_suf = nt - a;
        let mut inc_c = a + if old_suf <= 1 { 0 } else if old_suf == 2 { 1 } else { 4 * old_suf };
        for k in 0..=a {
            let suf = nt - k;
            let need = super::frogdrop::conditional_inc_need_x(suf, extra_e);
            if need <= a - k {
                let c = k + super::frogdrop::conditional_inc_cost_x(suf, extra_e);
                if c < inc_c { inc_c = c; }
            }
        }
        let andc_used = (pool_len - a).min(nm);
        let tot = inc_c + (nm - andc_used);
        if tot < best_cost {
            best_cost = tot;
            best_a = a;
        }
    }
    best_a
}

/// Fast controlled addition `t += g * s` with carry tail truncated at `tail` lanes,
/// using `cadd_tail_and_mixed` and optimally splitting `pool` between `conditional_inc_x` and `andc` carries.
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
    let extra_e = if super::devsw_d2::on(4) { 2 } else { 0 };
    let used_anc = opt_anc_split(nm, nt, pool.len(), extra_e);
    let anc = &pool[..used_anc];
    let mut andc: Vec<QubitId> = pool[used_anc..].to_vec();
    if nt == 0 {
        andc.push(h);
    }
    andc.truncate(nm);
    cadd_tail_and_mixed(b, g, &t[..nm], &s[..nm], &t[nm..nm + nt], c0, h, anc, dirty, &andc);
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

/// Fast in-place odd multiplication `x <- x * a (mod 2^L)` using `cadd_tail_and_mixed` with `tail` and clean `pool`.
/// Set `tail >= x.len()` for 100% exact (zero truncation); set `tail = 28..32` for ultra-low Toffoli!
pub fn mul_odd_fast(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    tail: usize,
    z_pad_len: usize,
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
        let rem_tail = l - lo - nm;
        let nt = if rem_tail <= tail + z_pad_len { rem_tail } else { tail };
        cadd_fast(b, x[i], &x[lo..], &a[1..1 + nm], nt, c0, h, pool, dirty);
    }
}

/// Exact inverse of `mul_odd_fast`: `x <- x / a (mod 2^L)`.
pub fn div_odd_fast(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    tail: usize,
    z_pad_len: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    mul_odd_fast(b, x, a, tail, z_pad_len, c0, h, pool, dirty);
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
    // 2. z += c * p (mod 2^L) via 6 NAF-shifted register adds (only ~1,500 T total!)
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
    // 3. Negate z iff m_par == 0
    b.x(m_par);
    neg_mod2k(b, z, Some(m_par), dirty);
    b.x(m_par);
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
    let xl = x_new.len();
    let yl = y.len();
    let tail_pad = (tail * 3 / 5).max(8);
    let use_r4_x = xl >= 3 && pool.len() >= 3 * xl + tail_pad && z.len() > xl + tail + 16;
    let use_r4_y = yl >= 3 && pool.len() >= 3 * yl + tail_pad && z.len() > yl + tail + 16;
    let ex_lim = emax.min(xl - 1);
    b.begin();
    v2_probe_pool(b, &x_new[..ex_lim + 1], ez, ex_lim, None, tmp, pool, dirty);
    let px = b.end();
    b.play(&px, false);
    barrel_rot(b, x_new, ez, true);
    barrel_rot(b, z, ez, false);
    if use_r4_x {
        mul_odd_radix4(b, z, x_new, tail, emax, c0, h, pool, dirty);
    } else {
        mul_odd_signed(b, z, x_new, tail, emax, tmp, c0, h, pool, dirty);
    }
    barrel_rot(b, x_new, ez, false);
    b.play(&px, true);

    // 2. z <- (-1)^{m_par - 1} * (c * p - z) (mod 2^L)
    cp_minus_fast(b, z, c, m_par, tail, tmp, c0, h, pool, dirty);

    // 3. z <- z / y (mod 2^L)
    let ey_lim = emax.min(yl - 1);
    b.begin();
    v2_probe_pool(b, &y[..ey_lim + 1], ez, ey_lim, None, tmp, pool, dirty);
    let py = b.end();
    b.play(&py, false);
    barrel_rot(b, y, ez, true);
    if use_r4_y {
        div_odd_radix4(b, z, y, tail, emax, c0, h, pool, dirty);
    } else {
        div_odd_signed(b, z, y, tail, emax, tmp, c0, h, pool, dirty);
    }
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
    mul_odd_fast(b, y_reg, c, tail, 0, c0, h, pool, dirty);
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

/// Clean-pool exact comparison `out ^= (gate ? gate : 1) & [a >= d]` at 1.0 T/bit (vs 2.0 T/bit `ge_probe`!).
/// Uses Gidney `and_c`/`and_u` borrow chain on top `k = pool.len().min(m)` bits and Cuccaro on bottom `m - k` bits.
pub fn ge_probe_pool(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    out: QubitId,
    gate: Option<QubitId>,
    c0: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let m = a.len().min(d.len());
    if m == 0 {
        if a.is_empty() {
            let mut ctrls = Vec::with_capacity(d.len() + 1);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in d { b.x(q); ctrls.push(q); }
            mcx_pool(b, &ctrls, out, pool, dirty);
            for &q in d { b.x(q); }
        } else {
            match gate { Some(g) => b.cx(g, out), None => b.x(out) }
        }
        return;
    }
    if pool.is_empty() {
        ge_probe(b, a, d, out, gate, c0, dirty);
        return;
    }
    let k = pool.len().min(m);
    let l0 = m - k;
    let bor = &pool[..k];
    let rem_pool = &pool[k..];

    let u = up_m(b, &a[..l0], &d[..l0], c0, true);
    let dn = down_m(b, &a[..l0], &d[..l0], c0, Dm::Restore, true);
    if l0 > 0 { b.play(&u, false); }

    for i in l0..m { b.x(a[i]); }
    for i in l0..m {
        if i == l0 && l0 == 0 {
            b.and_c(a[0], d[0], bor[0]);
        } else {
            let ci = if i == l0 { d[l0 - 1] } else { bor[i - 1 - l0] };
            b.cx(ci, a[i]);
            b.cx(ci, d[i]);
            b.and_c(a[i], d[i], bor[i - l0]);
            b.cx(ci, bor[i - l0]);
        }
    }

    let top_bor = bor[k - 1];
    if a.len() >= d.len() {
        match gate { Some(g) => b.cx(g, out), None => b.x(out) }
        let mut ctrls = Vec::with_capacity((a.len() - m) + 2);
        if let Some(g) = gate { ctrls.push(g); }
        for &q in &a[m..] { b.x(q); ctrls.push(q); }
        ctrls.push(top_bor);
        mcx_pool(b, &ctrls, out, rem_pool, dirty);
        for &q in &a[m..] { b.x(q); }
    } else {
        let mut ctrls = Vec::with_capacity((d.len() - m) + 2);
        if let Some(g) = gate { ctrls.push(g); }
        for &q in &d[m..] { b.x(q); ctrls.push(q); }
        b.x(top_bor);
        ctrls.push(top_bor);
        mcx_pool(b, &ctrls, out, rem_pool, dirty);
        b.x(top_bor);
        for &q in &d[m..] { b.x(q); }
    }

    for i in (l0..m).rev() {
        if i == l0 && l0 == 0 {
            b.and_u(a[0], d[0], bor[0]);
        } else {
            let ci = if i == l0 { d[l0 - 1] } else { bor[i - 1 - l0] };
            b.cx(ci, bor[i - l0]);
            b.and_u(a[i], d[i], bor[i - l0]);
            b.cx(ci, d[i]);
            b.cx(ci, a[i]);
        }
    }
    for i in l0..m { b.x(a[i]); }
    if l0 > 0 { b.play(&dn, false); }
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
    use super::mask::mcx_dirty;
    let m = a.len().min(d.len());
    if m == 0 {
        if a.is_empty() {
            // a = 0 >= d iff d == 0
            let mut ctrls = Vec::with_capacity(d.len() + 1);
            if let Some(g) = gate { ctrls.push(g); }
            for &q in d { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, out, dirty);
            for &q in d { b.x(q); }
        } else {
            // d = 0: always a >= 0
            match gate { Some(g) => b.cx(g, out), None => b.x(out) }
        }
        return;
    }
    let u = up_m(b, &a[..m], &d[..m], c0, true);
    let dn = down_m(b, &a[..m], &d[..m], c0, Dm::Restore, true);
    b.play(&u, false);
    // d[m-1] now holds borrow = [a[..m] < d[..m]]
    let bor = d[m - 1];
    if a.len() >= d.len() {
        // [a >= d] = 1 ^ ([a[m..] == 0] & bor)
        match gate { Some(g) => b.cx(g, out), None => b.x(out) }
        let mut ctrls = Vec::with_capacity((a.len() - m) + 2);
        if let Some(g) = gate { ctrls.push(g); }
        for &q in &a[m..] { b.x(q); ctrls.push(q); }
        ctrls.push(bor);
        mcx_dirty(b, &ctrls, out, dirty);
        for &q in &a[m..] { b.x(q); }
    } else {
        // d.len() > a.len(): [a >= d] = [d[m..] == 0] & !bor
        let mut ctrls = Vec::with_capacity((d.len() - m) + 2);
        if let Some(g) = gate { ctrls.push(g); }
        for &q in &d[m..] { b.x(q); ctrls.push(q); }
        b.x(bor);
        ctrls.push(bor);
        mcx_dirty(b, &ctrls, out, dirty);
        b.x(bor);
        for &q in &d[m..] { b.x(q); }
    }
    b.play(&dn, false);
}

/// Exact restoring binary division (optionally gated):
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
    // Use pool[0] as g_and when gate is Some (pool has >= 1 clean wire)
    for k in (0..q_out.len()).rev() {
        if k >= a.len() { continue; }
        let a_sl = &a[k..];
        ge_probe(b, a_sl, d, q_out[k], gate, c0, dirty);
        let nm = a_sl.len().min(d.len());
        match gate {
            None => csub_fast(b, q_out[k], a_sl, &d[..nm], a_sl.len(), c0, h, pool, dirty),
            Some(g) => {
                let g_and = pool[0];
                b.and_c(g, q_out[k], g_and);
                csub_fast(b, g_and, a_sl, &d[..nm], a_sl.len(), c0, h, &pool[1..], dirty);
                b.and_u(g, q_out[k], g_and);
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

/// Zero-ancilla-quotient in-place restoring division over bit range `k_lo..k_hi` (`k` from `k_hi - 1` down to `k_lo`),
/// upgraded with `v6` `ge_probe_pool` (2x fewer T on compare!).
pub fn div_rem_inplace_range(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    k_lo: usize,
    k_hi: usize,
    q_offset: usize,
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if k_lo >= k_hi { return; }
    let dl = d.len();
    assert!(a.len() >= dl + q_offset + k_hi, "div_rem_inplace_range: a too short");
    let (alloc_qb, q_bit, sub_pool) = if !pool.is_empty() {
        (None, pool[0], &pool[1..])
    } else {
        let qb = b.alloc();
        (Some(qb), qb, pool)
    };
    for k in (k_lo..k_hi).rev() {
        let a_sl = &a[k..dl + k + 1];
        ge_probe_pool(b, a_sl, d, q_bit, gate, c0, sub_pool, dirty);
        csub_fast(b, q_bit, a_sl, d, dl + 1, c0, h, sub_pool, dirty);
        b.swap(q_bit, a[dl + q_offset + k]);
    }
    if let Some(qb) = alloc_qb {
        b.free(qb);
    }
}

/// Exact inverse of `div_rem_inplace_range`: multiplies quotient in `a[d.len()+q_offset+k_lo..]` back into `a`!
pub fn div_rem_inplace_range_inv(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    k_lo: usize,
    k_hi: usize,
    q_offset: usize,
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if k_lo >= k_hi { return; }
    b.begin();
    div_rem_inplace_range(b, a, d, k_lo, k_hi, q_offset, gate, c0, h, pool, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Convenience full-range in-place restoring division (`k = 0..q_bits`, `q_offset = 0`).
pub fn div_rem_inplace(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    q_bits: usize,
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    div_rem_inplace_range(b, a, d, 0, q_bits, 0, gate, c0, h, pool, dirty);
}

/// Exact inverse of `div_rem_inplace`.
pub fn div_rem_inplace_inv(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    q_bits: usize,
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    div_rem_inplace_range_inv(b, a, d, 0, q_bits, 0, gate, c0, h, pool, dirty);
}

/// Zero-ancilla-quotient in-place non-restoring division:
///   `(a, d) -> (a % d in a[0..dl], a // d in a[dl..dl+q_bits])` assuming `0 <= a < d * 2^{q_bits}`,
///   `a.len() >= dl + q_bits`, and (when `gate == Some(0)`) `a[dl..dl+q_bits] == 0`!
/// Replaces restoring `div_rem_inplace` with zero `ge_probe_pool`, 1 CNOT per quotient bit, and 0 extra Q (~2.2x fewer T)!
pub fn div_rem_nr_inplace(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    q_bits: usize,
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let dl = d.len();
    if q_bits == 0 || dl == 0 { return; }
    assert!(a.len() >= dl + q_bits, "div_rem_nr_inplace: a too short");

    match gate {
        None => {
            for k in (0..q_bits).rev() {
                let ext_sl = &a[k..k + dl + 1];
                let t = &ext_sl[..dl];
                let tl = &ext_sl[dl..dl + 1];
                if k == q_bits - 1 {
                    add_uncontrolled_tail(b, true, t, d, tl, c0, h, pool, dirty);
                } else {
                    let andc = &pool[..pool.len().min(dl)];
                    let sig = a[k + dl + 1];
                    b.cx(sig, c0);
                    add_signed_tail(b, sig, c0, t, d, tl, h, &[], dirty, andc);
                    b.cx(sig, c0);
                }
                b.x(a[k + dl]);
            }
            b.x(a[dl]);
            cadd_fast(b, a[dl], &a[..dl], d, 0, c0, h, pool, dirty);
            b.x(a[dl]);
        }
        Some(g) => {
            let (alloc_ex, ex1, work_pool) = if !pool.is_empty() {
                (None, pool[0], &pool[1..])
            } else {
                let q = b.alloc();
                (Some(q), q, pool)
            };
            let mut full_wp: Vec<QubitId> = Vec::with_capacity(work_pool.len() + 1);
            full_wp.extend_from_slice(work_pool);
            full_wp.push(ex1);
            let use_dg = q_bits >= 2
                && full_wp.len() >= dl
                && q_bits * (full_wp.len() - dl).min(dl) > dl;
            if use_dg {
                let d_g = &full_wp[..dl];
                let wp = &full_wp[dl..];
                for i in 0..dl {
                    b.and_c(g, d[i], d_g[i]);
                }
                for k in (0..q_bits).rev() {
                    let ext_sl = &a[k..k + dl + 1];
                    let t = &ext_sl[..dl];
                    let tl = &ext_sl[dl..dl + 1];
                    if k == q_bits - 1 {
                        add_uncontrolled_tail(b, true, t, d_g, tl, c0, h, wp, dirty);
                    } else {
                        let andc = &wp[..wp.len().min(dl)];
                        let sig = a[k + dl + 1];
                        b.cx(sig, c0);
                        add_signed_tail(b, sig, c0, t, d_g, tl, h, &[], dirty, andc);
                        b.cx(sig, c0);
                    }
                    b.cx(g, a[k + dl]);
                }
                for i in (0..dl).rev() {
                    b.and_u(g, d[i], d_g[i]);
                }
            } else {
                for k in (0..q_bits).rev() {
                    let ext_sl = &a[k..k + dl + 1];
                    if k == q_bits - 1 {
                        csub_fast(b, g, ext_sl, d, 1, c0, h, work_pool, dirty);
                    } else {
                        let sig = a[k + dl + 1];
                        for &q in ext_sl { b.cx(sig, q); }
                        cadd_fast(b, g, ext_sl, d, 1, c0, h, work_pool, dirty);
                        for &q in ext_sl { b.cx(sig, q); }
                    }
                    b.cx(g, a[k + dl]);
                }
            }
            b.x(a[dl]);
            b.and_c(g, a[dl], ex1);
            cadd_fast(b, ex1, &a[..dl], d, 0, c0, h, work_pool, dirty);
            b.and_u(g, a[dl], ex1);
            b.x(a[dl]);
            if let Some(q) = alloc_ex {
                b.free(q);
            }
        }
    }
}

/// Exact inverse of `div_rem_nr_inplace`.
pub fn div_rem_nr_inplace_inv(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    q_bits: usize,
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let alloc_ex = if gate.is_some() && pool.is_empty() { Some(b.alloc()) } else { None };
    let mut p_loc: Vec<QubitId> = Vec::with_capacity(pool.len() + if alloc_ex.is_some() { 1 } else { 0 });
    if let Some(q) = alloc_ex { p_loc.push(q); }
    p_loc.extend_from_slice(pool);
    b.begin();
    div_rem_nr_inplace(b, a, d, q_bits, gate, c0, h, &p_loc, dirty);
    let rec = b.end();
    b.play(&rec, true);
    if let Some(q) = alloc_ex { b.free(q); }
}

/// Core zero-alloc non-restoring division kernel (`work_pool` disjoint from `pad_slice`).
/// Three-way exact optimal dispatch:
///   1. `gate == None`: Zero-Tail + Zero-Pad (`nt = 1`, `need_real = (dl + 1).saturating_sub(al)`,
///      aliasing `ext[al+need_real..dl+ql]` directly onto `q_out[0..]` since step `k` clears `ext[k+dl]` before step `k-1` writes it!).
///   2. `gate == Some(g) && q_zero_when_inactive`: Generalized 1-CNOT Zero-Tail theorem!
///      Let `floor_hi = al.max(dl)` (required even when `zero_hi_when_inactive` so rare
///      `g == 1 && a >= d * 2^{ql}` overflow states keep `ext[prev_sgn]` clean and never
///      lend dirty `|1>` wires into `and_c`/`and_u`).
///      At each step `k = ql-1..0`, `sgn_idx = max(floor_hi, k+dl)`:
///      - On `g == 0`, `q_out == 0` stays `0`, so `V_k = a - d * 2^k in (-2^{sgn_idx}, 2^{sgn_idx})`
///        strictly for all `a < 2^{floor_hi}`, `d < 2^{dl}` (incl. `d == 0`).
///      - On `g == 1`, `V_k in (-2^{sgn_idx}, 2^{sgn_idx})` unconditionally for all `a < 2^{al}` (incl. overflow).
///      Thus `ext[prev_sgn]` identically equals `ext[sgn_idx]` whenever `prev_sgn = sgn_idx + 1`,
///      so ONE CNOT `cx(ext[sgn_idx], ext[prev_sgn])` clears `ext[prev_sgn] -> |0>` on 100% of shots,
///      keeping `nt <= 2` (`1` CCX inline!) for all `k + dl >= floor_hi`, lending `ext[w..el] + q_out[..k] + h`
///      into `andc`, and saving `-1` pad qubit whenever `dl + ql > al`!
///   3. `gate == Some(g) && !q_zero_when_inactive`: Zero-Tail + Zero-Pad (`need_real = (dl+1).saturating_sub(al)`,
///      `extra_one`, safe even when `q_out != 0` on `g == 0` shots!).
fn div_rem_nr_core(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    q_zero_when_inactive: bool,
    zero_hi_when_inactive: bool,
    c0: QubitId,
    h: QubitId,
    work_pool: &[QubitId],
    dirty: &[QubitId],
    pad_slice: &[QubitId],
    extra_one: Option<QubitId>,
) {
    let al = a.len();
    let dl = d.len();
    let ql = q_out.len();
    let use_q_alias = !(gate.is_some() && q_zero_when_inactive) && dl <= al && (dl + ql) > (al + pad_slice.len());
    let alias_n = if use_q_alias { (dl + ql) - (al + pad_slice.len()) } else { 0 };
    if use_q_alias {
        assert!(al + pad_slice.len() >= dl + 1, "div_rem_nr_core: insufficient real pad for zero-pad aliasing");
        assert!(alias_n < ql, "div_rem_nr_core: alias_n must be < ql");
    }
    let el = al + pad_slice.len() + alias_n;
    let mut ext: Vec<QubitId> = Vec::with_capacity(el);
    ext.extend_from_slice(a);
    ext.extend_from_slice(pad_slice);
    if alias_n > 0 {
        ext.extend_from_slice(&q_out[..alias_n]);
    }

    match gate {
        None => {
            let el_real = al + pad_slice.len();
            for k in (0..ql).rev() {
                let t = &ext[k..k + dl];
                let tl = &ext[k + dl..k + dl + 1];
                let sgn_k = ext[k + dl];
                // Disjoint unconditionally-|0> lanes: real pad ext[k+dl+1..el_real] + unaliased/above-window q_out[q_lo..k]!
                let ext_z = if k + dl + 1 < el_real { &ext[k + dl + 1..el_real] } else { &[] };
                let q_lo = if alias_n > 0 { (k + dl + 1).saturating_sub(el_real).min(k) } else { 0 };
                let q_z = &q_out[q_lo..k];
                let mut lp: Vec<QubitId> = Vec::with_capacity(work_pool.len() + ext_z.len() + q_z.len());
                lp.extend_from_slice(work_pool);
                lp.extend_from_slice(ext_z);
                lp.extend_from_slice(q_z);
                if k == ql - 1 {
                    add_uncontrolled_tail(b, true, t, d, tl, c0, h, &lp, dirty);
                } else {
                    lp.push(h);
                    let andc = &lp[..lp.len().min(dl)];
                    let sig = q_out[k + 1];
                    b.cx(sig, c0);
                    add_signed_tail(b, sig, c0, t, d, tl, h, &[], dirty, andc);
                    b.cx(sig, c0);
                }
                b.x(sgn_k);
                b.cx(sgn_k, q_out[k]);
                b.x(sgn_k);
                if k > 0 {
                    b.x(q_out[k]);
                    b.cx(q_out[k], sgn_k);
                    b.x(q_out[k]);
                }
            }
            let mut cadd_p: Vec<QubitId> = Vec::with_capacity(work_pool.len() + el_real.saturating_sub(dl + 1));
            cadd_p.extend_from_slice(work_pool);
            if dl + 1 < el_real {
                cadd_p.extend_from_slice(&ext[dl + 1..el_real]);
            }
            b.x(q_out[0]);
            cadd_fast(b, q_out[0], &ext[..dl + 1], d, 1, c0, h, &cadd_p, dirty);
            b.x(q_out[0]);
        }
        Some(g) if q_zero_when_inactive => {
            if ql == 1 && al == dl {
                let mut full_p: Vec<QubitId> = Vec::with_capacity(pad_slice.len() + work_pool.len());
                full_p.extend_from_slice(pad_slice);
                full_p.extend_from_slice(work_pool);
                ge_probe_pool(b, a, d, q_out[0], Some(g), c0, &full_p, dirty);
                csub_fast(b, q_out[0], a, d, al, c0, h, &full_p, dirty);
                return;
            }
            let _ = zero_hi_when_inactive;
            let floor_hi = al.max(dl);
            let mut prev_sgn: Option<usize> = None;
            for k in (0..ql).rev() {
                let sgn_idx = floor_hi.max(k + dl);
                let w = match prev_sgn {
                    None => sgn_idx + 1,
                    Some(ps) => ps + 1,
                };
                let t = &ext[k..k + dl];
                let tl = &ext[k + dl..w];
                let nt = tl.len();
                // ext[w..el] and q_out[0..k] are both unconditionally |0> on g==0 and g==1 -> lend into andc!
                let mut lp: Vec<QubitId> = Vec::with_capacity(work_pool.len() + (el - w) + k);
                lp.extend_from_slice(work_pool);
                lp.extend_from_slice(&ext[w..el]);
                lp.extend_from_slice(&q_out[..k]);
                if k == ql - 1 {
                    add_uncontrolled_tail(b, true, t, d, tl, c0, h, &lp, dirty);
                } else {
                    let n_c = if nt == 0 { dl - 1 } else { dl };
                    let used_anc = opt_anc_split(n_c, nt, lp.len(), 0);
                    let anc = &lp[..used_anc];
                    let mut andc: Vec<QubitId> = lp[used_anc..].to_vec();
                    if nt <= 2 { andc.push(h); }
                    andc.truncate(n_c);
                    let sig = q_out[k + 1];
                    b.cx(sig, c0);
                    add_signed_tail(b, sig, c0, t, d, tl, h, anc, dirty, &andc);
                    b.cx(sig, c0);
                }
                if let Some(ps) = prev_sgn {
                    if ps > sgn_idx {
                        debug_assert_eq!(ps, sgn_idx + 1);
                        b.cx(ext[sgn_idx], ext[ps]);
                    }
                }
                let sgn_k = ext[sgn_idx];
                b.x(sgn_k);
                b.ccx(g, sgn_k, q_out[k]);
                b.x(sgn_k);
                prev_sgn = Some(sgn_idx);
            }
            let r_w = floor_hi + 1;
            let mut rp: Vec<QubitId> = Vec::with_capacity(work_pool.len() + (el - r_w));
            rp.extend_from_slice(work_pool);
            rp.extend_from_slice(&ext[r_w..el]);
            b.x(q_out[0]);
            cadd_fast(b, q_out[0], &ext[..r_w], d, r_w - dl, c0, h, &rp, dirty);
            b.x(q_out[0]);
        }
        Some(g) => {
            let ex1 = extra_one.expect("gated div_rem_nr_core requires extra_one");
            if ql == 1 {
                let mut full_p: Vec<QubitId> = Vec::with_capacity(pad_slice.len() + work_pool.len() + 1);
                full_p.extend_from_slice(pad_slice);
                full_p.extend_from_slice(work_pool);
                full_p.push(ex1);
                let sub_p = &full_p[..full_p.len() - 1];
                ge_probe_pool(b, a, d, q_out[0], Some(g), c0, &full_p, dirty);
                b.and_c(g, q_out[0], ex1);
                csub_fast(b, ex1, a, d, al, c0, h, sub_p, dirty);
                b.and_u(g, q_out[0], ex1);
                return;
            }
            let mut full_wp: Vec<QubitId> = Vec::with_capacity(work_pool.len() + 1);
            full_wp.extend_from_slice(work_pool);
            full_wp.push(ex1);
            let use_dg = ql >= 2
                && full_wp.len() >= dl
                && {
                    let wp_d = full_wp.len() - dl;
                    let wp_e = full_wp.len();
                    let mut c_dg = dl;
                    let mut c_else = 0usize;
                    for k in 0..ql {
                        let ext_z = el.saturating_sub((k + dl + 1).max(al));
                        let p_d = wp_d + ext_z;
                        let p_e = wp_e + ext_z;
                        c_dg += 2 * dl - p_d.min(dl);
                        c_else += 3 * dl - p_e.min(dl) + 1;
                    }
                    c_dg < c_else
                };
            if use_dg {
                let d_g = &full_wp[..dl];
                let wp = &full_wp[dl..];
                let el_real = al + pad_slice.len();
                for i in 0..dl {
                    b.and_c(g, d[i], d_g[i]);
                }
                for k in (0..ql).rev() {
                    let t = &ext[k..k + dl];
                    let tl = &ext[k + dl..k + dl + 1];
                    let sgn_k = ext[k + dl];
                    let hi_z = (k + dl + 1).max(al).min(el_real);
                    let mut lp: Vec<QubitId> = Vec::with_capacity(wp.len() + (el_real - hi_z));
                    lp.extend_from_slice(wp);
                    lp.extend_from_slice(&ext[hi_z..el_real]);
                    if k == ql - 1 {
                        add_uncontrolled_tail(b, true, t, d_g, tl, c0, h, &lp, dirty);
                    } else {
                        lp.push(h);
                        let andc = &lp[..lp.len().min(dl)];
                        let sig = q_out[k + 1];
                        b.cx(sig, c0);
                        add_signed_tail(b, sig, c0, t, d_g, tl, h, &[], dirty, andc);
                        b.cx(sig, c0);
                    }
                    b.x(sgn_k);
                    b.ccx(g, sgn_k, q_out[k]);
                    b.x(sgn_k);
                    if k > 0 {
                        b.x(q_out[k]);
                        b.ccx(g, q_out[k], sgn_k);
                        b.x(q_out[k]);
                    }
                }
                // Uncompute d_g BEFORE restore so restore gets full work_pool + ext_z andc lanes!
                for i in (0..dl).rev() {
                    b.and_u(g, d[i], d_g[i]);
                }
                let hi_r = (dl + 1).max(al).min(el_real);
                let mut rp: Vec<QubitId> = Vec::with_capacity(work_pool.len() + (el_real - hi_r));
                rp.extend_from_slice(work_pool);
                rp.extend_from_slice(&ext[hi_r..el_real]);
                b.x(q_out[0]);
                b.and_c(g, q_out[0], ex1);
                cadd_fast(b, ex1, &ext[..dl + 1], d, 1, c0, h, &rp, dirty);
                b.and_u(g, q_out[0], ex1);
                b.x(q_out[0]);
            } else {
                let el_real = al + pad_slice.len();
                for k in (0..ql).rev() {
                    let ext_sl = &ext[k..k + dl + 1];
                    let sgn_k = ext[k + dl];
                    let hi_z = (k + dl + 1).max(al).min(el_real);
                    let mut lp: Vec<QubitId> = Vec::with_capacity(full_wp.len() + (el_real - hi_z));
                    lp.extend_from_slice(&full_wp);
                    lp.extend_from_slice(&ext[hi_z..el_real]);
                    if k == ql - 1 {
                        csub_fast(b, g, ext_sl, d, 1, c0, h, &lp, dirty);
                    } else {
                        let sig = q_out[k + 1];
                        for &q in ext_sl { b.cx(sig, q); }
                        cadd_fast(b, g, ext_sl, d, 1, c0, h, &lp, dirty);
                        for &q in ext_sl { b.cx(sig, q); }
                    }
                    b.x(sgn_k);
                    b.ccx(g, sgn_k, q_out[k]);
                    b.x(sgn_k);
                    if k > 0 {
                        b.x(q_out[k]);
                        b.ccx(g, q_out[k], sgn_k);
                        b.x(q_out[k]);
                    }
                }
                let hi_r = (dl + 1).max(al).min(el_real);
                let mut rp: Vec<QubitId> = Vec::with_capacity(work_pool.len() + (el_real - hi_r));
                rp.extend_from_slice(work_pool);
                rp.extend_from_slice(&ext[hi_r..el_real]);
                b.x(q_out[0]);
                b.and_c(g, q_out[0], ex1);
                cadd_fast(b, ex1, &ext[..dl + 1], d, 1, c0, h, &rp, dirty);
                b.and_u(g, q_out[0], ex1);
                b.x(q_out[0]);
            }
        }
    }
}

#[inline]
fn nr_pad_n_zq(al: usize, dl: usize, ql: usize, gate: Option<QubitId>, zero_hi: bool) -> usize {
    if ql == 0 || dl == 0 { return 0; }
    if gate.is_none() {
        return (dl + ql).saturating_sub(al);
    }
    if ql == 1 && al == dl {
        return 0;
    }
    let _ = zero_hi;
    let floor_hi = al.max(dl);
    let el_min = al.max(floor_hi.max(dl + ql - 1) + 1);
    el_min - al
}

/// Minimum real pad+control qubits required by zero-pad `div_rem_nr` (`0` if ungated & `dl < al`, `1` if gated & `dl < al`).
pub fn div_rem_nr_min_pad(al: usize, dl: usize, ql: usize, gated: bool) -> usize {
    if ql == 0 || dl == 0 { return 0; }
    let need_real = if dl <= al {
        (dl + 1).saturating_sub(al)
    } else {
        (dl + ql).saturating_sub(al)
    };
    need_real + if gated { 1 } else { 0 }
}

/// Exact Non-Restoring Signed-Binary Division (machine-verified via `nrDivRem_exact`):
///   `(a, d, 0) -> (a % d, d, a // d)` assuming `0 <= a < d * 2^{q_out.len()}` and `d > 0`.
/// Automatically selects Zero-Pad Case 1 (`gate == None`), Generalized 1-CNOT Zero-Tail Case 2
/// (when `pad_n_full` fits in `avail`), or Zero-Pad Case 3 (`1` Q when `dl < al`, zero extra alloc!).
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
    div_rem_nr_with_pad_ex(b, a, d, q_out, gate, false, c0, h, pool, dirty, ext_pad);
}

/// Variant of `div_rem_nr_with_pad` retaining the `zero_hi_when_inactive` signature;
/// internally `floor_hi = al.max(dl)` unconditionally so rare `g == 1 && a >= d * 2^{ql}`
/// overflow states never leave `ext[prev_sgn]` dirty when lent into `andc`.
pub fn div_rem_nr_with_pad_ex(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    zero_hi_when_inactive: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
    ext_pad: &[QubitId],
) {
    let al = a.len();
    let dl = d.len();
    let ql = q_out.len();
    if ql == 0 || dl == 0 { return; }

    let mut avail: Vec<QubitId> = Vec::with_capacity(ext_pad.len() + pool.len());
    avail.extend_from_slice(ext_pad);
    avail.extend_from_slice(pool);

    let need_real = if dl <= al { (dl + 1).saturating_sub(al) } else { (dl + ql).saturating_sub(al) };
    match gate {
        None => {
            let alloc_extra = if avail.len() < need_real { b.alloc_n(need_real - avail.len()) } else { vec![] };
            avail.extend_from_slice(&alloc_extra);
            let pad_slice = &avail[..need_real];
            let work_pool = &avail[need_real..];
            div_rem_nr_core(b, a, d, q_out, None, true, false, c0, h, work_pool, dirty, pad_slice, None);
            b.free_n(&alloc_extra);
        }
        Some(g) => {
            let pad_n_full = nr_pad_n_zq(al, dl, ql, Some(g), zero_hi_when_inactive);
            if avail.len() >= pad_n_full {
                let pad_slice = &avail[..pad_n_full];
                let work_pool = &avail[pad_n_full..];
                div_rem_nr_core(b, a, d, q_out, Some(g), true, zero_hi_when_inactive, c0, h, work_pool, dirty, pad_slice, None);
            } else {
                let need_total = need_real + 1;
                let alloc_extra = if avail.len() < need_total { b.alloc_n(need_total - avail.len()) } else { vec![] };
                avail.extend_from_slice(&alloc_extra);
                let pad_slice = &avail[..need_real];
                let extra_one = Some(avail[need_real]);
                let work_pool = &avail[need_total..];
                div_rem_nr_core(b, a, d, q_out, Some(g), false, false, c0, h, work_pool, dirty, pad_slice, extra_one);
                b.free_n(&alloc_extra);
            }
        }
    }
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
    div_rem_nr_with_pad_ex(b, a, d, q_out, gate, false, c0, h, pool, dirty, &[]);
}

/// `div_rem_nr` when caller guarantees `a[d.len()..a.len()] == 0` whenever `gate == Some(0)`.
pub fn div_rem_nr_zero_hi(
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
    div_rem_nr_with_pad_ex(b, a, d, q_out, gate, true, c0, h, pool, dirty, &[]);
}

/// Exact inverse of `div_rem_nr`: `(r, d, q) -> (r + q * d, d, 0)` (assuming `0 <= r < d`, `r + q*d < 2^{r.len()}`).
/// Uses Zero-Pad Case 3 (`need_real = (dl+1).saturating_sub(al)` -> `0` pad qubits when `dl < al`, safe even when `q_in != 0` on `g == 0`!).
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
    let al = r.len();
    let dl = d.len();
    let ql = q_in.len();
    if ql == 0 || dl == 0 { return; }

    let need_real = if dl <= al { (dl + 1).saturating_sub(al) } else { (dl + ql).saturating_sub(al) };
    let need_total = if gate.is_some() { need_real + 1 } else { need_real };
    let mut avail: Vec<QubitId> = Vec::with_capacity(ext_pad.len() + pool.len());
    avail.extend_from_slice(ext_pad);
    avail.extend_from_slice(pool);
    let alloc_extra = if avail.len() < need_total {
        b.alloc_n(need_total - avail.len())
    } else {
        vec![]
    };
    avail.extend_from_slice(&alloc_extra);
    let pad_slice = &avail[..need_real];
    let extra_one = if gate.is_some() { Some(avail[need_real]) } else { None };
    let work_pool = &avail[need_total..];

    b.begin();
    div_rem_nr_core(b, r, d, q_in, gate, false, false, c0, h, work_pool, dirty, pad_slice, extra_one);
    let rec = b.end();
    b.play(&rec, true);

    b.free_n(&alloc_extra);
}

/// Fast 1.0-T/bit inverse of `div_rem_nr_with_pad` when caller guarantees `q_in == 0` whenever `gate == Some(0)`!
/// Automatically falls back to Zero-Pad Case 3 (`1` Q when `dl < al`, zero extra alloc) when `avail.len() < pad_n_full`!
pub fn div_rem_nr_inv_zero_q_with_pad(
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
    div_rem_nr_inv_zero_q_with_pad_ex(b, r, d, q_in, gate, false, c0, h, pool, dirty, ext_pad);
}

/// Variant of `div_rem_nr_inv_zero_q_with_pad` where caller also guarantees `r[d.len()..r.len()] == 0`
/// whenever `gate == Some(0)`.
pub fn div_rem_nr_inv_zero_q_with_pad_ex(
    b: &mut B,
    r: &[QubitId],
    d: &[QubitId],
    q_in: &[QubitId],
    gate: Option<QubitId>,
    zero_hi_when_inactive: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
    ext_pad: &[QubitId],
) {
    let al = r.len();
    let dl = d.len();
    let ql = q_in.len();
    if ql == 0 || dl == 0 { return; }

    let mut avail: Vec<QubitId> = Vec::with_capacity(ext_pad.len() + pool.len());
    avail.extend_from_slice(ext_pad);
    avail.extend_from_slice(pool);
    let need_real = if dl <= al { (dl + 1).saturating_sub(al) } else { (dl + ql).saturating_sub(al) };
    let need_min = need_real + if gate.is_some() { 1 } else { 0 };
    let alloc_extra = if avail.len() < need_min { b.alloc_n(need_min - avail.len()) } else { vec![] };
    avail.extend_from_slice(&alloc_extra);

    b.begin();
    div_rem_nr_with_pad_ex(b, r, d, q_in, gate, zero_hi_when_inactive, c0, h, &avail, dirty, &[]);
    let rec = b.end();
    b.play(&rec, true);

    b.free_n(&alloc_extra);
}

/// Fast 1.0-T/bit inverse of `div_rem_nr` when caller guarantees `q_in == 0` whenever `gate == Some(0)`!
pub fn div_rem_nr_inv_zero_q(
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
    div_rem_nr_inv_zero_q_with_pad(b, r, d, q_in, gate, c0, h, pool, dirty, &[]);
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

/// Gated unsigned truncated top-slice multiply-accumulate (`out += gate * (a * b_reg >> s_shift)`).
/// Uses a single `g_and` qubit (`|0> -> |0>`); zero wrap-around / exact no-op when `gate == 0`.
pub fn top_prod_acc_gated(
    b: &mut B,
    out: &[QubitId],
    gate: QubitId,
    a: &[QubitId],
    b_reg: &[QubitId],
    s_shift: usize,
    sub: bool,
    g_and: QubitId,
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
        b.and_c(gate, bk, g_and);
        if sub {
            csub_fast(b, g_and, &out[out_lo..], &a[ia_lo..ia_lo + nm], ol, c0, h, pool, dirty);
        } else {
            cadd_fast(b, g_and, &out[out_lo..], &a[ia_lo..ia_lo + nm], ol, c0, h, pool, dirty);
        }
        b.and_u(gate, bk, g_and);
    }
}

/// Signed-binary truncated schoolbook top-slice multiply-accumulate (Theorem 3, ~1.8x fewer T than `top_prod_acc`!):
/// Uses `2*a*b = sum_{k=0}^{m-1} (2*b_k - 1)*2^k*a + (2^m - 1)*a` divided by `2^{s_shift + 1}` with 1.0-T/bit `add_signed_tail`.
/// Zero-mean rounding error (no `bias` needed!).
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
    let ol = out.len();
    let s1 = s_shift + 1;
    let m = b_reg.len();
    for (k, &bk) in b_reg.iter().enumerate() {
        if k + a.len() <= s1 { continue; }
        let ia_lo = s1.saturating_sub(k);
        let out_lo = (k + ia_lo).saturating_sub(s1);
        if out_lo >= ol || ia_lo >= a.len() { continue; }
        let nm = (a.len() - ia_lo).min(ol - out_lo);
        let tl = &out[out_lo + nm..ol];
        let nt = tl.len();
        let n_c = if nt == 0 { nm - 1 } else { nm };
        let used_anc = opt_anc_split(n_c, nt, pool.len(), 0);
        let anc = &pool[..used_anc];
        let mut andc: Vec<QubitId> = pool[used_anc..].to_vec();
        if nt == 0 { andc.push(h); }
        andc.truncate(n_c);
        if !sub { b.x(bk); } // sig = !bk for +, bk for -
        b.cx(bk, c0);
        add_signed_tail(b, bk, c0, &out[out_lo..out_lo + nm], &a[ia_lo..ia_lo + nm], tl, h, anc, dirty, &andc);
        b.cx(bk, c0);
        if !sub { b.x(bk); }
    }
    // Correction term: + (2^m - 1) * a / 2^{s1} (or - if sub) via uncontrolled 1.0-T/bit adder (0 extra wire!)
    if m + a.len() > s1 {
        let ia_lo = s1.saturating_sub(m);
        let out_lo = (m + ia_lo).saturating_sub(s1);
        if out_lo < ol && ia_lo < a.len() {
            let nm = (a.len() - ia_lo).min(ol - out_lo);
            add_uncontrolled_tail(b, sub, &out[out_lo..out_lo + nm], &a[ia_lo..ia_lo + nm], &out[out_lo + nm..ol], c0, h, pool, dirty);
        }
    }
    if a.len() > s1 {
        let nm = (a.len() - s1).min(ol);
        add_uncontrolled_tail(b, !sub, &out[..nm], &a[s1..s1 + nm], &out[nm..ol], c0, h, pool, dirty);
    }
}

/// Zero-initialized signed-binary top-slice multiply-accumulate (`out` MUST be `|0>` on entry!):
/// 100% BIT-EXACT equivalent to `top_prod_acc_signed` (credit: Lane B `d4e1e07`), using a 0-Toffoli
/// compile-time `+2^{nm}` running bias so every triangle row stays strictly in `[1, 2^{nm+2} - 1]`:
///   - Cuts tail carry width `nt` from `ol - nm` down to `<= 2` (1 Toffoli vs `ol - nm` Toffolis!)
///   - Lends guaranteed-`|0>` upper bits `out[new_w..ol]` as FREE clean `andc` carry lanes!
///   - Removes total `bias_acc` ONCE at the end via 1.0-T/bit `add_const_1_pool` (~50-68% fewer Toffolis, 0 extra Q!).
pub fn top_prod_acc_signed_zero_out(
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
    if ol <= 3 || ol > 120 {
        top_prod_acc_signed(b, out, a, b_reg, s_shift, sub, c0, h, pool, dirty);
        return;
    }
    let s1 = s_shift + 1;
    let m = b_reg.len();
    let mut max_val: u128 = 0;
    let mut bias_acc: u128 = 0;
    let mut bounded = true;

    for (k, &bk) in b_reg.iter().enumerate() {
        if k + a.len() <= s1 { continue; }
        let ia_lo = s1.saturating_sub(k);
        let out_lo = (k + ia_lo).saturating_sub(s1);
        if out_lo >= ol || ia_lo >= a.len() { continue; }
        let nm = (a.len() - ia_lo).min(ol - out_lo);

        let old_w = if max_val == 0 { 0 } else { 128 - max_val.leading_zeros() as usize };
        let can_bias = if bounded && out_lo == 0 && nm + 2 <= ol && old_w <= nm + 1 {
            let add_bias = 1u128 << nm;
            let new_max = max_val + (2u128 << nm) - 1;
            let new_w = 128 - new_max.leading_zeros() as usize;
            if new_w < ol {
                Some((add_bias, new_max, new_w))
            } else {
                None
            }
        } else {
            None
        };

        if let Some((add_bias, new_max, new_w)) = can_bias {
            // 0-Toffoli exact add of +2^{nm}: out[nm + 1] is guaranteed |0> since max_val < 2^{nm + 1}!
            if old_w > nm {
                b.cx(out[nm], out[nm + 1]);
            }
            b.x(out[nm]);

            let tl = &out[nm..new_w];
            let nt = tl.len();
            let n_c = if nt == 0 { nm - 1 } else { nm };
            let mut local_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + (ol - new_w));
            local_pool.extend_from_slice(pool);
            local_pool.extend_from_slice(&out[new_w..ol]);
            let used_anc = opt_anc_split(n_c, nt, local_pool.len(), 0);
            let anc = &local_pool[..used_anc];
            let mut andc: Vec<QubitId> = local_pool[used_anc..].to_vec();
            if nt <= 2 { andc.push(h); }
            andc.truncate(n_c);

            if !sub { b.x(bk); }
            b.cx(bk, c0);
            add_signed_tail(b, bk, c0, &out[0..nm], &a[ia_lo..ia_lo + nm], tl, h, anc, dirty, &andc);
            b.cx(bk, c0);
            if !sub { b.x(bk); }

            max_val = new_max;
            bias_acc += add_bias;
        } else {
            bounded = false;
            let tl = &out[out_lo + nm..ol];
            let nt = tl.len();
            let n_c = if nt == 0 { nm - 1 } else { nm };
            let used_anc = opt_anc_split(n_c, nt, pool.len(), 0);
            let anc = &pool[..used_anc];
            let mut andc: Vec<QubitId> = pool[used_anc..].to_vec();
            if nt <= 2 { andc.push(h); }
            andc.truncate(n_c);
            if !sub { b.x(bk); }
            b.cx(bk, c0);
            add_signed_tail(b, bk, c0, &out[out_lo..out_lo + nm], &a[ia_lo..ia_lo + nm], tl, h, anc, dirty, &andc);
            b.cx(bk, c0);
            if !sub { b.x(bk); }
        }
    }

    // Standard correction terms: + (2^m - 1) * a / 2^{s1} (or - if sub)
    if m + a.len() > s1 {
        let ia_lo = s1.saturating_sub(m);
        let out_lo = (m + ia_lo).saturating_sub(s1);
        if out_lo < ol && ia_lo < a.len() {
            let nm = (a.len() - ia_lo).min(ol - out_lo);
            add_uncontrolled_tail(b, sub, &out[out_lo..out_lo + nm], &a[ia_lo..ia_lo + nm], &out[out_lo + nm..ol], c0, h, pool, dirty);
        }
    }
    if a.len() > s1 {
        let nm = (a.len() - s1).min(ol);
        add_uncontrolled_tail(b, !sub, &out[..nm], &a[s1..s1 + nm], &out[nm..ol], c0, h, pool, dirty);
    }

    // Subtract total compile-time bias_acc ONCE (contiguous run 2^{hi+1} - 2^{lo} => +2^{lo} - 2^{hi+1}!)
    if bias_acc != 0 {
        let lo = bias_acc.trailing_zeros() as usize;
        let shifted = bias_acc >> lo;
        if (shifted & (shifted + 1)) == 0 {
            let hi_p1 = lo + (128 - shifted.leading_zeros() as usize);
            add_const_1_pool(b, &out[lo..], None, false, pool, dirty);
            if hi_p1 < ol {
                add_const_1_pool(b, &out[hi_p1..], None, true, pool, dirty);
            }
        } else {
            for bit in 0..ol {
                if ((bias_acc >> bit) & 1) == 1 {
                    add_const_1_pool(b, &out[bit..], None, true, pool, dirty);
                }
            }
        }
    }
}

/// Uncontrolled exact addition/subtraction `(t, tl) += s` (`!sub`) or `-= s` (`sub`) mod `2^{t.len()+tl.len()}`:
/// 1.0 Toffoli/bit on `andc` lanes, skips dead MSB carry when `tl.is_empty()`, requires ZERO `one` wire!
pub fn add_uncontrolled_tail(
    b: &mut B,
    sub: bool,
    t: &[QubitId],
    s: &[QubitId],
    tl: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    use super::arith::{down_m, up_m, Dm};
    use super::frogdrop::{inc_mixed, inc_mixed_x};
    let n = t.len();
    assert!(n >= 1 && s.len() == n);
    let nt = tl.len();
    let n_c = if nt == 0 { n - 1 } else { n };
    let used_anc = opt_anc_split(n_c, nt, pool.len(), 0);
    let anc = &pool[..used_anc];
    let mut andc: Vec<QubitId> = pool[used_anc..].to_vec();
    if nt <= 2 { andc.push(h); }
    andc.truncate(n_c);
    let k = andc.len().min(n_c);
    let l0 = n_c - k;

    if sub {
        for &q in s { b.x(q); }
        b.x(c0);
    }

    let up = up_m(b, &t[..l0], &s[..l0], c0, false);
    let dn = down_m(b, &t[..l0], &s[..l0], c0, Dm::Sum, false);
    let cw = |i: usize| -> QubitId {
        if i == l0 {
            if l0 == 0 { c0 } else { s[l0 - 1] }
        } else {
            andc[i - 1 - l0]
        }
    };

    if l0 > 0 { b.play(&up, false); }
    for i in l0..n_c {
        let c = cw(i);
        b.cx(c, t[i]);
        b.cx(c, s[i]);
        b.and_c(t[i], s[i], andc[i - l0]);
        b.cx(c, andc[i - l0]);
    }

    if nt == 0 {
        let c_top = cw(n_c);
        b.cx(c_top, t[n - 1]);
        b.cx(s[n - 1], t[n - 1]);
    } else if nt == 1 {
        let cout = cw(n);
        b.cx(cout, tl[0]);
        if sub { b.x(tl[0]); }
    } else if nt == 2 {
        let cout = cw(n);
        if sub {
            b.x(tl[0]);
            b.x(tl[1]);
            b.x(cout);
            b.ccx(cout, tl[0], tl[1]);
            b.cx(cout, tl[0]);
            b.x(cout);
            b.x(tl[0]);
            b.x(tl[1]);
        } else {
            b.ccx(cout, tl[0], tl[1]);
            b.cx(cout, tl[0]);
        }
    } else {
        let cout = cw(n);
        let mut inc_dirty_buf: Vec<QubitId>;
        let inc_dirty: &[QubitId] = if dirty.len() >= nt.saturating_sub(used_anc) + 1 {
            dirty
        } else {
            let rem_p = if used_anc + k < pool.len() { &pool[used_anc + k..] } else { &[] };
            inc_dirty_buf = Vec::with_capacity(dirty.len() + n + rem_p.len());
            inc_dirty_buf.extend_from_slice(dirty);
            inc_dirty_buf.extend_from_slice(t);
            inc_dirty_buf.extend_from_slice(rem_p);
            &inc_dirty_buf
        };
        if sub { for &q in tl { b.x(q); } }
        b.cx(cout, h);
        if sub { b.x(h); }
        if super::devsw_d2::on(4) {
            inc_mixed_x(b, h, tl, anc, inc_dirty, &[]);
        } else {
            inc_mixed(b, h, tl, anc, inc_dirty);
        }
        if sub { b.x(h); }
        b.cx(cout, h);
        if sub { for &q in tl { b.x(q); } }
    }

    for i in (l0..n_c).rev() {
        let c = cw(i);
        b.cx(c, andc[i - l0]);
        b.and_u(t[i], s[i], andc[i - l0]);
        b.cx(c, t[i]);
        b.cx(s[i], t[i]);
        b.cx(c, s[i]);
    }
    if l0 > 0 { b.play(&dn, false); }

    if sub {
        b.x(c0);
        for &q in s { b.x(q); }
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
    use super::arith::{down_m, up_m, Dm};
    use super::frogdrop::{inc_mixed, inc_mixed_x};
    let n = t.len();
    assert!(n >= 1 && s.len() == n);
    let n_c = if tl.is_empty() { n - 1 } else { n };
    let k = andc.len().min(n_c);
    let l0 = n_c - k;

    for &q in s {
        b.cx(sig, q);
    }

    let up = up_m(b, &t[..l0], &s[..l0], c_in, false);
    let dn = down_m(b, &t[..l0], &s[..l0], c_in, Dm::Sum, false);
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
    for i in l0..n_c {
        let c = cw(i);
        b.cx(c, t[i]);
        b.cx(c, s[i]);
        b.and_c(t[i], s[i], andc[i - l0]);
        b.cx(c, andc[i - l0]);
    }

    if tl.is_empty() {
        let c_top = cw(n_c);
        b.cx(c_top, t[n - 1]);
        b.cx(s[n - 1], t[n - 1]);
    } else if tl.len() == 1 {
        let cout = cw(n);
        b.cx(cout, tl[0]);
        b.cx(sig, tl[0]);
    } else if tl.len() == 2 {
        let cout = cw(n);
        b.cx(sig, tl[0]);
        b.cx(sig, tl[1]);
        b.cx(sig, cout);
        b.ccx(cout, tl[0], tl[1]);
        b.cx(cout, tl[0]);
        b.cx(sig, cout);
        b.cx(sig, tl[0]);
        b.cx(sig, tl[1]);
    } else {
        let cout = cw(n);
        for &q in tl {
            b.cx(sig, q);
        }
        b.cx(cout, h);
        b.cx(sig, h);
        if super::devsw_d2::on(4) {
            inc_mixed_x(b, h, tl, anc, dirty, &[]);
        } else {
            inc_mixed(b, h, tl, anc, dirty);
        }
        b.cx(sig, h);
        b.cx(cout, h);
        for &q in tl {
            b.cx(sig, q);
        }
    }

    for i in (l0..n_c).rev() {
        let c = cw(i);
        b.cx(c, andc[i - l0]);
        b.and_u(t[i], s[i], andc[i - l0]);
        b.cx(c, t[i]);
        b.cx(s[i], t[i]); // 0 Toffoli uncontrolled sum!
        b.cx(c, s[i]);
    }
    if l0 > 0 {
        b.play(&dn, false);
    }

    for &q in s {
        b.cx(sig, q);
    }
}

/// Fast UNGATED in-place signed-binary odd multiply `x <- x * a (mod 2^L)` (`a[0] = 1` implied):
/// Uses `add_signed_tail` (1.0 Toffoli/bit on `andc`, 2.0 on ripple — ~45-50% fewer Toffolis than controlled `mul_odd_fast`!).
pub fn mul_odd_signed(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    tail: usize,
    z_pad_len: usize,
    g_one: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let l = x.len();
    if l < 2 || a.len() <= 1 { return; }
    if a.len() == 2 {
        mul_odd_fast(b, x, a, tail, z_pad_len, c0, h, pool, dirty);
        return;
    }
    let m2 = a.len() - 2; // len of a'' = a[2..]
    for i in (0..l).rev() {
        if i + 1 < l {
            let lo = i + 1;
            let nm = m2.min(l - lo);
            let rem_tail = l - lo - nm;
            let nt = if rem_tail <= tail + z_pad_len { rem_tail } else { tail };
            let n_c = if nt == 0 { nm - 1 } else { nm };
            let used_anc = opt_anc_split(n_c, nt, pool.len(), 0);
            let anc = &pool[..used_anc];
            let mut andc: Vec<QubitId> = pool[used_anc..].to_vec();
            if nt <= 2 {
                andc.push(h);
            }
            andc.truncate(n_c);

            b.x(x[i]); // x[i] holds sig = !x_orig[i]
            b.cx(x[i], c0);
            b.cx(a[1], c0); // c0 holds c_in = sig ^ a[1]
            add_signed_tail(b, x[i], c0, &x[lo..lo + nm], &a[2..2 + nm], &x[lo + nm..lo + nm + nt], h, anc, dirty, &andc);
            b.cx(a[1], c0);
            b.cx(x[i], c0);
            b.x(x[i]);
        }
        b.cx(a[1], x[i]);
    }
    // Subtract a' = a[1..] ONCE (exact mod 2^L) via uncontrolled 1.0-T/bit adder!
    let _ = g_one;
    let nm1 = (a.len() - 1).min(l);
    let nt1 = l - nm1;
    let need_dirty = (l + 2).saturating_sub(dirty.len());
    let keep_p = pool.len().saturating_sub(need_dirty).min(nt1.saturating_sub(1) + nm1);
    let mut sub_dirty: Vec<QubitId> = dirty.to_vec();
    if sub_dirty.len() < l + 2 && keep_p < pool.len() {
        sub_dirty.extend_from_slice(&pool[keep_p..]);
    }
    add_uncontrolled_tail(b, true, &x[..nm1], &a[1..1 + nm1], &x[nm1..l], c0, h, &pool[..keep_p], &sub_dirty);
}

/// Exact inverse of `mul_odd_signed`: `x <- x / a (mod 2^L)`.
pub fn div_odd_signed(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    tail: usize,
    z_pad_len: usize,
    g_one: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    mul_odd_signed(b, x, a, tail, z_pad_len, g_one, c0, h, pool, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Exact 1.0-T/bit controlled alternating-ones constant adder:
/// `x <- x + ctrl * P_l (mod 2^l)` where `P_l = sum_{0 <= 2j < l} 2^{2j} = 0x5555...55 mod 2^l`.
/// Processes even-aligned chunks high-to-low using clean `and_c`/`and_u` carries from `pool`.
fn cadd_alt_ones(
    b: &mut B,
    ctrl: QubitId,
    x: &[QubitId],
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    use super::frogdrop::{inc_mixed, inc_mixed_x};
    let l = x.len();
    if l == 0 { return; }
    assert!(pool.len() >= 2, "cadd_alt_ones requires pool.len() >= 2");

    let mut chunks: Vec<(usize, usize)> = Vec::new();
    let mut pos = 0usize;
    while pos < l {
        let rem = l - pos;
        if rem <= pool.len() + 1 {
            chunks.push((pos, rem));
            break;
        }
        let max_w = pool.len() & !1;
        let want_anc = (rem / 4).clamp(4, 28).min(pool.len().saturating_sub(2));
        let w = ((pool.len() - want_anc) & !1).max(2).min(max_w);
        chunks.push((pos, w));
        pos += w;
    }

    for &(s, w) in chunks.iter().rev() {
        debug_assert_eq!(s % 2, 0);
        let has_hi = s + w < l;
        if !has_hi && w == 1 {
            b.cx(ctrl, x[s]);
            continue;
        }
        let n_c = if has_hi { w } else { w - 1 };
        let nt = l - (s + w);
        let used_anc = if has_hi {
            nt.saturating_sub(2).min(pool.len() - n_c)
        } else {
            0
        };
        let anc = &pool[..used_anc];
        let carry = &pool[used_anc..used_anc + n_c];

        for i in 0..n_c {
            if i == 0 {
                b.and_c(x[s], ctrl, carry[0]);
            } else if (i & 1) == 1 {
                b.and_c(x[s + i], carry[i - 1], carry[i]);
            } else {
                b.cx(ctrl, x[s + i]);
                b.cx(ctrl, carry[i - 1]);
                b.and_c(x[s + i], carry[i - 1], carry[i]);
                b.cx(ctrl, carry[i]);
                b.cx(ctrl, carry[i - 1]);
            }
        }

        if !has_hi {
            b.cx(carry[w - 2], x[s + w - 1]);
            if ((w - 1) & 1) == 0 {
                b.cx(ctrl, x[s + w - 1]);
            }
        } else {
            let mut inc_dirty: Vec<QubitId> = Vec::with_capacity(dirty.len() + s + (pool.len() - used_anc - n_c));
            inc_dirty.extend_from_slice(dirty);
            inc_dirty.extend_from_slice(&x[..s]);
            if used_anc + n_c < pool.len() {
                inc_dirty.extend_from_slice(&pool[used_anc + n_c..]);
            }
            b.cx(carry[w - 1], h);
            if super::devsw_d2::on(4) {
                inc_mixed_x(b, h, &x[s + w..l], anc, &inc_dirty, &[]);
            } else {
                inc_mixed(b, h, &x[s + w..l], anc, &inc_dirty);
            }
            b.cx(carry[w - 1], h);
        }

        for i in (0..n_c).rev() {
            if i == 0 {
                b.and_u(x[s], ctrl, carry[0]);
                b.cx(ctrl, x[s]);
            } else if (i & 1) == 1 {
                b.and_u(x[s + i], carry[i - 1], carry[i]);
                b.cx(carry[i - 1], x[s + i]);
            } else {
                b.cx(ctrl, carry[i - 1]);
                b.cx(ctrl, carry[i]);
                b.and_u(x[s + i], carry[i - 1], carry[i]);
                b.cx(ctrl, carry[i - 1]);
                b.cx(carry[i - 1], x[s + i]);
            }
        }
    }
}

/// Fast UNGATED radix-4 (2-bit signed-binary window) in-place odd multiply `x <- x * a (mod 2^L)` (`a[0] = 1` implied):
/// Halves the number of carry-tail `inc_mixed_x(tail)` calls vs `mul_odd_signed` (saving `tail - 7` T per 2 bits when `pool` fits!).
/// Requires `a.len() >= 3` and `pool.len() >= 2 * a.len() + 4`.
pub fn mul_odd_radix4(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    tail: usize,
    z_pad_len: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let l = x.len();
    let m = a.len();
    if l < 2 || m <= 1 { return; }
    assert!(m >= 3 && pool.len() >= 2 * m + 4, "mul_odd_radix4 precondition failed (m={m}, pool={})", pool.len());

    let h1_top = pool[0];
    let s_bit = pool[1];
    let delta = &pool[2..2 + m];
    let h_tmp = &pool[2 + m..2 + 2 * m];
    let work_pool = &pool[2 + 2 * m..];

    let mut h1_reg: Vec<QubitId> = Vec::with_capacity(m - 1);
    h1_reg.extend_from_slice(&a[2..m]);
    h1_reg.push(h1_top);

    // Precompute H_1 = floor((M_1 + 1)/2) in-place in h1_reg and Delta = H_3 ^ H_1 in delta (recorded & reversed after loop!)
    let mut pre_pool: Vec<QubitId> = Vec::with_capacity(m + work_pool.len());
    pre_pool.extend_from_slice(h_tmp);
    pre_pool.extend_from_slice(work_pool);

    b.begin();
    for i in 0..m - 1 { b.cx(a[1 + i], delta[i]); }
    add_const_1_pool(b, &h1_reg, Some(a[1]), false, &pre_pool, dirty);
    add_uncontrolled_tail(b, false, &delta[..m - 1], &h1_reg, &delta[m - 1..m], c0, h, &pre_pool, dirty);
    for i in 0..m - 1 { b.cx(h1_reg[i], delta[i]); }
    let prep_h = b.end();

    b.play(&prep_h, false);

    let k_pairs = l / 2;
    for j in (0..k_pairs).rev() {
        let lo = 2 * j + 1;
        let nm = m.min(l - lo);
        let rem_tail = l - lo - nm;
        let nt = if rem_tail <= tail + z_pad_len { rem_tail } else { tail };

        // s_bit <- d_1 (= x[2j+1]), x[2j+1] <- 0; x[2j] <- b_j = !(d_1 ^ d_0)
        b.swap(x[lo], s_bit);
        b.cx(s_bit, x[2 * j]);
        b.x(x[2 * j]);

        // h_tmp[0..nm] = H_1 ^ (b_j & Delta) = H(b_j)
        for i in 0..nm {
            b.and_c(x[2 * j], delta[i], h_tmp[i]);
        }
        for i in 0..nm.min(m - 1) {
            b.cx(h1_reg[i], h_tmp[i]);
        }

        // c0 <- !(d_1 & a[1]), s_bit <- sig = !d_1
        b.and_c(s_bit, a[1], c0);
        b.x(c0);
        b.x(s_bit);

        // Lend unused h_tmp[nm..m] (guaranteed |0> at top steps) into step_pool
        let mut step_pool: Vec<QubitId> = Vec::with_capacity(work_pool.len() + (m - nm));
        step_pool.extend_from_slice(work_pool);
        if nm < m {
            step_pool.extend_from_slice(&h_tmp[nm..m]);
        }
        let n_c = if nt == 0 { nm - 1 } else { nm };
        let used_anc = opt_anc_split(n_c, nt, step_pool.len(), 0);
        let anc = &step_pool[..used_anc];
        let mut andc: Vec<QubitId> = step_pool[used_anc..].to_vec();
        if nt <= 2 {
            andc.push(h);
        }
        andc.truncate(n_c);

        add_signed_tail(b, s_bit, c0, &x[lo..lo + nm], &h_tmp[..nm], &x[lo + nm..lo + nm + nt], h, anc, dirty, &andc);

        // Uncompute sig, c0, h_tmp, b_j (0 Toffolis!)
        b.x(s_bit);
        b.x(c0);
        b.and_u(s_bit, a[1], c0);
        for i in 0..nm.min(m - 1) {
            b.cx(h1_reg[i], h_tmp[i]);
        }
        for i in (0..nm).rev() {
            b.and_u(x[2 * j], delta[i], h_tmp[i]);
        }
        b.x(x[2 * j]);
        b.cx(s_bit, x[2 * j]);

        // Uncompute s_bit (= d_1) via x_after[lo] = d_1 ^ (d_0 & a[1]) ^ H_3[0] (1 Toffoli!)
        b.cx(x[lo], s_bit);
        b.ccx(a[1], x[2 * j], s_bit);
        b.cx(delta[0], s_bit);
        b.cx(h1_reg[0], s_bit);
    }

    b.play(&prep_h, true);

    // Add back global offset S = a[1] * P_l - M_1 (mod 2^l)
    let nm1 = (m - 1).min(l);
    let nt1 = l - nm1;
    let need_dirty = (l + 2).saturating_sub(dirty.len());
    let keep_p = pool.len().saturating_sub(need_dirty).min(nt1.saturating_sub(1) + nm1);
    let mut sub_dirty: Vec<QubitId> = dirty.to_vec();
    if sub_dirty.len() < l + 2 && keep_p < pool.len() {
        sub_dirty.extend_from_slice(&pool[keep_p..]);
    }
    add_uncontrolled_tail(b, true, &x[..nm1], &a[1..1 + nm1], &x[nm1..l], c0, h, &pool[..keep_p], &sub_dirty);
    cadd_alt_ones(b, a[1], x, h, pool, dirty);
}

/// Exact inverse of `mul_odd_radix4`: `x <- x / a (mod 2^L)`.
pub fn div_odd_radix4(
    b: &mut B,
    x: &[QubitId],
    a: &[QubitId],
    tail: usize,
    z_pad_len: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    mul_odd_radix4(b, x, a, tail, z_pad_len, c0, h, pool, dirty);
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
    z_pad_len: usize,
    g_and: QubitId,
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
        let rem_tail = l - lo - nm;
        let nt = if rem_tail <= tail + z_pad_len { rem_tail } else { tail };
        match gate {
            None => cadd_fast(b, x[i], &x[lo..], &a[1..1 + nm], nt, c0, h, pool, dirty),
            Some(act) => {
                b.and_c(x[i], act, g_and);
                cadd_fast(b, g_and, &x[lo..], &a[1..1 + nm], nt, c0, h, pool, dirty);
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
    z_pad_len: usize,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    b.begin();
    mul_odd_fast_g(b, x, a, gate, tail, z_pad_len, g_and, c0, h, pool, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Exact 1.0-T/bit signed-binary multiply-accumulate `out +=/-= mult * a (mod 2^{out.len()})`:
/// Uses `mult = sum_{k=1}^{m-1} (2*mult[k] - 1)*2^{k-1} + 2^{m-1} - (!mult[0])`
/// with `add_signed_tail` + `add_uncontrolled_tail` + `opt_anc_split` (~42-48% fewer Toffolis for `m >= 3`).
pub fn add_prod_signed(
    b: &mut B,
    out: &[QubitId],
    a: &[QubitId],
    mult: &[QubitId],
    sub: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ol = out.len();
    let al = a.len();
    let m = mult.len();
    if ol == 0 || al == 0 || m == 0 {
        return;
    }
    if m <= 2 || pool.len() < 3 {
        for (k, &mk) in mult.iter().enumerate() {
            if k < ol {
                let nm = al.min(ol - k);
                if sub {
                    csub_fast(b, mk, &out[k..], &a[..nm], ol, c0, h, pool, dirty);
                } else {
                    cadd_fast(b, mk, &out[k..], &a[..nm], ol, c0, h, pool, dirty);
                }
            }
        }
        return;
    }

    for k in 1..m {
        let sh = k - 1;
        if sh >= ol {
            break;
        }
        let nm = al.min(ol - sh);
        let tl = &out[sh + nm..ol];
        let nt = tl.len();
        let n_c = if nt == 0 { nm - 1 } else { nm };
        let used_anc = opt_anc_split(n_c, nt, pool.len(), 0);
        let anc = &pool[..used_anc];
        let mut andc: Vec<QubitId> = pool[used_anc..].to_vec();
        if nt <= 2 {
            andc.push(h);
        }
        andc.truncate(n_c);
        let mk = mult[k];
        if !sub {
            b.x(mk);
        }
        b.cx(mk, c0);
        add_signed_tail(b, mk, c0, &out[sh..sh + nm], &a[..nm], tl, h, anc, dirty, &andc);
        b.cx(mk, c0);
        if !sub {
            b.x(mk);
        }
    }

    let sh_hi = m - 1;
    if sh_hi < ol {
        let nm = al.min(ol - sh_hi);
        let tl = &out[sh_hi + nm..ol];
        add_uncontrolled_tail(b, sub, &out[sh_hi..sh_hi + nm], &a[..nm], tl, c0, h, pool, dirty);
    }

    let nm0 = al.min(ol);
    b.x(mult[0]);
    if sub {
        cadd_fast(b, mult[0], out, &a[..nm0], ol, c0, h, pool, dirty);
    } else {
        csub_fast(b, mult[0], out, &a[..nm0], ol, c0, h, pool, dirty);
    }
    b.x(mult[0]);
}

/// Exact fast `O(L * B)` blocked in-place multiplication `x <- x * a (mod 2^L)` for small odd `a` (`bw <= 12`).
/// Uses exact identity `a = 2^{bw-1} + sum_{k=1}^{bw-1} (2*a[k] - 1)*2^{k-1}` (which ALSO equals `+1` when `a == 0`!)
/// so Steps 2 & 4 run at 1.0 T/bit via `add_signed_tail` + zero-Toffoli CNOT initialization of `2^{bw-1} * t_copy`!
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
    let l = x.len();
    let bw = a.len();
    if l < 2 || bw <= 1 { return; }
    let k_target = (((3 * l / 2 + 4 * bw * bw.saturating_sub(1)) as f64).sqrt().round() as usize).clamp(8, 20);
    let k_chunk = if pool.len() >= 24 + bw {
        (pool.len().saturating_sub(bw) / 3).min(k_target)
    } else {
        (pool.len().saturating_sub(bw) / 2).min(10)
    };
    if l <= k_chunk + bw || k_chunk < 6 {
        if gate.is_none() && bw >= 3 {
            mul_odd_signed(b, x, a, l, 0, g_and, c0, h, pool, dirty);
        } else {
            mul_odd_fast_g(b, x, a, gate, l, 0, g_and, c0, h, pool, dirty);
        }
        return;
    }
    let t_buf = &pool[..k_chunk];
    let tmp_buf = &pool[k_chunk..2 * k_chunk];
    let ovf_buf = &pool[2 * k_chunk..2 * k_chunk + bw];
    let work_pool = &pool[2 * k_chunk + bw..];
    // Idle pool slices during Steps 2, 3 (tmp_buf is |0>) and Step 5 (tmp_buf + ovf_buf are |0>)!
    let mut s23_pool: Vec<QubitId> = Vec::with_capacity(k_chunk + work_pool.len());
    s23_pool.extend_from_slice(tmp_buf);
    s23_pool.extend_from_slice(work_pool);
    let mut s5_pool: Vec<QubitId> = Vec::with_capacity(k_chunk + bw + work_pool.len());
    s5_pool.extend_from_slice(tmp_buf);
    s5_pool.extend_from_slice(ovf_buf);
    s5_pool.extend_from_slice(work_pool);

    let signed_odd_acc = |b: &mut B, blk: &[QubitId], src: &[QubitId], a_bits: &[QubitId], sub: bool, p_loc: &[QubitId]| {
        let bl = blk.len();
        let sl = src.len();
        for k in 1..bw {
            let sh = k - 1;
            if sh >= bl { break; }
            let nm = sl.min(bl - sh);
            let tl = &blk[sh + nm..bl];
            let nt = tl.len();
            let n_c = if nt == 0 { nm - 1 } else { nm };
            let used_anc = opt_anc_split(n_c, nt, p_loc.len(), 0);
            let anc = &p_loc[..used_anc];
            let mut andc: Vec<QubitId> = p_loc[used_anc..].to_vec();
            if nt <= 2 { andc.push(h); }
            andc.truncate(n_c);
            let ak = a_bits[k];
            if !sub { b.x(ak); }
            b.cx(ak, c0);
            add_signed_tail(b, ak, c0, &blk[sh..sh + nm], &src[..nm], tl, h, anc, dirty, &andc);
            b.cx(ak, c0);
            if !sub { b.x(ak); }
        }
    };

    let mut pos = l;
    while pos > 0 {
        let lo = pos.saturating_sub(k_chunk);
        let cl = pos - lo;
        let hi_len = l - pos;
        if hi_len == 0 {
            if gate.is_none() && bw >= 3 {
                mul_odd_signed(b, &x[lo..pos], a, cl, 0, g_and, c0, h, pool, dirty);
            } else {
                mul_odd_fast_g(b, &x[lo..pos], a, gate, cl, 0, g_and, c0, h, pool, dirty);
            }
        } else {
            let ovf_len = bw.min(hi_len);
            let ovf = &ovf_buf[..ovf_len];
            let t_copy = &t_buf[..cl];
            let tmp_lo = &tmp_buf[..cl];

            let mut blk = Vec::with_capacity(cl + ovf_len);
            blk.extend_from_slice(&x[lo..pos]);
            blk.extend_from_slice(ovf);

            if gate.is_none() {
                // 1. Zero-Toffoli swap: t_copy <- x_orig, x[lo..pos] <- 0
                for i in 0..cl { b.swap(x[lo + i], t_copy[i]); }
                // 2. [x[lo..pos], ovf] = 2^{bw-1}*t_copy + sum_{k=1}^{bw-1} (2*a[k]-1)*2^{k-1}*t_copy = a * t_copy (1.0 T/bit!)
                for i in 0..cl {
                    let dst = (bw - 1) + i;
                    if dst < blk.len() { b.cx(t_copy[i], blk[dst]); }
                }
                signed_odd_acc(b, &blk, t_copy, a, false, &s23_pool);
            } else {
                for i in 0..cl { b.cx(x[lo + i], t_copy[i]); }
                let act = gate.unwrap();
                for k in 1..bw {
                    if k >= blk.len() { break; }
                    let nm = cl.min(blk.len() - k);
                    b.and_c(act, a[k], g_and);
                    cadd_fast(b, g_and, &blk[k..], &t_copy[..nm], blk.len(), c0, h, &s23_pool, dirty);
                    b.and_u(act, a[k], g_and);
                }
            }

            // 3. Propagate carry ovf into x[pos..l] via uncontrolled 1.0-T/bit adder (ovf == 0 whenever gate == 0!)
            add_uncontrolled_tail(b, false, &x[pos..pos + ovf_len], ovf, &x[pos + ovf_len..l], c0, h, &s23_pool, dirty);

            // 4. Erase ovf using tmp_lo: [tmp_lo, ovf] = a * t_copy -> [0, 0] (1.0 T/bit!)
            for i in 0..cl { b.cx(x[lo + i], tmp_lo[i]); }
            let mut tblk = Vec::with_capacity(cl + ovf_len);
            tblk.extend_from_slice(tmp_lo);
            tblk.extend_from_slice(ovf);
            if gate.is_none() {
                signed_odd_acc(b, &tblk, t_copy, a, true, work_pool);
                for i in 0..cl {
                    let dst = (bw - 1) + i;
                    if dst < tblk.len() { b.cx(t_copy[i], tblk[dst]); }
                }
            } else {
                let act = gate.unwrap();
                for k in 1..bw {
                    if k >= tblk.len() { break; }
                    let nm = cl.min(tblk.len() - k);
                    b.and_c(act, a[k], g_and);
                    csub_fast(b, g_and, &tblk[k..], &t_copy[..nm], tblk.len(), c0, h, work_pool, dirty);
                    b.and_u(act, a[k], g_and);
                }
                for i in 0..cl { b.cx(t_copy[i], tmp_lo[i]); }
            }

            // 5. Erase t_copy (= x_orig) in ONE cl-bit pass: t_copy *= a -> x_new, then XOR x[lo..pos]!
            if gate.is_none() && bw >= 3 {
                mul_odd_signed(b, t_copy, a, cl, 0, g_and, c0, h, &s5_pool, dirty);
            } else {
                mul_odd_fast_g(b, t_copy, a, gate, cl, 0, g_and, c0, h, &s5_pool, dirty);
            }
            for i in 0..cl { b.cx(x[lo + i], t_copy[i]); }
        }
        pos = lo;
    }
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
    let l = z.len();
    let terms: [(usize, bool); 6] = [
        (256, false),
        (32, true),
        (10, true),
        (6, false),
        (4, true),
        (0, true),
    ];

    if c.is_empty() || pool.len() >= c.len() + 2 {
        // Single clean-pool negation gated on (act & m_par):
        //   act==0 -> z, act==1 & m_par==1 -> -z + c*p, act==1 & m_par==0 -> z - c*p!
        if m_par == act {
            neg_mod2k_pool(b, z, Some(act), pool, dirty);
        } else {
            b.and_c(act, m_par, g_and);
            neg_mod2k_pool(b, z, Some(g_and), pool, dirty);
            b.and_u(act, m_par, g_and);
        }

        if c.is_empty() {
            for &(sh, is_sub) in &terms {
                if sh < l {
                    let span = (tail + 1).min(l - sh);
                    let sl = &z[sh..sh + span];
                    let used_anc = span.saturating_sub(2).min(pool.len());
                    let anc = &pool[..used_anc];
                    let mut inc_dirty = dirty.to_vec();
                    if inc_dirty.len() < span + 2 && used_anc < pool.len() {
                        inc_dirty.extend_from_slice(&pool[used_anc..]);
                    }
                    if m_par == act {
                        if is_sub { for &q in sl { b.x(q); } }
                        if super::devsw_d2::on(4) {
                            super::frogdrop::inc_mixed_x(b, act, sl, anc, &inc_dirty, &[]);
                        } else {
                            super::frogdrop::inc_mixed(b, act, sl, anc, &inc_dirty);
                        }
                        if is_sub { for &q in sl { b.x(q); } }
                    } else {
                        if !is_sub { b.x(m_par); }
                        for &q in sl { b.cx(m_par, q); }
                        if super::devsw_d2::on(4) {
                            super::frogdrop::inc_mixed_x(b, act, sl, anc, &inc_dirty, &[]);
                        } else {
                            super::frogdrop::inc_mixed(b, act, sl, anc, &inc_dirty);
                        }
                        for &q in sl { b.cx(m_par, q); }
                        if !is_sub { b.x(m_par); }
                    }
                }
            }
        } else {
            let cl = c.len();
            let apply_term = |b: &mut B, sh: usize, is_sub: bool, val: &[QubitId], p_rem: &[QubitId]| {
                if sh >= l { return; }
                let n = l - sh;
                let nm = val.len().min(n);
                let nt = tail.min(n - nm);
                let t = &z[sh..sh + nm];
                let tl = &z[sh + nm..sh + nm + nt];
                if m_par == act {
                    add_uncontrolled_tail(b, is_sub, t, &val[..nm], tl, c0, h, p_rem, dirty);
                } else {
                    let n_c = if nt == 0 { nm - 1 } else { nm };
                    let used_anc = opt_anc_split(n_c, nt, p_rem.len(), 0);
                    let anc = &p_rem[..used_anc];
                    let mut andc: Vec<QubitId> = p_rem[used_anc..].to_vec();
                    if nt <= 2 { andc.push(h); }
                    andc.truncate(n_c);
                    if !is_sub { b.x(m_par); }
                    b.cx(m_par, c0);
                    add_signed_tail(b, m_par, c0, t, &val[..nm], tl, h, anc, dirty, &andc);
                    b.cx(m_par, c0);
                    if !is_sub { b.x(m_par); }
                }
            };
            if cl <= 10 && pool.len() >= 32 + 16 && l > 32 {
                // Callers guarantee c == 0 whenever act == 0 -> ZERO c_g masking needed! (credit: t3j 055bc05)
                // Collapse ALL 5 low terms of C = 2^{32} + 977 into ONE c_33 register (saves 4x inc_mixed(tail)!)
                let c_977 = &pool[..cl + 11];
                let zeros_mid = &pool[cl + 11..32];
                let p_rem = &pool[32..];
                b.begin();
                for i in 0..cl { b.cx(c[i], c_977[10 + i]); }
                let mut p_c9: Vec<QubitId> = Vec::with_capacity(zeros_mid.len() + p_rem.len());
                p_c9.extend_from_slice(zeros_mid);
                p_c9.extend_from_slice(p_rem);
                add_uncontrolled_tail(b, true, &c_977[6..6 + cl], c, &c_977[6 + cl..], c0, h, &p_c9, dirty);
                add_uncontrolled_tail(b, false, &c_977[4..4 + cl], c, &c_977[4 + cl..], c0, h, &p_c9, dirty);
                add_uncontrolled_tail(b, false, &c_977[0..cl], c, &c_977[cl..], c0, h, &p_c9, dirty);
                let prep_c = b.end();
                b.play(&prep_c, false);
                let mut c_33: Vec<QubitId> = Vec::with_capacity(32 + cl);
                c_33.extend_from_slice(c_977);
                c_33.extend_from_slice(zeros_mid);
                c_33.extend_from_slice(c);
                apply_term(b, 0, true, &c_33, p_rem);
                apply_term(b, 256, false, c, p_rem);
                b.play(&prep_c, true);
            } else if cl <= 10 && pool.len() >= cl + 11 + 8 && l > 10 {
                // Collapse 4 low terms of 977 = 2^{10} - 2^6 + 2^4 + 1 into ONE c_977 register (saves 3x inc_mixed(tail)!)
                let c_977 = &pool[..cl + 11];
                let p_rem = &pool[cl + 11..];
                b.begin();
                for i in 0..cl { b.cx(c[i], c_977[10 + i]); }
                add_uncontrolled_tail(b, true, &c_977[6..6 + cl], c, &c_977[6 + cl..], c0, h, p_rem, dirty);
                add_uncontrolled_tail(b, false, &c_977[4..4 + cl], c, &c_977[4 + cl..], c0, h, p_rem, dirty);
                add_uncontrolled_tail(b, false, &c_977[0..cl], c, &c_977[cl..], c0, h, p_rem, dirty);
                let prep_c = b.end();
                b.play(&prep_c, false);
                apply_term(b, 0, true, c_977, p_rem);
                apply_term(b, 32, true, c, p_rem);
                apply_term(b, 256, false, c, p_rem);
                b.play(&prep_c, true);
            } else {
                for &(sh, is_sub) in &terms {
                    apply_term(b, sh, is_sub, c, pool);
                }
            }
        }
        return;
    }

    // Tight-pool fallback (< c.len() + 2 clean wires)
    neg_mod2k_pool(b, z, Some(act), pool, dirty);
    for &(sh, is_sub) in &terms {
        if sh < l {
            if is_sub {
                csub_fast(b, act, &z[sh..], c, tail, c0, h, pool, dirty);
            } else {
                cadd_fast(b, act, &z[sh..], c, tail, c0, h, pool, dirty);
            }
        }
    }
    if m_par != act {
        b.x(m_par);
        b.and_c(act, m_par, g_and);
        neg_mod2k_pool(b, z, Some(g_and), pool, dirty);
        b.and_u(act, m_par, g_and);
        b.x(m_par);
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
    if x_new.len() >= y.len() {
        let xl = x_new.len();
        let yl = y.len();
        // tmp and g_and are unconditionally |0> during mul_odd/div_odd (+2 clean lanes);
        // ez(5) and tmp(1) are unconditionally |0> throughout cp_minus_fast_g (+6 clean lanes!).
        let mut mul_pool2: Vec<QubitId> = Vec::with_capacity(pool.len() + 2);
        mul_pool2.extend_from_slice(pool);
        mul_pool2.push(tmp);
        if g_and != tmp {
            mul_pool2.push(g_and);
        }
        let mul_pool1 = &mul_pool2[..if g_and == tmp { pool.len() } else { pool.len() + 1 }];
        let mut cp_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + ez.len() + 1);
        cp_pool.extend_from_slice(pool);
        cp_pool.extend_from_slice(ez);
        if g_and != tmp {
            cp_pool.push(tmp);
        }
        let tail_pad = (tail * 3 / 5).max(8);
        let use_r4_x = xl >= 3 && mul_pool2.len() >= 3 * xl + tail_pad && z.len() > xl + tail + 16;
        let use_r4_y = yl >= 3 && mul_pool2.len() >= 3 * yl + tail_pad && z.len() > yl + tail + 16;
        let use_small_x = !use_r4_x && xl >= 3 && xl <= 7 && mul_pool1.len() >= 24 + xl && z.len() > xl + 12;
        let use_small_y = !use_r4_y && yl >= 3 && yl <= 7 && mul_pool1.len() >= 24 + yl && z.len() > yl + 12;
        // 1. UNGATED z <- z * x_new (mod 2^L)
        if xl > 1 {
            let ex_lim = emax.min(xl - 1);
            b.begin();
            v2_probe_pool(b, &x_new[..ex_lim + 1], ez, ex_lim, None, tmp, pool, dirty);
            let px = b.end();
            b.play(&px, false);
            barrel_rot(b, x_new, ez, true);
            barrel_rot(b, z, ez, false);
            if xl <= 2 {
                mul_odd_fast(b, z, x_new, tail, emax, c0, h, &mul_pool2, dirty);
            } else if use_r4_x {
                mul_odd_radix4(b, z, x_new, tail, emax, c0, h, &mul_pool2, dirty);
            } else if use_small_x {
                mul_odd_small_exact(b, z, x_new, None, g_and, c0, h, mul_pool1, dirty);
            } else {
                mul_odd_signed(b, z, x_new, tail, emax, g_and, c0, h, &mul_pool2, dirty);
            }
            barrel_rot(b, x_new, ez, false);
            b.play(&px, true);
        }

        // 2. Gated z <- (-1)^{m_par-1} * (c*p - z) (NO-OP when act == 0!)
        cp_minus_fast_g(b, z, c, m_par, act, tail, g_and, c0, h, &cp_pool, dirty);

        // 3. When act == 0, x_new[yl..] == 0 -> swap x_new[..yl] into y so UNGATED div_odd reverses Step 1!
        // When yl == 1 (tprev == 0, y == 1), division by 1 is exact 0-gate NO-OP!
        if yl > 1 {
            b.x(act);
            cswap_regs(b, act, &x_new[..yl], y);
            b.x(act);

            let ey_lim = emax.min(yl - 1);
            b.begin();
            v2_probe_pool(b, &y[..ey_lim + 1], ez, ey_lim, None, tmp, pool, dirty);
            let py = b.end();
            b.play(&py, false);
            barrel_rot(b, y, ez, true);
            if yl <= 2 {
                div_odd_fast(b, z, y, tail, emax, c0, h, &mul_pool2, dirty);
            } else if use_r4_y {
                div_odd_radix4(b, z, y, tail, emax, c0, h, &mul_pool2, dirty);
            } else if use_small_y {
                div_odd_small_exact(b, z, y, None, g_and, c0, h, mul_pool1, dirty);
            } else {
                div_odd_signed(b, z, y, tail, emax, g_and, c0, h, &mul_pool2, dirty);
            }
            barrel_rot(b, z, ez, true);
            barrel_rot(b, y, ez, false);
            b.play(&py, true);

            b.x(act);
            cswap_regs(b, act, &x_new[..yl], y);
            b.x(act);
        }
        return;
    }

    let ex_lim = emax.min(x_new.len() - 1);
    b.begin();
    v2_probe_pool(b, &x_new[..ex_lim + 1], ez, ex_lim, Some(act), tmp, pool, dirty);
    let px = b.end();
    b.play(&px, false);
    barrel_rot(b, x_new, ez, true);
    barrel_rot(b, z, ez, false);
    mul_odd_fast_g(b, z, x_new, Some(act), tail, emax, g_and, c0, h, pool, dirty);
    barrel_rot(b, x_new, ez, false);
    b.play(&px, true);

    cp_minus_fast_g(b, z, c, m_par, act, tail, g_and, c0, h, pool, dirty);

    let ey_lim = emax.min(y.len() - 1);
    b.begin();
    v2_probe_pool(b, &y[..ey_lim + 1], ez, ey_lim, Some(act), tmp, pool, dirty);
    let py = b.end();
    b.play(&py, false);
    barrel_rot(b, y, ez, true);
    div_odd_fast_g(b, z, y, Some(act), tail, emax, g_and, c0, h, pool, dirty);
    barrel_rot(b, z, ez, true);
    barrel_rot(b, y, ez, false);
    b.play(&py, true);
}

/// Map `z <- (p - z * x_new) / y (mod 2^L)` for `c = 1, m_par = 1` with optional `gate`.
/// Uses `v6` `v2_probe_pool`, radix-4 odd mul/div (`mul_odd_radix4` / `div_odd_radix4`), and small exact fallback.
pub fn map_cp_fast_one_g(
    b: &mut B,
    z: &[QubitId],
    x_new: &[QubitId],
    y: &[QubitId],
    gate: Option<QubitId>,
    emax: usize,
    tail: usize,
    ez: &[QubitId],
    tmp: QubitId,
    g_and: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    match gate {
        None => {
            let xl = x_new.len();
            let yl = y.len();
            let tail_pad = (tail * 3 / 5).max(8);
            let use_r4_x = xl >= 3 && pool.len() >= 3 * xl + tail_pad && z.len() > xl + tail + 16;
            let use_r4_y = yl >= 3 && pool.len() >= 3 * yl + tail_pad && z.len() > yl + tail + 16;
            let use_small_x = !use_r4_x && xl >= 3 && xl <= 7 && pool.len() >= 24 + xl && z.len() > xl + 12;
            let use_small_y = !use_r4_y && yl >= 3 && yl <= 7 && pool.len() >= 24 + yl && z.len() > yl + 12;
            let ex_lim = emax.min(xl - 1);
            b.begin();
            v2_probe_pool(b, &x_new[..ex_lim + 1], ez, ex_lim, None, tmp, pool, dirty);
            let px = b.end();
            b.play(&px, false);
            barrel_rot(b, x_new, ez, true);
            barrel_rot(b, z, ez, false);
            if xl <= 2 {
                mul_odd_fast(b, z, x_new, tail, emax, c0, h, pool, dirty);
            } else if use_r4_x {
                mul_odd_radix4(b, z, x_new, tail, emax, c0, h, pool, dirty);
            } else if use_small_x {
                mul_odd_small_exact(b, z, x_new, None, tmp, c0, h, pool, dirty);
            } else {
                mul_odd_signed(b, z, x_new, tail, emax, tmp, c0, h, pool, dirty);
            }
            barrel_rot(b, x_new, ez, false);
            b.play(&px, true);

            b.x(tmp);
            cp_minus_fast_g(b, z, &[], tmp, tmp, tail, tmp, c0, h, pool, dirty);
            b.x(tmp);

            let ey_lim = emax.min(yl - 1);
            b.begin();
            v2_probe_pool(b, &y[..ey_lim + 1], ez, ey_lim, None, tmp, pool, dirty);
            let py = b.end();
            b.play(&py, false);
            barrel_rot(b, y, ez, true);
            if yl <= 2 {
                div_odd_fast(b, z, y, tail, emax, c0, h, pool, dirty);
            } else if use_r4_y {
                div_odd_radix4(b, z, y, tail, emax, c0, h, pool, dirty);
            } else if use_small_y {
                div_odd_small_exact(b, z, y, None, tmp, c0, h, pool, dirty);
            } else {
                div_odd_signed(b, z, y, tail, emax, tmp, c0, h, pool, dirty);
            }
            barrel_rot(b, z, ez, true);
            barrel_rot(b, y, ez, false);
            b.play(&py, true);
        }
        Some(act) => {
            if x_new.len() == y.len() {
                map_cp_fast_g(b, z, x_new, y, &[], act, act, emax, tail, ez, tmp, tmp, c0, h, pool, dirty);
            } else {
                // CRITICAL: when x_new.len() != y.len() (e.g. step0_exact_q0_combined where x_new=r_sl, y=tj),
                // x_new[y.len()..] is NOT guaranteed |0> when act == 0, so we MUST use the gated mul/div path!
                let ga = g_and.expect("map_cp_fast_one_g requires g_and when gated with unequal lengths");
                let ex_lim = emax.min(x_new.len() - 1);
                b.begin();
                v2_probe_pool(b, &x_new[..ex_lim + 1], ez, ex_lim, Some(act), tmp, pool, dirty);
                let px = b.end();
                b.play(&px, false);
                barrel_rot(b, x_new, ez, true);
                barrel_rot(b, z, ez, false);
                mul_odd_fast_g(b, z, x_new, Some(act), tail, emax, ga, c0, h, pool, dirty);
                barrel_rot(b, x_new, ez, false);
                b.play(&px, true);

                cp_minus_fast_g(b, z, &[], act, act, tail, ga, c0, h, pool, dirty);

                let ey_lim = emax.min(y.len() - 1);
                b.begin();
                v2_probe_pool(b, &y[..ey_lim + 1], ez, ey_lim, Some(act), tmp, pool, dirty);
                let py = b.end();
                b.play(&py, false);
                barrel_rot(b, y, ez, true);
                div_odd_fast_g(b, z, y, Some(act), tail, emax, ga, c0, h, pool, dirty);
                barrel_rot(b, z, ez, true);
                barrel_rot(b, y, ez, false);
                b.play(&py, true);
            }
        }
    }
}

/// Zero-Toffoli cyclic left-rotation of quantum states across `v` by `k` positions
/// (moves state at `v[k..n]` -> `v[0..n-k]` and `v[0..k]` -> `v[n-k..n]`) using 3-reversal `b.swap`s.
pub fn swap_rotate_left(b: &mut B, v: &[QubitId], k: usize) {
    let n = v.len();
    if n <= 1 { return; }
    let k = k % n;
    if k == 0 { return; }
    let rev = |b: &mut B, s: &[QubitId]| {
        let m = s.len();
        for i in 0..m / 2 {
            b.swap(s[i], s[m - 1 - i]);
        }
    };
    rev(b, &v[..k]);
    rev(b, &v[k..]);
    rev(b, v);
}

/// Exact 1.0-T/bit in-place integer division with zero remainder (`A = D * Q` -> `[0; dl] ++ Q`):
///   - `ext`: len `q_len + d.len()`. IN: `ext[0..q_len+dl]` holds `D * Q` (`0 <= Q < 2^{q_len}`).
///     OUT: `ext[0..dl]` = `|0>`, `ext[dl..dl+q_len]` = `Q`.
///   - `d`: len `dl >= 1`, holds `1 <= D < 2^{dl}` (ARBITRARY PARITY: even or odd! Zero `v2_probe`, zero `barrel_rot`!).
///   - Cost: `q_len * (2*dl - min(pool.len(), dl))` Toffolis (~`1.0 * q_len * dl` T when `pool.len() >= dl`!).
pub fn div_exact_inplace(
    b: &mut B,
    ext: &[QubitId],
    d: &[QubitId],
    q_len: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let dl = d.len();
    assert!(dl >= 1 && q_len >= 1 && ext.len() == q_len + dl && !pool.is_empty());
    if dl == 1 {
        // D == 1: Q sits in ext[0..q_len], ext[q_len] == 0 -> rotate right by 1 (0 Toffolis!)
        swap_rotate_left(b, ext, q_len);
        return;
    }
    for k in (0..q_len).rev() {
        let t = &ext[k..k + dl];
        let tl = &ext[k + dl..k + dl + 1];
        if k == q_len - 1 {
            add_uncontrolled_tail(b, true, t, d, tl, c0, h, pool, dirty);
        } else {
            let sig = ext[k + dl + 1]; // = Q[k + 1], already in-place!
            let mut andc: Vec<QubitId> = Vec::with_capacity((pool.len() + 1).min(dl));
            andc.extend_from_slice(&pool[..pool.len().min(dl)]);
            if andc.len() < dl { andc.push(h); }
            b.cx(sig, c0);
            add_signed_tail(b, sig, c0, t, d, tl, h, &[], dirty, &andc);
            b.cx(sig, c0);
        }
        if k > 0 {
            b.x(ext[k + dl]); // ext[k + dl] now holds Q[k] in-place!
        }
    }
    // Restore at k = 0: ext[0..dl+1] is 0 (if Q[0] == 1) or -D mod 2^{dl+1} (if Q[0] == 0)!
    let q0_tmp = pool[0];
    let wp = &pool[1..];
    b.cx(ext[dl], q0_tmp);
    cadd_fast(b, q0_tmp, &ext[0..dl + 1], d, 1, c0, h, wp, dirty);
    b.x(q0_tmp);
    b.swap(q0_tmp, ext[dl]);
}

/// Exact 1.0-T/bit in-place integer multiplication (`[0; dl] ++ Q` -> `D * Q`), exact inverse of `div_exact_inplace`:
///   - `ext`: len `q_len + d.len()`. IN: `ext[0..dl]` = `|0>`, `ext[dl..dl+q_len]` = `Q`.
///     OUT: `ext[0..q_len+dl]` = `D * Q` (`1 <= D < 2^{dl}`, arbitrary parity!).
pub fn mul_exact_inplace(
    b: &mut B,
    ext: &[QubitId],
    d: &[QubitId],
    q_len: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let dl = d.len();
    assert!(dl >= 1 && q_len >= 1 && ext.len() == q_len + dl && !pool.is_empty());
    if dl == 1 {
        swap_rotate_left(b, ext, 1);
        return;
    }
    b.begin();
    div_exact_inplace(b, ext, d, q_len, c0, h, pool, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Exact full-width `z <- (-1)^{m_par-1} * (c*p - z) (mod 2^{z.len()})` (NO-OP when `act == 0`),
/// collapsing the 5 low terms of `C = 2^{32} + 977` into ONE single `(32+c.len())`-bit `add_signed_tail`!
pub fn cp_minus_exact_g(
    b: &mut B,
    z: &[QubitId],
    c: &[QubitId],
    m_par: QubitId,
    act: QubitId,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let l = z.len();
    let cl = c.len();
    if cl == 0 || cl > 10 || l < 256 || pool.len() < 32 + 4 {
        cp_minus_fast_g(b, z, c, m_par, act, l, g_and, c0, h, pool, dirty);
        return;
    }
    // 1. Conditional negation gated on (act & m_par)
    if m_par == act {
        neg_mod2k_pool(b, z, Some(act), pool, dirty);
    } else {
        b.and_c(act, m_par, g_and);
        neg_mod2k_pool(b, z, Some(g_and), pool, dirty);
        b.and_u(act, m_par, g_and);
    }

    // 2. Callers guarantee c == 0 whenever act == 0 -> ZERO c_g masking needed! (credit: t3j 055bc05)
    //    Build c_977 = 977 * c (len cl + 11, <= 21 < 32!): 977 = 2^10 - 2^6 + 2^4 + 1!
    let c_977 = &pool[..cl + 11];
    let zeros_mid = &pool[cl + 11..32]; // len 21 - cl clean |0> wires for bits (cl+11)..32!
    let p_rem = &pool[32..];

    b.begin();
    for i in 0..cl {
        b.cx(c[i], c_977[10 + i]);
    }
    let mut p_c9: Vec<QubitId> = Vec::with_capacity(zeros_mid.len() + p_rem.len());
    p_c9.extend_from_slice(zeros_mid);
    p_c9.extend_from_slice(p_rem);
    add_uncontrolled_tail(b, true, &c_977[6..6 + cl], c, &c_977[6 + cl..], c0, h, &p_c9, dirty);
    add_uncontrolled_tail(b, false, &c_977[4..4 + cl], c, &c_977[4 + cl..], c0, h, &p_c9, dirty);
    add_uncontrolled_tail(b, false, &c_977[0..cl], c, &c_977[cl..], c0, h, &p_c9, dirty);
    let prep_c = b.end();

    b.play(&prep_c, false);

    // c_33 = c * (2^{32} + 977) = [c_977[0..cl+11], zeros_mid, c[0..cl]] (exact len 32 + cl!)
    let mut c_33: Vec<QubitId> = Vec::with_capacity(32 + cl);
    c_33.extend_from_slice(c_977);
    c_33.extend_from_slice(zeros_mid);
    c_33.extend_from_slice(c);
    assert_eq!(c_33.len(), 32 + cl);

    // 3. Apply +/- c_33 into z[0..l]: m_par == 1 => -c_33, m_par == 0 => +c_33
    let nm0 = c_33.len().min(l);
    let nt0 = l - nm0;
    let n_c0 = if nt0 == 0 { nm0 - 1 } else { nm0 };
    let used_anc0 = opt_anc_split(n_c0, nt0, p_rem.len(), 0);
    let anc0 = &p_rem[..used_anc0];
    let mut andc0: Vec<QubitId> = p_rem[used_anc0..].to_vec();
    if nt0 <= 2 { andc0.push(h); }
    andc0.truncate(n_c0);
    if m_par == act {
        add_uncontrolled_tail(b, true, &z[..nm0], &c_33[..nm0], &z[nm0..l], c0, h, p_rem, dirty);
    } else {
        b.cx(m_par, c0);
        add_signed_tail(b, m_par, c0, &z[..nm0], &c_33[..nm0], &z[nm0..l], h, anc0, dirty, &andc0);
        b.cx(m_par, c0);
    }

    // 4. Apply +/- c * 2^{256} into z[256..l]: m_par == 1 => +c, m_par == 0 => -c
    if l > 256 {
        let nm1 = cl.min(l - 256);
        let nt1 = (l - 256) - nm1;
        let n_c1 = if nt1 == 0 { nm1 - 1 } else { nm1 };
        let used_anc1 = opt_anc_split(n_c1, nt1, p_rem.len(), 0);
        let anc1 = &p_rem[..used_anc1];
        let mut andc1: Vec<QubitId> = p_rem[used_anc1..].to_vec();
        if nt1 <= 2 { andc1.push(h); }
        andc1.truncate(n_c1);
        if m_par == act {
            add_uncontrolled_tail(b, false, &z[256..256 + nm1], &c[..nm1], &z[256 + nm1..l], c0, h, p_rem, dirty);
        } else {
            b.x(m_par);
            b.cx(m_par, c0);
            add_signed_tail(b, m_par, c0, &z[256..256 + nm1], &c[..nm1], &z[256 + nm1..l], h, anc1, dirty, &andc1);
            b.cx(m_par, c0);
            b.x(m_par);
        }
    }

    b.play(&prep_c, true);
}

/// Exact-integer (ZERO 2-adic `v2_probe`, ZERO `barrel_rot`, ZERO `emax`/`tail` failure!) `map_cp_exact_g`:
/// Replaces `r_sl` (`a_len` bits) with `r_{jp} = ((-1)^{m_par-1} * (c*p - r_j * x_new)) / y` when `act == 1`,
/// exact NO-OP when `act == 0` (assuming `x_new[y.len()..] == 0` when `act == 0`, and `x_new >= 1, y >= 1`).
/// Requires `z_pad` of length `x_new.len()` (clean `|0>` in/out) and `pool.len() >= 1` (`dirty.len() >= a_len + x_new.len() + 2`).
pub fn map_cp_exact_g(
    b: &mut B,
    r_sl: &[QubitId],  // len a_len
    z_pad: &[QubitId], // len x_new.len() (clean |0> in/out)
    x_new: &[QubitId], // len ti >= y.len()
    y: &[QubitId],     // len yl >= 1 (y == 1 at tprev == 0!)
    c: &[QubitId],     // len b_step
    m_par: QubitId,
    act: QubitId,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let a_len = r_sl.len();
    let xl = x_new.len();
    let yl = y.len();
    assert!(xl >= yl && yl >= 1 && z_pad.len() == xl && !pool.is_empty());

    // Form z_ext = [z_pad[0..xl], r_sl[0..a_len]] (len a_len + xl = 256 + b_step)
    let mut z_ext: Vec<QubitId> = Vec::with_capacity(a_len + xl);
    z_ext.extend_from_slice(z_pad);
    z_ext.extend_from_slice(r_sl);

    // 1. z_ext[0..a_len+xl] <- r_j * x_new (exact integer product, 1.0*a_len*xl T; lend idle g_and!)
    let mut mul_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + 1);
    mul_pool.extend_from_slice(pool);
    mul_pool.push(g_and);
    mul_exact_inplace(b, &z_ext, x_new, a_len, c0, h, &mul_pool, dirty);

    // 2. z_ext <- (-1)^{m_par-1} * (c*p - z_ext) (exact NO-OP when act == 0!)
    //    After Step 2, z_ext[a_len+yl..a_len+xl] is guaranteed |0> (both active: r_{jp}*t_j < 2^{256}; and inactive: x_new[yl..]==0)!
    cp_minus_exact_g(b, &z_ext, c, m_par, act, g_and, c0, h, pool, dirty);

    // 3. Divide z_ext[0..a_len+yl] by y (or x_new[..yl] when act == 0!), lending z_ext[a_len+yl..] + g_and as extra clean pool!
    if yl == 1 {
        // y == 1 (tprev == 0): z_ext[0..a_len] already holds r_{jp}, z_ext[a_len..a_len+xl] == 0!
        swap_rotate_left(b, &z_ext, a_len);
    } else {
        b.x(act);
        cswap_regs(b, act, &x_new[..yl], y);
        b.x(act);

        let mut div_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + (xl - yl) + 1);
        div_pool.extend_from_slice(pool);
        div_pool.extend_from_slice(&z_ext[a_len + yl..a_len + xl]);
        div_pool.push(g_and);
        div_exact_inplace(b, &z_ext[..a_len + yl], y, a_len, c0, h, &div_pool, dirty);

        // Now z_ext[0..yl]=0, z_ext[yl..yl+a_len]=r_{jp}, z_ext[yl+a_len..xl+a_len]=0 -> rotate right by (xl - yl)!
        swap_rotate_left(b, &z_ext, a_len + yl);

        b.x(act);
        cswap_regs(b, act, &x_new[..yl], y);
        b.x(act);
    }
}

/// Compile-time exact Toffoli cost selector between exact-integer `map_cp_exact_g` and 2-adic `map_cp_fast_g`.
/// `free_before_pad`: available clean qubits before allocating `z_pad` (`cap - b.live`).
pub fn should_use_map_cp_exact(
    a_len: usize,
    xl: usize,
    yl: usize,
    emax: usize,
    tail: usize,
    free_before_pad: usize,
    dirty_len: usize,
) -> bool {
    if xl < yl || yl == 0 || free_before_pad < xl + 2 {
        return false;
    }
    let p_int = free_before_pad - xl;
    // neg_mod2k_pool / cp_minus_exact_g need dirty_len + p_int >= a_len + xl + 2 (always true when dirty_len >= 256!)
    if dirty_len + p_int < a_len + xl + 2 || dirty_len < 230 {
        return false;
    }
    let c_int_mul = if xl <= 1 { 0 } else { (a_len + 1) * (2 * xl + 1 - p_int.min(xl)) };
    let p_int_div = p_int + (xl - yl);
    let c_int_div = if yl <= 1 { 0 } else { (a_len + 1) * (2 * yl + 1 - p_int_div.min(yl)) };
    let cp_int_est = if p_int < 32 + (xl - yl) + 4 {
        a_len + xl + 5 * (tail + 8)
    } else {
        a_len + xl + 1100
    };
    let c_int = c_int_mul + c_int_div + cp_int_est;
    let l2 = a_len + emax;

    let p_2a = free_before_pad.saturating_sub(emax + 6);
    let est_odd = |m: usize| -> usize {
        if m <= 1 { return 0; }
        let tail_pad = (tail * 3 / 5).max(8);
        let use_r4 = m >= 3 && p_2a >= 3 * m + tail_pad && l2 > m + tail + 16;
        if use_r4 {
            // Radix-4: l2/2 pairs, each ~2*nm + nt
            let mut tot = 0usize;
            for j in 0..(l2 / 2) {
                let lo = 2 * j + 1;
                let nm = m.min(l2 - lo);
                let rem_tail = l2 - lo - nm;
                let nt = if rem_tail <= tail + emax { rem_tail } else { tail };
                let wp = p_2a.saturating_sub(2 * m + 2) + (m - nm);
                let andc = wp.min(nm);
                tot += nm + (2 * nm - andc) + nt;
            }
            tot + 2 * m
        } else {
            let m2 = m.saturating_sub(2).max(1);
            let mut tot = 0usize;
            for i in 0..l2.saturating_sub(1) {
                let nm = m2.min(l2 - 1 - i);
                let rem_tail = l2 - 1 - i - nm;
                let nt = if rem_tail <= tail + emax { rem_tail } else { tail };
                let n_c = if nt == 0 { nm.saturating_sub(1) } else { nm };
                let anc = opt_anc_split(n_c, nt, p_2a + 1, 0);
                let andc = (p_2a + 1 - anc).min(n_c);
                let inc_c = if nt <= 1 { 0 } else if nt == 2 { 1 } else { nt + 2 * (nt - anc).saturating_sub(2) };
                tot += (2 * nm - andc) + inc_c;
            }
            tot
        }
    };
    // Exact 2-adic overhead: 2x barrel_rot(z) + 2x barrel_rot(x) + 2x barrel_rot(y) (3*n reflection factor!) + 2x v2_probe + cp_minus_fast_g
    let rot_z = if xl > 1 { 3 * l2 } else { 0 } + if yl > 1 { 3 * l2 } else { 0 };
    let rot_xy = if xl > 1 { 6 * xl } else { 0 } + if yl > 1 { 6 * yl } else { 0 };
    let v2_est = (if xl > 1 { 60 } else { 0 }) + (if yl > 1 { 60 } else { 0 });
    let cp_2a_est = l2 + 120 + tail;
    let c_2a = est_odd(xl) + est_odd(yl) + rot_z + rot_xy + v2_est + cp_2a_est;
    c_int < c_2a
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
    b.begin();
    v2_probe_pool(b, c, ez, ec_lim, Some(act), tmp, pool, dirty);
    let pc = b.end();
    b.play(&pc, false);
    barrel_rot(b, c, ez, true);
    barrel_rot(b, y_reg, ez, false);
    // When act == 0, c == 0 (so c[1..] == 0 and ez == 0), so ungated mul_odd_small_exact is an exact NO-OP!
    mul_odd_small_exact(b, y_reg, c, None, g_and, c0, h, pool, dirty);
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
    neg_mod2k(b, y_reg, Some(g_and), dirty);
    b.and_u(act, m_par, g_and);
    b.x(m_par);
}

/// Exact Fibonacci upper bound on `bl(q_s)` / `bl(e_s)` at Lehmer step `s` inside a `B`-bit macro-block:
/// `q_s <= (2^B - 1 - F_s) / F_{s+1}`.
#[inline]
pub fn fib_e_bits(b_step: usize, s: usize) -> usize {
    const FIB: [usize; 28] = [
        0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181,
        6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418,
    ];
    let f_prev = if s == 0 { 0 } else { FIB[s.min(27)] };
    let f_cur = FIB[(s + 1).min(27)];
    let lim = ((1usize << b_step).saturating_sub(1 + f_prev)) / f_cur;
    if lim == 0 { 1 } else { (usize::BITS - lim.leading_zeros()) as usize }
}

#[derive(Clone, Copy)]
enum WriteQ {
    Always,
    Never,
    IfCtrl(QubitId),
}

/// Exact Fibonacci leading-zero drop on `v_s` at Euclid step `s` (credit: lane-A-v8c-census fa0f314):
/// Starting from `u_0 < 2^w`, after `s` completed steps (`q_0..q_{s-1} >= 1`, `v_s < v_{s-1}`),
/// `u_0 >= F_{s+1} * v_{s-1} + F_s * v_s > F_{s+2} * v_s`, so `v_s < 2^w / F_{s+2} <= 2^{w - floor(log2(F_{s+2}))}`.
/// Hence `v_s[w - fib_v_drop(s) .. w] == 0` unconditionally whenever `ok[s - 1] == 1`!
#[inline]
pub fn fib_v_drop(s: usize) -> usize {
    const FIB: [usize; 28] = [
        0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181,
        6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418,
    ];
    FIB[(s + 2).min(27)].ilog2() as usize
}

/// Exact Fibonacci check (credit: lane-A-v8c-census 3cf75cb): returns `true` iff `div_rem_nr` overflow
/// (`q_sl == 2^{qs_w} - 1`) ALREADY guarantees `th_ext = th_prev + q_sl * th_cur >= 2^{ti}` (`th_ovf != 0`),
/// making `u_ge_v = [u_reg >= v_reg]` 100% mathematically redundant at step `s`!
#[inline]
pub fn fib_u_ge_v_redundant(b_step: usize, s: usize) -> bool {
    const FIB: [usize; 28] = [
        0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181,
        6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418,
    ];
    let qs_w = fib_e_bits(b_step, s);
    let f_prev = if s == 0 { 0 } else { FIB[s.min(27)] };
    let f_cur = FIB[(s + 1).min(27)];
    let q_max = (1usize << qs_w) - 1;
    f_prev.saturating_add(q_max.saturating_mul(f_cur)) >= (1usize << b_step)
}

/// Record exact ungated zero-tail non-restoring division on barrel-shifted `rem_full` (`len == d0.len() + q_out.len()`):
/// 1.0 T/bit on `andc`, zero `active` gating, zero `cswap_regs` shift loop, zero `inc_mixed` tail!
/// Supports `WriteQ::Always` (forward), `WriteQ::Never`, and `WriteQ::IfCtrl(wq)` (conditional write/erase).
/// `rem_zeros_ok` MUST be `false` whenever `q_out` can stay `0` on inactive gated shots (prevents non-zero `rem_full` lending into `andc`/`Hmr`)!
fn rec_div_ungated_nr(
    b: &mut B,
    rem_full: &[QubitId],
    d0: &[QubitId],
    q_out: &[QubitId],
    write_q: WriteQ,
    rem_zeros_ok: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) -> Vec<super::builder::G> {
    let dl = d0.len();
    let ql = q_out.len();
    assert_eq!(rem_full.len(), dl + ql);

    b.begin();
    for k in (0..ql).rev() {
        let t = &rem_full[k..k + dl];
        let tl = &rem_full[k + dl..k + dl + 1];
        let sgn_k = rem_full[k + dl];
        // When rem_zeros_ok: rem_full[k + dl + 1 .. dl + ql] is unconditionally |0>; on WriteQ::Always, q_out[0..k] is ALSO |0>!
        let rem_zeros = if rem_zeros_ok { &rem_full[k + dl + 1..] } else { &[] };
        let lend_q = rem_zeros_ok && matches!(write_q, WriteQ::Always);
        let mut lp: Vec<QubitId> = Vec::with_capacity(pool.len() + rem_zeros.len() + if lend_q { k } else { 0 });
        lp.extend_from_slice(pool);
        lp.extend_from_slice(rem_zeros);
        if lend_q {
            lp.extend_from_slice(&q_out[..k]);
        }
        let andc_k = &lp[..lp.len().min(dl)];
        if k == ql - 1 {
            add_uncontrolled_tail(b, true, t, d0, tl, c0, h, &lp, dirty);
        } else {
            let sig = q_out[k + 1];
            b.cx(sig, c0);
            add_signed_tail(b, sig, c0, t, d0, tl, h, &[], dirty, andc_k);
            b.cx(sig, c0);
        }
        match write_q {
            WriteQ::Always => {
                b.x(sgn_k);
                b.cx(sgn_k, q_out[k]);
                b.x(sgn_k);
            }
            WriteQ::Never => {}
            WriteQ::IfCtrl(wq) => {
                b.x(sgn_k);
                b.ccx(wq, sgn_k, q_out[k]);
                b.x(sgn_k);
            }
        }
        if k > 0 {
            b.x(q_out[k]);
            b.cx(q_out[k], sgn_k);
            b.x(q_out[k]);
        }
    }
    let mut cadd_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + if rem_zeros_ok { ql.saturating_sub(1) } else { 0 });
    cadd_pool.extend_from_slice(pool);
    if rem_zeros_ok {
        cadd_pool.extend_from_slice(&rem_full[dl + 1..]);
    }
    b.x(q_out[0]);
    cadd_fast(b, q_out[0], &rem_full[..dl + 1], d0, 1, c0, h, &cadd_pool, dirty);
    b.x(q_out[0]);
    b.end()
}

/// Record exact Non-Restoring forward division `(u0, 0) -> (rem_final, q_out)` (gated on `gate`).
/// Eliminates `ge_probe` completely (~2.2x fewer Toffolis than restoring division!) and requires NO `prev_active` qubit!
/// `rem` has length `w + 2` (`u0(w)` + `u_hi(2)` signed two's complement).
fn rec_div_shifted_nr(
    b: &mut B,
    rem: &[QubitId],
    d0: &[QubitId],
    sh0: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    write_q: WriteQ,
    active: QubitId,
    is_k: QubitId,
    prev_neg: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) -> Vec<super::builder::G> {
    rec_div_shifted_nr_ex(b, rem, d0, sh0, q_out, gate, write_q, false, active, is_k, prev_neg, c0, h, pool, dirty)
}

fn rec_div_shifted_nr_ex(
    b: &mut B,
    rem: &[QubitId],
    d0: &[QubitId],
    sh0: &[QubitId],
    q_out: &[QubitId],
    gate: Option<QubitId>,
    write_q: WriteQ,
    u_hi_nz: bool,
    active: QubitId,
    is_k: QubitId,
    prev_neg: QubitId,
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

    let use_dec = sw == 5 && pool.len() >= w + 14;
    let (sh_lo, sh_hi, work_pool): (&[QubitId], &[QubitId], &[QubitId]) = if use_dec {
        (&pool[..4], &pool[4..12], &pool[12..])
    } else {
        (&[], &[], pool)
    };

    b.begin();
    let dec_rec = if use_dec {
        b.begin();
        // Exact 4+8 one-hot decode of 5-bit sh0 into (sh_lo[0..4], sh_hi[0..8]), gated on `gate` in 3 T!
        if let Some(g) = gate {
            b.and_c(g, sh0[0], sh_lo[1]);
            b.and_c(g, sh0[1], sh_lo[2]);
            b.and_c(sh_lo[1], sh0[1], sh_lo[3]);
            b.cx(sh_lo[3], sh_lo[1]);
            b.cx(sh_lo[3], sh_lo[2]);
            b.cx(g, sh_lo[0]);
            b.cx(sh_lo[1], sh_lo[0]);
            b.cx(sh_lo[2], sh_lo[0]);
            b.cx(sh_lo[3], sh_lo[0]);
        } else {
            b.and_c(sh0[0], sh0[1], sh_lo[3]);
            b.cx(sh0[0], sh_lo[1]); b.cx(sh_lo[3], sh_lo[1]);
            b.cx(sh0[1], sh_lo[2]); b.cx(sh_lo[3], sh_lo[2]);
            b.x(sh_lo[0]); b.cx(sh0[0], sh_lo[0]); b.cx(sh0[1], sh_lo[0]); b.cx(sh_lo[3], sh_lo[0]);
        }

        b.and_c(sh0[2], sh0[3], sh_hi[3]);
        b.cx(sh0[2], sh_hi[1]); b.cx(sh_hi[3], sh_hi[1]);
        b.cx(sh0[3], sh_hi[2]); b.cx(sh_hi[3], sh_hi[2]);
        b.x(sh_hi[0]); b.cx(sh0[2], sh_hi[0]); b.cx(sh0[3], sh_hi[0]); b.cx(sh_hi[3], sh_hi[0]);
        for j in 0..4 {
            b.and_c(sh_hi[j], sh0[4], sh_hi[4 + j]);
            b.cx(sh_hi[4 + j], sh_hi[j]);
        }
        let r = b.end();
        b.play(&r, false);
        r
    } else {
        vec![]
    };
    for k in (0..qbits).rev() {
        let in_sw = k < (1usize << sw);
        if k + 1 < qbits {
            // Before toggling `active` for step k, `active` equals `prev_active`!
            b.x(q_out[k + 1]);
            b.and_c(active, q_out[k + 1], prev_neg);
            b.x(q_out[k + 1]);
        }
        if in_sw {
            if use_dec {
                b.and_c(sh_lo[k & 3], sh_hi[k >> 2], is_k);
            } else {
                let mut ctrls = Vec::with_capacity(sw + 1);
                if let Some(g) = gate { ctrls.push(g); }
                for i in 0..sw {
                    if ((k >> i) & 1) == 0 { b.x(sh0[i]); }
                    ctrls.push(sh0[i]);
                }
                mcx_pool(b, &ctrls, is_k, work_pool, dirty);
                for i in 0..sw {
                    if ((k >> i) & 1) == 0 { b.x(sh0[i]); }
                }
            }
            b.cx(is_k, active);
        }

        if k + 1 < qbits {
            for &q in rem { b.cx(prev_neg, q); }
            csub_fast(b, active, rem, d0, w + 2, c0, h, work_pool, dirty);
            for &q in rem { b.cx(prev_neg, q); }
        } else {
            csub_fast(b, active, rem, d0, w + 2, c0, h, work_pool, dirty);
        }

        match write_q {
            WriteQ::Always => {
                b.x(sgn);
                b.ccx(active, sgn, q_out[k]);
                b.x(sgn);
            }
            WriteQ::Never => {}
            WriteQ::IfCtrl(wq) => {
                // c0 is guaranteed |0> here -> zero extra qubits!
                b.x(sgn);
                b.and_c(wq, active, c0);
                b.ccx(c0, sgn, q_out[k]);
                b.and_u(wq, active, c0);
                b.x(sgn);
            }
        }

        if k + 1 < qbits {
            if in_sw { b.cx(is_k, active); }
            b.x(q_out[k + 1]);
            b.and_u(active, q_out[k + 1], prev_neg);
            b.x(q_out[k + 1]);
            if in_sw { b.cx(is_k, active); }
        }

        if in_sw {
            if use_dec {
                b.and_u(sh_lo[k & 3], sh_hi[k >> 2], is_k);
            } else {
                let mut ctrls = Vec::with_capacity(sw + 1);
                if let Some(g) = gate { ctrls.push(g); }
                for i in 0..sw {
                    if ((k >> i) & 1) == 0 { b.x(sh0[i]); }
                    ctrls.push(sh0[i]);
                }
                mcx_pool(b, &ctrls, is_k, work_pool, dirty);
                for i in 0..sw {
                    if ((k >> i) & 1) == 0 { b.x(sh0[i]); }
                }
            }
        }

        if k > 0 {
            // Since |rem| < d0 < 2^w when active==1, rem[w] == rem[w+1] ALWAYS -> zero rem[w+1] before shift!
            // When u_hi_nz==true, rem[w] may be 1 while active==0, so gate on active!
            if u_hi_nz {
                b.ccx(active, rem[w], rem[w + 1]);
            } else {
                b.cx(rem[w], rem[w + 1]);
            }
            for j in (1..w + 2).rev() {
                cswap_regs(b, active, &[rem[j]], &[rem[j - 1]]);
            }
        }
    }

    // Final non-restoring correction: if active & !q_out[0] (i.e. rem < 0), rem += d0 -> rem in [0, d0)!
    b.x(q_out[0]);
    b.and_c(active, q_out[0], prev_neg);
    b.x(q_out[0]);
    cadd_fast(b, prev_neg, rem, d0, w + 2, c0, h, work_pool, dirty);
    b.x(q_out[0]);
    b.and_u(active, q_out[0], prev_neg);
    b.x(q_out[0]);

    // Uncompute active!
    match gate { Some(g) => b.cx(g, active), None => b.x(active) }
    for target in qbits..(1usize << sw) {
        if use_dec {
            b.ccx(sh_lo[target & 3], sh_hi[target >> 2], active);
        } else {
            let mut ctrls = Vec::with_capacity(sw + 1);
            if let Some(g) = gate { ctrls.push(g); }
            for i in 0..sw {
                if ((target >> i) & 1) == 0 { b.x(sh0[i]); }
                ctrls.push(sh0[i]);
            }
            mcx_pool(b, &ctrls, active, work_pool, dirty);
            for i in 0..sw {
                if ((target >> i) & 1) == 0 { b.x(sh0[i]); }
            }
        }
    }
    if use_dec {
        b.play(&dec_rec, true);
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
    let w = d0.len();
    let qbits = q_out.len();
    let sw = sh0.len();
    let use_dec = sw == 5 && pool.len() >= w + 12;
    let (sh_lo, sh_hi, work_pool): (&[QubitId], &[QubitId], &[QubitId]) = if use_dec {
        (&pool[..4], &pool[4..12], &pool[12..])
    } else {
        (&[], &[], pool)
    };
    b.begin();
    let dec_rec = if use_dec {
        b.begin();
        if let Some(g) = gate {
            b.and_c(g, sh0[0], sh_lo[1]);
            b.and_c(g, sh0[1], sh_lo[2]);
            b.and_c(sh_lo[1], sh0[1], sh_lo[3]);
            b.cx(sh_lo[3], sh_lo[1]);
            b.cx(sh_lo[3], sh_lo[2]);
            b.cx(g, sh_lo[0]);
            b.cx(sh_lo[1], sh_lo[0]);
            b.cx(sh_lo[2], sh_lo[0]);
            b.cx(sh_lo[3], sh_lo[0]);
        } else {
            b.and_c(sh0[0], sh0[1], sh_lo[3]);
            b.cx(sh0[0], sh_lo[1]); b.cx(sh_lo[3], sh_lo[1]);
            b.cx(sh0[1], sh_lo[2]); b.cx(sh_lo[3], sh_lo[2]);
            b.x(sh_lo[0]); b.cx(sh0[0], sh_lo[0]); b.cx(sh0[1], sh_lo[0]); b.cx(sh_lo[3], sh_lo[0]);
        }
        b.and_c(sh0[2], sh0[3], sh_hi[3]);
        b.cx(sh0[2], sh_hi[1]); b.cx(sh_hi[3], sh_hi[1]);
        b.cx(sh0[3], sh_hi[2]); b.cx(sh_hi[3], sh_hi[2]);
        b.x(sh_hi[0]); b.cx(sh0[2], sh_hi[0]); b.cx(sh0[3], sh_hi[0]); b.cx(sh_hi[3], sh_hi[0]);
        for j in 0..4 {
            b.and_c(sh_hi[j], sh0[4], sh_hi[4 + j]);
            b.cx(sh_hi[4 + j], sh_hi[j]);
        }
        let r = b.end();
        b.play(&r, false);
        r
    } else {
        vec![]
    };
    for k in (0..qbits).rev() {
        if k < (1usize << sw) {
            if use_dec {
                b.ccx(sh_lo[k & 3], sh_hi[k >> 2], active);
            } else {
                let mut ctrls = Vec::with_capacity(sw + 1);
                if let Some(g) = gate { ctrls.push(g); }
                for i in 0..sw {
                    if ((k >> i) & 1) == 0 { b.x(sh0[i]); }
                    ctrls.push(sh0[i]);
                }
                mcx_pool(b, &ctrls, active, work_pool, dirty);
                for i in 0..sw {
                    if ((k >> i) & 1) == 0 { b.x(sh0[i]); }
                }
            }
        }
        if write_q {
            ge_probe_pool(b, &rem[0..w + 1], d0, q_out[k], Some(active), c0, work_pool, dirty);
        }
        match gate {
            None => csub_fast(b, q_out[k], &rem[0..w + 1], d0, w + 1, c0, h, work_pool, dirty),
            Some(_) => {
                b.and_c(active, q_out[k], g_and);
                csub_fast(b, g_and, &rem[0..w + 1], d0, w + 1, c0, h, work_pool, dirty);
                b.and_u(active, q_out[k], g_and);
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
        if use_dec {
            b.ccx(sh_lo[target & 3], sh_hi[target >> 2], active);
        } else {
            let mut ctrls = Vec::with_capacity(sw + 1);
            if let Some(g) = gate { ctrls.push(g); }
            for i in 0..sw {
                if ((target >> i) & 1) == 0 { b.x(sh0[i]); }
                ctrls.push(sh0[i]);
            }
            mcx_pool(b, &ctrls, active, work_pool, dirty);
            for i in 0..sw {
                if ((target >> i) & 1) == 0 { b.x(sh0[i]); }
            }
        }
    }
    if use_dec {
        b.play(&dec_rec, true);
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
    is_k: QubitId,
    prev_neg: QubitId,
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

    let r_div = rec_div_shifted_nr(b, &rem, d0, sh0, q_out, gate, WriteQ::Always, active, is_k, prev_neg, c0, h, pool, dirty);
    let r_rem = rec_div_shifted_nr(b, &rem, d0, sh0, q_out, gate, WriteQ::Never, active, is_k, prev_neg, c0, h, pool, dirty);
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
    use super::mask::mcx_dirty;
    match gate { Some(g) => b.cx(g, out), None => b.x(out) }
    let mut ctrls = Vec::with_capacity(x.len() + 1);
    if let Some(g) = gate { ctrls.push(g); }
    for &q in x { b.x(q); ctrls.push(q); }
    mcx_dirty(b, &ctrls, out, dirty);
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
    let tprev = tm1.len();
    let keep = if tprev >= 112 { 24usize } else { 28usize };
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
    let rec = b.end();
    b.play(&rec, false);

    // ok_out ^= [q0 != 0] & [acc[acc_len..] == 0] (reuses idle c0 = |0> -> rejects sh0 >= qbits - 1 cleanly!)
    nz_probe_pool(b, q0, c0, None, pool, dirty);
    let hi = &acc[acc_len..];
    let mut ctrls = Vec::with_capacity(hi.len() + 1);
    ctrls.push(c0);
    for &q in hi { b.x(q); ctrls.push(q); }
    mcx_pool(b, &ctrls, ok_out, pool, dirty);
    for &q in hi { b.x(q); }
    nz_probe_pool(b, q0, c0, None, pool, dirty);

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
    let use_signed = true;
    let bias = (w + guard) / 4 + 1;

    // 1. Probe lzr = clz(r_top) FIRST (d0_ext is guaranteed |0> before d0_step(false) and after d0_step(true)!)
    let mut p_lzr: Vec<QubitId> = Vec::with_capacity(pool.len() + d0_ext.len());
    p_lzr.extend_from_slice(pool);
    p_lzr.extend_from_slice(&d0_ext);
    b.begin();
    let lzr_max = 26usize.min(sr.saturating_sub(1));
    clz_probe_pool(b, r_top, &lzr, lzr_max, None, tmp, &p_lzr, dirty);
    let prep_lzr = b.end();
    b.play(&prep_lzr, false);

    // 2. Compute 1-bit left-aligned D0 (signed-binary zero-mean when w >= 23) and sh0 = lzr + lzt + d0_sh - (tot - 256)!
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;
    let d0_step = |b: &mut B, inv: bool| {
        let lzt = b.alloc_n(5); // up to 26 (zero peak cost since u0_ext is NOT allocated yet!)
        let need_p = (w + guard).saturating_sub(pool.len());
        let cap_slack = super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize);
        let p_extra = if need_p > 0 && cap_slack > 0 { b.alloc_n(need_p.min(cap_slack)) } else { vec![] };
        let mut p_d0: Vec<QubitId> = Vec::with_capacity(pool.len() + p_extra.len());
        p_d0.extend_from_slice(pool);
        p_d0.extend_from_slice(&p_extra);
        let lzt_max = 26usize.min(st.saturating_sub(1));
        b.begin();
        if st > 1 {
            clz_probe_pool(b, tj_top, &lzt, lzt_max, None, tmp, &p_d0, dirty);
        }
        let p_lzt = b.end();
        b.play(&p_lzt, false);

        b.begin();
        let s_d = (sr + st).saturating_sub(w + guard);
        if s_d > 0 && !use_signed {
            for bit in 0..5 {
                if ((bias >> bit) & 1) == 1 { b.x(d0_ext[bit]); }
            }
        }
        barrel_rot(b, r_top, &lzr, false);
        if st > 1 { barrel_rot(b, tj_top, &lzt, false); }
        if use_signed {
            top_prod_acc_signed_zero_out(b, &d0_ext, r_top, tj_top, s_d, false, c0, h, &p_d0, dirty);
        } else {
            top_prod_acc(b, &d0_ext, r_top, tj_top, s_d, false, c0, h, &p_d0, dirty);
        }
        if st > 1 { barrel_rot(b, tj_top, &lzt, true); }
        barrel_rot(b, r_top, &lzr, true);
        // 1-bit D0 left-alignment so D0 >= 2^{w-1} ALWAYS (+1 full bit of q0 range & D0 precision!)
        let top_i = w + guard - 1;
        b.x(d0_ext[top_i]);
        b.cx(d0_ext[top_i], d0_sh);
        b.x(d0_ext[top_i]);
        for j in (1..w + guard).rev() {
            cswap_regs(b, d0_sh, &[d0_ext[j]], &[d0_ext[j - 1]]);
        }
        add_mod2k_c(b, &lzr, &lzt, None, tmp, dirty);
        add_const_u64(b, &lzr, 1, Some(d0_sh), false, dirty);
        if tot > 256 {
            add_const_u64(b, &lzr, (tot - 256) as u64, None, true, dirty);
        }
        let p_body = b.end();
        b.play(&p_body, inv);

        b.play(&p_lzt, true);
        b.free_n(&p_extra);
        b.free_n(&lzt);
    };

    d0_step(b, false);

    // 3. Allocate u0_ext NOW (after lzt is freed!), compute U0 with full local pool, divide, uncompute U0, free u0_ext!
    {
        let u0_ext = b.alloc_n(w + guard);
        let u0_step = |b: &mut B, inv: bool| {
            let need_p = (w + guard).saturating_sub(pool.len());
            let cap_slack = super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize);
            let p_extra = if need_p > 0 && cap_slack > 0 { b.alloc_n(need_p.min(cap_slack)) } else { vec![] };
            let mut p_u: Vec<QubitId> = Vec::with_capacity(pool.len() + p_extra.len());
            p_u.extend_from_slice(pool);
            p_u.extend_from_slice(&p_extra);
            b.begin();
            if !tm1.is_empty() && use_signed {
                let s_u = 256 - w - guard;
                if tm1.len() < r_reg.len() {
                    top_prod_acc_signed_zero_out(b, &u0_ext, r_reg, tm1, s_u, false, c0, h, &p_u, dirty);
                } else {
                    top_prod_acc_signed_zero_out(b, &u0_ext, tm1, r_reg, s_u, false, c0, h, &p_u, dirty);
                }
                for &q in &u0_ext { b.x(q); }
            } else {
                for (i, &q) in u0_ext.iter().enumerate() {
                    if !tm1.is_empty() && !use_signed && i < 5 && ((bias >> i) & 1) == 1 { continue; }
                    b.x(q);
                }
                if !tm1.is_empty() {
                    let s_u = 256 - w - guard;
                    top_prod_acc(b, &u0_ext, r_reg, tm1, s_u, true, c0, h, &p_u, dirty);
                }
            }
            let prep_u = b.end();
            b.play(&prep_u, inv);
            b.free_n(&p_extra);
        };
        u0_step(b, false);

        let drop_g = 0usize;
        let dl = w + guard - drop_g;
        let qbits = q0_out.len();
        let use_barrel_nr = qbits >= 4 && (dl + qbits) >= 32 && pool.len() >= qbits + 4;
        let use_nr = !use_barrel_nr && (b.live as usize + 4) <= super::lehmer_pl::lehmer_q_cap();
        if use_barrel_nr {
            let u_hi = &pool[..qbits];
            let div_pool = &pool[qbits..];
            let mut rem_full: Vec<QubitId> = Vec::with_capacity(dl + qbits);
            rem_full.extend_from_slice(&u0_ext[drop_g..]);
            rem_full.extend_from_slice(u_hi);
            let rem_ok = gate.is_none();
            let wq = match gate {
                None => WriteQ::Always,
                Some(g) => WriteQ::IfCtrl(g),
            };
            barrel_rot(b, &rem_full, &lzr, false);
            let r_div = rec_div_ungated_nr(b, &rem_full, &d0_ext[drop_g..], q0_out, wq, rem_ok, c0, h, div_pool, dirty);
            let r_rem = rec_div_ungated_nr(b, &rem_full, &d0_ext[drop_g..], q0_out, WriteQ::Never, rem_ok, c0, h, div_pool, dirty);
            if !erase {
                b.play(&r_div, false);
                b.play(&r_rem, true);
            } else {
                b.play(&r_rem, false);
                b.play(&r_div, true);
            }
            barrel_rot(b, &rem_full, &lzr, true);
        } else if use_nr {
            let u_hi = b.alloc_n(2);
            let active = b.alloc();
            let prev_neg = b.alloc();
            div_shifted_u0_by_d0(
                b, &u0_ext[drop_g..], &u_hi, &d0_ext[drop_g..], &lzr, q0_out,
                gate, erase, active, tmp, prev_neg, c0, h, pool, dirty,
            );
            b.free(prev_neg);
            b.free(active);
            b.free_n(&u_hi);
        } else {
            let u_hi = b.alloc_n(1);
            let active = b.alloc();
            let mut rem: Vec<QubitId> = Vec::with_capacity(w + guard - drop_g + 1);
            rem.extend_from_slice(&u0_ext[drop_g..]);
            rem.extend_from_slice(&u_hi);
            let r_div = rec_div_shifted_restoring(b, &rem, &d0_ext[drop_g..], &lzr, q0_out, gate, true, active, tmp, c0, h, pool, dirty);
            let r_rem = rec_div_shifted_restoring(b, &rem, &d0_ext[drop_g..], &lzr, q0_out, gate, false, active, tmp, c0, h, pool, dirty);
            if !erase {
                b.play(&r_div, false);
                b.play(&r_rem, true);
            } else {
                b.play(&r_rem, false);
                b.play(&r_div, true);
            }
            b.free(active);
            b.free_n(&u_hi);
        }

        u0_step(b, true);
        b.free_n(&u0_ext);
    }

    // 4. Uncompute D0, sh0 -> lzr, then lzr!
    d0_step(b, true);
    b.allow_rec_free = prev_allow;
    b.play(&prep_lzr, true);

    b.free(tmp);
    b.free_n(&d0_ext);
    b.free(d0_sh);
    b.free_n(&lzr);
}

/// Core shared helper for Tucked-`q0` `TopSlice` (`b_step in 1..=2`, `ti = tprev + b_step`, `tprev >= q0_bits`, `q0_bits >= 6`):
/// Tucks `q0[b_step+1..q0_bits]` into `tj`'s guaranteed-`|0>` leading zeros `tj[tprev - 1 .. tprev + b_step - q0_bits]`
/// while `u0_ext(w+2)` and `d0_ext(w+2)` coexist -> `-12..14 Q` below untucked `step0_predict_q0`!
/// Exact mathematical identity: whenever `q0 >= 2^{lzt + b_step + 1}` (`u0 << m >= 2^{b_step + 1} * d0`),
/// `q0 * t_j >= 2^{tprev + b_step} = 2^{ti}` so `step0_ok == 0` is guaranteed; gating division on
/// `fits_tuck = gate & [u0 << (m - min(m, b_step)) < 2 * d0]` produces `q0 = 0` on those shots and bit-exact
/// `q0 = floor((u0 << (m + lzt)) / d0) < 2^{lzt + b_step + 1}` on all `step0_ok == 1` shots!
fn step0_predict_q0_tucked_core(
    b: &mut B,
    r_reg: &[QubitId], // len a_len = 256 - tprev
    tm1: &[QubitId],   // len tprev
    tj: &[QubitId],    // len tprev
    b_step: usize,
    w: usize,
    q0_bits: usize,
    q0_in: Option<Vec<QubitId>>, // None on forward alloc, Some(q0_full) on erase!
    gate: Option<QubitId>,       // None on forward alloc, Some(!step0_ok) on erase!
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) -> Vec<QubitId> {
    use super::mask::ge_const;
    let erase = q0_in.is_some();
    let a_len = r_reg.len();
    let b_len = tj.len();
    assert!(b_step == 1 || b_step == 2, "step0_predict_q0_tucked: requires b_step in 1..=2");
    assert_eq!(a_len + b_len, 256, "step0_predict_q0_tucked: requires tprev >= 1 (tot == 256)");
    assert!(q0_bits >= 6 && b_len >= q0_bits, "step0_predict_q0_tucked: invalid q0_bits/tprev");
    let guard = 2usize;
    let wg = w + guard;
    let cap = super::lehmer_pl::lehmer_q_cap();
    let n_low = b_step + 1;
    let n_tuck = q0_bits - n_low;

    let (q0_low, mut q0_hi_opt) = match q0_in {
        None => (b.alloc_n(n_low), None),
        Some(mut qf) => {
            assert_eq!(qf.len(), q0_bits);
            let hi = qf.split_off(n_low);
            (qf, Some(hi))
        }
    };

    let lzr = b.alloc_n(5); // holds lzr_orig, then m = lzr_orig + d0_sh, then m_ex = m - m_nz!
    let lzt = b.alloc_n(5); // holds lzt_orig (stayed live across d0_step -> 0 recompute!), then sh0_eff = lzt + m_nz!
    let d0_sh = b.alloc();
    let d0_ext = b.alloc_n(wg);
    let tmp = b.alloc();

    let sr = a_len.min(w + 28);
    let st = b_len.min(w + 28);
    let r_top = &r_reg[a_len - sr..];
    let tj_top = &tj[b_len - st..];
    let lzr_max = 26usize.min(sr.saturating_sub(1));
    let lzt_max = 26usize.min(st.saturating_sub(1));

    // 1. Compute lzr and lzt FIRST while d0_ext is guaranteed |0> (free pool!)
    b.begin();
    clz_probe_pool(b, r_top, &lzr, lzr_max, None, tmp, &d0_ext, dirty);
    clz_probe_pool(b, tj_top, &lzt, lzt_max, None, tmp, &d0_ext, dirty);
    let prep_lz = b.end();
    b.play(&prep_lz, false);

    // 2. Compute left-aligned d0_ext and m = lzr_orig + d0_sh in lzr (keeping lzt separate!)
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;
    let d0_step = |b: &mut B, inv: bool| {
        let cap_slack = cap.saturating_sub(b.live as usize);
        let p_extra = if cap_slack > 0 { b.alloc_n(wg.min(cap_slack)) } else { vec![] };
        let s_d = (sr + st).saturating_sub(wg);
        b.begin();
        barrel_rot(b, r_top, &lzr, false);
        barrel_rot(b, tj_top, &lzt, false);
        top_prod_acc_signed_zero_out(b, &d0_ext, r_top, tj_top, s_d, false, c0, h, &p_extra, dirty);
        barrel_rot(b, tj_top, &lzt, true);
        barrel_rot(b, r_top, &lzr, true);
        let top_i = wg - 1;
        b.x(d0_ext[top_i]);
        b.cx(d0_ext[top_i], d0_sh);
        b.x(d0_ext[top_i]);
        for j in (1..wg).rev() {
            cswap_regs(b, d0_sh, &[d0_ext[j]], &[d0_ext[j - 1]]);
        }
        add_const_u64(b, &lzr, 1, Some(d0_sh), false, dirty);
        let body = b.end();
        b.play(&body, inv);
        b.free_n(&p_extra);
    };

    d0_step(b, false);

    // 2b. On ERASE pass: re-tuck q0_hi into tj[b_len-1..] (gated on gate) and FREE q0_hi BEFORE allocating u0_ext!
    if let Some(q0_hi) = q0_hi_opt.take() {
        let ge_chain = b.alloc_n(5);
        let do_sw_opt = gate.map(|_| b.alloc());
        for m in n_low..q0_bits {
            let slot_idx = b_len + b_step - m;
            ge_const(b, &lzt, (m - b_step) as isize, tmp, &ge_chain);
            if let (Some(g), Some(dsw)) = (gate, do_sw_opt) {
                b.and_c(g, tmp, dsw);
                cswap_regs(b, dsw, &[tj[slot_idx]], &[q0_hi[m - n_low]]);
                b.and_u(g, tmp, dsw);
            } else {
                cswap_regs(b, tmp, &[tj[slot_idx]], &[q0_hi[m - n_low]]);
            }
            ge_const(b, &lzt, (m - b_step) as isize, tmp, &ge_chain);
        }
        if let Some(dsw) = do_sw_opt { b.free(dsw); }
        b.free_n(&ge_chain);
        b.free_n(&q0_hi);
    }

    // 3. Allocate u0_ext (disjoint from q0_hi!), compute u0, compute fits_tuck, run tucked div_shifted, free u0_ext!
    let mut q_tuck: Vec<QubitId> = Vec::with_capacity(q0_bits);
    q_tuck.extend_from_slice(&q0_low);
    for k in n_low..q0_bits {
        q_tuck.push(tj[b_len + b_step - k]);
    }
    {
        let u0_ext = b.alloc_n(wg);
        let u0_step = |b: &mut B, inv: bool| {
            let cap_slack = cap.saturating_sub(b.live as usize);
            let p_extra = if cap_slack > 0 { b.alloc_n(wg.min(cap_slack)) } else { vec![] };
            let s_u = 256 - wg;
            b.begin();
            if tm1.len() < r_reg.len() {
                top_prod_acc_signed_zero_out(b, &u0_ext, r_reg, tm1, s_u, false, c0, h, &p_extra, dirty);
            } else {
                top_prod_acc_signed_zero_out(b, &u0_ext, tm1, r_reg, s_u, false, c0, h, &p_extra, dirty);
            }
            for &q in &u0_ext { b.x(q); }
            let prep_u = b.end();
            b.play(&prep_u, inv);
            b.free_n(&p_extra);
        };
        u0_step(b, false);

        let m_nz = b.alloc();
        let m_ge2 = if b_step == 2 { Some(b.alloc()) } else { None };
        let fits_tuck = b.alloc();
        // Restoring shifted div is BOTH -2 Q narrower AND ~3.9k-6.5k T faster than gated NR until pool >= 20!
        let use_nr = (b.live as usize + 24) <= cap && !super::lehmer_pl::lehmer_no_pool();
        let (u_hi, active, prev_neg) = if use_nr {
            (b.alloc_n(2), b.alloc(), Some(b.alloc()))
        } else {
            (b.alloc_n(1), b.alloc(), None)
        };

        let p_div = b.alloc_n(cap.saturating_sub(b.live as usize).min(64));

        // Zero-extra-Q lzu = clz(u0_ext) reusing idle wires BEFORE shift/div (with full p_div pool!)
        let (lzu_wires, lzu_max): (Vec<QubitId>, usize) = if let Some(pneg) = prev_neg {
            (vec![u_hi[0], u_hi[1], active, pneg, h], (wg - 1).min(27))
        } else if let Some(mg2) = m_ge2 {
            (vec![u_hi[0], active, h, m_nz, mg2], (wg - 1).min(27))
        } else {
            (vec![u_hi[0], active, h, m_nz], 13usize.min(wg - 1))
        };

        b.begin();
        clz_probe_pool(b, &u0_ext, &lzu_wires, lzu_max, None, c0, &p_div, dirty);
        add_const_u64(b, &lzu_wires, (b_step + 1) as u64, None, false, dirty);
        let lzu_rec = b.end();

        b.begin();
        b.play(&lzu_rec, false);
        ge_probe_pool(b, &lzu_wires, &lzr, tmp, gate, c0, &p_div, dirty);
        b.play(&lzu_rec, true);
        let now_rec = b.end();

        let mut u_rot: Vec<QubitId> = Vec::with_capacity(wg + 1);
        u_rot.extend_from_slice(&u0_ext);
        u_rot.push(u_hi[0]);

        b.begin();
        nz_probe_pool(b, &lzr, m_nz, None, &p_div, dirty);
        if let Some(mg2) = m_ge2 {
            nz_probe_pool(b, &lzr[1..], mg2, None, &p_div, dirty);
        }
        add_const_1_pool(b, &lzr, Some(m_nz), true, &p_div, dirty);
        add_const_1_pool(b, &lzt, Some(m_nz), false, &p_div, dirty);
        if let Some(mg2) = m_ge2 {
            add_const_1_pool(b, &lzr, Some(mg2), true, &p_div, dirty);
            add_const_1_pool(b, &lzt, Some(mg2), false, &p_div, dirty);
        }
        barrel_rot(b, &u_rot, &lzr, false);
        let shift_rec = b.end();

        let run_div = |b: &mut B, g_tmp: QubitId, div_pool: &[QubitId]| {
            if let Some(pneg) = prev_neg {
                let mut rem: Vec<QubitId> = Vec::with_capacity(wg + 2);
                rem.extend_from_slice(&u0_ext);
                rem.extend_from_slice(&u_hi);
                let r_div = rec_div_shifted_nr_ex(
                    b, &rem, &d0_ext, &lzt, &q_tuck, Some(fits_tuck),
                    WriteQ::Always, true, active, g_tmp, pneg, c0, h, div_pool, dirty,
                );
                let r_rem = rec_div_shifted_nr_ex(
                    b, &rem, &d0_ext, &lzt, &q_tuck, Some(fits_tuck),
                    WriteQ::Never, true, active, g_tmp, pneg, c0, h, div_pool, dirty,
                );
                if !erase {
                    b.play(&r_div, false);
                    b.play(&r_rem, true);
                } else {
                    b.play(&r_rem, false);
                    b.play(&r_div, true);
                }
            } else {
                let mut rem: Vec<QubitId> = Vec::with_capacity(wg + 1);
                rem.extend_from_slice(&u0_ext);
                rem.extend_from_slice(&u_hi);
                let r_div = rec_div_shifted_restoring(
                    b, &rem, &d0_ext, &lzt, &q_tuck, Some(fits_tuck), true, active, g_tmp, c0, h, div_pool, dirty,
                );
                let r_rem = rec_div_shifted_restoring(
                    b, &rem, &d0_ext, &lzt, &q_tuck, Some(fits_tuck), false, active, g_tmp, c0, h, div_pool, dirty,
                );
                if !erase {
                    b.play(&r_div, false);
                    b.play(&r_rem, true);
                } else {
                    b.play(&r_rem, false);
                    b.play(&r_div, true);
                }
            }
        };

        if !p_div.is_empty() {
            // Fast single-shift path: keep tmp = no_wrap live across r_div/r_rem using p_div[0] as g_tmp!
            // Cuts now_rec (clz) 4x -> 2x AND shift_rec (barrel_rot) 6x -> 2x!
            b.play(&now_rec, false);
            b.play(&shift_rec, false);
            ge_probe_pool(b, &u_rot[1..wg + 1], &d0_ext, fits_tuck, Some(tmp), c0, &p_div, dirty);
            b.cx(tmp, fits_tuck);
            run_div(b, p_div[0], &p_div[1..]);
            b.cx(tmp, fits_tuck);
            ge_probe_pool(b, &u_rot[1..wg + 1], &d0_ext, fits_tuck, Some(tmp), c0, &p_div, dirty);
            b.play(&shift_rec, true);
            b.play(&now_rec, true);
        } else {
            let toggle_fits = |b: &mut B| {
                b.play(&now_rec, false);
                b.play(&shift_rec, false);
                ge_probe_pool(b, &u_rot[1..wg + 1], &d0_ext, fits_tuck, Some(tmp), c0, &[], dirty);
                b.cx(tmp, fits_tuck);
                b.play(&shift_rec, true);
                b.play(&now_rec, true);
            };
            toggle_fits(b);
            b.play(&shift_rec, false);
            run_div(b, tmp, &[]);
            b.play(&shift_rec, true);
            toggle_fits(b);
        }
        b.free_n(&p_div);

        if let Some(pneg) = prev_neg { b.free(pneg); }
        b.free(active);
        b.free_n(&u_hi);
        b.free(fits_tuck);
        if let Some(mg2) = m_ge2 { b.free(mg2); }
        b.free(m_nz);

        u0_step(b, true);
        b.free_n(&u0_ext);
    }

    // 4. On FORWARD pass: u0_ext is FREED! Allocate q0_hi, untuck from tj[b_len-1..] using live lzt -> tj restored!
    let q0_out = if !erase {
        let q0_hi = b.alloc_n(n_tuck);
        let ge_chain = b.alloc_n(5);
        for m in n_low..q0_bits {
            let slot_idx = b_len + b_step - m;
            ge_const(b, &lzt, (m - b_step) as isize, tmp, &ge_chain);
            cswap_regs(b, tmp, &[tj[slot_idx]], &[q0_hi[m - n_low]]);
            ge_const(b, &lzt, (m - b_step) as isize, tmp, &ge_chain);
        }
        b.free_n(&ge_chain);
        let mut qf = Vec::with_capacity(q0_bits);
        qf.extend_from_slice(&q0_low);
        qf.extend_from_slice(&q0_hi);
        qf
    } else {
        b.free_n(&q0_low);
        vec![]
    };

    // 5. Uncompute d0_ext, m -> lzr, and (lzr, lzt)!
    d0_step(b, true);
    b.allow_rec_free = prev_allow;
    b.play(&prep_lz, true);

    b.free(tmp);
    b.free_n(&d0_ext);
    b.free(d0_sh);
    b.free_n(&lzt);
    b.free_n(&lzr);
    q0_out
}

/// Forward Tucked-`q0` `TopSlice` (`b_step in 1..=2`): allocates and returns `q0_out(q0_bits)`.
pub fn step0_predict_q0_tucked_alloc_b(
    b: &mut B,
    r_reg: &[QubitId],
    tm1: &[QubitId],
    tj: &[QubitId],
    b_step: usize,
    w: usize,
    q0_bits: usize,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) -> Vec<QubitId> {
    step0_predict_q0_tucked_core(b, r_reg, tm1, tj, b_step, w, q0_bits, None, None, c0, h, dirty)
}

/// Reverse/Erase Tucked-`q0` `TopSlice` (`b_step in 1..=2`): erases `q0_in` on `gate == 1` shots and frees `q0_in`.
pub fn step0_predict_q0_tucked_erase_b(
    b: &mut B,
    r_reg: &[QubitId],
    tm1: &[QubitId],
    tj: &[QubitId],
    b_step: usize,
    w: usize,
    q0_in: Vec<QubitId>,
    gate: QubitId,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let q0_bits = q0_in.len();
    let _ = step0_predict_q0_tucked_core(b, r_reg, tm1, tj, b_step, w, q0_bits, Some(q0_in), Some(gate), c0, h, dirty);
}

/// Forward Tucked-`q0` `TopSlice` (`B == 1`): allocates and returns `q0_out(q0_bits)` with peak `-14 Q` below untucked `step0_predict_q0`!
pub fn step0_predict_q0_tucked_alloc(
    b: &mut B,
    r_reg: &[QubitId],
    tm1: &[QubitId],
    tj: &[QubitId],
    w: usize,
    q0_bits: usize,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) -> Vec<QubitId> {
    step0_predict_q0_tucked_core(b, r_reg, tm1, tj, 1, w, q0_bits, None, None, c0, h, dirty)
}

/// Reverse/Erase Tucked-`q0` `TopSlice` (`B == 1`): erases `q0_in` on `gate == 1` shots (must be `|0>` on `gate == 0`) and frees `q0_in`!
pub fn step0_predict_q0_tucked_erase(
    b: &mut B,
    r_reg: &[QubitId],
    tm1: &[QubitId],
    tj: &[QubitId],
    w: usize,
    q0_in: Vec<QubitId>,
    gate: QubitId,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let q0_bits = q0_in.len();
    let _ = step0_predict_q0_tucked_core(b, r_reg, tm1, tj, 1, w, q0_bits, Some(q0_in), Some(gate), c0, h, dirty);
}

/// Core in-place check `ok_out ^= [q0 != 0] & [tm1 + q0 * tj < 2^{ti}]` using 5-bit `ovf_cnt(5)` + unique-msb `hi_ovf` in `h`!
/// Exact for all `q0.len() <= 32` (since carry sum into `ovf_cnt` is strictly `< q0.len() <= 31 < 32`), saving 1 Q AND `add_const_u64`!
fn check_t_next0_fits_inplace_core(
    b: &mut B,
    tm1: &[QubitId],
    y_ovf: &[QubitId], // len ti - tm1.len(), clean |0> on entry/exit!
    tj: &[QubitId],
    q0: &[QubitId],
    ti: usize,
    ok_out: QubitId,
    extra_ctrl: Option<QubitId>,
    ovf_cnt: &[QubitId], // len 5, clean |0>
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let tprev = tm1.len();
    assert_eq!(y_ovf.len(), ti - tprev);
    assert_eq!(ovf_cnt.len(), 5);
    assert!(q0.len() <= 32);
    let keep = if tprev >= 112 { 24usize } else { 28usize };
    let sh = tprev.saturating_sub(keep);
    let acc_len = ti - sh;
    let tj_sl = if sh < tj.len() { &tj[sh..] } else { &tj[..0] };
    let tm1_sl = if sh < tm1.len() { &tm1[sh..] } else { &tm1[..0] };

    let mut acc = Vec::with_capacity(acc_len + 5);
    acc.extend_from_slice(tm1_sl);
    acc.extend_from_slice(y_ovf);
    acc.extend_from_slice(ovf_cnt);

    // Compute hi_ovf = [msb(q0[k_min..]) + msb(tj_sl[cut_min..]) >= n_k] in O(n) via lin_hi, clz_hi (2*lz_w+1 wires),
    // or split-clz_hi (9 wires for 16 <= n_k <= 24!).
    // When pool is tight, run hi_rec BEFORE `rec` using idle ovf_cnt(5) + y_ovf(B) + h(1) + pool[1..],
    // storing hi_ovf in pool[0] -> keeps O(n) hi_ovf active all the way through t = 128!
    let k_min = (acc_len + 1).saturating_sub(tj_sl.len());
    let n_k = q0.len().saturating_sub(k_min);
    let cut_min = acc_len.saturating_sub(q0.len().saturating_sub(1));
    let n_t = tj_sl.len().saturating_sub(cut_min);
    let lz_w = if n_k <= 15 { 4usize } else { 5usize };
    let clz_ok_shape = n_k > 0
        && n_k == n_t
        && n_k <= 31
        && acc_len + 1 >= tj_sl.len()
        && acc_len + 1 >= q0.len()
        && k_min + n_k == q0.len()
        && cut_min + n_t == tj_sl.len();
    let clz_need = 2 * lz_w + 1; // 9 (n_k<=15) or 11 (n_k<=31) via exact !(lz_t >= ~(lz_q + delta))!
    let split_need = if n_k > 15 && n_k <= 24 { 9usize } else { usize::MAX };
    let fast_hi_need = clz_need.min(split_need);
    // Streaming n_t-wire lin_hi (reuses uncomputed tz[j] slots for qz[idx] -> HALF the qubits vs 2*n_k-1!)
    // plus multi-block streaming lin_hi (handles n_t <= 24 in as few as 8-9 wires at O(n) ~100 T vs ~3,500 T for starved clz!).
    let blocked_lin_plan = |nk: usize, nt: usize, m: usize| -> Option<Vec<usize>> {
        if nk == 0 || nt < nk || m < 4 { return None; }
        for r in 2..m {
            let rem = m - (r - 1);
            if rem < 2 { break; }
            let cap_other = rem - 1;
            let cap_last = if nt == nk { rem } else { rem - 1 };
            if cap_other == 0 || cap_last == 0 { continue; }
            if (r - 1) * cap_other + cap_last >= nk {
                let mut sizes = Vec::with_capacity(r);
                let mut left = nk;
                for bi in 0..r - 1 {
                    let sz = cap_other.min(left.saturating_sub(r - 1 - bi).max(1));
                    sizes.push(sz);
                    left -= sz;
                }
                sizes.push(left);
                return Some(sizes);
            }
        }
        None
    };
    let stream_lin_shape = n_k > 0 && n_t >= n_k && acc_len + 1 >= q0.len();
    let lin_need = if stream_lin_shape { n_t } else { n_k.saturating_sub(1) + n_t };
    let use_lin_hi_std = n_k > 0 && n_t > 0 && pool.len() >= lin_need;
    let hi_lin_before_rec = !use_lin_hi_std
        && n_k > 0
        && n_t > 0
        && !pool.is_empty()
        && (ovf_cnt.len() + y_ovf.len() + pool.len()) >= lin_need;
    let use_blk_std = !use_lin_hi_std && !hi_lin_before_rec && stream_lin_shape && blocked_lin_plan(n_k, n_t, pool.len()).is_some();
    let hi_blk_before_rec = !use_lin_hi_std
        && !hi_lin_before_rec
        && !use_blk_std
        && stream_lin_shape
        && !pool.is_empty()
        && blocked_lin_plan(n_k, n_t, ovf_cnt.len() + y_ovf.len() + pool.len()).is_some();
    let use_fast_hi_std = !use_lin_hi_std && !hi_lin_before_rec && !use_blk_std && !hi_blk_before_rec && clz_ok_shape && pool.len() >= fast_hi_need;
    let hi_before_rec = hi_lin_before_rec
        || hi_blk_before_rec
        || (!use_lin_hi_std
            && !use_blk_std
            && !use_fast_hi_std
            && clz_ok_shape
            && !pool.is_empty()
            && (ovf_cnt.len() + y_ovf.len() + pool.len()) >= fast_hi_need);

    let (hi_target, rec_pool, hi_pool): (QubitId, &[QubitId], Vec<QubitId>) = if hi_before_rec {
        let mut hp = Vec::with_capacity(ovf_cnt.len() + y_ovf.len() + pool.len());
        hp.extend_from_slice(ovf_cnt);
        hp.extend_from_slice(y_ovf);
        hp.push(h);
        hp.extend_from_slice(&pool[1..]);
        (pool[0], &pool[1..], hp)
    } else {
        (h, pool, pool.to_vec())
    };
    let use_stream_lin_hi = stream_lin_shape && hi_pool.len() >= n_t;
    let blk_plan = if !use_stream_lin_hi && stream_lin_shape {
        blocked_lin_plan(n_k, n_t, hi_pool.len())
    } else {
        None
    };
    let use_lin_hi = !use_stream_lin_hi && blk_plan.is_none() && n_k > 0 && n_t > 0 && hi_pool.len() >= n_k.saturating_sub(1) + n_t;
    let use_clz_hi = !use_stream_lin_hi && blk_plan.is_none() && !use_lin_hi && clz_ok_shape && hi_pool.len() >= clz_need;
    let use_split_clz_hi = !use_stream_lin_hi && blk_plan.is_none() && !use_lin_hi && !use_clz_hi && clz_ok_shape && n_k > 15 && n_k <= 24 && hi_pool.len() >= 9;

    b.begin();
    if use_stream_lin_hi {
        // Streaming exact O(n) lin_hi using ONLY n_t wires: compute tz[0..n_t], then walk idx=0..n_k
        // reading & uncomputing tz[j = n_t - 1 - idx] and immediately writing qz[idx] into the freed slot[j]!
        let slot = &hi_pool[..n_t];
        for j in 0..n_t {
            let bit = tj_sl[tj_sl.len() - 1 - j];
            b.x(bit);
            if j == 0 {
                b.cx(bit, slot[0]);
            } else {
                b.and_c(slot[j - 1], bit, slot[j]);
            }
            b.x(bit);
        }
        for idx in 0..n_k {
            let k = q0.len() - 1 - idx;
            let j = n_t - 1 - idx;
            debug_assert_eq!(j, tj_sl.len() - 1 - acc_len.saturating_sub(k));
            if idx == 0 {
                b.x(slot[j]);
                b.ccx(q0[k], slot[j], hi_target);
                b.x(slot[j]);
            } else {
                b.and_c(q0[k], slot[j + 1], c0);
                b.x(slot[j]);
                b.ccx(c0, slot[j], hi_target);
                b.x(slot[j]);
                b.and_u(q0[k], slot[j + 1], c0);
            }
            // Uncompute tz[j] -> slot[j] returns to |0>
            let tbit = tj_sl[tj_sl.len() - 1 - j];
            b.x(tbit);
            if j == 0 {
                b.cx(tbit, slot[0]);
            } else {
                b.and_u(slot[j - 1], tbit, slot[j]);
            }
            b.x(tbit);
            // Write qz[idx] into freed slot[j] if needed by idx + 1
            if idx + 1 < n_k {
                b.x(q0[k]);
                if idx == 0 {
                    b.cx(q0[k], slot[j]);
                } else {
                    b.and_c(slot[j + 1], q0[k], slot[j]);
                }
                b.x(q0[k]);
            }
        }
        for j in (0..n_t - n_k).rev() {
            let tbit = tj_sl[tj_sl.len() - 1 - j];
            b.x(tbit);
            if j == 0 {
                b.cx(tbit, slot[0]);
            } else {
                b.and_u(slot[j - 1], tbit, slot[j]);
            }
            b.x(tbit);
        }
        for idx in (0..n_k.saturating_sub(1)).rev() {
            let k = q0.len() - 1 - idx;
            let j = n_t - 1 - idx;
            b.x(q0[k]);
            if idx == 0 {
                b.cx(q0[k], slot[j]);
            } else {
                b.and_u(slot[j + 1], q0[k], slot[j]);
            }
            b.x(q0[k]);
        }
    } else if let Some(ref sizes) = blk_plan {
        // Multi-block streaming exact O(n) lin_hi using R-1 qz checkpoints + slot wires (handles n_t<=24 in 9 wires at ~130 T!).
        let r_cnt = sizes.len();
        let qz_chk = &hi_pool[..r_cnt - 1];
        let rem = &hi_pool[r_cnt - 1..];
        let mut ranges: Vec<(usize, usize)> = Vec::with_capacity(r_cnt);
        let mut pos = 0usize;
        for &sz in sizes {
            ranges.push((pos, pos + sz));
            pos += sz;
        }
        for (r, &(idx_lo, idx_hi)) in ranges.iter().enumerate() {
            let sz = idx_hi - idx_lo;
            let j_lo = n_t - idx_hi;
            let need_tz_base = j_lo > 0;
            let (tz_base_opt, slot): (Option<QubitId>, &[QubitId]) = if need_tz_base {
                (Some(rem[0]), &rem[1..1 + sz])
            } else {
                (None, &rem[..sz])
            };
            if let Some(tz_base) = tz_base_opt {
                let tz_pool = &rem[1..];
                nz_probe_pool(b, &tj_sl[tj_sl.len() - j_lo..], tz_base, None, tz_pool, dirty);
                b.x(tz_base);
            }
            for u in 0..sz {
                let j = j_lo + u;
                let tbit = tj_sl[tj_sl.len() - 1 - j];
                b.x(tbit);
                if u == 0 {
                    if let Some(tz_base) = tz_base_opt {
                        b.and_c(tz_base, tbit, slot[0]);
                    } else {
                        b.cx(tbit, slot[0]);
                    }
                } else {
                    b.and_c(slot[u - 1], tbit, slot[u]);
                }
                b.x(tbit);
            }
            for step in 0..sz {
                let idx = idx_lo + step;
                let u = sz - 1 - step;
                let k = q0.len() - 1 - idx;
                let j = j_lo + u;
                debug_assert_eq!(j, tj_sl.len() - 1 - acc_len.saturating_sub(k));
                if step == 0 && r == 0 {
                    b.x(slot[u]);
                    b.ccx(q0[k], slot[u], hi_target);
                    b.x(slot[u]);
                } else {
                    let qz_prev = if step == 0 { qz_chk[r - 1] } else { slot[u + 1] };
                    b.and_c(q0[k], qz_prev, c0);
                    b.x(slot[u]);
                    b.ccx(c0, slot[u], hi_target);
                    b.x(slot[u]);
                    b.and_u(q0[k], qz_prev, c0);
                }
                // Uncompute tz[j] -> slot[u] returns to |0>
                let tbit = tj_sl[tj_sl.len() - 1 - j];
                b.x(tbit);
                if u == 0 {
                    if let Some(tz_base) = tz_base_opt {
                        b.and_u(tz_base, tbit, slot[0]);
                    } else {
                        b.cx(tbit, slot[0]);
                    }
                } else {
                    b.and_u(slot[u - 1], tbit, slot[u]);
                }
                b.x(tbit);
                // Write qz[idx] into freed slot[u] if needed by next step or qz_chk[r]
                if step + 1 < sz || r + 1 < r_cnt {
                    b.x(q0[k]);
                    if step == 0 && r == 0 {
                        b.cx(q0[k], slot[u]);
                    } else {
                        let qz_prev = if step == 0 { qz_chk[r - 1] } else { slot[u + 1] };
                        b.and_c(qz_prev, q0[k], slot[u]);
                    }
                    b.x(q0[k]);
                }
            }
            if r + 1 < r_cnt {
                b.cx(slot[0], qz_chk[r]);
            }
            for step in (0..sz).rev() {
                if !(step + 1 < sz || r + 1 < r_cnt) { continue; }
                let idx = idx_lo + step;
                let u = sz - 1 - step;
                let k = q0.len() - 1 - idx;
                b.x(q0[k]);
                if step == 0 && r == 0 {
                    b.cx(q0[k], slot[u]);
                } else {
                    let qz_prev = if step == 0 { qz_chk[r - 1] } else { slot[u + 1] };
                    b.and_u(qz_prev, q0[k], slot[u]);
                }
                b.x(q0[k]);
            }
            if let Some(tz_base) = tz_base_opt {
                let tz_pool = &rem[1..];
                b.x(tz_base);
                nz_probe_pool(b, &tj_sl[tj_sl.len() - j_lo..], tz_base, None, tz_pool, dirty);
            }
        }
        // Uncompute qz_chk[0..r_cnt-1] in reverse using idle `rem`!
        for r in (0..r_cnt - 1).rev() {
            let (idx_lo, idx_hi) = ranges[r];
            let q_lo = q0.len() - idx_hi;
            let q_hi = q0.len() - idx_lo;
            if r == 0 {
                b.x(qz_chk[0]);
                nz_probe_pool(b, &q0[q_lo..q_hi], qz_chk[0], None, rem, dirty);
            } else {
                b.cx(qz_chk[r - 1], qz_chk[r]);
                nz_probe_pool(b, &q0[q_lo..q_hi], qz_chk[r], Some(qz_chk[r - 1]), rem, dirty);
            }
        }
    } else if use_lin_hi {
        let qz_len = n_k - 1;
        let qz = &hi_pool[..qz_len];
        let tz = &hi_pool[qz_len..qz_len + n_t];
        // qz[idx] = [q0[q0.len() - 1 - idx ..] == 0] for idx = 0..qz_len
        for idx in 0..qz_len {
            let bit = q0[q0.len() - 1 - idx];
            b.x(bit);
            if idx == 0 {
                b.cx(bit, qz[0]);
            } else {
                b.and_c(qz[idx - 1], bit, qz[idx]);
            }
            b.x(bit);
        }
        // tz[j] = [tj_sl[tj_sl.len() - 1 - j ..] == 0] for j = 0..n_t
        for j in 0..n_t {
            let bit = tj_sl[tj_sl.len() - 1 - j];
            b.x(bit);
            if j == 0 {
                b.cx(bit, tz[0]);
            } else {
                b.and_c(tz[j - 1], bit, tz[j]);
            }
            b.x(bit);
        }
        for idx in 0..n_k {
            let k = q0.len() - 1 - idx;
            let cut = acc_len.saturating_sub(k);
            let tj_z = tz[tj_sl.len() - 1 - cut];
            if idx == 0 {
                b.x(tj_z);
                b.ccx(q0[k], tj_z, hi_target);
                b.x(tj_z);
            } else {
                b.and_c(q0[k], qz[idx - 1], c0);
                b.x(tj_z);
                b.ccx(c0, tj_z, hi_target);
                b.x(tj_z);
                b.and_u(q0[k], qz[idx - 1], c0);
            }
        }
        for j in (0..n_t).rev() {
            let bit = tj_sl[tj_sl.len() - 1 - j];
            b.x(bit);
            if j == 0 {
                b.cx(bit, tz[0]);
            } else {
                b.and_u(tz[j - 1], bit, tz[j]);
            }
            b.x(bit);
        }
        for idx in (0..qz_len).rev() {
            let bit = q0[q0.len() - 1 - idx];
            b.x(bit);
            if idx == 0 {
                b.cx(bit, qz[0]);
            } else {
                b.and_u(qz[idx - 1], bit, qz[idx]);
            }
            b.x(bit);
        }
    } else if use_clz_hi {
        // Exact O(n) clz-complement hi_ovf using only 2*lz_w+1 wires (9 for n_k<=15, 11 for n_k<=31!):
        // Let M = 2^{lz_w} - 1, delta = M - n_k. Then ~(lz_q + delta) = n_k - lz_q in [0..n_k], so:
        //   hi_ovf = [lz_q + lz_t < n_k] = ![lz_t >= ~(lz_q + delta)]!
        // When either slice is 0, its capped clz equals n_k => lz_t >= n_k - lz_q holds => hi_ovf = 0 automatically!
        let lz_q = &hi_pool[0..lz_w];
        let lz_t = &hi_pool[lz_w..2 * lz_w];
        let clz_tmp = hi_pool[2 * lz_w];
        let clz_p = &hi_pool[2 * lz_w + 1..];
        let mut p_lq: Vec<QubitId> = Vec::with_capacity(clz_p.len() + lz_w + 1);
        p_lq.extend_from_slice(clz_p);
        p_lq.extend_from_slice(lz_t);
        p_lq.push(c0);
        let mut p_lt: Vec<QubitId> = Vec::with_capacity(clz_p.len() + 1);
        p_lt.extend_from_slice(clz_p);
        p_lt.push(c0);
        let delta = ((1usize << lz_w) - 1) - n_k;

        b.begin();
        clz_probe_pool(b, &q0[k_min..], lz_q, n_k, None, clz_tmp, &p_lq, dirty);
        clz_probe_pool(b, &tj_sl[cut_min..], lz_t, n_t, None, clz_tmp, &p_lt, dirty);
        if delta > 0 {
            add_const_u64(b, lz_q, delta as u64, None, false, dirty);
        }
        for &q in lz_q { b.x(q); }
        let clz_rec = b.end();

        b.play(&clz_rec, false);
        let mut ge_p: Vec<QubitId> = Vec::with_capacity(clz_p.len() + 1);
        ge_p.push(clz_tmp);
        ge_p.extend_from_slice(clz_p);
        b.x(hi_target);
        ge_probe_pool(b, lz_t, lz_q, hi_target, None, c0, &ge_p, dirty);
        b.play(&clz_rec, true);
    } else if use_split_clz_hi {
        // Exact 9-wire O(n) split clz_hi for 16 <= n_k <= 24:
        // Top n_top = n_k - 15 bits checked directly; low 15 bits (lz_w = 4, delta = 0!) checked via !(lz_t >= ~lz_q) gated on q0[k_split..] == 0!
        let n_top = n_k - 15;
        let k_split = q0.len() - n_top; // == k_min + 15
        let cut_split = cut_min + n_top; // == acc_len - (k_split - 1), tj_sl[cut_split..].len() == 15!
        for k in k_split..q0.len() {
            let cut = acc_len.saturating_sub(k);
            let n_hi = q0.len() - 1 - k;
            if n_hi == 0 {
                nz_probe_pool(b, &tj_sl[cut..], hi_target, Some(q0[k]), &hi_pool, dirty);
            } else if n_hi == 1 {
                b.x(q0[k + 1]);
                b.and_c(q0[k], q0[k + 1], c0);
                nz_probe_pool(b, &tj_sl[cut..], hi_target, Some(c0), &hi_pool, dirty);
                b.and_u(q0[k], q0[k + 1], c0);
                b.x(q0[k + 1]);
            } else {
                let mut ctrls = Vec::with_capacity(n_hi + 1);
                ctrls.push(q0[k]);
                for &qhi in &q0[k + 1..] { b.x(qhi); ctrls.push(qhi); }
                mcx_pool(b, &ctrls, c0, &hi_pool, dirty);
                for &qhi in &q0[k + 1..] { b.x(qhi); }
                nz_probe_pool(b, &tj_sl[cut..], hi_target, Some(c0), &hi_pool, dirty);
                for &qhi in &q0[k + 1..] { b.x(qhi); }
                mcx_pool(b, &ctrls, c0, &hi_pool, dirty);
                for &qhi in &q0[k + 1..] { b.x(qhi); }
            }
        }
        let lz_q = &hi_pool[0..4];
        let lz_t = &hi_pool[4..8];
        let clz_tmp = hi_pool[8];
        let clz_p = &hi_pool[9..];
        let mut p_lq: Vec<QubitId> = Vec::with_capacity(clz_p.len() + 5);
        p_lq.extend_from_slice(clz_p);
        p_lq.extend_from_slice(lz_t);
        p_lq.push(c0);
        let mut p_lt: Vec<QubitId> = Vec::with_capacity(clz_p.len() + 1);
        p_lt.extend_from_slice(clz_p);
        p_lt.push(c0);

        b.begin();
        clz_probe_pool(b, &q0[k_min..k_split], lz_q, 15, None, clz_tmp, &p_lq, dirty);
        clz_probe_pool(b, &tj_sl[cut_split..], lz_t, 15, None, clz_tmp, &p_lt, dirty);
        for &q in lz_q { b.x(q); }
        ge_probe_pool(b, lz_t, lz_q, clz_tmp, None, c0, clz_p, dirty);
        b.x(clz_tmp); // clz_tmp == [lz_q + lz_t < 15]
        let clz_rec = b.end();

        b.play(&clz_rec, false);
        let mut ctrls = Vec::with_capacity(n_top + 1);
        ctrls.push(clz_tmp);
        for &qhi in &q0[k_split..] { b.x(qhi); ctrls.push(qhi); }
        mcx_pool(b, &ctrls, hi_target, &p_lt, dirty);
        for &qhi in &q0[k_split..] { b.x(qhi); }
        b.play(&clz_rec, true);
    } else {
        for k in 0..q0.len() {
            let cut = acc_len.saturating_sub(k);
            if cut < tj_sl.len() {
                let n_hi = q0.len() - 1 - k;
                if n_hi == 0 {
                    nz_probe_pool(b, &tj_sl[cut..], hi_target, Some(q0[k]), &hi_pool, dirty);
                } else if n_hi == 1 {
                    b.x(q0[k + 1]);
                    b.and_c(q0[k], q0[k + 1], c0);
                    nz_probe_pool(b, &tj_sl[cut..], hi_target, Some(c0), &hi_pool, dirty);
                    b.and_u(q0[k], q0[k + 1], c0);
                    b.x(q0[k + 1]);
                } else {
                    let mut ctrls = Vec::with_capacity(n_hi + 1);
                    ctrls.push(q0[k]);
                    for &qhi in &q0[k + 1..] { b.x(qhi); ctrls.push(qhi); }
                    mcx_pool(b, &ctrls, c0, &hi_pool, dirty);
                    for &qhi in &q0[k + 1..] { b.x(qhi); }
                    nz_probe_pool(b, &tj_sl[cut..], hi_target, Some(c0), &hi_pool, dirty);
                    for &qhi in &q0[k + 1..] { b.x(qhi); }
                    mcx_pool(b, &ctrls, c0, &hi_pool, dirty);
                    for &qhi in &q0[k + 1..] { b.x(qhi); }
                }
            }
        }
    }
    let hi_rec = b.end();

    b.begin();
    add_prod_signed(b, &acc, tj_sl, q0, false, c0, h, rec_pool, dirty);
    let rec = b.end();

    if hi_before_rec {
        b.play(&hi_rec, false);
        b.play(&rec, false);
    } else {
        b.play(&rec, false);
        b.play(&hi_rec, false);
    }

    let ok_pool: Vec<QubitId> = if hi_before_rec {
        let mut p = Vec::with_capacity(rec_pool.len() + 1);
        p.extend_from_slice(rec_pool);
        p.push(h);
        p
    } else {
        rec_pool.to_vec()
    };
    nz_probe_pool(b, q0, c0, None, &ok_pool, dirty);
    b.x(hi_target);
    let mut ctrls = Vec::with_capacity(8);
    if let Some(ec) = extra_ctrl { ctrls.push(ec); }
    ctrls.push(c0);
    ctrls.push(hi_target);
    for &q in ovf_cnt { b.x(q); ctrls.push(q); }
    mcx_pool(b, &ctrls, ok_out, &ok_pool, dirty);
    for &q in ovf_cnt { b.x(q); }
    b.x(hi_target);
    nz_probe_pool(b, q0, c0, None, &ok_pool, dirty);

    if hi_before_rec {
        b.play(&rec, true);
        b.play(&hi_rec, true);
    } else {
        b.play(&hi_rec, true);
        b.play(&rec, true);
    }
}

/// Ultra-lean in-place check `ok_out ^= [q0 != 0] & [tm1 + q0 * tj < 2^{ti}]` using only 5 ancillas!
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
    let ovf_cnt = b.alloc_n(5);
    check_t_next0_fits_inplace_core(b, tm1, y_ovf, tj, q0, ti, ok_out, None, &ovf_cnt, c0, h, pool, dirty);
    b.free_n(&ovf_cnt);
}

/// Zero-overhead fused single-pass Step 0 predictor (cuts `top_prod_acc` and `div_shifted` by 2x with ZERO extra qubits vs non-fused NR!):
/// Computes `step0_ok = [tm1 + q0 * tj < 2^{ti}]` and `q0_out = step0_ok ? q0 : 0` in ONE `(D0, U0)` pass:
///   1. Forward `r_div` writes `q0_out <- q0_pred`, `rem <- rem_final`.
///   2. In-place `check_t_next0_fits_inplace_core` reuses 5 idle wires `[u_hi[0..2], active, prev_neg, tmp]` as `ovf_cnt(5)` (0 extra Q!).
///   3. Reverse `r_bwd` gates `write_q` on `!step0_ok` -> erases `q0_out` on `!step0_ok`, preserves `q0_out` on `step0_ok`, and restores `rem` on BOTH!
pub fn step0_predict_q0_fused(
    b: &mut B,
    r_reg: &[QubitId],  // len a_len = 256 - tprev
    tm1: &[QubitId],    // len tprev
    y_ovf: &[QubitId],  // len ti - tprev, clean |0> on entry/exit!
    tj: &[QubitId],     // len b_len = max(1, tprev)
    ti: usize,
    w: usize,
    q0_out: &[QubitId], // len q0_bits, |0> -> step0_ok ? q0 : 0
    step0_ok: QubitId,  // |0> -> step0_ok
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let a_len = r_reg.len();
    let b_len = tj.len();
    let tot = a_len + b_len;
    let guard = 2usize;

    let sr = a_len.min(w + 28);
    let st = b_len.min(w + 28);
    let r_top = &r_reg[a_len - sr..];
    let tj_top = &tj[b_len - st..];
    let use_signed = true;
    let bias = (w + guard) / 4 + 1;
    let drop_g = 0usize;
    let dl = w + guard - drop_g;
    let qbits = q0_out.len();

    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    let run_step4 = |b: &mut B, u0_ext: &[QubitId], d0_ext: &[QubitId], lzr: &[QubitId], tmp: QubitId, s4_pool: &[QubitId]| {
        let use_barrel_nr = qbits >= 4 && (dl + qbits) >= 32 && s4_pool.len() >= qbits + 5;
        if use_barrel_nr {
            let u_hi = &s4_pool[..qbits];
            let sh0_ok = tmp;
            let ovf_cnt = &s4_pool[qbits..qbits + 5];
            let div_pool = &s4_pool[qbits..];
            let rem_pool = &s4_pool[qbits + 5..];
            let mut rem_full: Vec<QubitId> = Vec::with_capacity(dl + qbits);
            rem_full.extend_from_slice(&u0_ext[drop_g..]);
            rem_full.extend_from_slice(u_hi);

            super::mask::ge_const(b, lzr, qbits as isize, sh0_ok, ovf_cnt);
            b.x(sh0_ok);
            barrel_rot(b, &rem_full, lzr, false);

            let mut div_pool_bwd: Vec<QubitId> = Vec::with_capacity(div_pool.len() + y_ovf.len());
            div_pool_bwd.extend_from_slice(div_pool);
            div_pool_bwd.extend_from_slice(y_ovf);
            let mut div_pool_fwd: Vec<QubitId> = Vec::with_capacity(div_pool_bwd.len() + 1);
            div_pool_fwd.extend_from_slice(&div_pool_bwd);
            div_pool_fwd.push(step0_ok);
            let r_div = rec_div_ungated_nr(b, &rem_full, &d0_ext[drop_g..], q0_out, WriteQ::Always, true, c0, h, &div_pool_fwd, dirty);
            b.play(&r_div, false);

            check_t_next0_fits_inplace_core(b, tm1, y_ovf, tj, q0_out, ti, step0_ok, Some(sh0_ok), ovf_cnt, c0, h, rem_pool, dirty);

            b.x(step0_ok);
            let r_bwd = rec_div_ungated_nr(b, &rem_full, &d0_ext[drop_g..], q0_out, WriteQ::IfCtrl(step0_ok), true, c0, h, &div_pool_bwd, dirty);
            b.play(&r_bwd, true);
            b.x(step0_ok);

            barrel_rot(b, &rem_full, lzr, true);
            b.x(sh0_ok);
            super::mask::ge_const(b, lzr, qbits as isize, sh0_ok, ovf_cnt);
        } else {
            let u_hi = b.alloc_n(2);
            let active = b.alloc();
            let prev_neg = b.alloc();
            let mut rem: Vec<QubitId> = Vec::with_capacity(dl + 2);
            rem.extend_from_slice(&u0_ext[drop_g..]);
            rem.extend_from_slice(&u_hi);

            let r_div = rec_div_shifted_nr(b, &rem, &d0_ext[drop_g..], lzr, q0_out, None, WriteQ::Always, active, tmp, prev_neg, c0, h, s4_pool, dirty);
            b.play(&r_div, false);

            let ovf_cnt = [u_hi[0], u_hi[1], active, prev_neg, tmp];
            check_t_next0_fits_inplace_core(b, tm1, y_ovf, tj, q0_out, ti, step0_ok, None, &ovf_cnt, c0, h, s4_pool, dirty);

            b.x(step0_ok);
            let r_bwd = rec_div_shifted_nr(b, &rem, &d0_ext[drop_g..], lzr, q0_out, None, WriteQ::IfCtrl(step0_ok), active, tmp, prev_neg, c0, h, s4_pool, dirty);
            b.play(&r_bwd, true);
            b.x(step0_ok);

            b.free(prev_neg);
            b.free(active);
            b.free_n(&u_hi);
        }
    };

    // Fast path (pool >= 5): run u0_step BEFORE d0_step -> keep r_top rotated across Step 4 (-2x barrel_rot(r_top)!)
    // and borrow lzt(5) from pool (hoisted across Step 4 when it preserves barrel-NR & pool headroom -> -2x clz(tj_top)!).
    if pool.len() >= 5 {
        let u0_ext = b.alloc_n(w + guard);
        let u0_step = |b: &mut B, inv: bool| {
            let extra_clean = y_ovf.len() + if !inv { q0_out.len() + 1 } else { 0 };
            let need_p = (w + guard).saturating_sub(pool.len() + extra_clean);
            let cap_slack = super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize);
            let p_extra = if need_p > 0 && cap_slack > 0 { b.alloc_n(need_p.min(cap_slack)) } else { vec![] };
            let mut p_u: Vec<QubitId> = Vec::with_capacity(pool.len() + p_extra.len() + extra_clean);
            p_u.extend_from_slice(pool);
            p_u.extend_from_slice(&p_extra);
            p_u.extend_from_slice(y_ovf);
            if !inv {
                p_u.extend_from_slice(q0_out);
                p_u.push(step0_ok);
            }
            b.begin();
            if !tm1.is_empty() && use_signed {
                let s_u = 256 - w - guard;
                if tm1.len() < r_reg.len() {
                    top_prod_acc_signed_zero_out(b, &u0_ext, r_reg, tm1, s_u, false, c0, h, &p_u, dirty);
                } else {
                    top_prod_acc_signed_zero_out(b, &u0_ext, tm1, r_reg, s_u, false, c0, h, &p_u, dirty);
                }
                for &q in &u0_ext { b.x(q); }
            } else {
                for (i, &q) in u0_ext.iter().enumerate() {
                    if !tm1.is_empty() && !use_signed && i < 5 && ((bias >> i) & 1) == 1 { continue; }
                    b.x(q);
                }
                if !tm1.is_empty() {
                    let s_u = 256 - w - guard;
                    top_prod_acc(b, &u0_ext, r_reg, tm1, s_u, true, c0, h, &p_u, dirty);
                }
            }
            let prep_u = b.end();
            b.play(&prep_u, inv);
            b.free_n(&p_extra);
        };
        u0_step(b, false);

        let lzr = b.alloc_n(5);
        let d0_sh = b.alloc();
        let d0_ext = b.alloc_n(w + guard);
        let tmp = b.alloc();

        let lzr_max = 26usize.min(sr.saturating_sub(1));
        let mut p_lzr_bwd: Vec<QubitId> = Vec::with_capacity(pool.len() + d0_ext.len() + y_ovf.len());
        p_lzr_bwd.extend_from_slice(pool);
        p_lzr_bwd.extend_from_slice(&d0_ext);
        p_lzr_bwd.extend_from_slice(y_ovf);
        let mut p_lzr_fwd: Vec<QubitId> = Vec::with_capacity(p_lzr_bwd.len() + q0_out.len() + 1);
        p_lzr_fwd.extend_from_slice(&p_lzr_bwd);
        p_lzr_fwd.extend_from_slice(q0_out);
        p_lzr_fwd.push(step0_ok);
        clz_probe_pool(b, r_top, &lzr, lzr_max, None, tmp, &p_lzr_fwd, dirty);

        let barrel_full = qbits >= 4 && (dl + qbits) >= 32 && pool.len() >= qbits + 5;
        // Hoist lzt across Step 4 only when keeping 5 Q does not starve div_pool or check_t_next0_fits!
        let keep_est = if tm1.len() >= 112 { 24usize } else { 28usize };
        let acc_est = ti - tm1.len().saturating_sub(keep_est);
        let hoist_lzt = st > 1
            && (!barrel_full
                || (pool.len() >= qbits + 5 + acc_est + 5
                    && pool.len() + y_ovf.len() >= qbits + 5 + dl));
        let lzt = &pool[pool.len() - 5..];
        let p_d0_base = &pool[..pool.len() - 5];
        let lzt_max = 26usize.min(st.saturating_sub(1));

        let d0_step_keep = |b: &mut B, inv: bool| {
            let extra_clean = y_ovf.len() + if !inv { q0_out.len() + 1 } else { 0 };
            let need_p = (w + guard).saturating_sub(p_d0_base.len() + extra_clean);
            let cap_slack = super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize);
            let p_extra = if need_p > 0 && cap_slack > 0 { b.alloc_n(need_p.min(cap_slack)) } else { vec![] };
            let mut p_d0: Vec<QubitId> = Vec::with_capacity(p_d0_base.len() + p_extra.len() + extra_clean);
            p_d0.extend_from_slice(p_d0_base);
            p_d0.extend_from_slice(&p_extra);
            p_d0.extend_from_slice(y_ovf);
            if !inv {
                p_d0.extend_from_slice(q0_out);
                p_d0.push(step0_ok);
            }
            b.begin();
            if st > 1 {
                clz_probe_pool(b, tj_top, lzt, lzt_max, None, tmp, &p_d0, dirty);
            }
            let p_lzt = b.end();
            if !inv || !hoist_lzt {
                b.play(&p_lzt, false);
            }
            if !inv {
                barrel_rot(b, r_top, &lzr, false);
            }
            b.begin();
            let s_d = (sr + st).saturating_sub(w + guard);
            if s_d > 0 && !use_signed {
                for bit in 0..5 {
                    if ((bias >> bit) & 1) == 1 { b.x(d0_ext[bit]); }
                }
            }
            if st > 1 { barrel_rot(b, tj_top, lzt, false); }
            if use_signed {
                top_prod_acc_signed_zero_out(b, &d0_ext, r_top, tj_top, s_d, false, c0, h, &p_d0, dirty);
            } else {
                top_prod_acc(b, &d0_ext, r_top, tj_top, s_d, false, c0, h, &p_d0, dirty);
            }
            if st > 1 { barrel_rot(b, tj_top, lzt, true); }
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
            let p_body = b.end();
            b.play(&p_body, inv);
            if inv {
                barrel_rot(b, r_top, &lzr, true);
            }
            if inv || !hoist_lzt {
                b.play(&p_lzt, true);
            }
            b.free_n(&p_extra);
        };

        d0_step_keep(b, false);
        let s4_pool = if hoist_lzt { p_d0_base } else { pool };
        run_step4(b, &u0_ext, &d0_ext, &lzr, tmp, s4_pool);
        d0_step_keep(b, true);

        clz_probe_pool(b, r_top, &lzr, lzr_max, None, tmp, &p_lzr_bwd, dirty);
        b.free(tmp);
        b.free_n(&d0_ext);
        b.free(d0_sh);
        b.free_n(&lzr);

        u0_step(b, true);
        b.free_n(&u0_ext);
        b.allow_rec_free = prev_allow;
        return;
    }

    let lzr = b.alloc_n(5);
    let d0_sh = b.alloc();
    let d0_ext = b.alloc_n(w + guard);
    let tmp = b.alloc();

    let mut p_lzr: Vec<QubitId> = Vec::with_capacity(pool.len() + d0_ext.len());
    p_lzr.extend_from_slice(pool);
    p_lzr.extend_from_slice(&d0_ext);
    b.begin();
    let lzr_max = 26usize.min(sr.saturating_sub(1));
    clz_probe_pool(b, r_top, &lzr, lzr_max, None, tmp, &p_lzr, dirty);
    let prep_lzr = b.end();
    b.play(&prep_lzr, false);

    let d0_step = |b: &mut B, inv: bool| {
        let lzt = b.alloc_n(5);
        let need_p = (w + guard).saturating_sub(pool.len());
        let cap_slack = super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize);
        let p_extra = if need_p > 0 && cap_slack > 0 { b.alloc_n(need_p.min(cap_slack)) } else { vec![] };
        let mut p_d0: Vec<QubitId> = Vec::with_capacity(pool.len() + p_extra.len());
        p_d0.extend_from_slice(pool);
        p_d0.extend_from_slice(&p_extra);
        let lzt_max = 26usize.min(st.saturating_sub(1));
        b.begin();
        if st > 1 {
            clz_probe_pool(b, tj_top, &lzt, lzt_max, None, tmp, &p_d0, dirty);
        }
        let p_lzt = b.end();
        b.play(&p_lzt, false);

        b.begin();
        let s_d = (sr + st).saturating_sub(w + guard);
        if s_d > 0 && !use_signed {
            for bit in 0..5 {
                if ((bias >> bit) & 1) == 1 { b.x(d0_ext[bit]); }
            }
        }
        barrel_rot(b, r_top, &lzr, false);
        if st > 1 { barrel_rot(b, tj_top, &lzt, false); }
        if use_signed {
            top_prod_acc_signed_zero_out(b, &d0_ext, r_top, tj_top, s_d, false, c0, h, &p_d0, dirty);
        } else {
            top_prod_acc(b, &d0_ext, r_top, tj_top, s_d, false, c0, h, &p_d0, dirty);
        }
        if st > 1 { barrel_rot(b, tj_top, &lzt, true); }
        barrel_rot(b, r_top, &lzr, true);
        let top_i = w + guard - 1;
        b.x(d0_ext[top_i]);
        b.cx(d0_ext[top_i], d0_sh);
        b.x(d0_ext[top_i]);
        for j in (1..w + guard).rev() {
            cswap_regs(b, d0_sh, &[d0_ext[j]], &[d0_ext[j - 1]]);
        }
        add_mod2k_c(b, &lzr, &lzt, None, tmp, dirty);
        add_const_u64(b, &lzr, 1, Some(d0_sh), false, dirty);
        if tot > 256 {
            add_const_u64(b, &lzr, (tot - 256) as u64, None, true, dirty);
        }
        let p_body = b.end();
        b.play(&p_body, inv);

        b.play(&p_lzt, true);
        b.free_n(&p_extra);
        b.free_n(&lzt);
    };

    d0_step(b, false);

    {
        let u0_ext = b.alloc_n(w + guard);
        let u0_step = |b: &mut B, inv: bool| {
            let need_p = (w + guard).saturating_sub(pool.len());
            let cap_slack = super::lehmer_pl::lehmer_q_cap().saturating_sub(b.live as usize);
            let p_extra = if need_p > 0 && cap_slack > 0 { b.alloc_n(need_p.min(cap_slack)) } else { vec![] };
            let mut p_u: Vec<QubitId> = Vec::with_capacity(pool.len() + p_extra.len());
            p_u.extend_from_slice(pool);
            p_u.extend_from_slice(&p_extra);
            b.begin();
            if !tm1.is_empty() && use_signed {
                let s_u = 256 - w - guard;
                if tm1.len() < r_reg.len() {
                    top_prod_acc_signed_zero_out(b, &u0_ext, r_reg, tm1, s_u, false, c0, h, &p_u, dirty);
                } else {
                    top_prod_acc_signed_zero_out(b, &u0_ext, tm1, r_reg, s_u, false, c0, h, &p_u, dirty);
                }
                for &q in &u0_ext { b.x(q); }
            } else {
                for (i, &q) in u0_ext.iter().enumerate() {
                    if !tm1.is_empty() && !use_signed && i < 5 && ((bias >> i) & 1) == 1 { continue; }
                    b.x(q);
                }
                if !tm1.is_empty() {
                    let s_u = 256 - w - guard;
                    top_prod_acc(b, &u0_ext, r_reg, tm1, s_u, true, c0, h, &p_u, dirty);
                }
            }
            let prep_u = b.end();
            b.play(&prep_u, inv);
            b.free_n(&p_extra);
        };
        u0_step(b, false);
        run_step4(b, &u0_ext, &d0_ext, &lzr, tmp, pool);
        u0_step(b, true);
        b.free_n(&u0_ext);
    }

    d0_step(b, true);
    b.allow_rec_free = prev_allow;
    b.play(&prep_lzr, true);

    b.free(tmp);
    b.free_n(&d0_ext);
    b.free(d0_sh);
    b.free_n(&lzr);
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

/// Tiny `B`-bit zero-history quotient erasure for unimodular matrix updates:
/// Given `(u_lo, u_hi)` and `(v_lo, v_hi)` where `X_new = u_lo + 2*u_hi` and `X_cur = v_lo + 2*v_hi`
/// satisfy `X_new = X_old + q * X_cur` with `0 < X_old < X_cur`, erases `q` to `|0>` when `gate == 1`!
pub fn erase_q_via_lincomb(
    b: &mut B,
    u_lo: &[QubitId], // len B
    u_hi: &[QubitId], // len B
    v_lo: &[QubitId], // len B
    v_hi: &[QubitId], // len B
    q_reg: &[QubitId], // len <= B
    gate: QubitId,
    x_new: &[QubitId], // len B + 2, clean |0>
    x_cur: &[QubitId], // len B + 2, clean |0>
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    erase_q_via_lincomb_pad(b, u_lo, u_hi, v_lo, v_hi, q_reg, gate, x_new, x_cur, c0, h, pool, dirty, &[]);
}

pub fn erase_q_via_lincomb_pad(
    b: &mut B,
    u_lo: &[QubitId],
    u_hi: &[QubitId],
    v_lo: &[QubitId],
    v_hi: &[QubitId],
    q_reg: &[QubitId],
    gate: QubitId,
    x_new: &[QubitId],
    x_cur: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
    ext_pad: &[QubitId],
) {
    let bw = u_lo.len();
    let xw = bw + 2;
    assert_eq!(x_new.len(), xw);
    assert_eq!(x_cur.len(), xw);

    let mut comb_pool: Vec<QubitId> = Vec::with_capacity(ext_pad.len() + pool.len());
    comb_pool.extend_from_slice(ext_pad);
    comb_pool.extend_from_slice(pool);

    b.begin();
    let one = comb_pool[0];
    b.x(one);
    for i in 0..bw { b.cx(u_lo[i], x_new[i]); }
    cadd_fast(b, one, &x_new[1..], u_hi, bw + 1, c0, h, &comb_pool[1..], dirty);
    for i in 0..bw { b.cx(v_lo[i], x_cur[i]); }
    cadd_fast(b, one, &x_cur[1..], v_hi, bw + 1, c0, h, &comb_pool[1..], dirty);
    b.x(one);
    let mk = b.end();
    b.play(&mk, false);

    // Step 1: x_new -= q_reg * x_cur (leaves x_new = X_old < X_cur; q_reg is already 0 when gate == 0!)
    for (k, &qk) in q_reg.iter().enumerate() {
        if k < xw {
            let nm = xw - k;
            csub_fast(b, qk, &x_new[k..], &x_cur[..nm], xw, c0, h, &comb_pool, dirty);
        }
    }
    // Step 2: div_rem_nr_inv(x_new, x_cur, q_reg, Some(gate)) -> restores x_new = X_new AND erases q_reg to |0>!
    if comb_pool.len() >= q_reg.len() + 2 {
        div_rem_nr_inv_with_pad(b, x_new, x_cur, q_reg, Some(gate), c0, h, pool, dirty, ext_pad);
    } else {
        div_rem_inv(b, x_new, x_cur, q_reg, Some(gate), c0, h, &comb_pool, dirty);
    }

    b.play(&mk, true);
}

/// Tiny `B`-bit uncomputer of `(a_p, c_p)` from `(b_p, d_p, m_par_p)` (all `< 2^B`, active when `step0_ok == 1`).
/// Satisfies `a_p * d_p - b_p * c_p = (-1)^{m_par_p}` with `0 <= a_p <= b_p <= d_p`, `0 <= c_p <= d_p`.
/// Runs tiny `B`-bit Euclid on `(d_p, b_p)` (~400-1500 T), XORs `(a_p, c_p)` to `|0>`, and uncomputes!
/// Lean exact `c_p`-only solver: computes `c_p ^= c_p(b_p, d_p, m_par_p)` (WITHOUT `a_p`, `t0/t1`, `x_new/x_cur`, or `prod`!)
/// Uses only `7 * bw + m_lim + 7` scratch qubits (vs `14 * bw + m_lim + 13` for `uncompute_ac_from_bd`: -55 Q at B=7!)
/// and eliminates all `erase_q_via_lincomb` + `prod // d_p` divisions (~55% fewer Toffolis)!
pub fn compute_c_from_bd(
    b: &mut B,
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
    if bw == 2 && m_lim == 3 {
        // Exact 4-Toffoli, 0-ancilla closed-form for all 9 reachable B=2 states (credit: Lane B d4e1e07):
        b.x(b_p[0]);
        b.x(b_p[1]);
        b.and_c(b_p[0], b_p[1], h);
        b.x(h); // h = [b_p != 0]
        b.x(b_p[0]);
        b.x(b_p[1]);

        b.cx(h, c_p[0]);

        b.cx(b_p[1], m_par_p);
        b.x(m_par_p);
        b.and_c(d_p[0], d_p[1], c0);
        b.ccx(c0, m_par_p, c_p[0]);
        b.ccx(c0, m_par_p, c_p[1]);
        b.and_u(d_p[0], d_p[1], c0);
        b.x(m_par_p);
        b.cx(b_p[1], m_par_p);

        b.x(b_p[0]);
        b.x(b_p[1]);
        b.x(h);
        b.and_u(b_p[0], b_p[1], h);
        b.x(b_p[0]);
        b.x(b_p[1]);
        return;
    }
    if bw == 3 && m_lim == 4 {
        // Exact 37-Toffoli, 0-extra-ancilla ESOP across all 37 reachable B=3 states!
        // Input order: [a0, a1, a2, c0, c1, c2, m_par_col] where m_par_col = m_par_p ^ step0_ok.
        const T_CP3_0: &[&[(usize, bool)]] = &[
            &[(0, true)],
            &[(6, true)],
            &[(3, false), (6, true)],
            &[(1, true), (4, false)],
            &[(1, true), (3, false)],
            &[(4, false), (5, false), (6, true)],
        ];
        const T_CP3_1: &[&[(usize, bool)]] = &[
            &[(1, true)],
            &[(3, false), (4, false), (6, true)],
            &[(3, true), (4, true), (5, true), (6, false)],
            &[(1, true), (2, true)],
            &[(1, false), (2, false), (3, true), (4, true)],
            &[(1, true), (5, false), (6, true)],
            &[(0, true), (3, true), (4, true), (5, false), (6, false)],
        ];
        const T_CP3_2: &[&[(usize, bool)]] = &[
            &[(2, true), (6, false)],
            &[(1, false), (2, true), (3, true), (4, true)],
            &[(1, false), (2, false), (5, true), (6, true)],
            &[(0, true), (1, true), (4, true), (6, false)],
            &[(1, false), (3, false), (4, false), (6, true)],
            &[(0, false), (2, false), (4, true), (5, true), (6, false)],
        ];
        b.cx(step0_ok, m_par_p);
        let inp: [QubitId; 7] = [b_p[0], b_p[1], b_p[2], d_p[0], d_p[1], d_p[2], m_par_p];
        let mut lp: Vec<QubitId> = Vec::with_capacity(pool.len() + 2);
        lp.extend_from_slice(pool);
        lp.push(c0);
        lp.push(h);
        for (bit, terms) in [T_CP3_0, T_CP3_1, T_CP3_2].iter().enumerate() {
            for &lits in *terms {
                let mut ctrls = Vec::with_capacity(lits.len());
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                    ctrls.push(inp[idx]);
                }
                mcx_pool(b, &ctrls, c_p[bit], &lp, dirty);
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                }
            }
        }
        b.cx(step0_ok, m_par_p);
        return;
    }
    if bw == 4 && m_lim == 6 {
        // Exact 184-Toffoli, 0-extra-ancilla ESOP across all 145 reachable B=4 states!
        // Input order: [a0..a3, c0..c3, m_par_col] where m_par_col = m_par_p ^ step0_ok.
        const T_CP4_0: &[&[(usize, bool)]] = &[
            &[(0, false)],
            &[(8, false)],
            &[(4, false), (8, true)],
            &[(0, false), (5, true), (6, false)],
            &[(3, false), (4, true), (5, false)],
            &[(0, true), (2, false), (4, true), (5, false)],
            &[(1, false), (3, true), (5, false), (6, true)],
            &[(1, true), (4, true), (5, true), (6, false)],
            &[(0, false), (1, false), (2, true), (5, false), (6, true)],
            &[(0, true), (1, true), (4, true), (5, false), (7, false)],
        ];
        const T_CP4_1: &[&[(usize, bool)]] = &[
            &[(0, false), (5, true)],
            &[(0, false), (6, true)],
            &[(2, true), (7, false)],
            &[(3, true), (6, true)],
            &[(4, false), (8, true)],
            &[(5, true), (8, true)],
            &[(0, true), (1, true), (5, false), (7, true)],
            &[(1, false), (2, true), (4, false), (5, true)],
            &[(1, true), (2, false), (4, false), (6, true)],
            &[(1, true), (3, false), (4, false), (5, true)],
            &[(2, true), (4, true), (5, false), (6, false)],
            &[(0, true), (1, true), (2, false), (4, true), (5, false)],
        ];
        const T_CP4_2: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false), (6, true)],
            &[(0, false), (1, false), (7, false)],
            &[(0, true), (5, false), (6, false)],
            &[(2, true), (4, false), (7, true)],
            &[(3, true), (4, true), (5, true)],
            &[(0, true), (3, true), (5, false), (8, true)],
            &[(1, false), (2, true), (4, false), (5, true)],
            &[(1, false), (4, true), (6, true), (8, true)],
            &[(1, true), (2, false), (4, true), (7, true)],
            &[(1, true), (3, true), (6, true), (8, true)],
            &[(1, true), (4, false), (6, false), (8, false)],
            &[(2, true), (3, true), (4, false), (8, false)],
            &[(0, false), (1, false), (3, false), (5, false), (8, false)],
            &[(0, false), (1, false), (5, false), (7, false), (8, true)],
            &[(0, true), (1, false), (5, false), (6, false), (8, false)],
            &[(1, true), (3, false), (5, true), (6, true), (8, false)],
            &[(4, false), (5, true), (6, true), (7, false), (8, true)],
            &[(0, true), (2, false), (4, true), (5, false), (6, false), (8, true)],
            &[(0, true), (1, true), (2, false), (3, false), (4, true), (5, false), (7, true), (8, false)],
            &[(1, false), (2, false), (3, false), (4, false), (5, true), (6, true), (7, true), (8, true)],
        ];
        const T_CP4_3: &[&[(usize, bool)]] = &[
            &[(3, true), (4, false)],
            &[(2, true), (5, false), (7, false)],
            &[(2, true), (7, true), (8, true)],
            &[(0, false), (3, true), (6, true), (8, true)],
            &[(0, true), (2, true), (5, true), (6, false)],
            &[(2, false), (3, true), (4, false), (8, true)],
            &[(2, true), (3, false), (5, false), (8, true)],
            &[(3, true), (5, false), (6, false), (8, false)],
            &[(0, true), (1, false), (3, true), (5, false), (8, true)],
            &[(0, true), (1, true), (2, true), (4, true), (6, true)],
            &[(1, false), (2, false), (3, false), (7, true), (8, true)],
            &[(1, true), (2, true), (4, false), (5, true), (8, false)],
            &[(1, true), (3, true), (4, true), (5, true), (8, false)],
            &[(2, true), (4, true), (5, false), (6, true), (8, false)],
            &[(1, false), (2, false), (4, false), (5, false), (6, false), (8, true)],
            &[(1, true), (3, false), (4, false), (5, true), (6, true), (8, true)],
            &[(0, false), (1, true), (2, false), (5, true), (6, true), (7, true), (8, false)],
            &[(0, true), (1, true), (2, false), (3, false), (4, true), (5, false), (7, true), (8, false)],
        ];
        b.cx(step0_ok, m_par_p);
        let inp: [QubitId; 9] = [
            b_p[0], b_p[1], b_p[2], b_p[3], d_p[0], d_p[1], d_p[2], d_p[3], m_par_p,
        ];
        let mut lp: Vec<QubitId> = Vec::with_capacity(pool.len() + 2);
        lp.extend_from_slice(pool);
        lp.push(c0);
        lp.push(h);
        for (bit, terms) in [T_CP4_0, T_CP4_1, T_CP4_2, T_CP4_3].iter().enumerate() {
            for &lits in *terms {
                if lits.is_empty() {
                    b.x(c_p[bit]);
                    continue;
                }
                let mut ctrls = Vec::with_capacity(lits.len());
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                    ctrls.push(inp[idx]);
                }
                mcx_pool(b, &ctrls, c_p[bit], &lp, dirty);
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                }
            }
        }
        b.cx(step0_ok, m_par_p);
        return;
    }
    let cap = super::lehmer_pl::lehmer_q_cap();
    let qh_w = |s: usize| -> usize {
        let w = fib_e_bits(bw, s);
        if s >= 2 && w == 1 { 0 } else { w }
    };
    let hist_sum: usize = (0..m_lim).map(qh_w).sum();
    let use_q_hist = (b.live as usize + 4 * bw + m_lim + hist_sum + 9) <= cap;

    let u = b.alloc_n(bw);
    let v = b.alloc_n(bw);
    let s0 = b.alloc_n(bw);
    let s1 = b.alloc_n(bw);
    let q_hist: Vec<Vec<QubitId>> = if use_q_hist {
        (0..m_lim).map(|s| b.alloc_n(qh_w(s))).collect()
    } else {
        vec![]
    };
    let q_tmp = if use_q_hist { vec![] } else { b.alloc_n(bw) };
    let ok = b.alloc_n(m_lim);
    let par = b.alloc();
    let d_gt1 = b.alloc();
    let d_eq1 = b.alloc();
    let g_tmp = b.alloc();
    let do_flip = b.alloc();
    let nr_pad = b.alloc_n(if use_q_hist { 4 } else { bw + 2 });

    let mut init_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + nr_pad.len());
    init_pool.extend_from_slice(pool);
    init_pool.extend_from_slice(&nr_pad);
    b.begin();
    nz_probe_pool(b, &d_p[1..], d_gt1, Some(step0_ok), &init_pool, dirty);
    b.x(d_gt1);
    b.and_c(step0_ok, d_gt1, d_eq1);
    b.x(d_gt1);

    for i in 0..bw {
        b.ccx(d_gt1, d_p[i], u[i]);
        b.ccx(d_gt1, b_p[i], v[i]);
    }
    b.cx(d_gt1, s1[0]);

    for s in 0..m_lim {
        let qs_w = fib_e_bits(bw, s);
        let q_sl: &[QubitId] = if use_q_hist { &q_hist[s] } else { &q_tmp[..qs_w] };
        let mut free_pad: Vec<QubitId> = Vec::with_capacity(nr_pad.len() + hist_sum + m_lim);
        free_pad.extend_from_slice(&nr_pad);
        if use_q_hist {
            for qh in &q_hist[s + 1..] { free_pad.extend_from_slice(qh); }
        } else {
            free_pad.extend_from_slice(&q_tmp[qs_w..]);
        }
        free_pad.extend_from_slice(&ok[s + 1..]);
        let mut step_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + free_pad.len());
        step_pool.extend_from_slice(pool);
        step_pool.extend_from_slice(&free_pad);

        nz_probe_pool(b, &v, ok[s], None, &step_pool, dirty);
        if qs_w == 1 && s >= 2 {
            if s + 1 < m_lim {
                csub_fast(b, ok[s], &u, &v, bw, c0, h, &step_pool, dirty);
                cswap_regs(b, ok[s], &u, &v);
            }
            cadd_fast(b, ok[s], &s0, &s1, bw, c0, h, &step_pool, dirty);
            cswap_regs(b, ok[s], &s0, &s1);
            b.cx(ok[s], par);
            continue;
        }
        div_rem_nr_with_pad(b, &u, &v, q_sl, Some(ok[s]), c0, h, pool, dirty, &free_pad);
        cswap_regs(b, ok[s], &u, &v);
        if use_q_hist {
            if s == 0 {
                for i in 0..q_sl.len().min(bw) { b.cx(q_sl[i], s0[i]); }
            } else {
                add_prod_signed(b, &s0, &s1, q_sl, false, c0, h, &step_pool, dirty);
            }
        } else if s == 0 {
            cswap_regs(b, ok[0], &s0, q_sl);
        } else if s == 1 {
            let mut s1_ctrls = Vec::with_capacity(bw);
            s1_ctrls.push(ok[1]);
            for &q in &s1[1..] { b.x(q); s1_ctrls.push(q); }
            mcx_pool(b, &s1_ctrls, g_tmp, &step_pool, dirty);
            for &q in &s1[1..] { b.x(q); }
            b.cx(g_tmp, s0[0]);
            div_rem_nr_inv_zero_q_with_pad(b, &s0, &s1, q_sl, Some(ok[1]), c0, h, pool, dirty, &free_pad);
            add_const_1_pool(b, &s0, Some(g_tmp), false, &step_pool, dirty);
            let mut s1_ctrls2 = Vec::with_capacity(bw);
            s1_ctrls2.push(ok[1]);
            for &q in &s1[1..] { b.x(q); s1_ctrls2.push(q); }
            mcx_pool(b, &s1_ctrls2, g_tmp, &step_pool, dirty);
            for &q in &s1[1..] { b.x(q); }
        } else {
            div_rem_nr_inv_zero_q_with_pad(b, &s0, &s1, q_sl, Some(ok[s]), c0, h, pool, dirty, &free_pad);
        }
        cswap_regs(b, ok[s], &s0, &s1);
        b.cx(ok[s], par);
    }

    // In-place post-processing directly on s0 (credit: t3j grand-fusion, saves bw Q!)
    let mut end_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + nr_pad.len());
    end_pool.extend_from_slice(pool);
    end_pool.extend_from_slice(&nr_pad);
    b.cx(par, g_tmp);
    b.cx(m_par_p, g_tmp);
    b.and_c(d_gt1, g_tmp, do_flip);
    neg_mod2k_pool(b, &s0, Some(do_flip), &end_pool, dirty);
    cadd_fast(b, do_flip, &s0, d_p, bw, c0, h, &end_pool, dirty);
    b.ccx(d_eq1, b_p[0], s0[0]);

    let rec = b.end();
    b.play(&rec, false);
    for i in 0..bw { b.cx(s0[i], c_p[i]); }
    b.play(&rec, true);

    b.free_n(&nr_pad);
    b.free(do_flip);
    b.free(g_tmp);
    b.free(d_eq1);
    b.free(d_gt1);
    b.free(par);
    b.free_n(&ok);
    b.free_n(&q_tmp);
    for qh in q_hist.iter().rev() { b.free_n(qh); }
    b.free_n(&s1);
    b.free_n(&s0);
    b.free_n(&v);
    b.free_n(&u);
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
    use super::mask::mcx_dirty;
    let bw = b_p.len();
    if bw == 2 && m_lim == 3 {
        // Exact 5-Toffoli, 0-ancilla closed-form for all 9 reachable B=2 states (credit: Lane B d4e1e07):
        b.x(b_p[1]);
        b.and_c(m_par_p, b_p[1], c0);
        b.x(c0);
        b.ccx(step0_ok, c0, a_p[0]);
        b.x(c0);
        b.and_u(m_par_p, b_p[1], c0);
        b.x(b_p[1]);
        compute_c_from_bd(b, c_p, b_p, d_p, m_par_p, step0_ok, m_lim, c0, h, pool, dirty);
        return;
    }
    let u = b.alloc_n(bw);
    let v = b.alloc_n(bw);
    let s0 = b.alloc_n(bw);
    let s1 = b.alloc_n(bw);
    let t0 = b.alloc_n(bw);
    let t1 = b.alloc_n(bw);
    let q_tmp = b.alloc_n(bw);
    let ok = b.alloc_n(m_lim);
    let par = b.alloc();
    let d_gt1 = b.alloc();
    let d_eq1 = b.alloc();
    let c_res = b.alloc_n(bw);
    let a_res = b.alloc_n(bw);
    let prod = b.alloc_n(2 * bw + 1);
    let g_tmp = b.alloc();
    let do_flip = b.alloc();
    let add1 = b.alloc();
    let x_new = b.alloc_n(bw + 2);
    let x_cur = b.alloc_n(bw + 2);
    let nr_pad = b.alloc_n(bw + 2);

    b.begin();
    // d_gt1 = step0_ok & [d_p > 1] = step0_ok & [d_p[1..] != 0]
    nz_probe(b, &d_p[1..], d_gt1, Some(step0_ok), dirty);
    // d_eq1 = step0_ok & !d_gt1
    b.x(d_gt1);
    b.and_c(step0_ok, d_gt1, d_eq1);
    b.x(d_gt1);

    // Initialize Euclid on (u = d_p, v = b_p), (s0, s1) = (0, 1), (t0, t1) = (1, 0) when d_gt1 == 1
    for i in 0..bw {
        b.ccx(d_gt1, d_p[i], u[i]);
        b.ccx(d_gt1, b_p[i], v[i]);
    }
    b.cx(d_gt1, s1[0]);
    b.cx(d_gt1, t0[0]);

    for s in 0..m_lim {
        let qs_w = fib_e_bits(bw, s);
        let q_sl = &q_tmp[..qs_w];
        // ok[s] = d_gt1 & [v != 0] (note: when d_gt1 == 0, v == 0 already so [v != 0] == 0!)
        nz_probe(b, &v, ok[s], None, dirty);
        div_rem_nr_with_pad(b, &u, &v, q_sl, Some(ok[s]), c0, h, pool, dirty, &nr_pad);
        cswap_regs(b, ok[s], &u, &v);
        // Update s0 += q_sl * s1, t0 += q_sl * t1 (q_sl == 0 when ok[s] == 0!)
        for (k, &qk) in q_sl.iter().enumerate() {
            if k < bw {
                let nm = bw - k;
                cadd_fast(b, qk, &s0[k..], &s1[..nm], bw, c0, h, pool, dirty);
                cadd_fast(b, qk, &t0[k..], &t1[..nm], bw, c0, h, pool, dirty);
            }
        }
        // Erase q_sl via X_new = t0 + 2*s0, X_cur = t1 + 2*s1!
        erase_q_via_lincomb_pad(b, &t0, &s0, &t1, &s1, q_sl, ok[s], &x_new, &x_cur, c0, h, pool, dirty, &nr_pad);
        cswap_regs(b, ok[s], &s0, &s1);
        cswap_regs(b, ok[s], &t0, &t1);
        b.cx(ok[s], par);
    }

    // Now when d_gt1 == 1: u == 1, v == 0, s0 * b_p === (-1)^{par - 1} (mod d_p) with 0 < s0 < d_p!
    // Wait: let's check sign of s0!
    //   r_0 = d_p, r_1 = b_p, s_0 = 0, s_1 = 1 => r_k === (-1)^{k-1} s_k * b_p (mod d_p).
    //   After `steps` steps (par = steps & 1): u = r_{steps} = 1, s0 = s_{steps} =>
    //     1 === (-1)^{steps - 1} s0 * b_p (mod d_p) => s0 * b_p === (-1)^{par + 1} (mod d_p).
    //   We want c_p such that -b_p * c_p === (-1)^{m_par_p} (mod d_p) <=> b_p * c_p === (-1)^{m_par_p + 1} (mod d_p)!
    //   So: if par == m_par_p: c_p = s0!
    //       if par != m_par_p: c_p = d_p - s0!
    // Compute flip = d_gt1 & (par ^ m_par_p)
    b.cx(par, g_tmp);
    b.cx(m_par_p, g_tmp); // g_tmp = par ^ m_par_p
    // Copy s0 into c_res (when d_gt1 == 1)
    for i in 0..bw { b.cx(s0[i], c_res[i]); }
    // If d_gt1 & g_tmp: c_res <- d_p - c_res (i.e. negate c_res then add d_p!)
    b.and_c(d_gt1, g_tmp, do_flip);
    neg_mod2k(b, &c_res, Some(do_flip), dirty);
    cadd_fast(b, do_flip, &c_res, d_p, bw, c0, h, pool, dirty);
    // Compute a_res = (b_p * c_res + (-1)^{m_par_p}) / d_p when d_gt1 == 1!
    for (k, &ck) in c_res.iter().enumerate() {
        cadd_fast(b, ck, &prod[k..], b_p, 2 * bw + 1, c0, h, pool, dirty);
    }
    // Add +1 if d_gt1 & !m_par_p, subtract 1 if d_gt1 & m_par_p
    b.x(m_par_p);
    b.and_c(d_gt1, m_par_p, add1);
    add_const_u64(b, &prod, 1, Some(add1), false, dirty);
    b.and_u(d_gt1, m_par_p, add1);
    b.x(m_par_p);
    b.and_c(d_gt1, m_par_p, add1);
    add_const_u64(b, &prod, 1, Some(add1), true, dirty);
    b.and_u(d_gt1, m_par_p, add1);
    // Divide prod by d_p into a_res (when d_gt1 == 1; remainder is guaranteed 0!)
    div_rem_nr_with_pad(b, &prod, d_p, &a_res, Some(d_gt1), c0, h, pool, dirty, &nr_pad);

    // Handle d_eq1 == 1: a_res = !b_p[0], c_res = b_p[0]
    b.x(b_p[0]);
    b.ccx(d_eq1, b_p[0], a_res[0]);
    b.x(b_p[0]);
    b.ccx(d_eq1, b_p[0], c_res[0]);

    let rec = b.end();
    b.play(&rec, false);

    // XOR (a_res, c_res) into (a_p, c_p) to erase them to |0>!
    for i in 0..bw {
        b.cx(a_res[i], a_p[i]);
        b.cx(c_res[i], c_p[i]);
    }

    b.play(&rec, true);
    let _ = mcx_dirty;
    b.free_n(&nr_pad);
    b.free_n(&x_cur);
    b.free_n(&x_new);
    b.free(add1);
    b.free(do_flip);
    b.free(g_tmp);
    b.free_n(&prod);
    b.free_n(&a_res);
    b.free_n(&c_res);
    b.free(d_eq1);
    b.free(d_gt1);
    b.free(par);
    b.free_n(&ok);
    b.free_n(&q_tmp);
    b.free_n(&t1);
    b.free_n(&t0);
    b.free_n(&s1);
    b.free_n(&s0);
    b.free_n(&v);
    b.free_n(&u);
}

/// Sub-step 1.1 of `H_col(i)`:
///   - Entry: `step0_ok` = 1 iff Step 0 succeeded (`y_reg = t_j`, `q_reg = t_{j+1}`), else `step0_ok = 0` (`y_reg = t_{j-1}, q_reg = t_j`).
///   - Computes `(a_p, b_p, c_p, d_p, m_par_p)` via zero-`P` bitwise-NOT `U1` + zero-history `a+2b` Lehmer loop.
///   - Advances `(y_reg, q_reg)` to `(t_{jp-1}, t_{jp})` in place, outputs `(a_col = b_p, c_col = d_p, m_par_col = m_par_p ^ step0_ok)`,
///     and uncomputes `(a_p, c_p)` via `uncompute_ac_from_bd`!
/// Read-only Part A of `substep11_predict_and_advance`: predicts `(a_col, c_col, m_par_col)` without mutating `(y_reg, q_reg)`!
pub fn substep11_predict_only_256(
    b: &mut B,
    r_reg: &[QubitId],
    y_reg: &[QubitId],
    q_reg: &[QubitId],
    tprev: usize,
    ti: usize,
    b_step: usize,
    w: usize,
    m_lim: usize,
    step0_ok: QubitId,
    a_col: &[QubitId],
    c_col: &[QubitId],
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    substep11_predict_only_256_cp(
        b, r_reg, y_reg, q_reg, tprev, ti, b_step, w, m_lim,
        step0_ok, a_col, c_col, None, m_par_col, c0, h, pool, dirty,
    );
}

/// Read-only Part A of `substep11_predict_and_advance` with optional direct `c_p_col` emission
/// (eliminates `compute_c_from_bd` completely when `use_q_hist` fits `2*b_step` extra scratch!).
pub fn substep11_predict_only_256_cp(
    b: &mut B,
    r_reg: &[QubitId],
    y_reg: &[QubitId],
    q_reg: &[QubitId],
    tprev: usize,
    ti: usize,
    b_step: usize,
    w: usize,
    m_lim: usize,
    step0_ok: QubitId,
    a_col: &[QubitId],
    c_col: &[QubitId],
    c_p_col: Option<&[QubitId]>,
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) -> bool {
    let a_len = r_reg.len();
    let b_len = tprev.max(1);
    let guard = 2usize;
    let use_signed = w >= 21;
    let bias = (w + guard) / 4 + 1;
    let lzt_max = (if tprev < 64 { 22usize } else { 19usize }).min(b_len.saturating_sub(1));
    let lzr_max = 26usize.min(a_len.saturating_sub(1));
    let sr = a_len.min(w + 28);
    let st = b_len.min(w + 26);
    let r_top = &r_reg[a_len - sr..];
    let tj_top = &y_reg[b_len - st..b_len];

    let q_cap = super::lehmer_pl::lehmer_q_cap();
    let y_hi_zeros = &y_reg[b_len..ti]; // unconditionally |0> on entry/exit of prep (+b_step clean andc lanes!)
    let guard_v = if b_len < 40 { 5usize } else { 4usize };

    let prep_sep_v_u = |b: &mut B| -> (Vec<QubitId>, Vec<QubitId>) {
        let v_reg = b.alloc_n(w);
        let lzr = b.alloc_n(5);
        let lzt = b.alloc_n(5);
        let tmp = b.alloc();
        let l_v = w + guard_v;
        let q_lo = (b_len + 1).saturating_sub(l_v + lzt_max);
        let s_v = (sr + b_len).saturating_sub(l_v);
        let s_v_sub = s_v.saturating_sub(q_lo);
        let s_d = (sr + st).saturating_sub(w + guard);

        {
            let v_ext = b.alloc_n(l_v);
            let q_pad = b.alloc_n(lzt_max);
            let p_uv = b.alloc_n(q_cap.saturating_sub(b.live as usize).min(l_v + 8));
            let mut q_sh: Vec<QubitId> = Vec::with_capacity(ti - q_lo + lzt_max);
            q_sh.extend_from_slice(&q_reg[q_lo..ti]);
            q_sh.extend_from_slice(&q_pad);
            let mut p_lz = Vec::with_capacity(pool.len() + p_uv.len() + y_hi_zeros.len() + v_reg.len() + v_ext.len() + q_pad.len());
            p_lz.extend_from_slice(pool);
            p_lz.extend_from_slice(&p_uv);
            p_lz.extend_from_slice(y_hi_zeros);
            p_lz.extend_from_slice(&v_reg);
            p_lz.extend_from_slice(&v_ext);
            p_lz.extend_from_slice(&q_pad);
            clz_probe_pool(b, r_top, &lzr, lzr_max, Some(step0_ok), tmp, &p_lz, dirty);
            if st > 1 {
                clz_probe_pool(b, tj_top, &lzt, lzt_max, Some(step0_ok), tmp, &p_lz, dirty);
            }
            barrel_rot(b, r_top, &lzr, false);

            let mut p_v1 = Vec::with_capacity(pool.len() + p_uv.len() + y_hi_zeros.len() + v_reg.len());
            p_v1.extend_from_slice(pool);
            p_v1.extend_from_slice(&p_uv);
            p_v1.extend_from_slice(y_hi_zeros);
            p_v1.extend_from_slice(&v_reg);
            let mut p_v2 = Vec::with_capacity(pool.len() + p_uv.len() + y_hi_zeros.len());
            p_v2.extend_from_slice(pool);
            p_v2.extend_from_slice(&p_uv);
            p_v2.extend_from_slice(y_hi_zeros);

            let emit_v = |b: &mut B, vp: &[QubitId]| {
                if lzt_max > 0 { barrel_rot(b, &q_sh, &lzt, false); }
                if use_signed {
                    if q_sh.len() >= r_top.len() {
                        top_prod_acc_signed_zero_out(b, &v_ext, &q_sh, r_top, s_v_sub, false, c0, h, vp, dirty);
                    } else {
                        top_prod_acc_signed_zero_out(b, &v_ext, r_top, &q_sh, s_v_sub, false, c0, h, vp, dirty);
                    }
                } else {
                    top_prod_acc(b, &v_ext, r_top, &q_sh, s_v_sub, false, c0, h, vp, dirty);
                }
                for &q in &v_ext { b.x(q); }
                if lzt_max > 0 { barrel_rot(b, &q_sh, &lzt, true); }
            };
            b.begin(); emit_v(b, &p_v1); let vf = b.end();
            b.begin(); emit_v(b, &p_v2); let vr = b.end();
            b.play(&vf, false);
            for i in 0..w { b.cx(v_ext[guard_v + i], v_reg[i]); }
            b.play(&vr, true);
            b.free_n(&p_uv);
            b.free_n(&q_pad);
            b.free_n(&v_ext);
        }

        let u_ext = b.alloc_n(w + guard);
        {
            let p_uv = b.alloc_n(q_cap.saturating_sub(b.live as usize).min(w + guard + 8));
            let mut p_u = Vec::with_capacity(pool.len() + p_uv.len() + y_hi_zeros.len());
            p_u.extend_from_slice(pool);
            p_u.extend_from_slice(&p_uv);
            p_u.extend_from_slice(y_hi_zeros);
            if st > 1 { barrel_rot(b, tj_top, &lzt, false); }
            if s_d > 0 && !use_signed {
                for bit in 0..5 {
                    if ((bias >> bit) & 1) == 1 { b.x(u_ext[bit]); }
                }
            }
            if use_signed {
                top_prod_acc_signed_zero_out(b, &u_ext, r_top, tj_top, s_d, false, c0, h, &p_u, dirty);
            } else {
                top_prod_acc(b, &u_ext, r_top, tj_top, s_d, false, c0, h, &p_u, dirty);
            }
            if st > 1 { barrel_rot(b, tj_top, &lzt, true); }
            barrel_rot(b, r_top, &lzr, true);
            if st > 1 {
                clz_probe_pool(b, tj_top, &lzt, lzt_max, Some(step0_ok), tmp, &p_u, dirty);
            }
            clz_probe_pool(b, r_top, &lzr, lzr_max, Some(step0_ok), tmp, &p_u, dirty);
            b.free_n(&p_uv);
        }
        b.free(tmp);
        b.free_n(&lzt);
        b.free_n(&lzr);
        (v_reg, u_ext)
    };

    let unprep_sep_v_u = |b: &mut B, v_reg: Vec<QubitId>, u_ext: Vec<QubitId>| {
        let lzr = b.alloc_n(5);
        let lzt = b.alloc_n(5);
        let tmp = b.alloc();
        let l_v = w + guard_v;
        let q_lo = (b_len + 1).saturating_sub(l_v + lzt_max);
        let s_v = (sr + b_len).saturating_sub(l_v);
        let s_v_sub = s_v.saturating_sub(q_lo);
        let s_d = (sr + st).saturating_sub(w + guard);

        {
            let p_uv = b.alloc_n(q_cap.saturating_sub(b.live as usize).min(w + guard + 8));
            let mut p_u = Vec::with_capacity(pool.len() + p_uv.len() + y_hi_zeros.len());
            p_u.extend_from_slice(pool);
            p_u.extend_from_slice(&p_uv);
            p_u.extend_from_slice(y_hi_zeros);
            clz_probe_pool(b, r_top, &lzr, lzr_max, Some(step0_ok), tmp, &p_u, dirty);
            if st > 1 {
                clz_probe_pool(b, tj_top, &lzt, lzt_max, Some(step0_ok), tmp, &p_u, dirty);
                barrel_rot(b, tj_top, &lzt, false);
            }
            barrel_rot(b, r_top, &lzr, false);
            b.begin();
            if s_d > 0 && !use_signed {
                for bit in 0..5 {
                    if ((bias >> bit) & 1) == 1 { b.x(u_ext[bit]); }
                }
            }
            if use_signed {
                top_prod_acc_signed_zero_out(b, &u_ext, r_top, tj_top, s_d, false, c0, h, &p_u, dirty);
            } else {
                top_prod_acc(b, &u_ext, r_top, tj_top, s_d, false, c0, h, &p_u, dirty);
            }
            let tp_rec = b.end();
            b.play(&tp_rec, true);
            if st > 1 { barrel_rot(b, tj_top, &lzt, true); }
            b.free_n(&p_uv);
        }
        b.free_n(&u_ext);

        {
            let v_ext = b.alloc_n(l_v);
            let q_pad = b.alloc_n(lzt_max);
            let p_uv = b.alloc_n(q_cap.saturating_sub(b.live as usize).min(l_v + 8));
            let mut q_sh: Vec<QubitId> = Vec::with_capacity(ti - q_lo + lzt_max);
            q_sh.extend_from_slice(&q_reg[q_lo..ti]);
            q_sh.extend_from_slice(&q_pad);
            let mut p_v2 = Vec::with_capacity(pool.len() + p_uv.len() + y_hi_zeros.len());
            p_v2.extend_from_slice(pool);
            p_v2.extend_from_slice(&p_uv);
            p_v2.extend_from_slice(y_hi_zeros);
            let mut p_v1 = Vec::with_capacity(p_v2.len() + v_reg.len());
            p_v1.extend_from_slice(&p_v2);
            p_v1.extend_from_slice(&v_reg);

            let emit_v = |b: &mut B, vp: &[QubitId]| {
                if lzt_max > 0 { barrel_rot(b, &q_sh, &lzt, false); }
                if use_signed {
                    if q_sh.len() >= r_top.len() {
                        top_prod_acc_signed_zero_out(b, &v_ext, &q_sh, r_top, s_v_sub, false, c0, h, vp, dirty);
                    } else {
                        top_prod_acc_signed_zero_out(b, &v_ext, r_top, &q_sh, s_v_sub, false, c0, h, vp, dirty);
                    }
                } else {
                    top_prod_acc(b, &v_ext, r_top, &q_sh, s_v_sub, false, c0, h, vp, dirty);
                }
                for &q in &v_ext { b.x(q); }
                if lzt_max > 0 { barrel_rot(b, &q_sh, &lzt, true); }
            };
            b.begin(); emit_v(b, &p_v2); let vf = b.end();
            b.begin(); emit_v(b, &p_v1); let vr = b.end();
            b.play(&vf, false);
            for i in 0..w { b.cx(v_ext[guard_v + i], v_reg[i]); }
            b.play(&vr, true);

            barrel_rot(b, r_top, &lzr, true);
            let mut p_lz = Vec::with_capacity(p_v1.len() + v_ext.len() + q_pad.len());
            p_lz.extend_from_slice(&p_v1);
            p_lz.extend_from_slice(&v_ext);
            p_lz.extend_from_slice(&q_pad);
            if st > 1 {
                clz_probe_pool(b, tj_top, &lzt, lzt_max, Some(step0_ok), tmp, &p_lz, dirty);
            }
            clz_probe_pool(b, r_top, &lzr, lzr_max, Some(step0_ok), tmp, &p_lz, dirty);
            b.free_n(&p_uv);
            b.free_n(&q_pad);
            b.free_n(&v_ext);
        }
        b.free(tmp);
        b.free_n(&lzt);
        b.free_n(&lzr);
        b.free_n(&v_reg);
    };

    let prep_uv_shared = |b: &mut B, v_ext: &[QubitId], u_ext: &[QubitId], inv: bool| {
        let lzr = b.alloc_n(5);
        let lzt = b.alloc_n(5);
        let tmp = b.alloc();
        let l_v = w + guard_v;
        let q_pad = b.alloc_n(lzt_max);
        let p_uv = b.alloc_n(q_cap.saturating_sub(b.live as usize).min(l_v + 8));
        let mut p_work = Vec::with_capacity(pool.len() + p_uv.len() + y_hi_zeros.len());
        p_work.extend_from_slice(pool);
        p_work.extend_from_slice(&p_uv);
        p_work.extend_from_slice(y_hi_zeros);
        // u_ext is |0> during both v_tp(false) and v_tp(true); q_pad is |0> during BOTH lz_rec(false)/(true) and u_tp!
        let mut p_v_work = Vec::with_capacity(p_work.len() + u_ext.len());
        p_v_work.extend_from_slice(&p_work);
        p_v_work.extend_from_slice(u_ext);
        let mut p_u_work = Vec::with_capacity(p_work.len() + q_pad.len());
        p_u_work.extend_from_slice(&p_work);
        p_u_work.extend_from_slice(&q_pad);
        let p_lz_work = &p_u_work;

        let q_lo = (b_len + 1).saturating_sub(l_v + lzt_max);
        let mut q_sh: Vec<QubitId> = Vec::with_capacity(ti - q_lo + lzt_max);
        q_sh.extend_from_slice(&q_reg[q_lo..ti]);
        q_sh.extend_from_slice(&q_pad);
        let s_v = (sr + b_len).saturating_sub(l_v);
        let s_v_sub = s_v.saturating_sub(q_lo);

        b.begin();
        clz_probe_pool(b, r_top, &lzr, lzr_max, Some(step0_ok), tmp, &p_lz_work, dirty);
        if st > 1 {
            clz_probe_pool(b, tj_top, &lzt, lzt_max, Some(step0_ok), tmp, &p_lz_work, dirty);
        }
        let lz_rec = b.end();

        b.begin();
        barrel_rot(b, r_top, &lzr, false);
        let rot_r = b.end();

        b.begin();
        if st > 1 { barrel_rot(b, tj_top, &lzt, false); }
        let rot_tj = b.end();

        b.begin();
        if lzt_max > 0 { barrel_rot(b, &q_sh, &lzt, false); }
        let rot_q = b.end();

        b.begin();
        if use_signed {
            if q_sh.len() >= r_top.len() {
                top_prod_acc_signed_zero_out(b, v_ext, &q_sh, r_top, s_v_sub, false, c0, h, &p_v_work, dirty);
            } else {
                top_prod_acc_signed_zero_out(b, v_ext, r_top, &q_sh, s_v_sub, false, c0, h, &p_v_work, dirty);
            }
        } else {
            top_prod_acc(b, v_ext, r_top, &q_sh, s_v_sub, false, c0, h, &p_v_work, dirty);
        }
        for &q in v_ext { b.x(q); }
        let v_tp = b.end();

        let s_d = (sr + st).saturating_sub(w + guard);
        b.begin();
        if s_d > 0 && !use_signed {
            for bit in 0..5 {
                if ((bias >> bit) & 1) == 1 { b.x(u_ext[bit]); }
            }
        }
        if use_signed {
            top_prod_acc_signed_zero_out(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_u_work, dirty);
        } else {
            top_prod_acc(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_u_work, dirty);
        }
        let u_tp = b.end();

        b.play(&lz_rec, false);
        b.play(&rot_r, false);
        if !inv {
            b.play(&rot_q, false);
            b.play(&v_tp, false);
            b.play(&rot_q, true);
            b.play(&rot_tj, false);
            b.play(&u_tp, false);
            b.play(&rot_tj, true);
        } else {
            b.play(&rot_tj, false);
            b.play(&u_tp, true);
            b.play(&rot_tj, true);
            b.play(&rot_q, false);
            b.play(&v_tp, true);
            b.play(&rot_q, true);
        }
        b.play(&rot_r, true);
        b.play(&lz_rec, true);

        b.free_n(&p_uv);
        b.free_n(&q_pad);
        b.free(tmp);
        b.free_n(&lzt);
        b.free_n(&lzr);
    };

    let hist_sum: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
    let mut min_pad_qh = 1usize;
    let mut min_pad_qt = 1usize;
    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        if s + 1 == m_lim && qs_w == 1 { continue; }
        let fut_q: usize = (s + 1..m_lim).map(|k| fib_e_bits(b_step, k)).sum();
        let fut_ok = m_lim - 1 - s;
        min_pad_qh = min_pad_qh.max((qs_w + 1).saturating_sub(fut_q + fut_ok));
        min_pad_qt = min_pad_qt.max((qs_w + 1).saturating_sub((b_step - qs_w) + fut_ok));
    }
    let min_ex_qh = min_pad_qh.saturating_sub(pool.len());
    let min_ex_qt = min_pad_qt.saturating_sub(pool.len());
    let qh_body = (3 * b_step + m_lim + hist_sum + 5 + min_ex_qh).max(lzt_max + 11);
    let qt_body = (4 * b_step + m_lim + 5 + min_ex_qt).max(lzt_max + 11);

    let live0 = b.live as usize;
    let direct_uv = (w + guard_v) + (w + guard);
    let sep_uv = w + (w + guard);
    let sep_v_ok = (live0 + w + (w + guard_v) + lzt_max + 11) <= q_cap;
    // Prefer direct_v + qh only when pool stays well-fed (slack >= 16); otherwise sep_v + qh beats starved direct_v!
    let (use_direct_v, use_q_hist) = if (live0 + direct_uv + qh_body + 16) <= q_cap {
        (true, true)
    } else if b_step >= 4 && sep_v_ok && (live0 + sep_uv + qh_body) <= q_cap {
        (false, true)
    } else if (live0 + direct_uv + qh_body) <= q_cap {
        (true, true)
    } else if (live0 + direct_uv + qt_body) <= q_cap {
        (true, false)
    } else if sep_v_ok && (live0 + sep_uv + qh_body) <= q_cap {
        (false, true)
    } else {
        (false, false)
    };

    let (v_storage, u_ext) = if use_direct_v {
        let v_ext = b.alloc_n(w + guard_v);
        let u_ext = b.alloc_n(w + guard);
        prep_uv_shared(b, &v_ext, &u_ext, false);
        (v_ext, u_ext)
    } else {
        prep_sep_v_u(b)
    };
    let v_reg: &[QubitId] = if use_direct_v {
        &v_storage[guard_v..guard_v + w]
    } else {
        &v_storage
    };
    let u_reg = &u_ext[guard..];

    let b_p = b.alloc_n(b_step);
    let d_p = b.alloc_n(b_step);
    let m_par_p = b.alloc();
    let ok = b.alloc_n(m_lim);
    let q_hist: Vec<Vec<QubitId>> = if use_q_hist {
        (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect()
    } else {
        vec![]
    };
    let q_tmp = if use_q_hist { vec![] } else { b.alloc_n(b_step) };
    let v_nz = b.alloc();
    let g_run = b.alloc();
    let g_undo = b.alloc();
    let tmp = b.alloc();
    let u_ge_v = g_undo; // disjoint lifetimes: u_ge_v zeroed before g_undo computed!

    let ck_w = 28usize;
    let ck_sh = ti.saturating_sub(ck_w);
    let ti_hi_bits = ti - ck_sh;
    let th_prev = &y_reg[ck_sh..ti];
    let th_cur = &q_reg[ck_sh..ti];
    let th_ovf = b.alloc_n(b_step);
    let mut th_ext = Vec::with_capacity(ti_hi_bits + b_step);
    th_ext.extend_from_slice(th_prev);
    th_ext.extend_from_slice(&th_ovf);

    let emit_cp = c_p_col.is_some() && use_q_hist && (b.live as usize + 2 * b_step + min_ex_qh) <= q_cap;
    let a_p = if emit_cp { b.alloc_n(b_step) } else { vec![] };
    let c_p = if emit_cp { b.alloc_n(b_step) } else { vec![] };

    let min_ex = if use_q_hist { min_ex_qh } else { min_ex_qt };
    // Exact Fibonacci u_ge_v pruning + strictly-local history bits (credit: lane-A-v8c-census 3cf75cb):
    let mut uge_slot: Vec<Option<usize>> = vec![None; m_lim];
    let mut n_uge_need = 0usize;
    for s in 0..m_lim {
        let is_last_q1 = s + 1 == m_lim && fib_e_bits(b_step, s) == 1;
        if !is_last_q1 && !fib_u_ge_v_redundant(b_step, s) {
            uge_slot[s] = Some(n_uge_need);
            n_uge_need += 1;
        }
    }
    let last_is_q1 = m_lim > 0 && fib_e_bits(b_step, m_lim - 1) == 1;
    let n_vnz_hist = if last_is_q1 { m_lim.saturating_sub(1) } else { m_lim };
    let n_qnz_hist = if last_is_q1 { m_lim.saturating_sub(1) } else { m_lim };
    let keep_vnz = n_vnz_hist > 0 && q_cap.saturating_sub(b.live as usize) >= n_vnz_hist + min_ex.max(w.saturating_sub(4));
    let v_nz_hist = if keep_vnz { b.alloc_n(n_vnz_hist) } else { vec![] };
    let keep_uge = n_uge_need > 0 && q_cap.saturating_sub(b.live as usize) >= n_uge_need + min_ex.max(w.saturating_sub(4));
    let u_ge_hist = if keep_uge { b.alloc_n(n_uge_need) } else { vec![] };
    let keep_qnz = n_qnz_hist > 0 && q_cap.saturating_sub(b.live as usize) >= n_qnz_hist + min_ex.max(w + 4);
    let q_nz_hist = if keep_qnz { b.alloc_n(n_qnz_hist) } else { vec![] };
    let p1_extra = b.alloc_n(q_cap.saturating_sub(b.live as usize).min(256).max(min_ex));
    let mut p1_pool = pool.to_vec();
    p1_pool.extend_from_slice(&p1_extra);

    // Note: keep forward & reverse S1.1 pools strictly disjoint from output cols (a_col, c_col, m_par_col, c_p_col)
    // so any rare T2/T4 w-truncation residual can never be silently reset by Hmr(and_u) into a cl=0 phase-only failure!
    let run_p1 = |b: &mut B, base_pool: &[QubitId]| {
        b.cx(step0_ok, d_p[0]);
        if emit_cp { b.cx(step0_ok, a_p[0]); }

        for s in 0..m_lim {
            let qs_w = fib_e_bits(b_step, s);
            let q_sl: &[QubitId] = if use_q_hist { &q_hist[s] } else { &q_tmp[..qs_w] };
            let mut free_pad: Vec<QubitId> = Vec::with_capacity(hist_sum + m_lim + n_vnz_hist + n_uge_need + n_qnz_hist);
            if use_q_hist {
                for qh in &q_hist[s + 1..] { free_pad.extend_from_slice(qh); }
            } else {
                free_pad.extend_from_slice(&q_tmp[qs_w..]);
            }
            free_pad.extend_from_slice(&ok[s + 1..]);
            if keep_vnz && s + 1 < v_nz_hist.len() {
                free_pad.extend_from_slice(&v_nz_hist[s + 1..]);
            }
            if keep_uge {
                for k in s + 1..m_lim {
                    if let Some(idx) = uge_slot[k] { free_pad.push(u_ge_hist[idx]); }
                }
            }
            if keep_qnz && s + 1 < q_nz_hist.len() {
                free_pad.extend_from_slice(&q_nz_hist[s + 1..]);
            }
            let mat_pad_len = free_pad.len();
            // Strictly internal zeroed matrix scratch at s == 0, 1 (disjoint from all outputs -> ZERO Hmr risk!):
            if s == 0 {
                free_pad.extend_from_slice(&b_p);
                free_pad.extend_from_slice(&d_p[1..]);
                if emit_cp {
                    free_pad.extend_from_slice(&a_p[1..]);
                    free_pad.extend_from_slice(&c_p);
                }
            } else if s == 1 {
                free_pad.extend_from_slice(&b_p[1..]);
                if emit_cp {
                    free_pad.extend_from_slice(&c_p[1..]);
                }
            }
            let mat_pad = &free_pad[..mat_pad_len];
            let mut m_pool = Vec::with_capacity(base_pool.len() + mat_pad.len());
            m_pool.extend_from_slice(base_pool);
            m_pool.extend_from_slice(mat_pad);

            let mut s_pool = Vec::with_capacity(base_pool.len() + free_pad.len());
            s_pool.extend_from_slice(base_pool);
            s_pool.extend_from_slice(&free_pad);

            let use_nr_s = s_pool.len() >= qs_w + 1;
            let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
            let wu = if s == 0 { w } else { w - fib_v_drop(s - 1) };
            let wv = w - fib_v_drop(s);

            // Final-step qs_w == 1 shortcut: skip trailing uncompute of (u_ge_v, tmp, g_run, v_nz) — part_a(true) reverses them automatically!
            if s + 1 == m_lim && qs_w == 1 {
                nz_probe_pool(b, &v_reg[..wv], v_nz, None, &s_pool, dirty);
                b.and_c(prev_ok, v_nz, g_run);
                ge_probe_pool(b, &u_reg[..wu], &v_reg[..wv], q_sl[0], Some(g_run), c0, &s_pool, dirty);
                if wv < w {
                    ge_probe_pool(b, &u_reg[1..wu], &v_reg[..wv], u_ge_v, Some(q_sl[0]), c0, &s_pool, dirty);
                } else {
                    b.x(v_reg[w - 1]);
                    b.and_c(q_sl[0], v_reg[w - 1], tmp);
                    b.x(v_reg[w - 1]);
                    ge_probe_pool(b, &u_reg[1..], &v_reg[..w - 1], u_ge_v, Some(tmp), c0, &s_pool, dirty);
                }
                add_uncontrolled_tail(b, false, &th_ext[..ti_hi_bits], th_cur, &th_ext[ti_hi_bits..], c0, h, &s_pool, dirty);
                let mut ctrls = Vec::with_capacity(2 + th_ovf.len());
                ctrls.push(q_sl[0]);
                b.x(u_ge_v); ctrls.push(u_ge_v);
                for &q in &th_ovf { b.x(q); ctrls.push(q); }
                mcx_pool(b, &ctrls, ok[s], &s_pool, dirty);
                for &q in &th_ovf { b.x(q); }
                b.x(u_ge_v);

                cadd_fast(b, ok[s], &b_p, &d_p, b_step, c0, h, &m_pool, dirty);
                if emit_cp {
                    cadd_fast(b, ok[s], &a_p, &c_p, b_step, c0, h, &m_pool, dirty);
                }
                cswap_regs(b, ok[s], &b_p, &d_p);
                if emit_cp { cswap_regs(b, ok[s], &a_p, &c_p); }
                b.cx(ok[s], m_par_p);
                continue;
            }

            let v_nz_q = if keep_vnz { v_nz_hist[s] } else { v_nz };
            nz_probe_pool(b, &v_reg[..wv], v_nz_q, None, &s_pool, dirty);
            b.and_c(prev_ok, v_nz_q, g_run);

            if use_nr_s {
                div_rem_nr_with_pad(b, &u_reg[..wu], &v_reg[..wu], q_sl, Some(g_run), c0, h, base_pool, dirty, &free_pad);
            } else {
                div_rem_fixed(b, &u_reg[..wu], &v_reg[..wu], q_sl, Some(g_run), c0, h, &s_pool, dirty);
            }

            add_prod_signed(b, &th_ext, th_cur, q_sl, false, c0, h, &s_pool, dirty);

            let need_uge = uge_slot[s].is_some();
            let uge_q = if let Some(idx) = uge_slot[s] {
                if keep_uge { u_ge_hist[idx] } else { u_ge_v }
            } else {
                u_ge_v
            };
            let qnz_q = if keep_qnz { q_nz_hist[s] } else { tmp };
            if need_uge {
                ge_probe_pool(b, &u_reg[..wu], &v_reg[..wv], uge_q, None, c0, &s_pool, dirty);
            }
            nz_probe_pool(b, q_sl, qnz_q, None, &s_pool, dirty);
            let mut ctrls = Vec::with_capacity(3 + th_ovf.len());
            ctrls.push(g_run);
            if need_uge { b.x(uge_q); ctrls.push(uge_q); }
            ctrls.push(qnz_q);
            for &q in &th_ovf { b.x(q); ctrls.push(q); }
            mcx_pool(b, &ctrls, ok[s], &s_pool, dirty);
            for &q in &th_ovf { b.x(q); }
            if need_uge { b.x(uge_q); }
            if !keep_qnz {
                nz_probe_pool(b, q_sl, qnz_q, None, &s_pool, dirty);
            }
            if need_uge && !keep_uge {
                ge_probe_pool(b, &u_reg[..wu], &v_reg[..wv], uge_q, None, c0, &s_pool, dirty);
            }

            // Zero-Undo Theorem (V8-T3): when use_q_hist == true, on the first rejected step s* (ok[s*]==0),
            // all later steps have prev_ok==0 => g_run==0 (exact no-op on u_reg, th_ext, q_hist[s>s*]), and part_a
            // playing in reverse automatically restores (u_reg, th_ext, q_hist[s*])! Gate ONLY the tiny b_step-bit R updates on ok[s]!
            if !use_q_hist {
                b.x(ok[s]);
                b.and_c(g_run, ok[s], g_undo);
                b.x(ok[s]);
                if qs_w >= 3 && s_pool.len() >= qs_w + 3 {
                    let gq = &s_pool[..qs_w];
                    let p_sub = &s_pool[qs_w..];
                    for i in 0..qs_w { b.and_c(g_undo, q_sl[i], gq[i]); }
                    add_prod_signed(b, &th_ext, th_cur, gq, true, c0, h, p_sub, dirty);
                    for i in (0..qs_w).rev() { b.and_u(g_undo, q_sl[i], gq[i]); }
                } else {
                    for (k, &qk) in q_sl.iter().enumerate() {
                        if k < th_ext.len() {
                            let nm = th_cur.len().min(th_ext.len() - k);
                            b.and_c(g_undo, qk, tmp);
                            csub_fast(b, tmp, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, &s_pool, dirty);
                            b.and_u(g_undo, qk, tmp);
                        }
                    }
                }
                if use_nr_s {
                    div_rem_nr_inv_with_pad(b, &u_reg[..wu], &v_reg[..wu], q_sl, Some(g_undo), c0, h, base_pool, dirty, &free_pad);
                } else {
                    div_rem_inv(b, &u_reg[..wu], &v_reg[..wu], q_sl, Some(g_undo), c0, h, &s_pool, dirty);
                }
                b.x(ok[s]);
                b.and_u(g_run, ok[s], g_undo);
                b.x(ok[s]);
            }

            b.and_u(prev_ok, v_nz_q, g_run);
            if !keep_vnz {
                nz_probe_pool(b, &v_reg[..wv], v_nz_q, None, &s_pool, dirty);
            }

            if use_q_hist {
                if s == 0 {
                    for i in 0..q_sl.len().min(b_step) { b.ccx(ok[0], q_sl[i], b_p[i]); }
                } else if m_pool.len() >= qs_w + 1 {
                    let q_ok = &m_pool[..qs_w];
                    let p_r = &m_pool[qs_w..];
                    for i in 0..qs_w { b.and_c(ok[s], q_sl[i], q_ok[i]); }
                    add_prod_signed(b, &b_p, &d_p, q_ok, false, c0, h, p_r, dirty);
                    if emit_cp {
                        if s == 1 {
                            for i in 0..qs_w.min(b_step) { b.cx(q_ok[i], a_p[i]); }
                        } else {
                            add_prod_signed(b, &a_p, &c_p, q_ok, false, c0, h, p_r, dirty);
                        }
                    }
                    for i in (0..qs_w).rev() { b.and_u(ok[s], q_sl[i], q_ok[i]); }
                } else {
                    for (k, &qk) in q_sl.iter().enumerate() {
                        b.and_c(ok[s], qk, tmp);
                        if k < b_step {
                            cadd_fast(b, tmp, &b_p[k..], &d_p[..(b_step - k)], b_step - k, c0, h, &m_pool, dirty);
                            if emit_cp {
                                if s == 1 {
                                    b.cx(tmp, a_p[k]);
                                } else {
                                    cadd_fast(b, tmp, &a_p[k..], &c_p[..(b_step - k)], b_step - k, c0, h, &m_pool, dirty);
                                }
                            }
                        }
                        b.and_u(ok[s], qk, tmp);
                    }
                }
            } else if s == 0 {
                cswap_regs(b, ok[0], &b_p, q_sl);
            } else if s == 1 {
                let mut d_ctrls = Vec::with_capacity(b_step);
                d_ctrls.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                mcx_pool(b, &d_ctrls, tmp, &m_pool, dirty);
                for &q in &d_p[1..] { b.x(q); }

                b.cx(tmp, b_p[0]);
                if use_nr_s {
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, base_pool, dirty, mat_pad);
                } else {
                    div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, &m_pool, dirty);
                }
                add_const_1_pool(b, &b_p, Some(tmp), false, &m_pool, dirty);

                let mut d_ctrls2 = Vec::with_capacity(b_step);
                d_ctrls2.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                mcx_pool(b, &d_ctrls2, tmp, &m_pool, dirty);
                for &q in &d_p[1..] { b.x(q); }
            } else {
                if use_nr_s {
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, base_pool, dirty, mat_pad);
                } else {
                    div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, &m_pool, dirty);
                }
            }

            cswap_regs(b, ok[s], &u_reg[..wv], &v_reg[..wv]);
            cswap_regs(b, ok[s], th_prev, th_cur);
            cswap_regs(b, ok[s], &b_p, &d_p);
            if emit_cp { cswap_regs(b, ok[s], &a_p, &c_p); }
            b.cx(ok[s], m_par_p);
        }
    };

    b.begin();
    run_p1(b, &p1_pool);
    let part_a = b.end();
    b.play(&part_a, false);
    for i in 0..b_step {
        b.cx(b_p[i], a_col[i]);
        b.cx(d_p[i], c_col[i]);
    }
    if emit_cp {
        let cp_dst = c_p_col.unwrap();
        for i in 0..b_step { b.cx(c_p[i], cp_dst[i]); }
    }
    b.cx(m_par_p, m_par_col);
    b.cx(step0_ok, m_par_col);
    b.play(&part_a, true);

    b.free_n(&p1_extra);
    b.free_n(&q_nz_hist);
    b.free_n(&u_ge_hist);
    b.free_n(&v_nz_hist);
    b.free_n(&c_p);
    b.free_n(&a_p);
    b.free_n(&th_ovf);
    b.free(tmp);
    b.free(g_undo);
    b.free(g_run);
    b.free(v_nz);
    b.free_n(&q_tmp);
    for qh in q_hist.iter().rev() { b.free_n(qh); }
    b.free_n(&ok);
    b.free(m_par_p);
    b.free_n(&d_p);
    b.free_n(&b_p);

    if use_direct_v {
        prep_uv_shared(b, &v_storage, &u_ext, true);
        b.free_n(&u_ext);
        b.free_n(&v_storage);
    } else {
        unprep_sep_v_u(b, v_storage, u_ext);
    }
    emit_cp
}

pub fn substep11_predict_and_advance(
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
    m_par_col: QubitId,  // |0> -> m_par_col
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let a_len = r_reg.len();
    let b_len = tprev.max(1);
    let guard = 2usize;
    let use_signed = w >= 21;
    let bias = (w + guard) / 4 + 1;
    let lzt_max = (if tprev < 64 { 22usize } else { 19usize }).min(b_len.saturating_sub(1));
    let lzr_max = 26usize.min(a_len.saturating_sub(1));
    let sr = a_len.min(w + 28);
    let st = b_len.min(w + 26);
    let r_top = &r_reg[a_len - sr..];
    let tj_top = &y_reg[b_len - st..b_len];

    // --- PART A: Ultra-tight read-only prediction of (a_col = b_p, c_col = d_p, m_par_col = m_par_p ^ step0_ok) ---
    // Delayed u_ext allocation + direct u_ext (zero u_reg copy: -w Q AND 2x fewer do_u top_prod calls!)
    {
        let do_v = |b: &mut B, v_dst: &[QubitId]| {
            let lzr = b.alloc_n(5);
            let lzt = b.alloc_n(5);
            let tmp = b.alloc();
            let p_buf = b.alloc_n(w + lzt_max + guard);

            b.begin();
            v2_probe_g(b, &r_top.iter().rev().copied().collect::<Vec<_>>(), &lzr, lzr_max, Some(step0_ok), tmp, dirty);
            if st > 1 {
                v2_probe_g(b, &tj_top.iter().rev().copied().collect::<Vec<_>>(), &lzt, lzt_max, Some(step0_ok), tmp, dirty);
            }
            barrel_rot(b, r_top, &lzr, false);
            let s_u1 = (sr + b_len).saturating_sub(w + lzt_max + guard);
            if use_signed {
                if q_reg.len() >= r_top.len() {
                    top_prod_acc_signed_zero_out(b, &p_buf, q_reg, r_top, s_u1, false, c0, h, pool, dirty);
                } else {
                    top_prod_acc_signed_zero_out(b, &p_buf, r_top, q_reg, s_u1, false, c0, h, pool, dirty);
                }
            } else {
                top_prod_acc(b, &p_buf, r_top, q_reg, s_u1, false, c0, h, pool, dirty);
            }
            for &q in &p_buf { b.x(q); }
            if lzt_max > 0 { barrel_rot(b, &p_buf[guard..], &lzt, false); }
            let v_rec = b.end();
            b.play(&v_rec, false);
            for i in 0..w { b.cx(p_buf[guard + lzt_max + i], v_dst[i]); }
            b.play(&v_rec, true);

            b.free_n(&p_buf);
            b.free(tmp);
            b.free_n(&lzt);
            b.free_n(&lzr);
        };

        let u_prep = |b: &mut B, u_ext: &[QubitId], inv: bool| {
            let lzr = b.alloc_n(5);
            let lzt = b.alloc_n(5);
            let tmp = b.alloc();

            b.begin();
            v2_probe_g(b, &r_top.iter().rev().copied().collect::<Vec<_>>(), &lzr, lzr_max, Some(step0_ok), tmp, dirty);
            if st > 1 {
                v2_probe_g(b, &tj_top.iter().rev().copied().collect::<Vec<_>>(), &lzt, lzt_max, Some(step0_ok), tmp, dirty);
                barrel_rot(b, tj_top, &lzt, false);
            }
            barrel_rot(b, r_top, &lzr, false);
            let rot_rec = b.end();

            let s_d = (sr + st).saturating_sub(w + guard);
            b.begin();
            if s_d > 0 && !use_signed {
                for bit in 0..5 {
                    if ((bias >> bit) & 1) == 1 { b.x(u_ext[bit]); }
                }
            }
            if use_signed {
                top_prod_acc_signed_zero_out(b, u_ext, r_top, tj_top, s_d, false, c0, h, pool, dirty);
            } else {
                top_prod_acc(b, u_ext, r_top, tj_top, s_d, false, c0, h, pool, dirty);
            }
            let tp_rec = b.end();

            b.play(&rot_rec, false);
            b.play(&tp_rec, inv);
            b.play(&rot_rec, true);

            b.free(tmp);
            b.free_n(&lzt);
            b.free_n(&lzr);
        };

        let v_reg = b.alloc_n(w);
        do_v(b, &v_reg);
        let u_ext = b.alloc_n(w + guard);
        u_prep(b, &u_ext, false);
        let u_reg = &u_ext[guard..];

        // Phase A2: Running (th_prev, th_cur) + (b_p, d_p)-only Lehmer loop!
        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let m_par_p = b.alloc();
        let ok = b.alloc_n(m_lim);
        let q_tmp = b.alloc_n(b_step);
        let v_nz = b.alloc();
        let g_run = b.alloc();
        let g_undo = b.alloc();
        let tmp = b.alloc();
        let u_ge_v = b.alloc();

        // Zero-allocation in-place top-slice (th_prev, th_cur) directly on (y_reg, q_reg) (-56 Q!)
        // Restored bit-for-bit by `b.play(&part_a, true)`!
        let ck_w = 28usize;
        let ck_sh = ti.saturating_sub(ck_w);
        let ti_hi_bits = ti - ck_sh;
        let th_prev = &y_reg[ck_sh..ti];
        let th_cur = &q_reg[ck_sh..ti];
        let th_ovf = b.alloc_n(b_step + 1);
        let mut th_ext = Vec::with_capacity(ti_hi_bits + b_step + 1);
        th_ext.extend_from_slice(th_prev);
        th_ext.extend_from_slice(&th_ovf);

        b.begin();
        // Init d_p = 1 (b_p = 0) when step0_ok == 1; (th_prev, th_cur) already hold (tj_hi, t1_hi)!
        b.cx(step0_ok, d_p[0]);

        for s in 0..m_lim {
            let qs_w = fib_e_bits(b_step, s);
            let q_sl = &q_tmp[..qs_w];
            let use_nr_s = pool.len() >= qs_w + 2;
            let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
            nz_probe(b, &v_reg, v_nz, None, dirty);
            b.and_c(prev_ok, v_nz, g_run);

            // 1. q_sl = u // v, u <- u % v (when g_run == 1)
            if use_nr_s {
                div_rem_nr(b, &u_reg, &v_reg, q_sl, Some(g_run), c0, h, pool, dirty);
            } else {
                div_rem_fixed(b, &u_reg, &v_reg, q_sl, Some(g_run), c0, h, pool, dirty);
            }

            // 2. th_ext += q_sl * th_cur (q_sl == 0 whenever g_run == 0!)
            for (k, &qk) in q_sl.iter().enumerate() {
                if k < th_ext.len() {
                    let nm = th_cur.len().min(th_ext.len() - k);
                    cadd_fast(b, qk, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, pool, dirty);
                }
            }

            // 3. ok[s] = g_run & ![u >= v] & [q_sl != 0] & [th_ovf == 0]
            ge_probe_pool(b, &u_reg, &v_reg, u_ge_v, None, c0, pool, dirty);
            nz_probe_pool(b, q_sl, tmp, None, pool, dirty);
            let mut ctrls = Vec::with_capacity(3 + th_ovf.len());
            ctrls.push(g_run);
            b.x(u_ge_v); ctrls.push(u_ge_v);
            ctrls.push(tmp);
            for &q in &th_ovf { b.x(q); ctrls.push(q); }
            mcx_pool(b, &ctrls, ok[s], pool, dirty);
            for &q in &th_ovf { b.x(q); }
            b.x(u_ge_v);
            nz_probe_pool(b, q_sl, tmp, None, pool, dirty);
            ge_probe_pool(b, &u_reg, &v_reg, u_ge_v, None, c0, pool, dirty);

            // 4. Undo steps 2 and 1 on g_undo = g_run & !ok[s]
            b.x(ok[s]);
            b.and_c(g_run, ok[s], g_undo);
            b.x(ok[s]);
            for (k, &qk) in q_sl.iter().enumerate() {
                if k < th_ext.len() {
                    let nm = th_cur.len().min(th_ext.len() - k);
                    b.and_c(g_undo, qk, tmp);
                    csub_fast(b, tmp, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, pool, dirty);
                    b.and_u(g_undo, qk, tmp);
                }
            }
            if use_nr_s {
                div_rem_nr_inv(b, &u_reg, &v_reg, q_sl, Some(g_undo), c0, h, pool, dirty);
            } else {
                div_rem_inv(b, &u_reg, &v_reg, q_sl, Some(g_undo), c0, h, pool, dirty);
            }
            b.x(ok[s]);
            b.and_u(g_run, ok[s], g_undo);
            b.x(ok[s]);

            // Uncompute g_run and v_nz BEFORE swapping (u_reg, v_reg)
            b.and_u(prev_ok, v_nz, g_run);
            nz_probe_pool(b, &v_reg, v_nz, None, pool, dirty);

            // 5. Update b_p += q_sl * d_p AND erase q_sl -> |0> (ZERO a_p/c_p/x_new/x_cur!)
            if s == 0 {
                cswap_regs(b, ok[0], &b_p, q_sl);
            } else if s == 1 {
                let mut d_ctrls = Vec::with_capacity(b_step);
                d_ctrls.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                mcx_pool(b, &d_ctrls, tmp, pool, dirty);
                for &q in &d_p[1..] { b.x(q); }

                b.cx(tmp, b_p[0]);
                if use_nr_s {
                    div_rem_nr_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, dirty);
                } else {
                    div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, dirty);
                }
                add_const_1_pool(b, &b_p, Some(tmp), false, pool, dirty);

                let mut d_ctrls2 = Vec::with_capacity(b_step);
                d_ctrls2.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                mcx_pool(b, &d_ctrls2, tmp, pool, dirty);
                for &q in &d_p[1..] { b.x(q); }
            } else {
                if use_nr_s {
                    div_rem_nr_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, pool, dirty);
                } else {
                    div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, pool, dirty);
                }
            }

            // 6. Swap (u_reg, v_reg), (th_prev, th_cur), (b_p, d_p), flip m_par_p!
            cswap_regs(b, ok[s], &u_reg, &v_reg);
            cswap_regs(b, ok[s], th_prev, th_cur);
            cswap_regs(b, ok[s], &b_p, &d_p);
            b.cx(ok[s], m_par_p);
        }

        let part_a = b.end();
        b.play(&part_a, false);

        // Copy outputs out: (a_col = b_p, c_col = d_p, m_par_col = m_par_p ^ step0_ok)
        for i in 0..b_step {
            b.cx(b_p[i], a_col[i]);
            b.cx(d_p[i], c_col[i]);
        }
        b.cx(m_par_p, m_par_col);
        b.cx(step0_ok, m_par_col);

        b.play(&part_a, true);

        b.free_n(&th_ovf);
        b.free(u_ge_v);
        b.free(tmp);
        b.free(g_undo);
        b.free(g_run);
        b.free(v_nz);
        b.free_n(&q_tmp);
        b.free_n(&ok);
        b.free(m_par_p);
        b.free_n(&d_p);
        b.free_n(&b_p);

        // Uncompute u_ext FIRST (freeing u_ext before do_v allocates p_buf -> -w Q!), then v_reg!
        u_prep(b, &u_ext, true);
        b.free_n(&u_ext);
        do_v(b, &v_reg);
        b.free_n(&v_reg);
    }

    // --- PART B: Compute (a_p_out, c_p_out) from (a_col, c_col, m_par_p), unimodular update, uncompute ---
    let a_p_out = b.alloc_n(b_step);
    let c_p_out = b.alloc_n(b_step);
    b.cx(step0_ok, m_par_col); // m_par_col temporarily holds m_par_p!
    uncompute_ac_from_bd(b, &a_p_out, &c_p_out, a_col, c_col, m_par_col, step0_ok, m_lim, c0, h, pool, dirty);

    let has_m1 = b.alloc();
    let ez = b.alloc_n(4);
    let tmp = b.alloc();
    let g_and = b.alloc();
    let y_pad = b.alloc_n(b_step);
    let mut y_ext = Vec::with_capacity(ti + b_step);
    y_ext.extend_from_slice(y_reg);
    y_ext.extend_from_slice(&y_pad);

    nz_probe(b, &c_p_out, has_m1, None, dirty);

    // 1. y_ext <- c_p_out * y_ext + c_col * q_reg (= t_{jp} < 2^{ti})
    let ec_lim = b_step - 1;
    b.begin();
    v2_probe_g(b, &c_p_out, &ez, ec_lim, Some(has_m1), tmp, dirty);
    let pc = b.end();
    b.play(&pc, false);
    barrel_rot(b, &c_p_out, &ez, true);
    barrel_rot(b, &y_ext, &ez, false);
    // When has_m1 == 0, c_p_out == 0 (c_p_out[1..] == 0, ez == 0), so ungated mul_odd_small_exact is exact!
    mul_odd_small_exact(b, &y_ext, &c_p_out, None, g_and, c0, h, pool, dirty);
    barrel_rot(b, &c_p_out, &ez, false);
    b.play(&pc, true);

    for (k, &dk) in c_col.iter().enumerate() {
        if k < y_ext.len() {
            let nm = q_reg.len().min(y_ext.len() - k);
            b.and_c(dk, has_m1, g_and);
            cadd_fast(b, g_and, &y_ext[k..], &q_reg[..nm], ti + b_step, c0, h, pool, dirty);
            b.and_u(dk, has_m1, g_and);
        }
    }

    // 2. Swap y_reg[0..ti] <-> q_reg[0..ti] controlled on has_m1 -> q_reg = t_{jp}, y_reg = t_{j+1}!
    cswap_regs(b, has_m1, y_reg, q_reg);

    // 3. qy_to_tj_fast_g^{-1} with (a_p_out, c_p_out, m_par_p): y_reg: t_{j+1} -> t_{jp-1}!
    b.begin();
    qy_to_tj_fast_g(b, &y_ext, q_reg, &a_p_out, &c_p_out, m_par_col, has_m1, ti + b_step, &ez, tmp, g_and, c0, h, pool, dirty);
    let qy_p_rec = b.end();
    b.play(&qy_p_rec, true);

    // 4. Uncompute has_m1 and FREE y_pad/ez/tmp/g_and/has_m1 BEFORE uncompute_ac_from_bd (-b_step - 7 Q!)
    nz_probe(b, &c_p_out, has_m1, None, dirty);
    b.free_n(&y_pad);
    b.free(g_and);
    b.free(tmp);
    b.free_n(&ez);
    b.free(has_m1);
    uncompute_ac_from_bd(b, &a_p_out, &c_p_out, a_col, c_col, m_par_col, step0_ok, m_lim, c0, h, pool, dirty);
    b.cx(step0_ok, m_par_col);
    b.free_n(&c_p_out);
    b.free_n(&a_p_out);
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
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    stage5_reverse_euclid_uncompute_cp(
        b, q_reg, y_reg, tprev, b_step, m_lim, a_col, c_col, None, m_par_col, c0, h, pool, dirty,
    );
}

pub fn stage5_reverse_euclid_uncompute_cp(
    b: &mut B,
    q_reg: &[QubitId], // len ti, holds t_{jp}
    y_reg: &[QubitId], // len ti, holds t_{jp-1}
    tprev: usize,
    b_step: usize,
    m_lim: usize,
    a_col: &[QubitId],
    c_col: &[QubitId],
    c_p_col: Option<&[QubitId]>,
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let s5_shift = super::lehmer_pl::s5_topslice_shift(tprev, b_step);
    let q_reg = &q_reg[s5_shift..];
    let y_reg = &y_reg[s5_shift..];
    let tprev = tprev - s5_shift;
    let tprev_cut = if tprev > 0 { tprev } else { 1 }; // Tprev = 2^{tprev} (or 2 at col 1)
    let cap = super::lehmer_pl::lehmer_q_cap();
    let ti_len = q_reg.len();
    const FIB_S5: [usize; 18] = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597];
    // Direct-write Stage 5 (V9-E): s==0 writes q_0 directly into rc (unconditionally |0>!), s==1 writes q_1 directly into ra
    // (unconditionally |0> after 0-T cx(!ok[0], ra[0])!) -> DELETES q_hist[0] & q_hist[1] (-2*B Q!) & 2x cswap_regs!
    let qh_w = |s: usize| -> usize {
        let w = fib_e_bits(b_step, s);
        if s < 2 || w == 1 { 0 } else { w }
    };
    let hist_sum: usize = (0..m_lim).map(qh_w).sum();
    let mut min_pad_qh = 1usize;
    let mut min_pad_qt = 1usize;
    let mut min_pad_bq = 1usize;
    let mut can_borrow_q_s5 = true;
    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        if s >= 2 && qs_w == 1 { continue; }
        let fut_q: usize = (s + 1..m_lim).map(qh_w).sum();
        let fut_ok = m_lim - 1 - s;
        let f_sh = (usize::BITS - 1 - FIB_S5[(s + 2).min(17)].leading_zeros()) as usize;
        let y_w_s = ti_len.saturating_sub(f_sh).max(tprev_cut).min(ti_len);
        let y_z = ti_len - y_w_s;
        let s_int_z = if s == 0 { 3 * b_step - 2 } else if s == 1 { 2 * b_step - 2 } else { 0 };
        min_pad_qh = min_pad_qh.max((qs_w + 1).saturating_sub(fut_q + fut_ok + y_z + s_int_z));
        min_pad_qt = min_pad_qt.max((qs_w + 1).saturating_sub((if s < 2 { b_step } else { b_step - qs_w }) + fut_ok + y_z + s_int_z));
        if s >= 2 {
            let fut_tot = fut_ok + y_z;
            if fut_tot < qs_w { can_borrow_q_s5 = false; }
            min_pad_bq = min_pad_bq.max((qs_w + 1).saturating_sub(fut_tot.saturating_sub(qs_w)));
        } else {
            min_pad_bq = min_pad_bq.max((qs_w + 1).saturating_sub(fut_ok + y_z + s_int_z));
        }
    }
    let body_qh = 4 * b_step + m_lim + hist_sum + 2;
    let avail_qh = cap.saturating_sub(b.live as usize + body_qh) + pool.len();
    // Only allocate q_hist when clean andc pool still saturates y_reg (else borrow/q_tmp frees hist_sum andc lanes!)
    let use_q_hist = (b.live as usize + body_qh + min_pad_qh.saturating_sub(pool.len())) <= cap
        && (avail_qh + 4 >= ti_len || hist_sum == 0 || b_step <= 3);
    let borrow_q_s5 = !use_q_hist && can_borrow_q_s5;

    let ra = b.alloc_n(b_step);
    let rb = b.alloc_n(b_step);
    let rc = b.alloc_n(b_step);
    let rd = b.alloc_n(b_step);
    let m_par_s5 = b.alloc();
    let ok = b.alloc_n(m_lim);
    let q_hist: Vec<Vec<QubitId>> = if use_q_hist {
        (0..m_lim).map(|s| b.alloc_n(qh_w(s))).collect()
    } else {
        vec![]
    };
    let q_tmp = if use_q_hist || borrow_q_s5 { vec![] } else { b.alloc_n(b_step) };
    let q_ge = b.alloc();
    let min_need = (if use_q_hist { min_pad_qh } else if borrow_q_s5 { min_pad_bq } else { min_pad_qt }).saturating_sub(pool.len() + 1);
    let extra_s5 = b.alloc_n(cap.saturating_sub(b.live as usize).min(256).max(min_need));
    let mut base_pool = Vec::with_capacity(pool.len() + extra_s5.len() + 1);
    base_pool.extend_from_slice(pool);
    base_pool.extend_from_slice(&extra_s5);
    base_pool.push(q_ge); // q_ge is |0> throughout all forward/reverse loop steps (+1 clean andc lane!)

    let run_step = |b: &mut B, s: usize, bp: &[QubitId]| {
        let qs_w = fib_e_bits(b_step, s);
        let f_sh = (usize::BITS - 1 - FIB_S5[(s + 2).min(17)].leading_zeros()) as usize;
        let q_w_s = if s == 0 { ti_len } else { ti_len.saturating_sub(fib_v_drop(s - 1)).max(tprev_cut).min(ti_len) };
        let y_w_s = ti_len.saturating_sub(f_sh).max(tprev_cut).min(ti_len);
        let y_zeros = &y_reg[y_w_s..ti_len];
        let mut free_pad: Vec<QubitId> = Vec::with_capacity(hist_sum + m_lim + y_zeros.len() + b_step);
        if use_q_hist {
            for qh in &q_hist[s + 1..] { free_pad.extend_from_slice(qh); }
        } else if !borrow_q_s5 {
            if s < 2 {
                free_pad.extend_from_slice(&q_tmp);
            } else {
                free_pad.extend_from_slice(&q_tmp[qs_w..]);
            }
        }
        free_pad.extend_from_slice(&ok[s + 1..]);
        free_pad.extend_from_slice(y_zeros);

        let mut div_pad_s5: Vec<QubitId> = Vec::with_capacity(free_pad.len() + 3 * b_step);
        div_pad_s5.extend_from_slice(&free_pad);
        if s == 0 {
            div_pad_s5.extend_from_slice(&ra[1..]);
            div_pad_s5.extend_from_slice(&rb);
            div_pad_s5.extend_from_slice(&rd[1..]);
        } else if s == 1 {
            div_pad_s5.extend_from_slice(&rb[1..]);
            div_pad_s5.extend_from_slice(&rc[1..]);
        }
        let mut s_pool = Vec::with_capacity(bp.len() + free_pad.len());
        s_pool.extend_from_slice(bp);
        s_pool.extend_from_slice(&free_pad);
        let sp = &s_pool;
        if tprev_cut < y_w_s {
            let mut nz_p = Vec::with_capacity(bp.len() + div_pad_s5.len());
            nz_p.extend_from_slice(bp);
            nz_p.extend_from_slice(&div_pad_s5);
            nz_probe_pool(b, &y_reg[tprev_cut..y_w_s], ok[s], None, &nz_p, dirty);
        }
        if qs_w == 1 && s >= 2 {
            if s + 1 < m_lim {
                csub_fast(b, ok[s], &q_reg[..q_w_s], &y_reg[..y_w_s], q_w_s, c0, h, sp, dirty);
                cswap_regs(b, ok[s], &q_reg[..y_w_s], &y_reg[..y_w_s]);
            }
            cadd_fast(b, ok[s], &ra, &rb, b_step, c0, h, sp, dirty);
            cadd_fast(b, ok[s], &rc, &rd, b_step, c0, h, sp, dirty);
            cswap_regs(b, ok[s], &ra, &rb);
            cswap_regs(b, ok[s], &rc, &rd);
            b.cx(ok[s], m_par_s5);
            return;
        }
        if s == 0 {
            // rc is unconditionally |0> -> write q_0 directly into rc (ZERO q_hist[0], ZERO q_tmp, ZERO cswap!)
            div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], &rc, Some(ok[0]), c0, h, bp, dirty, &div_pad_s5);
            cswap_regs(b, ok[0], &q_reg[..y_w_s], &y_reg[..y_w_s]);
        } else if s == 1 {
            // Flip ra[0] on !ok[0] -> ra is unconditionally |0> -> write q_1 directly into ra[..qs_w]!
            b.x(ok[0]);
            b.cx(ok[0], ra[0]);
            b.x(ok[0]);
            div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], &ra[..qs_w], Some(ok[1]), c0, h, bp, dirty, &div_pad_s5);
            cswap_regs(b, ok[1], &q_reg[..y_w_s], &y_reg[..y_w_s]);
            add_prod_signed(b, &rc, &rd, &ra[..qs_w], false, c0, h, sp, dirty);
            b.x(ok[0]);
            b.cx(ok[0], ra[0]);
            b.x(ok[0]);
        } else if use_q_hist {
            let q_sl = &q_hist[s];
            div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], q_sl, Some(ok[s]), c0, h, bp, dirty, &free_pad);
            cswap_regs(b, ok[s], &q_reg[..y_w_s], &y_reg[..y_w_s]);
            add_prod_signed(b, &ra, &rb, q_sl, false, c0, h, sp, dirty);
            add_prod_signed(b, &rc, &rd, q_sl, false, c0, h, sp, dirty);
        } else if borrow_q_s5 {
            let q_sl = &free_pad[..qs_w];
            let bq_pad = &free_pad[qs_w..];
            let mut bq_pool = Vec::with_capacity(bp.len() + bq_pad.len());
            bq_pool.extend_from_slice(bp);
            bq_pool.extend_from_slice(bq_pad);
            div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], q_sl, Some(ok[s]), c0, h, bp, dirty, bq_pad);
            cswap_regs(b, ok[s], &q_reg[..y_w_s], &y_reg[..y_w_s]);
            add_prod_signed(b, &ra, &rb, q_sl, false, c0, h, &bq_pool, dirty);
            div_rem_nr_inv_zero_q_with_pad(b, &rc, &rd, q_sl, Some(ok[s]), c0, h, bp, dirty, bq_pad);
        } else {
            let q_sl = &q_tmp[..qs_w];
            div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], q_sl, Some(ok[s]), c0, h, bp, dirty, &free_pad);
            cswap_regs(b, ok[s], &q_reg[..y_w_s], &y_reg[..y_w_s]);
            add_prod_signed(b, &ra, &rb, q_sl, false, c0, h, sp, dirty);
            div_rem_nr_inv_zero_q_with_pad(b, &rc, &rd, q_sl, Some(ok[s]), c0, h, bp, dirty, &free_pad);
        }
        cswap_regs(b, ok[s], &ra, &rb);
        cswap_regs(b, ok[s], &rc, &rd);
        b.cx(ok[s], m_par_s5);
    };

    // Forward & reverse Stage 5 pools MUST remain strictly disjoint from output cols (a_col, c_col, c_p_col, m_par_col)
    // so any rare S1.0/S1.1 mismatch residual can never be silently reset by Hmr(and_u) into a cl=0 phase-only failure!
    b.begin();
    b.x(ra[0]);
    b.x(rd[0]);
    for s in 0..m_lim {
        run_step(b, s, &base_pool);
    }
    let s5_fwd = b.end();
    b.play(&s5_fwd, false);

    // Erase (a_col, c_col, c_p_col, m_par_col) -> |0>!
    let mid_pool = &base_pool[..base_pool.len() - 1]; // exclude q_ge while q_ge is live!
    nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, mid_pool, dirty);
    for i in 0..b_step {
        b.ccx(q_ge, rb[i], a_col[i]);
        b.ccx(q_ge, rd[i], c_col[i]);
    }
    if let Some(cp) = c_p_col {
        for i in 0..b_step {
            b.ccx(q_ge, rc[i], cp[i]);
        }
    }
    b.cx(q_ge, m_par_col);
    b.ccx(q_ge, m_par_s5, m_par_col);
    nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, mid_pool, dirty);

    b.play(&s5_fwd, true);

    b.free_n(&extra_s5);
    b.free(q_ge);
    b.free_n(&q_tmp);
    for qh in q_hist.iter().rev() { b.free_n(qh); }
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

    // Stage 1.1: Realigned (D0, U1) Lehmer + unimodular update -> (t_{jp-1}, t_{jp}) + (a_col, c_col, m_par_col)
    substep11_predict_and_advance(
        b, &r_sl, &y_sl, &q_sl, tprev, ti, b_step, w, m_lim,
        step0_ok, &a_col, &c_col, m_par_col, c0, h, &pool, dirty,
    );
    let t2 = b.tof; let p2 = b.peak;

    // Update global parity sign_lane ^= m_par_col
    b.cx(m_par_col, sign_lane);

    // Stage 2-4: qy_to_tj_fast_g -> map_cp_fast_g -> qy_to_tj_fast_g^{-1} (all gated on step0_ok!)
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

        b.begin();
        qy_to_tj_fast_g(b, &y_ext, &q_sl, &a_col, &c_col, m_par_col, step0_ok, ti + b_step, &ez[..4], tmp, g_and, c0, h, &full_pool, &map_dirty);
        let qy_rec = b.end();
        b.play(&qy_rec, false);

        map_cp_fast_g(b, &z_ext, &q_sl, &y_ext, &c_col, m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);

        b.play(&qy_rec, true);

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
    stage5_reverse_euclid_uncompute(b, &q_sl, &y_sl, tprev, b_step, m_lim, &a_col, &c_col, m_par_col, c0, h, &pool, dirty);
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
    map_cp_fast_g(b, &y_ext, &r_sl, &q_sl, &[], one, one, emax, tail, &ez, tmp, g_and, c0, h, &pool, dirty);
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
        map_cp_fast_g(b, &q_ext, &y_sl, &r_sl, &[], one, b_sw, emax, tail, &ez, tmp, g_and, c0, h, &pool, dirty);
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
            let keep: std::collections::HashSet<u64> = a.iter().chain(d.iter()).chain(q.iter())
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
    fn lehmer_mul_odd_radix4_test() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next_u64 = || -> u64 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed ^ (seed >> 31)
        };
        let mut rand_bits = |n: usize| -> N {
            let mut v = N::ZERO;
            let mut bit = 0;
            while bit < n {
                let w = next_u64();
                let take = (n - bit).min(64);
                let mask = if take == 64 { u64::MAX } else { (1u64 << take) - 1 };
                v |= N::from(w & mask) << bit;
                bit += take;
            }
            v
        };

        // 1. Exact 64-shot verification across even & odd L, small & large m, tight & wide pool (with nonzero dirty!)
        for &(l, m, pl) in &[
            (160usize, 17usize, 90usize),
            (161, 17, 90),
            (220, 25, 115),
            (221, 32, 130),
            (180, 40, 120),
            (64, 3, 20),
            (65, 4, 24),
        ] {
            let modulus = N::from(1u64) << l;
            let mut cases: Vec<(N, N)> = Vec::with_capacity(64);
            for s in 0..64 {
                let xv = if s == 0 { N::ZERO } else if s == 1 { &modulus - N::from(1u64) } else { rand_bits(l) };
                let av = if s == 2 {
                    N::from(1u64)
                } else if s == 3 {
                    (N::from(1u64) << m) - N::from(1u64)
                } else {
                    rand_bits(m) | N::from(1u64)
                };
                cases.push((xv, av));
            }
            let dirty_vals: Vec<u64> = (0..260).map(|i| 0x517c_c1b7_2722_0a95u64.wrapping_mul((i as u64) + (l as u64) + 1)).collect();

            let mut b = B::new();
            let x = b.alloc_n(l);
            let a = b.alloc_n(m);
            let c0 = b.alloc();
            let h = b.alloc();
            let pool = b.alloc_n(pl);
            let dirty = b.alloc_n(260);
            // Use exact tail = l so all 64 shots (including adversarial 2^l-1) are 100% bit-exact!
            mul_odd_radix4(&mut b, &x, &a, l, 0, c0, h, &pool, &dirty);
            b.flush_dependency();
            let pk = b.peak as usize;
            let mut sim = run(&b.ops, pk, &|w| {
                for (i, &q) in dirty.iter().enumerate() { w[q.0 as usize] = dirty_vals[i]; }
                for (s, (xv, av)) in cases.iter().enumerate() {
                    put_n(w, &x, s, xv);
                    put_n(w, &a, s, av);
                }
            });
            assert_eq!(sim.phase, 0, "mul_odd_radix4 phase error (l={l}, m={m}, pl={pl})");
            for (s, (xv, av)) in cases.iter().enumerate() {
                let gx = get_n(&mut sim.q, &x, s);
                let ga = get_n(&mut sim.q, &a, s);
                let exp = (xv * av) % &modulus;
                assert_eq!(ga, *av, "a mutated shot {s} (l={l}, m={m})");
                assert_eq!(gx, exp, "x*a mismatch shot {s} (l={l}, m={m})");
            }
            for (i, &q) in dirty.iter().enumerate() {
                assert_eq!(sim.q[q.0 as usize], dirty_vals[i], "dirty[{i}] corrupted (l={l}, m={m})");
            }
            assert_eq!(sim.q[c0.0 as usize], 0, "c0 garbage");
            assert_eq!(sim.q[h.0 as usize], 0, "h garbage");
            for (i, &q) in pool.iter().enumerate() {
                assert_eq!(sim.q[q.0 as usize], 0, "pool[{i}] garbage (l={l}, m={m})");
            }

            // Also verify div_odd_radix4 inverse round-trip!
            let mut b2 = B::new();
            let x2 = b2.alloc_n(l); let a2 = b2.alloc_n(m);
            let c02 = b2.alloc(); let h2 = b2.alloc();
            let pool2 = b2.alloc_n(pl); let dirty2 = b2.alloc_n(260);
            div_odd_radix4(&mut b2, &x2, &a2, l, 0, c02, h2, &pool2, &dirty2);
            b2.flush_dependency();
            let mut sim2 = run(&b2.ops, b2.peak as usize, &|w| {
                for (i, &q) in dirty2.iter().enumerate() { w[q.0 as usize] = dirty_vals[i]; }
                for (s, (xv, av)) in cases.iter().enumerate() {
                    put_n(w, &x2, s, &((xv * av) % &modulus));
                    put_n(w, &a2, s, av);
                }
            });
            assert_eq!(sim2.phase, 0, "div_odd_radix4 phase error (l={l}, m={m})");
            for (s, (xv, _)) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim2.q, &x2, s), *xv, "div round-trip mismatch shot {s} (l={l}, m={m})");
            }
            eprintln!("mul_odd_radix4/div(l={l:3}, m={m:2}, pl={pl:3}, exact tail={l}): PASS 64/64 (0 phase, 0 garbage)!");
        }

        // 2. Benchmark table: mul_odd_small_exact vs mul_odd_signed vs mul_odd_radix4 (tail=31, L=220)
        eprintln!("\n=== BENCHMARK: L=220, tail=31 (small_exact vs signed vs radix4) ===");
        eprintln!("{:>3} {:>4} | {:>10} {:>10} {:>10} | {:>10}", "m", "pool", "small_ex", "signed", "radix4", "best_delta");
        for &pl in &[80usize, 110, 140, 170] {
            for &m in &[5usize, 8, 10, 12, 14, 16, 18, 22, 26, 32, 40, 50] {
                let l = 220usize;
                let t_small = {
                    let mut b = B::new();
                    let x = b.alloc_n(l); let a = b.alloc_n(m);
                    let g = b.alloc(); let c0 = b.alloc(); let h = b.alloc();
                    let pool = b.alloc_n(pl); let dirty = b.alloc_n(260);
                    mul_odd_small_exact(&mut b, &x, &a, None, g, c0, h, &pool, &dirty);
                    b.flush_dependency();
                    b.tof
                };
                let t_signed = {
                    let mut b = B::new();
                    let x = b.alloc_n(l); let a = b.alloc_n(m);
                    let g = b.alloc(); let c0 = b.alloc(); let h = b.alloc();
                    let pool = b.alloc_n(pl); let dirty = b.alloc_n(260);
                    mul_odd_signed(&mut b, &x, &a, 31, 0, g, c0, h, &pool, &dirty);
                    b.flush_dependency();
                    b.tof
                };
                let t_r4 = if pl >= 2 * m + 4 {
                    let mut b = B::new();
                    let x = b.alloc_n(l); let a = b.alloc_n(m);
                    let c0 = b.alloc(); let h = b.alloc();
                    let pool = b.alloc_n(pl); let dirty = b.alloc_n(260);
                    mul_odd_radix4(&mut b, &x, &a, 31, 0, c0, h, &pool, &dirty);
                    b.flush_dependency();
                    b.tof as i64
                } else {
                    -1
                };
                let best_vs_signed = if t_r4 > 0 { t_r4 - t_signed as i64 } else { 0 };
                eprintln!("{m:3} {pl:4} | {t_small:10} {t_signed:10} {t_r4:10} | {best_vs_signed:+10}");
            }
        }
    }

    /// Exhaustive bit-exact gate-level test comparing `top_prod_acc_signed_zero_out` vs `top_prod_acc_signed`!
    #[test]
    fn lehmer_top_prod_zero_out_exact_test() {
        let mut rng = Rng::new(7777);
        for &(al, bl, ol, s_shift, sub, pool_len) in &[
            (140usize, 117usize, 28usize, 229usize, false, 0usize),
            (140, 117, 28, 229, false, 20),
            (140, 117, 28, 229, true, 0),
            (140, 117, 28, 229, true, 16),
            (128, 128, 23, 233, false, 10),
            (128, 128, 23, 233, true, 10),
            (64, 50, 32, 82, false, 8),
            (64, 50, 32, 82, true, 8),
            (50, 40, 36, 54, false, 24),
            (30, 20, 26, 20, false, 0),
            (40, 35, 30, 30, false, 12),
            (40, 35, 30, 30, true, 12),
        ] {
            let mut b_ref = B::new();
            let a1 = b_ref.alloc_n(al); let b1 = b_ref.alloc_n(bl); let o1 = b_ref.alloc_n(ol);
            let c1 = b_ref.alloc(); let h1 = b_ref.alloc(); let p1 = b_ref.alloc_n(pool_len); let d1 = b_ref.alloc_n(ol + 4);
            top_prod_acc_signed(&mut b_ref, &o1, &a1, &b1, s_shift, sub, c1, h1, &p1, &d1);
            b_ref.flush_dependency();

            let mut b_new = B::new();
            let a2 = b_new.alloc_n(al); let b2 = b_new.alloc_n(bl); let o2 = b_new.alloc_n(ol);
            let c2 = b_new.alloc(); let h2 = b_new.alloc(); let p2 = b_new.alloc_n(pool_len); let d2 = b_new.alloc_n(ol + 4);
            top_prod_acc_signed_zero_out(&mut b_new, &o2, &a2, &b2, s_shift, sub, c2, h2, &p2, &d2);
            b_new.flush_dependency();

            let mut va_v = Vec::with_capacity(64); let mut vb_v = Vec::with_capacity(64); let mut vd_v = Vec::with_capacity(64);
            for shot in 0..64 {
                va_v.push(if shot == 0 { N::ZERO } else if shot == 1 { (N::from(1u64) << al) - N::from(1u64) } else { rng.below(al) });
                vb_v.push(if shot == 0 { N::ZERO } else if shot == 2 { (N::from(1u64) << bl) - N::from(1u64) } else { rng.below(bl) });
                vd_v.push(rng.below(ol + 4));
            }
            let init_ref = |w: &mut Vec<u64>| {
                for shot in 0..64 { put_n(w, &a1, shot, &va_v[shot]); put_n(w, &b1, shot, &vb_v[shot]); put_n(w, &d1, shot, &vd_v[shot]); }
            };
            let init_new = |w: &mut Vec<u64>| {
                for shot in 0..64 { put_n(w, &a2, shot, &va_v[shot]); put_n(w, &b2, shot, &vb_v[shot]); put_n(w, &d2, shot, &vd_v[shot]); }
            };
            let mut s1 = run(&b_ref.ops, b_ref.peak as usize, &init_ref);
            let mut s2 = run(&b_new.ops, b_new.peak as usize, &init_new);
            assert_eq!(s1.phase, 0);
            assert_eq!(s2.phase, 0);
            for shot in 0..64 {
                assert_eq!(get_n(&mut s1.q, &o1, shot), get_n(&mut s2.q, &o2, shot));
                assert_eq!(get_n(&mut s2.q, &p2, shot), N::ZERO);
                assert_eq!((s2.q[c2.0 as usize] >> shot) & 1, 0);
                assert_eq!((s2.q[h2.0 as usize] >> shot) & 1, 0);
            }
        }
    }

    #[test]
    fn lehmer_pool_probes_test() {
        let mut seed = 0x243f_6a88_85a3_08d3u64;
        let mut next_u64 = || -> u64 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed ^ (seed >> 31)
        };

        // 1. Test v2_probe_pool across full, recursive multi-level, and tight fallback, gated & ungated,
        //    PLUS mixed-pool forward-uncompute involution (compute with big pool, uncompute forward with tight pool)!
        for &pl in &[0usize, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 25, 26, 36] {
            for &gated in &[false, true] {
                let n = 32usize;
                let emax = 26usize;
                let w = 5usize;
                let mut cases: Vec<(u64, u64)> = Vec::with_capacity(64);
                for s in 0..64 {
                    let g = if !gated { 1u64 } else { (s as u64) & 1 };
                    let tz = if s < 32 { s } else { (next_u64() as usize) % 29 };
                    let x = if tz >= n { 0u64 } else { ((next_u64() | 1) << tz) & ((1u64 << n) - 1) };
                    cases.push((x, g));
                }
                let dirty_vals: Vec<u64> = (0..64).map(|i| 0x9e37_79b9u64.wrapping_mul((i as u64) + (pl as u64) + 3)).collect();

                let mut b = B::new();
                let x = b.alloc_n(n);
                let ez = b.alloc_n(w);
                let gq = if gated { Some(b.alloc()) } else { None };
                let tmp = b.alloc();
                let pool = b.alloc_n(pl);
                let dirty = b.alloc_n(64);
                v2_probe_pool(&mut b, &x, &ez, emax, gq, tmp, &pool, &dirty);
                b.flush_dependency();
                let tof_new = b.tof;

                let mut sim = run(&b.ops, b.peak as usize, &|wires| {
                    for (i, &q) in dirty.iter().enumerate() { wires[q.0 as usize] = dirty_vals[i]; }
                    for (s, &(xv, gv)) in cases.iter().enumerate() {
                        put_n(wires, &x, s, &N::from(xv));
                        if let Some(gg) = gq { if gv == 1 { wires[gg.0 as usize] |= 1 << s; } }
                    }
                });
                assert_eq!(sim.phase, 0, "v2_probe_pool phase error (pl={pl}, gated={gated})");
                for (s, &(xv, gv)) in cases.iter().enumerate() {
                    assert_eq!(get_n(&mut sim.q, &x, s), N::from(xv), "x mutated shot {s}");
                    let exp = if gv == 0 { 0 } else { (xv.trailing_zeros() as usize).min(emax).min(n) };
                    assert_eq!(get_n(&mut sim.q, &ez, s), N::from(exp as u64), "ez mismatch shot {s} (pl={pl}, gated={gated}, xv={xv:#x})");
                }
                for (i, &q) in pool.iter().enumerate() { assert_eq!(sim.q[q.0 as usize], 0, "pool[{i}] garbage"); }
                assert_eq!(sim.q[tmp.0 as usize], 0, "tmp garbage");
                for (i, &q) in dirty.iter().enumerate() { assert_eq!(sim.q[q.0 as usize], dirty_vals[i], "dirty[{i}] corrupted"); }

                // Mixed-pool XOR-involution check: compute with pl_big=30, uncompute FORWARD with pl!
                let mut b2 = B::new();
                let x2 = b2.alloc_n(n);
                let ez2 = b2.alloc_n(w);
                let gq2 = if gated { Some(b2.alloc()) } else { None };
                let tmp2 = b2.alloc();
                let pool2 = b2.alloc_n(30);
                let dirty2 = b2.alloc_n(64);
                v2_probe_pool(&mut b2, &x2, &ez2, emax, gq2, tmp2, &pool2, &dirty2);
                v2_probe_pool(&mut b2, &x2, &ez2, emax, gq2, tmp2, &pool2[..pl.min(30)], &dirty2);
                b2.flush_dependency();
                let mut sim2 = run(&b2.ops, b2.peak as usize, &|wires| {
                    for (i, &q) in dirty2.iter().enumerate() { wires[q.0 as usize] = dirty_vals[i]; }
                    for (s, &(xv, gv)) in cases.iter().enumerate() {
                        put_n(wires, &x2, s, &N::from(xv));
                        if let Some(gg) = gq2 { if gv == 1 { wires[gg.0 as usize] |= 1 << s; } }
                    }
                });
                assert_eq!(sim2.phase, 0, "v2_probe_pool mixed-pool phase error (pl={pl}, gated={gated})");
                for s in 0..64 {
                    assert_eq!(get_n(&mut sim2.q, &ez2, s), N::ZERO, "v2_probe_pool mixed-pool uncompute failed shot {s} (pl={pl}, gated={gated})");
                }
                if pl == 0 || pl == 5 || pl == 6 || pl == 11 || pl == 26 {
                    eprintln!("v2_probe_pool(emax=26, pl={pl:2}, gated={gated:5}): tof={tof_new:4} T PASS 64/64 + mixed-involution PASS");
                }
            }
        }

        // 2. Test nz_probe_pool + ge_probe_pool across tight/partial/full pool & equal/gt/lt lengths!
        for &(al, dl, pl, gated) in &[
            (28usize, 28usize, 0usize, false),
            (28, 28, 12, false),
            (28, 28, 28, false),
            (28, 28, 36, true),
            (40, 24, 30, true),
            (24, 40, 30, false),
            (24, 40, 10, true),
        ] {
            let mut cases: Vec<(u64, u64, u64)> = Vec::with_capacity(64);
            let ma = (1u64 << al) - 1;
            let md = (1u64 << dl) - 1;
            for s in 0..64 {
                let g = if !gated { 1u64 } else { (s as u64) & 1 };
                let av = if s < 4 { 0 } else if s < 8 { next_u64() & ma.min(md) } else { next_u64() & ma };
                let dv = if s == 0 { 0 } else if s < 8 { av } else { next_u64() & md };
                cases.push((av, dv, g));
            }
            let dirty_vals: Vec<u64> = (0..64).map(|i| 0x517c_c1b7u64.wrapping_mul((i as u64) + (pl as u64) + 7)).collect();

            let mut b = B::new();
            let a = b.alloc_n(al); let d = b.alloc_n(dl);
            let out_ge = b.alloc(); let out_nz = b.alloc();
            let gq = if gated { Some(b.alloc()) } else { None };
            let c0 = b.alloc();
            let pool = b.alloc_n(pl); let dirty = b.alloc_n(64);
            ge_probe_pool(&mut b, &a, &d, out_ge, gq, c0, &pool, &dirty);
            let t_ge = b.tof;
            nz_probe_pool(&mut b, &a, out_nz, gq, &pool, &dirty);
            let t_nz = b.tof - t_ge;
            b.flush_dependency();

            let mut sim = run(&b.ops, b.peak as usize, &|wires| {
                for (i, &q) in dirty.iter().enumerate() { wires[q.0 as usize] = dirty_vals[i]; }
                for (s, &(av, dv, gv)) in cases.iter().enumerate() {
                    put_n(wires, &a, s, &N::from(av));
                    put_n(wires, &d, s, &N::from(dv));
                    if let Some(gg) = gq { if gv == 1 { wires[gg.0 as usize] |= 1 << s; } }
                }
            });
            assert_eq!(sim.phase, 0, "ge/nz_probe_pool phase error ({al},{dl},{pl},{gated})");
            for (s, &(av, dv, gv)) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &a, s), N::from(av), "a mutated");
                assert_eq!(get_n(&mut sim.q, &d, s), N::from(dv), "d mutated");
                let exp_ge = if gv == 1 && av >= dv { 1 } else { 0 };
                let exp_nz = if gv == 1 && av != 0 { 1 } else { 0 };
                assert_eq!((sim.q[out_ge.0 as usize] >> s) & 1, exp_ge, "ge mismatch shot {s} ({al},{dl},{pl},{gated})");
                assert_eq!((sim.q[out_nz.0 as usize] >> s) & 1, exp_nz, "nz mismatch shot {s} ({al},{dl},{pl},{gated})");
            }
            assert_eq!(sim.q[c0.0 as usize], 0, "c0 garbage");
            for (i, &q) in pool.iter().enumerate() { assert_eq!(sim.q[q.0 as usize], 0, "pool[{i}] garbage"); }
            for (i, &q) in dirty.iter().enumerate() { assert_eq!(sim.q[q.0 as usize], dirty_vals[i], "dirty[{i}] corrupted"); }
            eprintln!("ge/nz_probe_pool({al:2},{dl:2}, pl={pl:2}, gated={gated:5}): ge={t_ge:3} T | nz={t_nz:3} T PASS 64/64");
        }
    }

    #[test]
    fn lehmer_nr_zeropad_inplace_test() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next_u64 = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        // 1. Test Zero-Pad div_rem_nr / div_rem_nr_inv (including q_in != 0 on g==0!) & zero extra Q alloc!
        for &(al, dl, ql, pl, gated) in &[
            (25usize, 24usize, 10usize, 0usize, false),
            (25, 24, 10, 1, true),
            (25, 24, 10, 6, true),
            (25, 24, 10, 40, true),
            (27, 24, 10, 1, true),
            (24, 24, 10, 1, false),
            (24, 24, 10, 2, true),
        ] {
            let mut cases: Vec<(u64, u64, u64, u64)> = Vec::with_capacity(64);
            let ma = (1u64 << al) - 1;
            let md = (1u64 << dl) - 1;
            let mq = (1u64 << ql) - 1;
            for s in 0..64 {
                let g = if !gated { 1u64 } else { (s as u64) & 1 };
                let dv = (next_u64() & md).max(1);
                let qmax = (ma / dv).min(mq);
                let qv = if s < 4 { 0 } else if s < 8 { qmax } else { next_u64() % (qmax + 1) };
                let r_cap = dv.min(ma - qv * dv + 1);
                let rv = next_u64() % r_cap;
                let av = rv + qv * dv;
                assert!(av <= ma);
                let q_inactive = if g == 0 { next_u64() & mq } else { 0 };
                cases.push((av, dv, g, q_inactive));
            }
            let dirty_vals: Vec<u64> = (0..64).map(|i| 0x517c_c1b7u64.wrapping_mul((i as u64) + 19)).collect();

            // 1a. Forward div_rem_nr (zero extra Q when pl >= min_pad!)
            {
                let mut b = B::new();
                let a = b.alloc_n(al); let d = b.alloc_n(dl); let q = b.alloc_n(ql);
                let gq = if gated { Some(b.alloc()) } else { None };
                let c0 = b.alloc(); let h = b.alloc();
                let pool = b.alloc_n(pl); let dirty = b.alloc_n(64);
                let base_live = b.live;
                div_rem_nr(&mut b, &a, &d, &q, gq, c0, h, &pool, &dirty);
                b.flush_dependency();
                assert_eq!(b.peak, base_live, "div_rem_nr allocated extra Q ({al},{dl},{ql},{pl},{gated})!");
                let mut sim = run(&b.ops, b.peak as usize, &|w| {
                    for (i, &qi) in dirty.iter().enumerate() { w[qi.0 as usize] = dirty_vals[i]; }
                    for (s, &(av, dv, gv, _)) in cases.iter().enumerate() {
                        put_n(w, &a, s, &N::from(av));
                        put_n(w, &d, s, &N::from(dv));
                        if let Some(gg) = gq { if gv == 1 { w[gg.0 as usize] |= 1 << s; } }
                    }
                });
                assert_eq!(sim.phase, 0, "div_rem_nr phase error ({al},{dl},{ql},{pl},{gated})");
                for (s, &(av, dv, gv, _)) in cases.iter().enumerate() {
                    let exp_a = if gv == 1 { av % dv } else { av };
                    let exp_q = if gv == 1 { av / dv } else { 0 };
                    assert_eq!(get_n(&mut sim.q, &a, s), N::from(exp_a), "nr a mismatch shot {s}");
                    assert_eq!(get_n(&mut sim.q, &q, s), N::from(exp_q), "nr q mismatch shot {s}");
                    assert_eq!(get_n(&mut sim.q, &d, s), N::from(dv), "nr d mutated");
                }
                for &qi in &pool { assert_eq!(sim.q[qi.0 as usize], 0, "nr pool garbage"); }
                for (i, &qi) in dirty.iter().enumerate() { assert_eq!(sim.q[qi.0 as usize], dirty_vals[i], "nr dirty corrupted"); }
            }

            // 1b. Inverse div_rem_nr_inv with NONZERO q_in on g == 0 shots!
            {
                let mut b = B::new();
                let a = b.alloc_n(al); let d = b.alloc_n(dl); let q = b.alloc_n(ql);
                let gq = if gated { Some(b.alloc()) } else { None };
                let c0 = b.alloc(); let h = b.alloc();
                let pool = b.alloc_n(pl); let dirty = b.alloc_n(64);
                let base_live = b.live;
                div_rem_nr_inv(&mut b, &a, &d, &q, gq, c0, h, &pool, &dirty);
                b.flush_dependency();
                assert_eq!(b.peak, base_live, "div_rem_nr_inv allocated extra Q ({al},{dl},{ql},{pl},{gated})!");
                let mut sim = run(&b.ops, b.peak as usize, &|w| {
                    for (i, &qi) in dirty.iter().enumerate() { w[qi.0 as usize] = dirty_vals[i]; }
                    for (s, &(av, dv, gv, qi_off)) in cases.iter().enumerate() {
                        let a_in = if gv == 1 { av % dv } else { av };
                        let q_in = if gv == 1 { av / dv } else { qi_off };
                        put_n(w, &a, s, &N::from(a_in));
                        put_n(w, &d, s, &N::from(dv));
                        put_n(w, &q, s, &N::from(q_in));
                        if let Some(gg) = gq { if gv == 1 { w[gg.0 as usize] |= 1 << s; } }
                    }
                });
                assert_eq!(sim.phase, 0, "div_rem_nr_inv phase error ({al},{dl},{ql},{pl},{gated})");
                for (s, &(av, _dv, gv, qi_off)) in cases.iter().enumerate() {
                    let exp_q = if gv == 1 { 0 } else { qi_off };
                    assert_eq!(get_n(&mut sim.q, &a, s), N::from(av), "nr_inv a mismatch shot {s}");
                    assert_eq!(get_n(&mut sim.q, &q, s), N::from(exp_q), "nr_inv q mismatch shot {s}");
                }
                for &qi in &pool { assert_eq!(sim.q[qi.0 as usize], 0, "nr_inv pool garbage"); }
            }
        }

        // 2. Test div_rem_nr_inplace & div_rem_nr_inplace_inv (gated & ungated, tight & wide pool)!
        for &(dl, ql, pl, gated) in &[
            (24usize, 10usize, 0usize, false),
            (24, 10, 1, true),
            (24, 10, 8, true),
            (24, 10, 40, true),
            (24, 10, 40, false),
        ] {
            let al = dl + ql + 1;
            let md = (1u64 << dl) - 1;
            let mq = (1u64 << ql) - 1;
            let mut cases: Vec<(u64, u64, u64)> = Vec::with_capacity(64);
            for s in 0..64 {
                let g = if !gated { 1u64 } else { (s as u64) & 1 };
                let dv = (next_u64() & md).max(1);
                let qv = if g == 0 { 0 } else if s < 4 { 0 } else if s < 8 { mq } else { next_u64() & mq };
                let rv = if g == 0 { next_u64() & md } else { next_u64() % dv };
                let av = rv + qv * dv;
                cases.push((av, dv, g));
            }
            let dirty_vals: Vec<u64> = (0..64).map(|i| 0x9e37_79b9u64.wrapping_mul((i as u64) + 3)).collect();

            let mut b = B::new();
            let a = b.alloc_n(al); let d = b.alloc_n(dl);
            let gq = if gated { Some(b.alloc()) } else { None };
            let c0 = b.alloc(); let h = b.alloc();
            let pool = b.alloc_n(pl); let dirty = b.alloc_n(64);
            let base_live = b.live;
            div_rem_nr_inplace(&mut b, &a, &d, ql, gq, c0, h, &pool, &dirty);
            let t_nr = b.tof;
            b.flush_dependency();
            assert_eq!(b.peak, base_live, "div_rem_nr_inplace allocated extra Q ({dl},{ql},{pl},{gated})!");
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (i, &qi) in dirty.iter().enumerate() { w[qi.0 as usize] = dirty_vals[i]; }
                for (s, &(av, dv, gv)) in cases.iter().enumerate() {
                    put_n(w, &a, s, &N::from(av));
                    put_n(w, &d, s, &N::from(dv));
                    if let Some(gg) = gq { if gv == 1 { w[gg.0 as usize] |= 1 << s; } }
                }
            });
            assert_eq!(sim.phase, 0, "div_rem_nr_inplace phase error");
            for (s, &(av, dv, gv)) in cases.iter().enumerate() {
                let exp_r = if gv == 1 { av % dv } else { av };
                let exp_q = if gv == 1 { av / dv } else { 0 };
                assert_eq!(get_n(&mut sim.q, &a[..dl], s), N::from(exp_r), "inplace r mismatch shot {s}");
                assert_eq!(get_n(&mut sim.q, &a[dl..dl + ql], s), N::from(exp_q), "inplace q mismatch shot {s}");
                assert_eq!((sim.q[a[dl + ql].0 as usize] >> s) & 1, 0, "inplace top bit dirty shot {s}");
            }
            for &qi in &pool { assert_eq!(sim.q[qi.0 as usize], 0, "inplace pool garbage"); }

            // Round-trip inverse check!
            let mut b2 = B::new();
            let a2 = b2.alloc_n(al); let d2 = b2.alloc_n(dl);
            let gq2 = if gated { Some(b2.alloc()) } else { None };
            let c02 = b2.alloc(); let h2 = b2.alloc();
            let pool2 = b2.alloc_n(pl); let dirty2 = b2.alloc_n(64);
            div_rem_nr_inplace(&mut b2, &a2, &d2, ql, gq2, c02, h2, &pool2, &dirty2);
            div_rem_nr_inplace_inv(&mut b2, &a2, &d2, ql, gq2, c02, h2, &pool2, &dirty2);
            b2.flush_dependency();
            let mut sim2 = run(&b2.ops, b2.peak as usize, &|w| {
                for (i, &qi) in dirty2.iter().enumerate() { w[qi.0 as usize] = dirty_vals[i]; }
                for (s, &(av, dv, gv)) in cases.iter().enumerate() {
                    put_n(w, &a2, s, &N::from(av));
                    put_n(w, &d2, s, &N::from(dv));
                    if let Some(gg) = gq2 { if gv == 1 { w[gg.0 as usize] |= 1 << s; } }
                }
            });
            assert_eq!(sim2.phase, 0, "div_rem_nr_inplace roundtrip phase error");
            for (s, &(av, _, _)) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim2.q, &a2, s), N::from(av), "inplace roundtrip mismatch shot {s}");
            }
            eprintln!("div_rem_nr_inplace({dl},{ql}, pl={pl:2}, gated={gated:5}): {t_nr} T PASS 64/64");
        }
    }

    #[test]
    fn lehmer_mul_div_exact_inplace_test() {
        let mut seed = 0x7a1c_9e37_79b9_7f4au64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
            seed
        };
        for &(q_len, dl, pl) in &[
            (16usize, 1usize, 4usize),
            (16, 2, 4),
            (20, 5, 8),
            (24, 6, 3),   // tight pool < dl (Cuccaro hybrid!)
            (32, 7, 16),
            (64, 12, 16), // larger widths, even & odd D
            (48, 24, 30),
        ] {
            let mut qs: Vec<u64> = Vec::with_capacity(64);
            let mut ds: Vec<u64> = Vec::with_capacity(64);
            let qmask = if q_len == 64 { u64::MAX } else { (1u64 << q_len) - 1 };
            let dmask = (1u64 << dl) - 1;
            for s in 0..64 {
                let qv = match s {
                    0 => 0,
                    1 => 1,
                    2 => qmask,
                    3 => qmask - 1,
                    _ => next_u64() & qmask,
                };
                let dv = match s {
                    0 => 1,
                    1 => dmask.max(1),
                    2 => if dl >= 2 { 2 } else { 1 }, // EVEN D!
                    3 => if dl >= 3 { 1u64 << (dl - 1) } else { dmask.max(1) }, // power of 2!
                    _ => (next_u64() & dmask).max(1),
                };
                qs.push(qv);
                ds.push(dv);
            }
            let dirty_vals: Vec<u64> = (0..64).map(|i| 0x9e37_79b9u64.wrapping_mul((i as u64) + 11)).collect();

            // Test mul_exact_inplace: [0; dl] ++ Q -> D * Q
            let mut b = B::new();
            let ext = b.alloc_n(q_len + dl);
            let d = b.alloc_n(dl);
            let c0 = b.alloc(); let h = b.alloc();
            let pool = b.alloc_n(pl);
            let dirty = b.alloc_n(64);
            mul_exact_inplace(&mut b, &ext, &d, q_len, c0, h, &pool, &dirty);
            let t_mul = b.tof;
            b.flush_dependency();

            let mut sim = run(&b.ops, b.peak as usize, &|wires| {
                for (i, &q) in dirty.iter().enumerate() { wires[q.0 as usize] = dirty_vals[i]; }
                for s in 0..64 {
                    put_n(wires, &ext[dl..], s, &N::from(qs[s]));
                    put_n(wires, &d, s, &N::from(ds[s]));
                }
            });
            assert_eq!(sim.phase, 0, "mul_exact_inplace phase error ({q_len},{dl},{pl})");
            for s in 0..64 {
                let got = get_n(&mut sim.q, &ext, s);
                let exp = N::from(qs[s]) * N::from(ds[s]);
                assert_eq!(got, exp, "mul_exact_inplace mismatch shot {s} ({q_len},{dl},{pl})");
                assert_eq!(get_n(&mut sim.q, &d, s), N::from(ds[s]), "d mutated");
            }
            for &q in &pool { assert_eq!(sim.q[q.0 as usize], 0, "pool garbage"); }
            for (i, &q) in dirty.iter().enumerate() { assert_eq!(sim.q[q.0 as usize], dirty_vals[i], "dirty corrupted"); }

            // Test div_exact_inplace: D * Q -> [0; dl] ++ Q
            let mut b2 = B::new();
            let ext2 = b2.alloc_n(q_len + dl);
            let d2 = b2.alloc_n(dl);
            let c02 = b2.alloc(); let h2 = b2.alloc();
            let pool2 = b2.alloc_n(pl);
            let dirty2 = b2.alloc_n(64);
            div_exact_inplace(&mut b2, &ext2, &d2, q_len, c02, h2, &pool2, &dirty2);
            let t_div = b2.tof;
            b2.flush_dependency();

            let mut sim2 = run(&b2.ops, b2.peak as usize, &|wires| {
                for (i, &q) in dirty2.iter().enumerate() { wires[q.0 as usize] = dirty_vals[i]; }
                for s in 0..64 {
                    let prod = N::from(qs[s]) * N::from(ds[s]);
                    put_n(wires, &ext2, s, &prod);
                    put_n(wires, &d2, s, &N::from(ds[s]));
                }
            });
            assert_eq!(sim2.phase, 0, "div_exact_inplace phase error ({q_len},{dl},{pl})");
            for s in 0..64 {
                let got_rem = get_n(&mut sim2.q, &ext2[..dl], s);
                let got_q = get_n(&mut sim2.q, &ext2[dl..], s);
                assert_eq!(got_rem, N::ZERO, "rem nonzero shot {s}");
                assert_eq!(got_q, N::from(qs[s]), "div_exact_inplace mismatch shot {s}");
                assert_eq!(get_n(&mut sim2.q, &d2, s), N::from(ds[s]), "d2 mutated");
            }
            for &q in &pool2 { assert_eq!(sim2.q[q.0 as usize], 0, "pool2 garbage"); }
            for (i, &q) in dirty2.iter().enumerate() { assert_eq!(sim2.q[q.0 as usize], dirty_vals[i], "dirty2 corrupted"); }
            eprintln!("mul/div_exact_inplace(q={q_len:2}, d={dl:2}, pl={pl:2}): mul={t_mul:4} T | div={t_div:4} T PASS 64/64");
        }
    }

    #[test]
    fn lehmer_map_cp_exact_test() {
        let pm = p();
        let mut rng = Rng::new(0x2026_7777);
        for &(tprev, b_step) in &[(0usize, 6usize), (6, 7), (35, 6), (60, 5)] {
            let ti = tprev + b_step;
            let a_len = 256 - tprev;
            let yl = tprev.max(1);
            // Generate 64 real Euclid cases (half active, half inactive!)
            let mut cases = Vec::with_capacity(64);
            for s in 0..64 {
                let xr = (rng.below(255) % (pm >> 1)) + N::from(1u64);
                let mut r = vec![pm, xr];
                let mut t = vec![N::ZERO, N::from(1u64)];
                while !r[r.len() - 1].is_zero() {
                    let n = r.len();
                    let q = r[n - 2] / r[n - 1];
                    r.push(r[n - 2] - q * r[n - 1]);
                    t.push(t[n - 2] + q * t[n - 1]);
                }
                let mut j = 1usize;
                while j + 1 < t.len() && t[j + 1].bit_len() <= tprev { j += 1; }
                let mut jp = j;
                while jp + 1 < t.len() && t[jp + 1].bit_len() <= ti { jp += 1; }
                let act = if s % 4 == 0 { 0u64 } else if jp > j { 1u64 } else { 0u64 };
                if act == 1 {
                    // c * p = (-1)^{m_par-1} * (r_jp * t_j + (-1)^{m_par} * r_j * t_jp)
                    let m_par = ((jp - j) & 1) as u64;
                    let lhs = if m_par == 1 { r[jp] * t[j] + r[j] * t[jp] } else { r[j] * t[jp] - r[jp] * t[j] };
                    assert_eq!(lhs % pm, N::ZERO);
                    let cv = lhs / pm;
                    assert!(cv.bit_len() <= b_step);
                    cases.push((r[j], t[jp], t[j], cv, m_par, 1u64, r[jp]));
                } else {
                    cases.push((r[j], t[j], t[j - 1].max(N::from(1u64)), N::ZERO, 0u64, 0u64, r[j]));
                }
            }
            let mut b = B::new();
            let r_sl = b.alloc_n(a_len);
            let z_pad = b.alloc_n(ti);
            let x_new = b.alloc_n(ti);
            let y = b.alloc_n(yl);
            let c = b.alloc_n(b_step);
            let m_par = b.alloc();
            let act = b.alloc();
            let g_and = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let pool = b.alloc_n(ti.max(48) + 8);
            let dirty = b.alloc_n(a_len + ti + 4);
            map_cp_exact_g(&mut b, &r_sl, &z_pad, &x_new, &y, &c, m_par, act, g_and, c0, h, &pool, &dirty);
            let tof = b.tof;
            b.flush_dependency();

            let mut sim = run(&b.ops, b.peak as usize, &|wires| {
                for (s, &(rj, xnv, yv, cv, mp, av, _)) in cases.iter().enumerate() {
                    put_n(wires, &r_sl, s, &rj);
                    put_n(wires, &x_new, s, &xnv);
                    put_n(wires, &y, s, &yv);
                    put_n(wires, &c, s, &cv);
                    if mp == 1 { wires[m_par.0 as usize] |= 1 << s; }
                    if av == 1 { wires[act.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim.phase, 0, "map_cp_exact_g phase error ({tprev},{b_step})");
            for &q in &z_pad { assert_eq!(sim.q[q.0 as usize], 0, "z_pad garbage ({tprev},{b_step})"); }
            for &q in &pool { assert_eq!(sim.q[q.0 as usize], 0, "pool garbage ({tprev},{b_step})"); }
            for (s, &(_, xnv, yv, cv, _, _, exp_r)) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &r_sl, s), exp_r, "map_cp_exact_g r mismatch shot {s} ({tprev},{b_step})");
                assert_eq!(get_n(&mut sim.q, &x_new, s), xnv, "x_new mutated");
                assert_eq!(get_n(&mut sim.q, &y, s), yv, "y mutated");
                assert_eq!(get_n(&mut sim.q, &c, s), cv, "c mutated");
            }
            eprintln!("map_cp_exact_g(tprev={tprev:2}, B={b_step}, a_len={a_len:3}, ti={ti:2}): T={tof:5} PASS 64/64");
        }
    }

    #[test]
    fn lehmer_v10c_floor_hi_overflow_regression_test() {
        // Exhaustive regression for Bug A (`div_rem_nr_core` `floor_hi = dl < al` overflow bug):
        // tests ALL `(a, d)` pairs (including EVERY `g == 1 && a >= d * 2^{ql}` overflow state!) under
        // `zero_hi_when_inactive = true` and asserts `phase == 0`, zero dirty `Hmr` resets (exact
        // deterministic check on EVERY op!), AND all pad/pool/c0/h ancillas == 0.
        for &(al, dl, ql) in &[(6usize, 4usize, 3usize), (7, 4, 3)] {
            let pad_n = nr_pad_n_zq(al, dl, ql, Some(QubitId(0)), true);
            let mut b = B::new();
            let a = b.alloc_n(al);
            let d = b.alloc_n(dl);
            let q = b.alloc_n(ql);
            let g = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let pad = b.alloc_n(pad_n);
            let pool = b.alloc_n(dl + ql + 4);
            let dirty = b.alloc_n(al + dl + ql + 6);
            div_rem_nr_with_pad_ex(&mut b, &a, &d, &q, Some(g), true, c0, h, &pool, &dirty, &pad);
            b.flush_dependency();

            let mut all_cases: Vec<(u64, u64, u64)> = Vec::new();
            for av in 0..(1u64 << al) {
                for dv in 0..(1u64 << dl) {
                    // Test BOTH g == 1 (all a, incl. a >= d * 2^ql overflow!) and g == 0 (with a < 2^dl)
                    all_cases.push((av, dv, 1));
                    if av < (1u64 << dl) {
                        all_cases.push((av, dv, 0));
                    }
                }
            }
            let mut checked = 0usize;
            for chunk in all_cases.chunks(64) {
                let sim = run(&b.ops, b.peak as usize, &|wires| {
                    for (s, &(av, dv, gv)) in chunk.iter().enumerate() {
                        put_n(wires, &a, s, &N::from(av));
                        put_n(wires, &d, s, &N::from(dv));
                        if gv == 1 { wires[g.0 as usize] |= 1u64 << s; }
                    }
                });
                assert_eq!(sim.phase, 0, "div_rem_nr_core overflow phase leak (al={al}, dl={dl}, ql={ql})");
                assert_eq!(sim.q[c0.0 as usize], 0, "c0 dirty");
                assert_eq!(sim.q[h.0 as usize], 0, "h dirty");
                for &wq in &pad { assert_eq!(sim.q[wq.0 as usize], 0, "pad dirty (al={al}, dl={dl}, ql={ql})"); }
                for &wq in &pool { assert_eq!(sim.q[wq.0 as usize], 0, "pool dirty (al={al}, dl={dl}, ql={ql})"); }

                // Also verify deterministic `r = u64::MAX` Hmr check (zero chance of 50% coin-flip mask!)
                use crate::circuit::OperationType::*;
                let active_mask = if chunk.len() == 64 { !0u64 } else { (1u64 << chunk.len()) - 1 };
                let mut qw = vec![0u64; b.peak as usize];
                let mut ph = 0u64;
                let mut mb = vec![0u64; 64];
                for (s, &(av, dv, gv)) in chunk.iter().enumerate() {
                    put_n(&mut qw, &a, s, &N::from(av));
                    put_n(&mut qw, &d, s, &N::from(dv));
                    if gv == 1 { qw[g.0 as usize] |= 1u64 << s; }
                }
                for op in &b.ops {
                    let cm = if op.c_condition == crate::circuit::NO_BIT {
                        active_mask
                    } else {
                        mb[op.c_condition.0 as usize] & active_mask
                    };
                    match op.kind {
                        X => qw[op.q_target.0 as usize] ^= cm,
                        CX => qw[op.q_target.0 as usize] ^= qw[op.q_control1.0 as usize] & cm,
                        CCX => qw[op.q_target.0 as usize] ^= qw[op.q_control1.0 as usize] & qw[op.q_control2.0 as usize] & cm,
                        Swap => {
                            let (qa, qb) = (op.q_control1.0 as usize, op.q_target.0 as usize);
                            let diff = (qw[qa] ^ qw[qb]) & cm;
                            qw[qa] ^= diff;
                            qw[qb] ^= diff;
                        }
                        Z => ph ^= qw[op.q_target.0 as usize] & cm,
                        CZ => ph ^= qw[op.q_control1.0 as usize] & qw[op.q_target.0 as usize] & cm,
                        CCZ => ph ^= qw[op.q_control1.0 as usize] & qw[op.q_control2.0 as usize] & qw[op.q_target.0 as usize] & cm,
                        Hmr => {
                            let bi = op.c_target.0 as usize;
                            if bi >= mb.len() { mb.resize(bi + 1, 0); }
                            let qv = qw[op.q_target.0 as usize] & active_mask;
                            ph ^= qv; // r = u64::MAX -> EVERY |1> wire flips phase deterministically!
                            mb[bi] = active_mask;
                            qw[op.q_target.0 as usize] &= !active_mask;
                        }
                        _ => {}
                    }
                }
                assert_eq!(ph & active_mask, 0, "div_rem_nr_core det_hmr overflow phase leak (al={al}, dl={dl}, ql={ql})");
                checked += chunk.len();
            }
            eprintln!("lehmer_v10c_floor_hi_overflow_regression_test(al={al}, dl={dl}, ql={ql}): PASS {checked}/{checked} exhaustive states (0 phase, 0 det_hmr, 0 pad/pool dirt)");
        }
    }
}
