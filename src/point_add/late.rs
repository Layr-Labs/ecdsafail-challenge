//! Replace full 257-wire rotations after the generic optimizations.
//! The replacement agrees with the original for shifts 0 through 5.
//! With clean workspace the forward high prefix implies the middle
//! prefix, and the inverse maps codes 6 and 7 to 1 and 0. Reused
//! workspace may still be set on failing inputs. The shift can then
//! be 6 or 7, where the two implementations differ. This is an
//! approximate transformation of the whole circuit.
//! Whole-block matching preserves every measurement and its ordering.
use super::builder::B;
use crate::circuit::{Op, QubitId};
struct Site {
    x: Vec<QubitId>,
    r: Vec<QubitId>,
    pad: Vec<QubitId>,
    inv: bool,
}
thread_local! {static SITES: std::cell::RefCell<Vec<Site>>=const{std::cell::RefCell::new(Vec::new())};}
pub(super) fn register(x: &[QubitId], r: &[QubitId], inv: bool) {
    if x.len() == 257 {
        SITES.with(|v| {
            v.borrow_mut().push(Site {
                x: x.to_vec(),
                r: r.to_vec(),
                pad: Vec::new(),
                inv,
            })
        });
    }
}
pub(super) fn register_padded(x: &[QubitId], r: &[QubitId], pad: &[QubitId], inv: bool) {
    if x.len() == 257 {
        register(x, r, inv);
    } else if (253..=255).contains(&x.len()) && pad.len() >= 256 - x.len() {
        let need = 256 - x.len();
        SITES.with(|v| {
            v.borrow_mut().push(Site {
                x: x.to_vec(),
                r: r.to_vec(),
                pad: pad[..need].to_vec(),
                inv,
            })
        });
    }
}
pub(super) fn apply(ops: Vec<Op>) -> Vec<Op> {
    let sites = SITES.with(|v| std::mem::take(&mut *v.borrow_mut()));
    let mut out = Vec::with_capacity(ops.len() + sites.len() * 5100);
    let mut cursor = 0;
    let mut hits = 0usize;
    let mut saved_total = 0usize;
    for site in &sites {
        let mut before = B::new();
        super::t1a5_fwd_halfwalk::original_reflections(&mut before, &site.x, &site.r, site.inv);
        if let Some(idx) = ops[cursor..]
            .windows(before.ops.len())
            .position(|w| w[0] == before.ops[0] && w == before.ops.as_slice())
        {
            hits += 1;
            let mut after = B::new();
            if site.x.len() == 257 {
                ring257(&mut after, &site.x, &site.r, site.inv);
                assert_eq!(after.tof, 463);
            } else {
                ring_padded(&mut after, &site.x, &site.pad, &site.r, site.inv);
                assert_eq!(after.tof, 447 + 16 * site.pad.len() as u64);
            }
            saved_total += (before.tof - after.tof) as usize;
            out.extend_from_slice(&ops[cursor..cursor + idx]);
            out.extend(after.ops);
            cursor += idx + before.ops.len();
        } else {
            panic!("Missing registered {}-wire rotation", site.x.len());
        }
    }
    assert_eq!(hits, sites.len());
    out.extend_from_slice(&ops[cursor..]);
    eprintln!(
        "LATE {hits} of {} rotations, saved {} T",
        sites.len(),
        saved_total
    );
    out
}
// Six valid shift counts. Source basis and seven blocks from our ac1d0941
// leapfrog-gcd.lsp. Lift the 256-ring to 257 by inserting the final bit.
pub(super) fn ring257(b: &mut B, x: &[QubitId], r: &[QubitId], inverse: bool) {
    assert_eq!(x.len(), 257);
    assert_eq!(r.len(), 3);
    // After rotating the first 256 wires up by r, swap the last wire
    // with prefix positions r-1 down to 0. Invert the order on the way back.
    // The predicates for positions 0 through 4 are a|(d|h), d^h, h^(a&d),
    // h, and a&h since d and h are mutually exclusive.
    // One untouched data wire suffices. Use two swaps controlled by its
    // original and toggled values, and restore it before the next test.
    fn seam(b: &mut B, x: &[QubitId], r: &[QubitId], inv: bool) {
        let (a, d, h) = (r[0], r[1], r[2]);
        let w = x[6];
        let product = |b: &mut B, s: QubitId, t: QubitId, j: usize| {
            b.cswap(w, x[256], x[j]);
            b.ccx(s, t, w);
            b.cswap(w, x[256], x[j]);
            b.ccx(s, t, w);
        };
        for j in 0..5 {
            match if inv { j } else { 4 - j } {
                0 => {
                    b.cx(h, d);
                    product(b, a, d, 0);
                    b.cx(d, a);
                    b.cswap(a, x[256], x[0]);
                    b.cx(d, a);
                    b.cx(h, d);
                }
                1 => {
                    b.cx(h, d);
                    b.cswap(d, x[256], x[1]);
                    b.cx(h, d);
                }
                2 => {
                    product(b, a, d, 2);
                    b.cswap(h, x[256], x[2]);
                }
                3 => b.cswap(h, x[256], x[3]),
                _ => product(b, a, h, 4),
            }
        }
    }
    if inverse {
        seam(b, x, r, true);
    }
    fn split(c: &mut Vec<(usize, usize)>, o: usize, m: usize) {
        if m <= 1 {
            return;
        }
        let h = m / 2;
        for i in 0..4 * h {
            c.push((o + i, o + i + 3 * h));
        }
        split(c, o, h);
        split(c, o + 4 * h, h);
    }
    let mut c = Vec::new();
    for j in 0..8 {
        let s = 1 << j;
        for i in 0..256 {
            if i & s != 0 {
                c.push((i, i - s));
            }
        }
    }
    split(&mut c, 0, 64);
    for i in (0..256).step_by(4) {
        for (u, v) in [(3, 0), (1, 3), (2, 3), (0, 1), (0, 2)] {
            c.push((i + u, i + v));
        }
    }
    let w = |i: usize| x[255 - i];
    let l = |i: usize| w((i & !3) + [3, 1, 2, 0][i % 4]);
    for &(u, v) in &c {
        b.cx(w(u), w(v));
    }
    for order in 0..7 {
        let g = if inverse { order } else { 6 - order };
        let mask = [2u32, 1, 3, 5, 4, 7, 6][g];
        let z = mask.trailing_zeros() as usize;
        let ctrl = r[z];
        for j in z + 1..3 {
            if (mask >> j) & 1 != 0 {
                b.cx(r[j], ctrl);
            }
        }
        if g == 1 {
            for i in (4..256).step_by(4) {
                b.cx(l(i - 3), l(i - 4));
                b.cx(l(i - 2), l(i - 4));
                b.ccx(ctrl, l(i - 4), l(i + 3));
                b.cx(l(i - 2), l(i - 4));
                b.cx(l(i - 3), l(i - 4));
            }
        } else {
            let (p, t) = match g {
                0 => (0, 2),
                2 => (1, 3),
                3 | 4 => (2, 3),
                _ => (0, 1),
            };
            let fold = |b: &mut B, i: usize| {
                b.cx(l(i + t), l(i + p));
                if i >= 4 && (g == 4 || g == 6) {
                    for j in if g == 4 { [0, 1, 3] } else { [1, 2, 3] } {
                        b.cx(l(i - 4 + j), l(i + p));
                    }
                }
            };
            for i in (0..256).step_by(4) {
                fold(b, i);
            }
            for i in (0..256).step_by(4) {
                b.ccx(ctrl, l(i + p), l(i + t));
            }
            for i in (0..256).step_by(4).rev() {
                fold(b, i);
            }
        }
        for j in z + 1..3 {
            if (mask >> j) & 1 != 0 {
                b.cx(r[j], ctrl);
            }
        }
    }
    for &(u, v) in c.iter().rev() {
        b.cx(w(u), w(v));
    }
    if !inverse {
        seam(b, x, r, false);
    }
}

/// Padded 256-wire rotation for `n = x.len() in 253..=255` using `k = 256 - n` untouched dirty
/// wires `pad[0..k]` (`447 + 16*k` T vs `508/504` T reflections: `-45 T` @ 255, `-29 T` @ 254, `-9 T` @ 253!).
/// Restores every `pad[m]` wire to its exact original state for all valid shifts `r in 0..=5`.
pub(super) fn ring_padded(b: &mut B, x: &[QubitId], pad: &[QubitId], r: &[QubitId], inverse: bool) {
    let n = x.len();
    assert!((253..=255).contains(&n));
    assert_eq!(pad.len(), 256 - n);
    assert_eq!(r.len(), 3);
    let mut y = Vec::with_capacity(256);
    y.extend_from_slice(x);
    y.extend_from_slice(pad);

    fn seam_piv(b: &mut B, y: &[QubitId], piv: QubitId, r: &[QubitId], inv: bool) {
        let (a, d, h) = (r[0], r[1], r[2]);
        let w = y[6];
        let product = |b: &mut B, s: QubitId, t: QubitId, j: usize| {
            b.cswap(w, piv, y[j]);
            b.ccx(s, t, w);
            b.cswap(w, piv, y[j]);
            b.ccx(s, t, w);
        };
        for j in 0..5 {
            match if inv { j } else { 4 - j } {
                0 => {
                    b.cx(h, d);
                    product(b, a, d, 0);
                    b.cx(d, a);
                    b.cswap(a, piv, y[0]);
                    b.cx(d, a);
                    b.cx(h, d);
                }
                1 => {
                    b.cx(h, d);
                    b.cswap(d, piv, y[1]);
                    b.cx(h, d);
                }
                2 => {
                    product(b, a, d, 2);
                    b.cswap(h, piv, y[2]);
                }
                3 => b.cswap(h, piv, y[3]),
                _ => product(b, a, h, 4),
            }
        }
    }

    fn split(c: &mut Vec<(usize, usize)>, o: usize, m: usize) {
        if m <= 1 {
            return;
        }
        let h = m / 2;
        for i in 0..4 * h {
            c.push((o + i, o + i + 3 * h));
        }
        split(c, o, h);
        split(c, o + 4 * h, h);
    }

    if inverse {
        for piv_idx in n..256 {
            seam_piv(b, &y, y[piv_idx], r, false);
        }
    }

    let mut c = Vec::new();
    for j in 0..8 {
        let s = 1 << j;
        for i in 0..256 {
            if i & s != 0 {
                c.push((i, i - s));
            }
        }
    }
    split(&mut c, 0, 64);
    for i in (0..256).step_by(4) {
        for (u, v) in [(3, 0), (1, 3), (2, 3), (0, 1), (0, 2)] {
            c.push((i + u, i + v));
        }
    }
    let w = |i: usize| y[255 - i];
    let l = |i: usize| w((i & !3) + [3, 1, 2, 0][i % 4]);
    for &(u, v) in &c {
        b.cx(w(u), w(v));
    }
    for order in 0..7 {
        let g = if inverse { order } else { 6 - order };
        let mask = [2u32, 1, 3, 5, 4, 7, 6][g];
        let z = mask.trailing_zeros() as usize;
        let ctrl = r[z];
        for j in z + 1..3 {
            if (mask >> j) & 1 != 0 {
                b.cx(r[j], ctrl);
            }
        }
        if g == 1 {
            for i in (4..256).step_by(4) {
                b.cx(l(i - 3), l(i - 4));
                b.cx(l(i - 2), l(i - 4));
                b.ccx(ctrl, l(i - 4), l(i + 3));
                b.cx(l(i - 2), l(i - 4));
                b.cx(l(i - 3), l(i - 4));
            }
        } else {
            let (p, t) = match g {
                0 => (0, 2),
                2 => (1, 3),
                3 | 4 => (2, 3),
                _ => (0, 1),
            };
            let fold = |b: &mut B, i: usize| {
                b.cx(l(i + t), l(i + p));
                if i >= 4 && (g == 4 || g == 6) {
                    for j in if g == 4 { [0, 1, 3] } else { [1, 2, 3] } {
                        b.cx(l(i - 4 + j), l(i + p));
                    }
                }
            };
            for i in (0..256).step_by(4) {
                fold(b, i);
            }
            for i in (0..256).step_by(4) {
                b.ccx(ctrl, l(i + p), l(i + t));
            }
            for i in (0..256).step_by(4).rev() {
                fold(b, i);
            }
        }
        for j in z + 1..3 {
            if (mask >> j) & 1 != 0 {
                b.cx(r[j], ctrl);
            }
        }
    }
    for &(u, v) in c.iter().rev() {
        b.cx(w(u), w(v));
    }

    if !inverse {
        for piv_idx in (n..256).rev() {
            seam_piv(b, &y, y[piv_idx], r, true);
        }
    }
}
