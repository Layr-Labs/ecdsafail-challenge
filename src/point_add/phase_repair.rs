//! Move a pending affine product through diagonal gates without touching the
//! measurement stream. In both directions, apply each repair at the original
//! phase position, under the original condition, before any bit can change.
use super::*;
#[path = "pieces.rs"]
mod pieces;
#[path = "reset_fold.rs"]
mod reset_fold;
#[path = "split_fold.rs"]
mod split_fold;
use pieces::{Pieces, Tape};

// The phase difference for CZ(a,t) is F*(va*t + vt*a + va*vt).
// On F=1 the derivative must be constant to avoid a cubic phase. For
// Z(t) the derivative is just vt. Expand F exactly, using xi^2=xi.
fn repair(z: Frame, [a, _, t]: [u64; 3], o: Op, wires: &[QubitId]) -> Option<Vec<Op>> {
    let va = z.v & a != 0;
    let vt = z.v & t != 0;
    let needed = if o.kind == K::Z {
        vt
    } else {
        let row = (if va { t } else { 0 }) ^ (if vt { a } else { 0 });
        z.fixed(row)? ^ (va && vt)
    };
    let mut out = vec![o];
    if !needed {
        return Some(out);
    }
    let mut add = |kind, c, d| {
        out.push(Op {
            kind,
            q_control1: c,
            q_target: d,
            c_condition: o.c_condition,
            ..Op::empty()
        })
    };
    if z.p && z.q {
        add(K::Neg, NO_QUBIT, NO_QUBIT);
    }
    let linear = (z.f & z.g) ^ (if z.p { z.g } else { 0 }) ^ (if z.q { z.f } else { 0 });
    for i in bits(linear) {
        add(K::Z, NO_QUBIT, wires[i]);
    }
    for i in bits(z.f | z.g) {
        let row =
            (if z.f >> i & 1 != 0 { z.g } else { 0 }) ^ (if z.g >> i & 1 != 0 { z.f } else { 0 });
        for j in bits(row & ((1u64 << i) - 1)) {
            add(K::CZ, wires[j], wires[i]);
        }
    }
    Some(out)
}

// Recycle names only when all 64 slots are occupied. The three
// vectors are the complete pending state. Prior corrections have
// already been encoded in terms of physical wires.
fn compact(w: &mut Window, z: &mut Frame) {
    let support = z.v | z.f | z.g;
    let mut keep = 0;
    for (i, &q) in w.wires.iter().enumerate() {
        let slot = &mut w.index[q.0 as usize];
        if support >> i & 1 != 0 {
            *slot = 1 << keep;
            keep += 1;
        } else {
            *slot = 0;
        }
    }
    for row in [&mut z.f, &mut z.g, &mut z.v] {
        *row = bits(*row).fold(0, |a, i| a | w.index[w.wires[i].0 as usize]);
    }
    w.wires.retain(|q| w.index[q.0 as usize] != 0);
}

const DISTANCE: usize = 4096;

// Recheck all starts near edits from either of the last two sweeps.
// Delta bounds the total drift of any original operation index. Skipping
// a start can only lose a match. Every visited window still has to pass
// the full crossing, phase and fusion checks.
#[derive(Default)]
struct Change {
    at: Vec<usize>,
    delta: usize,
}

fn affected(n: usize, rev: bool, changes: &[Change; 2], distance: usize) -> Vec<(usize, usize)> {
    let pad = distance + changes[0].delta + changes[1].delta;
    let mut indices: Vec<_> = changes.iter().flat_map(|c| c.at.iter().copied()).collect();
    indices.sort_unstable();
    let mut ranges = Vec::<(usize, usize)>::new();
    for p in indices {
        let a = p.saturating_sub(pad).min(n);
        let b = (p + pad + 1).min(n);
        if let Some(last) = ranges.last_mut().filter(|r| r.1 >= a) {
            last.1 = last.1.max(b);
        } else {
            ranges.push((a, b));
        }
    }
    if rev {
        ranges.reverse();
        for (a, b) in &mut ranges {
            (*a, *b) = (n - *b, n - *a);
        }
    }
    ranges
}

#[cfg(test)]
pub(super) fn sweep(ops: &mut Vec<Op>, width: usize, rev: bool) -> usize {
    scan::<false, false>(ops, width, rev, &[(0, ops.len())], &mut Change::default())
}

pub(super) fn run(ops: &mut Vec<Op>, width: usize, check: impl FnMut(&[Op], usize)) {
    rounds::<false, false>(ops, width, check)
}
pub(super) fn extended(ops: &mut Vec<Op>, width: usize, check: impl FnMut(&[Op], usize)) {
    rounds::<true, false>(ops, width, check)
}
fn reach<const EXT: bool>() -> usize {
    if EXT {
        65536
    } else {
        DISTANCE
    }
}
pub(super) fn split(ops: &mut Vec<Op>, width: usize, check: impl FnMut(&[Op], usize)) {
    rounds::<true, true>(ops, width, check)
}
fn rounds<const EXT: bool, const SPLIT: bool>(
    ops: &mut Vec<Op>,
    width: usize,
    mut check: impl FnMut(&[Op], usize),
) {
    if width < 3 || ops.iter().any(|o| o.kind == K::PushCondition) {
        return;
    }
    let start = std::time::Instant::now();
    let mut recent = [Change::default(), Change::default()];
    let mut total = 0;
    for rev in [false, true] {
        let len = ops.len();
        let n = scan::<EXT, SPLIT>(ops, width, rev, &[(0, len)], &mut recent[rev as usize]);
        total += n;
        check(ops, n);
    }
    eprintln!("ROUND 1 saved={total} cumulative={total}");
    let mut pending = 0;
    if total != 0 {
        let mut tape = Pieces::new(ops);
        for round in 2..=256 {
            let mut saved = 0;
            for rev in [false, true] {
                let ranges = affected(tape.len(), rev, &recent, reach::<EXT>());
                saved +=
                    scan::<EXT, SPLIT>(&mut tape, width, rev, &ranges, &mut recent[rev as usize]);
            }
            pending += saved;
            total += saved;
            eprintln!("ROUND {round} saved={saved} cumulative={total}");
            if saved == 0 {
                break;
            }
        }
        tape.finish();
    }
    if pending > 0 {
        check(ops, pending);
    }
    eprintln!(
        "LONG_FOLD saved={total} wall={:.2}s",
        start.elapsed().as_secs_f64()
    );
}

fn scan<const EXT: bool, const SPLIT: bool>(
    ops: &mut impl Tape,
    width: usize,
    rev: bool,
    ranges: &[(usize, usize)],
    changes: &mut Change,
) -> usize {
    let start = std::time::Instant::now();
    if width < 3 {
        return 0;
    }
    let high = QubitId(width as u64 - 1);
    let uses = |o: &Op| [o.q_control1, o.q_control2, o.q_target].contains(&high);
    let anchor = (0..ops.len()).find(|&i| uses(&ops.get_op(i)));
    let at = |i: usize| if rev { ops.len() - 1 - i } else { i };
    let mut w = Window {
        wires: Vec::with_capacity(64),
        index: vec![0; width],
    };
    let mut plan = Vec::new();
    let mut pending = Vec::new();
    let (mut depth, mut i, mut saved, mut pairs, mut fixes) = (0, 0, 0, 0, 0);
    for &(lo, hi) in ranges {
        i = i.max(lo);
        while i < hi {
            let left = at(i);
            let o = &ops.get_op(left);
            i += 1;
            match o.kind {
                K::PushCondition => depth += if rev { -1 } else { 1 },
                K::PopCondition => depth += if rev { 1 } else { -1 },
                K::CCX if depth == 0 && o.c_condition == NO_BIT => {}
                _ => continue,
            }
            if o.kind != K::CCX {
                continue;
            }
            for id in w.wires.drain(..) {
                w.index[id.0 as usize] = 0;
            }
            let [f, g, v] = w.masks(o).unwrap();
            let mut z = Frame {
                f,
                g,
                v,
                p: false,
                q: false,
            };
            pending.clear();
            let end = (i + reach::<EXT>()).min(ops.len());
            let mut cursor = i;
            while cursor < end {
                let j = cursor;
                cursor += 1;
                let right = at(j);
                let r = ops.get_op(right);
                let Some(m) = w.masks(&r).or_else(|| {
                    compact(&mut w, &mut z);
                    w.masks(&r)
                }) else {
                    break;
                };
                let plain = r.c_condition == NO_BIT;
                if plain && r.kind == K::CCX {
                    if let Some(mut out) = z.fuse(m, &w.wires) {
                        if (anchor == Some(left) || anchor == Some(right)) && !out.iter().any(uses)
                        {
                            break;
                        }
                        if rev {
                            out.reverse();
                        }
                        saved += 2 - out.iter().filter(|r| r.kind == K::CCX).count();
                        pairs += 1;
                        fixes += pending.len();
                        plan.push(Replace(left, vec![]));
                        plan.append(&mut pending);
                        plan.push(Replace(right, out));
                        i = j + 1;
                        break;
                    }
                }
                if z.cross(r.kind, m, plain) {
                    continue;
                }
                if SPLIT && plain && r.kind == K::CCX {
                    if let Some((last, joined)) = split_fold::bridge(ops, rev, j, end, z, m, &mut w)
                    {
                        z = joined;
                        cursor = last + 1;
                        continue;
                    }
                }
                if EXT && !plain && matches!(r.kind, K::X | K::CX) {
                    let Some(out) = reset_fold::guarded(z, m, r, &w.wires) else {
                        break;
                    };
                    if out.len() > 1 {
                        pending.push(Replace(right, out));
                    }
                    continue;
                }
                if EXT && rev && plain && matches!(r.kind, K::R | K::Hmr) && m[2] & z.v == 0 {
                    let Some(mut out) = reset_fold::reset(&mut z, m[2], &w.wires) else {
                        continue;
                    };
                    if anchor == Some(left) && !out.iter().any(uses) {
                        break;
                    }
                    saved += 1;
                    fixes += pending.len();
                    plan.push(Replace(left, vec![]));
                    plan.append(&mut pending);
                    if !out.is_empty() {
                        out.insert(0, r);
                        plan.push(Replace(right, out));
                    }
                    i = j + 1;
                    break;
                }
                if !matches!(r.kind, K::Z | K::CZ) {
                    break;
                }
                let Some(gates) = repair(z, m, r, &w.wires) else {
                    break;
                };
                if gates.len() > 1 {
                    pending.push(Replace(right, gates));
                }
            }
        }
    }
    if rev {
        plan.reverse();
    }
    changes.at.clear();
    changes.delta = 0;
    for Replace(i, repl) in &plan {
        changes.at.push(*i);
        changes.delta += repl.len().abs_diff(1);
    }
    ops.replace(plan);
    eprintln!(
        "PHASE_REPAIR reverse={rev} pairs={pairs} fixes={fixes} saved={saved} wall={:.2}s",
        start.elapsed().as_secs_f64()
    );
    saved
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::BitId;
    #[test]
    fn compact_wrapped_slots() {
        let mut w = Window {
            wires: (0..64).map(QubitId).collect(),
            index: (0..64).map(|i| 1u64 << i).collect(),
        };
        let mut z = Frame {
            f: 1 | (1 << 63),
            g: 1 << 53,
            v: (1 << 22) | (1 << 63) | 1,
            p: true,
            q: false,
        };
        compact(&mut w, &mut z);
        assert_eq!(w.wires, [QubitId(0), QubitId(22), QubitId(53), QubitId(63)]);
        assert_eq!((z.f, z.g, z.v, z.p, z.q), (9, 4, 11, true, false));
        for i in 0..64 {
            assert_eq!(
                w.index[i],
                w.wires
                    .iter()
                    .position(|q| q.0 == i as u64)
                    .map_or(0, |j| 1 << j)
            );
        }
    }
    #[test]
    fn all_four_wire_phase_derivatives() {
        let wires = [QubitId(0), QubitId(1), QubitId(2), QubitId(3)];
        let mut count = 0;
        for f in 1u64..16 {
            for g in 1u64..16 {
                if f == g {
                    continue;
                }
                for v in 1u64..16 {
                    if (f & v).count_ones() % 2 != 0 || (g & v).count_ones() % 2 != 0 {
                        continue;
                    }
                    for pq in 0..4 {
                        let z = Frame {
                            f,
                            g,
                            v,
                            p: pq & 1 != 0,
                            q: pq & 2 != 0,
                        };
                        for t in 0..4 {
                            for a in 0..=t {
                                let o = Op {
                                    kind: if a == t { K::Z } else { K::CZ },
                                    q_target: wires[t],
                                    q_control1: if a == t { NO_QUBIT } else { wires[a] },
                                    c_condition: BitId(1),
                                    ..Op::empty()
                                };
                                let Some(out) = repair(
                                    z,
                                    [if a == t { 0 } else { 1 << a }, 0, 1 << t],
                                    o,
                                    &wires,
                                ) else {
                                    continue;
                                };
                                count += 1;
                                for r in &out {
                                    r.try_validate().unwrap();
                                    assert_eq!(r.c_condition, o.c_condition);
                                }
                                for x in 0u64..16 {
                                    let gate = |x: u64, o: &Op| {
                                        [o.q_control1, o.q_target]
                                            .into_iter()
                                            .all(|q| q == NO_QUBIT || x >> q.0 & 1 != 0)
                                    };
                                    let y = super::super::tests::run_frame(z, x);
                                    assert_eq!(
                                        gate(y, &o),
                                        out.iter().fold(false, |par, r| par ^ gate(x, r))
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        eprintln!("phase derivatives checked={count}");
        assert!(count > 0);
    }
}
