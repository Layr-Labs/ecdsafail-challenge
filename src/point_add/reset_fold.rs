//! Extra crossings for bidirectional folding. The reset itself always
//! stays in place. Only the suffix after a reset can use its zero value.
use super::*;

// Add v*(h.x + c). The dot product h.v vanishes. Collect v on one
// pivot by a change of basis. The transformed h never reads that pivot.
fn linear(v: u64, h: u64, c: bool, w: &[QubitId]) -> Vec<Op> {
    assert_eq!((v & h).count_ones() & 1, 0);
    if h == 0 && !c {
        return vec![];
    }
    let pivot = v.trailing_zeros() as usize;
    let mut out = vec![];
    let cx = |a, b| Op {
        kind: K::CX,
        q_control1: w[a],
        q_target: w[b],
        ..Op::empty()
    };
    for j in bits(v & (v - 1)) {
        out.push(cx(pivot, j));
    }
    for j in bits(h & !(1 << pivot)) {
        out.push(cx(j, pivot));
    }
    if c {
        out.push(Op {
            kind: K::X,
            q_target: w[pivot],
            ..Op::empty()
        });
    }
    for j in bits(v & (v - 1)) {
        out.push(cx(pivot, j));
    }
    out
}

// After an unconditional reset of a control, specialize the displacement
// on that zero slice. Independent surviving rows can keep moving left.
// Dependent rows reduce to an affine operation immediately after reset.
pub(super) fn reset(z: &mut Frame, t: u64, w: &[QubitId]) -> Option<Vec<Op>> {
    debug_assert_eq!(t & z.v, 0);
    z.f &= !t;
    z.g &= !t;
    if z.f != 0 && z.g != 0 && z.f != z.g {
        return None;
    }
    let h = (z.f & z.g) ^ (if z.p { z.g } else { 0 }) ^ (if z.q { z.f } else { 0 });
    Some(linear(z.v, h, z.p && z.q, w))
}

// For a classically conditioned shift of a control row, keep the
// quadratic frame and emit only its affine derivative under that same
// condition. For CX, the derivative must stay affine after multiplying
// by the CX source bit. The repair commutes with the shift and frame.
pub(super) fn guarded(z: Frame, [a, _, t]: [u64; 3], o: Op, w: &[QubitId]) -> Option<Vec<Op>> {
    let ft = z.f & t != 0;
    let gt = z.g & t != 0;
    let mut h = (if ft { z.g } else { 0 }) ^ (if gt { z.f } else { 0 });
    let mut c = (ft && z.q) ^ (gt && z.p) ^ (ft && gt);
    if o.kind == K::CX {
        if a & z.v != 0 || h & !a != 0 {
            return None;
        }
        h = if c ^ (h == a) { a } else { 0 };
        c = false;
    }
    let mut out = linear(z.v, h, c, w);
    for x in &mut out {
        x.c_condition = o.c_condition;
    }
    out.push(o);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::super::super::tests::run_frame;
    use super::*;
    use crate::circuit::BitId;

    fn eval(mut x: u64, g: &[Op], flag: bool) -> u64 {
        for o in g {
            o.try_validate().unwrap();
            assert!(matches!(o.kind, K::X | K::CX));
            if (o.c_condition == NO_BIT || flag) && (o.kind == K::X || x >> o.q_control1.0 & 1 != 0)
            {
                x ^= 1 << o.q_target.0;
            }
        }
        x
    }
    #[test]
    fn exhaustive_control_shifts_and_reset_slices() {
        let w = [QubitId(0), QubitId(1), QubitId(2), QubitId(3)];
        let (mut guards, mut resets) = (0usize, 0usize);
        for f in 1u64..16 {
            for g in 1u64..16 {
                for v in 1u64..16 {
                    if f == g || (f & v).count_ones() % 2 != 0 || (g & v).count_ones() % 2 != 0 {
                        continue;
                    }
                    for k in 0..4 {
                        let z = Frame {
                            f,
                            g,
                            v,
                            p: k & 1 != 0,
                            q: k & 2 != 0,
                        };
                        for t in 0..4 {
                            let mask = 1 << t;
                            if v & mask == 0 {
                                let mut reduced = z;
                                let gates = reset(&mut reduced, mask, &w);
                                for x in 0..16u64 {
                                    let zero = x & !mask;
                                    let y = match &gates {
                                        Some(gs) => eval(zero, gs, false),
                                        None => run_frame(reduced, x) & !mask,
                                    };
                                    assert_eq!(y, run_frame(z, zero));
                                    resets += 1;
                                }
                            }
                            for a in 0..4 {
                                let o = Op {
                                    kind: if a == t { K::X } else { K::CX },
                                    q_control1: if a == t { NO_QUBIT } else { w[a] },
                                    q_target: w[t],
                                    c_condition: BitId(1),
                                    ..Op::empty()
                                };
                                let Some(gs) =
                                    guarded(z, [if a == t { 0 } else { 1 << a }, 0, mask], o, &w)
                                else {
                                    continue;
                                };
                                for x in 0..16u64 {
                                    for flag in [false, true] {
                                        assert_eq!(
                                            eval(run_frame(z, x), &[o], flag),
                                            run_frame(z, eval(x, &gs, flag))
                                        );
                                        assert_eq!(
                                            run_frame(z, eval(x, &[o], flag)),
                                            eval(run_frame(z, x), &gs, flag)
                                        );
                                        guards += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        eprintln!("RESET_GADGET shifts={guards} resets={resets}");
    }
    #[test]
    fn flagged_pair_across_reset() {
        let n = Op {
            kind: K::CCX,
            q_control1: QubitId(0),
            q_control2: QubitId(1),
            q_target: QubitId(2),
            ..Op::empty()
        };
        let x = Op {
            kind: K::X,
            q_target: QubitId(0),
            c_condition: BitId(0),
            ..Op::empty()
        };
        let h = Op {
            kind: K::Hmr,
            q_target: QubitId(1),
            c_target: BitId(0),
            ..Op::empty()
        };
        let mut g = vec![n, x, n, h, n];
        let mut saved = 0;
        extended(&mut g, 4, |_, s| saved += s);
        assert_eq!(saved, 3);
        assert_eq!(g.last(), Some(&h));
    }
}
