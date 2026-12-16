//! Transport an affine involution through a sequence of nonlinear reads.
//! Freeze one physical control that is not displaced. On its two slices,
//! every CCX using it reduces to identity or CX. No branch is emitted.
//! Return only after both exact slice actions have a common affine frame.
use super::*;

#[derive(Clone, Copy)]
struct Split {
    lo: Frame,
    hi: Frame,
    bit: u64,
}
impl Split {
    fn cross(&mut self, kind: K, [a, b, t]: [u64; 3], plain: bool) -> bool {
        let c = self.bit;
        if t == c && matches!(kind, K::CCX | K::CX | K::X | K::R | K::Hmr | K::Swap)
            || kind == K::Swap && a == c
        {
            return false;
        }
        if kind == K::CCX && (a | b) & c != 0 {
            return self.hi.cross(K::CX, [a ^ b ^ c, 0, t], plain);
        }
        self.lo.cross(kind, [a, b, t], plain) && self.hi.cross(kind, [a, b, t], plain)
    }
    fn join(self) -> Option<Frame> {
        let Self { lo, hi, bit: c } = self;
        if lo.v != hi.v || lo.v & c != 0 {
            return None;
        }
        let mut h = hi;
        for _ in 0..2 {
            if ((lo.f ^ h.f) | (lo.g ^ h.g)) & !c == 0 {
                // Evaluate each row on c=0 and c=1. Their non-selector
                // parts agree, so interpolation is affine over GF(2).
                let f = (lo.f & !c) | if lo.p ^ h.p ^ (h.f & c != 0) { c } else { 0 };
                let g = (lo.g & !c) | if lo.q ^ h.q ^ (h.g & c != 0) { c } else { 0 };
                if f != 0 && g != 0 && f != g {
                    return Some(Frame { f, g, ..lo });
                }
            }
            std::mem::swap(&mut h.f, &mut h.g);
            std::mem::swap(&mut h.p, &mut h.q);
        }
        None
    }
}

pub(super) fn bridge(
    ops: &impl Tape,
    rev: bool,
    j: usize,
    end: usize,
    z: Frame,
    m: [u64; 3],
    w: &mut Window,
) -> Option<(usize, Frame)> {
    for bit in [m[0], m[1]] {
        if z.v & bit != 0 {
            continue;
        }
        let mut s = Split { lo: z, hi: z, bit };
        if !s.cross(K::CCX, m, true) {
            continue;
        }
        for k in j + 1..end.min(j + 129) {
            let o = ops.get_op(if rev { ops.len() - 1 - k } else { k });
            // Already encoded branch masks rule out recycling slots.
            let Some(mask) = w.masks(&o) else { break };
            if !s.cross(o.kind, mask, o.c_condition == NO_BIT) {
                break;
            }
            if o.kind == K::CCX {
                if let Some(next) = s.join() {
                    return Some((k, next));
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::super::super::tests::run_frame;
    use super::*;
    #[test]
    fn repeated_nonlinear_read() {
        let n = |a, b, t| Op {
            kind: K::CCX,
            q_control1: QubitId(a),
            q_control2: QubitId(b),
            q_target: QubitId(t),
            ..Op::empty()
        };
        let x = Op {
            kind: K::X,
            q_target: QubitId(2),
            ..Op::empty()
        };
        let a = n(0, 1, 2);
        let b = n(2, 3, 4);
        for rev in [false, true] {
            let mut g = vec![a, b, x, b, a];
            let saved = scan::<true, true>(&mut g, 6, rev, &[(0, 5)], &mut Change::default());
            assert_eq!(saved, 2);
            assert_eq!(g, [b, x, b]);
        }
    }
    #[test]
    fn dirty_join() {
        let mut count = 0;
        for bit in [1u64, 2, 4, 8] {
            for f in 1u64..16 {
                for g in 1u64..16 {
                    for v in 1u64..16 {
                        if f == g
                            || v & bit != 0
                            || (v & f).count_ones() % 2 != 0
                            || (v & g).count_ones() % 2 != 0
                        {
                            continue;
                        }
                        let lo = Frame {
                            f,
                            g,
                            v,
                            p: true,
                            q: false,
                        };
                        for k in 0..16 {
                            let hi = Frame {
                                f: f ^ if k & 1 != 0 { bit } else { 0 },
                                g: g ^ if k & 2 != 0 { bit } else { 0 },
                                p: k & 4 != 0,
                                q: k & 8 != 0,
                                v,
                            };
                            if hi.f == 0 || hi.g == 0 || hi.f == hi.g {
                                continue;
                            }
                            let Some(r) = (Split { lo, hi, bit }).join() else {
                                continue;
                            };
                            for x in 0..16 {
                                assert_eq!(
                                    run_frame(r, x),
                                    run_frame(if x & bit == 0 { lo } else { hi }, x)
                                );
                                count += 1;
                            }
                        }
                    }
                }
            }
        }
        eprintln!("JOIN dirty comparisons={count}");
        assert!(count > 0);
    }
}
