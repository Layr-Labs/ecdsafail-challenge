//! Two toggles with an unread common target can share a product even
//! when a reset changes a control. Motivated by t13w V5 row 69.
use super::*;
#[derive(Clone, Copy)]
struct Pair {
    at: usize,
    wires: [usize; 2],
    values: [Value; 2],
}
// The wire held v at every boundary in [prev, pos], including
// immediately before the destructive write at pos.
#[derive(Default)]
struct Past {
    pos: usize,
    prev: usize,
    q: usize,
    v: Value,
}
pub(super) struct History {
    rows: Vec<Vec<Pair>>,
    last: Vec<usize>,
    old: Vec<Past>,
    pub(super) trials: usize,
    pub(super) across: usize,
    pub(super) live: usize,
    pub(super) double: usize,
    pub(super) edits: usize,
    limit: usize,
}
impl History {
    pub(super) fn new(width: usize) -> Self {
        Self {
            rows: vec![vec![]; width],
            last: vec![0; width],
            old: (0..if width == 0 { 0 } else { SIZE })
                .map(|_| Past::default())
                .collect(),
            trials: 0,
            across: 0,
            live: 0,
            double: 0,
            edits: 0,
            limit: 0,
        }
    }
    pub(super) fn record(&mut self, i: usize, q: usize, v: Value) {
        if v.id > 1 {
            self.old[slot(v.sig)] = Past {
                pos: i,
                prev: self.last[q],
                q,
                v,
            };
        }
        self.last[q] = i + 1;
    }
    // Clear every history whose target could be observed or destroyed.
    // Intervening toggles on the target itself preserve its XOR difference.
    pub(super) fn read(&mut self, g: &Op) {
        for q in [g.q_control1, g.q_control2] {
            if q != NO_QUBIT {
                self.rows[q.0 as usize].clear();
            }
        }
        if matches!(g.kind, K::Hmr | K::R | K::CZ | K::Z | K::CCZ | K::Swap) {
            self.rows[g.q_target.0 as usize].clear();
        }
    }
    pub(super) fn hit(
        &mut self,
        ops: &[Op],
        i: usize,
        w: &[Value],
        names: &Names,
        index: &Index,
        edits: &mut Vec<Replace>,
    ) {
        let o = ops[i];
        let t = o.q_target.0 as usize;
        let wires = [o.q_control1.0 as usize, o.q_control2.0 as usize];
        let new = Pair {
            at: i,
            wires,
            values: wires.map(|q| w[q]),
        };
        let row = &mut self.rows[t];
        for &old in row.iter().rev() {
            if old.at < self.limit || i - old.at > SPAN {
                break;
            }
            let [a, b] = old.values;
            let [x, y] = new.values;
            let parity = (a.sig & b.sig) ^ (x.sig & y.sig);
            for u in 0..2 {
                for v in 0..2 {
                    let f = old.values[u];
                    let g = new.values[v];
                    let e = f.sig ^ g.sig;
                    if e != 0 && e != !0 {
                        continue;
                    }
                    let r = old.values[1 - u];
                    let s = new.values[1 - v];
                    // When g=f+e and e is constant, the toggles sum to
                    // f*(r+s) + e*s at the first endpoint or g*(r+s) + e*r
                    // at the second. Permit r+s to include another copy
                    // of the factor or a constant. Prove the full identity
                    // even if the fingerprints suggest an exact match.
                    let d = r.sig ^ s.sig;
                    for mix in [false, true] {
                        let m = d ^ if mix { f.sig } else { 0 };
                        let key = slot(m);
                        let gone = &self.old[key];
                        let q = index.live[key];
                        let cur = if q < w.len() { w[q] } else { ZERO };
                        for (early, j, h) in [(true, gone.q, gone.v), (false, q, cur)] {
                            let (src, ctrl, l, rhs) = if early {
                                (old, u, f, s)
                            } else {
                                (new, v, g, r)
                            };
                            // A matching constant needs no nonlinear gate.
                            let nil = m == 0 || m == !0;
                            if nil && !early {
                                continue;
                            }
                            if !nil {
                                if early && (gone.pos <= old.at || gone.prev > old.at) {
                                    continue;
                                }
                                if j >= w.len() || j == t || j == src.wires[ctrl] {
                                    continue;
                                }
                            }
                            let value = if nil { ZERO } else { h };
                            let inv = m ^ value.sig;
                            if inv != 0 && inv != !0 {
                                continue;
                            }
                            let add_ctrl = (inv != 0) ^ mix ^ (e != 0 && !early && mix);
                            let add_rhs = e != 0;
                            if parity
                                != ((l.sig & value.sig)
                                    ^ if add_ctrl { l.sig } else { 0 }
                                    ^ if add_rhs { rhs.sig } else { 0 })
                            {
                                continue;
                            }
                            self.trials += 1;
                            if prove(
                                names,
                                &[
                                    (a.id, b.id),
                                    (x.id, y.id),
                                    (l.id, value.id),
                                    (l.id, add_ctrl as u32),
                                    (rhs.id, add_rhs as u32),
                                ],
                            )
                            .is_none()
                            {
                                continue;
                            }
                            let (mut first, mut last) = (vec![], vec![]);
                            let (local, other) = if early {
                                (&mut first, &mut last)
                            } else {
                                (&mut last, &mut first)
                            };
                            if !nil {
                                local.push(Op {
                                    kind: K::CCX,
                                    q_target: o.q_target,
                                    q_control1: QubitId(src.wires[ctrl] as u64),
                                    q_control2: QubitId(j as u64),
                                    ..Op::empty()
                                });
                            }
                            if add_ctrl {
                                local.push(cx(src.wires[ctrl], t));
                            }
                            if add_rhs {
                                other.push(cx(
                                    if early {
                                        wires[1 - v]
                                    } else {
                                        old.wires[1 - u]
                                    },
                                    t,
                                ));
                            }
                            edits.push(Replace(old.at, first));
                            edits.push(Replace(i, last));
                            self.limit = i + 1;
                            self.edits += 1;
                            self.double += nil as usize;
                            self.live += (!early) as usize;
                            self.across += ops[old.at..i].iter().any(|o| o.kind == K::Hmr) as usize;
                            return;
                        }
                    }
                }
            }
        }
        if row.len() >= 8 {
            row.remove(0);
        }
        row.push(new);
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::BitId;
    #[test]
    fn endpoints() {
        let n = Op {
            kind: K::CCX,
            q_control1: QubitId(0),
            q_control2: QubitId(1),
            q_target: QubitId(2),
            ..Op::empty()
        };
        let h = |q| Op {
            kind: K::Hmr,
            q_target: QubitId(q),
            c_target: BitId(0),
            ..Op::empty()
        };
        let test = |gap: Vec<Op>, want| {
            let mut ops = vec![flip(5), n];
            ops.extend(gap);
            ops.push(n);
            let before = ops.clone();
            assert_eq!(super::super::difference(&mut ops, 6), want);
            super::super::super::tests::check(&before, &ops);
        };
        test(vec![cx(0, 2), cx(0, 3), h(0), cx(3, 0)], 1);
        test(vec![cx(3, 0)], 1);
        test(vec![flip(1), cx(3, 0)], 1);
        test(vec![flip(1)], 2);
        test(vec![cx(2, 4), cx(3, 0)], 0);
        test(vec![h(2), cx(3, 0)], 0);
        test(
            vec![
                Op {
                    kind: K::Z,
                    ..flip(2)
                },
                cx(3, 0),
            ],
            0,
        );
        test(vec![cx(4, 3), cx(0, 3), h(0), cx(3, 0)], 0);
    }
}
