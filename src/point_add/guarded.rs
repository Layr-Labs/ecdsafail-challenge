//! Select a parity of ordinary and classically guarded Clifford gates.
//! Projection is a proposal only. The immutable versions of the qubits
//! and flags must pass the same exact Boolean ring test as a CCX.
use super::*;
use crate::circuit::BitId;
const FLAGS: usize = 12;
const LIVE: usize = 16;
const MAX: usize = 3 + 3 * FLAGS + LIVE;
#[derive(Clone, Copy)]
struct Literal {
    bit: usize,
    q: usize,
    x: Value,
    y: Value,
}
const SINGLE: Literal = Literal {
    bit: usize::MAX,
    q: usize::MAX,
    x: ONE,
    y: ONE,
};
pub(super) struct Basis {
    rows: [(u128, u64); 128],
    flags: [usize; FLAGS],
    live: [usize; LIVE],
    features: [Literal; MAX],
    used: u128,
    count: usize,
}
impl Basis {
    pub(super) fn new() -> Self {
        Self {
            rows: [(0, 0); 128],
            flags: [usize::MAX; FLAGS],
            live: [usize::MAX; LIVE],
            features: [SINGLE; MAX],
            used: 0,
            count: 0,
        }
    }
    pub(super) fn note(&mut self, o: &Op) {
        let t = o.q_target.0 as usize;
        let recent = |a: &mut [usize], q: usize| {
            let k = a.iter().position(|&j| j == q).unwrap_or(a.len() - 1);
            a[..=k].rotate_right(1);
            a[0] = q;
        };
        recent(&mut self.live, t);
        if o.c_condition != NO_BIT && matches!(o.kind, K::X | K::CX | K::CCX) {
            recent(&mut self.flags, o.c_condition.0 as usize);
        }
    }
    fn reduce(&self, mut key: u128) -> (u128, u64) {
        let mut use_set = 0;
        while key != 0 {
            let j = key.trailing_zeros();
            if self.used >> j & 1 == 0 {
                break;
            }
            let (v, m) = self.rows[j as usize];
            key ^= v;
            use_set ^= m;
        }
        (key, use_set)
    }
    fn offer(&mut self, l: Literal) {
        let (v, m) = self.reduce(l.x.sig & l.y.sig);
        if v == 0 {
            return;
        }
        let j = v.trailing_zeros();
        self.rows[j as usize] = (v, m ^ (1u64 << self.count));
        self.used |= 1u128 << j;
        self.features[self.count] = l;
        self.count += 1;
    }
    pub(super) fn solve(
        &mut self,
        names: &Names,
        w: &[Value],
        c: &[Value],
        a: usize,
        b: usize,
        t: usize,
        stats: &mut Stats,
    ) -> Option<Vec<Op>> {
        self.used = 0;
        self.count = 0;
        let p = w[a].sig & w[b].sig;
        let qa = Literal {
            q: a,
            x: w[a],
            ..SINGLE
        };
        let qb = Literal {
            q: b,
            x: w[b],
            ..SINGLE
        };
        for l in [SINGLE, qa, qb] {
            self.offer(l);
        }
        let mut result = self.reduce(p);
        if result.0 != 0 {
            for q in self.live {
                if q < w.len() && q != t && q != a && q != b {
                    self.offer(Literal {
                        q,
                        x: w[q],
                        ..SINGLE
                    });
                }
            }
            result = self.reduce(p);
        }
        if result.0 != 0 {
            for bit in self.flags {
                if bit >= c.len() {
                    break;
                }
                for l in [SINGLE, qa, qb] {
                    self.offer(Literal {
                        bit,
                        y: c[bit],
                        ..l
                    });
                }
            }
            result = self.reduce(p);
        }
        let (err, set) = result;
        if err != 0 {
            return None;
        }
        let mut terms = vec![(w[a].id, w[b].id)];
        let mut guard = false;
        for j in bits(set) {
            let l = self.features[j];
            terms.push((l.x.id, l.y.id));
            guard |= l.bit != usize::MAX;
        }
        let mode = 2 * (guard as usize) + (set.count_ones() > 2) as usize;
        stats.queries[mode] += 1;
        let depth = prove(names, &terms)?;
        stats.deep = stats.deep.max(depth);
        stats.hits[mode] += 1;
        Some(
            bits(set)
                .map(|j| {
                    let l = self.features[j];
                    let mut o = if l.q == usize::MAX {
                        flip(t)
                    } else {
                        cx(l.q, t)
                    };
                    if l.bit != usize::MAX {
                        o.c_condition = BitId(l.bit as u64);
                    }
                    o
                })
                .collect(),
        )
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn cc(a: u64, b: u64, t: u64) -> Op {
        Op {
            kind: K::CCX,
            q_target: QubitId(t),
            q_control1: QubitId(a),
            q_control2: QubitId(b),
            ..Op::empty()
        }
    }
    #[test]
    fn mixed() {
        let h = |t| Op {
            kind: K::Hmr,
            q_target: QubitId(t),
            c_target: BitId(0),
            ..Op::empty()
        };
        let cond = Op {
            c_condition: BitId(1),
            ..flip(1)
        };
        let run = |mut input: Vec<Op>, want| {
            let src = input.clone();
            assert_eq!(super::super::guarded(&mut input, 6), want);
            super::super::super::tests::check(&src, &input);
        };
        run(vec![flip(5), h(1), cond, cx(0, 1), cc(0, 1, 2)], 1);
        run(vec![flip(5), cond, cx(0, 1), cc(0, 1, 2)], 0);
        run(
            vec![
                flip(5),
                h(1),
                cond,
                Op {
                    kind: K::BitStore0,
                    c_target: BitId(1),
                    ..Op::empty()
                },
                cc(0, 1, 2),
            ],
            0,
        );
        run(
            vec![
                flip(5),
                h(3),
                cc(0, 1, 3),
                cx(4, 3),
                cx(5, 3),
                flip(4),
                flip(5),
                cc(0, 1, 2),
            ],
            1,
        );
    }
}
