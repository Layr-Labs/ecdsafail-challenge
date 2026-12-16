//! Try to refute the unique control assignment on which a proposed
//! affine replacement differs from a CCX. All rows are equations = 0.
//! The largest SSA ID is eliminated first. Truncation only loses hits.
use super::*;

#[derive(Clone, Copy, Default)]
struct Row([u32; 16]);
impl Row {
    fn toggle(&mut self, x: u32) -> Option<()> {
        if x == 0 {
            return Some(());
        }
        let k = self.0.iter().position(|&j| j <= x)?;
        if self.0[k] == x {
            self.0.copy_within(k + 1.., k);
            self.0[15] = 0;
        } else {
            if self.0[15] != 0 {
                return None;
            }
            self.0.copy_within(k..15, k + 1);
            self.0[k] = x;
        }
        Some(())
    }
    fn literal(x: u32, one: bool) -> Self {
        let mut r = Self::default();
        r.toggle(x).unwrap();
        if one {
            r.toggle(1).unwrap();
        }
        r
    }
}
#[derive(Clone, Copy, Default)]
struct System {
    rows: [Row; 24],
    n: usize,
}
impl System {
    // Rows have distinct leading variables and are sorted by pivot.
    fn insert(&mut self, mut r: Row) -> Option<()> {
        while r.0[0] != 0 {
            let p = r.0[0];
            let i = self.rows[..self.n].partition_point(|v| v.0[0] < p);
            if i < self.n && self.rows[i].0[0] == p {
                for &j in &self.rows[i].0 {
                    if j == 0 {
                        break;
                    }
                    r.toggle(j)?;
                }
            } else {
                if self.n == self.rows.len() {
                    return None;
                }
                self.rows.copy_within(i..self.n, i + 1);
                self.rows[i] = r;
                self.n += 1;
                break;
            }
        }
        Some(())
    }
    fn refute(&mut self, names: &Names, fuel: &mut usize, depth: usize) -> Option<()> {
        while self.n != 0 {
            if self.rows[0].0[0] == 1 {
                return Some(());
            }
            *fuel = fuel.checked_sub(1)?;
            self.n -= 1;
            let mut r = self.rows[self.n];
            let id = r.0[0];
            // A free pivot occurs in no other row. Older SSA definitions
            // cannot refer to it. Forgetting it enlarges the solution set.
            if names.next - id >= SIZE as u32 {
                continue;
            }
            let d = names.defs[id as usize % SIZE];
            if d.x == 0 {
                continue;
            }
            r.toggle(id)?;
            r.toggle(d.z)?;
            if d.x == 1 {
                r.toggle(d.y)?;
                self.insert(r)?;
            } else if r.0[0] == 1 {
                self.insert(Row::literal(d.x, true))?;
                self.insert(Row::literal(d.y, true))?;
            } else {
                if depth >= 24 {
                    return None;
                }
                // x=0 requires r=0. x=1 requires r=y. A single open
                // branch rejects this candidate, including on exhaustion.
                let mut low = *self;
                low.insert(Row::literal(d.x, false))?;
                low.insert(r)?;
                low.refute(names, fuel, depth + 1)?;
                self.insert(Row::literal(d.x, true))?;
                r.toggle(d.y)?;
                self.insert(r)?;
            }
        }
        None
    }
}
fn impossible(names: &Names, x: Value, y: Value, ax: bool, by: bool) -> bool {
    let mut s = System::default();
    s.insert(Row::literal(x.id, !by)).unwrap();
    s.insert(Row::literal(y.id, !ax)).unwrap();
    s.refute(names, &mut 1024, 0).is_some()
}
pub(super) fn solve(
    names: &Names,
    w: &[Value],
    a: usize,
    b: usize,
    t: usize,
    stats: &mut Stats,
) -> Option<Vec<Op>> {
    let (x, y) = (w[a], w[b]);
    for (k, (ax, by)) in [(false, false), (true, false), (false, true), (true, true)]
        .into_iter()
        .enumerate()
    {
        // xy + ax*x + by*y + ax*by = (x + by)(y + ax).
        let u = if by { !x.sig } else { x.sig };
        let v = if ax { !y.sig } else { y.sig };
        if u & v != 0 {
            continue;
        }
        stats.queries[k] += 1;
        if impossible(names, x, y, ax, by) {
            stats.hits[k] += 1;
            let mut g = vec![];
            if ax {
                g.push(cx(a, t));
            }
            if by {
                g.push(cx(b, t));
            }
            if ax && by {
                g.push(flip(t));
            }
            return Some(g);
        }
    }
    None
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn dirty_chain() {
        let cc = |a, b, t| Op {
            kind: K::CCX,
            q_control1: QubitId(a),
            q_control2: QubitId(b),
            q_target: QubitId(t),
            ..Op::empty()
        };
        let mut src = vec![
            flip(5),
            Op {
                kind: K::Hmr,
                q_target: QubitId(2),
                c_target: crate::circuit::BitId(0),
                ..Op::empty()
            },
            cc(0, 1, 2),
        ];
        for _ in 0..32 {
            src.extend([cx(3, 2), cx(4, 2), cx(3, 2), cx(4, 2)]);
        }
        src.extend([flip(0), cc(0, 2, 3)]);
        let mut out = src.clone();
        assert_eq!(super::super::backward(&mut out, 6), 1);
        super::super::super::tests::check(&src, &out);
        src.remove(1);
        assert_eq!(super::super::backward(&mut src, 6), 0);
    }
    #[test]
    fn implications() {
        let mut n = Names::new();
        let a = n.fresh();
        let b = n.fresh();
        let p = n.toggle(ZERO, a, b);
        let z = n.toggle(a, ONE, p);
        assert!(impossible(&n, p, z, false, false));
        assert!(!impossible(&n, p, a, false, false));
        let mut values = vec![(ZERO, 0), (ONE, !0u64)];
        for j in 0..6 {
            values.push((
                n.fresh(),
                (0..64).fold(0, |acc, k| acc | (((k >> j) & 1u64) << k)),
            ));
        }
        let mut r = 390131u64;
        let mut next = |k: usize| {
            r ^= r << 13;
            r ^= r >> 7;
            r ^= r << 17;
            r as usize % k
        };
        let mut count = 0;
        for _ in 0..120 {
            let (v, m) = values[next(values.len())];
            let (x, i) = values[next(values.len())];
            let (y, j) = values[next(values.len())];
            let q = n.toggle(v, x, y);
            let f = m ^ (i & j);
            values.push((q, f));
            for _ in 0..6 {
                let (other, h) = values[next(values.len())];
                for (ax, by) in [(false, false), (true, false), (false, true), (true, true)] {
                    if impossible(&n, q, other, ax, by) {
                        count += 1;
                        assert_eq!((if by { !f } else { f }) & (if ax { !h } else { h }), 0);
                    }
                }
            }
        }
        assert!(count > 0);
    }
}
