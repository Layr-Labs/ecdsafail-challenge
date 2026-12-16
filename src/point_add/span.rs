//! A bounded search for an exact product parity over current physical
//! wires. Indices can be stale. Every step uses the actual current row.
use super::*;
pub(super) struct Span {
    slots: Vec<[usize; 4]>,
}
impl Span {
    pub(super) fn new(active: bool) -> Self {
        Self {
            slots: vec![[usize::MAX; 4]; if active { SLOTS } else { 0 }],
        }
    }
    pub(super) fn note(&mut self, q: usize, row: &Row) {
        if let Some(&id) = row.last() {
            let entries = &mut self.slots[id as usize % SLOTS];
            if entries[0] != q {
                entries.rotate_right(1);
                entries[0] = q;
            }
        }
    }
    fn search(
        &self,
        mut r: Row,
        t: usize,
        w: &[Row],
        nb: u32,
        path: &mut Vec<usize>,
        fuel: &mut u32,
    ) -> Option<Row> {
        while let Some(&pivot) = r.last() {
            if pivot <= nb {
                break;
            }
            if path.len() >= 12 {
                return None;
            }
            let mut choices = [usize::MAX; 4];
            let mut k = 0;
            for &q in &self.slots[pivot as usize % SLOTS] {
                if q < w.len()
                    && q != t
                    && w[q].last() == Some(&pivot)
                    && !choices[..k].contains(&q)
                {
                    choices[k] = q;
                    k += 1;
                }
            }
            if k == 0 {
                return None;
            }
            // A strict decrease of the leading non-classical identifier
            // precludes cycles. Prefer the most recently updated holder.
            for &q in &choices[..k - 1] {
                *fuel = fuel.checked_sub(1)?;
                let n = path.len();
                path.push(q);
                if let Some(v) = self.search(xor(&r, &w[q]), t, w, nb, path, fuel) {
                    return Some(v);
                }
                path.truncate(n);
            }
            let q = choices[k - 1];
            r = xor(&r, &w[q]);
            path.push(q);
        }
        Some(r)
    }
    pub(super) fn solve(&self, p: &Row, t: usize, w: &[Row], nb: u32) -> Option<Vec<Op>> {
        if let Some(&id) = p.last() {
            if id > nb
                && !self.slots[id as usize % SLOTS]
                    .iter()
                    .any(|&q| q < w.len() && q != t && w[q].last() == Some(&id))
            {
                return None;
            }
        }
        let mut path = vec![];
        let residual = self.search(p.clone(), t, w, nb, &mut path, &mut 16)?;
        // The only possible low identifiers are 0 (one) and input bits
        // that the prescan proved immutable for the entire stream.
        let mut gates: Vec<_> = path
            .into_iter()
            .map(|q| Op {
                kind: K::CX,
                q_control1: QubitId(q as u64),
                q_target: QubitId(t as u64),
                ..Op::empty()
            })
            .collect();
        for bit in residual {
            gates.push(Op {
                kind: K::X,
                q_target: QubitId(t as u64),
                c_condition: if bit == 0 {
                    NO_BIT
                } else {
                    BitId(bit as u64 - 1)
                },
                ..Op::empty()
            });
        }
        Some(gates)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn live_parity() {
        let mut s = Span::new(true);
        let mut w = vec![vec![3, 5], vec![2, 3], vec![0, 1, 2], vec![5], vec![4]];
        for (q, r) in w.iter().enumerate() {
            s.note(q, r)
        }
        let g = s.solve(&vec![5], 3, &w, 1).unwrap();
        assert_eq!(g.len(), 5);
        for o in &g {
            o.try_validate().unwrap();
        }
        for x in 0..32u32 {
            let eval = |r: &Row| {
                r.iter()
                    .fold(0, |a, &i| a ^ if i == 0 { 1 } else { (x >> (i - 1)) & 1 })
            };
            let mut result = 0;
            for o in &g {
                result ^= if o.kind == K::CX {
                    eval(&w[o.q_control1.0 as usize])
                } else if o.c_condition == NO_BIT {
                    1
                } else {
                    x & 1
                };
            }
            assert_eq!(result, eval(&vec![5]));
        }
        w[0] = vec![2, 4];
        assert!(s.solve(&vec![5], 3, &w, 1).is_none());
    }
}
