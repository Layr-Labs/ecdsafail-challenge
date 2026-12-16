//! Backwards six-variable cuts through the most recent XOR and AND nodes.
//! Truth-table variables refer to immutable SSA values, not physical slots.
//! Trying a fresh cut at every CCX retains local relations even after the
//! forward support cap has been exceeded. Unknown values are independent.
use super::*;
const SIZE: usize = 1 << 17;
const VAR: [u64; 6] = [
    0xaaaaaaaaaaaaaaaa,
    0xcccccccccccccccc,
    0xf0f0f0f0f0f0f0f0,
    0xff00ff00ff00ff00,
    0xffff0000ffff0000,
    0xffffffff00000000,
];
#[derive(Default, Clone, Copy)]
struct Node {
    a: u32,
    b: u32,
    and: bool,
    holder: usize,
}
struct Dag {
    idx: u32,
    nodes: Vec<Node>,
}
impl Dag {
    fn new() -> Self {
        Self {
            idx: 0,
            nodes: vec![Node::default(); SIZE],
        }
    }
    fn add(&mut self, a: u32, b: u32, and: bool) -> u32 {
        self.idx = self.idx.checked_add(2).expect("too many SSA values");
        self.nodes[self.idx as usize / 2 % SIZE] = Node {
            a,
            b,
            and,
            holder: usize::MAX,
        };
        self.idx
    }
    fn fresh(&mut self) -> u32 {
        self.add(0, 0, false)
    }
    fn get(&self, id: u32) -> Option<Node> {
        let k = id & !1;
        (k > 0 && self.idx - k < 2 * SIZE as u32).then(|| self.nodes[k as usize / 2 % SIZE])
    }
    fn mark(&mut self, id: u32, q: usize) {
        if self.get(id).is_some() {
            self.nodes[id as usize / 2 % SIZE].holder = q;
        }
    }
    fn xor(&mut self, u: u32, v: u32) -> u32 {
        let c = (u ^ v) & 1;
        let (a, b) = (u & !1, v & !1);
        if a == b || a == 0 || b == 0 {
            return u ^ v;
        }
        for (x, y) in [(a, b), (b, a)] {
            if let Some(z) = self.get(x) {
                if !z.and && (z.a == y || z.b == y) {
                    return z.a ^ z.b ^ y ^ c;
                }
            }
        }
        self.add(a, b, false) ^ c
    }
    fn and(&mut self, u: u32, v: u32) -> u32 {
        if u == v || v == 1 {
            u
        } else if u == 1 {
            v
        } else if u == 0 || v == 0 || u ^ v == 1 {
            0
        } else {
            self.add(u, v, true)
        }
    }
}
#[derive(Default)]
struct Cut {
    ids: [u32; 6],
    n: usize,
}
impl Cut {
    fn table(&mut self, id: u32) -> Option<u64> {
        let neg = 0u64.wrapping_sub((id & 1) as u64);
        let key = id & !1;
        if key == 0 {
            return Some(neg);
        }
        let old = self.ids[..self.n].iter().position(|&x| x == key);
        let i = if let Some(i) = old {
            i
        } else {
            let i = self.ids[..self.n]
                .iter()
                .position(|&x| x == 0)
                .unwrap_or(self.n);
            if i == 6 {
                return None;
            }
            self.ids[i] = key;
            self.n = self.n.max(i + 1);
            i
        };
        Some(VAR[i] ^ neg)
    }
    // Replace one coordinate by its two predecessors. The cofactors
    // l and r are replicated to both halves before the old variable's
    // bit position is reused by a new input. No truth rows are sampled.
    fn expand(&mut self, d: &Dag, x: &mut u64, y: &mut u64) -> bool {
        let mut best = 0;
        let mut at = 0;
        let mut node = Node::default();
        for (i, &id) in self.ids[..self.n].iter().enumerate() {
            if id > best {
                if let Some(z) = d.get(id) {
                    if z.a != 0 {
                        best = id;
                        at = i;
                        node = z;
                    }
                }
            }
        }
        if best == 0 {
            return false;
        }
        self.ids[at] = 0;
        let (Some(a), Some(b)) = (self.table(node.a), self.table(node.b)) else {
            return false;
        };
        let f = if node.and { a & b } else { a ^ b };
        let m = VAR[at];
        let s = 1 << at;
        for g in [x, y] {
            let l = *g & !m;
            let r = *g & m;
            *g = ((l | (l << s)) & !f) | ((r | (r >> s)) & f);
        }
        true
    }
}
fn linears() -> [u64; 64] {
    std::array::from_fn(|i| bits(i as u64).fold(0, |acc, j| acc ^ VAR[j]))
}
// The zero and singleton inputs determine the only possible affine
// function. Compare all 64 entries before using its coefficients.
fn recognize(r: u64, linear: &[u64; 64]) -> Option<(usize, bool)> {
    let inv = r & 1 != 0;
    let r = if inv { !r } else { r };
    let idx = ((r >> 1 & 1)
        | (r >> 1 & 2)
        | (r >> 2 & 4)
        | (r >> 5 & 8)
        | (r >> 12 & 16)
        | (r >> 27 & 32)) as usize;
    (linear[idx] == r).then_some((idx, inv))
}
// The physical controls remain available even when their definitions
// have been expanded. Try all four coefficients for these two terms.
// Every other nonzero coefficient requires a current non-target holder.
fn solve(
    d: &Dag,
    w: &[u32],
    a: usize,
    b: usize,
    t: usize,
    linear: &[u64; 64],
) -> Option<(usize, Vec<Op>)> {
    let mut cut = Cut::default();
    let mut x = cut.table(w[a])?;
    let mut y = cut.table(w[b])?;
    for depth in 0..24 {
        let p = x & y;
        'try_row: for (f, u, v) in [
            (p, false, false),
            (p ^ x, true, false),
            (p ^ y, false, true),
            (p ^ x ^ y, true, true),
        ] {
            let Some((mask, mut inv)) = recognize(f, linear) else {
                continue;
            };
            let mut gates = Vec::new();
            let cx = |q: usize| Op {
                kind: K::CX,
                q_control1: QubitId(q as u64),
                q_target: QubitId(t as u64),
                ..Op::empty()
            };
            for j in bits(mask as u64) {
                let id = cut.ids[j];
                let Some(q) = d.get(id).map(|n| n.holder) else {
                    continue 'try_row;
                };
                if q == t || q >= w.len() || w[q] & !1 != id {
                    continue 'try_row;
                }
                inv ^= w[q] & 1 != 0;
                gates.push(cx(q));
            }
            if u {
                gates.push(cx(a));
            }
            if v {
                gates.push(cx(b));
            }
            if inv {
                gates.push(Op {
                    kind: K::X,
                    q_target: QubitId(t as u64),
                    ..Op::empty()
                });
            }
            return Some((depth, gates));
        }
        if !cut.expand(d, &mut x, &mut y) {
            break;
        }
    }
    None
}
pub(super) fn apply(ops: &mut Vec<Op>, width: usize) -> usize {
    let start = std::time::Instant::now();
    if width < 3 || ops.iter().any(|o| o.kind == K::PushCondition) {
        return 0;
    }
    let mut d = Dag::new();
    let mut w: Vec<_> = (0..width)
        .map(|i| {
            let v = d.fresh();
            d.mark(v, i);
            v
        })
        .collect();
    let linear = linears();
    let mut edits = vec![];
    let mut seen = false;
    let mut hist = [0usize; 24];
    for (i, o) in ops.iter().enumerate() {
        let t = o.q_target.0 as usize;
        let a = o.q_control1.0 as usize;
        let b = o.q_control2.0 as usize;
        let anchor = !seen && [a, b, t].contains(&(width - 1));
        seen |= anchor;
        let plain = o.c_condition == NO_BIT;
        let next = match o.kind {
            K::X if plain => w[t] ^ 1,
            K::CX if plain => d.xor(w[t], w[a]),
            K::CCX if plain => {
                if !anchor {
                    if let Some((n, gates)) = solve(&d, &w, a, b, t, &linear) {
                        hist[n] += 1;
                        let mut result = w[t];
                        for g in &gates {
                            result = if g.kind == K::X {
                                result ^ 1
                            } else {
                                d.xor(result, w[g.q_control1.0 as usize])
                            };
                        }
                        edits.push(Replace(i, gates));
                        w[t] = result;
                        d.mark(result, t);
                        continue;
                    }
                }
                let p = d.and(w[a], w[b]);
                d.xor(w[t], p)
            }
            K::Hmr | K::R if plain => 0,
            K::Swap if plain => {
                w.swap(t, a);
                d.mark(w[a], a);
                w[t]
            }
            K::Swap => {
                w[a] = d.fresh();
                d.fresh()
            }
            K::X | K::CX | K::CCX | K::R | K::Hmr => d.fresh(),
            _ => continue,
        };
        w[t] = next;
        d.mark(w[t], t);
    }
    let saved = edits.len();
    splice(ops, edits);
    eprintln!(
        "CONE saved={saved} depth={hist:?} wall={:.2}s",
        start.elapsed().as_secs_f64()
    );
    saved
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn truth_rows() {
        let lin = linears();
        for (i, &r) in lin.iter().enumerate() {
            assert_eq!(recognize(r, &lin), Some((i, false)));
            assert_eq!(recognize(!r, &lin), Some((i, true)));
            for j in 0..64 {
                assert!(recognize(r ^ (1 << j), &lin).is_none());
            }
        }
    }
    #[test]
    fn all_six_wire_cut_results() {
        let mut d = Dag::new();
        let mut w: Vec<u32> = (0..6).map(|_| d.fresh()).collect();
        let mut values = VAR;
        let mut seed = 42u64;
        let mut pick = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 32) as usize % 6
        };
        let lin = linears();
        let mut checked = 0;
        let mut expanded = 0;
        for i in 0..360_000 {
            if i % 48 == 0 {
                for j in 0..6 {
                    w[j] = d.fresh();
                    d.mark(w[j], j);
                }
                values = VAR;
            }
            let (a, b, t) = (pick(), pick(), pick());
            if a == b || a == t || b == t {
                continue;
            }
            if let Some((depth, out)) = solve(&d, &w, a, b, t, &lin) {
                let mut p = 0;
                for o in out {
                    o.try_validate().unwrap();
                    p ^= if o.kind == K::X {
                        !0
                    } else {
                        values[o.q_control1.0 as usize]
                    };
                }
                assert_eq!(p, values[a] & values[b]);
                checked += 1;
                expanded += usize::from(depth > 0);
            }
            match i % 8 {
                0 => {
                    w[t] = 0;
                    values[t] = 0;
                }
                1 => {
                    w[t] ^= 1;
                    values[t] = !values[t];
                }
                2 | 3 => {
                    w[t] = d.xor(w[t], w[a]);
                    values[t] ^= values[a];
                }
                _ => {
                    let z = d.and(w[a], w[b]);
                    w[t] = d.xor(w[t], z);
                    values[t] ^= values[a] & values[b];
                }
            }
            d.mark(w[t], t);
        }
        assert!(checked > 1000 && expanded > 100);
        eprintln!("six-wire cut products checked={checked} expanded={expanded}");
    }
}
