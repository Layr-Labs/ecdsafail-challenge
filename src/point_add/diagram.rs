//! Backwards decision diagram of the counterexample set. The root is
//! always the newest remaining SSA value. Substitution cannot bring
//! it back. An unconstrained input is existentially projected out.
use super::*;
type Edge = u16;
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Node {
    var: u32,
    low: Edge,
    high: Edge,
}
const CAP: usize = 1536;
const BUCKETS: usize = 2048;
#[derive(Clone, Copy, Default)]
struct Memo {
    key: u32,
    edge: Edge,
}
pub(super) struct Diagram {
    nodes: Vec<Node>,
    index: Vec<Edge>,
    memo: Vec<Memo>,
    fuel: usize,
}
impl Diagram {
    pub(super) fn new() -> Self {
        Self {
            nodes: Vec::with_capacity(CAP),
            index: vec![0; BUCKETS],
            memo: vec![Memo::default(); BUCKETS],
            fuel: 0,
        }
    }
    fn bucket(x: u32) -> usize {
        (x.wrapping_mul(0x9e3779b9) >> 21) as usize
    }
    fn make(&mut self, var: u32, low: Edge, high: Edge) -> Option<Edge> {
        if low == high {
            return Some(low);
        }
        let sign = low & 1;
        let n = Node {
            var,
            low: low ^ sign,
            high: high ^ sign,
        };
        let slot = Self::bucket(var.rotate_left(12) ^ (n.low as u32) << 14 ^ n.high as u32);
        let mut k = self.index[slot] as usize;
        // A missed intern only costs nodes. Hashes must never alias functions.
        if k == 0 || self.nodes[k] != n {
            k = self.nodes.len();
            if k >= CAP {
                return None;
            }
            self.nodes.push(n);
            self.index[slot] = k as Edge;
        }
        Some(((k as Edge) << 1) ^ sign)
    }
    fn lit(&mut self, v: u32) -> Option<Edge> {
        if v < 2 {
            Some(v as Edge)
        } else {
            self.make(v, 0, 1)
        }
    }
    fn read(&self, x: Edge) -> Node {
        let mut n = self.nodes[(x >> 1) as usize];
        n.low ^= x & 1;
        n.high ^= x & 1;
        n
    }
    fn op<const XOR: bool>(&mut self, x: Edge, y: Edge, depth: u32) -> Option<Edge> {
        let (x, y) = (x.min(y), x.max(y));
        if x == 0 {
            return Some(if XOR { y } else { 0 });
        }
        if x == 1 {
            return Some(if XOR { y ^ 1 } else { y });
        }
        if x == y {
            return Some(if XOR { 0 } else { x });
        }
        if x ^ y == 1 {
            return Some(XOR as Edge);
        }
        if depth > 64 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        let key = ((x as u32) << 16) | (y as u32) | ((XOR as u32) << 31);
        let slot = Self::bucket(key);
        let m = self.memo[slot];
        if m.key == key {
            return Some(m.edge);
        }
        let a = self.read(x);
        let b = self.read(y);
        let v = a.var.max(b.var);
        let branch = |n: Node, k| if n.var == v { (n.low, n.high) } else { (k, k) };
        let (xl, xh) = branch(a, x);
        let (yl, yh) = branch(b, y);
        let lo = self.op::<XOR>(xl, yl, depth + 1)?;
        let hi = self.op::<XOR>(xh, yh, depth + 1)?;
        let edge = self.make(v, lo, hi)?;
        self.memo[slot] = Memo { key, edge };
        Some(edge)
    }
    fn root(&mut self, names: &Names, x: u32, y: u32, rest: &[u32]) -> Option<Edge> {
        self.nodes.clear();
        self.nodes.push(Node::default());
        self.index.fill(0);
        self.memo.fill(Memo::default());
        self.fuel = 4096;
        let a = self.lit(x)?;
        let b = self.lit(y)?;
        let mut p = self.op::<false>(a, b, 0)?;
        for &r in rest {
            let f = self.lit(r)?;
            p = self.op::<true>(p, f, 0)?;
        }
        for _ in 0..512 {
            if p < 2 {
                return Some(p);
            }
            let Node { var, low, high } = self.read(p);
            let d = names.defs[var as usize % SIZE];
            if names.next - var >= SIZE as u32 || d.x == 0 {
                // A leaf is independent of every older node in the
                // relaxed problem. Project by taking the union of cases.
                p = self.op::<false>(low ^ 1, high ^ 1, 0)? ^ 1;
            } else {
                let z = self.lit(d.z)?;
                let x = self.lit(d.x)?;
                let y = self.lit(d.y)?;
                let xy = self.op::<false>(x, y, 0)?;
                let f = self.op::<true>(z, xy, 0)?;
                let delta = self.op::<true>(low, high, 0)?;
                let diff = self.op::<false>(delta, f, 0)?;
                p = self.op::<true>(low, diff, 0)?;
            }
        }
        None
    }
    pub(super) fn check(&mut self, names: &Names, x: u32, y: u32, rest: &[u32]) -> bool {
        self.root(names, x, y, rest) == Some(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compare() {
        let mut solver = Diagram::new();
        let mut n = Names::new();
        let mut vals = vec![(ZERO, 0), (ONE, !0u64)];
        for j in 0..6 {
            vals.push((
                n.fresh(),
                (0..64).fold(0, |a, k| a | (((k >> j) & 1u64) << k)),
            ));
        }
        let mut seed = 9101u64;
        let mut pick = |k: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as usize % k
        };
        let mut valid = 0;
        for _ in 0..60 {
            let (a, u) = vals[pick(vals.len())];
            let (b, v) = vals[pick(vals.len())];
            let (c, w) = vals[pick(vals.len())];
            let h = n.toggle(c, a, b);
            vals.push((h, w ^ (u & v)));
            if solver.check(&n, a.id, b.id, &[c.id, h.id]) {
                valid += 1
            }
            for _ in 0..24 {
                let (d, t) = vals[pick(vals.len())];
                if let Some(result) = solver.root(&n, a.id, b.id, &[c.id, d.id]) {
                    assert_eq!(result, ((u & v) ^ w ^ t != 0) as Edge);
                }
            }
        }
        assert!(valid > 48);
        let mut carry = vals[2].0;
        for i in 0..170 {
            carry = n.toggle(ZERO, carry, vals[3 + i % 5].0);
        }
        assert!(solver.check(&n, carry.id, vals[2].0.id, &[carry.id]));
        assert!(!solver.check(&n, carry.id, vals[2].0.id, &[]));
    }
}
