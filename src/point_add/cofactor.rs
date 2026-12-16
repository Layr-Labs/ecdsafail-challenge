//! Exact cofactor proof for an affine combination of live wires. Cut
//! inputs are unconstrained. Each branch fixes one independent affine
//! factor. Every surviving AND in that branch is simplified again.
use super::*;

const CAP: usize = 384;
type Rows = [u128; CAP];
type Gate = [usize; 3];
struct Cut {
    limit: usize,
    lookup: [u16; 512],
    ids: [u32; CAP],
    ops: [Gate; CAP],
    n: usize,
}
impl Cut {
    fn new(limit: usize) -> Self {
        Self {
            limit,
            lookup: [0; 512],
            ids: [0; CAP],
            ops: [[0; 3]; CAP],
            n: 2,
        }
    }
    // Reserve an index for every input, including the siblings of every
    // open recursion frame. Anything outside the budget is independent.
    fn visit(&mut self, names: &Names, id: u32, reserve: usize, depth: usize) -> usize {
        if id <= 1 {
            return id as usize;
        }
        // A hash collision can cost time but cannot alias inputs.
        let slot = (id as usize) % self.lookup.len();
        let old = self.lookup[slot] as usize;
        if old != 0 {
            if self.ids[old] == id {
                return old;
            }
            if let Some(j) = self.ids[2..self.n].iter().position(|&i| i == id) {
                return j + 2;
            }
        }
        let mut gate = [0; 3];
        if depth != 0 && self.n + reserve + 4 <= self.limit && names.next - id < SIZE as u32 {
            let d = names.defs[id as usize % SIZE];
            if d.x != 0 {
                gate[0] = self.visit(names, d.z, reserve + 3, depth - 1);
                gate[1] = self.visit(names, d.x, reserve + 2, depth - 1);
                gate[2] = self.visit(names, d.y, reserve + 1, depth - 1);
            }
        }
        let j = self.n;
        self.n += 1;
        self.ops[j] = gate;
        self.ids[j] = id;
        self.lookup[slot] = j as u16;
        j
    }
}
// Each assigned pivot has a triangular equation (constant bit zero is
// never a pivot). Reducing lowest first strictly advances the next pivot.
// Children may overwrite only unassigned slots and the suffix of v, so
// neither a full row copy nor a substitution over the prefix is needed.
#[inline]
fn reduce_row(mut x: u128, mask: u128, rules: &[u128; 128]) -> u128 {
    while x & mask != 0 {
        x ^= rules[(x & mask).trailing_zeros() as usize];
    }
    x
}
fn lazy(
    ops: &[Gate],
    mut k: usize,
    v: &mut Rows,
    fuel: &mut usize,
    mut mask: u128,
    rules: &mut [u128; 128],
) -> bool {
    while k < ops.len() {
        let [z, a, b] = ops[k];
        if a == 0 {
            v[k] = 1u128 << z;
        } else {
            let x = reduce_row(v[a], mask, rules);
            let y = reduce_row(v[b], mask, rules);
            let p = if x == 0 || y == 0 || x ^ y == 1 {
                0
            } else if x == 1 || x == y {
                y
            } else if y == 1 {
                x
            } else {
                if *fuel == 0 {
                    return false;
                }
                *fuel -= 1;
                let pivot = (x & !1).trailing_zeros() as usize;
                mask |= 1u128 << pivot;
                rules[pivot] = x;
                v[k] = v[z];
                if !lazy(ops, k + 1, v, fuel, mask, rules) {
                    return false;
                }
                rules[pivot] = x ^ 1;
                y
            };
            v[k] = v[z] ^ p;
        }
        k += 1;
    }
    reduce_row(v[k - 1], mask, rules) == 0
}

#[cfg(test)]
fn eager(ops: &[Gate], mut k: usize, v: &mut Rows, fuel: &mut usize) -> bool {
    while k < ops.len() {
        let [z, a, b] = ops[k];
        if a == 0 {
            v[k] = 1u128 << z;
        } else {
            let (x, y) = (v[a], v[b]);
            let p = if x == 0 || y == 0 || x ^ y == 1 {
                0
            } else if x == 1 || x == y {
                y
            } else if y == 1 {
                x
            } else {
                if *fuel == 0 {
                    return false;
                }
                *fuel -= 1;
                let pivot = 1u128 << (x & !1).trailing_zeros();
                let mut low = *v;
                for j in 2..k {
                    if v[j] & pivot != 0 {
                        low[j] ^= x;
                        v[j] ^= x ^ 1;
                    }
                }
                if !eager(ops, k, &mut low, fuel) {
                    return false;
                }
                // x is one on the second branch. Re-read z and y
                // after substituting the pivot.
                v[b]
            };
            v[k] = v[z] ^ p;
        }
        k += 1;
    }
    v[k - 1] == 0
}
#[cfg(test)]
fn check(names: &Names, x: u32, y: u32, residual: &[u32]) -> bool {
    check_with(names, x, y, residual, false)
}
#[cfg(test)]
fn check_with(names: &Names, x: u32, y: u32, residual: &[u32], wide: bool) -> bool {
    cached(&mut Memo::default(), names, x, y, residual, wide)
}

// Per-scan memo. Gate numbering is topological, with a distinct coordinate
// for each independent leaf. Identical complete gate lists define exactly
// the same Boolean polynomial, regardless of physical wire names.
// Hash collisions evict entries. They can never decide a proof.
#[derive(Default)]
pub(super) struct Memo {
    pub(super) reorder: bool,
    entries: Vec<(Vec<Gate>, bool)>,
    hits: usize,
    misses: usize,
}
impl Memo {
    pub(super) fn report(&self) {
        if self.misses != 0 {
            eprintln!("COFACTOR_CACHE hits={} misses={}", self.hits, self.misses);
        }
    }
    fn prove(&mut self, ops: &[Gate], wide: bool) -> bool {
        if self.entries.is_empty() {
            self.entries.resize_with(4096, Default::default);
        }
        let mut h = ops.len() as u64;
        for &[z, a, b] in ops {
            h = (h ^ ((z << 20 | a << 10 | b) as u64)).wrapping_mul(0x9e3779b97f4a7c15);
        }
        let slot = &mut self.entries[(h >> 52) as usize];
        if slot.0 == ops {
            self.hits += 1;
            return slot.1;
        }
        self.misses += 1;
        let mut v = [0; CAP];
        v[1] = 1;
        let result = lazy(
            ops,
            2,
            &mut v,
            &mut if wide { 4096 } else { 512 },
            0,
            &mut [0; 128],
        );
        slot.0.clear();
        slot.0.extend_from_slice(ops);
        slot.1 = result;
        result
    }
}
fn cached(memo: &mut Memo, names: &Names, x: u32, y: u32, residual: &[u32], wide: bool) -> bool {
    // The DFS can run out of space on either control. Spend a
    // separate intermediate budget on the opposite traversal order.
    let (x, y, limit, depth) = if memo.reorder {
        (y, x, 208, 36)
    } else if wide {
        (x, y, CAP, 56)
    } else {
        (x, y, 128, 24)
    };
    let mut cut = Cut::new(limit);
    let mut room = 3 + 2 * residual.len();
    let a = cut.visit(names, x, room - 1, depth);
    let b = cut.visit(names, y, room - 2, depth);
    let mut z = 0;
    for &r in residual {
        room -= 2;
        let j = cut.visit(names, r, room - 1, depth);
        if j != 0 {
            cut.ops[cut.n] = [z, 1, j];
            z = cut.n;
            cut.n += 1;
        }
    }
    if a == 0 || b == 0 {
        cut.ops[cut.n] = [z, 1, 0];
    } else {
        cut.ops[cut.n] = [z, a, b];
    }
    cut.n += 1;
    // Assign one independent coordinate per leaf. A falsifying
    // assignment is enough to discard a proposed identity. Passing the
    // filter still requires the full two-branch proof below.
    let mut leaf = 0;
    let mut sample = [0u64; CAP];
    sample[1] = !0;
    let mut rnd = 0x497f9bd12ab30497u64;
    for j in 2..cut.n {
        let [z, a, b] = cut.ops[j];
        if a == 0 {
            leaf += 1;
            if leaf >= 128 {
                return false;
            }
            cut.ops[j][0] = leaf;
            rnd ^= rnd << 13;
            rnd ^= rnd >> 7;
            rnd ^= rnd << 17;
            sample[j] = rnd;
        } else {
            sample[j] = sample[z] ^ (sample[a] & sample[b]);
        }
    }
    if sample[cut.n - 1] != 0 {
        return false;
    }
    memo.prove(&cut.ops[..cut.n], wide)
}

pub(super) fn solve(
    memo: &mut Memo,
    w: &[Value],
    names: &Names,
    index: &Index,
    a: usize,
    b: usize,
    t: usize,
    recent: &[usize],
    stats: &mut Stats,
    wide: bool,
    mut bdd: Option<&mut diagram::Diagram>,
) -> Option<Vec<Op>> {
    let (x, y) = (w[a], w[b]);
    let p = x.sig & y.sig;
    let mut ask = |sig: u128, list: &[usize], mode: usize| {
        if sig != 0 && sig != !0 {
            return None;
        }
        let mut ids = [0u32; 5];
        for (k, &j) in list.iter().enumerate() {
            ids[k] = w[j].id;
        }
        ids[list.len()] = (sig != 0) as u32;
        stats.queries[mode] += 1;
        let rest = &ids[..=list.len()];
        let valid = if let Some(s) = bdd.as_deref_mut() {
            s.check(names, x.id, y.id, rest)
        } else {
            cached(memo, names, x.id, y.id, rest, wide)
        };
        if !valid {
            return None;
        }
        stats.hits[mode] += 1;
        let mut g: Vec<_> = list.iter().map(|&q| cx(q, t)).collect();
        if sig != 0 {
            g.push(flip(t));
        }
        Some(g)
    };
    for (mask, (ax, by)) in [(false, false), (true, false), (false, true), (true, true)]
        .into_iter()
        .enumerate()
    {
        let d = p ^ if ax { x.sig } else { 0 } ^ if by { y.sig } else { 0 };
        let mut qs = [0; 4];
        let mut n = 0;
        if ax {
            qs[n] = a;
            n += 1
        }
        if by {
            qs[n] = b;
            n += 1
        }
        if d == 0 || d == !0 {
            if let Some(g) = ask(d, &qs[..n], 0) {
                return Some(g);
            }
            continue;
        }
        let j = index.live[slot(d)];
        if j < w.len() && j != t && j != a && j != b {
            qs[n] = j;
            if let Some(g) = ask(d ^ w[j].sig, &qs[..=n], 1) {
                return Some(g);
            }
        }
        // Also try a sum of two non-control holders. A holder's
        // indexed location is only a proposal. Verify the current IDs.
        if mask != 0 && (x.sig == 0 || y.sig == 0 || !x.sig == 0 || !y.sig == 0) {
            continue;
        }
        for &u in recent {
            if u >= w.len() || u == a || u == b || u == t || w[u].sig == 0 || w[u].sig == !0 {
                continue;
            }
            let v = d ^ w[u].sig;
            let j = index.live[slot(v)];
            if j < w.len()
                && j != u
                && j != t
                && j != a
                && j != b
                && v != 0
                && v != !0
                && v != w[u].sig
                && v != !w[u].sig
            {
                qs[n] = u;
                qs[n + 1] = j;
                if let Some(g) = ask(v ^ w[j].sig, &qs[..n + 2], 2) {
                    return Some(g);
                }
            }
        }
    }
    None
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn cache_compares_complete_cuts() {
        let mut m = Memo::default();
        let mut v = vec![[0; 3], [0; 3], [1, 0, 0], [2, 1, 2]];
        assert!(m.prove(&v, true));
        assert!(m.prove(&v, true));
        assert_eq!(m.hits, 1);
        v[3] = [0, 1, 2];
        assert!(!m.prove(&v, true));
        assert_eq!(m.misses, 2);
    }
    #[test]
    fn identical_pivot_order_and_fuel() {
        let mut r = 789067u64;
        let mut pick = |n: usize| {
            r ^= r << 13;
            r ^= r >> 7;
            r ^= r << 17;
            r as usize % n
        };
        let mut branches = 0;
        for trial in 0..2048 {
            let mut ops = vec![[0; 3]; 2];
            let leaves = 3 + pick(10);
            for i in 1..=leaves {
                ops.push([i, 0, 0]);
            }
            for _ in 0..(5 + pick(35)) {
                let n = ops.len();
                ops.push([pick(n), 1 + pick(n - 1), 1 + pick(n - 1)]);
            }
            if trial % 2 == 0 {
                ops.push([ops.len() - 1, 1, ops.len() - 1]);
            }
            let mut v = [0; CAP];
            v[1] = 1;
            let mut w = v;
            let mut a = pick(64);
            let mut b = a;
            let old = eager(&ops, 2, &mut v, &mut a);
            let new = lazy(&ops, 2, &mut w, &mut b, 0, &mut [0; 128]);
            assert_eq!((old, a), (new, b), "trial {trial}");
            branches += usize::from(old);
        }
        assert!(branches > 0);
    }
    #[test]
    fn branches() {
        let mut names = Names::new();
        let mut vals = vec![ZERO, ONE];
        let mut truth = vec![0, !0u64];
        for i in 0..6 {
            vals.push(names.fresh());
            truth.push((0..64).fold(0, |r, k| r | (((k >> i) & 1) << k)));
        }
        let mut r = 4711u64;
        let mut pick = |n: usize| {
            r ^= r << 13;
            r ^= r >> 7;
            r ^= r << 17;
            r as usize % n
        };
        let mut accepted = 0;
        for _ in 0..210 {
            let z = vals[pick(vals.len())];
            let x = vals[pick(vals.len())];
            let y = vals[pick(vals.len())];
            let w = names.toggle(z, x, y);
            let expect = truth[z.id as usize] ^ (truth[x.id as usize] & truth[y.id as usize]);
            if w.id as usize == truth.len() {
                truth.push(expect)
            }
            vals.push(w);
            for _ in 0..20 {
                let a = vals[pick(vals.len())].id;
                let b = vals[pick(vals.len())].id;
                let u = vals[pick(vals.len())].id;
                let v = vals[pick(vals.len())].id;
                if check(&names, a, b, &[u, v]) || check_with(&names, a, b, &[u, v], true) {
                    assert_eq!(
                        truth[a as usize] & truth[b as usize],
                        truth[u as usize] ^ truth[v as usize]
                    );
                    accepted += 1;
                }
            }
        }
        assert!(accepted > 0);
        // A long chain of simple cancellations beyond the shallow cut.
        let mut v = vals[2];
        for _ in 0..30 {
            v = names.toggle(v, vals[3], vals[4]);
        }
        assert!(check_with(&names, v.id, 1, &[vals[2].id], true));
        assert!(!check_with(&names, v.id, 1, &[vals[3].id], true));
        let p = names.toggle(ZERO, vals[2], vals[3]);
        let q = names.toggle(ZERO, vals[2], vals[4]);
        let bc = names.toggle(vals[3], ONE, vals[4]);
        assert!(check(&names, vals[2].id, bc.id, &[p.id, q.id]));
        assert!(!check(&names, vals[2].id, bc.id, &[p.id]));
    }
}
