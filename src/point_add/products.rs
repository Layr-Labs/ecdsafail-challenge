//! Immutable affine forms and exact product witnesses. Each identifier names
//! a whole Boolean function. Forgetting a definition or failing to intern it
//! only loses a possible rewrite. No hash equality is a proof.
use super::*;
use crate::circuit::{analyze_ops, BitId};
use std::collections::HashMap;
const LIMIT: usize = 24;
const SLOTS: usize = 1 << 18;
// 0 is the constant-one monomial. 1..=nb are immutable classical inputs.
// The empty sum denotes zero.
type Row = Vec<u32>;
fn xor(a: &[u32], b: &[u32]) -> Row {
    let mut r = Vec::with_capacity(a.len() + b.len());
    let (mut x, mut y) = (0, 0);
    while x < a.len() && y < b.len() {
        let (s, t) = (a[x], b[y]);
        if s != t {
            r.push(s.min(t));
        }
        x += usize::from(s <= t);
        y += usize::from(t <= s);
    }
    r.extend_from_slice(&a[x..]);
    r.extend_from_slice(&b[y..]);
    r
}
// Test the symmetric difference without materializing it. Sorted unique
// rows allow immediate rejection on parity, length or a mismatched prefix.
fn xor_equal(a: &[u32], b: &[u32], c: &[u32]) -> bool {
    if (a.len() ^ b.len() ^ c.len()) & 1 != 0
        || a.len().abs_diff(b.len()) > c.len()
        || a.len() + b.len() < c.len()
    {
        return false;
    }
    let (mut i, mut j, mut k) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        let (x, y) = (a[i], b[j]);
        if x != y {
            if c.get(k) != Some(&x.min(y)) {
                return false;
            }
            k += 1;
        }
        i += usize::from(x <= y);
        j += usize::from(y <= x);
    }
    (if i < a.len() { &a[i..] } else { &b[j..] }) == &c[k..]
}

fn pos(x: &[u32]) -> &[u32] {
    x.strip_prefix(&[0]).unwrap_or(x)
}
struct Def {
    left: Row,
    right: Row,
    id: u32,
}
struct Model {
    planes: bool,
    next: u32,
    nb: u32,
    cache: Vec<Def>,
    definitions: Vec<(u32, usize)>,
}
impl Model {
    fn new(nb: u32) -> Self {
        Self {
            next: nb,
            planes: false,
            nb,
            cache: (0..SLOTS)
                .map(|_| Def {
                    left: vec![],
                    right: vec![],
                    id: 0,
                })
                .collect(),
            definitions: vec![(0, 0); SLOTS],
        }
    }
    fn fresh(&mut self) -> u32 {
        self.next = self.next.checked_add(1).unwrap();
        self.next
    }
    fn limit(&mut self, row: Row, limit: usize) -> Row {
        if row.len() <= limit {
            row
        } else {
            vec![self.fresh()]
        }
    }
    // Give an oversized operand an immutable alias 1 * operand. Store
    // the two operands separately, so an inverse toggle can expose the
    // old row again. Def eviction turns an alias into an opaque value.
    fn pack(&mut self, old: &[u32], mut row: Row, limit: usize) -> Row {
        if row.len() > limit {
            let delta = xor(old, &row);
            let (left, right) = if old.len() >= delta.len() {
                (old, delta.as_slice())
            } else {
                (delta.as_slice(), old)
            };
            let a = self.atom(&[0], left);
            row = if right.len() >= limit {
                let b = self.atom(&[0], right);
                xor(&[a], &[b])
            } else {
                xor(&[a], right)
            };
        }
        for _ in 0..4 {
            if row.len() > 4 {
                break;
            }
            let mut next = None;
            for &id in &row {
                if let Some(d) = self.def(id) {
                    if d.left == [0] {
                        let expanded = xor(&xor(&row, &[id]), &d.right);
                        if expanded.len() <= limit {
                            next = Some(expanded);
                            break;
                        }
                    }
                }
            }
            let Some(expanded) = next else { break };
            row = expanded;
        }
        row
    }
    fn atom(&mut self, a: &[u32], b: &[u32]) -> u32 {
        let mut h = 7u64;
        for &x in a.iter().chain(b) {
            h = (h ^ x as u64).wrapping_mul(0x9e3779b97f4a7c15);
        }
        let slot = (h >> 46) as usize;
        let d = &self.cache[slot];
        if d.id != 0 && d.left == a && d.right == b {
            return d.id;
        }
        let id = self.fresh();
        let d = &mut self.cache[slot];
        d.left.clear();
        d.left.extend_from_slice(a);
        d.right.clear();
        d.right.extend_from_slice(b);
        d.id = id;
        self.definitions[id as usize % SLOTS] = (id, slot);
        id
    }
    fn def(&self, id: u32) -> Option<&Def> {
        let (tag, slot) = self.definitions[id as usize % SLOTS];
        let d = &self.cache[slot];
        (tag == id && id != 0 && d.id == id).then_some(d)
    }
    // If this product is one, both factors are one. A singleton
    // factor therefore gives another implication at the next level.
    // Missing definitions or running out of fuel only lose witnesses.
    fn forced(&self, id: u32, h: &[u32], fuel: &mut usize) -> Option<bool> {
        if h == [id] {
            return Some(true);
        }
        *fuel = fuel.checked_sub(1)?;
        let d = self.def(id)?;
        if d.left == h || d.right == h {
            return Some(true);
        }
        if xor_equal(&d.left, &d.right, h) {
            return Some(false);
        }
        for r in [&d.left, &d.right] {
            if let [child] = r.as_slice() {
                if let Some(v) = self.forced(*child, h, fuel) {
                    return Some(v);
                }
            }
        }
        None
    }
    // Simplify h*r, with h a known factor. A prior term d=h*s is
    // unchanged by h. In contrast h annihilates d=s*(s+h).
    fn split(&self, h: &[u32], r: &[u32]) -> Option<(Row, Row)> {
        // Every identifier in either defining row is strictly older
        // than the product. Their XOR cannot contain a newer identifier
        // either. The forced path also accepts the product itself.
        let forced = self.planes && r.len() <= 12 && h.len() <= 12;
        let first = if forced {
            0
        } else {
            let bound = *h.last()?;
            if *r.last()? <= bound {
                return None;
            }
            r.partition_point(|&id| id <= bound)
        };
        let mut keep = Vec::new();
        let mut rest = Vec::new();
        let mut start = 0;
        for (i, &id) in r.iter().enumerate().skip(first) {
            let hit = if forced {
                self.forced(id, h, &mut 8)
            } else {
                self.def(id).and_then(|d| {
                    if d.left == h || d.right == h {
                        Some(true)
                    } else if xor_equal(&d.left, &d.right, h) {
                        Some(false)
                    } else {
                        None
                    }
                })
            };
            if let Some(bit) = hit {
                if bit {
                    keep.push(id)
                }
                rest.extend_from_slice(&r[start..i]);
                start = i + 1;
            }
        }
        if start == 0 {
            return None;
        }
        rest.extend_from_slice(&r[start..]);
        Some((keep, rest))
    }
    fn product(&mut self, a: &[u32], b: &[u32], depth: u8) -> Row {
        if a.is_empty() || b.is_empty() {
            return vec![];
        }
        if a == b {
            return a.to_vec();
        }
        let (x, y) = (pos(a), pos(b));
        let mut linear = if x != a { b.to_vec() } else { vec![] };
        if y != b {
            linear = xor(&linear, x);
        }
        if x.is_empty() || y.is_empty() {
            return linear;
        }
        if x == y {
            return xor(&linear, x);
        }
        let sum = xor(x, y);
        // The three nonzero linear forms span the same plane. Choose a
        // canonical pair and move the Boolean squares to the affine part.
        let mut pair = [x, y, &sum];
        pair.sort_unstable_by_key(|s| (s.len(), *s));
        let [h, k, third] = pair;
        if h == sum || k == sum {
            linear = xor(&linear, if h == sum { k } else { h });
        }
        if depth > 0 {
            for (s, t) in [(h, k), (k, h)] {
                if let Some((keep, rest)) = self.split(s, t) {
                    let p = self.product(s, &rest, depth - 1);
                    return xor(&linear, &xor(&keep, &p));
                }
            }
            // third=h+k, so h*k=third*s+s for either choice of s.
            if self.planes && third.len() <= 12 {
                for s in [h, k] {
                    if let Some((keep, rest)) = self.split(third, s) {
                        let p = self.product(third, &rest, depth - 1);
                        return xor(&xor(&linear, s), &xor(&keep, &p));
                    }
                }
            }
        }
        let id = self.atom(h, k);
        xor(&linear, &[id])
    }
}

// For a classical parity c, the product c*q is a sum of conditioned
// CNOTs. The same applies if c=a+b, since a*b = a + a*c.
fn controlled(row: &[u32], q: QubitId, t: QubitId) -> Vec<Op> {
    row.iter()
        .map(|&id| Op {
            kind: K::CX,
            q_control1: q,
            q_target: t,
            c_condition: if id == 0 {
                NO_BIT
            } else {
                BitId(id as u64 - 1)
            },
            ..Op::empty()
        })
        .collect()
}
#[path = "span.rs"]
mod span;
pub(super) fn apply(ops: &mut Vec<Op>) -> usize {
    scan::<false, false>(ops, LIMIT, false)
}
pub(super) fn span(ops: &mut Vec<Op>) -> usize {
    scan::<true, false>(ops, 64, false)
}
// A shorter row can expose a common factor by giving an opaque name
// to a large XOR. A larger row keeps more cancellations visible. Every
// run rebuilds the model from the exact output of the preceding one.
pub(super) fn rescan(ops: &mut Vec<Op>, mut check: impl FnMut(&[Op], usize)) {
    for limit in [8, 128, 256] {
        let n = scan::<true, false>(ops, limit, false);
        check(ops, n);
    }
}
// Rebuild over two intermediate caps after the split folds. A new
// opaque name at one cap can expose a short parity missed at another.
pub(super) fn intermediate(ops: &mut Vec<Op>, mut check: impl FnMut(&[Op], usize)) {
    for cap in [16, 96] {
        let n = scan::<true, false>(ops, cap, false);
        check(ops, n);
    }
}
pub(super) fn planes(ops: &mut Vec<Op>) -> usize {
    scan::<true, false>(ops, 32, true)
}
pub(super) fn aliases(ops: &mut Vec<Op>) -> usize {
    scan::<true, true>(ops, 48, true)
}
fn scan<const EXPANDED: bool, const PACK: bool>(
    ops: &mut Vec<Op>,
    limit: usize,
    planes: bool,
) -> usize {
    let start = std::time::Instant::now();
    let (n, nb, _, _) = analyze_ops(ops.iter());
    if n == 0 || nb > u32::MAX as u64 / 2 || ops.iter().any(|o| o.kind == K::PushCondition) {
        return 0;
    }
    let mut m = Model::new(nb as u32);
    m.planes = planes;
    let mut wires: Vec<_> = (0..n).map(|_| vec![m.fresh()]).collect();
    let mut immutable = vec![true; nb as usize];
    for o in ops.iter() {
        if o.c_target != NO_BIT && o.kind != K::AppendToRegister {
            immutable[o.c_target.0 as usize] = false;
        }
    }

    let mut span = span::Span::new(EXPANDED);
    let mut sizes = [0usize; 4];
    if EXPANDED {
        for (q, r) in wires.iter().enumerate() {
            span.note(q, r);
        }
    }
    let mut holders = HashMap::<Row, usize>::new();
    let mut changes = vec![];
    let mut counts = [0; 5];
    let mut protected = false;
    for (i, o) in ops.iter().enumerate() {
        let t = o.q_target.0 as usize;
        let a = o.q_control1.0 as usize;
        let b = o.q_control2.0 as usize;
        let plain = o.c_condition == NO_BIT;
        let anchor = !protected && [t, a, b].contains(&(n as usize - 1));
        protected |= anchor;
        let val = match o.kind {
            K::Swap => {
                if plain {
                    wires.swap(a, t);
                } else {
                    wires[a] = vec![m.fresh()];
                    wires[t] = vec![m.fresh()];
                }
                for j in [a, t] {
                    if EXPANDED {
                        span.note(j, &wires[j]);
                    }
                    if !wires[j].is_empty() {
                        holders.insert(wires[j].clone(), j);
                    }
                }
                continue;
            }
            K::X if plain => xor(&wires[t], &[0]),
            K::X if immutable[o.c_condition.0 as usize] => {
                xor(&wires[t], &[o.c_condition.0 as u32 + 1])
            }
            K::CX if plain => xor(&wires[t], &wires[a]),
            K::R | K::Hmr if plain => vec![],
            K::CCX if plain => {
                let (u, v) = (&wires[a], &wires[b]);
                let p = m.product(u, v, if EXPANDED { 8 } else { 3 });
                let classical = |x: &[u32]| x.last().is_none_or(|&id| id <= m.nb);
                let diff = xor(u, v);
                let mut choice = None;
                if p.is_empty() {
                    choice = Some((0, vec![]));
                } else if p == *u || p == *v {
                    choice = Some((
                        1,
                        controlled(
                            &[0],
                            if p == *u { o.q_control1 } else { o.q_control2 },
                            o.q_target,
                        ),
                    ));
                } else if classical(u) {
                    choice = Some((2, controlled(u, o.q_control2, o.q_target)));
                } else if classical(v) {
                    choice = Some((2, controlled(v, o.q_control1, o.q_target)));
                } else if classical(&diff) {
                    choice = Some((3, controlled(&xor(&diff, &[0]), o.q_control1, o.q_target)));
                } else if let Some(&j) = holders.get(&p) {
                    if j != t && wires[j] == p {
                        choice = Some((4, controlled(&[0], QubitId(j as u64), o.q_target)));
                    }
                }
                if EXPANDED && !anchor && choice.is_none() {
                    if let Some(gates) = span.solve(&p, t, &wires, m.nb) {
                        sizes[gates.len().min(3)] += 1;
                        choice = Some((4, gates));
                    }
                }
                if let Some((k, gates)) = choice.filter(|_| !anchor) {
                    counts[k] += 1;
                    changes.push(Replace(i, gates));
                }
                xor(&wires[t], &p)
            }
            K::X | K::CX | K::CCX | K::R | K::Hmr => vec![m.fresh()],
            _ => continue,
        };
        let recycled = holders.remove_entry(&wires[t]);
        wires[t] = if PACK {
            m.pack(&wires[t], val, limit)
        } else {
            m.limit(val, limit)
        };
        if EXPANDED {
            span.note(t, &wires[t]);
        }
        if !wires[t].is_empty() {
            let mut key = recycled.map_or_else(Vec::new, |(r, _)| r);
            key.clear();
            key.extend_from_slice(&wires[t]);
            holders.insert(key, t);
        }
    }
    if EXPANDED {
        eprintln!("SPAN cap={limit} extra by length 0/1/2/3+={sizes:?}");
    }
    let saved = changes.len();
    splice(ops, changes);
    eprintln!(
        "PRODUCTS zero/linear/classical/diff/held={counts:?} saved={saved} wall={:.2}s",
        start.elapsed().as_secs_f64()
    );
    saved
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sorted_symmetric_difference() {
        let rows: Vec<Row> = (0..32)
            .map(|i| (0..5).filter(|j| i & (1 << j) != 0).collect())
            .collect();
        for a in &rows {
            for b in &rows {
                let expect = xor(a, b);
                for c in &rows {
                    assert_eq!(xor_equal(a, b, c), *c == expect);
                }
            }
        }
    }
    #[test]
    fn topological_filter_matches_unpruned_split() {
        let mut m = Model::new(2);
        let mut list: Vec<Row> = vec![vec![1], vec![2], vec![1, 2]];
        for k in 0..30 {
            let id = m.atom(&list[k], &list[(k + 1) % list.len()]);
            list.push(vec![id]);
        }
        let r: Row = (1..=m.next).collect();
        for h in &list {
            for stop in 1..=r.len() {
                let mut keep = vec![];
                let mut rest = vec![];
                for &id in &r[..stop] {
                    if let Some(d) = m.def(id) {
                        if d.left == *h || d.right == *h {
                            keep.push(id);
                            continue;
                        }
                        if xor(&d.left, &d.right) == *h {
                            continue;
                        }
                    }
                    rest.push(id);
                }
                assert_eq!(
                    m.split(h, &r[..stop]),
                    (rest.len() != stop).then_some((keep, rest))
                );
            }
        }
    }
    #[test]
    fn exact_products() {
        exercise(false)
    }
    #[test]
    fn packed_undo() {
        let mut m = Model::new(0);
        m.planes = true;
        let r: Row = (0..6).map(|_| m.fresh()).collect();
        let old = &r[..4];
        let delta = &r[4..];
        let packed = m.pack(old, xor(old, delta), 4);
        assert_eq!(packed.len(), 3);
        assert_eq!(m.pack(&packed, xor(&packed, delta), 4), old);
        let alias = *packed.last().unwrap();
        let p = m.product(&[alias], old, 8);
        let eval = |row: &[u32], x: u32| {
            row.iter().fold(0, |v, &id| {
                v ^ if id == 0 {
                    1
                } else if id == alias {
                    (x & 15).count_ones() & 1
                } else {
                    (x >> (id - 1)) & 1
                }
            })
        };
        for x in 0..64 {
            assert_eq!(eval(&packed, x), eval(&r, x));
            assert_eq!(eval(&p, x), eval(old, x));
        }
        let (_, slot) = m.definitions[alias as usize % SLOTS];
        m.cache[slot].id = 0;
        assert_eq!(m.pack(&packed, xor(&packed, delta), 4), vec![alias]);
    }
    #[test]
    fn product_planes() {
        exercise(true);
        let mut m = Model::new(0);
        m.planes = true;
        let a = m.fresh();
        let b = m.fresh();
        let c = m.fresh();
        let p = m.atom(&[a], &[b]);
        let r = m.atom(&[p], &[c]);
        assert_eq!(m.forced(r, &[a], &mut 8), Some(true));
        assert_eq!(m.forced(r, &[a, b], &mut 8), Some(false));
        assert_eq!(m.product(&[r], &[a], 8), vec![r]);
        assert_eq!(m.product(&[r], &[a, b], 8), Vec::<u32>::new());
        assert_eq!(m.forced(r, &[a], &mut 1), None);
    }
    fn exercise(planes: bool) {
        let mut m = Model::new(0);
        m.planes = planes;
        let mut truth = vec![
            !0u64,
            0xaaaaaaaaaaaaaaaa,
            0xcccccccccccccccc,
            0xf0f0f0f0f0f0f0f0,
            0xff00ff00ff00ff00,
            0xffff0000ffff0000,
            0xffffffff00000000,
        ];
        for _ in 0..6 {
            m.fresh();
        }
        let eval = |x: &[u32], truth: &[u64]| x.iter().fold(0, |v, &i| v ^ truth[i as usize]);
        let mut rows: Vec<_> = (0..128u32)
            .map(|v| (0..7).filter(|i| v >> i & 1 != 0).collect::<Row>())
            .collect();
        let mut count = 0;
        for i in 0..128 {
            for j in 0..128 {
                let (a, b) = (&rows[i], &rows[j]);
                let p = m.product(a, b, 3);
                while truth.len() <= m.next as usize {
                    let d = m.def(truth.len() as u32).unwrap();
                    truth.push(eval(&d.left, &truth) & eval(&d.right, &truth));
                }
                assert_eq!(eval(&p, &truth), eval(a, &truth) & eval(b, &truth));
                let dependent = xor(&p, b);
                for r in [&p, &dependent] {
                    let ab = m.product(a, r, 3);
                    while truth.len() <= m.next as usize {
                        let d = m.def(truth.len() as u32).unwrap();
                        truth.push(eval(&d.left, &truth) & eval(&d.right, &truth));
                    }
                    assert_eq!(eval(&ab, &truth), eval(a, &truth) & eval(r, &truth));
                    count += 1;
                }
            }
        }
        rows.clear();
        eprintln!("product derivatives checked={count}");
    }
    #[test]
    fn emitted_products() {
        let cc = |a, b, t| Op {
            kind: K::CCX,
            q_control1: QubitId(a),
            q_control2: QubitId(b),
            q_target: QubitId(t),
            ..Op::empty()
        };
        let hmr = |t| Op {
            kind: K::Hmr,
            q_target: QubitId(t),
            c_target: BitId(0),
            ..Op::empty()
        };
        let x = Op {
            kind: K::X,
            q_target: QubitId(3),
            c_condition: BitId(1),
            ..Op::empty()
        };
        let base = vec![
            hmr(5),
            hmr(3),
            cc(0, 1, 4),
            x,
            cc(3, 1, 4),
            hmr(2),
            cc(0, 1, 2),
            cc(2, 0, 4),
            cc(1, 0, 4),
            cc(2, 3, 4),
            hmr(3),
            cc(3, 1, 4),
        ];
        let mut out = base.clone();
        assert_eq!(apply(&mut out), 5);
        super::super::tests::check(&base, &out);
    }
}
