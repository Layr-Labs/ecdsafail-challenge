//! Prove a product equals a live parity or an earlier toggle by reducing
//! its difference to zero in the Boolean ring of immutable SSA values.
//! Bit-parallel examples only choose queries. They never authorize edits.
use super::*;
use crate::circuit::analyze_ops;

const SIZE: usize = 1 << 17;
const SPAN: usize = 65536;
#[derive(Clone, Copy, Default)]
struct Value {
    id: u32,
    sig: u128,
}
const ZERO: Value = Value { id: 0, sig: 0 };
const ONE: Value = Value { id: 1, sig: !0 };
// A non-leaf variable has the definition z XOR x*y.
#[derive(Clone, Copy, Default)]
struct Def {
    z: u32,
    x: u32,
    y: u32,
}
struct Names {
    next: u32,
    defs: Vec<Def>,
    salt: u64,
}
impl Names {
    fn new() -> Self {
        Self {
            next: 1,
            defs: vec![Def::default(); SIZE],
            salt: 0x4a991387917d9b5d,
        }
    }
    fn word(&mut self) -> u64 {
        self.salt ^= self.salt << 13;
        self.salt ^= self.salt >> 7;
        self.salt ^= self.salt << 17;
        self.salt
    }
    fn push(&mut self, d: Def, sig: u128) -> Value {
        self.next = self.next.checked_add(1).expect("SSA overflow");
        self.defs[self.next as usize % SIZE] = d;
        Value { id: self.next, sig }
    }
    fn fresh(&mut self) -> Value {
        let sig = ((self.word() as u128) << 64) | self.word() as u128;
        self.push(Def::default(), sig)
    }
    fn toggle(&mut self, z: Value, x: Value, y: Value) -> Value {
        if x.id == 0 || y.id == 0 {
            return z;
        }
        let (x, y) = if y.id == 1 || x.id == y.id {
            (ONE, x)
        } else {
            (x, y)
        };
        if x.id == 1 {
            if z.id == y.id {
                return ZERO;
            }
            if z.id == 0 {
                return y;
            }
            if self.next - z.id < SIZE as u32 {
                let r = self.defs[z.id as usize % SIZE];
                if r.x == 1 && (r.y == y.id || r.z == y.id) {
                    return Value {
                        id: r.z ^ r.y ^ y.id,
                        sig: z.sig ^ y.sig,
                    };
                }
            }
        }
        self.push(
            Def {
                z: z.id,
                x: x.id,
                y: y.id,
            },
            z.sig ^ (x.sig & y.sig),
        )
    }
}

// Descending square-free monomials, padded with ones. Demand exact
// cancellation. Stop conservatively before exceeding any resource cap.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Term([u32; 8]);
impl Term {
    fn mul(mut self, id: u32) -> Option<Self> {
        for i in 0..8 {
            if self.0[i] == id {
                return Some(self);
            }
            if self.0[i] < id {
                if self.0[7] != 1 {
                    return None;
                }
                self.0.copy_within(i..7, i + 1);
                self.0[i] = id;
                return Some(self);
            }
        }
        if id == 1 {
            Some(self)
        } else {
            None
        }
    }
}
fn add(s: &mut Vec<Term>, t: Term, x: u32, y: u32) -> Option<()> {
    if x == 0 || y == 0 {
        return Some(());
    }
    let v = t.mul(x)?.mul(y)?;
    if let Some(k) = s.iter().position(|&a| a == v) {
        s.swap_remove(k);
    } else {
        s.push(v);
    }
    Some(())
}
fn prove(names: &Names, terms: &[(u32, u32)]) -> Option<usize> {
    let mut s = Vec::with_capacity(12);
    for &(x, y) in terms {
        add(&mut s, Term([1; 8]), x, y)?;
    }
    reduce(names, s)
}
fn reduce(names: &Names, mut s: Vec<Term>) -> Option<usize> {
    let mut fuel = 2048usize;
    for depth in 0..256 {
        if s.is_empty() {
            return Some(depth);
        }
        if s.len() > 48 {
            return None;
        }
        let id = s.iter().map(|t| t.0[0]).max()?;
        if id <= 1 || names.next - id >= SIZE as u32 {
            return None;
        }
        let d = names.defs[id as usize % SIZE];
        if d.x == 0 {
            return None;
        }
        let mut k = 0;
        while k < s.len() {
            if s[k].0[0] != id {
                k += 1;
                continue;
            }
            fuel = fuel.checked_sub(s.len())?;
            let mut r = s.swap_remove(k);
            r.0.copy_within(1..8, 0);
            r.0[7] = 1;
            add(&mut s, r, d.z, 1)?;
            add(&mut s, r, d.x, d.y)?;
            // Only terms below id were just inserted. A cancellation
            // can swap another id-leading term into an earlier position.
            k = 0;
        }
    }
    None
}
fn slot(v: u128) -> usize {
    let x = v.min(!v);
    ((x as u64 ^ (x >> 64) as u64).wrapping_mul(0x9e3779b97f4a7c15) >> 47) as usize
}
fn cx(q: usize, t: usize) -> Op {
    Op {
        kind: K::CX,
        q_control1: QubitId(q as u64),
        q_target: QubitId(t as u64),
        ..Op::empty()
    }
}
fn flip(t: usize) -> Op {
    Op {
        kind: K::X,
        q_target: QubitId(t as u64),
        ..Op::empty()
    }
}

#[derive(Clone, Copy, Default)]
struct Source {
    pos: usize,
    q: usize,
    u: Value,
    v: Value,
}
struct Index {
    live: Vec<usize>,
    old: Vec<Source>,
    prod: Vec<Source>,
    reads: Vec<(Value, Value)>,
}
impl Index {
    fn new() -> Self {
        Self {
            live: vec![usize::MAX; SIZE],
            old: vec![Source::default(); SIZE],
            prod: vec![Source::default(); SIZE],
            reads: vec![(ZERO, ZERO); SPAN],
        }
    }
    fn write(&mut self, i: usize, q: usize, before: Value, after: Value) {
        if before.id > 1 {
            self.old[slot(before.sig)] = Source {
                pos: i,
                q,
                u: before,
                v: ONE,
            };
        }
        if after.id > 1 {
            self.live[slot(after.sig)] = q;
        }
    }
}
// Move a bit-vector multiple of a fixed earlier product back to its source.
// No defining control is needed in the gap. The product is a parameter.
// A nonlinear read contributes p*(da*b + db*a + da*db). Reduce
// this cubic difference exactly to either zero or p on the input trace.
fn derivative(
    names: &Names,
    src: Source,
    (a, b): (Value, Value),
    da: bool,
    db: bool,
) -> Option<bool> {
    let p = src.u.sig & src.v.sig;
    let d = (if da { b.sig } else { 0 })
        ^ (if db { a.sig } else { 0 })
        ^ (if da && db { !0 } else { 0 });
    if p == 0 || (p & d != 0 && p & d != p) {
        return None;
    }
    let bit = p & d != 0;
    let mut terms = Vec::with_capacity(8);
    for (on, f) in [(da, b), (db, a), ((da && db) ^ bit, ONE)] {
        if on && f.id != 0 {
            add(&mut terms, Term([1; 8]).mul(f.id)?, src.u.id, src.v.id)?;
        }
    }
    reduce(names, terms)?;
    Some(bit)
}
fn transport<const FORWARD: bool>(
    gap: &[Op],
    t: usize,
    mask: &mut [bool],
    src: Source,
    end: usize,
    names: &Names,
    index: &Index,
) -> Option<(Vec<usize>, usize)> {
    let mut crossed = 0;
    mask.fill(false);
    mask[t] = true;
    for step in 0..gap.len() {
        let k = if FORWARD { step } else { gap.len() - 1 - step };
        let o = &gap[k];
        let a = o.q_control1.0 as usize;
        let b = o.q_control2.0 as usize;
        let j = o.q_target.0 as usize;
        match o.kind {
            K::CX if mask[a] => {
                if o.c_condition != NO_BIT {
                    return None;
                }
                mask[j] ^= true;
            }
            K::Swap if mask[j] != mask[a] => {
                if o.c_condition != NO_BIT {
                    return None;
                }
                mask.swap(j, a);
            }
            K::CCX if mask[a] || mask[b] => {
                if o.c_condition != NO_BIT {
                    return None;
                }
                mask[j] ^= derivative(
                    names,
                    src,
                    index.reads[(end - gap.len() + k) % SPAN],
                    mask[a],
                    mask[b],
                )?;
                crossed += 1;
            }
            K::CZ if mask[a] || mask[j] => return None,
            K::CCZ if mask[a] || mask[b] || mask[j] => return None,
            K::Z | K::Hmr | K::R if mask[j] => return None,
            _ => {}
        }
    }
    let v: Vec<_> = mask
        .iter()
        .enumerate()
        .filter_map(|(i, &on)| on.then_some(i))
        .collect();
    (v.len() <= 32).then_some((v, crossed))
}
#[derive(Default)]
struct Stats {
    queries: [usize; 4],
    hits: [usize; 4],
    gaps: [usize; 5],
    deep: usize,
    nonlinear: usize,
    cancels: usize,
    hmr: usize,
}
fn find(
    ops: &[Op],
    i: usize,
    limit: usize,
    w: &[Value],
    names: &Names,
    index: &Index,
    mask: &mut [bool],
    stats: &mut Stats,
) -> Option<Vec<Replace>> {
    let gate = ops[i];
    let a = gate.q_control1.0 as usize;
    let b = gate.q_control2.0 as usize;
    let t = gate.q_target.0 as usize;
    let (x, y) = (w[a], w[b]);
    let p = x.sig & y.sig;
    for mode in 0..4 {
        for (ax, by) in [(false, false), (true, false), (false, true), (true, true)] {
            let d = p ^ if ax { x.sig } else { 0 } ^ if by { y.sig } else { 0 };
            let s = slot(d);
            let src = match mode {
                0 => Source {
                    pos: i,
                    q: t,
                    u: ZERO,
                    v: ONE,
                },
                1 => {
                    let q = index.live[s];
                    if q >= w.len() || q == t {
                        continue;
                    }
                    Source {
                        pos: i,
                        q,
                        u: w[q],
                        v: ONE,
                    }
                }
                2 => index.old[s],
                _ => index.prod[s],
            };
            if mode >= 2 && (src.pos < limit || src.pos >= i || i - src.pos > SPAN || src.u.id <= 1)
            {
                continue;
            }
            let err = d ^ (src.u.sig & src.v.sig);
            if err != 0 && err != !0 {
                continue;
            }
            let inv = err != 0;
            stats.queries[mode] += 1;
            let mut earlier = vec![];
            let mut nonlinear = 0;
            if mode >= 2 {
                let at = src.pos;
                let old = ops[at];
                let dir = if mode == 2 {
                    transport::<false>(&ops[at..i], t, mask, src, i, names, index)
                } else {
                    transport::<false>(&ops[at + 1..i], t, mask, src, i, names, index)
                };
                let Some((dir, crossed)) = dir else { continue };
                nonlinear = crossed;
                if mode == 2 {
                    if mask[src.q] {
                        continue;
                    }
                    earlier.extend(dir.iter().map(|&q| cx(src.q, q)));
                    earlier.push(old);
                } else {
                    if mask[old.q_control1.0 as usize] || mask[old.q_control2.0 as usize] {
                        continue;
                    }
                    // Combine the old direction with the displacement.
                    // A dirty pivot can fan out via two identical CX banks.
                    let mut targets = dir;
                    if mask[src.q] {
                        targets.retain(|&q| q != src.q);
                    } else {
                        targets.push(src.q);
                    }
                    if let Some(pivot) = targets.pop() {
                        earlier.extend(targets.iter().map(|&q| cx(pivot, q)));
                        earlier.push(Op {
                            q_target: QubitId(pivot as u64),
                            ..old
                        });
                        earlier.extend(targets.iter().map(|&q| cx(pivot, q)));
                    }
                }
            }
            let Some(depth) = prove(
                names,
                &[
                    (x.id, y.id),
                    (src.u.id, src.v.id),
                    (x.id, ax as u32),
                    (y.id, by as u32),
                    (inv as u32, 1),
                ],
            ) else {
                continue;
            };
            stats.hits[mode] += 1;
            stats.nonlinear += nonlinear;
            stats.cancels += usize::from(mode == 3 && earlier.is_empty());
            stats.deep = stats.deep.max(depth);
            let mut out = vec![];
            let mut g = vec![];
            if mode >= 2 {
                let gap = i - src.pos;
                stats.gaps[[32, 128, 1024, 4096].iter().filter(|&&n| gap > n).count()] += 1;
                stats.hmr += ops[src.pos..i].iter().any(|o| o.kind == K::Hmr) as usize;
                out.push(Replace(src.pos, earlier));
            }
            if mode == 1 {
                g.push(cx(src.q, t));
            }
            if ax {
                g.push(cx(a, t));
            }
            if by {
                g.push(cx(b, t));
            }
            if inv {
                g.push(flip(t));
            }
            out.push(Replace(i, g));
            return Some(out);
        }
    }
    None
}

#[path = "backward.rs"]
mod backward;
pub(super) fn backward(ops: &mut Vec<Op>, width: usize) -> usize {
    scan::<REVERSE>(ops, width)
}

#[path = "difference.rs"]
mod difference;
pub(super) fn difference(ops: &mut Vec<Op>, width: usize) -> usize {
    scan::<PAIR>(ops, width)
}

#[path = "cofactor.rs"]
mod cofactor;

pub(super) fn apply(ops: &mut Vec<Op>, width: usize) -> usize {
    scan::<DIRECT>(ops, width)
}
pub(super) fn affine_cut(ops: &mut Vec<Op>, width: usize) -> usize {
    scan::<SHALLOW>(ops, width)
}
pub(super) fn wide_cut(ops: &mut Vec<Op>, width: usize) -> usize {
    scan::<DEEP>(ops, width)
}
#[path = "future.rs"]
mod future;
pub(super) fn future(ops: &mut Vec<Op>, width: usize) -> usize {
    scan::<LATER>(ops, width)
}
#[path = "diagram.rs"]
mod diagram;
pub(super) fn diagram(ops: &mut Vec<Op>, width: usize) -> usize {
    scan::<BDD>(ops, width)
}
#[path = "guarded.rs"]
mod guarded;
pub(super) fn guarded(ops: &mut Vec<Op>, width: usize) -> usize {
    scan::<GUARDED>(ops, width)
}
const GUARDED: u8 = 7;
const BDD: u8 = 6;
const LATER: u8 = 5;
const DIRECT: u8 = 0;
const SHALLOW: u8 = 1;
const REORDERED: u8 = 8;
pub(super) fn reordered(ops: &mut Vec<Op>, width: usize) -> usize {
    scan::<REORDERED>(ops, width)
}
const DEEP: u8 = 2;
const PAIR: u8 = 3;
const REVERSE: u8 = 4;

fn scan<const MODE: u8>(ops: &mut Vec<Op>, width: usize) -> usize {
    let cut = MODE == REORDERED || MODE == SHALLOW || MODE == DEEP || MODE == BDD;
    let mut memo = cofactor::Memo::default();
    memo.reorder = MODE == REORDERED;
    let mut bdd = (MODE == BDD).then(diagram::Diagram::new);
    let wide = MODE == DEEP;
    let diff = MODE == PAIR;
    let back = MODE == REVERSE;
    let later = MODE == LATER;
    let mut pending = vec![future::Pending::default(); if later { SIZE } else { 0 }];
    let start = std::time::Instant::now();
    if width < 3 || ops.iter().any(|o| o.kind == K::PushCondition) {
        return 0;
    }
    let (_, nb, _, _) = analyze_ops(ops.iter());
    let mut guards = guarded::Basis::new();
    let mut names = Names::new();
    let mut w: Vec<_> = (0..width).map(|_| names.fresh()).collect();
    let mut c: Vec<_> = (0..nb).map(|_| names.fresh()).collect();
    let mut index = Index::new();
    let mut history = difference::History::new(if diff { width } else { 0 });
    if diff {
        for (q, v) in w.iter().enumerate() {
            index.live[slot(v.sig)] = q;
        }
    }
    let mut mask = vec![false; width];
    let mut stats = Stats::default();
    let mut limit = 0;
    let mut edits = vec![];
    let mut anchor = false;
    let mut recent = [usize::MAX; 8];
    let mut cursor = 0;
    for (i, g) in ops.iter().enumerate() {
        if diff {
            history.read(g);
        }
        let t = g.q_target.0 as usize;
        let a = g.q_control1.0 as usize;
        let b = g.q_control2.0 as usize;
        let m = g.c_target.0 as usize;
        if (cut || back || MODE == GUARDED)
            && i % (if MODE == REORDERED {
                12289
            } else if MODE == BDD {
                32768
            } else if back {
                16384
            } else if wide {
                65536
            } else {
                4096
            }) == 0
        {
            for v in w.iter_mut() {
                if v.id > 1 {
                    *v = names.fresh();
                }
            }
        }
        let keep = !anchor && [a, b, t].contains(&(width - 1));
        anchor |= keep;
        let plain = g.c_condition == NO_BIT;
        let cond = if plain {
            ONE
        } else {
            c[g.c_condition.0 as usize]
        };
        let next = match g.kind {
            K::BitStore0 | K::BitStore1 | K::BitInvert => {
                c[m] = if !plain {
                    names.fresh()
                } else if g.kind == K::BitStore0 {
                    ZERO
                } else if g.kind == K::BitStore1 {
                    ONE
                } else {
                    names.toggle(c[m], ONE, ONE)
                };
                continue;
            }
            K::Swap => {
                let (u, v) = (w[t], w[a]);
                let (r, s) = if plain {
                    (v, u)
                } else {
                    (names.fresh(), names.fresh())
                };
                if diff {
                    history.record(i, a, v);
                }
                w[a] = s;
                index.write(i, a, v, s);
                r
            }
            K::X => names.toggle(w[t], ONE, cond),
            K::CX => names.toggle(w[t], w[a], cond),
            K::CCX if plain => {
                if diff {
                    if !keep {
                        history.hit(ops, i, &w, &names, &index, &mut edits);
                    }
                } else if MODE == GUARDED && !keep {
                    if let Some(gates) = guards.solve(&names, &w, &c, a, b, t, &mut stats) {
                        edits.push(Replace(i, gates));
                    }
                } else if back && !keep {
                    if let Some(gates) = backward::solve(&names, &w, a, b, t, &mut stats) {
                        edits.push(Replace(i, gates));
                    }
                } else if cut && !keep {
                    if let Some(gates) = cofactor::solve(
                        &mut memo,
                        &w,
                        &names,
                        &index,
                        a,
                        b,
                        t,
                        &recent,
                        &mut stats,
                        wide,
                        bdd.as_mut(),
                    ) {
                        edits.push(Replace(i, gates));
                    }
                } else if !keep && !later {
                    if let Some(e) = find(ops, i, limit, &w, &names, &index, &mut mask, &mut stats)
                    {
                        edits.extend(e);
                        limit = i + 1;
                    }
                }
                let (u, v) = (w[a], w[b]);
                index.reads[i % SPAN] = (u, v);
                if !keep {
                    index.prod[slot(u.sig & v.sig)] = Source { pos: i, q: t, u, v };
                }
                names.toggle(w[t], u, v)
            }
            K::CCX => names.fresh(),
            K::Hmr | K::R => {
                if m < c.len() {
                    c[m] = names.fresh();
                }
                if plain {
                    ZERO
                } else {
                    names.fresh()
                }
            }
            _ => continue,
        };
        if later {
            if let Some(pair) = future::repair(
                ops, i, limit, &pending, next, &mut mask, &names, &index, &mut stats,
            ) {
                edits.extend(pair);
                limit = i + 1;
            } else if !keep && plain && g.kind == K::CCX {
                future::remember(&mut pending, &mut names, i, t, w[a], w[b]);
            }
        }
        if diff {
            history.record(i, t, w[t]);
        }
        if MODE == GUARDED {
            guards.note(g);
        }
        index.write(i, t, w[t], next);
        if cut {
            recent[cursor % 8] = t;
            cursor += 1;
        }
        w[t] = next;
    }
    if diff {
        let saved = history.edits + history.double;
        splice(ops, edits);
        eprintln!(
            "DIFFERENCE pairs={} double={} live={} hmr={} trials={} saved={saved} wall={:.2}s",
            history.edits,
            history.double,
            history.live,
            history.across,
            history.trials,
            start.elapsed().as_secs_f64()
        );
        return saved;
    }
    memo.report();
    let saved = stats.hits.iter().sum::<usize>() + stats.cancels;
    splice(ops, edits);
    eprintln!(
        "{} queries={:?} hits={:?} gaps={:?} with_hmr={} deepest={} nonlinear={} cancels={} saved={saved} wall={:.2}s",
        if MODE==REORDERED{"REORDERED"}else if MODE==GUARDED{"GUARDED"}else if MODE==BDD{"DIAGRAM"}else if later{"FUTURE"}else if back{"BACKWARD"}else if wide{"DEEP"}else if cut{"COFACTOR"}else{"WITNESS"},stats.queries,
        stats.hits,
        stats.gaps,
        stats.hmr,
        stats.deep,stats.nonlinear,stats.cancels,
        start.elapsed().as_secs_f64()
    );
    saved
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::BitId;
    fn cc(a: u64, b: u64, t: u64) -> Op {
        Op {
            kind: K::CCX,
            q_control1: QubitId(a),
            q_control2: QubitId(b),
            q_target: QubitId(t),
            ..Op::empty()
        }
    }
    fn h(t: u64) -> Op {
        Op {
            kind: K::Hmr,
            q_target: QubitId(t),
            c_target: BitId(0),
            ..Op::empty()
        }
    }
    fn check(mut input: Vec<Op>, want: usize) {
        let src = input.clone();
        assert_eq!(apply(&mut input, 6), want);
        super::super::tests::check(&src, &input);
        let resets = |ops: &[Op]| {
            ops.iter()
                .filter(|o| o.kind == K::Hmr)
                .copied()
                .collect::<Vec<_>>()
        };
        assert_eq!(resets(&src), resets(&input));
    }
    #[test]
    fn pulls() {
        // A dirty source, a read that propagates the displacement, and a
        // disjoint reset. The second product differs by a linear control.
        check(
            vec![h(5), cc(0, 1, 2), cx(3, 4), h(5), cx(0, 1), cc(0, 1, 3)],
            1,
        );
        check(
            vec![h(5), cc(0, 1, 2), cc(2, 4, 0), cc(2, 4, 0), cc(0, 1, 3)],
            2,
        );
        check(vec![h(5), cc(0, 1, 2), h(3), cc(0, 1, 3)], 0);
        check(vec![h(5), cc(0, 1, 2), cc(3, 4, 2), cc(0, 1, 3)], 0);
        check(vec![h(5), cc(0, 1, 2), h(2), cc(0, 1, 3)], 1);
        check(vec![h(5), h(2), cc(0, 1, 2), h(2), cc(0, 1, 3)], 1);
        check(vec![h(5), h(2), cc(0, 1, 2), cc(0, 2, 3)], 1);
        check(vec![h(5), h(2), cc(0, 1, 2), cc(0, 1, 3)], 1);
        check(vec![h(5), cc(0, 1, 2), cc(3, 0, 4), cc(0, 1, 3)], 1);
        check(
            vec![h(5), cc(0, 1, 2), cc(3, 0, 4), cc(3, 1, 4), cc(0, 1, 3)],
            1,
        );
        check(vec![h(5), cc(0, 1, 2), cc(3, 4, 0), cc(0, 1, 3)], 0);
        // A repeated source inside and outside the lookback.
        for n in [4096, 65535, 65536] {
            let mut g = vec![h(5), cc(0, 1, 2)];
            g.extend(std::iter::repeat_n(flip(4), n));
            g.push(cc(0, 1, 3));
            check(g, usize::from(n < SPAN));
        }
    }
    #[test]
    fn independent_ring() {
        let mut names = Names::new();
        let mut tr = vec![0, !0u64];
        let mut v = vec![ZERO, ONE];
        for k in 0..6 {
            v.push(names.fresh());
            tr.push((0..64).fold(0u64, |a, i| a | (((i >> k) & 1) << i)));
        }
        let mut salt = 1234567u64;
        let mut pick = |n: usize| {
            salt = salt.wrapping_mul(6364136223846793005).wrapping_add(1);
            (salt >> 32) as usize % n
        };
        let mut yes = 0;
        for _ in 0..180 {
            let z = v[pick(v.len())];
            let x = v[pick(v.len())];
            let y = v[pick(v.len())];
            let w = names.toggle(z, x, y);
            let result = tr[z.id as usize] ^ (tr[x.id as usize] & tr[y.id as usize]);
            if w.id as usize == tr.len() {
                tr.push(result)
            }
            assert_eq!(tr[w.id as usize], result);
            v.push(w);
            let identity = [(w.id, 1), (z.id, 1), (x.id, y.id)];
            assert!(prove(&names, &identity).is_some());
            for _ in 0..20 {
                let a = v[pick(v.len())].id;
                let b = v[pick(v.len())].id;
                let c = v[pick(v.len())].id;
                let terms = [(a, b), (c, 1)];
                if prove(&names, &terms).is_some() {
                    yes += 1;
                    assert_eq!(tr[a as usize] & tr[b as usize], tr[c as usize]);
                }
            }
        }
        assert!(yes > 0);
        let first = names.fresh();
        for _ in 0..SIZE {
            names.fresh();
        }
        assert!(prove(&names, &[(first.id, 1)]).is_none());
        // Force a fingerprint collision. Independent variables must stay unequal.
        let x = names.push(Def::default(), 17);
        let y = names.push(Def::default(), 17);
        assert!(prove(&names, &[(x.id, 1), (y.id, 1)]).is_none());
    }
}
