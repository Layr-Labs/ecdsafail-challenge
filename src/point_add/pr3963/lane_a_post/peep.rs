//! Lane A's own pair pass (round 105), written from the rule descriptions in public notes, not from their code.
//! Works on depth-0 unconditional Toffolis. A later CCX_j = CCX(a,b->t) may move back to just after an earlier
//! CCX_i if every op strictly between them commutes with it: no write of a or b, and no touch of t other than an
//! X-type toggle (X, CX or CCX targeting t). Then, with CCX_i:
//!   (a) same controls, same target:            both cancel                                  (-2 T)
//!   (b) same controls, other target t1:          CX(t1->t) CCX(a,b->t1) CX(t1->t)             (-1 T)
//!   (c) same target, one shared control a, CCX_i = CCX(a,c->t):  CX(c->b) CCX(a,b->t) CX(c->b) (-1 T)
//! (b) toggles t and t1 by a.b; (c) toggles t by a.(b xor c); b at i equals b at j since nothing writes it between.
//! Each op takes part in at most one rewrite. Pass 1 decides from the original stream, pass 2 rewrites.
//! Merge lane: lane A's rtool peep.rs with the I/O abstracted (rules a, b, c always on; no env, no debug output).
use super::counts::Lite as Counts;
use crate::circuit::{Op, OperationType, QubitId, NO_BIT};
use super::FxMap as HashMap;

#[derive(Clone, Copy)]
pub struct Dec {
    i: u32,
    j: u32,
    rule: u8,
    x: u16, // (b): t of CCX_j ; (c): b of CCX_j (the control the CX targets)
    y: u16, // (c): c of CCX_i
}

pub struct Plan {
    decs: Vec<Dec>,
    skip: Vec<u32>,
    na: u64,
    nb: u64,
    nc: u64,
    decide_s: f64,
}

/// Pair map: dense (qubit indices below DENSE, so at most DENSE^2 = 1M keys, under the 4M retain threshold: the
/// retain never runs and the dense table is the same map) or hashed.
const DENSE: usize = 1 << 10;
enum PairMap {
    Dense(Vec<(u32, u16)>),
    Hash(HashMap<(u16, u16), (u32, u16)>),
}
impl PairMap {
    fn new(dense: bool) -> Self {
        if dense { PairMap::Dense(vec![(u32::MAX, 0); DENSE * DENSE]) } else { PairMap::Hash(HashMap::default()) }
    }
    #[inline]
    fn get(&self, k: (u16, u16)) -> Option<(u32, u16)> {
        match self {
            PairMap::Dense(v) => {
                let e = v[k.0 as usize * DENSE + k.1 as usize];
                if e.0 == u32::MAX { None } else { Some(e) }
            }
            PairMap::Hash(m) => m.get(&k).copied(),
        }
    }
    #[inline]
    fn insert(&mut self, k: (u16, u16), val: (u32, u16)) {
        match self {
            PairMap::Dense(v) => v[k.0 as usize * DENSE + k.1 as usize] = val,
            PairMap::Hash(m) => {
                m.insert(k, val);
            }
        }
    }
    fn len_over(&self, lim: usize) -> bool {
        match self {
            PairMap::Dense(_) => false,
            PairMap::Hash(m) => m.len() > lim,
        }
    }
    fn retain_from(&mut self, lim: u32) {
        if let PairMap::Hash(m) = self {
            m.retain(|_, v| v.0 >= lim);
        }
    }
}

pub fn decide<I: Iterator<Item = Op>, F: Fn() -> I>(n: u64, scan: &F) -> Plan {
    let t0 = std::time::Instant::now();
    let (ra, rb, rc) = (true, true, true);
    let mut maxq = 0u64;
    for op in scan() {
        for q in [op.q_control2.0, op.q_control1.0, op.q_target.0] {
            if q != u64::MAX {
                maxq = maxq.max(q);
            }
        }
    }
    let dense = (maxq as usize) < DENSE;
    let mut r = scan();
    let n = n as usize;
    let mut used = vec![0u64; n / 64 + 1];
    let is_used = |u: &Vec<u64>, k: u32| (u[k as usize >> 6] >> (k & 63)) & 1 == 1;
    let set_used = |u: &mut Vec<u64>, k: u32| u[k as usize >> 6] |= 1 << (k & 63);
    let nq = 1 << 16;
    let mut lw = vec![u32::MAX; nq]; // last write
    let mut nx = vec![u32::MAX; nq]; // last non-X-type touch
    let get = |v: &Vec<u32>, q: usize| if v[q] == u32::MAX { None } else { Some(v[q]) };
    let mut by_ctrl = PairMap::new(dense);
    let mut by_tc = PairMap::new(dense);
    let mut decs: Vec<Dec> = vec![];
    let mut depth = 0usize;
    let mut i: u32 = 0;
    let (mut na, mut nb, mut nc) = (0u64, 0u64, 0u64);
    while let Some(op) = r.next() {
        use OperationType::*;
        match op.kind {
            PushCondition => depth += 1,
            PopCondition => depth -= 1,
            _ => {}
        }
        let (t, c1, c2) = (op.q_target.0 as usize, op.q_control1.0 as usize, op.q_control2.0 as usize);
        if op.kind == CCX && depth == 0 && op.c_condition == NO_BIT {
            let (a, b) = if c1 < c2 { (c1, c2) } else { (c2, c1) };
            let blk = [get(&lw, a), get(&lw, b), get(&nx, t)].iter().flatten().copied().max();
            let ok = |pi: u32| blk.map_or(true, |bk| bk < pi);
            let mut done = false;
            if ra || rb {
                if let Some((pi, t1)) = by_ctrl.get((a as u16, b as u16)) {
                    if ok(pi) && !is_used(&used, pi) {
                        if t1 as usize == t && ra {
                            decs.push(Dec { i: pi, j: i, rule: 0, x: 0, y: 0 });
                            na += 1;
                            done = true;
                        } else if t1 as usize != t && rb {
                            decs.push(Dec { i: pi, j: i, rule: 1, x: t as u16, y: 0 });
                            nb += 1;
                            done = true;
                        }
                        if done {
                            set_used(&mut used, pi);
                            set_used(&mut used, i);
                        }
                    }
                }
            }
            if !done && rc {
                for (sh, other) in [(a, b), (b, a)] {
                    if let Some((pi, cc)) = by_tc.get((t as u16, sh as u16)) {
                        let cc = cc as usize;
                        if cc != other && cc != t && ok(pi) && !is_used(&used, pi) {
                            decs.push(Dec { i: pi, j: i, rule: 2, x: other as u16, y: cc as u16 });
                            nc += 1;
                            set_used(&mut used, pi);
                            set_used(&mut used, i);
                            done = true;
                            break;
                        }
                    }
                }
            }
            if !done {
                by_ctrl.insert((a as u16, b as u16), (i, t as u16));
                by_tc.insert((t as u16, a as u16), (i, b as u16));
                by_tc.insert((t as u16, b as u16), (i, a as u16));
            }
        }
        // update blockers with this op
        match op.kind {
            X => lw[t] = i,
            CX => {
                lw[t] = i;
                nx[c1] = i;
            }
            CCX => {
                lw[t] = i;
                nx[c1] = i;
                nx[c2] = i;
            }
            Z => nx[t] = i,
            CZ => {
                nx[t] = i;
                nx[c1] = i;
            }
            CCZ => {
                nx[t] = i;
                nx[c1] = i;
                nx[c2] = i;
            }
            Swap => {
                lw[t] = i;
                lw[c1] = i;
                nx[t] = i;
                nx[c1] = i;
            }
            Hmr | R => {
                lw[t] = i;
                nx[t] = i;
            }
            _ => {}
        }
        if i % (1 << 24) == 0 && by_ctrl.len_over(4_000_000) {
            let lim = i.saturating_sub(1 << 22);
            by_ctrl.retain_from(lim);
            by_tc.retain_from(lim);
        }
        i += 1;
    }
    decs.sort_unstable_by_key(|d| d.i);
    let mut skip: Vec<u32> = decs.iter().map(|d| d.j).collect();
    skip.sort_unstable();
    Plan { decs, skip, na, nb, nc, decide_s: t0.elapsed().as_secs_f64() }
}

pub fn rewrite<C: Iterator<Item = Op>, O: FnMut(Op)>(p: &Plan, input: C, out: &mut O) -> String {
    let t0 = std::time::Instant::now();
    let (decs, skip) = (&p.decs, &p.skip);
    let mk = |kind: OperationType, t: usize, c1: usize, c2: usize| {
        let mut o = Op::empty();
        o.kind = kind;
        o.q_target = QubitId(t as u64);
        if c1 != usize::MAX {
            o.q_control1 = QubitId(c1 as u64);
        }
        if c2 != usize::MAX {
            o.q_control2 = QubitId(c2 as u64);
        }
        o
    };
    let (mut cin, mut cout) = (Counts::default(), Counts::default());
    let (mut di, mut si) = (0usize, 0usize);
    let mut i: u32 = 0;
    for op in input {
        cin.add(&op);
        let mut emit = |o: Op| {
            cout.add(&o);
            out(o);
        };
        if si < skip.len() && skip[si] == i {
            si += 1;
        } else if di < decs.len() && decs[di].i == i {
            let d = decs[di];
            di += 1;
            assert_eq!(op.kind, OperationType::CCX);
            let (t1, a, b) = (op.q_target.0 as usize, op.q_control1.0 as usize, op.q_control2.0 as usize);
            match d.rule {
                0 => {}
                1 => {
                    let t = d.x as usize;
                    emit(mk(OperationType::CX, t, t1, usize::MAX));
                    emit(op);
                    emit(mk(OperationType::CX, t, t1, usize::MAX));
                }
                _ => {
                    // op = CCX(s, c -> t) with shared control s; CCX_j = CCX(s, bb -> t)
                    let (bb, cc) = (d.x as usize, d.y as usize);
                    let s = if a == cc { b } else { a };
                    assert!(a == cc || b == cc);
                    emit(mk(OperationType::CX, bb, cc, usize::MAX));
                    emit(mk(OperationType::CCX, t1, s, bb));
                    emit(mk(OperationType::CX, bb, cc, usize::MAX));
                }
            }
        } else {
            emit(op);
        }
        i += 1;
    }
    assert!(di == decs.len() && si == skip.len());
    format!(
        "PEEP before=({}, {}, {:.1}) after=({}, {}, {:.1}) a {} b {} c {} decide_s {:.1} rewrite_s {:.1}",
        cin.ops, cin.native, cin.expected(), cout.ops, cout.native, cout.expected(), p.na, p.nb, p.nc, p.decide_s,
        t0.elapsed().as_secs_f64()
    )
}

/// Nested cancel pass (dev pass `A`, our own code): rule (a) of the pair pass run to its fixpoint in one sweep. Two
/// depth-0 unconditional CCX(a, b -> t) with the same controls and target cancel when every live op between them
/// commutes with them (no write of a or b, no touch of t other than an X-type toggle). Unlike `decide`, a cancelled
/// pair stops blocking at once: per-qubit stacks of write and non-toggle positions are popped lazily past cancelled
/// ops, and each (a, b, t) keeps a stack of unmatched occurrences, so A B .. B A unwinds in a single pass. Every
/// cancellation is an exact identity on the circuit with the earlier cancellations already applied.
pub fn decide_nested<I: Iterator<Item = Op>, F: Fn() -> I>(n: u64, scan: &F) -> (Vec<u32>, String) {
    use std::collections::VecDeque;
    const KEEP: usize = 256;
    const KEY_KEEP: usize = 6;
    let t0 = std::time::Instant::now();
    let n = n as usize;
    let mut dead = vec![0u64; n / 64 + 1];
    let is_dead = |d: &Vec<u64>, k: u32| (d[k as usize >> 6] >> (k & 63)) & 1 == 1;
    let mut nq = 0usize;
    for op in scan() {
        for q in [op.q_control2.0, op.q_control1.0, op.q_target.0] {
            if q != u64::MAX {
                nq = nq.max(q as usize + 1);
            }
        }
    }
    assert!(nq <= 1 << 20, "decide_nested packs qubit ids into 20-bit key fields");
    // per qubit: recent write positions and recent non-toggle touch positions (oldest dropped into a floor)
    let mut w: Vec<VecDeque<u32>> = vec![VecDeque::new(); nq];
    let mut x: Vec<VecDeque<u32>> = vec![VecDeque::new(); nq];
    let mut wfloor: Vec<u32> = vec![u32::MAX; nq];
    let mut xfloor: Vec<u32> = vec![u32::MAX; nq];
    fn push(s: &mut VecDeque<u32>, floor: &mut u32, i: u32) {
        if s.len() == KEEP {
            let o = s.pop_front().unwrap();
            *floor = if *floor == u32::MAX { o } else { (*floor).max(o) };
        }
        s.push_back(i);
    }
    // last live position on a stack (u32::MAX = none ever)
    fn top(s: &mut VecDeque<u32>, floor: u32, dead: &Vec<u64>) -> u32 {
        while let Some(&k) = s.back() {
            if (dead[k as usize >> 6] >> (k & 63)) & 1 == 1 {
                s.pop_back();
            } else {
                return k;
            }
        }
        floor
    }
    // per (a, b, t): up to KEY_KEEP unmatched occurrences, inline (oldest dropped)
    let mut keys: super::FxMap<u64, (u8, [u32; KEY_KEEP])> = super::FxMap::default();
    keys.reserve(1 << 22);
    let mut depth = 0usize;
    let mut i: u32 = 0;
    let mut pairs = 0u64;
    for op in scan() {
        use OperationType::*;
        match op.kind {
            PushCondition => depth += 1,
            PopCondition => depth -= 1,
            _ => {}
        }
        let (t, c1, c2) = (op.q_target.0 as usize, op.q_control1.0 as usize, op.q_control2.0 as usize);
        if op.kind == CCX && depth == 0 && op.c_condition == NO_BIT {
            let (a, b) = if c1 < c2 { (c1, c2) } else { (c2, c1) };
            let key = a as u64 | (b as u64) << 20 | (t as u64) << 40;
            let mut cancelled = false;
            let st = keys.entry(key).or_insert((0, [0; KEY_KEEP]));
            if st.0 > 0 {
                let pi = st.1[st.0 as usize - 1];
                let blk = [
                    top(&mut w[a], wfloor[a], &dead),
                    top(&mut w[b], wfloor[b], &dead),
                    top(&mut x[t], xfloor[t], &dead),
                ];
                if blk.iter().all(|&k| k == u32::MAX || k < pi) {
                    st.0 -= 1;
                    dead[pi as usize >> 6] |= 1 << (pi & 63);
                    dead[i as usize >> 6] |= 1 << (i & 63);
                    pairs += 1;
                    cancelled = true;
                }
            }
            if cancelled {
                i += 1;
                continue;
            }
            if st.0 as usize == KEY_KEEP {
                st.1.copy_within(1.., 0);
                st.0 -= 1;
            }
            st.1[st.0 as usize] = i;
            st.0 += 1;
        }
        let _ = is_dead;
        match op.kind {
            X => push(&mut w[t], &mut wfloor[t], i),
            CX => {
                push(&mut w[t], &mut wfloor[t], i);
                push(&mut x[c1], &mut xfloor[c1], i);
            }
            CCX => {
                push(&mut w[t], &mut wfloor[t], i);
                push(&mut x[c1], &mut xfloor[c1], i);
                push(&mut x[c2], &mut xfloor[c2], i);
            }
            Z => push(&mut x[t], &mut xfloor[t], i),
            CZ => {
                push(&mut x[t], &mut xfloor[t], i);
                push(&mut x[c1], &mut xfloor[c1], i);
            }
            CCZ => {
                push(&mut x[t], &mut xfloor[t], i);
                push(&mut x[c1], &mut xfloor[c1], i);
                push(&mut x[c2], &mut xfloor[c2], i);
            }
            Swap => {
                push(&mut w[t], &mut wfloor[t], i);
                push(&mut w[c1], &mut wfloor[c1], i);
                push(&mut x[t], &mut xfloor[t], i);
                push(&mut x[c1], &mut xfloor[c1], i);
            }
            Hmr | R => {
                push(&mut w[t], &mut wfloor[t], i);
                push(&mut x[t], &mut xfloor[t], i);
            }
            _ => {}
        }
        i += 1;
    }
    assert_eq!(depth, 0);
    let mut skip: Vec<u32> = Vec::with_capacity(2 * pairs as usize);
    for (k, &wd) in dead.iter().enumerate() {
        let mut m = wd;
        while m != 0 {
            let b = m.trailing_zeros();
            skip.push((k * 64) as u32 + b);
            m &= m - 1;
        }
    }
    (skip, format!("nested: pairs {} keys {} decide_s {:.1}", pairs, keys.len(), t0.elapsed().as_secs_f64()))
}

/// Drop the ops at the sorted positions `skip`.
pub fn rewrite_skip<C: Iterator<Item = Op>, O: FnMut(Op)>(skip: &[u32], log: &str, input: C, out: &mut O) -> String {
    let t0 = std::time::Instant::now();
    let (mut cin, mut cout) = (Counts::default(), Counts::default());
    let mut si = 0usize;
    let mut i: u32 = 0;
    for op in input {
        cin.add(&op);
        if si < skip.len() && skip[si] == i {
            assert!(matches!(op.kind, OperationType::CCX | OperationType::CZ | OperationType::CX | OperationType::X));
            si += 1;
        } else {
            cout.add(&op);
            out(op);
        }
        i += 1;
    }
    assert_eq!(si, skip.len());
    format!(
        "SKIP before=({}, {}, {:.1}) after=({}, {}, {:.1}) {} rewrite_s {:.1}",
        cin.ops, cin.native, cin.expected(), cout.ops, cout.native, cout.expected(), log, t0.elapsed().as_secs_f64()
    )
}

#[cfg(test)]
mod tests {
    use crate::circuit::{Op, OperationType, QubitId};
    fn ccx(a: u64, b: u64, t: u64) -> Op {
        let mut o = Op::empty();
        o.kind = OperationType::CCX;
        o.q_control1 = QubitId(a);
        o.q_control2 = QubitId(b);
        o.q_target = QubitId(t);
        o
    }
    fn cx(c: u64, t: u64) -> Op {
        let mut o = Op::empty();
        o.kind = OperationType::CX;
        o.q_control1 = QubitId(c);
        o.q_target = QubitId(t);
        o
    }
    #[test]
    fn nested_unwinds_in_one_pass() {
        // A=CCX(0,1->2) B=CCX(3,4->0) C=CCX(5,6->3): A B C C B A all cancel; a CX(7->2) toggle of A's target is allowed
        let ops = vec![ccx(0, 1, 2), ccx(3, 4, 0), ccx(5, 6, 3), cx(7, 2), ccx(5, 6, 3), ccx(3, 4, 0), ccx(0, 1, 2)];
        let (skip, _) = super::decide_nested(ops.len() as u64, &|| ops.iter().copied());
        assert_eq!(skip, vec![0, 1, 2, 4, 5, 6]);
        // a read of the target between blocks: CX(2->7) reads t=2
        let ops2 = vec![ccx(0, 1, 2), cx(2, 7), ccx(0, 1, 2)];
        let (skip2, _) = super::decide_nested(ops2.len() as u64, &|| ops2.iter().copied());
        assert!(skip2.is_empty());
        // a write of a control between blocks unless it is itself cancelled
        let ops3 = vec![ccx(0, 1, 2), cx(7, 0), ccx(0, 1, 2)];
        let (skip3, _) = super::decide_nested(ops3.len() as u64, &|| ops3.iter().copied());
        assert!(skip3.is_empty());
    }
}
