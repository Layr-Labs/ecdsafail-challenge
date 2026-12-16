//! Defer an earlier CCX toggle until a later wire materializes it.
//! Its original target need not be clean. Track its effect on every wire
//! through the gap, then cancel it from the unchanged later witness.
use super::*;

#[derive(Clone, Copy, Default)]
pub(super) struct Pending {
    src: Source,
    na: bool,
    nb: bool,
}
pub(super) fn remember(
    pending: &mut [Pending],
    names: &mut Names,
    i: usize,
    t: usize,
    a: Value,
    b: Value,
) {
    let ca = names.toggle(a, ONE, ONE);
    let cb = names.toggle(b, ONE, ONE);
    for (u, na) in [(a, false), (ca, true)] {
        for (v, nb) in [(b, false), (cb, true)] {
            let p = u.sig & v.sig;
            if p != 0 && p != !0 {
                pending[slot(p)] = Pending {
                    src: Source { pos: i, q: t, u, v },
                    na,
                    nb,
                };
            }
        }
    }
}
pub(super) fn repair(
    ops: &[Op],
    i: usize,
    limit: usize,
    pending: &[Pending],
    value: Value,
    mask: &mut [bool],
    names: &Names,
    index: &Index,
    stats: &mut Stats,
) -> Option<[Replace; 2]> {
    if value.sig == 0 || value.sig == !0 {
        return None;
    }
    let Pending { src, na, nb } = pending[slot(value.sig)];
    if src.pos < limit || src.pos >= i || i - src.pos > SPAN {
        return None;
    }
    let e = value.sig ^ (src.u.sig & src.v.sig);
    if e != 0 && e != !0 {
        return None;
    }
    let variant = na as usize + 2 * nb as usize;
    stats.queries[variant] += 1;
    let holder = ops[i].q_target.0 as usize;
    let gap = &ops[src.pos + 1..=i];
    let (targets, crossed) = transport::<true>(gap, src.q, mask, src, i + 1, names, index)?;
    if mask[holder] {
        return None;
    }
    let inv = e != 0;
    let depth = prove(
        names,
        &[(src.u.id, src.v.id), (value.id, 1), (inv as u32, 1)],
    )?;
    // Leave the difference between ab and (a+na)(b+nb) at the old cut.
    let old = ops[src.pos];
    let mut before = vec![];
    if na {
        before.push(cx(old.q_control2.0 as usize, src.q));
    }
    if nb {
        before.push(cx(old.q_control1.0 as usize, src.q));
    }
    if na && nb {
        before.push(flip(src.q));
    }
    let mut after = vec![ops[i]];
    for j in targets {
        after.push(cx(holder, j));
        if inv {
            after.push(flip(j));
        }
    }
    stats.hits[variant] += 1;
    stats.deep = stats.deep.max(depth);
    stats.nonlinear += crossed;
    stats.hmr += gap.iter().any(|o| o.kind == K::Hmr) as usize;
    stats.gaps[[32, 128, 1024, 4096]
        .iter()
        .filter(|&&n| i - src.pos > n)
        .count()] += 1;
    Some([Replace(src.pos, before), Replace(i, after)])
}

#[cfg(test)]
mod tests {
    use super::*;
    fn h(q: u64) -> Op {
        Op {
            kind: K::Hmr,
            q_target: QubitId(q),
            c_target: crate::circuit::BitId(0),
            ..Op::empty()
        }
    }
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
    fn forward_repair() {
        let go = |middle: Vec<Op>, want| {
            let mut ops = vec![h(5), h(3), cc(0, 1, 2)];
            ops.extend(middle);
            ops.push(cc(0, 1, 3));
            let input = ops.clone();
            assert_eq!(super::super::future(&mut ops, 6), want);
            super::super::super::tests::check(&input, &ops);
        };
        go(vec![cx(2, 4), h(5)], 1);
        go(vec![cc(2, 0, 4), h(5)], 1);
        go(vec![flip(0), flip(1), flip(3)], 1);
        go(vec![h(2)], 0);
        go(
            vec![Op {
                kind: K::Z,
                ..flip(2)
            }],
            0,
        );
        go(vec![cx(2, 4), h(4)], 0);
        go(vec![cx(2, 3)], 0);
    }
}
