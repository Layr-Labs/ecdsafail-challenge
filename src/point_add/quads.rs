//! Two six-wire identities from t13w's compiler_rules_v3 (14d5aba0).
//! The keys are (control bit mask, target index) in order of first
//! occurrence. No input, ancilla, or classical assumptions. A repeated
//! adjacent CX in the first synthesized result has been canceled.
use super::*;
type Gate = (u8, u8);
const RULES: [(&[Gate; 7], &[Gate]); 2] = [
    (
        &[(3, 2), (8, 1), (48, 1), (2, 5), (17, 5), (2, 2), (20, 1)],
        &[
            (32, 2),
            (4, 5),
            (32, 2),
            (2, 2),
            (16, 1),
            (3, 5),
            (16, 1),
            (4, 1),
            (2, 5),
            (4, 0),
            (8, 0),
            (32, 0),
            (17, 1),
            (32, 0),
            (8, 0),
            (4, 0),
            (4, 1),
            (8, 1),
            (32, 1),
            (18, 2),
            (32, 1),
            (8, 2),
            (32, 2),
            (4, 5),
        ],
    ),
    (
        &[(3, 2), (4, 1), (9, 4), (4, 4), (17, 2), (32, 2), (12, 1)],
        &[
            (16, 1),
            (4, 4),
            (16, 2),
            (16, 3),
            (9, 2),
            (16, 3),
            (16, 2),
            (32, 2),
            (4, 1),
            (32, 1),
            (3, 4),
            (32, 1),
            (4, 1),
            (4, 0),
            (9, 1),
            (4, 0),
            (16, 1),
        ],
    ),
];
// Two additional dirty eight-wire identities from t13w's compiler_rules_v4
// (539a2c37). The 13-gate representatives avoid longer overlapping matches.
const WIDE: [(&[Gate; 13], &[Gate]); 2] = [
    (
        &[
            (3, 2),
            (4, 0),
            (1, 1),
            (4, 0),
            (9, 4),
            (4, 4),
            (17, 2),
            (32, 2),
            (12, 6),
            (32, 6),
            (68, 5),
            (128, 5),
            (40, 1),
        ],
        &[
            (2, 4),
            (16, 2),
            (5, 1),
            (16, 2),
            (2, 4),
            (8, 1),
            (3, 2),
            (8, 1),
            (2, 2),
            (2, 4),
            (2, 5),
            (2, 6),
            (64, 2),
            (64, 5),
            (36, 1),
            (64, 5),
            (64, 2),
            (4, 1),
            (64, 1),
            (2, 6),
            (2, 5),
            (2, 4),
            (2, 2),
            (4, 0),
            (128, 0),
            (9, 1),
            (128, 0),
            (4, 0),
            (4, 4),
            (4, 5),
            (40, 2),
            (4, 5),
            (4, 4),
            (128, 6),
            (128, 5),
            (128, 4),
            (128, 2),
            (128, 1),
            (32, 6),
            (32, 4),
            (32, 2),
            (32, 1),
            (4, 5),
            (4, 4),
            (4, 1),
            (1, 1),
        ],
    ),
    (
        &[
            (3, 2),
            (8, 1),
            (48, 1),
            (2, 5),
            (17, 5),
            (2, 4),
            (192, 4),
            (16, 7),
            (65, 7),
            (16, 6),
            (64, 2),
            (16, 6),
            (68, 4),
        ],
        &[
            (16, 1),
            (64, 1),
            (3, 2),
            (64, 1),
            (16, 1),
            (4, 5),
            (17, 2),
            (4, 5),
            (32, 0),
            (17, 1),
            (32, 0),
            (4, 7),
            (8, 1),
            (16, 1),
            (128, 1),
            (66, 2),
            (128, 1),
            (16, 1),
            (8, 1),
            (4, 7),
            (128, 0),
            (65, 4),
            (128, 0),
            (64, 7),
            (64, 4),
            (16, 7),
            (16, 2),
            (8, 1),
            (2, 7),
            (2, 5),
            (2, 4),
            (2, 2),
        ],
    ),
];
fn decode(g: &[Gate], w: &[QubitId]) -> Vec<Op> {
    g.iter()
        .map(|&(mask, t)| {
            let mut controls = bits(mask as u64).map(|i| w[i]);
            let a = controls.next().unwrap();
            let b = controls.next().unwrap_or(NO_QUBIT);
            Op {
                kind: if b == NO_QUBIT { K::CX } else { K::CCX },
                q_control1: a,
                q_control2: b,
                q_target: w[t as usize],
                ..Op::empty()
            }
        })
        .collect()
}

fn recognize<const N: usize, const W: usize>(
    slice: &[Op],
    rules: &[(&[Gate; N], &[Gate]); 2],
) -> Option<(usize, Vec<Op>)> {
    let mut w = [NO_QUBIT; W];
    let mut key = [(0, 0); N];
    for (i, o) in slice.iter().enumerate() {
        if o.c_condition != NO_BIT || !matches!(o.kind, K::CX | K::CCX) {
            return None;
        }
        let mut id = |q| {
            let k = w.iter().position(|&v| v == q || v == NO_QUBIT)?;
            w[k] = q;
            Some(k as u8)
        };
        let mut mask = 1 << id(o.q_control1)?;
        if o.kind == K::CCX {
            mask |= 1 << id(o.q_control2)?;
        }
        key[i] = (mask, id(o.q_target)?);
    }
    rules
        .iter()
        .enumerate()
        .find_map(|(i, (src, dst))| (**src == key).then(|| (i, decode(dst, &w))))
}
pub(super) fn apply(ops: &mut Vec<Op>) -> usize {
    apply_rules::<7, 6>(ops, &RULES, "QUADS")
}
pub(super) fn wide(ops: &mut Vec<Op>) -> usize {
    apply_rules::<13, 8>(ops, &WIDE, "WIDE")
}
fn apply_rules<const N: usize, const W: usize>(
    ops: &mut Vec<Op>,
    rules: &[(&[Gate; N], &[Gate]); 2],
    label: &str,
) -> usize {
    let start = std::time::Instant::now();
    let mut edits = Vec::new();
    let mut i = 0;
    let mut hist = [0usize; 2];
    let mut depth = 0;
    while i + N <= ops.len() {
        match ops[i].kind {
            K::PushCondition => depth += 1,
            K::PopCondition => depth -= 1,
            K::CCX
                if depth == 0
                    && ops[i + 1].kind == K::CX
                    && (N != 7 || ops[i + 2].kind == K::CCX) =>
            {
                if let Some((rule, replacement)) = recognize::<N, W>(&ops[i..i + N], rules) {
                    hist[rule] += 1;
                    edits.push(Replace(i, replacement));
                    for j in i + 1..i + N {
                        edits.push(Replace(j, vec![]));
                    }
                    i += N;
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }
    splice(ops, edits);
    let saved = hist.iter().sum();
    eprintln!(
        "{label} hits={hist:?} saved={saved} wall={:.2}s",
        start.elapsed().as_secs_f64()
    );
    saved
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn all_dirty_inputs() {
        let w = [
            QubitId(0),
            QubitId(1),
            QubitId(2),
            QubitId(3),
            QubitId(4),
            QubitId(5),
        ];
        for &(a, b) in &RULES {
            let src = decode(a, &w);
            let expected = decode(b, &w);
            super::super::tests::check(&src, &expected);
            assert_eq!(expected.iter().filter(|o| o.kind == K::CCX).count(), 3);
            let mut out = src.clone();
            assert_eq!(apply(&mut out), 1);
            assert_eq!(out, expected);
            for i in 0..7 {
                let mut bad = src.clone();
                bad[i].c_condition = crate::circuit::BitId(0);
                assert!(recognize::<7, 6>(&bad, &RULES).is_none());
            }
        }
    }

    #[test]
    fn eight_dirty_wires() {
        let wires = [5, 1, 0, 6, 2, 7, 4, 3].map(QubitId);
        for &(a, b) in &WIDE {
            let src = decode(a, &wires);
            let dst = decode(b, &wires);
            for o in src.iter().chain(&dst) {
                o.try_validate().unwrap();
            }
            let cost = |g: &[Op]| g.iter().filter(|o| o.kind == K::CCX).count();
            assert_eq!((cost(&src), cost(&dst)), (6, 5));
            for x in 0u16..256 {
                let eval = |mut y: u16, g: &[Op]| {
                    for o in g {
                        let c = 1 << o.q_control1.0;
                        let mask = if o.kind == K::CCX {
                            c | (1 << o.q_control2.0)
                        } else {
                            c
                        };
                        if y & mask == mask {
                            y ^= 1 << o.q_target.0;
                        }
                    }
                    y
                };
                assert_eq!(eval(x, &src), eval(x, &dst));
            }
            let mut both = src.repeat(2);
            assert_eq!(wide(&mut both), 2);
            assert_eq!(both, dst.repeat(2));
            for i in 0..src.len() {
                let mut bad = src.clone();
                bad[i].c_condition = crate::circuit::BitId(0);
                assert!(recognize::<13, 8>(&bad, &WIDE).is_none());
            }
        }
    }
}
