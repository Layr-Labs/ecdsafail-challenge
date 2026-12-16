//! t13w compiler_rules_v5, shortlist rows 69 and 185. Row 186 has
//! the entire 185 input as a prefix and offers no additional saving.
//! N = X-like toggle, H = Hmr, D = CZ guarded by that exact Hmr bit.
use super::*;
#[cfg(test)]
use crate::circuit::BitId;
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Gate {
    N(u8, u8),
    H(u8),
    D(u8),
}
use Gate::*;
const RULES: [(&[Gate], &[Gate]); 2] = [
    (
        &[
            N(3, 2),
            N(1, 2),
            N(1, 3),
            H(0),
            D(48),
            N(64, 4),
            N(0, 5),
            N(8, 0),
            N(3, 2),
        ],
        &[
            N(10, 2),
            N(1, 3),
            N(1, 2),
            H(0),
            D(48),
            N(64, 4),
            N(8, 0),
            N(0, 5),
        ],
    ),
    (
        &[
            N(3, 2),
            N(4, 1),
            N(9, 1),
            N(4, 0),
            N(48, 0),
            N(1, 5),
            N(24, 5),
            H(3),
            N(1, 6),
            N(80, 0),
            N(4, 5),
            N(4, 0),
            N(33, 2),
        ],
        &[
            N(8, 1),
            N(3, 2),
            N(8, 1),
            N(16, 0),
            N(2, 2),
            N(9, 1),
            N(2, 2),
            N(16, 0),
            N(32, 6),
            N(4, 6),
            N(1, 6),
            N(80, 5),
            N(32, 6),
            N(32, 3),
            N(4, 6),
            N(1, 2),
            N(1, 1),
            N(24, 0),
            N(1, 1),
            N(1, 2),
            N(1, 6),
            N(32, 3),
            H(3),
            N(4, 6),
            N(4, 1),
            N(1, 6),
            N(1, 4),
            N(1, 2),
            N(48, 2),
            N(1, 4),
            N(1, 5),
        ],
    ),
];
fn lift(out: &[Gate], w: &[QubitId; 7], hmr: Op) -> Vec<Op> {
    out.iter()
        .map(|&g| match g {
            H(t) => {
                assert_eq!(hmr.q_target, w[t as usize]);
                hmr
            }
            N(m, t) => {
                let mut q = bits(m as u64).map(|j| w[j]);
                Op {
                    kind: match m.count_ones() {
                        0 => K::X,
                        1 => K::CX,
                        2 => K::CCX,
                        _ => unreachable!(),
                    },
                    q_control1: q.next().unwrap_or(NO_QUBIT),
                    q_control2: q.next().unwrap_or(NO_QUBIT),
                    q_target: w[t as usize],
                    ..Op::empty()
                }
            }
            D(m) => {
                let mut q = bits(m as u64).map(|j| w[j]);
                Op {
                    kind: K::CZ,
                    q_control1: q.next().unwrap(),
                    q_target: q.next().unwrap(),
                    c_condition: hmr.c_target,
                    ..Op::empty()
                }
            }
        })
        .collect()
}
fn recognize(g: &[Op], key: &[Gate], out: &[Gate]) -> Option<Vec<Op>> {
    let mut w = [NO_QUBIT; 7];
    let mut id = |q: QubitId| {
        if q == NO_QUBIT {
            return None;
        }
        let j = w.iter().position(|&a| a == q || a == NO_QUBIT)?;
        w[j] = q;
        Some(j as u8)
    };
    let mut h = None;
    for (&o, &k) in g.get(..key.len())?.iter().zip(key) {
        let plain = o.c_condition == NO_BIT;
        let actual = match o.kind {
            K::CCX if plain => N(
                (1 << id(o.q_control1)?) | (1 << id(o.q_control2)?),
                id(o.q_target)?,
            ),
            K::CX if plain => N(1 << id(o.q_control1)?, id(o.q_target)?),
            K::X if plain => N(0, id(o.q_target)?),
            K::Hmr if plain && h.is_none() && o.c_target != NO_BIT => {
                h = Some(o);
                H(id(o.q_target)?)
            }
            K::CZ if !plain && h?.c_target == o.c_condition => {
                D((1 << id(o.q_control1)?) | (1 << id(o.q_target)?))
            }
            _ => return None,
        };
        if k != actual {
            return None;
        }
    }
    Some(lift(out, &w, h?))
}
pub(super) fn apply(ops: &mut Vec<Op>) -> usize {
    let now = std::time::Instant::now();
    let mut hist = [0usize; 2];
    let mut i = 0;
    let mut edits = vec![];
    let mut depth = 0;
    while i + 9 <= ops.len() {
        match ops[i].kind {
            K::PushCondition => depth += 1,
            K::PopCondition => depth -= 1,
            K::CCX if depth == 0 && ops[i + 1].kind == K::CX => {
                let r = if ops[i + 3].kind == K::Hmr {
                    0
                } else if ops[i + 7].kind == K::Hmr {
                    1
                } else {
                    i += 1;
                    continue;
                };
                let (key, out) = RULES[r];
                if let Some(gates) = recognize(&ops[i..], key, out) {
                    hist[r] += 1;
                    edits.push(Replace(i, gates));
                    for k in 1..key.len() {
                        edits.push(Replace(i + k, vec![]));
                    }
                    i += key.len();
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }
    splice(ops, edits);
    let n = hist[0] + hist[1];
    eprintln!(
        "MEASURED rows69_185={hist:?} saved={n} wall={:.2}s",
        now.elapsed().as_secs_f64()
    );
    n
}
#[cfg(test)]
mod tests {
    use super::*;
    fn eval(g: &[Op], mut x: u8, m: bool) -> (u8, Option<(Op, bool)>, bool) {
        let mut h = None;
        let mut sign = false;
        for &o in g {
            let t = o.q_target.0;
            let a = o.q_control1.0;
            let b = o.q_control2.0;
            match o.kind {
                K::Hmr => {
                    assert!(h.is_none());
                    h = Some((o, x >> t & 1 != 0));
                    sign ^= m && (x >> t & 1 != 0);
                    x &= !(1 << t);
                }
                K::CZ => {
                    assert_eq!(o.c_condition, h.unwrap().0.c_target);
                    sign ^= m && (x >> t & x >> a & 1 != 0);
                }
                K::X => x ^= 1 << t,
                K::CX => x ^= (x >> a & 1) << t,
                K::CCX => x ^= (x >> a & x >> b & 1) << t,
                _ => unreachable!(),
            }
        }
        (x, h, sign)
    }
    #[test]
    fn exact_signed_columns() {
        let w = [3, 5, 1, 0, 6, 2, 4].map(QubitId);
        for (key, out) in RULES {
            let q = key
                .iter()
                .find_map(|&g| if let H(t) = g { Some(t) } else { None })
                .unwrap();
            let h = Op {
                kind: K::Hmr,
                q_target: w[q as usize],
                c_target: BitId(27),
                ..Op::empty()
            };
            let a = lift(key, &w, h);
            let b = lift(out, &w, h);
            let mut g = a.clone();
            assert_eq!(apply(&mut g), 1);
            assert_eq!(g, b);
            for o in a.iter().chain(&b) {
                o.try_validate().unwrap();
            }
            let cost = |ops: &[Op]| ops.iter().filter(|o| o.kind == K::CCX).count();
            assert_eq!(cost(&a), cost(&b) + 1);
            for x in 0..128 {
                for m in [false, true] {
                    assert_eq!(eval(&a, x, m), eval(&b, x, m));
                }
            }
            for i in 0..a.len() {
                let mut bad = a.clone();
                bad[i].c_condition = BitId(12);
                assert_eq!(apply(&mut bad), 0);
            }
        }
    }
}
