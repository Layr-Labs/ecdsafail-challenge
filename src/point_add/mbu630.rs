//! Generate the measurement buy-back from the composed arithmetic blocks.
use super::{canonical, commute, conjugate, cx, folds, liveness, motion, plain,
    signed_run, swap_runs, x, Entry, Row, Values, NIL};

pub(super) const OUTCOME: u16 = 65490;
const WIDTH: usize = 631;
const TILE: usize = 2048;

fn frozen(name: &str) -> bool {
    matches!(name, "s25" | "s26_tail" | "tail_nonce")
}

fn equal(a: Row, b: Row) -> bool {
    canonical(a) == canonical(b)
}

// Reduce adjacent commutators before the more general motion pass sees them.
fn ladders(rows: &[Row]) -> Vec<Row> {
    let mut out = Vec::with_capacity(rows.len());
    for &r in rows {
        out.push(r);
        loop {
            let n = out.len();
            if n >= 2 && plain(out[n - 1]) && equal(out[n - 2], out[n - 1]) {
                out.truncate(n - 2);
            } else if n >= 4 {
                let [a, b, c, d] = <[Row; 4]>::try_from(&out[n - 4..]).unwrap();
                if !plain(a) || !plain(b) || !equal(a, c) || !equal(b, d) {
                    break;
                }
                out.truncate(n - 4);
                if !commute(&a, &b) {
                    if let Some(e) = conjugate(&a, &b).filter(|e| commute(e, &b) && commute(e, &a)) {
                        out.push(e);
                    } else {
                        out.extend([a, b, c, d]);
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }
    out
}

fn toffolis(rows: &[Row]) -> usize {
    rows.iter().filter(|r| r[0] == 13).count()
}

fn keep(best: &mut Vec<Row>, trial: Vec<Row>) {
    if trial.len() <= best.len() && toffolis(&trial) <= toffolis(best) {
        if trial.len() < best.len() || toffolis(&trial) < toffolis(best) {
            *best = trial;
        }
    }
}

pub(in crate::point_add) fn compact(name: &str, mut rows: Vec<Row>) -> Vec<Row> {
    if frozen(name) {
        return rows;
    }
    let entry = if name == "s00" { Entry::Unconditional } else { Entry::Guard768 };
    let marks = liveness(&rows, entry, false);
    let mut i = 0;
    rows.retain(|_| { let keep = marks[i] == 0; i += 1; keep });
    drop(marks);
    let broad = matches!(name, "s00" | "s03" | "s08" | "s13_early" | "s14" | "s19" |
        "s26_sweep" | "s29_early" | "s30");
    let mut write = 0;
    for read in (0..rows.len()).step_by(TILE) {
        let end = rows.len().min(read + TILE);
        let mut best = rows[read..end].to_vec();
        keep(&mut best, ladders(&folds(&rows[read..end])));
        if broad {
            let star = swap_runs(&best);
            let moved = motion(star.clone());
            keep(&mut best, star);
            keep(&mut best, moved.clone());
            for reverse in [false, true] {
                for strategy in 0..3 {
                    keep(&mut best, ladders(&signed_run(&moved, reverse, strategy)));
                }
            }
        }
        rows[write..write + best.len()].copy_from_slice(&best);
        write += best.len();
    }
    rows.truncate(write);
    rows
}

pub(in crate::point_add) fn mentions_outcome(r: Row) -> bool {
    match r[0] {
        3..=5 => r[1] == OUTCOME || r[2] == OUTCOME,
        6 | 7 | 12 | 18 => r[2] == OUTCOME,
        8 | 9 => r[3] == OUTCOME,
        15 => r[1] == OUTCOME,
        _ => false,
    }
}

// Replay the block symbolically from arbitrary entry basis values. A selected
// CCX has c = a*b before execution. HMR clears c and CZ removes its phase.
// The outcome bit is private, with every read dominated by its own HMR.
pub(in crate::point_add) fn choose(name: &str, rows: &mut [Row], mut take: impl FnMut(usize, &[u16]) -> bool) -> usize {
    if frozen(name) { return 0; }
    let mut values = Values::new(WIDTH);
    let mut stack = Vec::new();
    if name != "s00" {
        for q in 0..WIDTH { values.unknown(q); }
        values.enter();
        stack.push(768);
    }
    let mut bought = 0;
    for (i, row) in rows.iter_mut().enumerate() {
        assert!(!mentions_outcome(*row), "measurement bit is in use");
        let [k, a, b, c] = *row;
        let [a, b, c] = [a, b, c].map(usize::from);
        match k {
            2 => values.unknown(b),
            6 | 8 | 13 => {
                let (target, toggle, conditioned) = match k {
                    6 => (a, 1, b != usize::from(NIL)),
                    8 => (b, values.wire[a], c != usize::from(NIL)),
                    _ => (c, values.product(values.wire[a], values.wire[b]), false),
                };
                if toggle == 0 {
                    *row = [0; 4];
                } else if conditioned {
                    values.unknown(target);
                } else {
                    let clear = k == 13 && a != c && b != c && values.wire[a] > 1
                        && values.wire[b] > 1 && values.wire[a] != values.wire[b]
                        && toggle > 1 && values.wire[target] == toggle;
                    if clear && take(i, &stack) {
                        row[0] = 14; // Intermediate marker, expanded before emission.
                        bought += 1;
                    } else if k == 13 && (a == b || values.wire[a] == values.wire[b] || values.wire[b] == 1) {
                        *row = cx(a as u16, c as u16);
                    } else if k == 13 && values.wire[a] == 1 {
                        *row = if toggle == 1 { x(c as u16) } else { cx(b as u16, c as u16) };
                    }
                    let next = values.sum(values.wire[target], toggle);
                    values.set(target, next);
                }
            }
            12 => values.set(a, 0),
            15 => { values.enter(); stack.push(a as u16); }
            16 => { values.leave(); stack.pop().unwrap(); }
            1 | 3..=5 | 7 | 9 | 18 => {}
            _ => panic!("unexpected composed opcode {k}"),
        }
    }
    bought
}

pub(in crate::point_add) fn expand(rows: &mut Vec<Row>, bought: usize) {
    expand_with(rows, bought, OUTCOME);
}

pub(super) fn expand_with(rows: &mut Vec<Row>, bought: usize, bit: u16) {
    rows.retain(|r| r[0] != 0);
    if bought == 0 { return; }
    let len = rows.len();
    rows.resize(len + bought, [0; 4]);
    let mut write = rows.len();
    for i in (0..len).rev() {
        let [k, a, b, c] = rows[i];
        if k == 14 {
            write -= 2;
            rows[write] = [12, c, bit, NIL];
            rows[write + 1] = [9, a, b, bit];
        } else {
            write -= 1;
            rows[write] = rows[i];
        }
    }
    assert_eq!(write, 0);
}

pub(in crate::point_add) fn rewrite(name: &str, rows: Vec<Row>) -> Vec<Row> {
    assert!(!rows.iter().copied().any(mentions_outcome));
    let mut rows = compact(name, rows);
    let bought = choose(name, &mut rows, |_, scope| scope.is_empty() || scope == [768]);
    expand(&mut rows, bought);
    rows
}
