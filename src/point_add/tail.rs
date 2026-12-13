use super::Row;

const N: u16 = u16::MAX;
fn target([k, a, b, c]: Row) -> u16 {
    match k {
        6 | 12 => a,
        8 => b,
        13 => c,
        _ => N,
    }
}
fn names(r: Row, q: u16) -> bool {
    let n = match r[0] {
        13 => 3,
        8 | 9 => 2,
        6 | 7 | 12 => 1,
        _ => 0,
    };
    r[1..1 + n].contains(&q)
}

pub fn rewrite(name: &str, rows: Vec<Row>) -> Vec<Row> {
    if name == "s26_tail" {
        let marker = [13, 0, 231, 1];
        let mut out = Vec::with_capacity(rows.len() + 1500);
        let mut previous: Option<usize> = None;
        let mut brackets = 0;
        for (i, &r) in rows.iter().enumerate() {
            if names(r, 231) {
                if let Some(lo) = previous {
                    if i - lo > 1000 && rows[lo] == marker && r == marker {
                        let last = rows[lo.saturating_sub(100)..=lo]
                            .iter()
                            .rev()
                            .find(|s| s[0] == 13 && s[3] == 231);
                        if let Some(&gate) = last {
                            let inner = &rows[lo + 1..i];
                            assert!(!inner
                                .iter()
                                .any(|&s| [gate[1], gate[2]].contains(&target(s))));
                            let mut depth = 0i32;
                            for s in inner {
                                match s[0] {
                                    15 => depth += 1,
                                    16 => {
                                        depth -= 1;
                                        assert!(depth >= 0);
                                    }
                                    _ => (),
                                }
                            }
                            assert_eq!(depth, 0);
                            // On the active arm q231 retains the complemented
                            // partial product. Both controls remain unchanged.
                            let x = [6, 231, N, N];
                            let pos = out.len() - inner.len();
                            out.splice(pos..pos, [x, gate]);
                            out.extend([gate, x]);
                            brackets += 1;
                        }
                    }
                }
                previous = Some(i);
            }
            out.push(r);
        }
        assert_eq!(brackets, 335);
        out
    } else if matches!(name, "s13_late" | "s29_late") {
        let pairs = [
            (562, 563),
            (573, 574),
            (583, 584),
            (594, 595),
            (603, 604),
            (609, 610),
            (613, 614),
            (624, 625),
        ];
        let enc = |a, b| [8, a, b, N];
        let mut out = Vec::with_capacity(rows.len() + 100000);
        let mut on = [false; 8];
        for r in rows {
            for (i, &(a, b)) in pairs.iter().enumerate() {
                // An encoded state stores b XOR a. Decode around every
                // scope boundary, write to a, or noncommuting use of b.
                let barrier = matches!(r[0], 15 | 16);
                let t = target(r);
                let allowed = !barrier && t != a && (!names(r, b) || (t == b && r[0] != 12));
                if on[i] != allowed {
                    out.push(enc(a, b));
                    on[i] = allowed;
                }
            }
            out.push(r);
        }
        for (i, &(a, b)) in pairs.iter().enumerate() {
            if on[i] {
                out.push(enc(a, b));
            }
        }
        out
    } else {
        rows
    }
}
