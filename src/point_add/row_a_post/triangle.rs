// Consume fixed 2^18-row blocks of the plain physical stream, skipping the final tail.
// All groups are local to a single uninterrupted CCX span. Both work wires may be dirty.
type Row = [u16; 4];
const N: u16 = 65535;
#[derive(Default, Debug)]
pub struct Stat {
    pub groups: u64,
    pub steps: u64,
    pub max: usize,
}
#[derive(Clone, Copy)]
struct Term {
    p: [u16; 3],
    a: u16,
    b: u16,
    d: u16,
}
fn other(r: Row, v: u16) -> Option<u16> {
    if r[1] == v {
        Some(r[2])
    } else if r[2] == v {
        Some(r[1])
    } else {
        None
    }
}
fn parse(r: &[Row], max_width: u16) -> Option<Term> {
    if r.len() < 9 || r[0][0] != 13 || r[1][0] != 13 {
        return None;
    }
    let d = r[0];
    let g = &r[1..9];
    if g[0] != g[4] || g[..4] != g[4..] || g[..4].iter().any(|x| x[0] != 13) {
        return None;
    }
    // ABCB twice and its three rotations. B bridges the two outside gates.
    let (u, m, v) = if g[1] == g[3] {
        (g[0], g[1], g[2])
    } else if g[0] == g[2] {
        (g[1], g[2], g[3])
    } else {
        return None;
    };
    let (l, h) = if other(m, u[3]).is_some() {
        (u, v)
    } else {
        (v, u)
    };
    let lanes = [
        l[1],
        l[2],
        other(m, l[3])?,
        other(h, m[3])?,
        l[3],
        m[3],
        h[3],
    ];
    if lanes
        .iter()
        .enumerate()
        .any(|(i, v)| *v >= max_width || lanes[..i].contains(v))
    {
        return None;
    }
    let a = other(d, h[3])?;
    let mut ctrl = [lanes[0], lanes[1], lanes[2], lanes[3]];
    let pos = ctrl.iter().position(|&x| x == a)?;
    ctrl.swap(pos, 3);
    ctrl[..3].sort_unstable();
    Some(Term {
        p: [ctrl[0], ctrl[1], ctrl[2]],
        a,
        b: h[3],
        d: d[3],
    })
}
fn run(input: &[Row], out: &mut Vec<Row>, st: &mut Stat, max_width: usize) {
    let mw = max_width as u16;
    let mut i = 0;
    let mut group = Vec::new();
    out.clear();
    while i < input.len() {
        let Some(first) = parse(&input[i..], mw) else {
            out.push(input[i]);
            i += 1;
            continue;
        };
        let mut used = [false; 628];
        for v in first.p {
            used[v as usize] = true;
        }
        group.clear();
        let mut prev = first.d;
        let mut j = i;
        while let Some(c) = parse(&input[j..], mw) {
            if c.p != first.p || c.d != prev || used[c.a as usize] || used[c.b as usize] {
                break;
            }
            if group.is_empty() {
                if used[c.d as usize] || c.d == c.a || c.d == c.b {
                    break;
                }
                used[c.d as usize] = true;
            }
            used[c.a as usize] = true;
            used[c.b as usize] = true;
            prev = c.a;
            group.push(c);
            j += 9;
        }
        if group.len() < 2 {
            out.push(input[i]);
            i += 1;
            continue;
        }
        let Some(h) = used[..max_width].iter().position(|&b| !b).map(|v| v as u16) else {
            out.push(input[i]);
            i += 1;
            continue;
        };
        let [x, y, z] = first.p;
        let tmp = (0..mw).find(|&w| ![x, y, z, h].contains(&w)).unwrap();
        let toggle = |out: &mut Vec<Row>| {
            for _ in 0..2 {
                out.extend([[13, x, y, tmp], [13, tmp, z, h]]);
            }
        };
        // b ^= old_h AND !a. This preserves a AND b at its one use.
        for t in &group {
            out.extend([[8, h, t.b, N], [13, h, t.a, t.b]]);
        }
        toggle(out);
        for (k, t) in group.iter().enumerate() {
            out.extend([input[i + 9 * k], [13, h, t.a, t.b]]);
        }
        toggle(out);
        for t in &group {
            out.push([8, h, t.b, N]);
        }
        st.groups += 1;
        st.steps += group.len() as u64;
        st.max = st.max.max(group.len());
        i = j;
    }
}
pub fn block(input: &[Row], out: &mut Vec<Row>, stats: &mut [Stat; 2]) {
    block_width(input, out, stats, 628);
}
pub fn block_width(input: &[Row], out: &mut Vec<Row>, stats: &mut [Stat; 2], max_width: usize) {
    assert!(max_width == 626 || max_width == 627 || max_width == 628);
    let mut rev = Vec::with_capacity(input.len());
    run(input, &mut rev, &mut stats[0], max_width);
    rev.reverse();
    run(&rev, out, &mut stats[1], max_width);
    out.reverse();
    assert!(out.len() <= input.len());
}
