//! In-memory port of `m2_apply.py` and the `cand630_t1b` piece split (`30 -> 32` pieces).
#![allow(dead_code, unused)]
use super::Row;
use std::collections::{BTreeSet, HashMap};

const N16: u16 = u16::MAX;

/// Applies `aux.m2_edits` (already sorted by `(s, t, lane, gid)`) across the 30 `cand630_f.orig` pieces,
/// then applies the `t1b` split on piece 9 (`s12_d2[..79]`, `H496I`, `s12_d2[79..]`) and piece 10 (`I_h1b[1..]`).
pub fn apply_and_split(
    pieces30: Vec<Vec<Row>>,
    m2_edits: &[(u8, u16, u16, u32, u32)],
) -> (Vec<Vec<Row>>, HashMap<u16, usize>) {
    assert_eq!(pieces30.len(), 30, "m2_629: expected 30 pieces");
    assert!(
        m2_edits.windows(2).all(|w| (w[0].3, w[0].0, w[0].2) <= (w[1].3, w[1].0, w[1].2)),
        "m2_edits not in expected order"
    );
    let counts: Vec<usize> = pieces30.iter().map(|p| p.len()).collect();
    let mut starts: Vec<u64> = Vec::with_capacity(30);
    let mut ends: Vec<u64> = Vec::with_capacity(30);
    let mut acc = 0u64;
    for &c in &counts {
        starts.push(acc);
        acc += c as u64;
        ends.push(acc);
    }

    let find_piece = |pos: u64| -> (usize, usize) {
        let i = starts.partition_point(|&s| s <= pos).checked_sub(1).expect("pos < 0");
        assert!(i < 30 && starts[i] <= pos && pos < ends[i], "pos {pos} out of range {acc}");
        (i, (pos - starts[i]) as usize)
    };

    let mut closes: Vec<HashMap<usize, Vec<Row>>> = (0..30).map(|_| HashMap::new()).collect();
    let mut opens: Vec<HashMap<usize, Vec<Row>>> = (0..30).map(|_| HashMap::new()).collect();
    let mut m2_bits_map: HashMap<u16, usize> = HashMap::new();

    for &(t, lane, bit, s, e) in m2_edits {
        let su = s as u64;
        let eu = e as u64;
        if t == 0 {
            let (pi_s, lo_s) = find_piece(su);
            let (pi_e, lo_e) = find_piece(eu);
            opens[pi_s].entry(lo_s).or_default().push([6, lane, N16, N16]);
            closes[pi_e].entry(lo_e).or_default().push([6, lane, N16, N16]);
        } else {
            let (pi_s, lo_s) = find_piece(su);
            opens[pi_s].entry(lo_s).or_default().push([12, lane, bit, N16]);
            let glen = (e - s) as usize;
            m2_bits_map.entry(bit).and_modify(|v| *v = (*v).max(glen)).or_insert(glen);
        }
    }

    let mut edited30: Vec<Vec<Row>> = Vec::with_capacity(30);
    for (pi, piece) in pieces30.into_iter().enumerate() {
        let cl_map = std::mem::take(&mut closes[pi]);
        let op_map = std::mem::take(&mut opens[pi]);
        if cl_map.is_empty() && op_map.is_empty() {
            edited30.push(piece);
            continue;
        }
        let mut events: BTreeSet<usize> = BTreeSet::new();
        let mut extra = 0usize;
        for (k, v) in &cl_map {
            events.insert(*k);
            extra += v.len();
        }
        for (k, v) in &op_map {
            events.insert(*k);
            extra += v.len();
        }
        let mut out = Vec::with_capacity(piece.len() + extra);
        let mut ev_iter = events.into_iter().peekable();
        for (cur, r) in piece.into_iter().enumerate() {
            if ev_iter.peek() == Some(&cur) {
                ev_iter.next();
                if let Some(cv) = cl_map.get(&cur) {
                    out.extend_from_slice(cv);
                }
                if let Some(ov) = op_map.get(&cur) {
                    out.extend_from_slice(ov);
                }
            }
            out.push(r);
        }
        assert!(ev_iter.peek().is_none(), "m2_629: trailing events in piece {pi}");
        edited30.push(out);
    }

    let mut pieces32: Vec<Vec<Row>> = Vec::with_capacity(32);
    let mut it = edited30.into_iter();
    for pi in 0..30 {
        if pi == 10 {
            continue;
        }
        let mut p = it.next().unwrap();
        if pi == 9 {
            // Defer split: extract p9[..79], drain into s12b_d2, insert H496I after getting it from p10.
            let mut p10 = it.next().unwrap();
            let h496i = p10.remove(0);
            assert_eq!(h496i, [12, 496, 65495, N16], "m2_629: expected H496I at I_h1b[0]");
            assert!(p.len() > 79, "m2_629: piece 9 too short");
            let p9_head = p[..79].to_vec();
            p.drain(..79);
            pieces32.push(p9_head);
            pieces32.push(vec![h496i]);
            pieces32.push(p);
            pieces32.push(p10);
        } else {
            pieces32.push(p);
        }
    }
    assert_eq!(pieces32.len(), 32);
    let tot32: usize = pieces32.iter().map(|v| v.len()).sum();
    assert_eq!(tot32, 2_988_536_300, "m2_629: unexpected t1b total rows");
    (pieces32, m2_bits_map)
}
