//! Remove the sector control from compute/uncompute pairs in a Code K window.
use super::Row;
use std::collections::HashMap;

fn canonical(mut row: Row) -> Row {
    if row[0] == 13 && row[1] > row[2] { row.swap(1, 2); }
    row
}

fn weight(row: Row) -> usize {
    match row[0] { 6 => 0, 8 => 1, 13 => 3, _ => panic!("Code K window opcode {}", row[0]) }
}

fn operands(row: &Row) -> (&[u16], u16) {
    let arity = match row[0] { 6 => 1, 8 => 2, 13 => 3, _ => unreachable!() };
    (&row[1..arity], row[arity])
}

fn commute(a: &Row, b: &Row) -> bool {
    let (a_controls, a_target) = operands(a);
    let (b_controls, b_target) = operands(b);
    !a_controls.contains(&b_target) && !b_controls.contains(&a_target)
}

fn nested_pairs(rows: &[Row], next: &[usize], span: usize, floor:usize) -> (usize, Vec<usize>) {
    let end = rows.len();
    let mut partner = vec![end; end];
    let mut stops = vec![end];
    let mut score = 0;
    for (i, &j) in next.iter().enumerate() {
        let stop = *stops.last().unwrap();
        if i == stop {
            stops.pop();
        } else if weight(rows[i]) >= floor && j < stop && j - i <= span {
            stops.push(j);
            partner[i] = j;
            partner[j] = i;
            score += 2 * weight(rows[i]);
        }
    }
    (score, partner)
}

fn augment(rows: &[Row], next: &[usize], partner: &mut [usize], order:impl Iterator<Item=usize>) -> usize {
    let end = rows.len();
    let mut score = 0;
    for i in order {
        if partner[i] != end || weight(rows[i]) == 0 { continue; }
        let mut j = next[i];
        while j < end && j - i <= 4096 {
            if partner[j] == end && (i + 1..j).all(|k| {
                let p = partner[k];
                p == end || (i < p && p < j) || commute(&rows[i], &rows[k])
            }) {
                partner[i] = j;
                partner[j] = i;
                score += 2 * weight(rows[i]);
                break;
            }
            j = next[j];
        }
    }
    score
}

fn plan(rows: &[Row]) -> (usize, Vec<usize>) {
    let end = rows.len();
    let mut last = HashMap::new();
    let mut next = vec![end; end];
    for (i, &row) in rows.iter().enumerate().rev() {
        if let Some(j) = last.insert(canonical(row), i) { next[i] = j; }
    }
    let spans=[128,256,512,768,1024,1536,2048,4096,8192,end];
    let mut best=(0,vec![end;end]);
    for floor in [0,1,3,4] {
        let (mut score,mut partner)=spans.into_iter().map(|span|nested_pairs(rows,&next,span,floor))
            .max_by_key(|p|p.0).unwrap();
        if floor==0{score+=augment(rows,&next,&mut partner,0..end);}
        else{
            let mut order:Vec<_>=(0..end).filter(|&i|next[i]<end && weight(rows[i])>0).collect();
            order.sort_unstable_by_key(|&i|(3-weight(rows[i]),(next[i]-i).ilog2(),i));
            score+=augment(rows,&next,&mut partner,order.into_iter());
        }
        if score>best.0{best=(score,partner);}
    }
    best
}

/// A marked pair brackets matched pairs and possibly crossing endpoints.
/// Only commuting gates may cross. The shortest surviving pair therefore
/// commutes through its interior and cancels. Induction proves identity on
/// the unselected sector, independently in each classical scope.
pub(super) fn unguarded(rows: &[Row]) -> Vec<bool> {
    assert!(rows.iter().all(|r| match r[0] {
        6 => r[2] == u16::MAX && r[3] == u16::MAX,
        8 => r[3] == u16::MAX,
        13 | 15 | 16 => true,
        _ => false,
    }));
    let mut mask = vec![false; rows.len()];
    let mut start = 0;
    let barriers = rows.iter().enumerate().filter_map(|(i, row)| matches!(row[0], 15 | 16).then_some(i));
    for end in barriers.chain(std::iter::once(rows.len())) {
        let chunk = &rows[start..end];
        let (forward_score, forward) = plan(chunk);
        let reverse_rows: Vec<_> = chunk.iter().rev().copied().collect();
        let (reverse_score, reverse) = plan(&reverse_rows);
        let (partner, reversed) = if reverse_score > forward_score { (reverse, true) } else { (forward, false) };
        let chunk = if reversed { &reverse_rows } else { chunk };
        // Check the actual emitted pairing independently of the search order.
        for (i, &j) in partner.iter().enumerate() {
            if j == chunk.len() { continue; }
            assert_eq!(partner[j], i);
            assert_eq!(canonical(chunk[i]), canonical(chunk[j]));
            if i < j {
                for (k, &p) in partner.iter().enumerate().take(j).skip(i + 1) {
                    if p < chunk.len() && (p < i || p > j) {
                        assert!(commute(&chunk[i], &chunk[k]));
                    }
                }
            }
            let offset = if reversed { chunk.len() - 1 - i } else { i };
            mask[start + offset] = true;
        }
        start = end + 1;
    }
    mask
}
