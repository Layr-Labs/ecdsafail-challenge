//! Replace borrowed-wire MCX ladders using wires that are provably zero on this branch.
use super::{ccx, cx, emit_ladder, x, Atom, Controls, Ladder, Row, NONE};
use super::super::values::Values;

#[derive(Default)]
pub struct Counts {
    pub ladders: u64,
    pub replaced: u64,
    pub saved: u64,
}

pub struct Clean {
    facts: Values,
    decoder: Ladder,
    rows: Vec<Row>,
    size: usize,
    ports_closed: bool,
    pub max_q_cap: u16,
    pub counts: Counts,
}

fn dirty_cost(n: usize) -> usize {
    match n { 0 | 1 => 0, 2 => 1, _ => 4 * (n - 2) }
}

impl Clean {
    pub fn new(width: usize, size: usize) -> Self {
        Self {
            facts: Values::new(width), decoder: Ladder::new(width, size),
            rows: Vec::with_capacity(size), size, ports_closed: false,
            max_q_cap: width as u16, counts: Counts::default(),
        }
    }

    pub fn new_declared(width: usize, size: usize, declared: &[usize]) -> Self {
        let mut s = Self::new(width, size);
        for &q in declared {
            if q < width {
                s.facts.unknown(q);
            }
        }
        s
    }

    pub fn block(&mut self, src: &[Row], out: &mut Vec<Row>) {
        out.clear();
        for &r in src {
            self.rows.push(r);
            if self.rows.len() == self.size {
                self.flush(&mut |x| out.push(x));
            }
        }
        self.flush(&mut |x| out.push(x));
    }

    fn observe(&mut self, [kind,a,b,c]: Row) {
        let f = &mut self.facts;
        match kind {
            2 => {
                if (b as usize) < f.wire.len() {
                    f.unknown(b as usize);
                }
            }
            6 if b==NONE => f.set(a as usize, f.wire[a as usize]^1),
            6 => f.unknown(a as usize),
            8 if c==NONE => {
                let v = f.sum(f.wire[a as usize], f.wire[b as usize]);
                f.set(b as usize, v);
            }
            8 => f.unknown(b as usize),
            12 => f.set(a as usize, 0),
            13 => {
                let v = f.product(f.wire[a as usize], f.wire[b as usize]);
                let out = f.sum(v, f.wire[c as usize]);
                f.set(c as usize, out);
            }
            15 => f.enter(),
            16 => f.leave(),
            1|3..=5|7|9|18 => (),
            _ => panic!("unsupported compact row {kind}"),
        }
    }

    fn replace(&mut self, node: &Atom, emit: &mut impl FnMut(Row)) -> bool {
        let Controls::Ladder { sites, dirty } = &node.controls else { return false; };
        self.counts.ladders += 1;
        let n = sites.len();
        let target = node.target;
        let old = node.cost();
        let mut product = 1;
        for &q in sites { product = self.facts.product(product, self.facts.wire[q as usize]); }
        let mut saved = 0;
        if product <= 1 {
            if product==1 { emit(x(target)); }
            saved = old;
        } else if let Some((w, inv)) = self.facts.alias(product, target).filter(|&(_, inv)| 1 + usize::from(inv) < old) {
            emit(cx(w, target));
            if inv { emit(x(target)); }
            saved = old - (1 + usize::from(inv));
        } else {
            let mut zero = Vec::with_capacity(n.saturating_sub(2));
            if n>2 {
                'words: for (i,&word) in self.facts.zero.iter().enumerate() {
                    let mut bits = word;
                    while bits!=0 {
                        let q = (64*i+bits.trailing_zeros() as usize) as u16;
                        bits &= bits-1;
                        if q < self.max_q_cap && q != target && sites.binary_search(&q).is_err() {
                            zero.push(q);
                            if zero.len()==n-2 { break 'words; }
                        }
                    }
                }
            }
            let k = zero.len();
            if k >= 1 && n >= k + 4 && (2 * n - 3) < old {
                // Scarce clean ancillas (`1 <= k <= n - 4`): peel `k - 1` clean wires (0 X), then
                // Khattar-Gidney on `zero[0]` -> exact `2n - 3` CCX (`<= 0.33 op/T` vs partial clean, strictly fewer ops than `old`!).
                let peel = k - 1;
                if peel > 0 {
                    emit(ccx(sites[0], sites[1], zero[1]));
                    for i in 1..peel {
                        emit(ccx(zero[i], sites[i + 1], zero[i + 1]));
                    }
                }
                let k_rem = n - peel;
                let (ops, rest) = crate::point_add::walkscan_vm::kg_schedule(k_rem);
                let mut ln = Vec::with_capacity(k_rem + 1);
                ln.push(zero[0]);
                if peel > 0 {
                    ln.push(zero[peel]);
                    ln.extend_from_slice(&sites[peel + 1..]);
                } else {
                    ln.extend_from_slice(sites);
                }
                for &(t, a, b) in ops.iter() {
                    emit(ccx(ln[a], ln[b], ln[t]));
                    if t != 0 { emit(x(ln[t])); }
                }
                emit(ccx(ln[rest.0], ln[rest.1], target));
                for &(t, a, b) in ops.iter().rev() {
                    if t != 0 { emit(x(ln[t])); }
                    emit(ccx(ln[a], ln[b], ln[t]));
                }
                if peel > 0 {
                    for i in (1..peel).rev() {
                        emit(ccx(zero[i], sites[i + 1], zero[i + 1]));
                    }
                    emit(ccx(sites[0], sites[1], zero[1]));
                }
                saved = old - (2 * n - 3);
            } else {
                // Make k clean prefix products, leaving n-k controls for the ordinary dirty ladder.
                let cost = 2*k+dirty_cost(n-k);
                if cost<old {
                    let mut first = sites[0];
                    for (i,&aux) in zero.iter().enumerate() {
                        emit(ccx(first,sites[i+1],aux));
                        first = aux;
                    }
                    let rest: Vec<_> = std::iter::once(first).chain(sites[k+1..].iter().copied()).collect();
                    let borrowed: Vec<_> = dirty.iter().copied().filter(|q| !zero.contains(q)).collect();
                    assert!(borrowed.len()>=rest.len().saturating_sub(2));
                    match rest.as_slice() {
                        [a] => emit(cx(*a,target)),
                        _ => emit_ladder(&rest,target,&borrowed,emit),
                    }
                    for i in (0..k).rev() {
                        let a = if i==0 {sites[0]} else {zero[i-1]};
                        emit(ccx(a,sites[i+1],zero[i]));
                    }
                    saved = old-cost;
                }
            }
        }
        // The decoded ladder changes only the target irrespective of the chosen implementation.
        let out = self.facts.sum(self.facts.wire[target as usize],product);
        self.facts.set(target as usize,out);
        self.counts.replaced += u64::from(saved!=0);
        self.counts.saved += saved as u64;
        saved!=0
    }

    fn flush(&mut self, emit: &mut impl FnMut(Row)) {
        if self.rows.is_empty() { return; }
        let mut rows = std::mem::take(&mut self.rows);
        if !rows.windows(4).any(|s| s.iter().all(|r| r[0] == 13)) {
            for &r in &rows {
                self.observe(r);
                emit(r);
            }
            rows.clear();
            self.rows = rows;
            return;
        }
        for node in self.decoder.lift(&rows) {
            if let Controls::Ladder {..} = node.controls {
                if !self.replace(&node, emit) {
                    for &r in &rows[node.start..node.end] { emit(r); }
                }
            } else {
                let r = rows[node.start];
                self.observe(r);
                emit(r);
            }
        }
        rows.clear();
        self.rows=rows;
    }

    pub fn push(&mut self, r: Row, emit: &mut impl FnMut(Row)) {
        match r[0] {
            2 => assert!(!self.ports_closed, "late input declaration"),
            1 | 18 => (),
            _ => self.ports_closed = true,
        }
        self.rows.push(r);
        if self.rows.len()==self.size { self.flush(emit); }
    }
    pub fn finish(&mut self, emit: &mut impl FnMut(Row)) {
        self.flush(emit);
        self.facts.finish();
    }
}
