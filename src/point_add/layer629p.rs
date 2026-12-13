//! In-memory port of `l629p` (final 630 -> 629 packing pass) with tail nonce rewrite.
#![allow(dead_code, unused)]
use super::{nonce_row, TAIL};
type Row = [u16; 4];
const NONE: usize = 65535; const N16: u16 = 65535; const NQ: usize = 1024; const NL: usize = 630; const OVF: u16 = 629;
const ONE: u64 = 0x9e37_79b9_7f4a_7c15;
fn mix(mut z: u64) -> u64 { z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9); z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb); z ^ (z >> 31) }
fn nz(h: u64) -> u64 { if h == 0 || h == ONE { 0x1234_5678_9abc_def1 } else { h } }
fn and(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 { return 0; } if a == ONE { return b; } if b == ONE { return a; } if a == b { return a; }
    let (x, y) = if a < b { (a, b) } else { (b, a) }; nz(mix(mix(x ^ 0x5851f42d4c957f2d) ^ y.rotate_left(17)))
}
struct T { st: Vec<Vec<(u64, u64)>>, stack: Vec<u64>, touched: std::collections::HashMap<u64, Vec<usize>>, nextid: u64, ctr: u64, bits: Vec<u64>,
           premise: bool, zr: [u64; 10] }
impl T {
    fn new(premise: bool) -> T { let mut t = T { st: vec![vec![(0u64, 0u64)]; NQ], stack: vec![0], touched: Default::default(), nextid: 1, ctr: 0, bits: vec![0; 65536], premise, zr: [0; 10] };
        for l in 0..NL { t.upd(l); } t }
    fn fresh(&mut self) -> u64 { self.ctr += 1; nz(mix(self.ctr ^ 0xd1b5_4a32_d192_ed03)) }
    fn val(&self, l: usize) -> u64 { self.st[l].last().unwrap().1 }
    fn upd(&mut self, l: usize) { if l >= NL { return; } let (w, b) = (l / 64, 1u64 << (l % 64));
        if self.st[l].iter().all(|e| e.1 == 0) { self.zr[w] |= b } else { self.zr[w] &= !b } }
    fn rfree(&self, l: usize) -> bool { self.zr[l / 64] >> (l % 64) & 1 == 1 }
    fn set(&mut self, l: usize, h: u64) {
        let cur = *self.stack.last().unwrap(); let e = self.st[l].last_mut().unwrap();
        if e.0 == cur { e.1 = h; } else { self.st[l].push((cur, h)); self.touched.entry(cur).or_default().push(l); }
        let n = self.st[l].len(); if n >= 2 && self.st[l][n - 1].0 == cur && self.st[l][n - 2].1 == h { self.st[l].pop(); }
        self.upd(l);
    }
    fn bit(&mut self, b: usize) -> u64 { if b == NONE { return ONE; } if self.bits[b] == 0 { self.bits[b] = self.fresh(); } self.bits[b] }
    fn wbit(&mut self, b: usize) { if b != NONE && b < self.bits.len() { let f = self.fresh(); self.bits[b] = f; } }
    fn step(&mut self, r: &Row) {
        let (k, x, y, z) = (r[0] as usize, r[1] as usize, r[2] as usize, r[3] as usize);
        match k {
            1 | 18 | 0 | 17 => {}
            2 => { if y < NQ { let f = self.fresh(); self.st[y] = vec![(0, f)]; self.upd(y); } }
            3 | 4 | 5 => self.wbit(x),
            6 => { let c = self.bit(y); let h = self.val(x) ^ c; self.set(x, h); }
            7 | 9 => {}
            8 => { let c = if z == NONE { self.val(x) } else { let b = self.bit(z); and(b, self.val(x)) }; let h = self.val(y) ^ c; self.set(y, h); }
            12 => { self.set(x, 0); self.wbit(y); }
            13 => { let h = self.val(z) ^ and(self.val(x), self.val(y)); self.set(z, h); }
            15 => { let p = *self.stack.last().unwrap(); if self.premise && x == 768 { self.stack.push(p); } else { let id = self.nextid; self.nextid += 1; self.stack.push(id); } }
            16 => {
                let s = self.stack.pop().unwrap(); let p = *self.stack.last().unwrap(); if s == p { return; }
                let mut ls = self.touched.remove(&s).unwrap_or_default(); ls.sort_unstable(); ls.dedup();
                for l in ls {
                    let n = self.st[l].len(); if n == 0 || self.st[l][n - 1].0 != s { continue; }
                    let (_, hin) = self.st[l].pop().unwrap(); let hout = self.st[l].last().unwrap().1;
                    let m = if hin == hout { hin } else { nz(mix(mix(s ^ 0x6a09_e667_f3bc_c909) ^ hin.rotate_left(7) ^ hout.rotate_left(29))) };
                    let e = self.st[l].last_mut().unwrap();
                    if e.0 == p { e.1 = m; } else if m != hout { self.st[l].push((p, m)); self.touched.entry(p).or_default().push(l); }
                    self.upd(l);
                }
            }
            _ => panic!("kind {} not expected in a final stream", k),
        }
    }
    fn sig(&self, l: usize) -> u64 { let mut h = 0x243f_6a88_85a3_08d3u64; for e in &self.st[l] { if e.1 == 0 && e.0 == 0 && self.st[l].len() == 1 { return 0; } h = mix(h ^ e.0.wrapping_mul(0x9e37) ^ mix(e.1)); } h }
}
/// qubit field indices of a row (base mod.rs `qubits`, plus kind 2's qubit in field 2)
fn qf(k: u16) -> &'static [usize] { match k { 13 => &[1, 2, 3], 8 | 9 => &[1, 2], 6 | 7 | 12 => &[1], 2 => &[2], _ => &[] } }
fn named(r: &Row) -> Vec<usize> { qf(r[0]).iter().map(|&i| r[i] as usize).filter(|&m| m != NONE && m < NL).collect() }

#[derive(Default)] struct Stats { rows_in: u64, rows_out: u64, switches: u64, overflow_entries: u64, overflow_rows: u64, vacate: u64, moves: u64, deferred: u64,
    restore_swaps: u64, end_fix: u64, max_slot: u16, ivs: Vec<(u64, u64, u64)> /* (start, end, entries) of overflow */ }
struct Pass { t: T, phys: [u16; NL], hole: usize, over: usize, last: Vec<u64>, guards: Vec<u16>, premise: bool, st: Stats, ins: Vec<u64> }
impl Pass {
    fn new(premise: bool) -> Pass { let phys = std::array::from_fn(|i| if i == 629 { N16 } else { i as u16 });
        Pass { t: T::new(premise), phys, hole: 629, over: NONE, last: vec![0; NL], guards: Vec::new(), premise, st: Stats::default(), ins: Vec::new() } }
    fn emit(&mut self, r: Row, sink: &mut dyn FnMut(Row), inserted: bool) {
        for &i in qf(r[0]) { let q = r[i]; assert!(q != N16 && q <= OVF, "slot {} out of range", q); if q > self.st.max_slot { self.st.max_slot = q; } }
        if inserted { self.ins.push(self.st.rows_out); } self.st.rows_out += 1; sink(r);
    }
    /// a 2-CX move is unconditional on every valid shot iff every open guard is bit 768 under the premise (or none is open)
    fn uncond(&self) -> bool { self.guards.iter().all(|&g| self.premise && g == 768) }
    fn best(&self, nm: &[usize]) -> usize {
        let mut best = NONE; let mut bl = u64::MAX;
        for w in 0..10 { let mut m = self.t.zr[w]; while m != 0 { let b = m.trailing_zeros() as usize; m &= m - 1; let l = w * 64 + b;
            if l < NL && !nm.contains(&l) && self.last[l] < bl { bl = self.last[l]; best = l; } } }
        best
    }
    /// overflow mode: try to give slot 629 back
    fn resolve(&mut self, nm: &[usize], pos: u64, sink: &mut dyn FnMut(Row)) {
        let b = self.best(nm); if b == NONE { return; }
        if b == self.over { self.phys[b] = N16; self.st.vacate += 1; }
        else if self.uncond() {
            let s = self.phys[b]; let o = self.over;
            self.emit([8, OVF, s, N16], sink, true); self.emit([8, s, OVF, N16], sink, true);
            self.phys[o] = s; self.phys[b] = N16; self.st.moves += 1;
        } else { self.st.deferred += 1; return; }
        self.hole = b; self.over = NONE; self.st.ivs.last_mut().unwrap().1 = pos;
    }
    fn row(&mut self, mut r: Row, pos: u64, sink: &mut dyn FnMut(Row)) {
        let nm = named(&r);
        if self.hole == NONE { self.st.overflow_rows += 1; self.resolve(&nm, pos, sink); }
        if self.hole != NONE && nm.contains(&self.hole) {
            let b = self.best(&nm);
            if b != NONE { let s = self.phys[b]; self.phys[self.hole] = s; self.phys[b] = N16; self.hole = b; self.st.switches += 1; }
            else { self.phys[self.hole] = OVF; self.over = self.hole; self.hole = NONE; self.st.overflow_entries += 1; self.st.overflow_rows += 1;
                   self.st.ivs.push((pos, u64::MAX, 0)); }
        }
        let inr = r;
        for &i in qf(r[0]) { let q = r[i] as usize; assert!(q < NL, "lane {} >= 630 at row {}", q, pos); let p = self.phys[q]; assert!(p != N16, "hole named at {}", pos); r[i] = p; }
        match r[0] { 15 => self.guards.push(r[1]), 16 => { self.guards.pop().unwrap(); } _ => {} }
        for &l in &nm { self.last[l] = pos; }
        self.t.step(&inr); self.st.rows_in += 1;
        self.emit(r, sink, false);
    }
    fn finish(&mut self, tail: Vec<Row>, pos: u64, sink: &mut dyn FnMut(Row)) {
        assert!(self.guards.is_empty(), "open guards at the end of the body");
        if self.hole == NONE { self.resolve(&[], pos, sink); }
        if self.hole != NONE && self.hole < 512 {
            let mut m = NONE; for l in 512..NL { if self.t.rfree(l) && self.phys[l] != N16 { m = l; break; } }
            assert!(m != NONE, "hole is output lane {} and no free lane >= 512 at the end", self.hole);
            self.phys[self.hole] = self.phys[m]; self.phys[m] = N16; self.hole = m; self.st.end_fix += 1;
        }
        let mut owner = [NONE; NL];
        for (l, &p) in self.phys.iter().enumerate() { if p != N16 { owner[p as usize] = l; } }
        for l in 0..512u16 {
            let a = self.phys[l as usize]; if a == l { continue; }
            let m = owner[l as usize]; assert!(m != NONE, "slot {} unowned at restore", l);
            self.emit([8, a, l, N16], sink, true); self.emit([8, l, a, N16], sink, true); self.emit([8, a, l, N16], sink, true);
            self.phys[m] = a; owner[a as usize] = m; self.phys[l as usize] = l; owner[l as usize] = l as usize; self.st.restore_swaps += 1;
        }
        for mut r in tail {
            for &i in qf(r[0]) { let q = r[i] as usize; let p = self.phys[q]; assert!(p != N16 && (q >= 512 || p as usize == q)); r[i] = p; }
            self.t.step(&r); self.st.rows_in += 1; self.emit(r, sink, false);
        }
    }
}
fn run_pass<I: Iterator<Item = Row>>(src: I, premise: bool, sink: &mut dyn FnMut(Row)) -> Pass {
    let mut p = Pass::new(premise); let mut ring: std::collections::VecDeque<Row> = Default::default(); let mut pos = 0u64; let t0 = std::time::Instant::now();
    for r in src { ring.push_back(r); if ring.len() > 96 { let x = ring.pop_front().unwrap(); p.row(x, pos, sink); pos += 1;
        if pos % 200_000_000 == 0 { eprintln!("{} rows {:?} switches {} overflow rows {} moves {}", pos, t0.elapsed(), p.st.switches, p.st.overflow_rows, p.st.moves); } } }
    let tail: Vec<Row> = ring.into_iter().collect(); assert_eq!(tail.len(), 96, "stream shorter than the 96-row tail");
    p.finish(tail, pos, sink); p
}

pub fn stream_final(
    closed_pieces: Vec<Vec<Row>>,
    final_nonce: u64,
    mut sink: impl FnMut(Row),
) {
    let mut ring: std::collections::VecDeque<Row> = std::collections::VecDeque::with_capacity(TAIL + 1);
    let mut emitted = 0usize;
    let src = closed_pieces.into_iter().flat_map(|p| p.into_iter());
    let pass = run_pass(src, true, &mut |r| {
        ring.push_back(r);
        if ring.len() > TAIL {
            sink(ring.pop_front().unwrap());
            emitted += 1;
        }
    });
    assert_eq!(ring.len(), TAIL, "layer629p: output shorter than TAIL");
    ring.clear();
    for j in 0..TAIL {
        sink(nonce_row(j, final_nonce));
        emitted += 1;
    }
    assert!(pass.st.max_slot < 629, "layer629p: max_slot {} >= 629", pass.st.max_slot);
    assert_eq!(pass.st.overflow_entries, 0, "layer629p: overflow_entries != 0");
    assert_eq!(pass.st.overflow_rows, 0, "layer629p: overflow_rows != 0");
    assert_eq!(emitted, 2_971_799_442, "layer629p: unexpected total emitted rows");
    eprintln!(
        "[layer629p] done rows_in={} rows_out={} max_slot={} switches={} restore_swaps={}",
        pass.st.rows_in, emitted, pass.st.max_slot, pass.st.switches, pass.st.restore_swaps
    );
}
