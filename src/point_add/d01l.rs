#![allow(dead_code, unused)]
//! runner 4 (scanport): COPY of work/d01/r5/src/src/point_add/d01.rs + recording (rec, finish_rec); rule unchanged.
//! d01 (g629 d01-9): lane-532 rule at the two scan-I seams, rows-only post-pass on the final stream (docs: work/d01/r5/PASS.md).
//! SEAM: L idle >= GMIN rows after a CCX read while L is a held ladder top (last write CCX(a,b->L) <= KMAX rows back, reads since);
//! close R = CCX(c,L->t); clear K = next CCX(a,b->L); body = rows after the last row in [R,K) naming c or L; frame = body lanes
//! X-flipped an odd number of times in [R,body). Insert HMR(L->m) at the gap start; before R: X(fr) body K body^-1 X(fr) Z_if(L,m).
use super::Row;
const N: u16 = 65535;
pub const LANE: u16 = 532;
pub const GMIN: usize = 1 << 23;
const KMAX: usize = 4096;
pub const BITS: [u16; 2] = [64081, 64080];
pub const ADDED: u64 = 92;
fn names(r: &Row, l: u16) -> bool {
    match r[0] { 13 | 14 => r[1] == l || r[2] == l || r[3] == l, 8 | 9 | 10 | 11 => r[1] == l || r[2] == l, 6 | 7 | 12 => r[1] == l, _ => false }
}
fn target(r: &Row) -> u16 { match r[0] { 13 => r[3], 8 => r[2], 6 | 12 => r[1], _ => N } }
fn lanes(r: &Row) -> Vec<u16> {
    let v: Vec<u16> = match r[0] { 13 | 14 => vec![r[1], r[2], r[3]], 8 | 9 | 10 | 11 => vec![r[1], r[2]], 6 | 7 | 12 => vec![r[1]], _ => vec![] };
    v.into_iter().filter(|&x| x != N).collect()
}
enum Mode { Free, Watch(bool), Gap, Collect(u16) }
pub struct Pass { mode: Mode, buf: Vec<Row>, seams: usize, pos: u64, out: u64, log: Vec<String>, held: bool, lastw: u64, pub rec: Vec<(u64, Row, u64, Vec<Row>)> }
impl Pass {
    pub fn new() -> Self { Pass { mode: Mode::Free, buf: Vec::new(), seams: 0, pos: 0, out: 0, log: Vec::new(), held: false, lastw: 0, rec: Vec::new() } }
    pub fn added(&self) -> u64 { self.out - self.pos }
    fn put(&mut self, r: Row, sink: &mut impl FnMut(Row)) { sink(r); self.out += 1; }
    fn flush(&mut self, sink: &mut impl FnMut(Row)) { let b = std::mem::take(&mut self.buf); for r in b { self.put(r, sink); } }
    pub fn push(&mut self, r: Row, sink: &mut impl FnMut(Row)) {
        let nm = names(&r, LANE);
        if nm && target(&r) == LANE { self.held = r[0] == 13; self.lastw = self.pos; }
        let open = nm && r[0] == 13 && r[3] != LANE && self.held && self.pos - self.lastw <= KMAX as u64;
        match self.mode {
            Mode::Free => { self.put(r, sink); if nm { self.mode = Mode::Watch(open); } }
            Mode::Watch(read) => {
                if nm { self.flush(sink); self.put(r, sink); self.mode = Mode::Watch(open); }
                else {
                    self.buf.push(r);
                    if self.buf.len() >= GMIN {
                        if read {
                            assert!(self.seams < BITS.len(), "d01: more than {} seams", BITS.len());
                            let m = BITS[self.seams];
                            self.log.push(format!("seam {} H {} bit {}", self.seams, self.pos + 1 - GMIN as u64, m));
                            self.put([12, LANE, m, N], sink); self.rec.push((self.pos + 1 - GMIN as u64, [12, LANE, m, N], 0, Vec::new())); self.mode = Mode::Gap;
                        } else { self.mode = Mode::Free; }
                        self.flush(sink);
                    }
                }
            }
            Mode::Gap => {
                if nm {
                    assert!(r[0] == 13 && r[3] != LANE, "d01: seam closing row {} is not a CCX read of lane {}", self.pos, LANE);
                    let c = if r[1] == LANE { r[2] } else { r[1] };
                    self.buf.push(r); self.mode = Mode::Collect(c);
                } else { self.put(r, sink); }
            }
            Mode::Collect(c) => {
                self.buf.push(r);
                if target(&r) == LANE { self.rebuild(c, sink); self.mode = Mode::Watch(false); }
                else { assert!(self.buf.len() < KMAX, "d01: no clear op within {} rows of the seam close", KMAX); }
            }
        }
        self.pos += 1;
    }
    fn rebuild(&mut self, c: u16, sink: &mut impl FnMut(Row)) {
        let b = std::mem::take(&mut self.buf); let k = b.len() - 1; let op = b[k];
        assert!(op[0] == 13 && op[1] != LANE && op[2] != LANE, "d01: clear op is not CCX(a, b -> L): {:?}", op);
        assert!(b.iter().all(|r| r[0] != 15 && r[0] != 16), "d01: scope row between the seam close and the clear op");
        let p = (0..k).rev().find(|&i| names(&b[i], c) || names(&b[i], LANE)).unwrap();
        let body: Vec<Row> = b[p + 1..k].to_vec();
        assert!(!body.is_empty());
        for x in &body {
            assert!(!names(x, LANE) && !names(x, c), "d01: body names L or c");
            assert!(!(matches!(x[0], 6 | 8 | 9) && x[if x[0] == 6 { 2 } else { 3 }] != N), "d01: conditioned row in body");
        }
        let mut bl: Vec<u16> = body.iter().flat_map(lanes).chain([op[1], op[2]]).collect(); bl.sort(); bl.dedup();
        let mut par = std::collections::BTreeMap::<u16, u32>::new();
        let mut pairs = std::collections::HashMap::<Row, u32>::new();
        for x in &b[..=p] {
            let t = target(x);
            if t == N || bl.binary_search(&t).is_err() { continue; }
            if x[0] == 6 && x[2] == N { *par.entry(t).or_default() += 1; }
            else { assert!(matches!(x[0], 13 | 8), "d01: row {:?} writes body lane {} before the body", x, t); *pairs.entry(*x).or_default() += 1; }
        }
        assert!(pairs.values().all(|&n| n % 2 == 0), "d01: unpaired write of a body lane between the seam close and the body");
        let fr: Vec<Row> = par.iter().filter(|(_, &n)| n % 2 == 1).map(|(&l, _)| [6, l, N, N]).collect();
        let m = BITS[self.seams];
        self.log.push(format!("seam {} R {} body {} frame {:?} clear {:?}", self.seams, self.pos + 1 - b.len() as u64, body.len(),
            fr.iter().map(|x| x[1]).collect::<Vec<_>>(), op));
        for x in fr.iter().chain(body.iter()).chain([op].iter()).chain(body.iter().rev()).chain(fr.iter()).copied().collect::<Vec<_>>() { self.put(x, sink); }
        self.put([7, LANE, m, N], sink);
        { let blk: Vec<Row> = fr.iter().chain(body.iter()).chain([op].iter()).chain(body.iter().rev()).chain(fr.iter()).copied().chain([[7, LANE, m, N]]).collect();
          let e = self.rec.last_mut().unwrap(); e.2 = self.pos + 1 - b.len() as u64; e.3 = blk; }
        self.seams += 1;
        for x in b { self.put(x, sink); }
    }
    /// runner 4 (scanport): finish without the final-stream constants; returns per seam (HMR position, HMR row, R position, block)
    pub fn finish_rec(&mut self, sink: &mut impl FnMut(Row)) -> Vec<(u64, Row, u64, Vec<Row>)> {
        assert!(matches!(self.mode, Mode::Free | Mode::Watch(_)), "d01: stream ended inside a seam");
        self.flush(sink); for l in &self.log { eprintln!("d01l: {}", l); }
        eprintln!("d01l: {} seams, rows in {} out {} (+{})", self.seams, self.pos, self.out, self.out - self.pos); self.rec.clone() }
    pub fn finish(&mut self, sink: &mut impl FnMut(Row)) {
        assert!(matches!(self.mode, Mode::Free | Mode::Watch(_)), "d01: stream ended inside a seam");
        self.flush(sink);
        for l in &self.log { eprintln!("d01: {}", l); }
        assert_eq!(self.seams, BITS.len(), "d01: found {} seams, expected {}", self.seams, BITS.len());
        eprintln!("d01: {} seams, rows in {} out {} (+{})", self.seams, self.pos, self.out, self.out - self.pos);
        assert_eq!(self.added(), ADDED);
    }
}
