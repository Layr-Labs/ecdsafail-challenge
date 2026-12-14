//! 638-qubit point addition: the walks, sign fixes, U rebuilds and point operations of the 646-qubit submission (af4f0042),
//! with its two field multiplications replaced by multiply / divide blocks and eight erase-and-rebuild scans that free lanes.
//! The op list is assembled out of order, straight into its final positions:
//!   * his records: the gate IR blocks our ranges need + his copy schedule, executed against the op list itself;
//!   * our multiply / divide blocks and small glue pieces: gate-record streams;
//!   * our scans: a trace of generator calls, expanded by `scan`.
//! Every record carries logical qubit ids (646 of them); each stretch of the output has one fixed id -> lane map (638 lanes).
use crate::circuit::{BitId, Op, OperationType, QubitId, RegisterId, NO_BIT};
mod cl;
mod gir;
mod lzma;
mod plan;
mod rns;
mod scan;
mod vm;
mod walkscan_vm;
mod walkscan_rns;
mod walkgen;
mod walkpack;
mod unroll;
mod unrollpack;
pub mod post_pass;
pub mod patch;
pub mod cuts;
pub mod cuts_walks;
pub mod cuts_big4_wire;
pub mod cuts_628_wire;
pub mod cuts_627_wire;
pub mod cuts_walkscans_e18;
pub mod cuts_walkscans_e19;
pub mod div_p0b_628;
pub mod cuts_scans;
pub mod cuts_compact;
pub mod algebra;
pub mod row_a_post;
mod e0;
mod f18;
mod fp17;
mod e1;
mod e5;

pub type Row = [u16; 4];
const NONE: u16 = u16::MAX;
/// number of leading fields of a record that are qubits
#[inline] fn qubits(kind: u16) -> usize { match kind { 13 => 3, 8 | 9 => 2, 6 | 7 | 12 => 1, _ => 0 } }
fn optional_bit(x: u16) -> BitId { if x == NONE { NO_BIT } else { BitId(x as u64) } }
pub fn row_to_op([kind, a, b, c]: Row) -> Op {
    use OperationType::*;
    let qa = QubitId(a as u64); let qb = QubitId(b as u64); let mut op = Op::empty();
    op.kind = match kind {
        1 => { op.r_target = RegisterId(a as u64); Register }
        2 => { op.r_target = RegisterId(a as u64); op.q_target = qb; AppendToRegister }
        18 => { op.r_target = RegisterId(a as u64); op.c_target = BitId(b as u64); AppendToRegister }
        3 | 4 | 5 => { op.c_target = BitId(a as u64); op.c_condition = optional_bit(b); if kind == 3 { BitInvert } else if kind == 4 { BitStore0 } else { BitStore1 } }
        6 | 7 => { op.q_target = qa; op.c_condition = optional_bit(b); if kind == 6 { X } else { Z } }
        8 | 9 => { op.q_control1 = qa; op.q_target = qb; op.c_condition = optional_bit(c); if kind == 8 { CX } else { CZ } }
        12 => { op.q_target = qa; op.c_target = optional_bit(b); Hmr }
        13 => { op.q_control2 = qa; op.q_control1 = qb; op.q_target = QubitId(c as u64); CCX }
        15 => { op.c_condition = BitId(a as u64); PushCondition }
        16 => PopCondition,
        _ => panic!("gate record kind {}", kind),
    };
    op
}
pub fn op_to_row(o: &Op) -> Row {
    use OperationType::*;
    let bit = |x: BitId| if x == NO_BIT { NONE } else { x.0 as u16 }; let mut r = [o.kind as u16, NONE, NONE, NONE];
    match o.kind {
        Register => r[1] = o.r_target.0 as u16,
        AppendToRegister => { r[1] = o.r_target.0 as u16; if o.c_target != NO_BIT { r[0] = 18; r[2] = bit(o.c_target); } else { r[2] = o.q_target.0 as u16; } }
        BitInvert | BitStore0 | BitStore1 => { r[1] = bit(o.c_target); r[2] = bit(o.c_condition); }
        X | Z => { r[1] = o.q_target.0 as u16; r[2] = bit(o.c_condition); }
        CX | CZ => { r[1] = o.q_control1.0 as u16; r[2] = o.q_target.0 as u16; r[3] = bit(o.c_condition); }
        CCX => { r[1] = o.q_control2.0 as u16; r[2] = o.q_control1.0 as u16; r[3] = o.q_target.0 as u16; }
        Hmr => { r[1] = o.q_target.0 as u16; r[2] = bit(o.c_target); }
        PushCondition => r[1] = bit(o.c_condition), PopCondition => (), _ => panic!("op kind"),
    }
    r
}
/// one cell of the output: the real build stores `Op`; tests store the 8-byte record
pub trait Slot: Copy { fn empty() -> Self; fn is_empty(&self) -> bool; fn from_row(r: Row) -> Self; fn to_row(&self) -> Row; }
impl Slot for Op { fn empty() -> Self { Op::empty() } fn is_empty(&self) -> bool { self.kind == OperationType::Neg } fn from_row(r: Row) -> Self { row_to_op(r) } fn to_row(&self) -> Row { op_to_row(self) } }
impl Slot for Row { fn empty() -> Self { [0; 4] } fn is_empty(&self) -> bool { self[0] == 0 } fn from_row(r: Row) -> Self { r } fn to_row(&self) -> Row { *self } }

// ---- tables (pack.lzma)
struct Seg { end: u64, map: Vec<u16>, inv: Vec<u16> }
struct HisPiece { from: u64, to: u64, out: u64, sub: Vec<(u16, u16)>, seg: usize }
struct Item { out: u64, n: u64, block0: usize, blocks: usize, wm: usize }
pub struct ScanPiece { pub out: u64, pub end: u64, pub bit0: u32 }
pub struct Pack { pub records: u64, segs: Vec<Seg>, his: Vec<HisPiece>, items: Vec<Item>, wire_maps: Vec<Vec<u16>>, pub scans: Vec<ScanPiece>, wmr: Vec<(u64, usize)>, ins: Vec<Ins> }
/// one inserted row of a placed piece (an item or a scan): emitted before the piece's record at `off` (record index in the piece's own record list
/// before region replacement) or, when `reg` > 0, before generated record `off` of walkpack region `reg - 1`; the row is in the piece's own id space
/// (wire space for items: before wire map and lane map); the pack's piece lengths include the inserted rows
pub struct Ins { scan: bool, piece: usize, reg: u32, off: u64, row: Row }
const RANGES: usize = u32::MAX as usize; // item.wm == RANGES: the wire map changes along the item (table wmr: first output position, wire map number + 1; 0 = identity)
struct Rd<'a> { d: &'a [u8], p: usize }
impl Rd<'_> { fn u16(&mut self) -> u16 { let v = u16::from_le_bytes(self.d[self.p..self.p + 2].try_into().unwrap()); self.p += 2; v }
    fn u32(&mut self) -> u32 { let v = u32::from_le_bytes(self.d[self.p..self.p + 4].try_into().unwrap()); self.p += 4; v }
    fn u64(&mut self) -> u64 { let v = u64::from_le_bytes(self.d[self.p..self.p + 8].try_into().unwrap()); self.p += 8; v } }
impl Pack {
    fn parse(d: &[u8]) -> Pack { assert!(&d[..8] == b"HYBPACK1", "pack tables"); let mut r = Rd { d, p: 8 };
        let records = r.u64(); let _total = r.u64(); let _literals = r.u64();
        let ns = r.u32() as usize; let mut segs = Vec::with_capacity(ns);
        for _ in 0..ns { let end = r.u64(); let map: Vec<u16> = (0..646).map(|_| r.u16()).collect(); let mut inv = vec![NONE; 634];
            for (id, &l) in map.iter().enumerate() { if l != NONE { assert!(inv[l as usize] == NONE, "lane map"); inv[l as usize] = id as u16; } } segs.push(Seg { end, map, inv }); }
        let seg_of = |o: u64| segs.partition_point(|s| s.end <= o);
        let nh = r.u32() as usize; let mut his = Vec::with_capacity(nh);
        for _ in 0..nh { let from = r.u64(); let to = r.u64(); let out = r.u64(); let k = r.u32() as usize; let sub = (0..k).map(|_| { let a = r.u16(); (a, r.u16()) }).collect();
            let seg = seg_of(out); assert!(seg < segs.len() && out + (to - from) <= segs[seg].end, "his piece crosses a segment"); his.push(HisPiece { from, to, out, sub, seg }); }
        let ni = r.u32() as usize; let items = (0..ni).map(|_| { let out = r.u64(); let n = r.u64(); let block0 = r.u32() as usize; let blocks = r.u32() as usize; Item { out, n, block0, blocks, wm: r.u32() as usize } }).collect();
        let nw = r.u32() as usize; let wire_maps = (0..nw).map(|_| (0..1024).map(|_| r.u16()).collect()).collect();
        let nsc = r.u32() as usize; let scans = (0..nsc).map(|_| { let out = r.u64(); let end = r.u64(); ScanPiece { out, end, bit0: r.u32() } }).collect();
        let nr = r.u32() as usize; let wmr = (0..nr).map(|_| { let p = r.u64(); (p, r.u32() as usize) }).collect();
        let ni2 = r.u32() as usize; let ins = (0..ni2).map(|_| { let k = r.u32(); let reg = r.u32(); let off = r.u64(); let row = [r.u16(), r.u16(), r.u16(), r.u16()]; Ins { scan: k >> 31 == 1, piece: (k & 0x7fff_ffff) as usize, reg, off, row } }).collect();
        assert!(r.p == d.len(), "pack tables length");
        Pack { records, segs, his, items, wire_maps, scans, wmr, ins } }
    /// the inserted rows of one piece, in stream order
    fn ins_of(&self, scan: bool, piece: usize) -> &[Ins] { let lo = self.ins.partition_point(|x| (x.scan, x.piece) < (scan, piece)); let hi = self.ins.partition_point(|x| (x.scan, x.piece) <= (scan, piece)); &self.ins[lo..hi] }
    /// the wire map in force at output position `o`; `ri` is the caller's cursor in the range table
    fn map_at(&self, ri: &mut usize, o: u64) -> Option<&Vec<u16>> { while *ri + 1 < self.wmr.len() && self.wmr[*ri + 1].0 <= o { *ri += 1; } if self.wmr[*ri].1 > 0 { Some(&self.wire_maps[self.wmr[*ri].1 - 1]) } else { None } }
    #[inline] fn seg_of(&self, o: u64) -> usize { self.segs.partition_point(|s| s.end <= o) }
    #[inline] fn piece_of(&self, i: u64) -> Option<usize> { let k = self.his.partition_point(|p| p.to <= i); if k < self.his.len() && self.his[k].from <= i { Some(k) } else { None } }
}
#[inline] fn map_lanes(mut row: Row, map: &[u16]) -> Row { for j in 1..=qubits(row[0]) { let l = map[row[j] as usize]; debug_assert!(l != NONE); row[j] = l; } if row[0] == 2 { row[2] = map[row[2] as usize]; } row }

// ---- his records: literal stream + copy schedule
struct Literals { g: gir::Girs, block: usize, start: u64, rows: Vec<Row> }
impl Literals { fn get(&mut self, li: u64) -> Row {
        while li >= self.start + self.rows.len() as u64 { let next = if self.rows.is_empty() && self.block == 0 && self.start == 0 { 0 } else { self.block + 1 };
            assert!(next < self.g.blocks.len(), "his literal stream ran out");
            if !(self.rows.is_empty() && next == 0) { self.start += self.rows.len() as u64; } self.start += self.g.blocks[next].gap; self.block = next; let g = &self.g; g.decode(next, &mut self.rows); }
        assert!(li >= self.start, "his literal record in a dropped block"); self.rows[(li - self.start) as usize] } }
fn his_stream<S: Slot>(pk: &Pack, out: &mut [S]) {
    let plan = plan::Plan::parse(&lzma::decode(include_bytes!("data/plan.lzma")).expect("schedule"));
    let mut lits = Literals { g: gir::Girs::open(include_bytes!("data/his.girs")), block: 0, start: 0, rows: Vec::new() };
    let put = |out: &mut [S], pc: &HisPiece, i: u64, mut row: Row| { if !pc.sub.is_empty() { for j in 1..=qubits(row[0]) { if let Some(&(_, t)) = pc.sub.iter().find(|&&(f, _)| f == row[j]) { row[j] = t; } } }
        out[(pc.out + (i - pc.from)) as usize] = S::from_row(map_lanes(row, &pk.segs[pc.seg].map)); };
    let get = |out: &[S], i: u64| -> Row { let pc = &pk.his[pk.piece_of(i).expect("copy source outside the kept ranges")]; let mut row = out[(pc.out + (i - pc.from)) as usize].to_row(); let inv = &pk.segs[pc.seg].inv;
        for j in 1..=qubits(row[0]) { row[j] = inv[row[j] as usize]; } if row[0] == 2 { row[2] = inv[row[2] as usize]; }
        if !pc.sub.is_empty() { for j in 1..=qubits(row[0]) { if let Some(&(f, _)) = pc.sub.iter().find(|&&(_, t)| t == row[j]) { row[j] = f; } } }
        row };
    let (mut pos, mut lit) = (0u64, 0u64);
    for a in &plan.items { let size = a.size as u64;
        // the kept pieces that meet [pos, pos + size)
        let mut k = pk.his.partition_point(|p| p.to <= pos);
        while k < pk.his.len() && pk.his[k].from < pos + size { let pc = &pk.his[k]; let lo = pc.from.max(pos); let hi = pc.to.min(pos + size);
            match a.mode {
                0 => for i in lo..hi { let row = lits.get(lit + (i - pos)); put(out, pc, i, row); },
                1 => { let m = &plan.maps[a.map]; for i in lo..hi { let row = get(out, a.src as u64 + (i - pos)); put(out, pc, i, m.apply(row)); } }
                _ => { let m = &plan.maps[a.map]; for i in lo..hi { let row = get(out, a.src as u64 - (i - pos)); put(out, pc, i, m.apply(row)); } }
            }
            k += 1; }
        if a.mode == 0 { lit += size; } pos += size; }
}
fn overlaps_hist(lo: u64, hi: u64, hist: &[(usize, usize)]) -> bool {
    hist.iter().any(|&(f, n)| n > 0 && (lo as usize) < f + n && (hi as usize) > f)
}
// ---- our record items (multiply, divide, glue)
fn items<S: Slot>(pk: &Pack, out: &mut [S], hist_filter: Option<&[(usize, usize)]>) {
    let g = gir::Girs::open(include_bytes!("data/blocks.girs")); let mut rows: Vec<Row> = Vec::new();
    for (ii, it) in pk.items.iter().enumerate() {
        if let Some(h) = hist_filter {
            if !overlaps_hist(it.out, it.out + it.n, h) {
                continue;
            }
        }
        let mut o = it.out; let mut seg = pk.seg_of(o); let ranged = it.wm == RANGES; let wm0 = if it.wm > 0 && !ranged { Some(&pk.wire_maps[it.wm - 1]) } else { None };
        let mut ri = if ranged { pk.wmr.partition_point(|x| x.0 <= it.out) - 1 } else { 0 };
        // one output row: wire map (fixed or by range), then segment lane map
        let mut put = |r: Row| { let mut row = r; let wm = if ranged { pk.map_at(&mut ri, o) } else { wm0 };
            if let Some(w) = wm { for j in 1..=qubits(row[0]) { row[j] = w[row[j] as usize]; } }
            while o >= pk.segs[seg].end { seg += 1; } out[o as usize] = S::from_row(map_lanes(row, &pk.segs[seg].map)); o += 1; };
        // inserts due before (reg, off)
        let ins = pk.ins_of(false, ii); let mut ip = 0usize;
        let mut due = |put: &mut dyn FnMut(Row), reg: u32, off: u64| { while ip < ins.len() && ins[ip].reg == reg && ins[ip].off == off { put(ins[ip].row); ip += 1; } };
        // walk regions (walkpack.rs): the records [start, end) of the raw item are replaced by the generated ones
        let mut regs = walkpack::regions(ii).peekable(); let mut idx = 0u64;
        if unrollpack::applies(ii) { // unrolled block (unroll.rs): decode the whole raw item, transform it; insert offsets (region 0) count the UNROLLED records
            assert!(regs.peek().is_none(), "item {} is both unrolled and walk-packed", ii);
            let mut raw: Vec<Row> = Vec::new(); for b in it.block0..it.block0 + it.blocks { g.decode(b, &mut rows); raw.extend_from_slice(&rows); }
            for r in unrollpack::transform(ii, raw) { due(&mut put, 0, idx); put(r); idx += 1; } }
        else { for b in it.block0..it.block0 + it.blocks { g.decode(b, &mut rows);
            for &r in rows.iter() {
                match regs.peek().copied() { Some((k, rg)) if idx >= rg.start => { if idx == rg.start { due(&mut put, 0, idx); let mut j = 0u64; walkpack::emit(rg, &mut |row| { due(&mut put, k as u32 + 1, j); put(row); j += 1; }); } if idx + 1 == rg.end { regs.next(); } } _ => { due(&mut put, 0, idx); put(r) } }
                idx += 1; } } }
        due(&mut put, 0, idx); assert!(ip == ins.len(), "item {} inserts not placed", ii);
        assert!(o == it.out + it.n, "item length"); }
}
// ---- our scans: trace -> records (in stream order: the classical layer's bit allocators carry over)
fn scans<S: Slot>(pk: &Pack, out: &mut [S], hist_filter: Option<&[(usize, usize)]>) {
    let data: &[u8] = include_bytes!("data/scans.trc"); assert!(&data[..8] == b"SCANS1\0\0", "scan traces");
    let n = u32::from_le_bytes(data[8..12].try_into().unwrap()) as usize; assert!(n == pk.scans.len(), "scan count"); let mut at = 12 + 4 * n; let mut cls = scan::Classical::new();
    for (i, sp) in pk.scans.iter().enumerate() { let len = u32::from_le_bytes(data[12 + 4 * i..16 + 4 * i].try_into().unwrap()) as usize; let trace = lzma::decode(&data[at..at + len]).expect("scan trace"); at += len;
        let seg = pk.seg_of(sp.out); assert!(sp.end <= pk.segs[seg].end, "scan crosses a segment"); let map = &pk.segs[seg].map; let (mut o, end) = (sp.out as usize, sp.end as usize); let mut over = 0u64;
        let keep = hist_filter.map_or(true, |h| overlaps_hist(sp.out, sp.end, h));
        // a scan is ranged when the range table has a row at its first position (the rows apply to its ids)
        let k0 = pk.wmr.partition_point(|x| x.0 < sp.out); let ranged = k0 < pk.wmr.len() && pk.wmr[k0].0 == sp.out; let mut ri = k0;
        let ins = pk.ins_of(true, i); let mut ip = 0usize; let mut cnt = 0u64;
        let mut emit = |row: Row| { if o < end { if keep { let mut row = row; if ranged { if let Some(w) = pk.map_at(&mut ri, o as u64) { for j in 1..=qubits(row[0]) { row[j] = w[row[j] as usize]; } } }
            out[o] = S::from_row(map_lanes(row, map)); } o += 1; } else { over += 1; } };
        { let mut put = |row: Row| { while ip < ins.len() && ins[ip].off == cnt { emit(ins[ip].row); ip += 1; } emit(row); cnt += 1; }; scan::run(&trace, sp.bit0, &mut cls, &mut put, KG_ZERO[i]); }
        while ip < ins.len() && ins[ip].off == cnt { emit(ins[ip].row); ip += 1; }
        assert!(ip == ins.len(), "scan {} inserts not placed", i); assert!(o == end && over == 0, "scan {} length", i); }
}
/// per scan (order B D F I B' D' F' I'): local lane that is 0 at every hit-test MCX (the sweep adders' own clean carry-in lane c0), -1 = old borrowed-lane form.
/// Lever switch: all -1 = the emission of the tree without the lever (other lane's build-636y; Khattar-Gidney MCX in vm.rs)
const KG_ZERO: [i32; 8] = [249, 228, 235, -1, 214, 231, 230, -1];   // 634 traces (carry-in id of each trace from this tree's adder log, measured zero at every hit test on three panels): B CODEX composed-634, D 17 bits pool 250, F 18 ladder, B prime CODEX bp634-alt, D prime 19 ladder, F prime 16 (all on 634 lanes)
/// Fiat-Shamir nonce: the op list ends with 96 X gates, in pairs on qubit 0 or qubit 1 (each pair is the identity); pair j
/// acts on qubit (NONCE >> j) & 1.  The nonce changes the evaluator's shot seed and nothing else.
const NONCE: u64 = 1;
pub const TAIL: usize = 96;
pub fn nonce_row(i: usize, nonce: u64) -> Row { [6, ((nonce >> (i / 2)) & 1) as u16, NONE, NONE] }
// ---- peephole pass over the assembled op list: an X / CX / CCX that meets an identical earlier one cancels with it, provided
// every op in between that shares a qubit with it commutes with it (two such gates commute when neither one's target is a
// control of the other), both carry the same classical condition (bit unchanged in between) and sit in the same condition
// scope.  Per qubit the last DEPTH surviving ops are remembered; measurements and phase gates are barriers on their qubits.
const DEPTH: usize = 128;
#[derive(Clone, Copy)]
struct Seen { idx: u32, sig: u64, cver: u32, scope: u32, target: bool, live: bool }
struct Ring { e: [Seen; DEPTH], head: usize, len: usize }
impl Ring {
    fn push(&mut self, s: Seen) { if self.len == DEPTH { self.head = (self.head + 1) % DEPTH; self.len -= 1; } self.e[(self.head + self.len) % DEPTH] = s; self.len += 1; }
    /// k = 0 is the most recent entry
    #[inline] fn at(&self, k: usize) -> &Seen { &self.e[(self.head + self.len - 1 - k) % DEPTH] }
    fn kill(&mut self, idx: u32) { for k in 0..self.len { let j = (self.head + self.len - 1 - k) % DEPTH; if self.e[j].live && self.e[j].idx == idx { self.e[j].live = false; return; } } }
}
/// cancels pairs inside out[..n], compacts, and returns the new length
fn peephole<S: Slot>(out: &mut [S], n: usize) -> usize {
    peephole_with_depth(out, n, 0)
}
/// Depth-aware peephole for streaming chunks that enter inside `entry_depth` open condition scopes
/// (e.g. `entry_depth == 1` for the body inside `Patch(0)[23_347_006] PushCondition(b768)`).
/// Guarantees an unmatched `PopCondition` (kind 16) always transitions to a distinct scope ID.
pub(crate) fn peephole_with_depth<S: Slot>(out: &mut [S], n: usize, entry_depth: usize) -> usize {
    let none = Seen { idx: 0, sig: 0, cver: 0, scope: 0, target: false, live: false };
    let mut rings: Vec<Ring> = (0..640).map(|_| Ring { e: [none; DEPTH], head: 0, len: 0 }).collect();
    let mut ver = vec![0u32; 65536];
    let mut scopes: Vec<u32> = (0..entry_depth as u32).collect();
    let mut scope: u32 = entry_depth as u32;
    let mut next_scope: u32 = scope + 1;
    for i in 0..n { let [k, x, y, z] = out[i].to_row();
        match k {
            3 | 4 | 5 => ver[x as usize] = ver[x as usize].wrapping_add(1),
            15 => { scopes.push(scope); scope = next_scope; next_scope += 1; }
            16 => scope = scopes.pop().unwrap_or_else(|| { let s = next_scope; next_scope += 1; s }),
            12 | 7 | 9 => { if k == 12 && y != NONE { ver[y as usize] = ver[y as usize].wrapping_add(1); }
                let b = Seen { idx: i as u32, sig: u64::MAX, cver: 0, scope: 0, target: true, live: true }; rings[x as usize].push(b); if k == 9 { rings[y as usize].push(b); } }
            6 | 8 | 13 => { let (t, cs, cond): (u16, [u16; 2], u16) = match k { 13 => (z, [x, y], NONE), 8 => (y, [x, NONE], z), _ => (x, [NONE, NONE], y) };
                let sig = ((k as u64) << 48) | ((x as u64) << 32) | ((y as u64) << 16) | z as u64; let cver = if cond != NONE { ver[cond as usize] } else { 0 };
                // the twin on the target's ring, with only commuting (target-type) ops after it
                let mut twin: Option<u32> = None; { let r = &rings[t as usize]; for q in 0..r.len { let o = r.at(q); if !o.live { continue; } if o.sig == sig && o.cver == cver && o.scope == scope && o.target { twin = Some(o.idx); break; } if !o.target || o.sig == u64::MAX { break; } } }
                let mut ok = twin.is_some();
                if let Some(p) = twin { for &c in &cs { if c == NONE { continue; } let r = &rings[c as usize]; let mut found = false; for q in 0..r.len { let o = r.at(q); if !o.live { continue; } if o.idx == p { found = true; break; } if o.target { break; } } if !found { ok = false; break; } } }
                if ok { let p = twin.unwrap(); rings[t as usize].kill(p); for &c in &cs { if c != NONE { rings[c as usize].kill(p); } } out[p as usize] = S::empty(); out[i] = S::empty(); }
                else { rings[t as usize].push(Seen { idx: i as u32, sig, cver, scope, target: true, live: true }); for &c in &cs { if c != NONE { rings[c as usize].push(Seen { idx: i as u32, sig, cver, scope, target: false, live: true }); } } } }
            _ => {} } }
    let mut m = 0usize; for i in 0..n { if !out[i].is_empty() { if m != i { out[m] = out[i]; } m += 1; } }
    m
}
// ---- negative controls: X(q) G X(q), where G is the only op on q in between and q is a control of G, is G followed by G
// without that control (CCX(q, b, t) -> CX(b, t); CX(q, t) -> X(t)): one op less, same Toffoli count.  The second gate takes
// the slot of the closing X, so nothing between G and that X may touch G's other qubits (or change its classical condition).
#[derive(Clone, Copy)]
struct Neg { state: u8, xi: u32, gj: u32, scope: u32 }
const NEG_WINDOW: usize = 48;
fn neg_controls<S: Slot>(out: &mut [S], n: usize) -> usize {
    neg_controls_with_depth(out, n, 0)
}
pub(crate) fn neg_controls_with_depth<S: Slot>(out: &mut [S], n: usize, entry_depth: usize) -> usize {
    let mut q: Vec<Neg> = vec![Neg { state: 0, xi: 0, gj: 0, scope: 0 }; 640];
    let mut scopes: Vec<u32> = (0..entry_depth as u32).collect();
    let mut scope: u32 = entry_depth as u32;
    let mut next_scope: u32 = scope + 1;
    for i in 0..n { if out[i].is_empty() { continue; } let [k, x, y, z] = out[i].to_row();
        match k {
            15 => { scopes.push(scope); scope = next_scope; next_scope += 1; }
            16 => scope = scopes.pop().unwrap_or_else(|| { let s = next_scope; next_scope += 1; s }),
            6 if y == NONE => { let e = q[x as usize];
                let mut done = false;
                if e.state == 2 && e.scope == scope && i - (e.gj as usize) <= NEG_WINDOW { let j = e.gj as usize; let [gk, ga, gb, gc] = out[j].to_row();
                    // the gate that replaces the closing X, and the qubits / bit it depends on
                    let (extra, o1, o2, cond): (Row, u16, u16, u16) = if gk == 13 { let other = if ga == x { gb } else { ga }; ([8, other, gc, NONE], other, gc, NONE) } else { ([6, gb, gc, NONE], gb, NONE, gc) };
                    let mut ok = true;
                    for m in j + 1..i { if out[m].is_empty() { continue; } let [mk, ma, mb, mc] = out[m].to_row();
                        let nq = qubits(mk); let r = [ma, mb, mc];
                        for t in 0..nq { if r[t] == o1 || r[t] == o2 { ok = false; } }
                        if mk == 15 || mk == 16 { ok = false; }
                        if cond != NONE && ((matches!(mk, 3 | 4 | 5) && ma == cond) || (mk == 12 && mb == cond)) { ok = false; }
                        if !ok { break; } }
                    if ok { out[e.xi as usize] = S::empty(); out[i] = S::from_row(extra); done = true;
                        q[x as usize].state = 0;
                        // the new op touches its own qubits
                        if extra[0] == 8 { q[extra[1] as usize].state = 0; q[extra[2] as usize].state = 0; }
                        else if extra[2] == NONE { q[extra[1] as usize] = Neg { state: 1, xi: i as u32, gj: 0, scope }; } else { q[extra[1] as usize].state = 0; } } }
                if !done { q[x as usize] = Neg { state: 1, xi: i as u32, gj: 0, scope }; } }
            13 | 8 => { let (cs, t): ([u16; 2], u16) = if k == 13 { ([x, y], z) } else { ([x, NONE], y) };
                for &c in &cs { if c == NONE { continue; } let e = &mut q[c as usize]; if e.state == 1 && e.scope == scope { e.state = 2; e.gj = i as u32; } else { e.state = 0; } }
                q[t as usize].state = 0; }
            6 | 7 | 12 => q[x as usize].state = 0,
            9 => { q[x as usize].state = 0; q[y as usize].state = 0; }
            _ => {} } }
    let mut m = 0usize; for i in 0..n { if !out[i].is_empty() { if m != i { out[m] = out[i]; } m += 1; } }
    m
}
pub fn build_slots<S: Slot>(optimise: bool) -> Vec<S> {
    let mut pk = Pack::parse(&lzma::decode(include_bytes!("data/pack.lzma")).expect("pack tables"));
    walkpack::apply(&mut pk);
    unrollpack::check(&pk);
    let n = pk.records as usize; let mut out: Vec<S> = vec![S::empty(); n + TAIL];
    his_stream(&pk, &mut out);
    items(&pk, &mut out, None);
    scans(&pk, &mut out, None);
    let m = if optimise { let m = peephole(&mut out, n); let m = neg_controls(&mut out, m); peephole(&mut out, m) } else { n };
    for i in 0..TAIL { out[m + i] = S::from_row(nonce_row(i, NONCE)); }
    out.truncate(m + TAIL);
    out
}
/// Same unoptimised `base` layout as `build_slots(false)`, skipping items whose output range is
/// completely disjoint from every `hist` window (0 edits to `data/*`, bit-identical on all `hist` slices).
pub fn build_slots_for_hist<S: Slot>(hist: &[(usize, usize)]) -> Vec<S> {
    let mut pk = Pack::parse(&lzma::decode(include_bytes!("data/pack.lzma")).expect("pack tables"));
    walkpack::apply(&mut pk);
    unrollpack::check(&pk);
    let n = pk.records as usize; let mut out: Vec<S> = vec![S::empty(); n + TAIL];
    his_stream(&pk, &mut out);
    items(&pk, &mut out, Some(hist));
    scans(&pk, &mut out, Some(hist));
    for i in 0..TAIL { out[n + i] = S::from_row(nonce_row(i, NONCE)); }
    out
}

pub const SPARSE_PAGE_ROWS: usize = 1 << 16;

struct CachedPage {
    page_idx: usize,
    rows: Box<[Row; SPARSE_PAGE_ROWS]>,
    dirty: bool,
    stamp: u64,
}

/// Paged, zstd-backed sparse buffer for assembling `build_slots_for_hist` in `< 3 GiB` RAM.
pub struct SparseRowBuf {
    comp: Vec<Option<Box<[u8]>>>,
    cache: Vec<CachedPage>,
    clock: u64,
    zcomp: zstd::bulk::Compressor<'static>,
    zdec: zstd::bulk::Decompressor<'static>,
}

impl SparseRowBuf {
    const CACHE_CAP: usize = 16;

    pub fn new(total_rows: usize) -> Self {
        let num_pages = total_rows.div_ceil(SPARSE_PAGE_ROWS);
        Self {
            comp: vec![None; num_pages],
            cache: Vec::with_capacity(Self::CACHE_CAP),
            clock: 0,
            zcomp: zstd::bulk::Compressor::new(-1).expect("zstd compressor"),
            zdec: zstd::bulk::Decompressor::new().expect("zstd decompressor"),
        }
    }

    #[inline]
    fn encode_page(zcomp: &mut zstd::bulk::Compressor<'static>, rows: &[Row; SPARSE_PAGE_ROWS]) -> Option<Box<[u8]>> {
        if rows.iter().all(|&r| r == [0; 4]) {
            return None;
        }
        let mut raw = vec![0u8; SPARSE_PAGE_ROWS * 8];
        for (dst, &[a, b, c, d]) in raw.chunks_exact_mut(8).zip(rows.iter()) {
            dst[0..2].copy_from_slice(&a.to_le_bytes());
            dst[2..4].copy_from_slice(&b.to_le_bytes());
            dst[4..6].copy_from_slice(&c.to_le_bytes());
            dst[6..8].copy_from_slice(&d.to_le_bytes());
        }
        let compressed = zcomp.compress(&raw).expect("zstd compress sparse page");
        Some(compressed.into_boxed_slice())
    }

    #[inline]
    fn decode_page(zdec: &mut zstd::bulk::Decompressor<'static>, bytes: &[u8], rows: &mut [Row; SPARSE_PAGE_ROWS]) {
        let mut raw = vec![0u8; SPARSE_PAGE_ROWS * 8];
        let written = zdec.decompress_to_buffer(bytes, &mut raw).expect("zstd decompress sparse page");
        assert_eq!(written, SPARSE_PAGE_ROWS * 8);
        for (dst, src) in rows.iter_mut().zip(raw.chunks_exact(8)) {
            *dst = [
                u16::from_le_bytes([src[0], src[1]]),
                u16::from_le_bytes([src[2], src[3]]),
                u16::from_le_bytes([src[4], src[5]]),
                u16::from_le_bytes([src[6], src[7]]),
            ];
        }
    }

    fn ensure_cached(&mut self, page_idx: usize) -> usize {
        self.clock = self.clock.wrapping_add(1);
        let stamp = self.clock;
        if let Some(pos) = self.cache.iter().position(|c| c.page_idx == page_idx) {
            self.cache[pos].stamp = stamp;
            return pos;
        }
        let slot_idx = if self.cache.len() < Self::CACHE_CAP {
            let rows = vec![[0u16; 4]; SPARSE_PAGE_ROWS].into_boxed_slice().try_into().unwrap();
            self.cache.push(CachedPage { page_idx, rows, dirty: false, stamp });
            self.cache.len() - 1
        } else {
            let mut vic = 0usize;
            for i in 1..self.cache.len() {
                if self.cache[i].stamp < self.cache[vic].stamp {
                    vic = i;
                }
            }
            if self.cache[vic].dirty {
                let vp = self.cache[vic].page_idx;
                self.comp[vp] = Self::encode_page(&mut self.zcomp, &self.cache[vic].rows);
            }
            self.cache[vic].page_idx = page_idx;
            self.cache[vic].dirty = false;
            self.cache[vic].stamp = stamp;
            vic
        };
        if let Some(ref bytes) = self.comp[page_idx] {
            Self::decode_page(&mut self.zdec, bytes, &mut self.cache[slot_idx].rows);
        } else {
            self.cache[slot_idx].rows.fill([0u16; 4]);
        }
        slot_idx
    }

    #[inline]
    pub fn get(&mut self, idx: usize) -> Row {
        let p = idx >> 16;
        let off = idx & (SPARSE_PAGE_ROWS - 1);
        if let Some(c) = self.cache.iter_mut().find(|c| c.page_idx == p) {
            self.clock = self.clock.wrapping_add(1);
            c.stamp = self.clock;
            return c.rows[off];
        }
        if self.comp[p].is_none() {
            return [0; 4];
        }
        let s = self.ensure_cached(p);
        self.cache[s].rows[off]
    }

    #[inline]
    pub fn set(&mut self, idx: usize, r: Row) {
        let p = idx >> 16;
        let off = idx & (SPARSE_PAGE_ROWS - 1);
        if r == [0; 4] && self.comp[p].is_none() && !self.cache.iter().any(|c| c.page_idx == p) {
            return;
        }
        let s = self.ensure_cached(p);
        self.cache[s].rows[off] = r;
        self.cache[s].dirty = true;
    }

    pub fn retain_only_hist(&mut self, hist: &[(usize, usize)]) {
        let keep_page = |p: usize| -> bool {
            let lo = p * SPARSE_PAGE_ROWS;
            let hi = lo + SPARSE_PAGE_ROWS;
            hist.iter().any(|&(f, n)| n > 0 && lo < f + n && hi > f)
        };
        self.cache.retain(|c| keep_page(c.page_idx));
        for p in 0..self.comp.len() {
            if self.comp[p].is_some() && !keep_page(p) {
                self.comp[p] = None;
            }
        }
    }

    pub fn free_from_idx(&mut self, f: usize) {
        let start_p = f.div_ceil(SPARSE_PAGE_ROWS);
        self.cache.retain(|c| c.page_idx < start_p);
        for p in start_p..self.comp.len() {
            self.comp[p] = None;
        }
    }
}

fn his_stream_sparse(pk: &Pack, out: &mut SparseRowBuf) {
    let plan = plan::Plan::parse(&lzma::decode(include_bytes!("data/plan.lzma")).expect("schedule"));
    let mut lits = Literals { g: gir::Girs::open(include_bytes!("data/his.girs")), block: 0, start: 0, rows: Vec::new() };
    let put = |out: &mut SparseRowBuf, pc: &HisPiece, i: u64, mut row: Row| {
        if !pc.sub.is_empty() { for j in 1..=qubits(row[0]) { if let Some(&(_, t)) = pc.sub.iter().find(|&&(f, _)| f == row[j]) { row[j] = t; } } }
        out.set((pc.out + (i - pc.from)) as usize, map_lanes(row, &pk.segs[pc.seg].map));
    };
    let get = |out: &mut SparseRowBuf, i: u64| -> Row {
        let pc = &pk.his[pk.piece_of(i).expect("copy source outside the kept ranges")];
        let mut row = out.get((pc.out + (i - pc.from)) as usize);
        assert!(row[0] != 0, "empty copy source read");
        let inv = &pk.segs[pc.seg].inv;
        for j in 1..=qubits(row[0]) { row[j] = inv[row[j] as usize]; }
        if row[0] == 2 { row[2] = inv[row[2] as usize]; }
        if !pc.sub.is_empty() { for j in 1..=qubits(row[0]) { if let Some(&(f, _)) = pc.sub.iter().find(|&&(_, t)| t == row[j]) { row[j] = f; } } }
        row
    };
    let (mut pos, mut lit) = (0u64, 0u64);
    for a in &plan.items {
        let size = a.size as u64;
        let mut k = pk.his.partition_point(|p| p.to <= pos);
        while k < pk.his.len() && pk.his[k].from < pos + size {
            let pc = &pk.his[k]; let lo = pc.from.max(pos); let hi = pc.to.min(pos + size);
            match a.mode {
                0 => for i in lo..hi { let row = lits.get(lit + (i - pos)); put(out, pc, i, row); },
                1 => { let m = &plan.maps[a.map]; for i in lo..hi { let row = get(out, a.src as u64 + (i - pos)); put(out, pc, i, m.apply(row)); } }
                _ => { let m = &plan.maps[a.map]; for i in lo..hi { let row = get(out, a.src as u64 - (i - pos)); put(out, pc, i, m.apply(row)); } }
            }
            k += 1;
        }
        if a.mode == 0 { lit += size; } pos += size;
    }
}

fn items_sparse(pk: &Pack, out: &mut SparseRowBuf, hist_filter: Option<&[(usize, usize)]>) {
    let g = gir::Girs::open(include_bytes!("data/blocks.girs")); let mut rows: Vec<Row> = Vec::new();
    for (ii, it) in pk.items.iter().enumerate() {
        if let Some(h) = hist_filter {
            if !overlaps_hist(it.out, it.out + it.n, h) { continue; }
        }
        let mut o = it.out; let mut seg = pk.seg_of(o); let ranged = it.wm == RANGES; let wm0 = if it.wm > 0 && !ranged { Some(&pk.wire_maps[it.wm - 1]) } else { None };
        let mut ri = if ranged { pk.wmr.partition_point(|x| x.0 <= it.out) - 1 } else { 0 };
        let mut put = |r: Row| {
            let mut row = r; let wm = if ranged { pk.map_at(&mut ri, o) } else { wm0 };
            if let Some(w) = wm { for j in 1..=qubits(row[0]) { row[j] = w[row[j] as usize]; } }
            while o >= pk.segs[seg].end { seg += 1; }
            out.set(o as usize, map_lanes(row, &pk.segs[seg].map));
            o += 1;
        };
        let ins = pk.ins_of(false, ii); let mut ip = 0usize;
        let mut due = |put: &mut dyn FnMut(Row), reg: u32, off: u64| { while ip < ins.len() && ins[ip].reg == reg && ins[ip].off == off { put(ins[ip].row); ip += 1; } };
        let mut regs = walkpack::regions(ii).peekable(); let mut idx = 0u64;
        if unrollpack::applies(ii) {
            assert!(regs.peek().is_none(), "item {} is both unrolled and walk-packed", ii);
            let mut raw: Vec<Row> = Vec::new(); for b in it.block0..it.block0 + it.blocks { g.decode(b, &mut rows); raw.extend_from_slice(&rows); }
            for r in unrollpack::transform(ii, raw) { due(&mut put, 0, idx); put(r); idx += 1; }
        } else {
            for b in it.block0..it.block0 + it.blocks {
                g.decode(b, &mut rows);
                for &r in rows.iter() {
                    match regs.peek().copied() { Some((k, rg)) if idx >= rg.start => { if idx == rg.start { due(&mut put, 0, idx); let mut j = 0u64; walkpack::emit(rg, &mut |row| { due(&mut put, k as u32 + 1, j); put(row); j += 1; }); } if idx + 1 == rg.end { regs.next(); } } _ => { due(&mut put, 0, idx); put(r) } }
                    idx += 1;
                }
            }
        }
        due(&mut put, 0, idx); assert!(ip == ins.len(), "item {} inserts not placed", ii);
        assert!(o == it.out + it.n, "item length");
    }
}

fn scans_sparse(pk: &Pack, out: &mut SparseRowBuf, hist_filter: Option<&[(usize, usize)]>) {
    let data: &[u8] = include_bytes!("data/scans.trc"); assert!(&data[..8] == b"SCANS1\0\0", "scan traces");
    let n = u32::from_le_bytes(data[8..12].try_into().unwrap()) as usize; assert!(n == pk.scans.len(), "scan count"); let mut at = 12 + 4 * n; let mut cls = scan::Classical::new();
    for (i, sp) in pk.scans.iter().enumerate() {
        let len = u32::from_le_bytes(data[12 + 4 * i..16 + 4 * i].try_into().unwrap()) as usize;
        let trace = lzma::decode(&data[at..at + len]).expect("scan trace"); at += len;
        let seg = pk.seg_of(sp.out); assert!(sp.end <= pk.segs[seg].end, "scan crosses a segment"); let map = &pk.segs[seg].map; let (mut o, end) = (sp.out as usize, sp.end as usize); let mut over = 0u64;
        let keep = hist_filter.map_or(true, |h| overlaps_hist(sp.out, sp.end, h));
        let k0 = pk.wmr.partition_point(|x| x.0 < sp.out); let ranged = k0 < pk.wmr.len() && pk.wmr[k0].0 == sp.out; let mut ri = k0;
        let ins = pk.ins_of(true, i); let mut ip = 0usize; let mut cnt = 0u64;
        let mut emit = |row: Row| {
            if o < end {
                if keep {
                    let mut row = row;
                    if ranged { if let Some(w) = pk.map_at(&mut ri, o as u64) { for j in 1..=qubits(row[0]) { row[j] = w[row[j] as usize]; } } }
                    out.set(o, map_lanes(row, map));
                }
                o += 1;
            } else { over += 1; }
        };
        { let mut put = |row: Row| { while ip < ins.len() && ins[ip].off == cnt { emit(ins[ip].row); ip += 1; } emit(row); cnt += 1; }; scan::run(&trace, sp.bit0, &mut cls, &mut put, KG_ZERO[i]); }
        while ip < ins.len() && ins[ip].off == cnt { emit(ins[ip].row); ip += 1; }
        assert!(ip == ins.len(), "scan {} inserts not placed", i); assert!(o == end && over == 0, "scan {} length", i);
    }
}

/// Low-memory paged equivalent of `build_slots_for_hist::<Row>(hist)`.
pub fn build_sparse_for_hist(hist: &[(usize, usize)]) -> SparseRowBuf {
    let mut pk = Pack::parse(&lzma::decode(include_bytes!("data/pack.lzma")).expect("pack tables"));
    walkpack::apply(&mut pk);
    unrollpack::check(&pk);
    let n = pk.records as usize;
    let mut buf = SparseRowBuf::new(n + TAIL);
    his_stream_sparse(&pk, &mut buf);
    buf.retain_only_hist(hist);
    items_sparse(&pk, &mut buf, Some(hist));
    scans_sparse(&pk, &mut buf, Some(hist));
    for i in 0..TAIL {
        buf.set(n + i, nonce_row(i, NONCE));
    }
    buf
}
pub fn build() -> Vec<Op> { post_pass::build_final() }
pub mod ymask;
#[cfg(test)]
mod reserve;
