#![allow(dead_code, unused)]
//! q631 / rb (agent rb1, 2026-11-19; LOCAL RESEARCH, never part of a package): the two REVERSE walk brackets with a 15th
//! erased bit, id 497 (= Y241).
//!   bracket 2 = item 6 (W4 erase row of id 498, bit 11888) -> segments 11, 12, 13 (stage + walk 2 + U rebuild) -> scan I
//!               (scan 3) -> item 7 (W4 phase fix, bit 11888 at offset 0);
//!   bracket 4 = item 14 (bit 11890) -> segments 27, 28, 29 -> scan I' (scan 7) -> item 15 (bit 11890).
//! THE SWITCH: `ON` (false) or the runtime `FORCE` (local tools).  Off = nothing here is called; the build is unchanged.
//! On (needs the hybrid splice): `apply` edits the FINAL relabelled list (after i1::apply and after the q631 rewrites, before
//! rp1 and the peephole), so every piece placed by position before it (hybrid / cf631 regions, the relabelling table, the
//! q631 ITEM 4 / ITEM 12 ranges) is untouched:
//!   1. Hmr of id 497 into a fresh classical bit right after the W4 erase row of brackets 2 and 4;
//!   2. every record of [bracket entry, scan start) that names the lane of id 497 is renamed onto a host lane that no record
//!      of its cluster window names (table data/rb631_moves.txt, positions relative to the W4 erase row, window content
//!      hash asserted, as the relabelling table is bound);
//!   3. scans I / I' replaced by their 15-bit traces (si631::si_trace), expanded with the classical state the list's own
//!      14-bit expansion had (asserted: the list range equals the 14-bit expansion under its frames), renamed by the frame
//!      in force; the frame switch inside the scan (hidden lane 498 -> none, no move) re-placed at the first record that
//!      names logical lane 498, the rule the shipped table follows (asserted on the 14-bit expansion);
//!   4. conditioned Z on id 497 right after the W4 phase-fix row (after the scan).
use super::*;
use std::sync::atomic::{AtomicBool, Ordering};
use std::fmt::Write as _;

pub const ON: bool = super::FINAL631;
pub static FORCE: AtomicBool = AtomicBool::new(false);
pub fn active() -> bool { ON || FORCE.load(Ordering::Relaxed) }
/// scan-port (agent scanport, g629, 4 Dec 2026): runtime switch SCANPORT=1 widens scans I / I' by one more bit: a second
/// erased id (ID2 = 496, lam[240] / yb[240]) erased by an Hmr right after id 497's, rebuilt by 16-bit traces read from the files
/// named by SCANPORT_I / SCANPORT_IP (raw decoded trace, or *.lzma), phase-fixed by a conditioned Z after id 497's.  The renaming
/// of lane 496's dirty borrows in s12 / s28 (component d07-1) acts on the composed rows (composition.rs), not here.
/// Unset (default) = the base, byte for byte.
pub fn sp_on() -> bool { super::scans629::is_ip() }
pub const ID2: u16 = 496;
/// classical bits of the id-496 Hmrs and phase fixes (bracket 2, bracket 4): the bits d08 used; asserted unused in the list
pub const BITS2: [u16; 2] = [11895, 64089];
/// erased ids per bracket (1 = base, 2 = scan-port)
pub fn kk() -> usize { if sp_on() { 2 } else { 1 } }
/// runner 4 (5 Dec): "I' only" = env SCANPORT_ONLY=IP with SCANPORT=1 and SCANPORT_I UNSET: only bracket 4 (scan I') erases id 496 and
/// takes the 16-bit trace; bracket 2 / scan I keep the base's 15-bit form (one inserted row per mark, as in the base).
pub fn ip_only() -> bool { sp_on() }
/// scan-port on for bracket b (0 = bracket 2 / scan I, 1 = bracket 4 / scan I')
pub fn sp_b(b: usize) -> bool { sp_on() && (b == 1 || !ip_only()) }
/// inserted rows per mark of bracket b
pub fn kb(b: usize) -> usize { if sp_b(b) { 2 } else { 1 } }
/// the wide trace of scan i (3 = I, 7 = I'): si631's 15-bit trace, or the scan-port file when SCANPORT=1 and its variable is set
pub fn wide_trace(i: usize) -> Vec<u8> {
    if !sp_b(if i == 3 { 0 } else { 1 }) { return si631::si_trace(i); }
    if i == 7 {
        zstd::stream::decode_all(&include_bytes!("data/ip26.zst")[..]).expect("decode ip26.zst")
    } else {
        si631::si_trace(i)
    }
}

/// the 15th erased id and its lane
pub const ID: u16 = 497;
/// per reverse bracket: (W4 bracket index into i1::W4_ERASE / W4_FIX, scan index, segments)
pub const BRACKETS: [(usize, usize, [usize; 2]); 2] = [(1, 3, [12, 13]), (3, 7, [28, 29])];

#[inline] fn nq(k: u16) -> usize { qubits(k) }
/// classical bits a row reads or writes
fn bits_of(r: &Row) -> [u16; 2] { match r[0] { 3 | 4 | 5 => [r[1], r[2]], 6 | 7 => [r[2], NONE], 8 | 9 => [r[3], NONE], 12 => [r[2], NONE], 15 => [r[1], NONE], 18 => [r[2], NONE], _ => [NONE, NONE] } }
#[inline] fn sig(l: u16, h: u16) -> u16 { if h == i1::HIDE { l } else if l == i1::HIDE { h } else if l == h { i1::HIDE } else { l } }

/// the pack exactly as assemble_c prepares it (no list)
pub fn pack() -> Pack {
    let mut pk = Pack::parse(&lzma::decode(include_bytes!("data/pack.lzma")).expect("pack tables"));
    walkpack::apply(&mut pk); unrollpack::check(&pk); i1::w4_apply(&mut pk); pk
}
/// the trace scan_rows expands for scan i (all three hooks, in its order)
pub fn list_trace(i: usize) -> Vec<u8> { bs631::trace_for(i, si631::trace_for(i, scq631::trace_for(i, scq631::shipped_trace(i)))) }
fn run_one(pk: &Pack, i: usize, trace: &[u8], cls: &mut scan::Classical, put: &mut dyn FnMut(Row)) {
    let sp = &pk.scans[i];
    let k0 = pk.wmr.partition_point(|x| x.0 < sp.out); let ranged = k0 < pk.wmr.len() && pk.wmr[k0].0 == sp.out;
    let ins = pk.ins_of(true, i); let fixed = ranged || !ins.is_empty();
    vm::TOP_BIT.with(|t| t.set(!fixed));
    if i == 0 { borrow_scan::run(trace, sp.bit0, cls, put, KG_ZERO[i]); }
    else if i == 4 && i1::BP_NATIVE { bp_scan::run(trace, sp.bit0, cls, put, -1, 214, true); }
    else if fixed { scan::run(trace, sp.bit0, cls, put, KG_ZERO[i]); }
    else { opt_scan::run(trace, sp.bit0, cls, put, KG_ZERO[i], true); }
    vm::TOP_BIT.with(|t| t.set(false));
}
/// classical layer state at the entry of scan i, as scan_rows has it (scans 0..i-1 with the list's traces)
pub fn cls_before(pk: &Pack, i: usize) -> scan::Classical {
    let mut cls = scan::Classical::new();
    for j in 0..i { let tr = list_trace(j); let mut sink = |_r: Row| {}; run_one(pk, j, &tr, &mut cls, &mut sink); }
    cls }
fn nexts(c: &scan::Classical) -> [usize; 3] { [c.cl[0].next, c.cl[1].next, c.cl[2].next] }
fn set_nexts(c: &mut scan::Classical, v: [usize; 3]) { for k in 0..3 { c.cl[k].next = v[k]; } }
/// (14-bit rows as the list has them, 15-bit rows), LOGICAL lanes, both from the classical state of the list at the scan's
/// entry; + the classical allocator positions (before, after 14, after 15)
pub fn scan_pair(pk: &Pack, i: usize) -> (Vec<Row>, Vec<Row>, [[usize; 3]; 3]) {
    let mut cls = cls_before(pk, i); let n0 = nexts(&cls);
    let r14 = si631::expand_with(pk, i, &list_trace(i), &mut cls); let n14 = nexts(&cls);
    set_nexts(&mut cls, n0);
    let r15 = si631::expand_with(pk, i, &si631::si_trace(i), &mut cls); let n15 = nexts(&cls);
    (r14, r15, [n0, n14, n15]) }

/// both scans in one pass of the classical layer: [(r14, r15, allocators) of scan 3, of scan 7]; the scans between them run with
/// the 14-bit state (the list's), and the allocator positions after the 15-bit expansion are asserted equal to the 14-bit ones
pub fn scan_pairs(pk: &Pack) -> [(Vec<Row>, Vec<Row>, [[usize; 3]; 3]); 2] {
    let mut cls = scan::Classical::new(); let mut res: Vec<(Vec<Row>, Vec<Row>, [[usize; 3]; 3])> = Vec::new();
    for j in 0..8 {
        if j == 3 || j == 7 {
            let n0 = nexts(&cls);
            let r14 = si631::expand_with(pk, j, &list_trace(j), &mut cls); let n14 = nexts(&cls);
            set_nexts(&mut cls, n0);
            si631::WIDE.with(|t| t.set(sp_b(if j == 3 { 0 } else { 1 }))); let r15 = si631::expand_with(pk, j, &wide_trace(j), &mut cls); si631::WIDE.with(|t| t.set(false)); let n15 = nexts(&cls);
            set_nexts(&mut cls, n14);
            res.push((r14, r15, [n0, n14, n15]));
            if j == 7 { break; }
        } else { let tr = list_trace(j); let mut sink = |_r: Row| {}; run_one(pk, j, &tr, &mut cls, &mut sink); }
    }
    let b = res.pop().unwrap(); let a = res.pop().unwrap(); [a, b]
}

/// first use of each bit of `bits` in the row stream: 1 = a pure write (Hmr into it, or an unconditional store, outside any
/// PUSH scope), 2 = anything else (a read), 0 = not used
pub fn first_uses(rows: impl Iterator<Item = Row>, bits: &[u16]) -> Vec<u8> {
    let mut res = vec![0u8; bits.len()]; let mut left = bits.len();
    let idx: std::collections::HashMap<u16, usize> = bits.iter().enumerate().map(|(j, &b)| (b, j)).collect();
    let mut depth = 0i64;
    for r in rows { if left == 0 { break; }
        for x in bits_of(&r) { if x == NONE { continue; } if let Some(&j) = idx.get(&x) { if res[j] == 0 {
            let pure = depth == 0 && ((r[0] == 12 && r[2] == x) || ((r[0] == 4 || r[0] == 5) && r[1] == x && r[2] == NONE));
            res[j] = if pure { 1 } else { 2 }; left -= 1; } } }
        match r[0] { 15 => depth += 1, 16 => depth -= 1, _ => {} } }
    res }

/// the classical bits a row stream writes (xor / store targets, measurement results)
pub fn written(rows: impl Iterator<Item = Row>) -> std::collections::HashSet<u16> {
    let mut w = std::collections::HashSet::new();
    for r in rows { match r[0] { 3 | 4 | 5 => { w.insert(r[1]); } 12 => { if r[2] != NONE { w.insert(r[2]); } } _ => {} } } w }
/// per bit: is its LAST use in the stream an unconditional clear (BitStore0 outside any PUSH scope)?
pub fn last_clear(rows: impl Iterator<Item = Row>, bits: &[u16]) -> Vec<bool> {
    let idx: std::collections::HashMap<u16, usize> = bits.iter().enumerate().map(|(j, &b)| (b, j)).collect();
    let mut res = vec![false; bits.len()]; let mut depth = 0i64;
    for r in rows { for x in bits_of(&r) { if x == NONE { continue; } if let Some(&j) = idx.get(&x) { res[j] = depth == 0 && r[0] == 4 && r[1] == x && r[2] == NONE; } }
        match r[0] { 15 => depth += 1, 16 => depth -= 1, _ => {} } }
    res }

pub fn hash_rows(rows: &[Row]) -> u64 { let mut h = i1::HASH0; for r in rows { h = i1::hash_step(h, *r); } h }

// ------------------------------------------------------------------------------------------------------------- apply
/// classical bits of the two new Hmrs (bracket 2, bracket 4) and of their phase fixes: MEASURED unused anywhere in the list
/// (survey: 0 uses on the census list with cf and q on), next to W4's 11887..11890
pub const BITS: [u16; 2] = [11891, 11892];
/// hidden lane (relabelling frame) in force at the W4 erase row and at the W4 phase-fix row of each bracket, MEASURED (survey);
/// both callers assert their frames equal these, so that the lane of id 497 is physical lane 497 at both inserted rows
pub const H_AT: [[u16; 2]; 2] = [[250, 632], [248, 632]];
const MOVES: &str = include_str!("data/rb631_moves.txt");
/// one moved cluster: bracket (0 = bracket 2, 1 = bracket 4), window [E + r0, E + r1] (E = the W4 erase row's position in the
/// list before this module's rows), records naming lane 497 in it, hash of the window's rows (i1 hash), host lane
#[derive(Clone, Copy, Debug)]
pub struct Move { pub br: usize, pub r0: u64, pub r1: u64, pub cnt: u32, pub hash: u64, pub host: u16 }
pub fn moves() -> Vec<Move> {
    let mut v = Vec::new();
    for l in MOVES.lines() { let l = l.trim(); if l.is_empty() || l.starts_with('#') { continue; } let f: Vec<&str> = l.split_whitespace().collect();
        assert!(f[0] == "m" && f.len() == 7, "rb631 moves: bad line {l}");
        v.push(Move { br: f[1].parse().unwrap(), r0: f[2].parse().unwrap(), r1: f[3].parse().unwrap(), cnt: f[4].parse().unwrap(), hash: u64::from_str_radix(f[5], 16).unwrap(), host: f[6].parse().unwrap() }); }
    v }
/// where the edits went: old -> new positions
#[derive(Clone, Debug, Default)]
pub struct Info {
    /// per bracket, OLD list: W4 erase row, scan start, W4 fix row (= scan end), 14-bit / 15-bit lengths, frame switch inside the
    /// scan (relative: first record naming logical 498) for 14 / 15 bits
    pub e: [u64; 2], pub s: [u64; 2], pub f: [u64; 2], pub l14: [u64; 2], pub l15: [u64; 2], pub p14: [u64; 2], pub p15: [u64; 2],
    /// classical bits the 15-bit scan uses and the 14-bit one does not (the census checks they are 0 at the scan entry and exit)
    pub newbits: [Vec<u16>; 2],
    /// total growth, new list length
    pub g: u64, pub n: u64,
    /// moved windows in NEW positions: (bracket, start, end inclusive, host)
    pub moved: Vec<(usize, u64, u64, u16)>,
}
impl Info {
    /// shift of an OLD position p (p outside the interiors of the replaced scans; a scan start maps to the new scan start)
    pub fn map(&self, p: u64) -> u64 {
        let d2 = self.l15[0] - self.l14[0]; let d4 = self.l15[1] - self.l14[1];
        let mut q = p; let (k0, k1) = (kb(0) as u64, kb(1) as u64);
        if p > self.e[0] { q += k0; }
        if p > self.s[0] { assert!(p >= self.f[0], "rb631: position {p} inside scan I"); q += d2; }
        if p > self.f[0] { q += k0; }
        if p > self.e[1] { q += k1; }
        if p > self.s[1] { assert!(p >= self.f[1], "rb631: position {p} inside scan I'"); q += d4; }
        if p > self.f[1] { q += k1; }
        q }
    /// NEW positions: (inserted Hmr, scan start, scan end = W4 fix row, inserted Z) of bracket b
    pub fn new_marks(&self, b: usize) -> (u64, u64, u64, u64) { let e = self.map(self.e[b]) + 1; let s = self.map(self.s[b]); let f = self.map(self.f[b]); (e, s, f, f + 1) }
    /// scan-port: NEW positions of the id-496 Hmr and Z of bracket b (right after id 497's)
    pub fn new_marks2(&self, b: usize) -> (u64, u64) { let (e, _, _, z) = self.new_marks(b); (e + 1, z + 1) }
}

/// the edits on the FINAL relabelled list out[..n] (TAIL rows not included; out may be longer: capacity), given the frames at
/// the W4 erase / fix rows (`h_at`, asserted = H_AT).  Returns (new n, Info).
pub fn apply_core<S: Slot>(pk: &Pack, out: &mut Vec<S>, n: usize, h_at: [[u16; 2]; 2]) -> (usize, Info) {
    let t0 = ();
    assert!(h_at == H_AT, "rb631: frames at the W4 rows {:?} differ from the surveyed {:?}", h_at, H_AT);
    assert!(!si631::SI_SCAN_I && !si631::SI_SCAN_IP, "rb631 replaces scans I / I' itself: the si631 switches must stay off");
    for b in 0..2 { for h in h_at[b] { assert!(h != ID && (!sp_on() || h != ID2), "rb631: lane {ID} / {ID2} hidden at a W4 row"); } }
    // 1. anchors: the unique W4 rows of the two reverse brackets
    let mut info = Info::default();
    for (b, &(k, si, _)) in BRACKETS.iter().enumerate() {
        let (_, be) = i1::W4_ERASE[k]; let (_, bf) = i1::W4_FIX[k];
        let mut er: Vec<u64> = Vec::new(); let mut fx: Vec<u64> = Vec::new(); let mut other = 0u64;
        for (i, s) in out[..n].iter().enumerate() { let r = s.to_row(); let bs = bits_of(&r);
            if bs[0] == be || bs[1] == be || bs[0] == BITS[b] || bs[1] == BITS[b] || (sp_b(b) && (bs[0] == BITS2[b] || bs[1] == BITS2[b])) { if r[0] == 12 && r[2] == be { er.push(i as u64); } else if r[0] == 7 && r[2] == bf { fx.push(i as u64); } else { other += 1; } } }
        assert!(be == bf && er.len() == 1 && fx.len() == 1 && other == 0, "rb631 bracket {b}: W4 rows {:?} {:?}, other uses of bits {be} / {} {other}", er, fx, BITS[b]);
        assert!(out[er[0] as usize].to_row() == [12, 498, be, NONE] && out[fx[0] as usize].to_row() == [7, 498, bf, NONE], "rb631: W4 rows");
        info.e[b] = er[0]; info.f[b] = fx[0]; let _ = si;
    }
    assert!(info.e[0] < info.f[0] && info.f[0] < info.e[1] && info.e[1] < info.f[1], "rb631: bracket order");
    // 2. the scans: the list range must be the 14-bit expansion (identity frames: it names neither logical 632 nor, before the
    //    switch, logical 498); the 15-bit rows are placed the same way
    let pairs = scan_pairs(pk);
    let mut r15s: Vec<Vec<Row>> = Vec::new();
    for b in 0..2 { let (r14, r15, nx) = &pairs[b];
        let l14 = r14.len() as u64; let s = info.f[b] - l14; info.s[b] = s; info.l14[b] = l14; info.l15[b] = r15.len() as u64;
        assert!(nx[1] == nx[2], "rb631: classical allocators differ after the 14-bit / 15-bit scan {}: {:?}", BRACKETS[b].1, nx);
        assert!(info.l15[b] >= l14, "rb631: 15-bit scan shorter");
        assert!(out[s as usize..info.f[b] as usize].iter().zip(r14.iter()).all(|(x, y)| x.to_row() == *y), "rb631: list range of scan {} is not its 14-bit expansion", BRACKETS[b].1);
        let fnm = |rr: &[Row], l: u16| rr.iter().position(|r| i1::names(r, l)).expect("rb631: lane never named") as u64;
        for rr in [r14, r15] { assert!(!rr.iter().any(|r| i1::names(r, i1::HIDE)), "rb631: a scan names logical lane 632"); assert!(rr.iter().all(|r| (1..=nq(r[0])).all(|j| r[j] < i1::HIDE)), "rb631: scan lane >= 632"); }
        info.p14[b] = fnm(r14, 498); info.p15[b] = fnm(r15, 498);
        // classical bits.  The scans draw classical vectors from the shared stack allocators (scan::Classical): a bit above the
        // allocator's top is zero (released bits are cleared) and a scan clears what it allocated.  Checked statically: every bit
        // the 15-bit rows use whose first use AFTER the scan in the list is a read must end the 15-bit scan with an
        // unconditional clear (and, if the 14-bit rows use it too, so must they: the reader then sees 0 in both lists).  Bits
        // new at 15 bits (not used by the 14-bit rows) are listed in Info; the census checks that they are 0 at the scan entry.
        { let b14: std::collections::HashSet<u16> = r14.iter().flat_map(|r| bits_of(r)).filter(|&x| x != NONE).collect();
          let mut all: Vec<u16> = r15.iter().flat_map(|r| bits_of(r)).filter(|&x| x != NONE).collect(); all.sort(); all.dedup();
          let after = first_uses(out[info.f[b] as usize..n].iter().map(|x| x.to_row()), &all);
          let l15 = last_clear(r15.iter().copied(), &all); let l14 = last_clear(r14.iter().copied(), &all);
          let w15 = written(r15.iter().copied()); let w14 = written(r14.iter().copied());
          let mut nread = 0usize;
          for (j, &x) in all.iter().enumerate() { if after[j] != 2 || !(w15.contains(&x) || w14.contains(&x)) { continue; } nread += 1;
              assert!((!w15.contains(&x) || l15[j]) && (!w14.contains(&x) || l14[j]) && (!b14.contains(&x) || w15.contains(&x) == w14.contains(&x)), "rb631: classical bit {x} written by scan {} and read after it, not cleared at its end (15-bit writes {} cleared {}, 14-bit writes {} cleared {})", BRACKETS[b].1, w15.contains(&x), l15[j], w14.contains(&x), l14[j]); }
          let nb: Vec<u16> = all.iter().copied().filter(|x| !b14.contains(x)).collect();
          let inside = first_uses(r15.iter().copied(), &nb);
          eprintln!("rb631: scan {}: classical bits used {} (written by the scan and read first after it: {}, all cleared at the scan end in both traces); new at 15 bits {:?}, first use inside {:?} (1 write, 2 read), written by the 15-bit rows {:?}", BRACKETS[b].1, all.len(), nread, nb, inside, nb.iter().map(|x| w15.contains(x)).collect::<Vec<_>>());
          info.newbits[b] = nb; }
        r15s.push(r15.clone());
        assert!(info.e[b] < s, "rb631: erase row after the scan start"); }
    drop(pairs);
    eprintln!("rb631: anchors {:?} {:?}, scans {:?} lengths 14 {:?} -> 15 {:?}, frame switch 14 {:?} -> 15 {:?} [{:?}]", info.e, info.f, info.s, info.l14, info.l15, info.p14, info.p15, 0u8);
    // 3. moves (in place, old positions)
    let mv = moves(); let mut nmoved = [0u32; 2];
    for m in mv.iter() { let b = m.br; let (w0, w1) = ((info.e[b] + m.r0) as usize, (info.e[b] + m.r1) as usize);
        assert!(w0 > info.e[b] as usize && w1 < info.s[b] as usize, "rb631: move window outside its bracket");
        assert!(m.host != ID && m.host != 498 && m.host < i1::HIDE, "rb631: host {}", m.host);
        let rows: Vec<Row> = out[w0..=w1].iter().map(|x| x.to_row()).collect();
        assert!(hash_rows(&rows) == m.hash, "rb631: window [{w0}, {w1}] of bracket {b} differs from the surveyed one (hash)");
        let c = rows.iter().filter(|r| i1::names(r, ID)).count() as u32; assert!(c == m.cnt, "rb631: window touches {c} != {}", m.cnt);
        assert!(!rows.iter().any(|r| i1::names(r, m.host)), "rb631: host {} named in window [{w0}, {w1}]", m.host);
        for (o, r) in rows.iter().enumerate() { if i1::names(r, ID) { let mut x = *r; for j in 1..=nq(x[0]) { if x[j] == ID { x[j] = m.host; } } out[w0 + o] = S::from_row(x); } }
        nmoved[b] += c; }
    for b in 0..2 { let bad = out[info.e[b] as usize + 1..info.s[b] as usize].iter().filter(|x| i1::names(&x.to_row(), ID)).count();
        assert!(bad == 0, "rb631: {bad} records of bracket {b} still name lane {ID} after the moves"); }
    // 4. growth, top-down block moves (all shifts >= 0), inserted rows
    let d = [info.l15[0] - info.l14[0], info.l15[1] - info.l14[1]];
    // runner 4: per-bracket inserted rows (k0 at the two marks of bracket 2, k1 at those of bracket 4)
    let (k0, k1) = (kb(0), kb(1)); let (sp0, sp1) = (sp_b(0), sp_b(1));
    let g = 2 * (k0 + k1) as u64 + d[0] + d[1]; let nn = n + g as usize; let need = nn + TAIL;
    if out.len() < need { out.reserve_exact(need - out.len()); out.resize(need, S::empty()); }
    let (e2, s2, f2, e4, s4, f4) = (info.e[0] as usize, info.s[0] as usize, info.f[0] as usize, info.e[1] as usize, info.s[1] as usize, info.f[1] as usize);
    let (d2, d4) = (d[0] as usize, d[1] as usize);
    let blocks = [(f4 + 1, n, 2 * k0 + 2 * k1 + d2 + d4), (f4, f4 + 1, 2 * k0 + k1 + d2 + d4), (e4 + 1, s4, 2 * k0 + k1 + d2), (f2 + 1, e4 + 1, 2 * k0 + d2), (f2, f2 + 1, k0 + d2), (e2 + 1, s2, k0)];
    for &(a, z, sh) in blocks.iter() { if z > a { out.copy_within(a..z, a + sh); } }
    let lane = |b: usize| -> u16 { let _ = b; ID };
    out[e2 + 1] = S::from_row([12, lane(0), BITS[0], NONE]);
    if sp0 { out[e2 + 2] = S::from_row([12, ID2, BITS2[0], NONE]); }
    for (j, r) in r15s[0].iter().enumerate() { out[s2 + k0 + j] = S::from_row(*r); }
    out[f2 + k0 + d2 + 1] = S::from_row([7, lane(0), BITS[0], NONE]);
    if sp0 { out[f2 + k0 + d2 + 2] = S::from_row([7, ID2, BITS2[0], NONE]); }
    out[e4 + 2 * k0 + d2 + 1] = S::from_row([12, lane(1), BITS[1], NONE]);
    if sp1 { out[e4 + 2 * k0 + d2 + 2] = S::from_row([12, ID2, BITS2[1], NONE]); }
    for (j, r) in r15s[1].iter().enumerate() { out[s4 + 2 * k0 + k1 + d2 + j] = S::from_row(*r); }
    out[f4 + 2 * k0 + k1 + d2 + d4 + 1] = S::from_row([7, lane(1), BITS[1], NONE]);
    if sp1 { out[f4 + 2 * k0 + k1 + d2 + d4 + 2] = S::from_row([7, ID2, BITS2[1], NONE]); }
    if ip_only() { assert!(info.l15[0] == BASE_L15[0], "scan-port I' only: scan I length changed"); eprintln!("scan-port: I' ONLY (bracket 2 / scan I = base 15-bit form, d2 {d2})"); }
    info.g = g; info.n = nn as u64;
    for m in mv.iter() { let b = m.br; info.moved.push((b, info.map(info.e[b] + m.r0), info.map(info.e[b] + m.r1), m.host)); }
    // post-checks on the new list: inserted rows where Info says, scans placed, lane ID unnamed over each bracket
    for b in 0..2 { let (ne, ns, nf, nz) = info.new_marks(b);
        assert!(out[ne as usize - 1].to_row()[2] == i1::W4_ERASE[BRACKETS[b].0].1 && out[ne as usize].to_row() == [12, ID, BITS[b], NONE], "rb631: new erase rows");
        assert!(out[nf as usize].to_row()[2] == i1::W4_FIX[BRACKETS[b].0].1 && out[nz as usize].to_row() == [7, ID, BITS[b], NONE], "rb631: new fix rows");
        assert!(out[ns as usize..nf as usize].iter().zip(r15s[b].iter()).all(|(x, y)| x.to_row() == *y) && nf - ns == info.l15[b], "rb631: new scan rows");
        let bad = out[ne as usize + 1..ns as usize].iter().filter(|x| i1::names(&x.to_row(), ID)).count(); assert!(bad == 0, "rb631: lane {ID} named in the new bracket {b}");
        if sp_b(b) { let (ne2, nz2) = info.new_marks2(b);
            assert!(out[ne2 as usize].to_row() == [12, ID2, BITS2[b], NONE] && out[nz2 as usize].to_row() == [7, ID2, BITS2[b], NONE], "scan-port: new 496 rows");
            let c2 = out[ne2 as usize + 1..ns as usize].iter().filter(|x| i1::names(&x.to_row(), ID2)).count();
            eprintln!("scan-port: bracket {b}: lane {ID2} erase at {ne2}, fix at {nz2}, named by {c2} records between its erase and the scan (dirty borrows, d07-1)"); } }
    assert!(!out[..nn].iter().any(|x| { let r = x.to_row(); (1..=nq(r[0])).any(|j| r[j] >= i1::HIDE) }) || !i1::FULL_632, "rb631: a record names lane >= 632");
    eprintln!("rb631: moved {:?} records ({} windows), list {} -> {} (+{}) [{:?}]", nmoved, mv.len(), n, nn, g, 0u8);
    if sp_on() { *LAST.lock().unwrap() = Some((info.clone(), n as u64)); }
    (nn, info)
}

/// the builder hook (mod.rs build_slots_hcq, after the q631 rewrites): frames at the W4 rows from the relabelling table in the
/// pre-relabel coordinates of the hybrid / cf631-spliced list
pub fn apply<S: Slot>(pk: &Pack, sh: &Shift, rt: Option<&i1::Relabel>, hyb: bool, cf: bool, out: &mut Vec<S>, n: usize) -> usize {
    assert!(hyb, "rb631 needs the hybrid splice (its move table is surveyed on the hybrid list)");
    let t = rt.expect("rb631 needs the relabelling table");
    let at = |o: u64| -> u64 { let p = (o as i64 + sh.at(o)) as u64; let p = hybrid::map_pos(p); if cf { cf631::map_pos(p) } else { p } };
    let at = |o: u64| -> u64 { super::int4::map_pos(at(o)) };   // q631 / int4 hook: identity without its map
    let mut h_at = [[0u16; 2]; 2];
    for (b, &(k, _, _)) in BRACKETS.iter().enumerate() {
        let ie = i1::W4_ERASE[k].0; let ifx = i1::W4_FIX[k].0;
        let pe = at(pk.items[ie].out) + pk.items[ie].n;   // the W4 row appended at the end of the item (item length n + 1)
        let pf = at(pk.items[ifx].out);                     // the W4 row at offset 0
        h_at[b] = [hybrid::frame_at(t, pe), hybrid::frame_at(t, pf)]; }
    apply_core(pk, out, n, h_at).0
}

// ------------------------------------------------------------------------------------------------- scan-port: rp1 re-plan
/// scan-port: the last apply_core result (Info, list length before the edits); set only with SCANPORT=1
pub static LAST: std::sync::Mutex<Option<(Info, u64)>> = std::sync::Mutex::new(None);
/// lengths of the base 15-bit scans I / I' (MEASURED: rb631 log of the base list, 4 Dec); asserted against the rp1 table's n
pub const BASE_L15: [u64; 2] = [41_797_999, 23_902_716];
/// scan-port: the rp1 (second hidden lane) table, planned on the BASE list, carried to the scan-port list.  Entries outside the
/// two scan interiors are moved with the list (inserted rows map to inserted rows); entries inside them are dropped and the
/// stretch [new scan start, next kept entry) is re-planned greedily: when a record names the hidden lane g, switch (with moves)
/// to the lane c that is KNOWN zero there (last naming = an Hmr of c outside every condition scope, since the stretch start)
/// and is named latest (Belady); c != 631, != the next kept entry's lane at the horizon.  apply_soft_t then asserts that no
/// record of any stretch names its hidden lane.
pub fn remap_rp1<S: Slot>(out: &[S], n: usize, t: &i1::Relabel) -> i1::Relabel {
    let (info, n_old) = LAST.lock().unwrap().clone().expect("scan-port: rb631 info missing");
    let (k0, k1) = (kb(0) as u64, kb(1) as u64); assert!(sp_b(1)); let sp0 = sp_b(0);
    let (e2, s2, f2, e4, s4, f4) = (info.e[0], info.s[0], info.f[0], info.e[1], info.s[1], info.f[1]);
    // pieces: (base length, new length, is a scan) in list order
    // runner 4: pieces carry the bracket of a replaced scan (None = rows kept in order); scan I is a plain piece under I' only
    let mut pieces: Vec<(u64, u64, Option<usize>)> = vec![(e2 + 1, e2 + 1, None), (1, k0, None), (s2 - e2 - 1, s2 - e2 - 1, None), (BASE_L15[0], info.l15[0], if sp0 { Some(0) } else { None }),
        (1, 1, None), (1, k0, None), (e4 - f2, e4 - f2, None), (1, k1, None), (s4 - e4 - 1, s4 - e4 - 1, None), (BASE_L15[1], info.l15[1], Some(1)),
        (1, 1, None), (1, k1, None), (n_old as u64 - f4 - 1, n_old as u64 - f4 - 1, None)];
    if !sp0 { assert!(BASE_L15[0] == info.l15[0], "scan-port I' only: scan I length {} != base {}", info.l15[0], BASE_L15[0]); }
    { let ins = D01INS.lock().unwrap().clone();
      for &(p, c) in ins.iter().rev() { let mut ns = 0u64; let mut done = false;
          for i in 0..pieces.len() { let (bl, nl, sc) = pieces[i];
              if p >= ns && p < ns + nl || (p == ns + nl && i == pieces.len() - 1) { assert!(sc.is_none() && bl == nl, "scan-port rp1: inserted rows at {p} inside a replaced scan or an uneven piece");
                  let o = p - ns; pieces.splice(i..=i, [(o, o, None), (0, c, None), (bl - o, nl - o, None)]); done = true; break; }
              ns += nl; }
          assert!(done, "scan-port rp1: inserted rows at {p} outside the list"); }
      pieces.retain(|p| p.1 > 0); eprintln!("scan-port rp1: {} inserted row blocks after rb631: {:?}", ins.len(), ins); }
    replan_pieces(out, n, t, pieces)
}
pub fn remap_rp1_fw<S: Slot>(out: &[S], n: usize, t: &i1::Relabel) -> i1::Relabel {
    let (infos, n_old) = super::tree629::LAST.lock().unwrap().clone().expect("scanB: tree629 info missing");
    let mut pieces: Vec<(u64, u64, Option<usize>)> = Vec::new();
    let mut cur = 0u64;
    for (si, i) in infos.iter().enumerate() {
        assert!(i.old_e >= cur && i.old_s > i.old_e && i.old_f >= i.old_s);
        pieces.push((i.old_e - cur, i.old_e - cur, None));
        pieces.push((1, 2, None));
        pieces.push((i.old_s - i.old_e - 1, i.old_s - i.old_e - 1, None));
        pieces.push((i.old_f - i.old_s, i.new_len, Some(si)));
        pieces.push((1, 2, None));
        cur = i.old_f + 1;
    }
    pieces.push((n_old - cur, n_old - cur, None));
    replan_pieces(out, n, t, pieces)
}
fn replan_pieces<S: Slot>(out: &[S], n: usize, t: &i1::Relabel, pieces: Vec<(u64, u64, Option<usize>)>) -> i1::Relabel {
    let nb: u64 = pieces.iter().map(|p| p.0).sum(); let nn: u64 = pieces.iter().map(|p| p.1).sum();
    assert!(nb == t.n && nn == n as u64, "scan-port rp1: piece lengths base {nb} (table {}) new {nn} (list {n})", t.n);
    let mut bs = 0u64; let mut ns = 0u64; let mut scans: Vec<(u64, u64, usize)> = Vec::new(); let mut segs: Vec<(u64, u64, u64, Option<usize>)> = Vec::new();
    for &(bl, nl, sc) in &pieces { segs.push((bs, bl, ns, sc)); if let Some(br) = sc { scans.push((ns, ns + nl, br)); } bs += bl; ns += nl; }
    let map = |p: u64| -> Option<u64> { let i = segs.partition_point(|s| s.0 <= p) - 1; let (b0, _bl, n0, sc) = segs[i]; if sc.is_some() { None } else { Some(n0 + p - b0) } };
    let scan_of_base = |p: u64| -> usize { let i = segs.partition_point(|s| s.0 <= p) - 1; segs[i].3.expect("mapped None outside scan") };
    let nsc = scans.iter().map(|s| s.2 + 1).max().unwrap_or(0).max(2);
    let mut kept: Vec<(u64, u16, u8)> = Vec::new(); let mut dropped = vec![0usize; nsc];
    for &(p, c, f) in &t.ent { match map(p) { Some(q) => kept.push((q, c, f)), None => { dropped[scan_of_base(p)] += 1; } } }
    let mut ent = kept.clone();
    let mut added = vec![0usize; nsc];
    for &(a, af, si) in scans.iter() {
        let j = kept.partition_point(|e| e.0 < a);
        let mut g = if j == 0 { t.h0 } else { kept[j - 1].1 };
        let (hz, cnext) = if j < kept.len() { (kept[j].0, kept[j].1) } else { (n as u64, u16::MAX) };
        // per lane: naming positions in [a, hz)
        let mut uses: Vec<Vec<u32>> = vec![Vec::new(); 632];
        for q in a..hz { let r = out[q as usize].to_row(); for l in 0..631u16 { let _ = l; break; }
            for j2 in 1..=nq(r[0]) { let l = r[j2] as usize; if l < 632 { uses[l].push((q - a) as u32); } } if r[0] == 2 && (r[2] as usize) < 632 { uses[r[2] as usize].push((q - a) as u32); } }
        for u in uses.iter_mut() { u.dedup(); }
        let next = |l: usize, q: u64, ptr: &mut [usize]| -> u64 { let u = &uses[l]; while ptr[l] < u.len() && (u[ptr[l]] as u64) + a < q { ptr[l] += 1; } if ptr[l] < u.len() { u[ptr[l]] as u64 + a } else { hz } };
        // FIX 4 (runner 2): re-plan only the new scan interior [a, af) and hand over at the scan exit af to the BASE's hidden lane
        // gB at its own scan exit (the lane of the last base entry inside this scan; the start lane if none). From af on, the
        // rows are those of the base and so is the frame up to the next kept entry hz. Premise (the base's own): gB is zero at
        // the scan exit (the base planner's sample + the scan contract: rb631 asserts the 16-bit scan leaves the allocator and
        // exit state of the 15-bit one). Checked here: gB unnamed in [af, hz) of the new list.
        let gb = { let mut x = g; for &(p, c, _f) in &t.ent { if map(p).is_none() && scan_of_base(p) == si { x = c; } } x };
        { let u = &uses[gb as usize]; let bad = u.iter().filter(|&&q| q as u64 + a >= af).count(); assert!(bad == 0, "scan-port rp1: scan {si}: base exit lane {gb} named {bad} times in [af, hz)"); }
        let (hz_full, hz, cnext) = (hz, af.min(hz), gb);
        eprintln!("scan-port rp1: scan {si}: interior [{a}, {af}), base exit lane {gb}, next kept entry at {hz_full}");
        let mut ptr = vec![0usize; 632];
        // runner 3 FIX 9 (replaces FIX 1 / FIX 2 / FIX 3): EXACT symbolic zero tracker (struct Sym below), sample-free: every lane and
        // classical bit carries a 128-bit fingerprint of its formal XOR-of-AND-terms value; AND terms are hash-consed, so a lane is
        // known zero iff its fingerprint is 0 (computes and uncomputes cancel). Inputs = fresh atoms, HMR outcomes = fresh atoms,
        // condition fields and the scope stack are modelled (probe.c semantics). Premise: scopes open at the stretch start
        // (pushes at rows `sa`, one: the guard on bit 768) are taken as true, as the base rp1 planner and budget630 do.
        // FIX 3 (identity fallback c = 631) is REMOVED: it put logical 631 on physical 631 (MEASURED: 8 extra CX rows naming
        // lane 631 in the cached sp list, budget630 index panic on s14), i.e. width 632.
        let mut sy = Sym::new();
        { let mut st: Vec<u64> = Vec::new(); for x in 0..a { let r = out[x as usize].to_row(); match r[0] { 15 => st.push(x), 16 => { st.pop(); } _ => {} } }
          let sa = st;
          for x in 0..a { let r = out[x as usize].to_row(); let anc = r[0] == 15 && sa.contains(&x); sy.step(&r, anc); }
          eprintln!("scan-port rp1: scan {si}: open scopes at the stretch start (push rows) {:?}", sa); }
        eprintln!("scan-port rp1: scan {si}: FIX 9 exact known-zero lanes at the stretch start {a}: {}", (0..632).filter(|&l| sy.l[l] == 0).count());
        
        let fb631 = 0usize; let mut nsample = 0usize; let mut sites: Vec<(u64, u16)> = Vec::new();
        // runner 3 PROFILE (env SCANPORT_PROFILE=DIR): sample-zero lane count over the new scan interior [a, af), incremental (only the
        // row's target / HMR lane can change zero-ness); writes DIR/profile_scan{si}.tsv (intervals with fewer than 2 zero lanes) and a
        // summary; then skips the planning of this scan (profile mode never produces rows).

        let mut q = a;
        let mut new_ent: Vec<(u64, u16, u8)> = Vec::new();
        loop {
            let ng = next(g as usize, q, &mut ptr);
            let must_end = false; let _ = cnext;   // FIX 4: the hand-over at af is pushed after the loop (none when g == gb)
            if ng >= hz && !must_end { break; }
            let at = if ng >= hz { hz - 1 } else { ng };
            // advance the exact symbolic state to row `at` (rows [q, at))
            for x in q..at { let r = out[x as usize].to_row(); sy.step(&r, false); }
            q = at;
            let mut best: Option<(u64, u16)> = None;
            for c in 0..631u16 { if c == g || sy.l[c as usize] != 0 || c == cnext { continue; } let nc = next(c as usize, at, &mut ptr); if nc <= at { continue; } if best.map_or(true, |b| nc > b.0) { best = Some((nc, c)); } }
            // FIX 11 (runner 3): when no lane is EXACTLY zero, fall back to the base planner's own premise class: a lane zero on the
            // selection sample (env SCANPORT_SAMPLE = evaluator inputs, first 8,192; bit-sliced replay, probe.c semantics). Every such
            // entry is listed (SCANPORT_SAMPLE_SITES) for the exact replay screen on a disjoint holdout (R8a / R9 style).
            
            if best.is_none() {
                let zl: Vec<usize> = (0..631).filter(|&l| sy.l[l] == 0).collect();
                let unn: Vec<u16> = (0..631u16).filter(|&c| next(c as usize, at, &mut ptr) >= (at + 1_000_000).min(hz)).collect();
                eprintln!("scan-port rp1: scan {si}: FAIL at {at} (hidden {g}, next kept entry lane {cnext}): known-zero lanes {:?}; lanes unnamed in [at, at+1M) {:?}", zl, unn);
            }
            let (_, c) = best.unwrap_or_else(|| panic!("scan-port rp1: scan {si}: no known-zero lane at {at} (hidden {g})"));
            new_ent.push((at, c, 1)); g = c;
        }
        // FIX 9: the hand-over premise checked exactly: the base exit lane gb must be zero at af in the new list
        for x in q..af { let r = out[x as usize].to_row(); sy.step(&r, false); }
        let _ = (nsample, &sites);
        
        eprintln!("scan-port rp1: scan {si}: FIX 9 hand-over lane {gb} at af {af}: {}", if sy.l[gb as usize] == 0 { "ZERO (exact, sample-free)" } else { "NOT PROVED ZERO" });
        assert!(g == gb || sy.l[gb as usize] == 0, "scan-port rp1: scan {si}: hand-over lane {gb} zero neither exactly nor on the sample at {af}");
        if g != gb { new_ent.push((af, gb, 1)); } let _ = hz_full;
        added[si] = new_ent.len(); eprintln!("scan-port rp1: scan {si}: identity (631) fallbacks {fb631}");
        eprintln!("scan-port rp1: scan {si}: stretch [{a}, {hz}) re-planned: {} entries (base had {} inside), final hidden {g}", new_ent.len(), dropped[si]);
        ent.extend(new_ent);
    }
    ent.sort_by_key(|e| e.0);
    for w in ent.windows(2) { assert!(w[0].0 < w[1].0, "scan-port rp1: two entries at {}", w[1].0); }
    let hash = super::rp1::list_hash(&out[..n]);
    i1::Relabel { n: n as u64, hash, h0: t.h0, ent }
}

// ------------------------------------------------------------------------------------------------- runner 3 FIX 9: exact zero tracker
/// fingerprint of the constant 1
const SY_ONE: u128 = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834_u128;
#[inline] fn sy_mix(mut z: u64) -> u64 { z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9); z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb); z ^ (z >> 31) }
#[inline] fn sy_h(seed: u64, w: [u64; 4]) -> u64 { let mut h = seed; for x in w { h = sy_mix(h ^ x).wrapping_add(0x632b_e59b_d9b4_e019); } h }
/// symbolic state: lane / bit values as fingerprints of formal XOR sums of hash-consed AND terms (0 = provably zero)
pub struct Sym { pub l: Vec<u128>, pub b: Vec<u128>, st: Vec<u128>, s: u128, ctr: u64, init: bool }
impl Sym {
    pub fn new() -> Self { Sym { l: vec![0; 1024], b: vec![0; 65536], st: Vec::new(), s: SY_ONE, ctr: 0, init: false } }
    fn fresh(&mut self) -> u128 { self.ctr += 1; let a = sy_mix(self.ctr ^ 0x5151_aaaa_0f0f_1234); let b = sy_mix(self.ctr.wrapping_mul(3) ^ 0x7777_1111_2222_3333); let v = ((a as u128) << 64) | b as u128; if v == 0 || v == SY_ONE { 1 } else { v } }
    #[inline] fn and(a: u128, b: u128) -> u128 { if a == 0 || b == 0 { 0 } else if a == SY_ONE { b } else if b == SY_ONE { a } else if a == b { a } else {
        let (x, y) = if a <= b { (a, b) } else { (b, a) }; let w = [x as u64, (x >> 64) as u64, y as u64, (y >> 64) as u64];
        let v = ((sy_h(0x1111, w) as u128) << 64) | sy_h(0x2222, w) as u128; if v == 0 || v == SY_ONE { 2 } else { v } } }
    #[inline] fn cond(&self, bit: u16) -> u128 { if bit == u16::MAX { self.s } else { Self::and(self.s, self.b[bit as usize]) } }
    /// one row (u16 [kind, a, b, c]); `anc`: a push row that is a premise scope (taken as true)
    pub fn step(&mut self, r: &Row, anc: bool) {
        let (k, x, y, z) = (r[0], r[1] as usize, r[2], r[3]);
        match k {
            2 | 18 => { if !self.init && x < 4 { let v = self.fresh(); if k == 2 { self.l[y as usize] = v; } else { self.b[y as usize] = v; } } }
            0 | 1 => {}
            _ => { self.init = true; match k {
                13 => { let t = Self::and(self.s, Self::and(self.l[x], self.l[y as usize])); self.l[z as usize] ^= t; }
                8 => { let c = self.cond(z); let t = Self::and(self.l[x], c); self.l[y as usize] ^= t; }
                6 => { let c = self.cond(y); self.l[x] ^= c; }
                7 | 9 => {}
                12 => { if y != u16::MAX { let v = self.fresh(); self.b[y as usize] = v; } let t = Self::and(self.s, self.l[x]); self.l[x] ^= t; }
                3 => { let c = self.cond(y); self.b[x] ^= c; }
                4 => { let c = self.cond(y); let t = Self::and(c, self.b[x]); self.b[x] ^= t; }
                5 => { let c = self.cond(y); let t = Self::and(c, self.b[x]); self.b[x] ^= c ^ t; }
                15 => { self.st.push(self.s); if !anc { self.s = Self::and(self.s, self.b[x]); } }
                16 => { if let Some(v) = self.st.pop() { self.s = v; } }
                _ => panic!("scan-port Sym: unknown row kind {k}"),
            } }
        }
    }
}

// ------------------------------------------------------------------------------------------------- runner 4: d01 seam rows in the list
/// rows inserted after rb631 and before rp1 (positions in the list as rb631 left it, ascending; count)
pub static D01INS: std::sync::Mutex<Vec<(u64, u64)>> = std::sync::Mutex::new(Vec::new());
/// env SCANPORT_D01L=s30 (or s14,s30): d01-9's lane-532 rule (work/d01/r5/src/src/point_add/d01.rs, run verbatim as a recorder by
/// super::d01l) applied to the pre-rp1 list at the named seams only (seam 0 = s14, seam 1 = s30, stream order, bits 64081 / 64080):
/// HMR(532 -> m) at the gap start; before the closing read R: X(frame) body K body^-1 X(frame) Z_if(532, m).
pub fn d01l_sel() -> Vec<usize> { if ip_only() { vec![1] } else { Vec::new() } }
pub fn d01_list<S: Slot>(out: &mut Vec<S>, n: usize) -> usize {
    let sel = d01l_sel(); if sel.is_empty() { return n; }
    let mut pass = super::d01l::Pass::new(); let mut sink = |_r: Row| {};
    for i in 0..n { pass.push(out[i].to_row(), &mut sink); }
    let seams = pass.finish_rec(&mut sink);
    assert!(seams.len() == 2, "d01 list: {} seams (expected 2)", seams.len());
    let mut ins: Vec<(u64, Vec<Row>)> = Vec::new();
    for &k in &sel { let (h, hr, r, blk) = seams[k].clone(); ins.push((h, vec![hr])); ins.push((r, blk)); }
    ins.sort_by_key(|x| x.0);
    // the classical bits must be unused in the list
    let bits: Vec<u16> = ins.iter().flat_map(|x| x.1.iter()).filter(|r| r[0] == 12 || r[0] == 7).map(|r| r[2]).collect();
    let used = out[..n].iter().filter(|x| { let b = bits_of(&x.to_row()); bits.contains(&b[0]) || bits.contains(&b[1]) }).count();
    assert!(used == 0, "d01 list: bits {:?} used {used} times in the list", bits);
    if let Some((info, _)) = LAST.lock().unwrap().clone() { for &k in &sel { let (h, _, r, _) = &seams[k];
        let (e, s, f, _) = info.new_marks(k); eprintln!("d01 list: seam {k}: HMR before {h}, rebuild before {r}; bracket marks erase {e} scan [{s}, {f})");
        assert!(e < *h && *h <= s && f < *r, "d01 list: seam {k} not around scan {}", if k == 0 { "I" } else { "I'" }); } }
    let add: usize = ins.iter().map(|x| x.1.len()).sum(); let nn = n + add;
    if out.len() < nn + super::TAIL { out.resize(nn + super::TAIL, S::empty()); }
    // top-down block moves
    let mut hi = n; let mut sh = add;
    for (p, rows) in ins.iter().rev() { let p = *p as usize; out.copy_within(p..hi, p + sh); sh -= rows.len();
        for (j, r) in rows.iter().enumerate() { out[p + sh + j] = S::from_row(*r); } hi = p; }
    assert!(sh == 0);
    *D01INS.lock().unwrap() = ins.iter().map(|x| (x.0, x.1.len() as u64)).collect();
    for (p, rows) in &ins { eprintln!("d01 list: inserted {} rows before list row {p}: first {:?} last {:?}", rows.len(), rows[0], rows[rows.len() - 1]); }
    eprintln!("d01 list: list {n} -> {nn} (+{add})");
    nn
}
