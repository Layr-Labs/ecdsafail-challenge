//! In-memory forward (`s03.fw`, `s19.fw`), scan-port (`s30_ip26_fixed`), and `fsbpk`
//! 630-slot re-packing (`s03_b15.fin`, `s19_bp15.fin`, `s30_ip.fin`) without filesystem I/O or `std::env::set_var`.
#![allow(dead_code, unused)]

use super::aux629::AuxData;
use super::post_pass::{self, R8};
use super::{apply_rb_to_pre_rb, build_pre_rb_hcq, build_slots_hcq, finish_slots_from_pre_rb, finish_slots_from_pre_rb_ref, finish_slots_post_rb, finish_slots_post_rb_ref, composition, hybrid, cf631, q631, rb631, Row, TAIL};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};

const N16: u16 = u16::MAX;
const NONE: usize = 65535;
const NQ: usize = 1024;
const NL: usize = 631;
const ONE: u64 = 0x9e37_79b9_7f4a_7c15;

static SCAN_MODE: AtomicU8 = AtomicU8::new(0); // 0=None, 1=Fw, 2=IpOnly
static CAP_S20: AtomicBool = AtomicBool::new(false);

pub fn is_fw() -> bool {
    SCAN_MODE.load(Ordering::Relaxed) == 1
}
pub fn is_ip() -> bool {
    SCAN_MODE.load(Ordering::Relaxed) == 2
}
pub fn capture_s20_sg() -> bool {
    CAP_S20.load(Ordering::Relaxed)
}

struct ModeGuard(u8);
impl ModeGuard {
    fn enter(mode: u8) -> Self {
        let prev = SCAN_MODE.swap(mode, Ordering::SeqCst);
        Self(prev)
    }
}
impl Drop for ModeGuard {
    fn drop(&mut self) {
        SCAN_MODE.store(self.0, Ordering::SeqCst);
    }
}

pub const S01_B15_PRE: [Row; 17] = [
    [12, 503, 11847, 65535],
    [12, 502, 11855, 65535],
    [12, 501, 11863, 65535],
    [12, 500, 11871, 65535],
    [12, 499, 11879, 65535],
    [12, 504, 10862, 65535],
    [12, 505, 10863, 65535],
    [12, 506, 10864, 65535],
    [12, 507, 10865, 65535],
    [12, 508, 10866, 65535],
    [12, 509, 10867, 65535],
    [12, 510, 10868, 65535],
    [12, 511, 10869, 65535],
    [12, 498, 11887, 65535],
    [12, 497, 64086, 65535],
    [8, 549, 498, 65535],
    [8, 498, 549, 65535],
];

pub const S17_BP15_PRE: [Row; 19] = [
    [12, 503, 11851, 65535],
    [16, 65535, 65535, 65535],
    [8, 541, 503, 65535],
    [8, 503, 541, 65535],
    [15, 768, 65535, 65535],
    [12, 502, 11859, 65535],
    [12, 501, 11867, 65535],
    [12, 500, 11875, 65535],
    [12, 499, 11883, 65535],
    [12, 504, 11346, 65535],
    [12, 505, 11347, 65535],
    [12, 506, 11348, 65535],
    [12, 507, 11349, 65535],
    [12, 508, 11350, 65535],
    [12, 509, 11351, 65535],
    [12, 510, 11352, 65535],
    [12, 511, 11353, 65535],
    [12, 498, 11889, 65535],
    [12, 497, 64087, 65535],
];

pub const S17_BP15_FIN: [Row; 19] = [
    [12, 503, 11851, 65535],
    [16, 65535, 65535, 65535],
    [8, 612, 503, 65535],
    [8, 503, 612, 65535],
    [15, 768, 65535, 65535],
    [12, 502, 11859, 65535],
    [12, 501, 11867, 65535],
    [12, 570, 11875, 65535],
    [12, 499, 11883, 65535],
    [12, 504, 11346, 65535],
    [12, 505, 11347, 65535],
    [12, 506, 11348, 65535],
    [12, 507, 11349, 65535],
    [12, 508, 11350, 65535],
    [12, 509, 11351, 65535],
    [12, 621, 11352, 65535],
    [12, 511, 11353, 65535],
    [12, 624, 11889, 65535],
    [12, 497, 64087, 65535],
];

pub const H496IP: Row = [12, 496, 64089, 65535];
pub const H532IP: Row = [12, 532, 64080, 65535];

// ---------------- fsB/pk exact state machine (NL = 631, NSLOT = 630, SWAPK = 0, PREMISE768 = true) ----------------

#[inline]
fn fsb_mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
#[inline]
fn fsb_and(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 {
        return 0;
    }
    if a == ONE {
        return b;
    }
    if b == ONE {
        return a;
    }
    if a == b {
        return a;
    }
    let (x, y) = if a < b { (a, b) } else { (b, a) };
    let h = fsb_mix(fsb_mix(x ^ 0x5851_f42d_4c95_7f2d) ^ y.rotate_left(17));
    if h == 0 || h == ONE {
        0x1234_5678_9abc_def1
    } else {
        h
    }
}

#[derive(Clone)]
pub struct FsbT {
    st: Vec<Vec<(u64, u64)>>,
    stack: Vec<u64>,
    touched: HashMap<u64, Vec<usize>>,
    nextid: u64,
    ctr: u64,
    bits: Vec<u64>,
    zr: [u64; 10],
}

impl FsbT {
    fn new() -> Self {
        let mut t = Self {
            st: vec![vec![(0u64, 0u64)]; NQ],
            stack: vec![0],
            touched: Default::default(),
            nextid: 1,
            ctr: 0,
            bits: vec![0; 65536],
            zr: [0; 10],
        };
        for l in 0..NL {
            t.upd(l);
        }
        t
    }
    #[inline]
    fn fresh(&mut self) -> u64 {
        self.ctr += 1;
        let h = fsb_mix(self.ctr ^ 0xd1b5_4a32_d192_ed03);
        if h == 0 || h == ONE {
            fsb_mix(h ^ 7)
        } else {
            h
        }
    }
    #[inline]
    fn val(&self, l: usize) -> u64 {
        self.st[l].last().unwrap().1
    }
    #[inline]
    fn upd(&mut self, l: usize) {
        if l >= NL {
            return;
        }
        let (w, b) = (l / 64, 1u64 << (l % 64));
        if self.st[l].iter().all(|e| e.1 == 0) {
            self.zr[w] |= b;
        } else {
            self.zr[w] &= !b;
        }
    }
    #[inline]
    fn isz(&self, l: usize) -> bool {
        (self.zr[l / 64] >> (l % 64)) & 1 == 1
    }
    fn set(&mut self, l: usize, h: u64) {
        let cur = *self.stack.last().unwrap();
        let e = self.st[l].last_mut().unwrap();
        if e.0 == cur {
            e.1 = h;
        } else {
            self.st[l].push((cur, h));
            self.touched.entry(cur).or_default().push(l);
        }
        let n = self.st[l].len();
        if n >= 2 && self.st[l][n - 1].0 == cur && self.st[l][n - 2].1 == h {
            self.st[l].pop();
        }
        self.upd(l);
    }
    #[inline]
    fn bit(&mut self, b: usize) -> u64 {
        if b == NONE {
            return ONE;
        }
        if self.bits[b] == 0 {
            self.bits[b] = self.fresh();
        }
        self.bits[b]
    }
    #[inline]
    fn wbit(&mut self, b: usize) {
        if b != NONE && b < self.bits.len() {
            let f = self.fresh();
            self.bits[b] = f;
        }
    }
    fn step(&mut self, r: &Row) {
        let (k, x, y, z) = (r[0] as usize, r[1] as usize, r[2] as usize, r[3] as usize);
        match k {
            1 | 18 | 0 | 17 => {}
            2 => {
                if y < NQ {
                    let f = self.fresh();
                    self.st[y] = vec![(0, f)];
                    self.upd(y);
                }
            }
            3 | 4 | 5 => self.wbit(x),
            6 => {
                let c = self.bit(y);
                let h = self.val(x) ^ c;
                self.set(x, h);
            }
            7 | 9 | 14 => {}
            8 => {
                let c = if z == NONE {
                    self.val(x)
                } else {
                    let b = self.bit(z);
                    fsb_and(b, self.val(x))
                };
                let h = self.val(y) ^ c;
                self.set(y, h);
            }
            10 => {
                let (a, b) = (self.val(x), self.val(y));
                self.set(x, b);
                self.set(y, a);
            }
            11 => self.set(x, 0),
            12 => {
                self.set(x, 0);
                self.wbit(y);
            }
            13 => {
                let h = self.val(z) ^ fsb_and(self.val(x), self.val(y));
                self.set(z, h);
            }
            15 => {
                let p = *self.stack.last().unwrap();
                if x == 768 {
                    self.stack.push(p);
                } else {
                    let id = self.nextid;
                    self.nextid += 1;
                    self.stack.push(id);
                }
            }
            16 => {
                let s = self.stack.pop().unwrap();
                let p = *self.stack.last().unwrap();
                if s == p {
                    return;
                }
                let mut ls = self.touched.remove(&s).unwrap_or_default();
                ls.sort_unstable();
                ls.dedup();
                for l in ls {
                    let n = self.st[l].len();
                    if n == 0 || self.st[l][n - 1].0 != s {
                        continue;
                    }
                    let (_, hin) = self.st[l].pop().unwrap();
                    let hout = self.st[l].last().unwrap().1;
                    let m = if hin == hout { hin } else { self.fresh() };
                    let e = self.st[l].last_mut().unwrap();
                    if e.0 == p {
                        e.1 = m;
                    } else if m != hout {
                        self.st[l].push((p, m));
                        self.touched.entry(p).or_default().push(l);
                    }
                    self.upd(l);
                }
            }
            _ => panic!("fsbpk: unknown row kind {k}"),
        }
    }
}

#[inline]
fn lane_fields(k: usize) -> &'static [usize] {
    match k {
        13 | 14 => &[1, 2, 3],
        8 | 9 | 10 => &[1, 2],
        6 | 7 | 11 | 12 => &[1],
        2 => &[2],
        _ => &[],
    }
}

fn named_nl(r: &Row) -> Vec<usize> {
    lane_fields(r[0] as usize)
        .iter()
        .map(|&i| r[i] as usize)
        .filter(|&m| m != NONE && m < NL)
        .collect()
}

#[derive(Clone)]
pub struct FsbEntry {
    pub t: FsbT,
    pub slot: Vec<usize>,
    pub own: Vec<usize>,
    pub gpos: u64,
}

#[derive(Clone)]
pub struct FsbTracker {
    t: FsbT,
    slot: Vec<usize>,
    own: Vec<usize>,
    pub gpos: u64,
}

impl FsbTracker {
    pub fn new() -> Self {
        Self {
            t: FsbT::new(),
            slot: vec![NONE; NL],
            own: vec![NONE; 1024],
            gpos: 0,
        }
    }
    #[inline]
    pub fn step(&mut self, r_pre: Row, r_fin: Row) {
        assert_eq!(r_pre[0], r_fin[0], "fsbpk mismatch at gpos {}", self.gpos);
        let k = r_pre[0] as usize;
        for &i in lane_fields(k) {
            let l = r_pre[i] as usize;
            if l < NL {
                let s = r_fin[i] as usize;
                self.slot[l] = s;
                self.own[s] = l;
            }
        }
        self.t.step(&r_pre);
        self.gpos += 1;
    }
    pub fn snapshot(self) -> FsbEntry {
        FsbEntry {
            t: self.t,
            slot: self.slot,
            own: self.own,
            gpos: self.gpos,
        }
    }
}

pub fn pack_fsb(entry: FsbEntry, rows: &[Row], exit_bmap: &[u16; NL]) -> Vec<Row> {
    const NSLOT: usize = 630;
    let mut t = entry.t;
    let slot = entry.slot;
    let own = entry.own;

    let mut free = [0u64; 16];
    for s in 0..NSLOT {
        free[s / 64] |= 1u64 << (s % 64);
    }
    let mut map = vec![NONE; NL];
    let mut inuse = 0usize;
    let mut nvirt = 0usize;
    for l in 0..NL {
        if t.isz(l) {
            continue;
        }
        let s = slot[l];
        if s == NONE || own[s] != l {
            continue;
        }
        map[l] = s;
        inuse += 1;
        if s < NSLOT {
            free[s / 64] &= !(1u64 << (s % 64));
        }
    }
    let fl = |m: &[u64; 16]| -> Option<usize> {
        for w in 0..16 {
            if m[w] != 0 {
                return Some(w * 64 + m[w].trailing_zeros() as usize);
            }
        }
        None
    };

    let mut out = Vec::with_capacity(rows.len() + 512);
    for &r in rows {
        let k = r[0] as usize;
        let nm = named_nl(&r);
        let mut o = r;
        for &i in lane_fields(k) {
            let l = r[i] as usize;
            if l >= NL {
                continue;
            }
            if map[l] == NONE {
                let s = match fl(&free) {
                    Some(s) => {
                        free[s / 64] &= !(1u64 << (s % 64));
                        s
                    }
                    None => {
                        nvirt += 1;
                        NSLOT - 1 + nvirt
                    }
                };
                map[l] = s;
                inuse += 1;
            }
            o[i] = map[l] as u16;
        }
        out.push(o);
        t.step(&r);
        let rel: Vec<usize> = if k == 16 { (0..NL).collect() } else { nm };
        for l in rel {
            if map[l] != NONE && t.isz(l) {
                let s = map[l];
                map[l] = NONE;
                inuse -= 1;
                if s < NSLOT {
                    free[s / 64] |= 1u64 << (s % 64);
                }
            }
        }
    }
    let _ = inuse;

    // Exit glue matching fsB/pk/src/main.rs (SWAPK = 0 => 3 CX per swap)
    assert_eq!(nvirt, 0, "fsbpk: virtual slots used ({nvirt})");
    let mut tgt = vec![NONE; NL];
    let mut bset = vec![false; 1024];
    for l in 0..NL {
        if exit_bmap[l] != N16 {
            let s = exit_bmap[l] as usize;
            tgt[l] = s;
            bset[s] = true;
        }
    }
    let mut want = vec![NONE; 1 << 16];
    let mut cur = vec![NONE; 1 << 16];
    for l in 0..NL {
        if map[l] != NONE {
            cur[map[l]] = l;
        }
    }
    for l in 0..NL {
        if map[l] == NONE || tgt[l] == NONE {
            continue;
        }
        want[tgt[l]] = l;
    }
    for l in 0..NL {
        if map[l] == NONE || tgt[l] != NONE {
            continue;
        }
        let s = if map[l] < NSLOT && !bset[map[l]] && want[map[l]] == NONE {
            map[l]
        } else {
            (0..NSLOT)
                .find(|&s| !bset[s] && want[s] == NONE && cur[s] == NONE)
                .or_else(|| (0..NSLOT).find(|&s| !bset[s] && want[s] == NONE))
                .expect("no exit slot")
        };
        want[s] = l;
    }
    for s in 0..(1usize << 16) {
        let l = want[s];
        if l == NONE {
            continue;
        }
        let from = map[l];
        if from == s {
            continue;
        }
        for (x, y) in [(from, s), (s, from), (from, s)] {
            out.push([8, x as u16, y as u16, N16]);
        }
        let m = cur[s];
        cur[s] = l;
        cur[from] = m;
        map[l] = s;
        if m != NONE {
            map[m] = from;
        }
    }
    out
}

// ---------------- Shared spdump helpers ----------------

#[inline]
fn eq_r8(a: &[R8], b: &[R8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.0 == y.0)
}
fn find_r8(rows: &[R8], r: Row) -> Vec<usize> {
    rows.iter()
        .enumerate()
        .filter(|x| x.1 .0 == r)
        .map(|x| x.0)
        .collect()
}
fn find_row(rows: &[Row], r: Row) -> Vec<usize> {
    rows.iter()
        .enumerate()
        .filter(|x| *x.1 == r)
        .map(|x| x.0)
        .collect()
}
fn find_pat(h: &[Row], pat: &[Row], lo: usize, hi: usize) -> Vec<usize> {
    let hi = hi.min(h.len().saturating_sub(pat.len()));
    (lo..=hi)
        .filter(|&i| h[i] == pat[0] && h[i..i + pat.len()] == pat[..])
        .collect()
}

fn regions(b: &[R8], n: &[R8]) -> Vec<(usize, usize, usize, usize)> {
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    const SIG: usize = 4096;
    loop {
        while i < b.len() && j < n.len() && b[i].0 == n[j].0 {
            i += 1;
            j += 1;
        }
        if i == b.len() && j == n.len() {
            break;
        }
        let mut m = 1usize;
        let mut found = None;
        let mut gave_up = false;
        while found.is_none() && !gave_up {
            let x = if i + m + SIG <= b.len() {
                i + m
            } else if m != usize::MAX && b.len() >= SIG && b.len() - SIG > i {
                let x = b.len() - SIG;
                m = x - i;
                x
            } else {
                gave_up = true;
                continue;
            };
            let sig = &b[x..x + SIG];
            if n.len() < SIG + j {
                gave_up = true;
                continue;
            }
            let lo = j;
            let hi = (j + m + 64_000_000).min(n.len() - SIG);
            let mut best: Option<usize> = None;
            for y in lo..=hi {
                if n[y].0 == sig[0].0 && eq_r8(&n[y..y + SIG], sig) {
                    let d = (y as i64 - (j + m) as i64).abs();
                    if best.map_or(true, |bb| d < (bb as i64 - (j + m) as i64).abs()) {
                        best = Some(y);
                    }
                    if y > j + m {
                        break;
                    }
                }
            }
            if let Some(y) = best {
                found = Some((x, y));
            } else if x + SIG == b.len() {
                gave_up = true;
            } else {
                m *= 2;
            }
        }
        let (mut x, mut y) = match found {
            Some(f) => f,
            None => {
                let s = b[i..]
                    .iter()
                    .rev()
                    .zip(n[j..].iter().rev())
                    .take_while(|(p, q)| p.0 == q.0)
                    .count();
                (b.len() - s, n.len() - s)
            }
        };
        while x > i && y > j && b[x - 1].0 == n[y - 1].0 {
            x -= 1;
            y -= 1;
        }
        out.push((i, x, j, y));
        i = x;
        j = y;
    }
    out
}

fn anchored_cuts(
    bc: &[usize],
    ca: usize,
    cb: usize,
    na: usize,
    nb: usize,
    regs: &[(usize, usize, usize, usize)],
    ns: &[R8],
) -> Vec<usize> {
    let mut a: Vec<usize> = Vec::new();
    for &c in bc.iter().filter(|&&c| c >= ca && c <= cb) {
        if regs.iter().any(|&(bi, bx, _, _)| bi < c && c < bx) {
            continue;
        }
        let after = regs
            .iter()
            .filter(|&&(bi, bx, _, _)| bx <= c && !(bi == bx && bx == c))
            .last();
        let sh: i64 = match after {
            Some(&(_, bx, _, ny)) => ny as i64 - bx as i64,
            None => regs
                .iter()
                .find(|&&(bi, _, _, _)| bi >= c)
                .map_or(0, |&(bi, _, nj, _)| nj as i64 - bi as i64),
        };
        let p = (c as i64 + sh - na as i64) as usize;
        if a.last().map_or(true, |&l| p > l) {
            a.push(p);
        }
    }
    assert!(a.first() == Some(&0) && a.last() == Some(&(nb - na)));
    let mut out = vec![0usize];
    for w in a.windows(2) {
        if w[1] - w[0] > post_pass::CUT_HI {
            let sub = post_pass::cuts(&ns[w[0]..w[1]]);
            for &x in &sub[1..] {
                out.push(w[0] + x);
            }
        } else {
            out.push(w[1]);
        }
    }
    out
}

fn run_group(rows: &[R8], cuts: &[usize], threads: usize) -> Vec<Row> {
    let nc = cuts.len() - 1;
    let outs: Vec<std::sync::Mutex<Option<Vec<Row>>>> =
        (0..nc).map(|_| std::sync::Mutex::new(None)).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || loop {
        let k = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        if k >= nc {
            break;
        }
        let inp: Vec<Row> = rows[cuts[k]..cuts[k + 1]].iter().map(|r| r.0).collect();
        *outs[k].lock().unwrap() = Some(post_pass::run_chunk(inp, post_pass::RECIPE));
    };
    std::thread::scope(|sc| {
        for _ in 1..threads.max(1).min(nc) {
            if std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(sc, &work)
                .is_err()
            {
                break;
            }
        }
        work();
    });
    outs.into_iter()
        .flat_map(|m| m.into_inner().unwrap().unwrap())
        .collect()
}

fn sim_slice(
    rows: &[Row],
    mut q: Vec<u64>,
    mut b: Vec<u64>,
    seed: u64,
) -> (Vec<u64>, Vec<u64>, Vec<u32>, usize) {
    let mut scope: u64 = !0u64;
    let mut stk: Vec<u64> = vec![!0u64, !0u64];
    let mut hcnt = vec![0u32; 65536];
    let mut nhmr = 0usize;
    let c_of = |bit: u16, sc: u64, bv: &[u64]| -> u64 {
        if bit == N16 { sc } else { sc & bv[bit as usize] }
    };
    for &r in rows {
        let (k, x, y, z) = (r[0], r[1] as usize, r[2], r[3]);
        match k {
            0 | 1 | 2 | 18 => {}
            13 => {
                q[z as usize] ^= q[x] & q[y as usize] & scope;
            }
            8 => {
                let c = c_of(z, scope, &b);
                q[y as usize] ^= q[x] & c;
            }
            6 => {
                let c = c_of(y, scope, &b);
                q[x] ^= c;
            }
            7 | 9 | 14 => {}
            10 => {
                let yi = y as usize;
                let t = (q[x] ^ q[yi]) & scope;
                q[x] ^= t;
                q[yi] ^= t;
            }
            11 => {
                q[x] &= !scope;
            }
            12 => {
                nhmr += 1;
                let cnt = if y != N16 {
                    let c = hcnt[y as usize];
                    hcnt[y as usize] = c.wrapping_add(1);
                    c
                } else {
                    nhmr as u32
                };
                let mut zz = seed ^ ((y as u64) << 32) ^ (cnt as u64);
                zz = (zz ^ (zz >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                zz = (zz ^ (zz >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                let rv = zz ^ (zz >> 31);
                if y != N16 {
                    let yi = y as usize;
                    b[yi] = (b[yi] & !scope) ^ (rv & scope);
                }
                q[x] &= !scope;
            }
            3 => {
                let c = c_of(y, scope, &b);
                b[x] ^= c;
            }
            4 => {
                let c = c_of(y, scope, &b);
                b[x] &= !c;
            }
            5 => {
                let c = c_of(y, scope, &b);
                b[x] |= c;
            }
            15 => {
                stk.push(scope);
                scope &= b[x];
            }
            16 => {
                stk.pop();
                scope = *stk.last().unwrap_or(&!0u64);
            }
            _ => panic!("sim_slice unknown {k}"),
        }
    }
    (q, b, hcnt, nhmr)
}

fn check_flip(tb: &[Row], tn: &[Row], swap_rows: &[Row], flip: &[u16], trials: u64) -> bool {
    for trial in 0..trials {
        let mut sd = 0x9E37_79B9_7F4A_7C15u64.wrapping_add(trial.wrapping_mul(0xBF58_476D_1CE4_E5B9));
        let mut next = || -> u64 {
            sd ^= sd << 13;
            sd ^= sd >> 7;
            sd ^= sd << 17;
            sd.wrapping_mul(0x2545_F491_4F6C_DD1D)
        };
        let qt: Vec<u64> = (0..1024).map(|_| next()).collect();
        let mut bt: Vec<u64> = (0..65536).map(|_| next()).collect();
        bt[768] = !0u64;
        let hs = next();
        let (mut qm, _, _, _) = sim_slice(swap_rows, qt.clone(), bt.clone(), hs);
        for &l in flip {
            qm[l as usize] ^= !0u64;
        }
        let (qbf, bbf, hcb, _) = sim_slice(tb, qm, bt.clone(), hs);
        let (qnt, bnt, hcn, _) = sim_slice(tn, qt, bt, hs);
        if hcb[..65400] != hcn[..65400] || qbf[..632] != qnt[..632] || bbf[..65400] != bnt[..65400]
        {
            return false;
        }
    }
    true
}

fn reconcile_tail_x(seg: &str, tb: &[Row], tn: &[Row], swap_rows: &[Row]) -> Vec<Row> {
    if tb == tn && swap_rows.is_empty() {
        return Vec::new();
    }
    let k0 = tb.iter().zip(tn.iter()).take_while(|(a, b)| a == b).count();
    let mut xpar = [0u8; 632];
    for r in tb {
        if r[0] == 6 && r[2] == N16 && (r[1] as usize) < 632 {
            xpar[r[1] as usize] ^= 1;
        }
    }
    for r in tn {
        if r[0] == 6 && r[2] == N16 && (r[1] as usize) < 632 {
            xpar[r[1] as usize] ^= 1;
        }
    }
    let flip_xp: Vec<u16> = (0..632u16).filter(|&l| xpar[l as usize] == 1).collect();
    let finish = |fl: &[u16]| -> Vec<Row> {
        let mut out = swap_rows.to_vec();
        out.extend(fl.iter().map(|&l| [6, l, N16, N16]));
        out
    };
    let mut cands: Vec<Vec<u16>> = vec![Vec::new()];
    if let Some(&r) = tn.get(k0) {
        if r[0] == 6 && r[2] == N16 && r[1] < 632 {
            cands.push(vec![r[1]]);
        }
    }
    if let Some(&r) = tb.get(k0) {
        if r[0] == 6 && r[2] == N16 && r[1] < 632 {
            cands.push(vec![r[1]]);
        }
    }
    if !flip_xp.is_empty() {
        cands.push(flip_xp.clone());
        if flip_xp.len() <= 8 {
            for mask in 1usize..(1usize << flip_xp.len()) {
                let sub: Vec<u16> = (0..flip_xp.len())
                    .filter(|&i| (mask >> i) & 1 == 1)
                    .map(|i| flip_xp[i])
                    .collect();
                cands.push(sub);
            }
        }
    }
    for cand in &cands {
        if check_flip(tb, tn, swap_rows, cand, 1) && check_flip(tb, tn, swap_rows, cand, 4) {
            return finish(cand);
        }
    }
    for l in 0..632u16 {
        let cand = [l];
        if check_flip(tb, tn, swap_rows, &cand, 1) && check_flip(tb, tn, swap_rows, &cand, 4) {
            return finish(&cand);
        }
    }
    panic!("scans629 fw {seg}: reconcile_tail_x failed (k0={k0}, flip_xp={flip_xp:?})");
}

// ---------------- Main builders ----------------

pub fn build_fw_raw(
    base_body: &[R8],
    bc: &[usize],
    s03_raw_head: &[Row],
    s19_raw_head: &[Row],
    threads: usize,
) -> (Vec<Row>, Vec<Row>) {
    let hyb = hybrid::ON;
    let cf = hyb && (cf631::ON || q631::forced_cf());
    let q = q631::ON || q631::forced();

    let mut new = {
        let _g = ModeGuard::enter(1);
        let mut v = build_slots_hcq::<R8>(true, hyb, cf, q);
        v.truncate(v.len() - TAIL);
        v
    };
    for bit in [64086u16, 64087u16] {
        let r: Row = [12, 497, bit, N16];
        let p = find_r8(&new, r);
        if !p.is_empty() {
            assert_eq!(p.len(), 1);
            new.remove(p[0]);
        }
    }

    let bm = find_r8(base_body, [12, 497, 11891, N16]);
    let nm = find_r8(&new, [12, 497, 11891, N16]);
    assert!(bm.len() == 1 && nm.len() == 1);
    let (b_mid, n_mid) = (bm[0], nm[0]);
    let p0 = base_body[..b_mid]
        .iter()
        .zip(new[..n_mid].iter())
        .take_while(|(a, b)| a.0 == b.0)
        .count();
    let s0 = base_body[..b_mid]
        .iter()
        .rev()
        .zip(new[..n_mid].iter().rev())
        .take_while(|(a, b)| a.0 == b.0)
        .count();
    let reg0 = (p0, b_mid - s0, p0, n_mid - s0);

    let p1 = base_body[b_mid..]
        .iter()
        .zip(new[n_mid..].iter())
        .take_while(|(a, b)| a.0 == b.0)
        .count();
    let s1 = base_body[b_mid..]
        .iter()
        .rev()
        .zip(new[n_mid..].iter().rev())
        .take_while(|(a, b)| a.0 == b.0)
        .count();
    let reg1 = (b_mid + p1, base_body.len() - s1, n_mid + p1, new.len() - s1);
    let margin = 70_000_000usize;

    let mut s03_fw = None;
    let mut s19_fw = None;

    for (ci, c) in [vec![reg0], vec![reg1]].iter().enumerate() {
        let (bi, bx, nj, ny) = (c[0].0, c[c.len() - 1].1, c[0].2, c[c.len() - 1].3);
        let ca = *bc.iter().filter(|&&x| x <= bi.saturating_sub(margin)).last().unwrap();
        let k = bc.iter().position(|&x| x >= bx.max(bi + 1)).unwrap();
        let cb = bc[(k + 1).min(bc.len() - 1)];
        let (na, nb) = (ca + nj - bi, cb + ny - bx);
        let bcuts: Vec<usize> = bc.iter().filter(|&&x| x >= ca && x <= cb).map(|&x| x - ca).collect();
        let ncuts = anchored_cuts(bc, ca, cb, na, nb, c, &new[na..nb]);

        *post_pass::swp::S20_SG.lock().unwrap() = None;
        if ci == 1 {
            CAP_S20.store(true, Ordering::SeqCst);
        }
        let bo = run_group(&base_body[ca..cb], &bcuts, threads);
        CAP_S20.store(false, Ordering::SeqCst);
        let sg_base = post_pass::swp::S20_SG.lock().unwrap().take();

        *post_pass::swp::S20_SG.lock().unwrap() = None;
        if ci == 1 {
            CAP_S20.store(true, Ordering::SeqCst);
        }
        let no = run_group(&new[na..nb], &ncuts, threads);
        CAP_S20.store(false, Ordering::SeqCst);
        let sg_new = post_pass::swp::S20_SG.lock().unwrap().take();

        let pre = bo.iter().zip(no.iter()).take_while(|(a, b)| a == b).count();
        let suf = bo.iter().rev().zip(no.iter().rev()).take_while(|(a, b)| a == b).count();

        let (seg, raw_head, lb) = if ci == 0 {
            ("s03", s03_raw_head, composition::block_len("s03"))
        } else {
            ("s19", s19_raw_head, 63_989_064usize)
        };
        let sbs = find_pat(&bo, &raw_head[..4096], 0, bo.len());
        assert_eq!(sbs.len(), 1);
        let sb = sbs[0];
        let eb = sb + lb;
        let sn = if pre >= sb {
            sb
        } else {
            let sps = find_pat(&no, &bo[sb..sb + 4096], sb.saturating_sub(64), (sb + 64).min(no.len()));
            assert!(sps.len() == 1 && sps[0] >= 2 && no[sps[0] - 2][0] == 8 && no[sps[0] - 1][0] == 8);
            sps[0] - 2
        };
        let pat_len = [64usize, 18, 16]
            .into_iter()
            .find(|&kl| eb + kl <= bo.len() && find_pat(&no, &bo[eb..eb + kl], sn + 1, no.len()).len() == 1)
            .expect("fw seg end not unique");
        let en = find_pat(&no, &bo[eb..eb + pat_len], sn + 1, no.len())[0];
        let raw_new = no[sn..en].to_vec();
        let cut_suf = suf.min(bo.len() - eb).min(no.len() - en);
        let swap_rows: Vec<Row> = if seg == "s19" {
            let sbv = sg_base.as_ref().expect("S20_SG missing base");
            let snv = sg_new.as_ref().expect("S20_SG missing new");
            let mut f = BTreeMap::<u16, u16>::new();
            for l in 0..632usize {
                let (src, dst) = (snv[l], sbv[l]);
                if src != dst {
                    assert!(src < 631 && dst < 631);
                    f.insert(src, dst);
                }
            }
            let mut done = BTreeSet::<u16>::new();
            let mut sw = Vec::new();
            for (&s, _) in f.iter() {
                if done.contains(&s) {
                    continue;
                }
                let mut cyc = vec![s];
                done.insert(s);
                let mut t = f[&s];
                while t != s {
                    cyc.push(t);
                    done.insert(t);
                    t = *f.get(&t).expect("s20 sg perm");
                }
                for i in 1..cyc.len() {
                    let (x, y) = (cyc[0], cyc[i]);
                    for r in [[8u16, x, y, N16], [8, y, x, N16], [8, x, y, N16]] {
                        sw.push(r);
                    }
                }
            }
            sw
        } else {
            Vec::new()
        };
        let extra_x = reconcile_tail_x(
            seg,
            &bo[eb..bo.len() - cut_suf],
            &no[en..no.len() - cut_suf],
            &swap_rows,
        );
        drop(bo);
        drop(no);
        let mut cn = composition::fw_compose(seg, raw_new);
        cn.extend_from_slice(&extra_x);
        if ci == 0 {
            s03_fw = Some(cn);
        } else {
            s19_fw = Some(cn);
        }
    }
    drop(new);
    let s03 = s03_fw.unwrap();
    let s19 = s19_fw.unwrap();
    assert_eq!(s03.len(), 76_414_454);
    assert_eq!(s19.len(), 90_833_390);
    (s03, s19)
}

pub fn build_s30_ip_raw(
    base_body: &[R8],
    bc: &[usize],
    s30_probe_t: usize,
    threads: usize,
) -> Vec<Row> {
    let hyb = hybrid::ON;
    let cf = hyb && (cf631::ON || q631::forced_cf());
    let q = q631::ON || q631::forced();

    let mut new = {
        let _g = ModeGuard::enter(2);
        let mut v = build_slots_hcq::<R8>(true, hyb, cf, q);
        v.truncate(v.len() - TAIL);
        v
    };
    {
        let r: Row = [12, 496, rb631::BITS2[1], N16];
        let p = find_r8(&new, r);
        assert_eq!(p.len(), 1);
        new.remove(p[0]);
    }
    let regs = regions(base_body, &new);
    let mut groups: Vec<(usize, usize, usize, usize)> = Vec::new();
    let margin = 50_000_000usize;
    for &(bi, bx, nj, ny) in &regs {
        let lim = if bx - bi > 100_000 { bi.saturating_sub(margin) } else { bi };
        let ca = *bc.iter().filter(|&&c| c <= lim).last().unwrap();
        let cb = *bc.iter().find(|&&c| c >= bx.max(bi + 1)).unwrap();
        let na = ca + nj - bi;
        let nb = cb + ny - bx;
        if let Some(g) = groups.last_mut() {
            if ca < g.1 {
                g.1 = cb;
                g.3 = nb;
                continue;
            }
        }
        groups.push((ca, cb, na, nb));
    }

    let probe_hmr: Row = [12, 497, 11892, N16];
    let probe_fix: Row = [7, 497, 11892, N16];
    let mut s30_out: Option<Vec<Row>> = None;

    for &(ca, cb, na, nb) in &groups {
        let bcuts: Vec<usize> = bc.iter().filter(|&&c| c >= ca && c <= cb).map(|&x| x - ca).collect();
        let ncuts = anchored_cuts(bc, ca, cb, na, nb, &regs, &new[na..nb]);
        let bo = run_group(&base_body[ca..cb], &bcuts, threads);
        let mut no = run_group(&new[na..nb], &ncuts, threads);

        let fh = find_row(&no, probe_hmr);
        if !fh.is_empty() {
            assert_eq!(fh.len(), 1);
            no.insert(fh[0] + 1, [12, rb631::ID2, rb631::BITS2[1], N16]);
        }

        let fb = find_row(&bo, probe_fix);
        let fnw = find_row(&no, probe_fix);
        if fb.is_empty() {
            continue;
        }
        assert!(fb.len() == 1 && fnw.len() == 1);
        assert_eq!(
            no[fnw[0] + 1],
            [probe_fix[0], 496, rb631::BITS2[1], N16]
        );
        let eb = fb[0] + 1 + s30_probe_t;
        let enx = fnw[0] + 2 + s30_probe_t;
        let lb = composition::block_len("s30");
        let sb = eb - lb;
        let d01h: Vec<usize> = no
            .iter()
            .enumerate()
            .filter(|(_, r)| r[0] == 12 && (r[2] == 64080 || r[2] == 64081))
            .map(|(i, _)| i)
            .collect();
        let dsh = d01h.iter().filter(|&&h| h <= sb).count();
        let sn = sb + dsh;
        let segn = no[sn..enx].to_vec();
        drop(bo);
        drop(no);
        let _g = ModeGuard::enter(2);
        let mut cn = composition::compose_s30_ip(segn);
        assert_eq!(cn.len(), 27_501_870);
        assert_eq!(cn[27_501_856], [7, 496, 64089, N16]);
        cn.extend_from_slice(&[[6, 31, N16, N16], [6, 47, N16, N16], [6, 63, N16, N16]]);
        assert_eq!(cn.len(), 27_501_873);
        s30_out = Some(cn);
        break;
    }
    drop(new);
    s30_out.expect("s30 group not found")
}

pub struct PackedScans {
    pub s03_fw: Vec<Row>,
    pub s19_fw: Vec<Row>,
    pub s30_ip26_fixed: Vec<Row>,
    pub s03_b15_fin: Vec<Row>,
    pub s19_bp15_fin: Vec<Row>,
    pub s30_ip_fin: Vec<Row>,
}

pub fn build_all_scans(
    aux: &AuxData,
    base_body: &[R8],
    bc: &[usize],
    comp: &composition::BaseCompOut,
    keep_raw: bool,
) -> PackedScans {
    let threads = post_pass::build_threads();
    let (s03_fw, s19_fw) = build_fw_raw(
        base_body,
        bc,
        &comp.s03_raw_head,
        &comp.s19_raw_head,
        threads,
    );
    let s30_ip26_fixed = build_s30_ip_raw(base_body, bc, comp.s30_probe_t, threads);

    let s03_b15_fin = pack_fsb(comp.entry_s03.clone(), &s03_fw, &aux.bmap03);
    assert_eq!(s03_b15_fin.len(), 76_414_811);
    let s19_bp15_fin = pack_fsb(comp.entry_s19.clone(), &s19_fw, &aux.bmap19);
    assert_eq!(s19_bp15_fin.len(), 90_833_699);
    let s30_ip_fin = pack_fsb(comp.entry_s30.clone(), &s30_ip26_fixed, &aux.bmap28_68);
    assert_eq!(s30_ip_fin.len(), 27_502_077);

    if keep_raw {
        PackedScans {
            s03_fw,
            s19_fw,
            s30_ip26_fixed,
            s03_b15_fin,
            s19_bp15_fin,
            s30_ip_fin,
        }
    } else {
        drop(s03_fw);
        drop(s19_fw);
        drop(s30_ip26_fixed);
        PackedScans {
            s03_fw: Vec::new(),
            s19_fw: Vec::new(),
            s30_ip26_fixed: Vec::new(),
            s03_b15_fin,
            s19_bp15_fin,
            s30_ip_fin,
        }
    }
}

pub struct PreparedScanGroups {
    fw: Vec<(Vec<R8>, Vec<usize>, Vec<R8>, Vec<usize>)>,
    ip_regs: Vec<(usize, usize, usize, usize)>,
    ip: Vec<(Vec<R8>, Vec<usize>, Vec<R8>, Vec<usize>)>,
}

/// 1-assembly pipeline producing post-passed chunks alongside extracted `(base, new)` scan groups
/// for `s03_fw`, `s19_fw`, and `s30_ip` without rebuilding `assemble_c + i1 + q631` 3 times.
pub fn build_chunks_and_scan_groups(threads: usize) -> (Vec<Vec<Row>>, PreparedScanGroups) {
    let hyb = hybrid::ON;
    let cf = hyb && (cf631::ON || q631::forced_cf());
    let q = q631::ON || q631::forced();

    let mut pre = {
        let _g = ModeGuard::enter(0);
        build_pre_rb_hcq::<R8>(hyb, cf, q)
    };

    // 1. Finish mode=2 (s30_ip) first from &pre so pre can apply rb631 once for both mode=0 and mode=1
    let mut ip_new = {
        let _g = ModeGuard::enter(2);
        let mut v = finish_slots_from_pre_rb_ref(&pre, true, hyb, cf);
        v.truncate(v.len() - TAIL);
        v
    };
    {
        let r: Row = [12, 496, rb631::BITS2[1], N16];
        let p = find_r8(&ip_new, r);
        assert_eq!(p.len(), 1);
        ip_new.remove(p[0]);
    }

    // 2. Apply rb631::apply ONCE in-place to pre under mode=0 (shared with mode=1!)
    {
        let _g = ModeGuard::enter(0);
        apply_rb_to_pre_rb(&mut pre, hyb, cf);
    }

    // 3. Finish mode=0 (base_body + bc) from shared post-rb631 &pre
    let mut base_body = {
        let _g = ModeGuard::enter(0);
        let mut v = finish_slots_post_rb_ref(&pre, true, cf);
        assert!(v.len() > TAIL);
        v.truncate(v.len() - TAIL);
        v
    };
    let bc = post_pass::cuts(&base_body);

    // 4. Extract (ip_regs, ip_groups) and drop ip_new immediately
    let (ip_regs, ip_groups) = {
        let new = ip_new;
        let regs = regions(&base_body, &new);
        let mut groups: Vec<(usize, usize, usize, usize)> = Vec::new();
        let margin = 50_000_000usize;
        for &(bi, bx, nj, ny) in &regs {
            let lim = if bx - bi > 100_000 { bi.saturating_sub(margin) } else { bi };
            let ca = *bc.iter().filter(|&&c| c <= lim).last().unwrap();
            let cb = *bc.iter().find(|&&c| c >= bx.max(bi + 1)).unwrap();
            let na = ca + nj - bi;
            let nb = cb + ny - bx;
            if let Some(g) = groups.last_mut() {
                if ca < g.1 {
                    g.1 = cb;
                    g.3 = nb;
                    continue;
                }
            }
            groups.push((ca, cb, na, nb));
        }
        let mut out = Vec::with_capacity(groups.len());
        for &(ca, cb, na, nb) in &groups {
            let bcuts: Vec<usize> = bc.iter().filter(|&&c| c >= ca && c <= cb).map(|&x| x - ca).collect();
            let ncuts = anchored_cuts(&bc, ca, cb, na, nb, &regs, &new[na..nb]);
            out.push((base_body[ca..cb].to_vec(), bcuts, new[na..nb].to_vec(), ncuts));
        }
        drop(new);
        (regs, out)
    };

    // 5. Consume post-rb631 `pre` (ZERO clone!) for mode=1 (fw_new) and extract 2 fw group slices
    let fw_groups = {
        let mut new = {
            let _g = ModeGuard::enter(1);
            let mut v = finish_slots_post_rb(pre, true, cf);
            v.truncate(v.len() - TAIL);
            v
        };
        for bit in [64086u16, 64087u16] {
            let r: Row = [12, 497, bit, N16];
            let p = find_r8(&new, r);
            if !p.is_empty() {
                assert_eq!(p.len(), 1);
                new.remove(p[0]);
            }
        }
        let bm = find_r8(&base_body, [12, 497, 11891, N16]);
        let nm = find_r8(&new, [12, 497, 11891, N16]);
        assert!(bm.len() == 1 && nm.len() == 1);
        let (b_mid, n_mid) = (bm[0], nm[0]);
        let p0 = base_body[..b_mid].iter().zip(new[..n_mid].iter()).take_while(|(a, b)| a.0 == b.0).count();
        let s0 = base_body[..b_mid].iter().rev().zip(new[..n_mid].iter().rev()).take_while(|(a, b)| a.0 == b.0).count();
        let reg0 = (p0, b_mid - s0, p0, n_mid - s0);
        let p1 = base_body[b_mid..].iter().zip(new[n_mid..].iter()).take_while(|(a, b)| a.0 == b.0).count();
        let s1 = base_body[b_mid..].iter().rev().zip(new[n_mid..].iter().rev()).take_while(|(a, b)| a.0 == b.0).count();
        let reg1 = (b_mid + p1, base_body.len() - s1, n_mid + p1, new.len() - s1);
        let margin = 70_000_000usize;
        let mut out = Vec::with_capacity(2);
        for c in [&[reg0][..], &[reg1][..]] {
            let (bi, bx, nj, ny) = (c[0].0, c[c.len() - 1].1, c[0].2, c[c.len() - 1].3);
            let ca = *bc.iter().filter(|&&x| x <= bi.saturating_sub(margin)).last().unwrap();
            let k = bc.iter().position(|&x| x >= bx.max(bi + 1)).unwrap();
            let cb = bc[(k + 1).min(bc.len() - 1)];
            let (na, nb) = (ca + nj - bi, cb + ny - bx);
            let bcuts: Vec<usize> = bc.iter().filter(|&&x| x >= ca && x <= cb).map(|&x| x - ca).collect();
            let ncuts = anchored_cuts(&bc, ca, cb, na, nb, c, &new[na..nb]);
            out.push((base_body[ca..cb].to_vec(), bcuts, new[na..nb].to_vec(), ncuts));
        }
        out
    };

    // 4. Consume base_body into chunks (matching post_pass::pipeline_rows_hcq) and run RECIPE across `threads`
    let nc = bc.len() - 1;
    let mut ins: Vec<std::sync::Mutex<Option<Vec<R8>>>> = Vec::with_capacity(nc);
    for _ in 0..nc { ins.push(std::sync::Mutex::new(None)); }
    for k in (1..nc).rev() {
        let c = base_body.split_off(bc[k]);
        base_body.shrink_to_fit();
        *ins[k].lock().unwrap() = Some(c);
    }
    *ins[0].lock().unwrap() = Some(base_body);
    let outs: Vec<std::sync::Mutex<Option<Vec<Row>>>> = (0..nc).map(|_| std::sync::Mutex::new(None)).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || loop {
        let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        if i >= nc { break; }
        let inp = ins[i].lock().unwrap().take().unwrap();
        let rows: Vec<Row> = inp.into_iter().map(|r| r.0).collect();
        let o = post_pass::run_chunk(rows, post_pass::RECIPE);
        *outs[i].lock().unwrap() = Some(o);
    };
    std::thread::scope(|sc| {
        for _ in 1..threads.max(1).min(nc) {
            if std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(sc, &work).is_err() {
                break;
            }
        }
        work();
    });
    let chunks = outs.into_iter().map(|m| m.into_inner().unwrap().unwrap()).collect();
    (chunks, PreparedScanGroups { fw: fw_groups, ip_regs, ip: ip_groups })
}

pub fn finish_prepared_scans(
    aux: &AuxData,
    mut groups: PreparedScanGroups,
    comp: &composition::BaseCompOut,
    keep_raw: bool,
    threads: usize,
) -> PackedScans {
    let mut s03_in = None;
    let mut s19_in = None;

    for (ci, (b_slice, bcuts, n_slice, ncuts)) in groups.fw.drain(..).enumerate() {
        *post_pass::swp::S20_SG.lock().unwrap() = None;
        if ci == 1 {
            CAP_S20.store(true, Ordering::SeqCst);
        }
        let bo = run_group(&b_slice, &bcuts, threads);
        CAP_S20.store(false, Ordering::SeqCst);
        let sg_base = post_pass::swp::S20_SG.lock().unwrap().take();
        drop(b_slice);

        *post_pass::swp::S20_SG.lock().unwrap() = None;
        if ci == 1 {
            CAP_S20.store(true, Ordering::SeqCst);
        }
        let no = run_group(&n_slice, &ncuts, threads);
        CAP_S20.store(false, Ordering::SeqCst);
        let sg_new = post_pass::swp::S20_SG.lock().unwrap().take();
        drop(n_slice);

        let pre = bo.iter().zip(no.iter()).take_while(|(a, b)| a == b).count();
        let suf = bo.iter().rev().zip(no.iter().rev()).take_while(|(a, b)| a == b).count();
        let (seg, raw_head, lb) = if ci == 0 {
            ("s03", comp.s03_raw_head.as_slice(), composition::block_len("s03"))
        } else {
            ("s19", comp.s19_raw_head.as_slice(), 63_989_064usize)
        };
        let sbs = find_pat(&bo, &raw_head[..4096], 0, bo.len());
        assert_eq!(sbs.len(), 1);
        let sb = sbs[0];
        let eb = sb + lb;
        let sn = if pre >= sb {
            sb
        } else {
            let sps = find_pat(&no, &bo[sb..sb + 4096], sb.saturating_sub(64), (sb + 64).min(no.len()));
            assert!(sps.len() == 1 && sps[0] >= 2 && no[sps[0] - 2][0] == 8 && no[sps[0] - 1][0] == 8);
            sps[0] - 2
        };
        let pat_len = [64usize, 18, 16]
            .into_iter()
            .find(|&kl| eb + kl <= bo.len() && find_pat(&no, &bo[eb..eb + kl], sn + 1, no.len()).len() == 1)
            .expect("fw seg end not unique");
        let en = find_pat(&no, &bo[eb..eb + pat_len], sn + 1, no.len())[0];
        let raw_new = no[sn..en].to_vec();
        let cut_suf = suf.min(bo.len() - eb).min(no.len() - en);
        let swap_rows: Vec<Row> = if seg == "s19" {
            let sbv = sg_base.as_ref().expect("S20_SG missing base");
            let snv = sg_new.as_ref().expect("S20_SG missing new");
            let mut f = BTreeMap::<u16, u16>::new();
            for l in 0..632usize {
                let (src, dst) = (snv[l], sbv[l]);
                if src != dst {
                    assert!(src < 631 && dst < 631);
                    f.insert(src, dst);
                }
            }
            let mut done = BTreeSet::<u16>::new();
            let mut sw = Vec::new();
            for (&s, _) in f.iter() {
                if done.contains(&s) { continue; }
                let mut cyc = vec![s];
                done.insert(s);
                let mut t = f[&s];
                while t != s {
                    cyc.push(t);
                    done.insert(t);
                    t = *f.get(&t).expect("s20 sg perm");
                }
                for i in 1..cyc.len() {
                    let (x, y) = (cyc[0], cyc[i]);
                    for r in [[8u16, x, y, N16], [8, y, x, N16], [8, x, y, N16]] {
                        sw.push(r);
                    }
                }
            }
            sw
        } else {
            Vec::new()
        };
        let extra_x = reconcile_tail_x(seg, &bo[eb..bo.len() - cut_suf], &no[en..no.len() - cut_suf], &swap_rows);
        drop(bo);
        drop(no);
        if ci == 0 {
            s03_in = Some((raw_new, extra_x));
        } else {
            s19_in = Some((raw_new, extra_x));
        }
    }

    let (s03_raw_new, s03_extra_x) = s03_in.unwrap();
    let (s19_raw_new, s19_extra_x) = s19_in.unwrap();

    let probe_hmr: Row = [12, 497, 11892, N16];
    let probe_fix: Row = [7, 497, 11892, N16];
    let _ = &groups.ip_regs;
    let mut s30_segn: Option<Vec<Row>> = None;
    for (b_slice, bcuts, n_slice, ncuts) in groups.ip.drain(..) {
        let bo = run_group(&b_slice, &bcuts, threads);
        let mut no = run_group(&n_slice, &ncuts, threads);
        drop(b_slice);
        drop(n_slice);

        let fh = find_row(&no, probe_hmr);
        if !fh.is_empty() {
            assert_eq!(fh.len(), 1);
            no.insert(fh[0] + 1, [12, rb631::ID2, rb631::BITS2[1], N16]);
        }
        let fb = find_row(&bo, probe_fix);
        let fnw = find_row(&no, probe_fix);
        if fb.is_empty() { continue; }
        assert!(fb.len() == 1 && fnw.len() == 1);
        assert_eq!(no[fnw[0] + 1], [probe_fix[0], 496, rb631::BITS2[1], N16]);
        let eb = fb[0] + 1 + comp.s30_probe_t;
        let enx = fnw[0] + 2 + comp.s30_probe_t;
        let lb = composition::block_len("s30");
        let sb = eb - lb;
        let d01h: Vec<usize> = no
            .iter()
            .enumerate()
            .filter(|(_, r)| r[0] == 12 && (r[2] == 64080 || r[2] == 64081))
            .map(|(i, _)| i)
            .collect();
        let dsh = d01h.iter().filter(|&&h| h <= sb).count();
        let sn = sb + dsh;
        let segn = no[sn..enx].to_vec();
        drop(bo);
        drop(no);
        s30_segn = Some(segn);
        break;
    }
    let s30_segn = s30_segn.expect("s30 group not found");

    // Run independent (compose -> pack_fsb) pipelines for s03, s19, and s30 in parallel
    let _g = ModeGuard::enter(2);
    let (res_03, res_19, res_30) = std::thread::scope(|sc| {
        let h19 = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn_scoped(sc, move || {
                let mut fw = composition::fw_compose("s19", s19_raw_new);
                fw.extend_from_slice(&s19_extra_x);
                assert_eq!(fw.len(), 90_833_390);
                let fin = pack_fsb(comp.entry_s19.clone(), &fw, &aux.bmap19);
                assert_eq!(fin.len(), 90_833_699);
                if !keep_raw {
                    drop(fw);
                    (Vec::new(), fin)
                } else {
                    (fw, fin)
                }
            })
            .expect("spawn s19 compose+pack thread");

        let h30 = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn_scoped(sc, move || {
                let mut raw = composition::compose_s30_ip(s30_segn);
                assert_eq!(raw.len(), 27_501_870);
                assert_eq!(raw[27_501_856], [7, 496, 64089, N16]);
                raw.extend_from_slice(&[[6, 31, N16, N16], [6, 47, N16, N16], [6, 63, N16, N16]]);
                assert_eq!(raw.len(), 27_501_873);
                let fin = pack_fsb(comp.entry_s30.clone(), &raw, &aux.bmap28_68);
                assert_eq!(fin.len(), 27_502_077);
                if !keep_raw {
                    drop(raw);
                    (Vec::new(), fin)
                } else {
                    (raw, fin)
                }
            })
            .expect("spawn s30 compose+pack thread");

        let r03 = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn_scoped(sc, move || {
                let mut fw = composition::fw_compose("s03", s03_raw_new);
                fw.extend_from_slice(&s03_extra_x);
                assert_eq!(fw.len(), 76_414_454);
                let fin = pack_fsb(comp.entry_s03.clone(), &fw, &aux.bmap03);
                assert_eq!(fin.len(), 76_414_811);
                if !keep_raw {
                    drop(fw);
                    (Vec::new(), fin)
                } else {
                    (fw, fin)
                }
            })
            .expect("spawn s03 compose+pack thread")
            .join()
            .unwrap();

        (r03, h19.join().unwrap(), h30.join().unwrap())
    });

    let (s03_fw, s03_b15_fin) = res_03;
    let (s19_fw, s19_bp15_fin) = res_19;
    let (s30_ip26_fixed, s30_ip_fin) = res_30;

    if keep_raw {
        PackedScans {
            s03_fw,
            s19_fw,
            s30_ip26_fixed,
            s03_b15_fin,
            s19_bp15_fin,
            s30_ip_fin,
        }
    } else {
        drop(s03_fw);
        drop(s19_fw);
        drop(s30_ip26_fixed);
        PackedScans {
            s03_fw: Vec::new(),
            s19_fw: Vec::new(),
            s30_ip26_fixed: Vec::new(),
            s03_b15_fin,
            s19_bp15_fin,
            s30_ip_fin,
        }
    }
}
