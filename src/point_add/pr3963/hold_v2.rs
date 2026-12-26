//! Upgraded exact hold pass (`hold_v2`):
//!
//! Built directly on the `lane_a_post::{hold, holdx}` architecture with three
//! exact, zero-extra-qubit upgrades:
//! 1. **8-polarity canonicalized product holds & free witnesses**:
//!    Canonicalizes every key `k` as `min(k, k ^ ONE)` with a 1-bit `neg` flag,
//!    so `X(w)` does NOT release a held product; and checks all 4 input polarities
//!    `{a,!a} x {b,!b}` (both positive and complemented holders) at every `CCX`.
//!    Exact Clifford fixups on delivery (both `Swap` when `t==0` and `CX` otherwise)
//!    and exact `X`-bracketed `Hmr + CZ-if` uncomputation on final measurement.
//! 2. **Zero-qubit Const-1 & Dup Loans (lazy activation)**:
//!    When a live wire `q` is untouched over `[s, e)` at depth 0 and either holds
//!    constant `1` (`val[q] == ONE`) or duplicates another unwritten, unloaned wire
//!    `donor` (`val[q] == val[donor]` or `val[donor] ^ ONE`), `q` becomes an extra
//!    idle zero-wire interval cleared lazily (`X` or `CX [+ X]`) ONLY when the natural
//!    zero pool is empty, and restored at `e`. Closed-endpoint conflict resolution
//!    guarantees no wire is ever simultaneously loaned and used as a donor.
//! 3. **Multi-strategy interval selection**:
//!    Evaluates EDF (increasing `oe`), multi-delivery-first EDF, and shortest-span-per-delivery
//!    over the compressed capacity profile and automatically commits the highest-T-saving plan.

use super::lane_a_post::counts::Lite as Counts;
use super::lane_a_post::hold::touched;
use super::lane_a_post::holdx::{new_model, prescan, tz_flags};
use super::lane_a_post::{ChunkOut, Chunks, Drain, FxMap as HashMap, Pool};
use crate::circuit::{BitId, Op, OperationType, QubitId, NO_BIT};
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};
use std::time::Instant;

const NONE: u32 = u32::MAX;
const NO_WIRE: u16 = u16::MAX;
/// Sentinel `src_wire` for Vorchöchli dirty-target hold sources (CCX redirected into idle wire `h`, then `CX(h -> t)`).
const MAT_WIRE: u16 = u16::MAX;
const ONE: u128 = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834;
const TZ_BLOCK: usize = 1 << 16;

#[inline]
fn mix(mut z: u128) -> u128 {
    z = (z ^ (z >> 67)).wrapping_mul(0xbf58_476d_1ce4_e5b9_94d0_49bb_1331_11eb);
    z = (z ^ (z >> 61)).wrapping_mul(0x94d0_49bb_1331_11eb_bf58_476d_1ce4_e5b9);
    z ^ (z >> 59)
}

#[inline]
fn and_hash(x: u128, y: u128) -> u128 {
    if x == 0 || y == 0 || x ^ y == ONE {
        return 0;
    }
    if x == y || y == ONE {
        return x;
    }
    if x == ONE {
        return y;
    }
    let (xc, xn) = canon(x);
    let (yc, yn) = canon(y);
    let (a, b) = if xc < yc { (xc, yc) } else { (yc, xc) };
    let mut base = mix(
        mix(a ^ 0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f).wrapping_add(b.rotate_left(17))
            ^ 0x2545_f491_4f6c_dd1d,
    );
    if base == 0 || base == ONE {
        base = 1;
    }
    let mut res = base;
    if xn {
        res ^= yc;
    }
    if yn {
        res ^= xc;
    }
    if xn && yn {
        res ^= ONE;
    }
    res
}

#[inline]
fn canon(k: u128) -> (u128, bool) {
    let nk = k ^ ONE;
    if k <= nk {
        (k, false)
    } else {
        (nk, true)
    }
}

#[inline]
fn mk_op(kind: OperationType, t: usize, c1: usize, c2: usize) -> Op {
    let mut o = Op::empty();
    o.kind = kind;
    o.q_target = QubitId(t as u64);
    if c1 != usize::MAX {
        o.q_control1 = QubitId(c1 as u64);
    }
    if c2 != usize::MAX {
        o.q_control2 = QubitId(c2 as u64);
    }
    o
}

#[derive(Clone, Copy, Debug)]
pub struct HoldV2Cfg {
    pub horizon: u32,
    pub inplace: bool,
    pub tz: bool,
    pub tz_thread: bool,
    pub enable_polarity: bool,
    pub enable_const1_loans: bool,
    pub enable_dup_loans: bool,
    pub enable_xor2_loans: bool,
    pub enable_nullspace_loans: bool,
    pub min_loan_len: u32,
    pub min_xor2_loan_len: u32,
    /// Vorchöchli: hold products first toggled into dirty targets (CCX into idle wire h, then CX(h->t)).
    pub mat: bool,
}

impl Default for HoldV2Cfg {
    fn default() -> Self {
        Self {
            horizon: 1 << 26,
            inplace: true,
            tz: true,
            tz_thread: true,
            enable_polarity: true,
            enable_const1_loans: true,
            enable_dup_loans: true,
            enable_xor2_loans: false,
            enable_nullspace_loans: true,
            min_loan_len: 8,
            min_xor2_loan_len: 32768,
            mat: true,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LoanKind {
    Zero,
    Const1,
    Dup { donor: u16, neg: bool },
    Xor2 { d1: u16, d2: u16, neg: bool },
    XorK { off: u32, len: u8, neg: bool },
}

const MAX_LIN_ATOMS: usize = 32;
const MAX_PROD_ATOMS: usize = 2_000_000;
const MAX_NULL_DONORS: usize = 12;

/// Exact sparse GF(2) linear combination of Boolean atoms (stack-allocated, Copy, zero heap allocs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LinVec {
    c0: bool,
    len: u8,
    atoms: [u32; MAX_LIN_ATOMS],
}

impl LinVec {
    const ZERO: Self = Self { c0: false, len: 0, atoms: [0; MAX_LIN_ATOMS] };
    const ONE: Self = Self { c0: true, len: 0, atoms: [0; MAX_LIN_ATOMS] };

    #[inline]
    fn atom(id: u32) -> Self {
        let mut atoms = [0u32; MAX_LIN_ATOMS];
        atoms[0] = id;
        Self { c0: false, len: 1, atoms }
    }

    #[inline]
    fn flip_const(mut self) -> Self {
        self.c0 = !self.c0;
        self
    }

    #[inline]
    fn xor_with(&self, other: &Self) -> Option<Self> {
        let la = self.len as usize;
        let lb = other.len as usize;
        let c0 = self.c0 ^ other.c0;
        if lb == 0 {
            let mut r = *self;
            r.c0 = c0;
            return Some(r);
        }
        if la == 0 {
            let mut r = *other;
            r.c0 = c0;
            return Some(r);
        }
        let mut out = [0u32; MAX_LIN_ATOMS];
        let (mut i, mut j, mut k) = (0usize, 0usize, 0usize);
        while i < la && j < lb {
            let a = self.atoms[i];
            let b = other.atoms[j];
            if a == b {
                i += 1;
                j += 1;
            } else if a < b {
                if k >= MAX_LIN_ATOMS {
                    return None;
                }
                out[k] = a;
                k += 1;
                i += 1;
            } else {
                if k >= MAX_LIN_ATOMS {
                    return None;
                }
                out[k] = b;
                k += 1;
                j += 1;
            }
        }
        while i < la {
            if k >= MAX_LIN_ATOMS {
                return None;
            }
            out[k] = self.atoms[i];
            k += 1;
            i += 1;
        }
        while j < lb {
            if k >= MAX_LIN_ATOMS {
                return None;
            }
            out[k] = other.atoms[j];
            k += 1;
            j += 1;
        }
        Some(Self { c0, len: k as u8, atoms: out })
    }
}

struct NullWatch {
    q: u16,
    s: u32,
    kind: LoanKind,
    active: bool,
}

#[inline]
fn xor_sorted_u16(a: &[u16], b: &[u16], out: &mut Vec<u16>) {
    out.clear();
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        let x = a[i];
        let y = b[j];
        if x == y {
            i += 1;
            j += 1;
        } else if x < y {
            out.push(x);
            i += 1;
        } else {
            out.push(y);
            j += 1;
        }
    }
    if i < a.len() {
        out.extend_from_slice(&a[i..]);
    }
    if j < b.len() {
        out.extend_from_slice(&b[j..]);
    }
}

/// Deterministic exact GF(2) nullspace dependency discovery over sparse `LinVec` rows,
/// double-checked against the independent 128-bit `val[]` XOR-hash.
fn find_nullspace_deps(
    val: &[u128],
    lv: &[LinVec],
    open_live: &[u32],
    last_write: &[u32],
    has_watch: &[bool],
    atom_freq: &mut HashMap<u32, u32>,
    out_deps: &mut Vec<(u16, Vec<u16>, bool)>,
) {
    out_deps.clear();
    atom_freq.clear();
    let nq = val.len();

    // 1. Exact lossless frequency pruning: any atom with freq == 1 cannot cancel in any GF(2) dependency.
    // Skip wires that already have an active nullspace loan watch so loanees are never chosen as donors
    // (which would collide with their own loan in filter_dup_loans).
    for w in 0..nq {
        let vw = val[w];
        if vw == 0 || vw == ONE || lv[w].len == 0 || has_watch[w] {
            continue;
        }
        for &a in &lv[w].atoms[..lv[w].len as usize] {
            *atom_freq.entry(a).or_insert(0) += 1;
        }
    }

    // Collect surviving wires in deterministic priority order:
    // non-loanee wires first, then OLDEST last_write (longest-lived stable donors!),
    // then shorter LinVec (sparser donor combinations), then wire index.
    let mut order: Vec<(u8, u32, u8, u16)> = Vec::new();
    for w in 0..nq {
        let vw = val[w];
        if vw == 0 || vw == ONE || lv[w].len == 0 || has_watch[w] {
            continue;
        }
        let mut all_ge2 = true;
        for &a in &lv[w].atoms[..lv[w].len as usize] {
            if atom_freq.get(&a).copied().unwrap_or(0) < 2 {
                all_ge2 = false;
                break;
            }
        }
        if !all_ge2 {
            continue;
        }
        let grp = if open_live[w] != NONE { 1u8 } else { 0u8 };
        order.push((grp, last_write[w], lv[w].len, w as u16));
    }
    if order.len() < 2 {
        return;
    }
    order.sort_unstable();

    // 2. Exact GF(2) Gaussian elimination (never iterates over HashMap; 100% deterministic).
    struct BasisRow {
        vec: Vec<u32>,
        c0: bool,
        donors: Vec<u16>,
    }
    let mut basis: Vec<BasisRow> = Vec::with_capacity(order.len());
    let mut pivot_idx: HashMap<u32, usize> = HashMap::default();
    let mut cur_vec: Vec<u32> = Vec::with_capacity(32);
    let mut next_vec: Vec<u32> = Vec::with_capacity(32);
    let mut cur_donors: Vec<u16> = Vec::with_capacity(16);
    let mut next_donors: Vec<u16> = Vec::with_capacity(16);

    for &(grp, _, _, wu) in &order {
        let w = wu as usize;
        cur_vec.clear();
        cur_vec.extend_from_slice(&lv[w].atoms[..lv[w].len as usize]);
        let mut c0 = lv[w].c0;
        cur_donors.clear();

        while let Some(&piv) = cur_vec.first() {
            let Some(&bidx) = pivot_idx.get(&piv) else {
                break;
            };
            let br = &basis[bidx];
            // XOR cur_vec with br.vec
            next_vec.clear();
            let (mut i, mut j) = (0usize, 0usize);
            while i < cur_vec.len() && j < br.vec.len() {
                let a = cur_vec[i];
                let b = br.vec[j];
                if a == b {
                    i += 1;
                    j += 1;
                } else if a < b {
                    next_vec.push(a);
                    i += 1;
                } else {
                    next_vec.push(b);
                    j += 1;
                }
            }
            if i < cur_vec.len() {
                next_vec.extend_from_slice(&cur_vec[i..]);
            }
            if j < br.vec.len() {
                next_vec.extend_from_slice(&br.vec[j..]);
            }
            std::mem::swap(&mut cur_vec, &mut next_vec);
            c0 ^= br.c0;
            xor_sorted_u16(&cur_donors, &br.donors, &mut next_donors);
            std::mem::swap(&mut cur_donors, &mut next_donors);
        }

        if cur_vec.is_empty() {
            // Exact GF(2) dependency found: lv[w] == c0 ^ XOR_{d in cur_donors} lv[d]
            if grp == 1 && !cur_donors.is_empty() && cur_donors.len() <= MAX_NULL_DONORS {
                // Independent 128-bit val[] XOR-hash verification
                let mut xh = if c0 { ONE } else { 0 };
                for &d in &cur_donors {
                    xh ^= val[d as usize];
                }
                if xh == val[w] && !cur_donors.contains(&wu) {
                    out_deps.push((wu, cur_donors.clone(), c0));
                }
            }
        } else {
            let piv = cur_vec[0];
            let mut donors = cur_donors.clone();
            // Insert wu into sorted donors
            if let Err(pos) = donors.binary_search(&wu) {
                donors.insert(pos, wu);
            }
            let bidx = basis.len();
            basis.push(BasisRow { vec: cur_vec.clone(), c0, donors });
            pivot_idx.insert(piv, bidx);
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Interval {
    s: u32,
    e: u32,
    q: u16,
    kind: LoanKind,
}

/// Packed polarity flags: bit 0 = dfa, bit 1 = dfb, bit 2 = neg_h
#[inline]
fn pack_pol(dfa: bool, dfb: bool, neg_h: bool) -> u8 {
    (dfa as u8) | ((dfb as u8) << 1) | ((neg_h as u8) << 2)
}

#[inline]
fn unpack_pol(pol: u8) -> (bool, bool, bool) {
    ((pol & 1) != 0, (pol & 2) != 0, (pol & 4) != 0)
}

#[derive(Clone, Copy)]
struct Cand {
    p: u32,
    r: u32,
    oe: u32,
    src: u32,
    wire: u16,
    tzero: bool,
    pol: u8,
}

struct Filt {
    w: Vec<u64>,
    mask: u64,
}
impl Filt {
    fn new(lg: u32) -> Self {
        Filt { w: vec![0; 1usize << (lg - 6)], mask: (1u64 << lg) - 1 }
    }
    #[inline]
    fn h(&self, k: u128) -> usize {
        (((k as u64) ^ ((k >> 64) as u64).rotate_left(29)) & self.mask) as usize
    }
    #[inline]
    fn set(&mut self, k: u128) {
        let h = self.h(k);
        self.w[h >> 6] |= 1 << (h & 63);
    }
    #[inline]
    fn may(&self, k: u128) -> bool {
        let h = self.h(k);
        (self.w[h >> 6] >> (h & 63)) & 1 == 1
    }
    fn rebuild<'a>(&mut self, keys: impl Iterator<Item = &'a u128>) {
        self.w.iter_mut().for_each(|x| *x = 0);
        for &k in keys {
            self.set(k);
        }
    }
}

/// Intrusive doubly-linked list over qubits `0..nq` grouped by canonical value `u128`.
/// Zero heap allocations per op!
struct LiveBuckets {
    head: HashMap<u128, u16>,
    prev: Vec<u16>,
    next: Vec<u16>,
    key: Vec<u128>,
    present: Vec<bool>,
}
impl LiveBuckets {
    fn new(nq: usize) -> Self {
        Self {
            head: HashMap::default(),
            prev: vec![NO_WIRE; nq],
            next: vec![NO_WIRE; nq],
            key: vec![0; nq],
            present: vec![false; nq],
        }
    }
    #[inline]
    fn remove(&mut self, q: usize) {
        if !self.present[q] {
            return;
        }
        let k = self.key[q];
        let p = self.prev[q];
        let nx = self.next[q];
        if p == NO_WIRE {
            if nx == NO_WIRE {
                self.head.remove(&k);
            } else {
                self.head.insert(k, nx);
                self.prev[nx as usize] = NO_WIRE;
            }
        } else {
            self.next[p as usize] = nx;
            if nx != NO_WIRE {
                self.prev[nx as usize] = p;
            }
        }
        self.prev[q] = NO_WIRE;
        self.next[q] = NO_WIRE;
        self.present[q] = false;
    }
    #[inline]
    fn insert(&mut self, q: usize, k: u128) {
        debug_assert!(!self.present[q]);
        if k == 0 || k == ONE {
            return;
        }
        let old_head = self.head.insert(k, q as u16).unwrap_or(NO_WIRE);
        self.prev[q] = NO_WIRE;
        self.next[q] = old_head;
        if old_head != NO_WIRE {
            self.prev[old_head as usize] = q as u16;
        }
        self.key[q] = k;
        self.present[q] = true;
    }
    #[inline]
    fn for_each_peer(&self, k: u128, exclude_q: usize, mut f: impl FnMut(usize)) {
        if let Some(&h) = self.head.get(&k) {
            let mut cur = h;
            while cur != NO_WIRE {
                let w = cur as usize;
                if w != exclude_q {
                    f(w);
                }
                cur = self.next[w];
            }
        }
    }
    #[inline]
    fn find_donor(&self, k: u128, exclude_q: usize, s: u32, last_write: &[u32]) -> Option<usize> {
        let mut cur = *self.head.get(&k)?;
        while cur != NO_WIRE {
            let w = cur as usize;
            if w != exclude_q && last_write[w] < s {
                return Some(w);
            }
            cur = self.next[w];
        }
        None
    }
    #[inline]
    fn find_donor_excl2(
        &self,
        k: u128,
        excl1: usize,
        excl2: usize,
        s: u32,
        last_write: &[u32],
    ) -> Option<usize> {
        let mut cur = *self.head.get(&k)?;
        while cur != NO_WIRE {
            let w = cur as usize;
            if w != excl1 && w != excl2 && last_write[w] < s {
                return Some(w);
            }
            cur = self.next[w];
        }
        None
    }
    #[inline]
    fn find_xor2_donors(
        &self,
        vw: u128,
        q: usize,
        s: u32,
        val: &[u128],
        last_write: &[u32],
    ) -> Option<(usize, usize, bool)> {
        let nq = val.len();
        for d1 in 0..nq {
            if d1 == q || last_write[d1] >= s {
                continue;
            }
            let v1 = val[d1];
            if v1 == 0 || v1 == ONE {
                continue;
            }
            let need = vw ^ v1;
            if need == 0 || need == ONE {
                continue;
            }
            let (cn, _) = canon(need);
            if let Some(d2) = self.find_donor_excl2(cn, q, d1, s, last_write) {
                let neg = (v1 ^ val[d2]) != vw;
                return Some((d1, d2, neg));
            }
        }
        None
    }
}

struct Entry {
    /// Live holders: (wire, holder_neg) where val[wire] == ck ^ (holder_neg * ONE)
    holders: Vec<(u16, bool)>,
    src: u32,
    src_pos: u32,
    src_wire: u16,
    src_neg: bool,
    last: u32,
}

struct Analysis {
    intervals: Vec<Interval>,
    donor_pool: Vec<u16>,
    cands: Vec<Cand>,
    free: Vec<(u32, u16, u8)>, // (r, h, pol)
    n: u64,
    nq: usize,
    nb: u64,
    inplace: Vec<bool>,
    mat_pred: Vec<(u32, u32)>,
    log: String,
}

enum Tz {
    Off,
    Inline(Box<dyn super::lane_a_post::holdx::ZeroModel>),
    Chan { rx: std::sync::mpsc::Receiver<Vec<u8>>, cur: Vec<u8>, k: usize },
}
impl Tz {
    #[inline]
    fn next(&mut self, op: &Op) -> u8 {
        match self {
            Tz::Off => 0,
            Tz::Inline(m) => {
                m.step_op(op);
                tz_flags(m.as_ref(), op)
            }
            Tz::Chan { rx, cur, k } => {
                if *k == cur.len() {
                    *cur = rx.recv().expect("truth-model thread ended early");
                    *k = 0;
                }
                *k += 1;
                cur[*k - 1]
            }
        }
    }
}

/// Insert `[s, e]` into a strictly-disjoint interval set, merging any overlapping intervals.
fn insert_merged(set: &mut BTreeSet<(u32, u32)>, mut s: u32, mut e: u32) {
    let start_scan = set
        .range(..=(s, u32::MAX))
        .next_back()
        .filter(|&&(_, pe)| pe >= s)
        .map(|&(ps, _)| ps)
        .unwrap_or(s);
    let mut to_remove = Vec::new();
    for &(xs, xe) in set.range((start_scan, 0)..=(e, u32::MAX)) {
        if xe >= s && xs <= e {
            s = s.min(xs);
            e = e.max(xe);
            to_remove.push((xs, xe));
        }
    }
    for x in to_remove {
        set.remove(&x);
    }
    set.insert((s, e));
}

/// Snap position `x` DOWN to the nearest op index where `depth == 0` at loop entry.
#[inline]
fn snap_down_d0(x: u32, frames: &[(u32, u32)]) -> u32 {
    let idx = frames.partition_point(|&(fs, _)| fs < x);
    if idx > 0 {
        let (fs, pp) = frames[idx - 1];
        if x <= pp {
            return fs;
        }
    }
    x
}

/// Snap position `x` UP to the nearest op index where `depth == 0` at loop entry.
#[inline]
fn snap_up_d0(x: u32, frames: &[(u32, u32)]) -> u32 {
    let idx = frames.partition_point(|&(fs, _)| fs < x);
    if idx > 0 {
        let (_, pp) = frames[idx - 1];
        if x <= pp {
            return pp + 1;
        }
    }
    x
}

/// Subtract all closed intervals in `bad` (leaving >=1 op gap at closed endpoints, snapped to depth==0) from `segs`.
fn subtract_closed_set(
    segs: &mut Vec<(u32, u32)>,
    bad: &BTreeSet<(u32, u32)>,
    frames: &[(u32, u32)],
    min_len: u32,
) {
    if segs.is_empty() || bad.is_empty() {
        return;
    }
    let mut out = Vec::with_capacity(segs.len());
    for &(mut a, b) in segs.iter() {
        let start_scan = bad
            .range(..=(a, u32::MAX))
            .next_back()
            .filter(|&&(_, pe)| pe >= a)
            .map(|&(ps, _)| ps)
            .unwrap_or(a);
        for &(bs, be) in bad.range((start_scan, 0)..=(b, u32::MAX)) {
            if be < a {
                continue;
            }
            if bs > b {
                break;
            }
            if bs > a {
                let hi = snap_down_d0(bs - 1, frames);
                if hi > a && hi - a >= min_len {
                    out.push((a, hi));
                }
            }
            if be >= b {
                a = b;
                break;
            }
            a = snap_up_d0(be + 1, frames);
            if a >= b {
                break;
            }
        }
        if b > a && b - a >= min_len {
            out.push((a, b));
        }
    }
    *segs = out;
}

fn filter_dup_loans(
    raw_dups: Vec<Interval>,
    donor_pool: &[u16],
    frames: &[(u32, u32)],
    nq: usize,
    min_len: u32,
) -> (Vec<Interval>, usize, usize, usize) {
    if raw_dups.is_empty() {
        return (Vec::new(), 0, 0, 0);
    }
    // Pack Dup (1 donor) BEFORE Xor2 (2 donors) BEFORE XorK (k donors), longest-first within each class,
    // and clip partially conflicting intervals cleanly around depth-0 boundaries!
    let mut cands = raw_dups;
    cands.sort_unstable_by(|a, b| {
        let rank = |k: LoanKind| -> u8 {
            match k {
                LoanKind::Dup { .. } => 0,
                LoanKind::Xor2 { .. } => 1,
                LoanKind::XorK { len, .. } => 1u8.saturating_add(len),
                _ => 255,
            }
        };
        rank(a.kind)
            .cmp(&rank(b.kind))
            .then_with(|| (b.e - b.s).cmp(&(a.e - a.s)))
            .then_with(|| a.s.cmp(&b.s))
            .then_with(|| a.q.cmp(&b.q))
    });
    let mut loaned: Vec<BTreeSet<(u32, u32)>> = vec![BTreeSet::new(); nq];
    let mut donor_used: Vec<BTreeSet<(u32, u32)>> = vec![BTreeSet::new(); nq];
    let mut kept = Vec::with_capacity(cands.len() / 2);
    let mut segs: Vec<(u32, u32)> = Vec::with_capacity(4);
    let (mut n_dup, mut n_xor2, mut n_xork) = (0usize, 0usize, 0usize);
    for iv in cands {
        let q = iv.q as usize;
        segs.clear();
        segs.push((iv.s, iv.e));
        subtract_closed_set(&mut segs, &loaned[q], frames, min_len);
        subtract_closed_set(&mut segs, &donor_used[q], frames, min_len);
        if segs.is_empty() {
            continue;
        }
        match iv.kind {
            LoanKind::Dup { donor, .. } => {
                let d = donor as usize;
                subtract_closed_set(&mut segs, &loaned[d], frames, min_len);
                for &(ss, ee) in &segs {
                    loaned[q].insert((ss, ee));
                    insert_merged(&mut donor_used[d], ss, ee);
                    kept.push(Interval { s: ss, e: ee, q: iv.q, kind: iv.kind });
                    n_dup += 1;
                }
            }
            LoanKind::Xor2 { d1, d2, .. } => {
                let (a, b) = (d1 as usize, d2 as usize);
                subtract_closed_set(&mut segs, &loaned[a], frames, min_len);
                subtract_closed_set(&mut segs, &loaned[b], frames, min_len);
                for &(ss, ee) in &segs {
                    loaned[q].insert((ss, ee));
                    insert_merged(&mut donor_used[a], ss, ee);
                    insert_merged(&mut donor_used[b], ss, ee);
                    kept.push(Interval { s: ss, e: ee, q: iv.q, kind: iv.kind });
                    n_xor2 += 1;
                }
            }
            LoanKind::XorK { off, len, .. } => {
                let ds = &donor_pool[off as usize..off as usize + len as usize];
                for &d in ds {
                    subtract_closed_set(&mut segs, &loaned[d as usize], frames, min_len);
                    if segs.is_empty() {
                        break;
                    }
                }
                for &(ss, ee) in &segs {
                    loaned[q].insert((ss, ee));
                    for &d in ds {
                        insert_merged(&mut donor_used[d as usize], ss, ee);
                    }
                    kept.push(Interval { s: ss, e: ee, q: iv.q, kind: iv.kind });
                    n_xork += 1;
                }
            }
            _ => unreachable!(),
        }
    }
    (kept, n_dup, n_xor2, n_xork)
}

fn analyze<I, F>(scan: &F, n: u64, cfg: &HoldV2Cfg) -> Analysis
where
    I: Iterator<Item = Op>,
    F: Fn() -> I + Sync,
{
    if !cfg.tz {
        return analyze_inner(scan, n, cfg, Tz::Off);
    }
    let pre = prescan(scan);
    if !cfg.tz_thread {
        return analyze_inner(scan, n, cfg, Tz::Inline(new_model(&pre, true)));
    }
    std::thread::scope(|s| {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(64);
        let pre = &pre;
        let h = s.spawn(move || {
            let t0 = Instant::now();
            let mut m = new_model(pre, true);
            let mut blk: Vec<u8> = Vec::with_capacity(TZ_BLOCK);
            for op in scan() {
                m.step_op(&op);
                blk.push(tz_flags(m.as_ref(), &op));
                if blk.len() == TZ_BLOCK {
                    if tx.send(std::mem::replace(&mut blk, Vec::with_capacity(TZ_BLOCK))).is_err() {
                        return t0.elapsed().as_secs_f64();
                    }
                }
            }
            if !blk.is_empty() {
                let _ = tx.send(blk);
            }
            t0.elapsed().as_secs_f64()
        });
        let mut a = analyze_inner(scan, n, cfg, Tz::Chan { rx, cur: vec![], k: 0 });
        let tz_s = h.join().expect("truth-model thread");
        a.log += &format!(" tz_s {:.1}", tz_s);
        a
    })
}

fn analyze_inner<I: Iterator<Item = Op>, F: Fn() -> I>(
    scan: &F,
    n: u64,
    cfg: &HoldV2Cfg,
    mut tm: Tz,
) -> Analysis {
    let t_start = Instant::now();
    let horizon = cfg.horizon;
    let mut r = scan();
    let (mut nq, mut nb) = (0usize, 0u64);
    let mut input_q: Vec<usize> = vec![];
    let mut n0 = 0u64;
    while let Some(op) = r.next() {
        n0 += 1;
        let mut t = [0usize; 3];
        let k = touched(&op, &mut t);
        for &q in &t[..k] {
            nq = nq.max(q + 1);
        }
        for b in [op.c_target.0, op.c_condition.0] {
            if b != u64::MAX {
                nb = nb.max(b + 1);
            }
        }
        if op.kind == OperationType::AppendToRegister && op.q_target.0 != u64::MAX {
            input_q.push(op.q_target.0 as usize);
        }
    }
    assert_eq!(n0, n);
    assert!(n < (u32::MAX - 2) as u64);

    assert!(nq < MAT_WIRE as usize, "hold_v2: nq={nq} exceeds MAT_WIRE sentinel");
    let mut fresh_ctr: u128 = 1;
    let mut fresh = || {
        fresh_ctr += 1;
        let h = mix(fresh_ctr ^ 0x6a09_e667_f3bc_c908_bb67_ae85_84ca_a73b);
        if h == 0 || h == ONE { 2 } else { h }
    };

    let mut bits = vec![0u128; nb as usize + 1];
    struct FrameSnap {
        c_hash: u128,
        saved_q: Vec<(u16, u128, LinVec)>,
        saved_b: Vec<(u32, u128)>,
    }
    let mut frames: Vec<FrameSnap> = Vec::new();
    let mut frame_ids: Vec<u32> = Vec::new();
    let mut q_stamp: Vec<Vec<u32>> = Vec::new();
    let mut b_stamp: Vec<Vec<u32>> = Vec::new();
    let mut next_frame_id = 0u32;
    {
        let mut r = scan();
        while let Some(op) = r.next() {
            // wherever it is declared (a register may be declared after the first gate; holdx fix 85f9858, Gemini 4
            // Carbon review 5 C1-1: stopping at the first gate left later-declared classical input bits at a known 0)
            if op.kind == OperationType::AppendToRegister && op.c_target.0 != u64::MAX && bits[op.c_target.0 as usize] == 0 {
                bits[op.c_target.0 as usize] = fresh();
            }
        }
    }

    let track_null = cfg.enable_dup_loans && cfg.enable_nullspace_loans;
    let mut next_atom: u32 = 1;
    let mut lv: Vec<LinVec> = vec![LinVec::ZERO; nq];
    let mut prod_atom: HashMap<u128, u32> = HashMap::default();
    let mut val = vec![0u128; nq];
    let mut buckets = LiveBuckets::new(nq);
    for &q in &input_q {
        if q < nq && val[q] == 0 {
            let v = fresh();
            val[q] = v;
            if track_null {
                lv[q] = LinVec::atom(next_atom);
                next_atom = next_atom.wrapping_add(1).max(1);
            }
            let (ck, _) = canon(v);
            buckets.insert(q, ck);
        }
    }
    let mut n_zero_wires: usize = val.iter().filter(|&&v| v == 0).count();

    // Natural zero idle intervals
    let mut open_zero: Vec<u32> = (0..nq).map(|q| if val[q] == 0 { 0 } else { NONE }).collect();
    // Untouched start for non-zero wires (candidate for Const1 / Dup loan)
    let mut open_live: Vec<u32> = (0..nq).map(|q| if val[q] != 0 { 0 } else { NONE }).collect();
    // Last write index (1-based: 0 = initial, i+1 = written at op i)
    let mut last_write: Vec<u32> = vec![0; nq];

    let mut pending_zero = vec![false; nq];
    let mut pending_zero_list: Vec<usize> = vec![];
    let mut pending_live = vec![false; nq];
    let mut pending_live_list: Vec<usize> = vec![];

    let mut ent: HashMap<u128, Entry> = HashMap::default();
    let mut filt = Filt::new(28);
    let mut intervals: Vec<Interval> = Vec::new();
    let mut raw_dups: Vec<Interval> = Vec::new();
    let mut donor_pool: Vec<u16> = Vec::new();
    let mut watches: Vec<NullWatch> = Vec::new();
    let mut watch_by_loanee: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut watch_by_donor: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut has_watch: Vec<bool> = vec![false; nq];
    let mut atom_freq: HashMap<u32, u32> = HashMap::default();
    let mut null_deps_buf: Vec<(u16, Vec<u16>, bool)> = Vec::new();
    let mut n_null_raw = 0u64;
    let mut n_const1_loans = 0u64;
    let mut n_sub_dup = 0u64;
    let mut n_sub_xor2 = 0u64;
    let mut xor_hint: Vec<(u16, u16)> = vec![(NO_WIRE, NO_WIRE); nq];
    let mut xor_deps: Vec<[u16; 4]> = vec![[NO_WIRE; 4]; nq];

    let mut cands: Vec<Cand> = Vec::new();
    let mut free: Vec<(u32, u16, u8)> = Vec::new();
    let mut n_pol_cands = 0u64;
    let mut n_pol_free = 0u64;

    let mut rel: u32 = 0;
    let mut inplace: Vec<bool> = Vec::new();
    let mut mat_pred: Vec<(u32, u32)> = Vec::new();
    let mut n_mat_src = 0u64;
    let mut acq: Vec<u32> = vec![0; nq];
    let mut ip_pend: Option<(u32, u64, u128)> = None;
    let mut bit_watch: HashMap<u64, u32> = HashMap::default();

    let (mut depth, mut frame_start) = (0usize, 0u32);
    let mut top_frames: Vec<(u32, u32)> = Vec::new();
    let mut tz_hits = 0u64;
    let mut r = scan();
    let mut i: u32 = 0;

    while let Some(op) = r.next() {
        use OperationType::*;
        let mut cz_ok = false;
        if let Some((src, m, orig_val)) = ip_pend.take() {
            if op.kind == CZ
                && depth == 0
                && op.c_condition.0 == m
                && and_hash(val[op.q_control1.0 as usize], val[op.q_target.0 as usize]) == orig_val
            {
                inplace[src as usize] = true;
                bit_watch.insert(m, src);
                cz_ok = true;
            }
        }
        if !cz_ok {
            if op.c_condition != NO_BIT {
                if let Some(src) = bit_watch.remove(&op.c_condition.0) {
                    inplace[src as usize] = false;
                }
            }
        }
        match op.kind {
            BitInvert => {
                if let Some(src) = bit_watch.remove(&op.c_target.0) {
                    inplace[src as usize] = false;
                }
            }
            // only a write on every shot ends the watch (holdx fix 85f9858): a conditional or in-frame write leaves the
            // old value on the shots it skips
            Hmr | BitStore0 | BitStore1 if depth == 0 && op.c_condition == NO_BIT => {
                bit_watch.remove(&op.c_target.0);
            }
            _ => {}
        }

        if i % (1 << 24) == 0 && i > horizon {
            let lim = i - horizon;
            ent.retain(|_, e| !(e.holders.is_empty() && e.last < lim));
            filt.rebuild(ent.keys());
        }

        // Periodic exact GF(2) nullspace loan discovery at depth == 0
        if track_null
            && depth == 0
            && ((n < 4096 && i % 16 == 0) || (i % 1024 == 0 && n_zero_wires <= 256))
        {
            find_nullspace_deps(
                &val,
                &lv,
                &open_live,
                &last_write,
                &has_watch,
                &mut atom_freq,
                &mut null_deps_buf,
            );
            for (qu, donors, neg) in null_deps_buf.drain(..) {
                let q = qu as usize;
                let mut s_raw = open_live[q];
                if s_raw == NONE {
                    continue;
                }
                for &d in &donors {
                    s_raw = s_raw.max(last_write[d as usize]);
                }
                let s = snap_up_d0(s_raw, &top_frames);
                if s > i {
                    continue;
                }
                let kind = match donors.len() {
                    1 => LoanKind::Dup { donor: donors[0], neg },
                    2 => LoanKind::Xor2 { d1: donors[0], d2: donors[1], neg },
                    k => {
                        let off = donor_pool.len() as u32;
                        donor_pool.extend_from_slice(&donors);
                        LoanKind::XorK { off, len: k as u8, neg }
                    }
                };
                let wid = watches.len() as u32;
                watches.push(NullWatch { q: qu, s, kind, active: true });
                has_watch[q] = true;
                watch_by_loanee[q].push(wid);
                for &d in &donors {
                    watch_by_donor[d as usize].push(wid);
                }
            }
        }

        let tzf = tm.next(&op);
        match op.kind {
            PushCondition => {
                if depth == 0 {
                    frame_start = i;
                }
                let c_hash = bits[op.c_condition.0 as usize];
                if depth >= q_stamp.len() {
                    q_stamp.push(vec![0u32; nq]);
                    b_stamp.push(vec![0u32; nb as usize + 1]);
                }
                next_frame_id = next_frame_id.wrapping_add(1);
                if next_frame_id == 0 {
                    for v in &mut q_stamp {
                        v.fill(0);
                    }
                    for v in &mut b_stamp {
                        v.fill(0);
                    }
                    next_frame_id = 1;
                }
                frame_ids.push(next_frame_id);
                frames.push(FrameSnap { c_hash, saved_q: Vec::new(), saved_b: Vec::new() });
                depth += 1;
                i += 1;
                continue;
            }
            PopCondition => {
                depth -= 1;
                let _fid = frame_ids.pop().unwrap();
                let fr = frames.pop().unwrap();
                for (qu, old_v, old_lv) in fr.saved_q {
                    let w = qu as usize;
                    let cur_v = val[w];
                    let (merged, merged_lv) = if fr.c_hash == 0 {
                        (old_v, old_lv)
                    } else if fr.c_hash == ONE {
                        (cur_v, lv[w])
                    } else if cur_v == old_v {
                        (old_v, old_lv)
                    } else {
                        let mlv = if track_null {
                            let id = next_atom;
                            next_atom = next_atom.wrapping_add(1).max(1);
                            LinVec::atom(id)
                        } else {
                            LinVec::ZERO
                        };
                        (old_v ^ and_hash(fr.c_hash, old_v ^ cur_v), mlv)
                    };
                    if track_null {
                        lv[w] = if merged == 0 {
                            LinVec::ZERO
                        } else if merged == ONE {
                            LinVec::ONE
                        } else {
                            merged_lv
                        };
                        debug_assert!(watch_by_loanee[w].is_empty() && watch_by_donor[w].is_empty());
                    }
                    if merged != cur_v {
                        if cur_v == 0 {
                            n_zero_wires -= 1;
                        }
                        if merged == 0 {
                            n_zero_wires += 1;
                        }
                        let (ock, _) = if cfg.enable_polarity { canon(cur_v) } else { (cur_v, false) };
                        let (nck, nneg) = if cfg.enable_polarity { canon(merged) } else { (merged, false) };
                        if ock != 0 && ock != ONE && ock != nck && filt.may(ock) {
                            if let Some(e) = ent.get_mut(&ock) {
                                if let Some(pos) = e.holders.iter().position(|h| h.0 as usize == w) {
                                    e.holders.swap_remove(pos);
                                }
                            }
                        }
                        if nck != 0 && nck != ONE && filt.may(nck) {
                            if let Some(e) = ent.get_mut(&nck) {
                                if let Some(slot) = e.holders.iter_mut().find(|h| h.0 as usize == w) {
                                    slot.1 = nneg;
                                } else {
                                    e.holders.push((w as u16, nneg));
                                }
                                acq[w] = i;
                                e.last = i;
                            }
                        }
                        buckets.remove(w);
                        val[w] = merged;
                        if merged != 0 && merged != ONE {
                            let (ck, _) = canon(merged);
                            buckets.insert(w, ck);
                        }
                        last_write[w] = i + 1;
                        xor_hint[w] = (NO_WIRE, NO_WIRE);
                    }
                }
                for (bu, old_bv) in fr.saved_b {
                    let b = bu as usize;
                    let cur_bv = bits[b];
                    if cur_bv != old_bv {
                        bits[b] = if fr.c_hash == 0 {
                            old_bv
                        } else if fr.c_hash == ONE {
                            cur_bv
                        } else {
                            old_bv ^ and_hash(fr.c_hash, old_bv ^ cur_bv)
                        };
                    }
                }
                if depth == 0 {
                    top_frames.push((frame_start, i));
                    for &w in &pending_zero_list {
                        if pending_zero[w] {
                            if val[w] == 0 {
                                open_zero[w] = i + 1;
                            } else {
                                open_live[w] = i + 1;
                            }
                        }
                        pending_zero[w] = false;
                    }
                    pending_zero_list.clear();
                    for &w in &pending_live_list {
                        if pending_live[w] {
                            if val[w] == 0 {
                                open_zero[w] = i + 1;
                            } else {
                                open_live[w] = i + 1;
                            }
                        }
                        pending_live[w] = false;
                    }
                    pending_live_list.clear();
                }
                i += 1;
                continue;
            }
            _ => {}
        }

        let has_cc = op.c_condition != NO_BIT;
        let k = if has_cc {
            bits[op.c_condition.0 as usize]
        } else {
            ONE
        };
        if matches!(op.kind, BitInvert | BitStore0 | BitStore1 | Hmr) {
            let b = op.c_target.0 as usize;
            for d in 0..frames.len() {
                let fid = frame_ids[d];
                if b_stamp[d][b] != fid {
                    b_stamp[d][b] = fid;
                    frames[d].saved_b.push((b as u32, bits[b]));
                }
            }
        }
        match op.kind {
            BitInvert => bits[op.c_target.0 as usize] ^= k,
            BitStore0 => {
                let b = op.c_target.0 as usize;
                bits[b] = if k == ONE { 0 } else { and_hash(k ^ ONE, bits[b]) };
            }
            BitStore1 => {
                let b = op.c_target.0 as usize;
                bits[b] = if k == ONE { ONE } else { and_hash(k ^ ONE, bits[b]) ^ k };
            }
            Hmr => {
                let b = op.c_target.0 as usize;
                let fb = fresh();
                bits[b] = if !has_cc { fb } else { bits[b] ^ and_hash(k, bits[b] ^ fb) };
            }
            _ => {}
        }

        let mut tq = [0usize; 3];
        let nt = touched(&op, &mut tq);
        if nt == 0 {
            i += 1;
            continue;
        }
        let ins = if depth == 0 { i } else { frame_start };
        let cond = depth > 0 || op.c_condition != NO_BIT;
        let mut key_here: u128 = 0;

        if op.kind == CCX {
            let (a, b, t) = (tq[0], tq[1], tq[2]);
            let (va, vb) = (val[a], val[b]);
            let k00 = and_hash(va, vb);
            key_here = k00;
            if k00 != 0 && !cond {
                // Single-pass polarity lookup: avoids duplicate ent HashMap lookups!
                let variants: [(u128, bool, bool); 4] = if cfg.enable_polarity {
                    [
                        (k00, false, false),
                        (and_hash(va ^ ONE, vb), true, false),
                        (and_hash(va, vb ^ ONE), false, true),
                        (and_hash(va ^ ONE, vb ^ ONE), true, true),
                    ]
                } else {
                    [(k00, false, false), (0, false, false), (0, false, false), (0, false, false)]
                };
                let nvar = if cfg.enable_polarity { 4 } else { 1 };
                let mut matched_free = false;
                let mut best_cand: Option<Cand> = None;
                let mut ck0_exists = false;
                let mut ck0_holders_empty = true;
                let (ck0, neg0) = if cfg.enable_polarity { canon(k00) } else { (k00, false) };
                for (vi, &(kv, dfa, dfb)) in variants[..nvar].iter().enumerate() {
                    if kv == 0 || kv == ONE {
                        continue;
                    }
                    let (ck, req_neg) = if cfg.enable_polarity { canon(kv) } else { (kv, false) };
                    if filt.may(ck) {
                        if let Some(e) = ent.get_mut(&ck) {
                            if vi == 0 {
                                ck0_exists = true;
                                ck0_holders_empty = e.holders.is_empty();
                            }
                            e.last = i;
                            if let Some(&(h, h_neg)) = e.holders.iter().find(|&&(h, _)| h as usize != t) {
                                let neg_h = h_neg ^ req_neg;
                                let pol = pack_pol(dfa, dfb, neg_h);
                                if pol != 0 {
                                    n_pol_free += 1;
                                }
                                free.push((i, h, pol));
                                matched_free = true;
                                break;
                            } else if e.src != NONE {
                                let neg_h = e.src_neg ^ req_neg;
                                let pol = pack_pol(dfa, dfb, neg_h);
                                let cand = Cand {
                                    p: e.src_pos,
                                    r: i,
                                    oe: i,
                                    src: e.src,
                                    wire: e.src_wire,
                                    tzero: val[t] == 0,
                                    pol,
                                };
                                if best_cand.map_or(true, |bc| {
                                    cand.p > bc.p || (cand.p == bc.p && cand.pol == 0 && bc.pol != 0)
                                }) {
                                    best_cand = Some(cand);
                                }
                            }
                        }
                    }
                }
                if !matched_free {
                    let mut cand_src_exact: u32 = NONE;
                    if let Some(bc) = best_cand {
                        if bc.pol != 0 {
                            n_pol_cands += 1;
                        } else {
                            cand_src_exact = bc.src;
                        }
                        cands.push(bc);
                    }
                    if ck0 != 0 && ck0 != ONE {
                        if !ck0_exists {
                            let mut en = Entry {
                                holders: vec![],
                                src: NONE,
                                src_pos: 0,
                                src_wire: 0,
                                src_neg: false,
                                last: i,
                            };
                            if cfg.mat && val[t] != 0 {
                                en.src = rel;
                                rel += 1;
                                en.src_pos = i;
                                en.src_wire = MAT_WIRE;
                                en.src_neg = neg0;
                                inplace.push(false);
                                n_mat_src += 1;
                            }
                            ent.insert(ck0, en);
                            filt.set(ck0);
                        } else if cfg.mat && val[t] != 0 && ck0_holders_empty {
                            if let Some(e) = ent.get_mut(&ck0) {
                                if cand_src_exact != NONE {
                                    mat_pred.push((rel, cand_src_exact));
                                }
                                e.src = rel;
                                rel += 1;
                                e.src_pos = i;
                                e.src_wire = MAT_WIRE;
                                e.src_neg = neg0;
                                inplace.push(false);
                                n_mat_src += 1;
                            }
                        }
                    }
                }
            }
        }

        // Close open zero / live untouched intervals for touched wires
        for &w in &tq[..nt] {
            if track_null && !watch_by_loanee[w].is_empty() {
                for wid in watch_by_loanee[w].drain(..) {
                    let nw = &mut watches[wid as usize];
                    if nw.active {
                        nw.active = false;
                        has_watch[nw.q as usize] = false;
                        if ins > nw.s && ins - nw.s >= cfg.min_loan_len {
                            raw_dups.push(Interval { s: nw.s, e: ins, q: nw.q, kind: nw.kind });
                            n_null_raw += 1;
                        }
                    }
                }
            }
            if open_zero[w] != NONE {
                if ins > open_zero[w] {
                    intervals.push(Interval { s: open_zero[w], e: ins, q: w as u16, kind: LoanKind::Zero });
                }
                open_zero[w] = NONE;
            }
            if open_live[w] != NONE {
                let s = open_live[w];
                if ins > s && ins - s >= cfg.min_loan_len {
                    let vw = val[w];
                    if vw == ONE {
                        if cfg.enable_const1_loans {
                            intervals.push(Interval { s, e: ins, q: w as u16, kind: LoanKind::Const1 });
                            n_const1_loans += 1;
                        }
                    } else if vw != 0 {
                        let (ck, _) = canon(vw);
                        let mut got_dup = false;
                        if cfg.enable_dup_loans {
                            if let Some(d) = buckets.find_donor(ck, w, s + 1, &last_write) {
                                let neg = val[d] != vw;
                                raw_dups.push(Interval {
                                    s,
                                    e: ins,
                                    q: w as u16,
                                    kind: LoanKind::Dup { donor: d as u16, neg },
                                });
                                got_dup = true;
                            }
                        }
                        if !got_dup && cfg.enable_dup_loans {
                            // O(1) xor_hint Xor2 loan check (full-span)!
                            let (d1, d2) = xor_hint[w];
                            if d1 != NO_WIRE
                                && d2 != NO_WIRE
                                && d1 != d2
                                && d1 as usize != w
                                && d2 as usize != w
                                && last_write[d1 as usize] <= s
                                && last_write[d2 as usize] <= s
                            {
                                let x = val[d1 as usize] ^ val[d2 as usize];
                                if vw == x || vw == (x ^ ONE) {
                                    raw_dups.push(Interval {
                                        s,
                                        e: ins,
                                        q: w as u16,
                                        kind: LoanKind::Xor2 { d1, d2, neg: vw != x },
                                    });
                                    got_dup = true;
                                }
                            }
                        }
                        if !got_dup && cfg.enable_xor2_loans && ins - s >= cfg.min_xor2_loan_len {
                            if let Some((d1, d2, neg)) =
                                buckets.find_xor2_donors(vw, w, s + 1, &val, &last_write)
                            {
                                raw_dups.push(Interval {
                                    s,
                                    e: ins,
                                    q: w as u16,
                                    kind: LoanKind::Xor2 { d1: d1 as u16, d2: d2 as u16, neg },
                                });
                            }
                        }
                    }
                }
                open_live[w] = NONE;
            }
            pending_zero[w] = false;
            pending_live[w] = false;
        }

        // Compute written values
        let mut wr: [(usize, u128); 2] = [(usize::MAX, 0); 2];
        let mut nw = 0;
        let kk = k;
        match op.kind {
            X => {
                let t = tq[0];
                wr[0] = (t, val[t] ^ kk);
                nw = 1;
            }
            CX => {
                let (c, t) = (tq[0], tq[1]);
                wr[0] = (t, if val[c] == 0 { val[t] } else { val[t] ^ and_hash(kk, val[c]) });
                nw = 1;
            }
            CCX => {
                let t = tq[2];
                wr[0] = (t, if key_here == 0 { val[t] } else { val[t] ^ and_hash(kk, key_here) });
                nw = 1;
            }
            Swap => {
                let (a, b) = (tq[0], tq[1]);
                if val[a] == val[b] {
                    wr[0] = (a, val[a]);
                    wr[1] = (b, val[b]);
                } else {
                    let m = and_hash(kk, val[a] ^ val[b]);
                    wr[0] = (a, val[a] ^ m);
                    wr[1] = (b, val[b] ^ m);
                }
                nw = 2;
            }
            Hmr | R => {
                let t = tq[0];
                wr[0] = (t, if !has_cc || val[t] == 0 { 0 } else { and_hash(kk ^ ONE, val[t]) });
                nw = 1;
            }
            _ => {}
        }

        if cfg.tz {
            for idx_w in 0..nw {
                if wr[idx_w].1 != 0 && (tzf >> idx_w) & 1 == 1 {
                    wr[idx_w].1 = 0;
                    tz_hits += 1;
                }
            }
        }

        if depth > 0 {
            for &(w, nv) in &wr[..nw] {
                if nv != val[w] {
                    for d in 0..frames.len() {
                        let fid = frame_ids[d];
                        if q_stamp[d][w] != fid {
                            q_stamp[d][w] = fid;
                            frames[d].saved_q.push((w as u16, val[w], lv[w]));
                        }
                    }
                }
            }
        }

        // Compute exact sparse LinVec updates for written wires & close nullspace donor watches
        let mut wr_lv: [LinVec; 2] = [LinVec::ZERO; 2];
        if track_null && nw > 0 {
            let mut alloc_id = || -> u32 {
                let id = next_atom;
                next_atom = next_atom.wrapping_add(1).max(1);
                id
            };
            let uncond_cc = !has_cc || kk == ONE;
            let skip_cc = has_cc && kk == 0;
            match op.kind {
                X => {
                    let t = tq[0];
                    wr_lv[0] = if uncond_cc {
                        lv[t].flip_const()
                    } else if skip_cc {
                        lv[t]
                    } else {
                        LinVec::atom(alloc_id())
                    };
                }
                CX => {
                    let (c, t) = (tq[0], tq[1]);
                    wr_lv[0] = if val[c] == 0 || skip_cc {
                        lv[t]
                    } else if uncond_cc {
                        lv[t].xor_with(&lv[c]).unwrap_or_else(|| LinVec::atom(alloc_id()))
                    } else {
                        LinVec::atom(alloc_id())
                    };
                }
                CCX => {
                    let (a, b, t) = (tq[0], tq[1], tq[2]);
                    wr_lv[0] = if key_here == 0 || skip_cc {
                        lv[t]
                    } else if uncond_cc {
                        let (va, vb) = (val[a], val[b]);
                        if va == ONE || va == vb {
                            lv[t].xor_with(&lv[b]).unwrap_or_else(|| LinVec::atom(alloc_id()))
                        } else if vb == ONE {
                            lv[t].xor_with(&lv[a]).unwrap_or_else(|| LinVec::atom(alloc_id()))
                        } else {
                            if prod_atom.len() >= MAX_PROD_ATOMS {
                                prod_atom.clear();
                            }
                            let (ac, an) = canon(va);
                            let (bc, bn) = canon(vb);
                            let base_k = and_hash(ac, bc);
                            let base_id = *prod_atom.entry(base_k).or_insert_with(&mut alloc_id);
                            let mut lp = Some(LinVec::atom(base_id));
                            if an {
                                let lb = if bn { lv[b].flip_const() } else { lv[b] };
                                lp = lp.and_then(|v| v.xor_with(&lb));
                            }
                            if bn {
                                let la = if an { lv[a].flip_const() } else { lv[a] };
                                lp = lp.and_then(|v| v.xor_with(&la));
                            }
                            if an && bn {
                                lp = lp.map(|v| v.flip_const());
                            }
                            let lv_prod = lp.unwrap_or_else(|| {
                                let id = *prod_atom.entry(key_here).or_insert_with(&mut alloc_id);
                                LinVec::atom(id)
                            });
                            lv[t].xor_with(&lv_prod).unwrap_or_else(|| LinVec::atom(alloc_id()))
                        }
                    } else {
                        LinVec::atom(alloc_id())
                    };
                }
                Swap => {
                    let (a, b) = (tq[0], tq[1]);
                    if val[a] == val[b] || skip_cc {
                        wr_lv[0] = lv[a];
                        wr_lv[1] = lv[b];
                    } else if uncond_cc {
                        wr_lv[0] = lv[b];
                        wr_lv[1] = lv[a];
                    } else {
                        wr_lv[0] = LinVec::atom(alloc_id());
                        wr_lv[1] = LinVec::atom(alloc_id());
                    }
                }
                Hmr | R => {
                    let t = tq[0];
                    wr_lv[0] = if uncond_cc || val[t] == 0 {
                        LinVec::ZERO
                    } else if skip_cc {
                        lv[t]
                    } else {
                        LinVec::atom(alloc_id())
                    };
                }
                _ => {}
            }
            for idx_w in 0..nw {
                let (w, nv) = wr[idx_w];
                if nv == 0 {
                    wr_lv[idx_w] = LinVec::ZERO;
                } else if nv == ONE {
                    wr_lv[idx_w] = LinVec::ONE;
                }
                if nv != val[w] && !watch_by_donor[w].is_empty() {
                    for wid in watch_by_donor[w].drain(..) {
                        let nw_item = &mut watches[wid as usize];
                        if nw_item.active {
                            nw_item.active = false;
                            has_watch[nw_item.q as usize] = false;
                            if ins > nw_item.s && ins - nw_item.s >= cfg.min_loan_len {
                                raw_dups.push(Interval {
                                    s: nw_item.s,
                                    e: ins,
                                    q: nw_item.q,
                                    kind: nw_item.kind,
                                });
                                n_null_raw += 1;
                            }
                        }
                    }
                }
            }
        }

        // Update product-entry holders BEFORE overwriting val[w]
        // First insert new holders (or flip polarity in-place if canonical key unchanged!)
        for &(w, nv) in &wr[..nw] {
            let ov = val[w];
            if nv == ov {
                continue;
            }
            let (ock, _) = if cfg.enable_polarity { canon(ov) } else { (ov, false) };
            let (nck, nneg) = if cfg.enable_polarity { canon(nv) } else { (nv, false) };
            if cfg.enable_polarity && ock == nck && nck != 0 && nck != ONE {
                // Polarity flip only (e.g. X(w)): DO NOT RELEASE! Just flip neg bit on holder!
                if filt.may(nck) {
                    if let Some(e) = ent.get_mut(&nck) {
                        if let Some(slot) = e.holders.iter_mut().find(|h| h.0 as usize == w) {
                            slot.1 = nneg;
                            acq[w] = i;
                            e.last = i;
                        }
                    }
                }
                continue;
            }
            if nck != 0 && nck != ONE && filt.may(nck) {
                if let Some(e) = ent.get_mut(&nck) {
                    e.holders.push((w as u16, nneg));
                    acq[w] = i;
                    e.last = i;
                }
            }
        }
        // Second remove old holders (and record release if last holder gone)
        for &(w, nv) in &wr[..nw] {
            let ov = val[w];
            if nv == ov {
                continue;
            }
            let (ock, oneg) = if cfg.enable_polarity { canon(ov) } else { (ov, false) };
            let (nck, _) = if cfg.enable_polarity { canon(nv) } else { (nv, false) };
            if cfg.enable_polarity && ock == nck {
                continue;
            }
            if ock != 0 && ock != ONE && filt.may(ock) {
                if let Some(e) = ent.get_mut(&ock) {
                    if let Some(pos) = e.holders.iter().position(|h| h.0 as usize == w) {
                        e.holders.swap_remove(pos);
                        if e.holders.is_empty() && !(depth > 0 && acq[w] >= frame_start) {
                            e.src = rel;
                            rel += 1;
                            e.src_pos = ins;
                            e.src_wire = w as u16;
                            e.src_neg = oneg;
                            e.last = i;
                            inplace.push(false);
                            if cfg.inplace && op.kind == Hmr && !cond {
                                ip_pend = Some((e.src, op.c_target.0, ov));
                            }
                        }
                    }
                }
            }
        }

        // Emit O(1) sub-interval Dup & Xor2 loans BEFORE overwriting val[d]!
        if cfg.enable_dup_loans {
            for &(d, nv) in &wr[..nw] {
                let ov = val[d];
                if nv == ov {
                    continue;
                }
                if ov != 0 && ov != ONE {
                    let (ock, _) = canon(ov);
                    buckets.for_each_peer(ock, d, |w| {
                        let s = open_live[w];
                        if s != NONE && ins > s && ins - s >= cfg.min_loan_len && last_write[d] <= s {
                            raw_dups.push(Interval {
                                s,
                                e: ins,
                                q: w as u16,
                                kind: LoanKind::Dup {
                                    donor: d as u16,
                                    neg: ov != val[w],
                                },
                            });
                            n_sub_dup += 1;
                        }
                    });
                }
                let deps = xor_deps[d];
                for &ww in &deps {
                    if ww == NO_WIRE {
                        continue;
                    }
                    let w = ww as usize;
                    let s = open_live[w];
                    if s == NONE || ins <= s || ins - s < cfg.min_loan_len {
                        continue;
                    }
                    let vw = val[w];
                    if vw == 0 || vw == ONE {
                        continue;
                    }
                    let (d1, d2) = xor_hint[w];
                    if d1 != NO_WIRE
                        && d2 != NO_WIRE
                        && d1 != d2
                        && d1 as usize != w
                        && d2 as usize != w
                        && last_write[d1 as usize] <= s
                        && last_write[d2 as usize] <= s
                    {
                        let x = val[d1 as usize] ^ val[d2 as usize];
                        if vw == x || vw == (x ^ ONE) {
                            raw_dups.push(Interval {
                                s,
                                e: ins,
                                q: w as u16,
                                kind: LoanKind::Xor2 { d1, d2, neg: vw != x },
                            });
                            n_sub_xor2 += 1;
                        }
                    }
                }
            }
        }

        // Record O(1) xor_hint on depth-0 uncond CX(c -> t) when old val[t] is held on a live donor d1
        if op.kind == CX && !cond {
            let (c, t) = (tq[0], tq[1]);
            let vt = val[t];
            let vc = val[c];
            if vt != 0 && vt != ONE && vc != 0 && vc != ONE {
                let (ct, _) = canon(vt);
                if let Some(d1) = buckets.find_donor_excl2(ct, t, c, u32::MAX, &last_write) {
                    xor_hint[t] = (d1 as u16, c as u16);
                    for dep in [d1, c] {
                        let sl = &mut xor_deps[dep];
                        if !sl.contains(&(t as u16)) {
                            sl[3] = sl[2];
                            sl[2] = sl[1];
                            sl[1] = sl[0];
                            sl[0] = t as u16;
                        }
                    }
                } else {
                    xor_hint[t] = (NO_WIRE, NO_WIRE);
                }
            } else {
                xor_hint[t] = (NO_WIRE, NO_WIRE);
            }
        } else if op.kind != X {
            for &(w, nv) in &wr[..nw] {
                if nv != val[w] {
                    xor_hint[w] = (NO_WIRE, NO_WIRE);
                }
            }
        }

        // Update val[w], lv[w], live buckets, n_zero_wires, and last_write[w]
        for idx_w in 0..nw {
            let (w, nv) = wr[idx_w];
            let ov = val[w];
            if nv != ov {
                if ov == 0 {
                    n_zero_wires -= 1;
                }
                if nv == 0 {
                    n_zero_wires += 1;
                }
                buckets.remove(w);
                val[w] = nv;
                if track_null {
                    lv[w] = wr_lv[idx_w];
                }
                if nv != 0 && nv != ONE {
                    let (ck, _) = canon(nv);
                    buckets.insert(w, ck);
                }
                last_write[w] = i + 1;
            }
        }

        // Reopen untouched intervals for touched wires
        for &w in &tq[..nt] {
            if val[w] == 0 {
                if depth == 0 {
                    open_zero[w] = i + 1;
                } else if !pending_zero[w] {
                    pending_zero[w] = true;
                    pending_zero_list.push(w);
                }
            } else if depth == 0 {
                open_live[w] = i + 1;
            } else if !pending_live[w] {
                pending_live[w] = true;
                pending_live_list.push(w);
            }
        }
        i += 1;
    }

    assert_eq!(depth, 0);
    assert_eq!(i as u64, n);
    let end_u32 = n as u32;
    if track_null {
        for nw_item in &mut watches {
            if nw_item.active {
                nw_item.active = false;
                if end_u32 > nw_item.s && end_u32 - nw_item.s >= cfg.min_loan_len {
                    raw_dups.push(Interval {
                        s: nw_item.s,
                        e: end_u32,
                        q: nw_item.q,
                        kind: nw_item.kind,
                    });
                    n_null_raw += 1;
                }
            }
        }
    }
    for w in 0..nq {
        if open_zero[w] != NONE && end_u32 > open_zero[w] {
            intervals.push(Interval { s: open_zero[w], e: end_u32, q: w as u16, kind: LoanKind::Zero });
        }
        if open_live[w] != NONE && end_u32 > open_live[w] && end_u32 - open_live[w] >= cfg.min_loan_len {
            let vw = val[w];
            if vw == ONE {
                if cfg.enable_const1_loans {
                    intervals.push(Interval { s: open_live[w], e: end_u32, q: w as u16, kind: LoanKind::Const1 });
                    n_const1_loans += 1;
                }
            } else if vw != 0 {
                let (ck, _) = canon(vw);
                let mut got_dup = false;
                if cfg.enable_dup_loans {
                    if let Some(d) = buckets.find_donor(ck, w, open_live[w] + 1, &last_write) {
                        let neg = val[d] != vw;
                        raw_dups.push(Interval {
                            s: open_live[w],
                            e: end_u32,
                            q: w as u16,
                            kind: LoanKind::Dup { donor: d as u16, neg },
                        });
                        got_dup = true;
                    }
                }
                if !got_dup && cfg.enable_xor2_loans && end_u32 - open_live[w] >= cfg.min_xor2_loan_len {
                    if let Some((d1, d2, neg)) =
                        buckets.find_xor2_donors(vw, w, open_live[w] + 1, &val, &last_write)
                    {
                        raw_dups.push(Interval {
                            s: open_live[w],
                            e: end_u32,
                            q: w as u16,
                            kind: LoanKind::Xor2 { d1: d1 as u16, d2: d2 as u16, neg },
                        });
                    }
                }
            }
        }
    }

    let n_raw_dups = raw_dups.len();
    let (kept_dups, n_kept_dup, n_kept_xor2, n_kept_xork) =
        filter_dup_loans(raw_dups, &donor_pool, &top_frames, nq, cfg.min_loan_len);
    intervals.extend(kept_dups);
    #[cfg(test)]
    {
        let mut by_q: Vec<Vec<Interval>> = vec![vec![]; nq];
        for &iv in &intervals {
            by_q[iv.q as usize].push(iv);
        }
        for (q, mut v) in by_q.into_iter().enumerate() {
            v.sort_unstable_by_key(|x| (x.s, x.e));
            for w in v.windows(2) {
                assert!(
                    w[0].e <= w[1].s,
                    "OVERLAP on q={q}: {:?} vs {:?}",
                    w[0],
                    w[1]
                );
            }
        }
    }

    cands.sort_unstable_by_key(|c| c.r);
    let log = format!(
        "analyze_v5: ops {} nq {} iv_tot {} (const1 {} dup {} xor2 {} xork {} null_raw {} sub_dup {} sub_xor2 {} raw {}) cands {} (pol {} mat_src {}) free {} (pol {}) inpl_elig {} tz {} s {:.1}",
        n,
        nq,
        intervals.len(),
        n_const1_loans,
        n_kept_dup,
        n_kept_xor2,
        n_kept_xork,
        n_null_raw,
        n_sub_dup,
        n_sub_xor2,
        n_raw_dups,
        cands.len(),
        n_pol_cands,
        n_mat_src,
        free.len(),
        n_pol_free,
        inplace.iter().filter(|&&x| x).count(),
        tz_hits,
        t_start.elapsed().as_secs_f64()
    );
    Analysis { intervals, donor_pool, cands, free, n, nq, nb, inplace, mat_pred, log }
}

struct Seg {
    sz: usize,
    mn: Vec<i32>,
    lz: Vec<i32>,
}
impl Seg {
    fn new(v: &[i32]) -> Self {
        let mut sz = 1;
        while sz < v.len().max(1) {
            sz <<= 1;
        }
        let mut mn = vec![i32::MAX / 2; 2 * sz];
        mn[sz..sz + v.len()].copy_from_slice(v);
        for k in (1..sz).rev() {
            mn[k] = mn[2 * k].min(mn[2 * k + 1]);
        }
        Self { sz, mn, lz: vec![0; 2 * sz] }
    }
    fn upd(&mut self, k: usize, l: usize, r: usize, ql: usize, qr: usize, d: i32) {
        if qr <= l || r <= ql {
            return;
        }
        if ql <= l && r <= qr {
            self.mn[k] += d;
            self.lz[k] += d;
            return;
        }
        let m = (l + r) / 2;
        self.upd(2 * k, l, m, ql, qr, d);
        self.upd(2 * k + 1, m, r, ql, qr, d);
        self.mn[k] = self.mn[2 * k].min(self.mn[2 * k + 1]) + self.lz[k];
    }
    fn qry(&self, k: usize, l: usize, r: usize, ql: usize, qr: usize) -> i32 {
        if qr <= l || r <= ql {
            return i32::MAX / 2;
        }
        if ql <= l && r <= qr {
            return self.mn[k];
        }
        let m = (l + r) / 2;
        self.qry(2 * k, l, m, ql, qr).min(self.qry(2 * k + 1, m, r, ql, qr)) + self.lz[k]
    }
}

struct Plan {
    intervals: Vec<Interval>,
    donor_pool: Vec<u16>,
    free: Vec<(u32, u16, u8)>,
    copies: Vec<(u32, u32, u16)>,
    inpl: Vec<(u32, u32, u16)>,
    deliv: Vec<(u32, u32, bool, bool, u8)>, // (r, src, fin, tzero, pol)
    nq: usize,
    nb: u64,
    log: String,
}

fn run_select_order(
    cands: &[Cand],
    inplace: &[bool],
    pred: &HashMap<u32, u32>,
    cmin: &[i32],
    xs: &[u32],
    order: &[usize],
) -> (Vec<(usize, u32)>, HashMap<u32, u32>, u64) {
    let mut seg = Seg::new(cmin);
    let idx = |x: u32| xs.binary_search(&x).unwrap();
    let mut last_acc: HashMap<u32, u32> = HashMap::default();
    let mut alias: HashMap<u32, u32> = HashMap::default();
    let mut decided: HashMap<u32, ()> = HashMap::default();
    let mut mat_fill_pos: HashMap<u32, ()> = HashMap::default();
    let mut deliv_pos: HashMap<u32, ()> = HashMap::default();
    let mut acc: Vec<(usize, u32)> = Vec::new();
    let mut n_alias = 0u64;
    for &j in order {
        let cd = cands[j];
        if !decided.contains_key(&cd.src) {
            decided.insert(cd.src, ());
            if let Some(&ps) = pred.get(&cd.src) {
                let root = alias.get(&ps).copied().unwrap_or(ps);
                if last_acc.get(&root) == Some(&cd.p) {
                    alias.insert(cd.src, root);
                    n_alias += 1;
                }
            }
        }
        let eff_src = alias.get(&cd.src).copied().unwrap_or(cd.src);
        if mat_fill_pos.contains_key(&cd.r) {
            continue;
        }
        let is_new_src = !last_acc.contains_key(&eff_src);
        if is_new_src && cd.wire == MAT_WIRE && deliv_pos.contains_key(&cd.p) {
            continue;
        }
        let ip = inplace.get(eff_src as usize).copied().unwrap_or(false);
        let lo = match last_acc.get(&eff_src) {
            Some(&r0) => r0 + 1,
            None => cd.p + ip as u32,
        };
        if lo > cd.oe {
            deliv_pos.insert(cd.r, ());
            acc.push((j, eff_src));
            continue;
        }
        let (l, rr) = (idx(lo), idx(cd.oe + 1));
        if seg.qry(1, 0, seg.sz, l, rr) >= 1 {
            seg.upd(1, 0, seg.sz, l, rr, -1);
            last_acc
                .entry(eff_src)
                .and_modify(|x| *x = (*x).max(cd.oe))
                .or_insert(cd.oe);
            if is_new_src && cd.wire == MAT_WIRE {
                mat_fill_pos.insert(cd.p, ());
            }
            deliv_pos.insert(cd.r, ());
            acc.push((j, eff_src));
        }
    }
    (acc, last_acc, n_alias)
}

fn select(mut a: Analysis) -> Plan {
    let t0 = Instant::now();
    let n = a.n as usize;
    let mut c: Vec<i16> = vec![0; n + 1];
    for iv in &a.intervals {
        c[iv.s as usize] += 1;
        c[iv.e as usize] -= 1;
    }
    let mut run = 0i32;
    for x in c.iter_mut() {
        run += *x as i32;
        assert!(run >= 0 && run < 32000);
        *x = run as i16;
    }

    let mut xs: Vec<u32> = Vec::with_capacity(3 * a.cands.len() + 2);
    for cd in &a.cands {
        xs.push(cd.p);
        xs.push(cd.p + 1);
        xs.push(cd.oe + 1);
    }
    xs.sort_unstable();
    xs.dedup();
    let m = xs.len().saturating_sub(1);
    let mut cmin = vec![i32::MAX / 2; m];
    for k in 0..m {
        let (lo, hi) = (xs[k] as usize, xs[k + 1] as usize);
        let mut mn = i32::MAX / 2;
        for &x in &c[lo..hi] {
            mn = mn.min(x as i32);
        }
        cmin[k] = mn;
    }
    drop(c);

    // Compute exact zero-blocked vs initially feasible census
    let idx = |x: u32| xs.binary_search(&x).unwrap();
    let seg_init = Seg::new(&cmin);
    let mut feas_indices: Vec<usize> = Vec::new();
    let mut zero_blocked = 0usize;
    for (j, cd) in a.cands.iter().enumerate() {
        let ip = a.inplace.get(cd.src as usize).copied().unwrap_or(false);
        let lo = cd.p + ip as u32;
        if lo > cd.oe {
            feas_indices.push(j);
        } else {
            let (l, rr) = (idx(lo), idx(cd.oe + 1));
            if seg_init.qry(1, 0, seg_init.sz, l, rr) >= 1 {
                feas_indices.push(j);
            } else {
                zero_blocked += 1;
            }
        }
    }
    drop(seg_init);

    let pred: HashMap<u32, u32> = a.mat_pred.iter().copied().collect();

    // EDF (increasing oe) over feasible candidates: exact Vorchöchli chaining (beats dense/multi/bneck/lagr across Q=720..1060)
    let (mut acc, last_acc, n_alias) =
        run_select_order(&a.cands, &a.inplace, &pred, &cmin, &xs, &feas_indices);
    acc.sort_unstable_by_key(|&(j, _)| a.cands[j].r);

    let mut copies: Vec<(u32, u32, u16)> = vec![];
    let mut inpl: Vec<(u32, u32, u16)> = vec![];
    let mut deliv: Vec<(u32, u32, bool, bool, u8)> = vec![];
    {
        let mut first: HashMap<u32, bool> = HashMap::default();
        for &(j, eff_src) in &acc {
            let cd = a.cands[j];
            if first.insert(eff_src, true).is_none() {
                if a.inplace.get(eff_src as usize).copied().unwrap_or(false) {
                    inpl.push((cd.p, eff_src, cd.wire));
                } else {
                    copies.push((cd.p, eff_src, cd.wire));
                }
            }
            let fin = last_acc[&eff_src] == cd.oe;
            deliv.push((cd.r, eff_src, fin, cd.tzero, cd.pol));
        }
    }
    copies.sort_unstable();
    inpl.sort_unstable();
    deliv.sort_unstable();
    a.intervals.sort_unstable_by_key(|x| x.s);

    let log = format!(
        "{} select(edf): feas {} zero_blk {} acc {} srcs {} (inpl {}) chained {} free {} s {:.1}",
        a.log,
        feas_indices.len(),
        zero_blocked,
        acc.len(),
        copies.len() + inpl.len(),
        inpl.len(),
        n_alias,
        a.free.len(),
        t0.elapsed().as_secs_f64()
    );
    Plan {
        intervals: a.intervals,
        donor_pool: a.donor_pool,
        free: a.free,
        copies,
        inpl,
        deliv,
        nq: a.nq,
        nb: a.nb,
        log,
    }
}

struct Em<'a, O: FnMut(Op)> {
    out: &'a mut O,
    cnt: Counts,
}
impl<'a, O: FnMut(Op)> Em<'a, O> {
    #[inline]
    fn emit(&mut self, op: Op) {
        self.cnt.add(&op);
        (self.out)(op);
    }
}

#[inline]
fn emit_loan_toggle<O: FnMut(Op)>(
    em: &mut Em<'_, O>,
    q: usize,
    kind: LoanKind,
    donor_pool: &[u16],
) {
    match kind {
        LoanKind::Zero => {}
        LoanKind::Const1 => {
            em.emit(mk_op(OperationType::X, q, usize::MAX, usize::MAX));
        }
        LoanKind::Dup { donor, neg } => {
            em.emit(mk_op(OperationType::CX, q, donor as usize, usize::MAX));
            if neg {
                em.emit(mk_op(OperationType::X, q, usize::MAX, usize::MAX));
            }
        }
        LoanKind::Xor2 { d1, d2, neg } => {
            em.emit(mk_op(OperationType::CX, q, d1 as usize, usize::MAX));
            em.emit(mk_op(OperationType::CX, q, d2 as usize, usize::MAX));
            if neg {
                em.emit(mk_op(OperationType::X, q, usize::MAX, usize::MAX));
            }
        }
        LoanKind::XorK { off, len, neg } => {
            let ds = &donor_pool[off as usize..off as usize + len as usize];
            for &d in ds {
                em.emit(mk_op(OperationType::CX, q, d as usize, usize::MAX));
            }
            if neg {
                em.emit(mk_op(OperationType::X, q, usize::MAX, usize::MAX));
            }
        }
    }
}

#[inline]
fn emit_pol_fixups<O: FnMut(Op)>(em: &mut Em<'_, O>, t: usize, ca: usize, cb: usize, pol: u8) {
    let (dfa, dfb, neg_h) = unpack_pol(pol);
    if dfa {
        em.emit(mk_op(OperationType::CX, t, cb, usize::MAX));
    }
    if dfb {
        em.emit(mk_op(OperationType::CX, t, ca, usize::MAX));
    }
    if (dfa && dfb) ^ neg_h {
        em.emit(mk_op(OperationType::X, t, usize::MAX, usize::MAX));
    }
}

#[inline]
fn emit_meas_pol<O: FnMut(Op)>(
    em: &mut Em<'_, O>,
    h: usize,
    ca: usize,
    cb: usize,
    pol: u8,
    mbit: BitId,
) {
    let (dfa, dfb, neg_h) = unpack_pol(pol);
    if neg_h {
        em.emit(mk_op(OperationType::X, h, usize::MAX, usize::MAX));
    }
    let mut m = Op::empty();
    m.kind = OperationType::Hmr;
    m.q_target = QubitId(h as u64);
    m.c_target = mbit;
    em.emit(m);
    if dfa {
        em.emit(mk_op(OperationType::X, ca, usize::MAX, usize::MAX));
    }
    if dfb {
        em.emit(mk_op(OperationType::X, cb, usize::MAX, usize::MAX));
    }
    let mut z = mk_op(OperationType::CZ, cb, ca, usize::MAX);
    z.c_condition = mbit;
    em.emit(z);
    if dfa {
        em.emit(mk_op(OperationType::X, ca, usize::MAX, usize::MAX));
    }
    if dfb {
        em.emit(mk_op(OperationType::X, cb, usize::MAX, usize::MAX));
    }
}

fn rewrite<C: Iterator<Item = Op>, O: FnMut(Op)>(pl: Plan, input: C, out: &mut O) -> String {
    let Plan { intervals, donor_pool, free, copies, inpl, deliv, nq, nb, log } = pl;
    let t0 = Instant::now();
    let mbit = BitId(nb);

    let mut held: Vec<u32> = vec![NONE; nq];
    let mut iend: Vec<u32> = vec![0; nq];
    let mut ikind: Vec<LoanKind> = vec![LoanKind::Zero; nq];
    let mut loan_active: Vec<bool> = vec![false; nq];

    let mut hold_wire: HashMap<u32, u16> = HashMap::default();
    let mut pool_zero: BTreeSet<(u32, u16)> = BTreeSet::new();
    let mut pool_loan: BTreeSet<(u32, u16)> = BTreeSet::new();
    let mut heap: BinaryHeap<Reverse<(u32, u16)>> = BinaryHeap::new();

    let (mut ii, mut ci, mut di, mut fi, mut ipi) = (0usize, 0usize, 0usize, 0usize, 0usize);
    let mut em = Em { out, cnt: Counts::default() };
    let mut cnt_in = Counts::default();
    let mut nfree_fallback = 0u64;
    let (mut hops, mut ncopy, mut nmat_fill, mut ndel, mut nfin_swap, mut nfin_meas, mut nfree_done) =
        (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut n_loans_activated = 0u64;

    let mut i: u32 = 0;
    let mut depth = 0usize;
    let mut inpl_wait: Option<usize> = None;
    let mut skip_cz = false;

    for op in input {
        cnt_in.add(&op);
        let mut mat_here: Option<usize> = None;
        if depth == 0 {
            // 1. interval starts
            while ii < intervals.len() && intervals[ii].s <= i {
                let iv = intervals[ii];
                assert_eq!(iv.s, i, "interval start skipped");
                let q = iv.q as usize;
                assert!(!loan_active[q], "wire {q} still loan_active at new interval {i}");
                iend[q] = iv.e;
                ikind[q] = iv.kind;
                heap.push(Reverse((iv.e, iv.q)));
                if held[q] == NONE {
                    match iv.kind {
                        LoanKind::Zero => {
                            pool_zero.insert((iv.e, iv.q));
                        }
                        LoanKind::Const1
                        | LoanKind::Dup { .. }
                        | LoanKind::Xor2 { .. }
                        | LoanKind::XorK { .. } => {
                            pool_loan.insert((iv.e, iv.q));
                        }
                    }
                } else {
                    assert_eq!(inpl_wait, Some(q), "held wire {q} starts an interval at {i}");
                    assert_eq!(iv.kind, LoanKind::Zero);
                    inpl_wait = None;
                }
                ii += 1;
            }
            // 2. interval ends (hops for held wires, restore active loans)
            let mut need: Vec<(usize, u32)> = vec![];
            let mut ending_restore: Vec<usize> = vec![];
            while let Some(&Reverse((e, q))) = heap.peek() {
                if e > i {
                    break;
                }
                assert_eq!(e, i, "interval end skipped");
                heap.pop();
                let q = q as usize;
                if held[q] != NONE {
                    need.push((q, held[q]));
                } else if loan_active[q] || ikind[q] == LoanKind::Zero {
                    pool_zero.remove(&(e, q as u16));
                } else {
                    pool_loan.remove(&(e, q as u16));
                }
                if loan_active[q] {
                    ending_restore.push(q);
                }
            }
            for (q, src) in need {
                let (e2, h2) = if let Some(x) = pool_zero.pop_last() {
                    x
                } else {
                    let (e2, h2) = pool_loan
                        .pop_last()
                        .unwrap_or_else(|| panic!("no idle wire for hop at {i}"));
                    emit_loan_toggle(&mut em, h2 as usize, ikind[h2 as usize], &donor_pool);
                    loan_active[h2 as usize] = true;
                    n_loans_activated += 1;
                    (e2, h2)
                };
                assert!(e2 > i);
                em.emit(mk_op(OperationType::Swap, h2 as usize, q, usize::MAX));
                held[q] = NONE;
                held[h2 as usize] = src;
                hold_wire.insert(src, h2);
                hops += 1;
            }
            for q in ending_restore {
                emit_loan_toggle(&mut em, q, ikind[q], &donor_pool);
                loan_active[q] = false;
                ikind[q] = LoanKind::Zero;
            }
            // 3. copies starting here
            while ci < copies.len() && copies[ci].0 <= i {
                let (p, src, wire) = copies[ci];
                assert_eq!(p, i);
                let (e2, h) = if let Some(x) = pool_zero.pop_last() {
                    x
                } else {
                    let (e2, h) = pool_loan
                        .pop_last()
                        .unwrap_or_else(|| panic!("no idle wire for copy at {i}"));
                    emit_loan_toggle(&mut em, h as usize, ikind[h as usize], &donor_pool);
                    loan_active[h as usize] = true;
                    n_loans_activated += 1;
                    (e2, h)
                };
                assert!(e2 > i);
                if wire == MAT_WIRE {
                    assert!(
                        op.kind == OperationType::CCX && op.c_condition == NO_BIT,
                        "MAT_WIRE copy at non-CCX {i}"
                    );
                    assert!(
                        !(di < deliv.len() && deliv[di].0 == i),
                        "MAT_WIRE fill collided with delivery at {i}"
                    );
                    assert!(
                        !(fi < free.len() && free[fi].0 == i),
                        "MAT_WIRE fill collided with free delivery at {i}"
                    );
                    let mut c = op;
                    c.q_target = QubitId(h as u64);
                    em.emit(c);
                    mat_here = Some(h as usize);
                    nmat_fill += 1;
                } else {
                    em.emit(mk_op(OperationType::CX, h as usize, wire as usize, usize::MAX));
                }
                held[h as usize] = src;
                hold_wire.insert(src, h);
                ncopy += 1;
                ci += 1;
            }
        } else {
            assert!(ii >= intervals.len() || intervals[ii].s > i);
            assert!(ci >= copies.len() || copies[ci].0 > i);
        }

        match op.kind {
            OperationType::PushCondition => depth += 1,
            OperationType::PopCondition => depth -= 1,
            _ => {}
        }

        if skip_cz {
            assert_eq!(op.kind, OperationType::CZ);
            skip_cz = false;
            i += 1;
            continue;
        }
        if ipi < inpl.len() && inpl[ipi].0 == i {
            let (_, src, wire) = inpl[ipi];
            ipi += 1;
            assert_eq!(op.kind, OperationType::Hmr);
            assert_eq!(op.q_target.0 as usize, wire as usize);
            assert_eq!(held[wire as usize], NONE);
            held[wire as usize] = src;
            hold_wire.insert(src, wire);
            inpl_wait = Some(wire as usize);
            skip_cz = true;
            ncopy += 1;
            i += 1;
            continue;
        }

        let mut tq = [0usize; 3];
        let nt = touched(&op, &mut tq);
        for &q in &tq[..nt] {
            assert!(held[q] == NONE, "op {i} touches held wire {q}");
            assert!(!loan_active[q], "op {i} touches loan_active wire {q}");
        }

        if di < deliv.len() && deliv[di].0 == i {
            let (_, src, fin, tzero, pol) = deliv[di];
            assert_eq!(op.kind, OperationType::CCX);
            let h = hold_wire[&src] as usize;
            let (ca, cb, t) = (
                op.q_control1.0 as usize,
                op.q_control2.0 as usize,
                op.q_target.0 as usize,
            );
            if fin {
                if tzero {
                    em.emit(mk_op(OperationType::Swap, t, h, usize::MAX));
                    emit_pol_fixups(&mut em, t, ca, cb, pol);
                    nfin_swap += 1;
                } else {
                    em.emit(mk_op(OperationType::CX, t, h, usize::MAX));
                    emit_pol_fixups(&mut em, t, ca, cb, pol);
                    emit_meas_pol(&mut em, h, ca, cb, pol, mbit);
                    nfin_meas += 1;
                }
                held[h] = NONE;
                hold_wire.remove(&src);
                assert!(iend[h] > i);
                pool_zero.insert((iend[h], h as u16));
            } else {
                em.emit(mk_op(OperationType::CX, t, h, usize::MAX));
                emit_pol_fixups(&mut em, t, ca, cb, pol);
            }
            ndel += 1;
            di += 1;
        } else if let Some(h) = mat_here {
            // Vorchöchli fill wrote a&b into h above; toggle original dirty target from h
            em.emit(mk_op(OperationType::CX, op.q_target.0 as usize, h, usize::MAX));
        } else if fi < free.len() && free[fi].0 == i && loan_active[free[fi].1 as usize] {
            // Pfandschwund: the witness wire is out on loan (dup / xor2 loans span witness reads, which analysis does
            // not count as uses; Gemini 4 Carbon review 5 C2), so it holds the loan's contents. Keep the original
            // Toffoli: its wires are touched here, so none of them is on loan.
            assert_eq!(op.kind, OperationType::CCX);
            em.emit(op);
            nfree_fallback += 1;
            fi += 1;
        } else if fi < free.len() && free[fi].0 == i {
            let (_, h, pol) = free[fi];
            assert_eq!(op.kind, OperationType::CCX);
            let (ca, cb, t) = (
                op.q_control1.0 as usize,
                op.q_control2.0 as usize,
                op.q_target.0 as usize,
            );
            em.emit(mk_op(OperationType::CX, t, h as usize, usize::MAX));
            emit_pol_fixups(&mut em, t, ca, cb, pol);
            nfree_done += 1;
            fi += 1;
        } else {
            em.emit(op);
        }
        i += 1;
    }

    // Restore any active loans that ran until the end of the stream!
    while let Some(Reverse((_, q))) = heap.pop() {
        let q = q as usize;
        if loan_active[q] {
            emit_loan_toggle(&mut em, q, ikind[q], &donor_pool);
            loan_active[q] = false;
        }
    }
    assert!(hold_wire.is_empty());

    let cnt_out = em.cnt;
    format!(
        "{} | HOLD_V3 before=({}, {}, {:.1}) after=({}, {}, {:.1}) deliv {} (swap {} meas {}) copies {} (mat_fills {}) hops {} free {} (on_loan_kept {}) loans_act {} rw_s {:.1}",
        log,
        cnt_in.ops,
        cnt_in.native,
        cnt_in.expected(),
        cnt_out.ops,
        cnt_out.native,
        cnt_out.expected(),
        ndel,
        nfin_swap,
        nfin_meas,
        ncopy,
        nmat_fill,
        hops,
        nfree_done,
        nfree_fallback,
        n_loans_activated,
        t0.elapsed().as_secs_f64()
    )
}

/// Run `hold_v2` directly on `Chunks` + `Pool` (~1x stream RAM).
pub fn run_chunks(chunks: Chunks, pool: &Pool, cfg: HoldV2Cfg) -> (Chunks, String) {
    let t0 = Instant::now();
    let n = chunks.n;
    let analysis = analyze(&|| chunks.iter(), n, &cfg);
    let plan = select(analysis);
    let mut out = ChunkOut::new(pool.clone());
    let log = rewrite(plan, Drain::new(chunks, pool.clone()), &mut |op| out.push(op));
    let out_c = out.finish();
    let line = format!("{} wall_s={:.1}", log, t0.elapsed().as_secs_f64());
    (out_c, line)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    fn sim_64(ops: &[Op], nq: usize, nb: usize) -> (Vec<u64>, u64) {
        let mut h = sha3::Shake256::default();
        h.update(b"hold-v2-unit");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(nq, nb.max(32), &mut xof);
        for k in 0..64usize {
            for q in 0..4.min(nq) {
                if (k >> q) & 1 != 0 {
                    sim.qubits[q] |= 1u64 << k;
                }
            }
        }
        sim.apply_iter(ops.iter());
        (sim.qubits.clone(), sim.phase)
    }

    #[test]
    fn hold_v2_exact_randomized_6q() {
        let nq = 7usize; // 4 input qubits (0..4) + 3 ancillas (4..7)
        let mut seed = 0x55aa_1234_9876_fedcu64;
        let mut rng = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed
        };
        let mut total_saved = 0i64;
        for trial in 0..100 {
            let mut ops = Vec::new();
            // Declare input register on qubits 0..4
            let mut r = Op::empty();
            r.kind = OperationType::Register;
            r.r_target = crate::circuit::RegisterId(0);
            ops.push(r);
            for q in 0..4 {
                let mut a = Op::empty();
                a.kind = OperationType::AppendToRegister;
                a.r_target = crate::circuit::RegisterId(0);
                a.q_target = QubitId(q as u64);
                ops.push(a);
            }
            // Pre-dirty ancillas 4,5 while leaving 6 idle to exercise Vorchöchli dirty-target holds & chaining!
            if trial >= 60 {
                ops.push(mk_op(OperationType::CX, 4, 0, usize::MAX));
                ops.push(mk_op(OperationType::CX, 5, 1, usize::MAX));
                // Touch 6 briefly then leave it clean
                ops.push(mk_op(OperationType::X, 6, usize::MAX, usize::MAX));
                ops.push(mk_op(OperationType::X, 6, usize::MAX, usize::MAX));
            }
            // Generate rich pattern with repeated products, X flips, const-1, duplicates, dirty Vorchöchli chains
            for _ in 0..70 {
                let r = (rng() >> 32) % 12;
                let a = (rng() as usize) % (if trial >= 60 { 6 } else { nq });
                let mut b = (rng() as usize) % (if trial >= 60 { 6 } else { nq });
                while b == a {
                    b = (rng() as usize) % (if trial >= 60 { 6 } else { nq });
                }
                let mut c = (rng() as usize) % (if trial >= 60 { 6 } else { nq });
                while c == a || c == b {
                    c = (rng() as usize) % (if trial >= 60 { 6 } else { nq });
                }
                match r {
                    0..=2 => ops.push(mk_op(OperationType::X, a, usize::MAX, usize::MAX)),
                    3..=5 => ops.push(mk_op(OperationType::CX, a, b, usize::MAX)),
                    6..=9 => ops.push(mk_op(OperationType::CCX, c, a, b)),
                    10 => {
                        // Compute product onto ancilla 4..7, use it, then Hmr + CZ uncompute!
                        let t = 4 + ((rng() as usize) % 3);
                        let c1 = (rng() as usize) % 4;
                        let mut c2 = (rng() as usize) % 4;
                        while c2 == c1 {
                            c2 = (rng() as usize) % 4;
                        }
                        // First reset t by CX or skip if not clean? Just emit CX/CCX pairs
                        ops.push(mk_op(OperationType::CCX, t, c1, c2));
                        if (rng() & 1) == 0 {
                            ops.push(mk_op(OperationType::X, t, usize::MAX, usize::MAX));
                        }
                        ops.push(mk_op(OperationType::CCX, (t + 1 - 4) % 3 + 4, c1, c2));
                    }
                    _ => {
                        // Duplicate wire onto an ancilla
                        let src = (rng() as usize) % 4;
                        let dst = 4 + ((rng() as usize) % 3);
                        ops.push(mk_op(OperationType::CX, dst, src, usize::MAX));
                    }
                }
            }
            let (nq_a, nb_a, _, _) = crate::circuit::analyze_ops(ops.iter());
            let ref_state = sim_64(&ops, nq_a as usize, nb_a as usize + 8);
            let t_before = ops.iter().filter(|o| o.kind == OperationType::CCX).count() as i64;
            let pool: Pool = Default::default();
            let cfg = HoldV2Cfg {
                tz_thread: false,
                min_loan_len: 1,
                min_xor2_loan_len: 1,
                ..HoldV2Cfg::default()
            };
            let (out_c, _) = run_chunks(Chunks::from_vec(ops), &pool, cfg);
            let out = out_c.into_vec(0);
            let t_after = out.iter().filter(|o| o.kind == OperationType::CCX).count() as i64;
            total_saved += t_before - t_after;
            let (nq_b, nb_b, _, _) = crate::circuit::analyze_ops(out.iter());
            assert!(nq_b <= nq_a, "peak_Q grew in trial {trial}");
            let got = sim_64(&out, nq_a as usize, nb_b as usize + 8);
            assert_eq!(got, ref_state, "hold_v2 mismatch trial {trial}");
        }
        eprintln!("hold_v2_exact_randomized_6q: 100/100 exact, total_saved_T={total_saved}");
        assert!(total_saved > 0);

        // Carbon A2 + Vorchöchli + polarity-flip + PushCondition/nested-frame fuzzer (100 trials)
        let mut cond_saved = 0i64;
        for trial in 0..100 {
            let mut ops = Vec::new();
            let mut r = Op::empty();
            r.kind = OperationType::Register;
            r.r_target = crate::circuit::RegisterId(0);
            ops.push(r);
            for q in 0..4 {
                let mut a = Op::empty();
                a.kind = OperationType::AppendToRegister;
                a.r_target = crate::circuit::RegisterId(0);
                a.q_target = QubitId(q as u64);
                ops.push(a);
            }
            let mut cr = Op::empty();
            cr.kind = OperationType::Register;
            cr.r_target = crate::circuit::RegisterId(1);
            ops.push(cr);
            for b in 0..2 {
                let mut a = Op::empty();
                a.kind = OperationType::AppendToRegister;
                a.r_target = crate::circuit::RegisterId(1);
                a.c_target = BitId(b as u64);
                ops.push(a);
            }
            let mut depth = 0usize;
            for step in 0..65 {
                if depth < 2 && step < 50 && (rng() % 7) == 0 {
                    let mut p = Op::empty();
                    p.kind = OperationType::PushCondition;
                    p.c_condition = BitId(rng() % 2);
                    ops.push(p);
                    depth += 1;
                } else if depth > 0 && ((rng() % 4) == 0 || step >= 58) {
                    let mut p = Op::empty();
                    p.kind = OperationType::PopCondition;
                    ops.push(p);
                    depth -= 1;
                }
                let kind = (rng() >> 32) % 10;
                let a = (rng() as usize) % 6;
                let mut b = (rng() as usize) % 6;
                while b == a { b = (rng() as usize) % 6; }
                let mut c = (rng() as usize) % nq;
                while c == a || c == b { c = (rng() as usize) % nq; }
                match kind {
                    0..=1 => ops.push(mk_op(OperationType::X, c, usize::MAX, usize::MAX)),
                    2..=3 => ops.push(mk_op(OperationType::CX, c, a, usize::MAX)),
                    4..=7 => ops.push(mk_op(OperationType::CCX, c, a, b)),
                    8 => {
                        let mut o = mk_op(OperationType::CCX, c, a, b);
                        o.c_condition = BitId(rng() % 2);
                        ops.push(o);
                    }
                    _ => {
                        let mut o = Op::empty();
                        o.kind = OperationType::BitInvert;
                        o.c_target = BitId(rng() % 2);
                        ops.push(o);
                    }
                }
            }
            while depth > 0 {
                let mut p = Op::empty();
                p.kind = OperationType::PopCondition;
                ops.push(p);
                depth -= 1;
            }
            let sim_cond = |stream: &[Op], nb_sim: usize| -> (Vec<u64>, u64) {
                let mut h = sha3::Shake256::default();
                h.update(b"hold-v3-cond-fuzz");
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq, nb_sim.max(32), &mut xof);
                for k in 0..64usize {
                    for q in 0..4 {
                        if (k >> q) & 1 != 0 { sim.qubits[q] |= 1u64 << k; }
                    }
                    for b in 0..2 {
                        if (k >> (4 + b)) & 1 != 0 { sim.bits[b] |= 1u64 << k; }
                    }
                }
                sim.apply_iter(stream.iter());
                (sim.qubits.clone(), sim.phase)
            };
            let (nq_a, nb_a, _, _) = crate::circuit::analyze_ops(ops.iter());
            let ref_state = sim_cond(&ops, nb_a as usize + 8);
            let t_before = ops.iter().filter(|o| o.kind == OperationType::CCX).count() as i64;
            let pool: Pool = Default::default();
            let cfg = HoldV2Cfg {
                tz_thread: false,
                min_loan_len: 1,
                min_xor2_loan_len: 1,
                ..HoldV2Cfg::default()
            };
            let (out_c, _) = run_chunks(Chunks::from_vec(ops), &pool, cfg);
            let out = out_c.into_vec(0);
            let t_after = out.iter().filter(|o| o.kind == OperationType::CCX).count() as i64;
            cond_saved += t_before - t_after;
            let (nq_b, nb_b, _, _) = crate::circuit::analyze_ops(out.iter());
            assert!(nq_b <= nq_a, "peak_Q grew in cond trial {trial}");
            let got = sim_cond(&out, nb_b as usize + 8);
            assert_eq!(got, ref_state, "hold_v3 cond fuzz mismatch trial {trial}");
        }
        eprintln!("hold_v3_cond_fuzz_6q: 100/100 exact, cond_saved_T={cond_saved}");
    }

    #[test]
    fn hold_v2_nullspace_xork_loan_exact() {
        // 4 input qubits (0..4) + 2 ancillas (4, 5): zero-wire starved!
        // q4 = q0 ^ q1 ^ q2 ^ 1 (3-donor negated XorK), q5 = q0 ^ q1 ^ q2 ^ q3 (4-donor XorK).
        // With nullspace loans OFF: 0 zero/const1/dup/xor2 intervals -> 0 T saved.
        // With nullspace loans ON: q4 is loaned via 3-donor XorK to hold (q0 & q1) across q5's dirty CCXs!
        let nq = 6usize;
        let mut ops = Vec::new();
        let mut r = Op::empty();
        r.kind = OperationType::Register;
        r.r_target = crate::circuit::RegisterId(0);
        ops.push(r);
        for q in 0..4 {
            let mut a = Op::empty();
            a.kind = OperationType::AppendToRegister;
            a.r_target = crate::circuit::RegisterId(0);
            a.q_target = QubitId(q as u64);
            ops.push(a);
        }
        // Build q4 = q0 ^ q1 ^ q2 ^ 1
        ops.push(mk_op(OperationType::CX, 4, 0, usize::MAX));
        ops.push(mk_op(OperationType::CX, 4, 1, usize::MAX));
        ops.push(mk_op(OperationType::CX, 4, 2, usize::MAX));
        ops.push(mk_op(OperationType::X, 4, usize::MAX, usize::MAX));
        // Build q5 = q0 ^ q1 ^ q2 ^ q3
        ops.push(mk_op(OperationType::CX, 5, 0, usize::MAX));
        ops.push(mk_op(OperationType::CX, 5, 1, usize::MAX));
        ops.push(mk_op(OperationType::CX, 5, 2, usize::MAX));
        ops.push(mk_op(OperationType::CX, 5, 3, usize::MAX));
        // Now ALL 6 wires are non-zero, pairwise distinct, and no Xor2 relation holds on q4!
        // Compute (q0 & q1) twice onto dirty q5 while q4 sits untouched across the span.
        ops.push(mk_op(OperationType::CCX, 5, 0, 1));
        ops.push(mk_op(OperationType::CX, 5, 3, usize::MAX));
        ops.push(mk_op(OperationType::X, 5, usize::MAX, usize::MAX));
        ops.push(mk_op(OperationType::CX, 5, 3, usize::MAX));
        ops.push(mk_op(OperationType::CCX, 5, 0, 1));
        ops.push(mk_op(OperationType::CX, 5, 3, usize::MAX));
        ops.push(mk_op(OperationType::CCX, 5, 0, 1));
        // Touch q4 at end so restoration must be exact!
        ops.push(mk_op(OperationType::CX, 5, 4, usize::MAX));

        let ref_state = sim_64(&ops, nq, 16);
        let t_before = ops.iter().filter(|o| o.kind == OperationType::CCX).count();
        let pool: Pool = Default::default();

        let cfg_off = HoldV2Cfg {
            tz_thread: false,
            min_loan_len: 1,
            enable_nullspace_loans: false,
            ..HoldV2Cfg::default()
        };
        let (out_off_c, log_off) = run_chunks(Chunks::from_vec(ops.clone()), &pool, cfg_off);
        let out_off = out_off_c.into_vec(0);
        let t_off = out_off.iter().filter(|o| o.kind == OperationType::CCX).count();
        assert_eq!(t_off, t_before, "expected 0 saved without nullspace loans: {log_off}");

        let cfg_on = HoldV2Cfg {
            tz_thread: false,
            min_loan_len: 1,
            enable_nullspace_loans: true,
            ..HoldV2Cfg::default()
        };
        let (out_on_c, log_on) = run_chunks(Chunks::from_vec(ops.clone()), &pool, cfg_on);
        let out_on = out_on_c.into_vec(0);
        let t_on = out_on.iter().filter(|o| o.kind == OperationType::CCX).count();
        assert!(t_on < t_before, "expected XorK nullspace loan to save T: {log_on}");
        assert!(log_on.contains("xork 1") || log_on.contains("xork 2"), "expected xork interval in log: {log_on}");

        let (out_on2_c, _) = run_chunks(Chunks::from_vec(ops), &pool, cfg_on);
        let out_on2 = out_on2_c.into_vec(0);
        assert_eq!(out_on, out_on2, "hold_v2 nullspace loans must be bit-exact deterministic");

        let (nq_b, nb_b, _, _) = crate::circuit::analyze_ops(out_on.iter());
        assert!(nq_b <= nq as u64, "peak_Q grew: {nq_b} > {nq}");
        let got = sim_64(&out_on, nq, nb_b as usize + 8);
        assert_eq!(got, ref_state, "hold_v2 XorK nullspace loan mismatch! {log_on}");
        eprintln!("hold_v2_nullspace_xork_loan_exact PASS: T {t_before}->{t_on} | {log_on}");
    }
}
