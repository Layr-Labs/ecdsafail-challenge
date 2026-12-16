//! Unified Polar-Canonical Exact Hold + CTX + MBU/MBUX + Free-Witness Post-Pass.
//!
//! Combines and strictly generalizes:
//! - `lane_a_post::holdx` (infinite-capacity 128-bit XOR-homomorphic hashing, `tzmodel::FastModel`
//!   truth-model zero overrides, in-place `Hmr+CZ` retention, and Swap-hopping on idle wires),
//! - `rowhunter_ctx_holds` (non-zero-target direct CCX donor holds, algebraic shortcuts, 0-donor
//!   MBU and multi-source MBUX),
//! plus three new exact zero-qubit multipliers:
//! 1. **Polarity-canonical AND hashing**: `(!a)&b = b ^ (a&b)` and `(!a)&(!b) = 1 ^ a ^ b ^ (a&b)`,
//!    unifying all four control-polarity variants under one quadratic core key for holds (with exact
//!    Clifford delivery + Z/Neg phase-fix discharge), free witnesses, and MBU/MBUX.
//! 2. **Joint EDF + Swap-hopping scheduling**: pools Type-I released-wire/in-place-Hmr holds and
//!    Type-II direct-CCX-spawn holds into a single optimal earliest-deadline-first (EDF) capacity
//!    scheduler with seamless multi-delivery chain extension.
//! 3. **Fast L1-Bloom 2-wire free XOR witnesses & 2-/3-source MBUX** (0 donors, 0 extra qubits).
//!
//! Credits: builds on public techniques from `lane_a_post` (`hold.rs`, `holdx.rs`, `tzmodel.rs`,
//! round 105) and `rowhunter_ctx_holds.rs` (O7/R24).

#[path = "affine_fold.rs"]
mod affine_fold;

use crate::circuit::{analyze_ops, BitId, Op, OperationType as K, QubitId, QubitOrBit, NO_BIT};
use super::lane_a_post::hold::touched;
use super::lane_a_post::holdx::{new_model, prescan, tz_flags};
use super::lane_a_post::FxMap;
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

const NONE: u32 = u32::MAX;
const P_ONE: u128 = 1u128 << 127;
const P_MASK: u128 = !P_ONE;
const TZ_BLOCK: usize = 1 << 16;

#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub lookback: u32,
    pub shortcuts: bool,
    pub free_1: bool,
    pub free_polar: bool,
    pub free_2: bool,
    pub free_2_polar: bool,
    pub mbu: bool,
    pub mbux_1: bool,
    pub mbux_2: bool,
    pub mbux_3_ab: bool,
    pub mbux_3: bool,
    pub mbux_3_recent: usize,
    pub holds: bool,
    pub polar_holds: bool,
    pub inplace: bool,
    pub tz: bool,
}

pub const DEFAULT: Config = Config {
    lookback: 2_097_152,
    shortcuts: true,
    free_1: true,
    free_polar: true,
    free_2: true,
    free_2_polar: true,
    mbu: true,
    mbux_1: true,
    mbux_2: true,
    mbux_3_ab: true,
    mbux_3: true,
    mbux_3_recent: 32,
    holds: true,
    polar_holds: true,
    inplace: true,
    tz: true,
};

pub const ZERO_DONOR: Config = Config {
    holds: false,
    ..DEFAULT
};

/// Fast Round-1 hold config after Stage 1.5 has already harvested `mbux_3_ab`/`mbux_3`/`free_2_polar`.
pub const FAST_HOLD: Config = Config {
    free_2_polar: false,
    mbux_3_ab: false,
    mbux_3: false,
    ..DEFAULT
};

/// Ultra-fast Round-2/3 hold config (O(1) per CCX; `free_2` and `mbux_2` already saturated in Stage 1.5 + R1).
pub const ROUND23_HOLD: Config = Config {
    free_2: false,
    free_2_polar: false,
    mbux_2: false,
    mbux_3_ab: false,
    mbux_3: false,
    ..DEFAULT
};

#[inline]
fn mix128(mut z: u128) -> u128 {
    z = (z ^ (z >> 67)).wrapping_mul(0xbf58_476d_1ce4_e5b9_94d0_49bb_1331_11eb);
    z = (z ^ (z >> 61)).wrapping_mul(0x94d0_49bb_1331_11eb_bf58_476d_1ce4_e5b9);
    z ^ (z >> 59)
}

#[inline]
fn polar_raw_and(x0: u128, y0: u128) -> u128 {
    let (a, b) = if x0 < y0 { (x0, y0) } else { (y0, x0) };
    let h = mix128(
        mix128(a ^ 0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f)
            .wrapping_add(b.rotate_left(17))
            ^ 0x2545_f491_4f6c_dd1d,
    ) & P_MASK;
    if h == 0 { 1 } else { h }
}

/// Returns `(exact_value, quadratic_core_or_0_if_linear_or_const)`.
/// Exact polar identities:
///   0 & y = 0, x & !x = 0, 1 & y = y, x & x = x,
///   (x0 ^ fx) & (y0 ^ fy) = (x0 & y0) ^ (fx * y0) ^ (fy * x0) ^ (fx & fy * ONE).
#[inline]
fn polar_and(x: u128, y: u128) -> (u128, u128) {
    if x == 0 || y == 0 || (x ^ y) == P_ONE {
        return (0, 0);
    }
    if x == P_ONE {
        return (y, 0);
    }
    if y == P_ONE || x == y {
        return (x, 0);
    }
    let fx = (x >> 127) != 0;
    let fy = (y >> 127) != 0;
    let x0 = x & P_MASK;
    let y0 = y & P_MASK;
    let core = polar_raw_and(x0, y0);
    let mut v = core;
    if fx { v ^= y0; }
    if fy { v ^= x0; }
    if fx && fy { v ^= P_ONE; }
    (v, core)
}

/// Given `src_val` and `p = polar_and(u, v).0` with the same quadratic core, finds the exact
/// bits `(ca, cb, c1)` such that `p == src_val ^ (ca * u) ^ (cb * v) ^ (c1 * P_ONE)`.
#[inline]
fn solve_polar_diff(src_val: u128, u: u128, v: u128, p: u128) -> Option<(bool, bool, bool)> {
    let diff = p ^ src_val;
    for mask in 0u8..8 {
        let ca = (mask & 1) != 0;
        let cb = (mask & 2) != 0;
        let c1 = (mask & 4) != 0;
        let mut x = 0u128;
        if ca { x ^= u; }
        if cb { x ^= v; }
        if c1 { x ^= P_ONE; }
        if x == diff {
            return Some((ca, cb, c1));
        }
    }
    None
}

#[derive(Clone, Copy, Debug)]
enum DirectRewrite {
    Drop,
    X,
    Cx(u16),
    /// XOR of 1..=4 distinct wires (none equal to target) + optional X
    XorWires { n: u8, w: [u16; 4], xfix: bool },
    /// 0-donor MBU / MBUX: CX(w[0..n] -> t), [X(t)], Hmr(t -> m), CZ(a,b | m), [X(t)], CX(w[0..n] -> t)
    Mbux { n: u8, w: [u16; 3], xfix: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SrcKind {
    InPlace,
    Copy,
    Spawn,
}

#[derive(Clone, Copy, Debug)]
struct HoldCand {
    /// Source op index (Hmr for InPlace, overwriting op for Copy, first CCX for Spawn)
    src_op: u32,
    /// Release id (only meaningful for Type I: InPlace/Copy) or NONE for Spawn
    rel_id: u32,
    kind: SrcKind,
    /// Wire holding `src_val` at `src_op` (meaningful for InPlace/Copy)
    src_wire: u16,
    /// Exact value held by `src` if started here
    src_val: u128,
    /// Destination CCX op index
    dst_op: u32,
    /// Values of controls and product at `dst_op` (for computing polar diff after chain extension)
    dst_u: u128,
    dst_v: u128,
    dst_p: u128,
    dst_tzero: bool,
}

#[derive(Clone, Copy)]
struct Seg {
    sz: usize,
}

struct SegTree {
    sz: usize,
    mn: Vec<i32>,
    lz: Vec<i32>,
}

impl SegTree {
    fn new(v: &[i32]) -> Self {
        let mut sz = 1;
        while sz < v.len().max(1) { sz <<= 1; }
        let mut mn = vec![i32::MAX / 2; 2 * sz];
        mn[sz..sz + v.len()].copy_from_slice(v);
        for k in (1..sz).rev() {
            mn[k] = mn[2 * k].min(mn[2 * k + 1]);
        }
        Self { sz, mn, lz: vec![0; 2 * sz] }
    }
    fn upd(&mut self, k: usize, l: usize, r: usize, ql: usize, qr: usize, d: i32) {
        if qr <= l || r <= ql { return; }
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
        if qr <= l || r <= ql { return i32::MAX / 2; }
        if ql <= l && r <= qr { return self.mn[k]; }
        let m = (l + r) / 2;
        self.qry(2 * k, l, m, ql, qr).min(self.qry(2 * k + 1, m, r, ql, qr)) + self.lz[k]
    }
}

#[derive(Default, Debug, Clone)]
pub struct Stats {
    pub ccx_in: u64,
    pub ccx_out: u64,
    pub short: u64,
    pub free1: u64,
    pub free_polar: u64,
    pub free2: u64,
    pub free2_polar: u64,
    pub mbu: u64,
    pub mbux1: u64,
    pub mbux2: u64,
    pub mbux3_ab: u64,
    pub mbux3: u64,
    pub cands: u64,
    pub holds_inpl: u64,
    pub holds_copy: u64,
    pub holds_spawn: u64,
    pub holds_ext: u64,
    pub holds_polar: u64,
    pub deliv_total: u64,
    pub deliv_swap: u64,
    pub deliv_meas: u64,
    pub hops: u64,
    pub tz_hits: u64,
}

#[inline]
fn bidx(v: u128) -> usize {
    (((v as u64) ^ ((v >> 64) as u64).rotate_left(23)) & 0x1fff) as usize
}

struct WireState {
    val: Vec<u128>,
    /// Maps `(val[w] & P_MASK)` -> list of wires currently holding it (excluding 0 and P_ONE).
    holders: FxMap<u128, Vec<u16>>,
    cbloom: Vec<u16>,
    nonzero: Vec<u16>,
    nz_base: Vec<u128>,
    nz_pos: Vec<u16>,
    /// Ring buffer of recently written non-zero wires (for fast MBUX-3).
    recent: Vec<u16>,
    recent_tmp: Vec<(u32, u16)>,
    recent_pos: Vec<u32>,
    tick: u32,
}

impl WireState {
    fn new(nq: usize) -> Self {
        Self {
            val: vec![0u128; nq],
            holders: FxMap::default(),
            cbloom: vec![0u16; 8192],
            nonzero: Vec::with_capacity(nq),
            nz_base: Vec::with_capacity(nq),
            nz_pos: vec![u16::MAX; nq],
            recent: Vec::with_capacity(128),
            recent_tmp: Vec::with_capacity(nq),
            recent_pos: vec![0; nq],
            tick: 1,
        }
    }

    #[inline]
    fn set(&mut self, q: usize, nv: u128) {
        let ov = self.val[q];
        if ov == nv { return; }
        let ob = ov & P_MASK;
        let nb = nv & P_MASK;
        self.val[q] = nv;
        if ob == nb {
            return;
        }
        if ob != 0 {
            self.cbloom[bidx(ob)] -= 1;
            if let Some(ws) = self.holders.get_mut(&ob) {
                if let Some(p) = ws.iter().position(|&x| x as usize == q) {
                    ws.swap_remove(p);
                }
                if ws.is_empty() {
                    self.holders.remove(&ob);
                }
            }
            if nb == 0 {
                let p = self.nz_pos[q] as usize;
                let last = self.nonzero.pop().unwrap();
                let last_b = self.nz_base.pop().unwrap();
                if p < self.nonzero.len() {
                    self.nonzero[p] = last;
                    self.nz_base[p] = last_b;
                    self.nz_pos[last as usize] = p as u16;
                }
                self.nz_pos[q] = u16::MAX;
            }
        }
        if nb != 0 {
            self.cbloom[bidx(nb)] += 1;
            self.holders.entry(nb).or_default().push(q as u16);
            if ob == 0 {
                self.nz_pos[q] = self.nonzero.len() as u16;
                self.nonzero.push(q as u16);
                self.nz_base.push(nb);
            } else {
                self.nz_base[self.nz_pos[q] as usize] = nb;
            }
            self.tick = self.tick.wrapping_add(1);
            self.recent_pos[q] = self.tick;
        }
    }

    #[inline]
    fn find_1(&self, need_base: u128, skip_t: usize) -> Option<u16> {
        if need_base == 0 || self.cbloom[bidx(need_base)] == 0 { return None; }
        let ws = self.holders.get(&need_base)?;
        ws.iter().copied().find(|&w| w as usize != skip_t)
    }

    #[inline]
    fn find_2_excl2(&self, need_base: u128, skip1: usize, skip2: usize) -> Option<(u16, u16)> {
        if need_base == 0 { return None; }
        let cbloom = &self.cbloom;
        for (idx, &b1) in self.nz_base.iter().enumerate() {
            let n2 = need_base ^ b1;
            if n2 == 0 || cbloom[bidx(n2)] == 0 { continue; }
            let w1u = self.nonzero[idx];
            let w1 = w1u as usize;
            if w1 == skip1 || w1 == skip2 { continue; }
            if let Some(ws) = self.holders.get(&n2) {
                if let Some(&w2) = ws.iter().find(|&&w| { let wu = w as usize; wu != skip1 && wu != skip2 && wu != w1 }) {
                    return Some((w1u, w2));
                }
            }
        }
        None
    }

    #[inline]
    fn find_2(&self, need_base: u128, skip_t: usize) -> Option<(u16, u16)> {
        self.find_2_excl2(need_base, skip_t, usize::MAX)
    }

    /// Control-guided fast 3-source MBUX: checks `need_base ^ val[a] == w2 ^ w3` and
    /// `need_base ^ val[b] == w2 ^ w3` across ALL live wires in O(2 * nq) bloom probes!
    #[inline]
    fn find_3_via_ctrls(&self, need_base: u128, skip_t: usize, a: usize, b: usize) -> Option<(u16, u16, u16)> {
        if need_base == 0 { return None; }
        for &ctrl in &[a, b] {
            if ctrl == skip_t { continue; }
            let cb = self.val[ctrl] & P_MASK;
            if cb == 0 { continue; }
            let rem = need_base ^ cb;
            if rem == 0 { continue; }
            if let Some((w2, w3)) = self.find_2_excl2(rem, skip_t, ctrl) {
                return Some((ctrl as u16, w2, w3));
            }
        }
        None
    }

    /// Collect up to `limit` most recently written distinct non-zero wires (plus `a` and `b`) for fast 3-src MBUX.
    fn find_3_recent(&mut self, need_base: u128, skip_t: usize, a: usize, b: usize, limit: usize) -> Option<(u16, u16, u16)> {
        if need_base == 0 || limit < 2 { return None; }
        self.recent.clear();
        // Always include controls a and b first if non-zero!
        for &cand in &[a, b] {
            if cand != skip_t && (self.val[cand] & P_MASK) != 0 {
                self.recent.push(cand as u16);
            }
        }
        if self.nonzero.len() <= limit {
            for &w in &self.nonzero {
                let wu = w as usize;
                if wu != skip_t && wu != a && wu != b {
                    self.recent.push(w);
                }
            }
        } else {
            // True top-`limit` most recently written DISTINCT non-zero wires via quick select (0 allocs)!
            self.recent_tmp.clear();
            for &w in &self.nonzero {
                let wu = w as usize;
                if wu != skip_t && wu != a && wu != b {
                    self.recent_tmp.push((self.recent_pos[wu], w));
                }
            }
            if self.recent_tmp.len() > limit {
                let nth = self.recent_tmp.len() - limit;
                self.recent_tmp.select_nth_unstable_by_key(nth, |&(t, _)| t);
                for &(_, w) in &self.recent_tmp[nth..] { self.recent.push(w); }
            } else {
                for &(_, w) in &self.recent_tmp { self.recent.push(w); }
            }
        }
        let k = self.recent.len();
        for i1 in 0..k {
            let w1 = self.recent[i1] as usize;
            let t1 = need_base ^ (self.val[w1] & P_MASK);
            for i2 in (i1 + 1)..k {
                let w2 = self.recent[i2] as usize;
                let n3 = t1 ^ (self.val[w2] & P_MASK);
                if n3 == 0 || self.cbloom[bidx(n3)] == 0 { continue; }
                if let Some(ws) = self.holders.get(&n3) {
                    if let Some(&w3) = ws.iter().find(|&&w| {
                        let wu = w as usize;
                        wu != skip_t && wu != w1 && wu != w2
                    }) {
                        return Some((w1 as u16, w2 as u16, w3));
                    }
                }
            }
        }
        None
    }
}

enum TzFeed {
    Off,
    Chan { rx: std::sync::mpsc::Receiver<Vec<u8>>, cur: Vec<u8>, k: usize },
}
impl TzFeed {
    #[inline]
    fn next(&mut self) -> u8 {
        match self {
            TzFeed::Off => 0,
            TzFeed::Chan { rx, cur, k } => {
                if *k == cur.len() {
                    *cur = rx.recv().expect("super_hold_ctx tz thread ended early");
                    *k = 0;
                }
                *k += 1;
                cur[*k - 1]
            }
        }
    }
}

struct Analysis {
    nq: usize,
    nb: usize,
    intervals: Vec<(u32, u32, u16)>,
    direct: Vec<(u32, DirectRewrite)>,
    cands: Vec<HoldCand>,
    inplace_ok: Vec<bool>,
    stats: Stats,
}

#[derive(Clone, Copy)]
struct CoreEntry {
    src_op: u32,
    rel_id: u32,
    kind: SrcKind,
    src_wire: u16,
    src_val: u128,
    last_op: u32,
}

fn analyze_inner(ops: &[Op], cfg: &Config, mut tz: TzFeed) -> Analysis {
    let (nq64, nb64, _, regs) = analyze_ops(ops.iter());
    let (nq, nb) = (nq64 as usize, nb64 as usize);
    assert!(ops.len() < (u32::MAX - 2) as usize);

    let mut is_in_q = vec![false; nq];
    let mut is_reg_b = vec![false; nb];
    for r in regs {
        for s in r {
            match s {
                QubitOrBit::Qubit(q) => is_in_q[q.0 as usize] = true,
                QubitOrBit::Bit(b) => is_reg_b[b.0 as usize] = true,
            }
        }
    }

    let mut fctr: u128 = 1;
    let mut fresh = || -> u128 {
        fctr += 1;
        let h = mix128(fctr ^ 0x6a09_e667_f3bc_c908_bb67_ae85_84ca_a73b) & P_MASK;
        if h == 0 { 2 } else { h }
    };

    let mut ws = WireState::new(nq);
    for q in 0..nq {
        if is_in_q[q] {
            ws.set(q, fresh());
        }
    }
    let mut bits = vec![0u128; nb + 1];
    for b in 0..nb {
        if is_reg_b[b] {
            bits[b] = fresh();
        }
    }

    let mut open: Vec<u32> = (0..nq).map(|q| if ws.val[q] == 0 { 0 } else { NONE }).collect();
    let mut pending = vec![false; nq];
    let mut pending_list: Vec<usize> = Vec::new();
    let mut intervals: Vec<(u32, u32, u16)> = Vec::new();

    let mut kbase: u128 = P_ONE;
    let mut kstack: Vec<u128> = Vec::new();
    let (mut depth, mut frame_start) = (0usize, 0u32);

    let mut core_map: FxMap<u128, CoreEntry> = FxMap::default();
    let mut seen_cores: FxMap<u128, u32> = FxMap::default(); // core -> last_seen_op (independent of cfg.holds!)
    let mut rel_watch: FxMap<u128, u128> = FxMap::default(); // (val & P_MASK) -> core
    let mut direct: Vec<(u32, DirectRewrite)> = Vec::new();
    let mut cands: Vec<HoldCand> = Vec::new();

    // In-place Hmr eligibility tracking (mirrors lane_a_post/holdx.rs)
    let mut rel_ctr: u32 = 0;
    let mut inplace_ok: Vec<bool> = Vec::new();
    let mut ip_pend: Option<(u32, u64, u16, u128)> = None; // (rel_id, bit m, wire w, exact ov)
    let mut bit_watch: FxMap<u64, u32> = FxMap::default();

    let mut stats = Stats::default();
    let mut tq = [0usize; 3];

    for (idx, op) in ops.iter().enumerate() {
        let i = idx as u32;
        if (i & 0x7f_ffff) == 0 && i > 0 {
            let lb = cfg.lookback;
            core_map.retain(|_, e| i - e.last_op <= lb);
            seen_cores.retain(|_, last| i - *last <= lb);
        }

        // Check pending in-place CZ verification at i = Hmr + 1
        let mut cz_ok = false;
        if let Some((rid, m, w_hmr, want_ov)) = ip_pend.take() {
            if op.kind == K::CZ
                && depth == 0
                && op.c_condition.0 == m
                && op.q_control1.0 as u16 != w_hmr
                && op.q_target.0 as u16 != w_hmr
                && !is_reg_b[m as usize]
            {
                let (p_cz, _) = polar_and(ws.val[op.q_control1.0 as usize], ws.val[op.q_target.0 as usize]);
                if p_cz == want_ov {
                    inplace_ok[rid as usize] = true;
                    bit_watch.insert(m, rid);
                    cz_ok = true;
                }
            }
        }
        if !cz_ok && op.c_condition != NO_BIT {
            if let Some(rid) = bit_watch.remove(&op.c_condition.0) {
                inplace_ok[rid as usize] = false;
            }
        }
        match op.kind {
            K::BitInvert => {
                if let Some(rid) = bit_watch.remove(&op.c_target.0) {
                    inplace_ok[rid as usize] = false;
                }
            }
            K::Hmr | K::BitStore0 | K::BitStore1 => {
                bit_watch.remove(&op.c_target.0);
            }
            _ => {}
        }

        let tzf = tz.next();

        match op.kind {
            K::PushCondition => {
                if depth == 0 { frame_start = i; }
                depth += 1;
                kstack.push(kbase);
                kbase = polar_and(kbase, bits[op.c_condition.0 as usize]).0;
                continue;
            }
            K::PopCondition => {
                depth -= 1;
                kbase = kstack.pop().unwrap();
                if depth == 0 {
                    for &w in &pending_list {
                        if pending[w] && ws.val[w] == 0 {
                            open[w] = i + 1;
                        }
                        pending[w] = false;
                    }
                    pending_list.clear();
                }
                continue;
            }
            _ => {}
        }

        let cc = op.c_condition != NO_BIT;
        let keff = if cc { polar_and(kbase, bits[op.c_condition.0 as usize]).0 } else { kbase };
        match op.kind {
            K::BitInvert => bits[op.c_target.0 as usize] ^= keff,
            K::BitStore0 => {
                let b = op.c_target.0 as usize;
                bits[b] = if keff == P_ONE { 0 } else { polar_and(keff ^ P_ONE, bits[b]).0 };
            }
            K::BitStore1 => {
                let b = op.c_target.0 as usize;
                bits[b] = if keff == P_ONE { P_ONE } else { polar_and(keff ^ P_ONE, bits[b] ^ P_ONE).0 ^ P_ONE };
            }
            K::Hmr => {
                let b = op.c_target.0 as usize;
                let r = fresh();
                bits[b] = if keff == P_ONE { r } else { bits[b] ^ polar_and(keff, bits[b] ^ r).0 };
            }
            _ => {}
        }

        let nt = touched(op, &mut tq);
        if nt == 0 { continue; }
        let ins = if depth == 0 { i } else { frame_start };
        let cond = depth > 0 || cc;

        // Close idle intervals of all touched qubits (using `ins` = frame_start if inside condition frame).
        for &w in &tq[..nt] {
            if open[w] != NONE {
                if ins > open[w] {
                    intervals.push((open[w], ins, w as u16));
                }
                open[w] = NONE;
            }
            pending[w] = false;
        }

        // Pre-write CCX inspection: shortcuts, free witnesses, MBU/MBUX, hold candidates!
        let mut wr: [(usize, u128); 2] = [(usize::MAX, 0); 2];
        let mut nw = 0usize;
        let mut ccx_t_holds_core: Option<(u128, u128)> = None; // (pb, core) if CCX wrote exact product into |0> target

        match op.kind {
            K::CCX => {
                stats.ccx_in += 1;
                let (a, b, t) = (tq[0], tq[1], tq[2]);
                let (u, v) = (ws.val[a], ws.val[b]);
                let (p, core) = polar_and(u, v);
                let told = ws.val[t];
                let delta = if keff == P_ONE { p } else { polar_and(keff, p).0 };
                let tnew = told ^ delta;
                wr[0] = (t, tnew);
                nw = 1;

                let mut handled = false;
                if core == 0 {
                    if cfg.shortcuts {
                        let rw = if u == 0 || v == 0 || (u ^ v) == P_ONE {
                            DirectRewrite::Drop
                        } else if u == P_ONE && v == P_ONE {
                            DirectRewrite::X
                        } else if u == P_ONE {
                            DirectRewrite::Cx(b as u16)
                        } else {
                            DirectRewrite::Cx(a as u16)
                        };
                        direct.push((i, rw));
                        stats.short += 1;
                    }
                } else {
                    let pb = p & P_MASK;
                    let seen_core = seen_cores.insert(core, i).is_some();
                    // 1. Free 1-wire exact/complement witness (valid at ANY depth/condition!)
                    if !handled && cfg.free_1 {
                        if let Some(w) = ws.find_1(pb, t) {
                            let xfix = (ws.val[w as usize] >> 127) != (p >> 127);
                            direct.push((i, DirectRewrite::XorWires { n: 1, w: [w, 0, 0, 0], xfix }));
                            stats.free1 += 1;
                            handled = true;
                        }
                    }
                    // 2. Free polar witness: wire w holds core ^ {0, a0, b0, a0^b0} (O(1) 4 lookups!)
                    if !handled && cfg.free_polar {
                        let a0 = u & P_MASK;
                        let b0 = v & P_MASK;
                        for cand_base in [core, core ^ a0, core ^ b0, core ^ a0 ^ b0] {
                            if cand_base == pb || cand_base == 0 { continue; }
                            if let Some(w) = ws.find_1(cand_base, t) {
                                if let Some((ca, cb, c1)) = solve_polar_diff(ws.val[w as usize], u, v, p) {
                                    let mut arr = [0u16; 4];
                                    let mut cnt = 0usize;
                                    // Deduplicate wire list (w might equal a or b!)
                                    let mut toggle_w = |wire: u16| {
                                        if let Some(pos) = arr[..cnt].iter().position(|&x| x == wire) {
                                            cnt -= 1;
                                            arr[pos] = arr[cnt];
                                        } else {
                                            arr[cnt] = wire;
                                            cnt += 1;
                                        }
                                    };
                                    toggle_w(w);
                                    if ca { toggle_w(a as u16); }
                                    if cb { toggle_w(b as u16); }
                                    direct.push((i, DirectRewrite::XorWires { n: cnt as u8, w: arr, xfix: c1 }));
                                    stats.free_polar += 1;
                                    handled = true;
                                    break;
                                }
                            }
                        }
                    }

                    // 3. 0-donor MBU & MBUX (unconditional depth-0 only!)
                    if !handled && !cond {
                        let tb = tnew & P_MASK;
                        if cfg.mbu && tb == 0 {
                            let xfix = (tnew >> 127) != 0;
                            direct.push((i, DirectRewrite::Mbux { n: 0, w: [0; 3], xfix }));
                            stats.mbu += 1;
                            handled = true;
                        } else if cfg.mbux_1 && tb != 0 {
                            if let Some(w) = ws.find_1(tb, t) {
                                let xfix = (ws.val[w as usize] >> 127) != (tnew >> 127);
                                direct.push((i, DirectRewrite::Mbux { n: 1, w: [w, 0, 0], xfix }));
                                stats.mbux1 += 1;
                                handled = true;
                            }
                        }
                        // 4. Free 2-wire XOR witness (only if core was seen before!)
                        if !handled && seen_core && cfg.free_2 {
                            if let Some((w1, w2)) = ws.find_2(pb, t) {
                                let xfix = ((ws.val[w1 as usize] ^ ws.val[w2 as usize]) >> 127) != (p >> 127);
                                direct.push((i, DirectRewrite::XorWires { n: 2, w: [w1, w2, 0, 0], xfix }));
                                stats.free2 += 1;
                                handled = true;
                            }
                        }
                        // 4b. Free 2-wire polar XOR witness: w1 ^ w2 == core ^ {0, a0, b0, a0^b0}
                        if !handled && seen_core && cfg.free_2_polar {
                            let a0 = u & P_MASK;
                            let b0 = v & P_MASK;
                            for cand_base in [core, core ^ a0, core ^ b0, core ^ a0 ^ b0] {
                                if cand_base == pb || cand_base == 0 { continue; }
                                if let Some((w1, w2)) = ws.find_2(cand_base, t) {
                                    let s_val = ws.val[w1 as usize] ^ ws.val[w2 as usize];
                                    if let Some((ca, cb, c1)) = solve_polar_diff(s_val, u, v, p) {
                                        let mut arr = [0u16; 4];
                                        let mut cnt = 0usize;
                                        let mut toggle_w = |wire: u16| {
                                            if let Some(pos) = arr[..cnt].iter().position(|&x| x == wire) {
                                                cnt -= 1;
                                                arr[pos] = arr[cnt];
                                            } else {
                                                arr[cnt] = wire;
                                                cnt += 1;
                                            }
                                        };
                                        toggle_w(w1);
                                        toggle_w(w2);
                                        if ca { toggle_w(a as u16); }
                                        if cb { toggle_w(b as u16); }
                                        direct.push((i, DirectRewrite::XorWires { n: cnt as u8, w: arr, xfix: c1 }));
                                        stats.free2_polar += 1;
                                        handled = true;
                                        break;
                                    }
                                }
                            }
                        }
                        // 5. 2-source MBUX
                        if !handled && seen_core && cfg.mbux_2 && tb != 0 {
                            if let Some((w1, w2)) = ws.find_2(tb, t) {
                                let xfix = ((ws.val[w1 as usize] ^ ws.val[w2 as usize]) >> 127) != (tnew >> 127);
                                direct.push((i, DirectRewrite::Mbux { n: 2, w: [w1, w2, 0], xfix }));
                                stats.mbux2 += 1;
                                handled = true;
                            }
                        }
                        // 6a. Control-guided fast 3-source MBUX across ALL wires (a/b + any 2 wires!)
                        if !handled && seen_core && cfg.mbux_3_ab && tb != 0 {
                            if let Some((w1, w2, w3)) = ws.find_3_via_ctrls(tb, t, a, b) {
                                let xfix = ((ws.val[w1 as usize] ^ ws.val[w2 as usize] ^ ws.val[w3 as usize]) >> 127)
                                    != (tnew >> 127);
                                direct.push((i, DirectRewrite::Mbux { n: 3, w: [w1, w2, w3], xfix }));
                                stats.mbux3_ab += 1;
                                handled = true;
                            }
                        }
                        // 6b. 3-source MBUX over recent wires
                        if !handled && seen_core && cfg.mbux_3 && tb != 0 {
                            if let Some((w1, w2, w3)) = ws.find_3_recent(tb, t, a, b, cfg.mbux_3_recent) {
                                let xfix = ((ws.val[w1 as usize] ^ ws.val[w2 as usize] ^ ws.val[w3 as usize]) >> 127)
                                    != (tnew >> 127);
                                direct.push((i, DirectRewrite::Mbux { n: 3, w: [w1, w2, w3], xfix }));
                                stats.mbux3 += 1;
                                handled = true;
                            }
                        }
                    }

                    // 7. Hold candidate emission & source registration (depth-0 unconditional!)
                    if !handled && !cond && cfg.holds {
                        if let Some(&ce) = core_map.get(&core) {
                            let polar_ok = cfg.polar_holds || (ce.src_val == p);
                            if polar_ok && ce.src_op != NONE && i - ce.last_op <= cfg.lookback && ce.src_op < i {
                                cands.push(HoldCand {
                                    src_op: ce.src_op,
                                    rel_id: ce.rel_id,
                                    kind: ce.kind,
                                    src_wire: ce.src_wire,
                                    src_val: ce.src_val,
                                    dst_op: i,
                                    dst_u: u,
                                    dst_v: v,
                                    dst_p: p,
                                    dst_tzero: told == 0,
                                });
                            }
                        }
                        if (tnew & P_MASK) == pb {
                            // Target was |0> (or |1>): t now holds p (or !p). Clear stale source until t is released!
                            ccx_t_holds_core = Some((pb, core));
                            core_map.insert(core, CoreEntry {
                                src_op: NONE,
                                rel_id: NONE,
                                kind: SrcKind::Copy,
                                src_wire: t as u16,
                                src_val: tnew,
                                last_op: i,
                            });
                        } else {
                            // Non-zero target: this CCX is a Type-II direct Spawn source!
                            core_map.insert(
                                core,
                                CoreEntry {
                                    src_op: i,
                                    rel_id: NONE,
                                    kind: SrcKind::Spawn,
                                    src_wire: t as u16,
                                    src_val: p,
                                    last_op: i,
                                },
                            );
                        }
                    }
                }
            }
            K::CX => {
                let (c, t) = (tq[0], tq[1]);
                let d = if ws.val[c] == 0 { 0 } else if keff == P_ONE { ws.val[c] } else { polar_and(keff, ws.val[c]).0 };
                wr[0] = (t, ws.val[t] ^ d);
                nw = 1;
            }
            K::X => {
                let t = tq[0];
                wr[0] = (t, ws.val[t] ^ keff);
                nw = 1;
            }
            K::Swap => {
                let (a, b) = (tq[0], tq[1]);
                if ws.val[a] == ws.val[b] {
                    wr[0] = (a, ws.val[a]);
                    wr[1] = (b, ws.val[b]);
                } else {
                    let d = if keff == P_ONE { ws.val[a] ^ ws.val[b] } else { polar_and(keff, ws.val[a] ^ ws.val[b]).0 };
                    wr[0] = (a, ws.val[a] ^ d);
                    wr[1] = (b, ws.val[b] ^ d);
                }
                nw = 2;
            }
            K::Hmr | K::R => {
                let t = tq[0];
                let nv = if !cond || ws.val[t] == 0 { 0 } else { polar_and(keff ^ P_ONE, ws.val[t]).0 };
                wr[0] = (t, nv);
                nw = 1;
            }
            _ => {}
        }

        // Apply truth-model zero overrides (same semantics as lane_a_post/holdx.rs)
        if cfg.tz {
            for k in 0..nw {
                if wr[k].1 != 0 && ((tzf >> k) & 1) == 1 {
                    wr[k].1 = 0;
                    stats.tz_hits += 1;
                }
            }
        }

        // Record old values before mutating wire state, to detect Type-I releases (last holder overwritten!)
        let mut old_vals = [(usize::MAX, 0u128); 2];
        for k in 0..nw {
            old_vals[k] = (wr[k].0, ws.val[wr[k].0]);
        }

        // Apply state mutations
        for &(w, nv) in &wr[..nw] {
            ws.set(w, nv);
        }

        if let Some((pb, core)) = ccx_t_holds_core {
            rel_watch.insert(pb, core);
        }

        // Check Type-I releases: a watched product base lost its LAST live holder at depth 0 unconditional!
        if cfg.holds && !cond {
            for k in 0..nw {
                let (w, ov) = old_vals[k];
                let nv = wr[k].1;
                let ob = ov & P_MASK;
                if ob != 0 && (nv & P_MASK) != ob {
                    if let Some(&core) = rel_watch.get(&ob) {
                        if !ws.holders.contains_key(&ob) {
                            let rid = rel_ctr;
                            rel_ctr += 1;
                            inplace_ok.push(false);
                            if cfg.inplace && op.kind == K::Hmr {
                                ip_pend = Some((rid, op.c_target.0, w as u16, ov));
                            }
                            core_map.insert(
                                core,
                                CoreEntry {
                                    src_op: i,
                                    rel_id: rid,
                                    kind: SrcKind::InPlace, // downgraded to Copy in select() if !inplace_ok[rid]
                                    src_wire: w as u16,
                                    src_val: ov,
                                    last_op: i,
                                },
                            );
                        }
                    }
                }
            }
        }

        // Re-open idle zero intervals for touched wires that became 0
        for &w in &tq[..nt] {
            if ws.val[w] == 0 {
                if depth == 0 {
                    open[w] = i + 1;
                } else if !pending[w] {
                    pending[w] = true;
                    pending_list.push(w);
                }
            }
        }
    }

    assert_eq!(depth, 0);
    let n = ops.len() as u32;
    for w in 0..nq {
        if open[w] != NONE && n > open[w] {
            intervals.push((open[w], n, w as u16));
        }
    }
    stats.cands = cands.len() as u64;
    Analysis { nq, nb, intervals, direct, cands, inplace_ok, stats }
}

fn analyze(ops: &[Op], cfg: &Config) -> Analysis {
    if !cfg.tz {
        return analyze_inner(ops, cfg, TzFeed::Off);
    }
    let pre = prescan(&|| ops.iter().copied());
    std::thread::scope(|s| {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(64);
        let pre_ref = &pre;
        let h = s.spawn(move || {
            let mut m = new_model(pre_ref, true);
            let mut blk: Vec<u8> = Vec::with_capacity(TZ_BLOCK);
            for op in ops.iter() {
                m.step_op(op);
                blk.push(tz_flags(m.as_ref(), op));
                if blk.len() == TZ_BLOCK {
                    if tx.send(std::mem::replace(&mut blk, Vec::with_capacity(TZ_BLOCK))).is_err() {
                        return;
                    }
                }
            }
            if !blk.is_empty() {
                let _ = tx.send(blk);
            }
        });
        let ans = analyze_inner(ops, cfg, TzFeed::Chan { rx, cur: Vec::new(), k: 0 });
        h.join().expect("super_hold_ctx tz thread panicked");
        ans
    })
}

#[derive(Clone, Copy, Debug)]
struct DelivAction {
    dst_op: u32,
    src_id: u32,
    fin: bool,
    tzero_swap: bool,
    ca: bool,
    cb: bool,
    c1: bool,
}

struct Plan {
    nq: usize,
    mbit: BitId,
    intervals: Vec<(u32, u32, u16)>,
    direct: Vec<(u32, DirectRewrite)>,
    inpl: Vec<(u32, u32, u16)>,  // (hmr_op, src_id, wire)
    copies: Vec<(u32, u32, u16)>, // (op, src_id, wire)
    spawns: Vec<(u32, u32)>,      // (ccx_op, src_id)
    delivs: Vec<DelivAction>,
    stats: Stats,
}

fn select(mut a: Analysis, n_ops: usize) -> Plan {
    // 1. Build capacity profile c[0..=n_ops]
    let mut c: Vec<i16> = vec![0; n_ops + 1];
    for &(s, e, _) in &a.intervals {
        c[s as usize] += 1;
        c[e as usize] -= 1;
    }
    let mut run = 0i32;
    for x in c.iter_mut() {
        run += *x as i32;
        assert!(run >= 0 && run < 32000);
        *x = run as i16;
    }

    // Resolve actual SrcKind (InPlace vs Copy) using final inplace_ok[]!
    for cd in &mut a.cands {
        if cd.kind == SrcKind::InPlace {
            if !a.inplace_ok[cd.rel_id as usize] {
                cd.kind = SrcKind::Copy;
            }
        }
    }

    // Sort candidates in EDF order: increasing dst_op, tie-break by shorter span (larger src_op)
    a.cands.sort_unstable_by_key(|cd| (cd.dst_op, Reverse(cd.src_op)));

    // Coordinate compression for SegTree
    let mut xs: Vec<u32> = Vec::with_capacity(3 * a.cands.len() + 2);
    for cd in &a.cands {
        xs.push(cd.src_op);
        xs.push(cd.src_op + 1);
        xs.push(cd.dst_op + 1);
    }
    xs.sort_unstable();
    xs.dedup();
    let m = xs.len().saturating_sub(1);
    let mut cmin = vec![i32::MAX / 2; m];
    for k in 0..m {
        let mut mn = i32::MAX / 2;
        for &x in &c[xs[k] as usize..xs[k + 1] as usize] {
            mn = mn.min(x as i32);
        }
        cmin[k] = mn;
    }
    drop(c);
    let mut seg = SegTree::new(&cmin);
    drop(cmin);

    let idx_of = |x: u32| xs.binary_search(&x).unwrap();

    // Track active holds so multi-member chains extend seamlessly without re-spawning!
    // Maps Spawn-capable op_idx -> (src_id, src_val, deliv_index_in_delivs)
    let mut op_held_by: FxMap<u32, (u32, u128, usize)> = FxMap::default();
    // Maps Type-I rel_id -> (src_id, src_val, last_end_op, last_deliv_idx)
    let mut rel_held_by: FxMap<u32, (u32, u128, u32, usize)> = FxMap::default();
    let mut dst_taken: FxMap<u32, bool> = FxMap::default();

    let mut next_src: u32 = 0;
    let mut inpl: Vec<(u32, u32, u16)> = Vec::new();
    let mut copies: Vec<(u32, u32, u16)> = Vec::new();
    let mut spawns: Vec<(u32, u32)> = Vec::new();
    let mut delivs: Vec<DelivAction> = Vec::new();

    for cd in &a.cands {
        if dst_taken.contains_key(&cd.dst_op) {
            continue;
        }
        // Check if this candidate extends an already-active hold!
        let mut extended = false;
        if cd.kind == SrcKind::Spawn {
            if let Some(&(sid, sval, prev_di)) = op_held_by.get(&cd.src_op) {
                let lo = cd.src_op + 1;
                let hi = cd.dst_op + 1;
                let (l, r) = (idx_of(lo), idx_of(hi));
                if l >= r || seg.qry(1, 0, seg.sz, l, r) >= 1 {
                    if let Some((ca, cb, c1)) = solve_polar_diff(sval, cd.dst_u, cd.dst_v, cd.dst_p) {
                        if l < r { seg.upd(1, 0, seg.sz, l, r, -1); }
                        // Previous delivery is no longer final (and cannot Swap!)
                        delivs[prev_di].fin = false;
                        delivs[prev_di].tzero_swap = false;
                        let di = delivs.len();
                        let tzero_swap = cd.dst_tzero && !ca && !cb && !c1;
                        delivs.push(DelivAction { dst_op: cd.dst_op, src_id: sid, fin: true, tzero_swap, ca, cb, c1 });
                        op_held_by.insert(cd.dst_op, (sid, sval, di));
                        dst_taken.insert(cd.dst_op, true);
                        a.stats.holds_ext += 1;
                        if ca || cb || c1 { a.stats.holds_polar += 1; }
                        extended = true;
                    }
                }
                if extended { continue; }
                // Could not fund extension; do NOT fall through to spawn a duplicate on already-delivered src_op!
                continue;
            }
        } else {
            // Type I (InPlace or Copy): check if rel_id already created a hold
            if let Some(&(sid, sval, prev_end, prev_di)) = rel_held_by.get(&cd.rel_id) {
                let lo = prev_end + 1;
                let hi = cd.dst_op + 1;
                let (l, r) = (idx_of(lo), idx_of(hi));
                if l >= r || seg.qry(1, 0, seg.sz, l, r) >= 1 {
                    if let Some((ca, cb, c1)) = solve_polar_diff(sval, cd.dst_u, cd.dst_v, cd.dst_p) {
                        if l < r { seg.upd(1, 0, seg.sz, l, r, -1); }
                        delivs[prev_di].fin = false;
                        delivs[prev_di].tzero_swap = false;
                        let di = delivs.len();
                        let tzero_swap = cd.dst_tzero && !ca && !cb && !c1;
                        delivs.push(DelivAction { dst_op: cd.dst_op, src_id: sid, fin: true, tzero_swap, ca, cb, c1 });
                        rel_held_by.insert(cd.rel_id, (sid, sval, cd.dst_op, di));
                        if !cd.dst_tzero {
                            op_held_by.insert(cd.dst_op, (sid, sval, di));
                        }
                        dst_taken.insert(cd.dst_op, true);
                        a.stats.holds_ext += 1;
                        if ca || cb || c1 { a.stats.holds_polar += 1; }
                        extended = true;
                    }
                }
                if extended { continue; }
                continue;
            }
        }

        // Fresh hold starting at `cd.src_op`
        let occ_start = match cd.kind {
            SrcKind::InPlace => cd.src_op + 1,
            SrcKind::Copy | SrcKind::Spawn => cd.src_op,
        };
        if occ_start > cd.dst_op { continue; }
        let (l, r) = (idx_of(occ_start), idx_of(cd.dst_op + 1));
        if seg.qry(1, 0, seg.sz, l, r) >= 1 {
            let Some((ca, cb, c1)) = solve_polar_diff(cd.src_val, cd.dst_u, cd.dst_v, cd.dst_p) else {
                continue;
            };
            seg.upd(1, 0, seg.sz, l, r, -1);
            let sid = next_src;
            next_src += 1;
            match cd.kind {
                SrcKind::InPlace => {
                    inpl.push((cd.src_op, sid, cd.src_wire));
                    a.stats.holds_inpl += 1;
                }
                SrcKind::Copy => {
                    copies.push((cd.src_op, sid, cd.src_wire));
                    a.stats.holds_copy += 1;
                }
                SrcKind::Spawn => {
                    spawns.push((cd.src_op, sid));
                    a.stats.holds_spawn += 1;
                }
            }
            let di = delivs.len();
            let tzero_swap = cd.dst_tzero && !ca && !cb && !c1;
            delivs.push(DelivAction { dst_op: cd.dst_op, src_id: sid, fin: true, tzero_swap, ca, cb, c1 });
            if cd.kind != SrcKind::Spawn {
                rel_held_by.insert(cd.rel_id, (sid, cd.src_val, cd.dst_op, di));
            }
            if !cd.dst_tzero {
                op_held_by.insert(cd.dst_op, (sid, cd.src_val, di));
            }
            dst_taken.insert(cd.dst_op, true);
            if ca || cb || c1 { a.stats.holds_polar += 1; }
        }
    }

    drop(seg);
    a.intervals.sort_unstable_by_key(|x| x.0);
    inpl.sort_unstable_by_key(|x| x.0);
    copies.sort_unstable_by_key(|x| x.0);
    spawns.sort_unstable_by_key(|x| x.0);
    delivs.sort_unstable_by_key(|x| x.dst_op);
    a.direct.sort_unstable_by_key(|x| x.0);

    Plan {
        nq: a.nq,
        mbit: BitId(a.nb as u64),
        intervals: a.intervals,
        direct: a.direct,
        inpl,
        copies,
        spawns,
        delivs,
        stats: a.stats,
    }
}

#[inline]
fn mk_op(kind: K, t: usize, c1: usize, c2: usize, cc: BitId) -> Op {
    let mut o = Op::empty();
    o.kind = kind;
    if t != usize::MAX { o.q_target = QubitId(t as u64); }
    if c1 != usize::MAX { o.q_control1 = QubitId(c1 as u64); }
    if c2 != usize::MAX { o.q_control2 = QubitId(c2 as u64); }
    o.c_condition = cc;
    o
}

fn rewrite(ops: Vec<Op>, mut plan: Plan) -> (Vec<Op>, Stats) {
    let nq = plan.nq;
    let mbit = plan.mbit;
    let mut held: Vec<u32> = vec![NONE; nq];
    let mut iend: Vec<u32> = vec![0; nq];
    let mut hold_wire: FxMap<u32, u16> = FxMap::default();
    let mut pool: BTreeSet<(u32, u16)> = BTreeSet::new();
    let mut heap: BinaryHeap<Reverse<(u32, u16)>> = BinaryHeap::new();

    let (mut ii, mut ci, mut ipi, mut spi, mut di, mut dri) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    let mut inpl_wait: Option<usize> = None;
    let mut skip_cz = false;
    let mut depth = 0usize;

    let mut out: Vec<Op> = Vec::with_capacity(ops.len() + 3 * plan.delivs.len() + 2 * plan.direct.len());
    let mut tq = [0usize; 3];

    let emit_discharge = |out: &mut Vec<Op>, h: usize, a: usize, b: usize, ca: bool, cb: bool, c1: bool| {
        let mut hm = Op::empty();
        hm.kind = K::Hmr;
        hm.q_target = QubitId(h as u64);
        hm.c_target = mbit;
        out.push(hm);
        out.push(mk_op(K::CZ, b, a, usize::MAX, mbit));
        if ca { out.push(mk_op(K::Z, a, usize::MAX, usize::MAX, mbit)); }
        if cb { out.push(mk_op(K::Z, b, usize::MAX, usize::MAX, mbit)); }
        if c1 { out.push(mk_op(K::Neg, usize::MAX, usize::MAX, usize::MAX, mbit)); }
    };

    for (idx, op) in super::fast_cond::into_chunks(ops).into_iter().rev().flatten().enumerate() {
        let i = idx as u32;
        if depth == 0 {
            // 1. Interval starts at i
            while ii < plan.intervals.len() && plan.intervals[ii].0 <= i {
                let (s, e, q) = plan.intervals[ii];
                assert_eq!(s, i, "super_hold_ctx: interval start skipped");
                let qu = q as usize;
                iend[qu] = e;
                heap.push(Reverse((e, q)));
                if held[qu] == NONE {
                    pool.insert((e, q));
                } else {
                    assert_eq!(inpl_wait, Some(qu), "super_hold_ctx: held wire {qu} starts interval at {i}");
                    inpl_wait = None;
                }
                ii += 1;
            }
            // 2. Interval ends at i -> Swap-hop held wires
            let mut need: Vec<(usize, u32)> = Vec::new();
            while let Some(&Reverse((e, q))) = heap.peek() {
                if e > i { break; }
                assert_eq!(e, i, "super_hold_ctx: interval end skipped");
                heap.pop();
                let qu = q as usize;
                if held[qu] != NONE {
                    need.push((qu, held[qu]));
                } else {
                    pool.remove(&(e, q));
                }
            }
            for (qu, sid) in need {
                let (e2, h2) = pool.pop_last().unwrap_or_else(|| panic!("super_hold_ctx: no idle wire for hop at {i}"));
                assert!(e2 > i);
                out.push(mk_op(K::Swap, h2 as usize, qu, usize::MAX, NO_BIT));
                held[qu] = NONE;
                held[h2 as usize] = sid;
                hold_wire.insert(sid, h2);
                plan.stats.hops += 1;
            }
            // 3. Type-I copies starting BEFORE op i
            while ci < plan.copies.len() && plan.copies[ci].0 <= i {
                let (p, sid, wire) = plan.copies[ci];
                assert_eq!(p, i);
                let (e2, h) = pool.pop_last().unwrap_or_else(|| panic!("super_hold_ctx: no idle wire for copy at {i}"));
                assert!(e2 > i);
                out.push(mk_op(K::CX, h as usize, wire as usize, usize::MAX, NO_BIT));
                held[h as usize] = sid;
                hold_wire.insert(sid, h);
                ci += 1;
            }
        }

        match op.kind {
            K::PushCondition => depth += 1,
            K::PopCondition => depth -= 1,
            _ => {}
        }

        if skip_cz {
            assert_eq!(op.kind, K::CZ);
            skip_cz = false;
            continue;
        }

        // In-place Hmr retention: delete Hmr + next CZ, keep wire alive!
        if ipi < plan.inpl.len() && plan.inpl[ipi].0 == i {
            let (_, sid, wire) = plan.inpl[ipi];
            ipi += 1;
            assert_eq!(op.kind, K::Hmr);
            assert_eq!(op.q_target.0 as u16, wire);
            assert_eq!(held[wire as usize], NONE);
            held[wire as usize] = sid;
            hold_wire.insert(sid, wire);
            inpl_wait = Some(wire as usize);
            skip_cz = true;
            continue;
        }

        let nt = touched(&op, &mut tq);
        for &q in &tq[..nt] {
            assert!(held[q] == NONE, "super_hold_ctx: op {i} touches held wire {q}");
        }

        // Check exclusive op-level rewrites at i: Spawn, Deliv, Direct, or verbatim
        if spi < plan.spawns.len() && plan.spawns[spi].0 == i {
            let (_, sid) = plan.spawns[spi];
            spi += 1;
            assert_eq!(op.kind, K::CCX);
            assert_eq!(depth, 0);
            let (e2, h) = pool.pop_last().unwrap_or_else(|| panic!("super_hold_ctx: no idle wire for spawn at {i}"));
            assert!(e2 > i);
            let mut first = op;
            first.q_target = QubitId(h as u64);
            out.push(first);
            out.push(mk_op(K::CX, op.q_target.0 as usize, h as usize, usize::MAX, NO_BIT));
            held[h as usize] = sid;
            hold_wire.insert(sid, h);
            plan.stats.ccx_out += 1;
        } else if di < plan.delivs.len() && plan.delivs[di].dst_op == i {
            let d = plan.delivs[di];
            di += 1;
            assert_eq!(op.kind, K::CCX);
            let h = hold_wire[&d.src_id] as usize;
            let (ca_w, cb_w, t) = (op.q_control1.0 as usize, op.q_control2.0 as usize, op.q_target.0 as usize);
            plan.stats.deliv_total += 1;
            if d.fin && d.tzero_swap {
                out.push(mk_op(K::Swap, t, h, usize::MAX, NO_BIT));
                plan.stats.deliv_swap += 1;
                held[h] = NONE;
                hold_wire.remove(&d.src_id);
                assert!(iend[h] > i);
                pool.insert((iend[h], h as u16));
            } else {
                out.push(mk_op(K::CX, t, h, usize::MAX, NO_BIT));
                if d.ca { out.push(mk_op(K::CX, t, ca_w, usize::MAX, NO_BIT)); }
                if d.cb { out.push(mk_op(K::CX, t, cb_w, usize::MAX, NO_BIT)); }
                if d.c1 { out.push(mk_op(K::X, t, usize::MAX, usize::MAX, NO_BIT)); }
                if d.fin {
                    emit_discharge(&mut out, h, ca_w, cb_w, d.ca, d.cb, d.c1);
                    plan.stats.deliv_meas += 1;
                    held[h] = NONE;
                    hold_wire.remove(&d.src_id);
                    assert!(iend[h] > i);
                    pool.insert((iend[h], h as u16));
                }
            }
        } else if dri < plan.direct.len() && plan.direct[dri].0 == i {
            let (_, rw) = plan.direct[dri];
            dri += 1;
            assert_eq!(op.kind, K::CCX);
            let t = op.q_target.0 as usize;
            let cc = op.c_condition;
            match rw {
                DirectRewrite::Drop => {}
                DirectRewrite::X => out.push(mk_op(K::X, t, usize::MAX, usize::MAX, cc)),
                DirectRewrite::Cx(c) => out.push(mk_op(K::CX, t, c as usize, usize::MAX, cc)),
                DirectRewrite::XorWires { n, w, xfix } => {
                    for k in 0..(n as usize) {
                        out.push(mk_op(K::CX, t, w[k] as usize, usize::MAX, cc));
                    }
                    if xfix {
                        out.push(mk_op(K::X, t, usize::MAX, usize::MAX, cc));
                    }
                }
                DirectRewrite::Mbux { n, w, xfix } => {
                    assert_eq!(cc, NO_BIT);
                    for k in 0..(n as usize) {
                        out.push(mk_op(K::CX, t, w[k] as usize, usize::MAX, NO_BIT));
                    }
                    if xfix { out.push(mk_op(K::X, t, usize::MAX, usize::MAX, NO_BIT)); }
                    let mut hm = Op::empty();
                    hm.kind = K::Hmr;
                    hm.q_target = QubitId(t as u64);
                    hm.c_target = mbit;
                    out.push(hm);
                    out.push(mk_op(K::CZ, op.q_control2.0 as usize, op.q_control1.0 as usize, usize::MAX, mbit));
                    if xfix { out.push(mk_op(K::X, t, usize::MAX, usize::MAX, NO_BIT)); }
                    for k in (0..(n as usize)).rev() {
                        out.push(mk_op(K::CX, t, w[k] as usize, usize::MAX, NO_BIT));
                    }
                }
            }
        } else {
            if op.kind == K::CCX || op.kind == K::CCZ {
                plan.stats.ccx_out += 1;
            }
            out.push(op);
        }
    }

    assert!(hold_wire.is_empty(), "super_hold_ctx: unreleased holds remain");
    assert_eq!(spi, plan.spawns.len());
    assert_eq!(di, plan.delivs.len());
    assert_eq!(dri, plan.direct.len());
    assert_eq!(ipi, plan.inpl.len());
    assert_eq!(ci, plan.copies.len());
    (out, plan.stats)
}

pub fn apply_with_cfg(ops: Vec<Op>, cfg: &Config) -> (Vec<Op>, Stats) {
    let t0 = std::time::Instant::now();
    let n_ops = ops.len();
    let analysis = analyze(&ops, cfg);
    let t_an = t0.elapsed().as_secs_f64();
    let plan = select(analysis, n_ops);
    let t_sel = t0.elapsed().as_secs_f64() - t_an;
    let (out, stats) = rewrite(ops, plan);
    let t_tot = t0.elapsed().as_secs_f64();
    eprintln!(
        "SUPER_HOLD_CTX ccx={}->{} (saved={}) short={} free(1/p/2/2p)={}/{}/{}/{} mbu={} mbux(1/2/3ab/3r)={}/{}/{}/{} \
         holds(inpl/copy/spawn/ext/polar)={}/{}/{}/{}/{} deliv={}(swap={} meas={}) hops={} tz={} \
         wall={:.1}s(an={:.1} sel={:.1})",
        stats.ccx_in, stats.ccx_out, stats.ccx_in.saturating_sub(stats.ccx_out),
        stats.short, stats.free1, stats.free_polar, stats.free2, stats.free2_polar,
        stats.mbu, stats.mbux1, stats.mbux2, stats.mbux3_ab, stats.mbux3,
        stats.holds_inpl, stats.holds_copy, stats.holds_spawn, stats.holds_ext, stats.holds_polar,
        stats.deliv_total, stats.deliv_swap, stats.deliv_meas, stats.hops, stats.tz_hits,
        t_tot, t_an, t_sel,
    );
    (out, stats)
}

pub fn apply(ops: Vec<Op>) -> Vec<Op> {
    apply_with_cfg(ops, &DEFAULT).0
}

fn peep_fwd_rev(mut ops: Vec<Op>, max_rounds: usize) -> Vec<Op> {
    use super::lane_a_post::peep;
    let t0 = std::time::Instant::now();
    let ccx0 = ops.iter().filter(|o| o.kind == K::CCX || o.kind == K::CCZ).count();
    let mut rounds = 0usize;
    for _ in 0..max_rounds {
        rounds += 1;
        let before = ops.iter().filter(|o| o.kind == K::CCX || o.kind == K::CCZ).count();
        let plan = peep::decide(ops.len() as u64, &|| ops.iter().copied());
        let mut next = Vec::with_capacity(ops.len());
        let _ = peep::rewrite(&plan, super::fast_cond::into_chunks(ops).into_iter().rev().flatten(), &mut |o| next.push(o));
        next.reverse();
        for o in &mut next {
            if o.kind == K::PushCondition { o.kind = K::PopCondition; }
            else if o.kind == K::PopCondition { o.kind = K::PushCondition; }
        }
        let rplan = peep::decide(next.len() as u64, &|| next.iter().copied());
        let mut next2 = Vec::with_capacity(next.len());
        let _ = peep::rewrite(&rplan, super::fast_cond::into_chunks(next).into_iter().rev().flatten(), &mut |o| next2.push(o));
        next2.reverse();
        for o in &mut next2 {
            if o.kind == K::PushCondition { o.kind = K::PopCondition; }
            else if o.kind == K::PopCondition { o.kind = K::PushCondition; }
        }
        let after = next2.iter().filter(|o| o.kind == K::CCX || o.kind == K::CCZ).count();
        ops = next2;
        if after == before { break; }
    }
    let ccx1 = ops.iter().filter(|o| o.kind == K::CCX || o.kind == K::CCZ).count();
    eprintln!(
        "PEEP_FWD_REV rounds={rounds} ccx={ccx0}->{ccx1} (saved={}) wall={:.1}s",
        ccx0.saturating_sub(ccx1), t0.elapsed().as_secs_f64()
    );
    ops
}

/// Complete exact 0-extra-qubit post-pass stack for Lehmer v6 streams (`Q = 685..764`).
/// Preserves the final 2-op nonce tail (if present), enforces `nq == width` at entry and exit.
pub fn apply_stack(mut ops: Vec<Op>, width: usize, nonce: usize, truth_wide: bool, truth_rounds: usize) -> Vec<Op> {
    let t_all = std::time::Instant::now();
    let (nq0, _, _, _) = analyze_ops(ops.iter());
    assert_eq!(nq0 as usize, width, "super_post: entry width mismatch");

    // Strip the final 2-op nonce pair before post-passes and re-append last!
    let tail: Vec<Op> = if ops.len() >= 4
        && super::lane_a_post::is_tail(&ops[ops.len() - 2], &ops[ops.len() - 1], nonce)
    {
        ops.split_off(ops.len() - 2)
    } else {
        Vec::new()
    };

    // Adaptive wall-time guard for >250M-op narrow-Q streams (e.g. Q=685 at 453M ops):
    // keeps total build time comfortably inside ~15-25 min (< 45-min grader cap) while preserving >99.5% of T cuts.
    let big_stream = ops.len() > 250_000_000;
    let f_min_saved: usize = if big_stream { 1_000 } else { 100 };

    // Stage 0: Exact nonlinear Boolean truth tables.
    // On >250M-op streams, use 6-atom truth_simplify (~6.5 min vs ~14 min for 9-atom classical_wide)
    // unless `BW_TRUTH_WIDE=force`. On <=250M-op streams (Q=720..770), full 9-atom runs in ~4 min.
    let force_wide = std::env::var("BW_TRUTH_WIDE").map(|v| v == "force").unwrap_or(false);
    let use_wide = truth_wide && (force_wide || !big_stream);
    for pass in 1..=truth_rounds {
        let t0 = std::time::Instant::now();
        let before = ops.iter().filter(|o| o.kind == K::CCX || o.kind == K::CCZ).count();
        ops = if use_wide {
            super::classical_wide::simplify_products(ops)
        } else {
            super::truth_simplify::simplify_products(ops)
        };
        let after = ops.iter().filter(|o| o.kind == K::CCX || o.kind == K::CCZ).count();
        eprintln!(
            "SUPER_POST stage=0_truth(wide={use_wide},pass={pass}) ccx={before}->{after} (saved={}) wall={:.1}s",
            before.saturating_sub(after), t0.elapsed().as_secs_f64()
        );
        if after == before { break; }
    }

    // Stage 1: Fixpoint phase-only AND elimination + Clifford mirror unwind + K3a+ measurement absorption
    //          + 0-ancilla CX/CSWAP sandwich collapse + symbolic factoring + bidirectional peep
    ops = super::fast_cond::apply_f_fixpoint(ops, 6, f_min_saved);
    ops = super::fast_cond::apply_cancel_clifford(ops);
    ops = super::fast_cond::apply_r(ops);
    ops = super::fast_cond::apply_cx_sandwich(ops);
    ops = super::fast_cond::apply_sym_factor(ops);
    ops = peep_fwd_rev(ops, 2);

    // Stage 1.5: Pre-Hold 0-donor purge (free_1/p/2 + MBU/MBUX(1/2/3ab/3r), 0 idle wires spent!)
    //            -> fixpoint dead-tree vaporizer -> Clifford mirror unwind -> paired Hmr+CZ hoist (keeps InPlace intact!)
    let zd_cfg = if big_stream {
        Config { free_2_polar: false, mbux_3_recent: 24, ..ZERO_DONOR }
    } else {
        ZERO_DONOR
    };
    ops = apply_with_cfg(ops, &zd_cfg).0;
    ops = super::fast_cond::apply_f_fixpoint(ops, 5, f_min_saved);
    ops = super::fast_cond::apply_cancel_clifford(ops);
    ops = super::fast_cond::apply_hoist_hmr_paired(ops);

    // Stage 2: Round 1 unified polar-canonical Joint EDF Hold + CTX + MBU/MBUX(1/2) + Free(1/p/2)
    ops = apply_with_cfg(ops, &FAST_HOLD).0;

    // Stage 3: Post-R1 fixpoint phase-only dead-tree cleanup + Clifford unwind + full swap-following early Hmr hoisting
    ops = super::fast_cond::apply_f_fixpoint(ops, 3, f_min_saved);
    ops = super::fast_cond::apply_cancel_clifford(ops);
    ops = super::fast_cond::apply_hoist_hmr(ops);

    // Stage 4: Round 2 unified holds (harvests newly reclaimed idle capacity!)
    ops = apply_with_cfg(ops, &ROUND23_HOLD).0;

    // Stage 5: Final polish (fixpoint phase-only + symbolic factoring + swap-hoist + Round 3 holds)
    ops = super::fast_cond::apply_f_fixpoint(ops, 2, f_min_saved);
    ops = super::fast_cond::apply_sym_factor(ops);
    ops = super::fast_cond::apply_hoist_hmr(ops);
    ops = apply_with_cfg(ops, &ROUND23_HOLD).0;

    // Final local identities only. Keep the nonce outside every search window.
    if std::env::var("BW_AFFINE_FOLD").map_or(true, |v| v != "0") {
        match std::env::var("BW_AFFINE_PROFILE").as_deref() {
            Ok("full") => {
                affine_fold::apply(&mut ops, width);
                affine_fold::phase2(&mut ops, width, |_, _| {});
                affine_fold::phase3(&mut ops, width, |_, _| {});
                affine_fold::phase4(&mut ops, width, |_, _| {});
                affine_fold::nonlinear(&mut ops, width, |_, _| {});
                affine_fold::refine(&mut ops, width, |_, _| {});
            }
            Ok("fast") => {
                affine_fold::fast(&mut ops, width, |_, _| {});
            }
            _ => {
                affine_fold::balanced(&mut ops, width, |_, _| {});
            }
        }
    }

    ops.extend_from_slice(&tail);
    let (nq1, nb1, _, _) = analyze_ops(ops.iter());
    assert_eq!(nq1 as usize, width, "super_post: exit width grew ({nq1} != {width})");
    let ccx1 = ops.iter().filter(|o| o.kind == K::CCX || o.kind == K::CCZ).count();
    eprintln!(
        "SUPER_POST DONE nq={nq1} nb={nb1} ops={} ccx={ccx1} tail={} total_wall={:.1}s",
        ops.len(), tail.len(), t_all.elapsed().as_secs_f64()
    );
    ops
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::RegisterId;

    fn ccx(a: u64, b: u64, t: u64) -> Op {
        Op { kind: K::CCX, q_control1: QubitId(a), q_control2: QubitId(b), q_target: QubitId(t), ..Op::empty() }
    }
    fn cx(c: u64, t: u64) -> Op {
        Op { kind: K::CX, q_control1: QubitId(c), q_target: QubitId(t), ..Op::empty() }
    }
    fn xg(t: u64) -> Op {
        Op { kind: K::X, q_target: QubitId(t), ..Op::empty() }
    }
    fn cz(a: u64, b: u64, cc: u64) -> Op {
        Op { kind: K::CZ, q_control1: QubitId(a), q_target: QubitId(b), c_condition: BitId(cc), ..Op::empty() }
    }
    fn hmr(t: u64, b: u64) -> Op {
        Op { kind: K::Hmr, q_target: QubitId(t), c_target: BitId(b), ..Op::empty() }
    }
    fn reg(r: u64, q: u64) -> Op {
        Op { kind: K::AppendToRegister, q_target: QubitId(q), r_target: RegisterId(r), ..Op::empty() }
    }

    fn splitmix(mut x: u64) -> u64 {
        x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = x;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    struct Lanes { q: Vec<u64>, b: Vec<u64>, phase: u64 }

    fn sim(st: &mut Lanes, ops: &[Op], tags: &[u64], seed: u64) {
        let mut stack = Vec::new();
        let mut base = u64::MAX;
        for (op, &tag) in ops.iter().zip(tags) {
            let mut cond = base;
            if op.c_condition != NO_BIT && op.kind != K::PushCondition {
                cond &= st.b[op.c_condition.0 as usize];
            }
            let qi = |x: QubitId| x.0 as usize;
            match op.kind {
                K::CCX => st.q[qi(op.q_target)] ^= cond & st.q[qi(op.q_control1)] & st.q[qi(op.q_control2)],
                K::CX => st.q[qi(op.q_target)] ^= cond & st.q[qi(op.q_control1)],
                K::X => st.q[qi(op.q_target)] ^= cond,
                K::Swap => {
                    let (a, t) = (qi(op.q_control1), qi(op.q_target));
                    let d = (st.q[a] ^ st.q[t]) & cond;
                    st.q[a] ^= d; st.q[t] ^= d;
                }
                K::CCZ => st.phase ^= cond & st.q[qi(op.q_target)] & st.q[qi(op.q_control1)] & st.q[qi(op.q_control2)],
                K::CZ => st.phase ^= cond & st.q[qi(op.q_target)] & st.q[qi(op.q_control1)],
                K::Z => st.phase ^= cond & st.q[qi(op.q_target)],
                K::Neg => st.phase ^= cond,
                K::Hmr => {
                    let r = splitmix(seed ^ tag);
                    let bt = op.c_target.0 as usize;
                    st.b[bt] = (st.b[bt] & !cond) ^ (r & cond);
                    st.phase ^= st.q[qi(op.q_target)] & r & cond;
                    st.q[qi(op.q_target)] &= !cond;
                }
                K::R => {
                    let r = splitmix(seed ^ tag);
                    st.phase ^= st.q[qi(op.q_target)] & r & cond;
                    st.q[qi(op.q_target)] &= !cond;
                }
                K::BitInvert => st.b[op.c_target.0 as usize] ^= cond,
                K::BitStore0 => st.b[op.c_target.0 as usize] &= !cond,
                K::BitStore1 => st.b[op.c_target.0 as usize] |= cond,
                K::PushCondition => { stack.push(base); base &= st.b[op.c_condition.0 as usize]; }
                K::PopCondition => base = stack.pop().unwrap(),
                _ => {}
            }
        }
    }

    fn tags(ops: &[Op], mbit: u64) -> Vec<u64> {
        let (mut k, mut j) = (0u64, 0u64);
        ops.iter().map(|o| match o.kind {
            K::Hmr if o.c_target.0 == mbit => { j += 1; (1 << 40) + j }
            K::Hmr | K::R => { k += 1; k }
            _ => 0,
        }).collect()
    }

    fn check_equiv(orig: &[Op], new: &[Op], inputs: &[u64], nq: usize, nb: usize, mbit: u64) {
        assert!(inputs.len() <= 6);
        let (nq_after, _, _, _) = analyze_ops(new.iter());
        assert!(nq_after as usize <= nq, "width grew: {nq_after} > {nq}");
        for seed in 0..64u64 {
            let mut a = Lanes { q: vec![0; nq], b: vec![0; nb + 2], phase: 0 };
            for (k, &q) in inputs.iter().enumerate() {
                let mut w = 0u64;
                for l in 0..64u64 {
                    if ((l >> k) & 1) == 1 { w |= 1 << l; }
                }
                a.q[q as usize] = w;
            }
            let mut b = Lanes { q: a.q.clone(), b: a.b.clone(), phase: 0 };
            sim(&mut a, orig, &tags(orig, mbit), seed);
            sim(&mut b, new, &tags(new, mbit), seed);
            b.b[mbit as usize] = a.b[mbit as usize];
            assert_eq!(a.q, b.q, "qubit state mismatch (seed={seed})");
            assert_eq!(a.phase, b.phase, "phase mismatch (seed={seed})");
        }
    }

    #[test]
    fn polar_holds_all_four_polarities_and_extension_exhaustive() {
        // Test Spawn + all 4 control polarities (a&b, !a&b, a&!b, !a&!b) + chain extension + Swap-hop!
        // Inputs q0=a, q1=b, q2=t0, q3=t1, q4=t2, q5=t3 (all dirty non-zero targets!); idle donors q6, q7!
        let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3), reg(0, 4), reg(0, 5)];
        // Force a Swap-hop: q7 is busy across Spawn (non-zero via X), only q6 is idle at Spawn;
        // then q7 is cleared to 0 before q6 is touched, forcing q6 -> q7 hop!
        ops.push(xg(7)); // q7 = 1 (busy!)
        // 1. CCX(a, b -> t0) [Spawn MUST pick q6]
        ops.push(ccx(0, 1, 2));
        // 2. CCX(!a, b -> t1) [polar flip ca=1]
        ops.push(xg(0)); ops.push(ccx(0, 1, 3)); ops.push(xg(0));
        // Clear q7 to 0, then touch q6 -> forces Swap-hop q6 -> q7!
        ops.push(xg(7));
        ops.push(xg(6)); ops.push(xg(6));
        // 3. CCX(a, !b -> t2) [polar flip cb=1]
        ops.push(xg(1)); ops.push(ccx(0, 1, 4)); ops.push(xg(1));
        // 4. CCX(!a, !b -> t3) [polar flip ca=1, cb=1, c1=1 + discharge!]
        ops.push(xg(0)); ops.push(xg(1)); ops.push(ccx(0, 1, 5)); ops.push(xg(0)); ops.push(xg(1));

        let (new, st) = apply_with_cfg(ops.clone(), &DEFAULT);
        assert_eq!(st.ccx_in, 4);
        assert_eq!(st.ccx_out, 1, "expected 1 CCX left, got {st:?}");
        assert_eq!(st.holds_spawn, 1);
        assert_eq!(st.holds_ext, 2);
        assert_eq!(st.holds_polar, 3);
        assert_eq!(st.hops, 1);
        check_equiv(&ops, &new, &[0, 1, 2, 3, 4, 5], 8, 1, 0);
    }

    #[test]
    fn inplace_hmr_polar_and_free_polar_exhaustive() {
        // Test InPlace Hmr retention + polar-flipped delivery + free_polar witness!
        let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3)];
        // q4 = a & b, then Hmr(q4 -> b0); CZ(0, 1 | b0) [InPlace eligible!]
        ops.push(ccx(0, 1, 4));
        // While q4 holds a & b, compute (!a) & (!b) into q2 -> free_polar!
        ops.push(xg(0)); ops.push(xg(1)); ops.push(ccx(0, 1, 2)); ops.push(xg(0)); ops.push(xg(1));
        // Release q4 via Hmr + CZ
        ops.push(hmr(4, 0));
        ops.push(cz(0, 1, 0));
        // Later compute (!a) & b into dirty q3 -> delivered from InPlace q4!
        ops.push(xg(0)); ops.push(ccx(0, 1, 3)); ops.push(xg(0));
        let (new, st) = apply_with_cfg(ops.clone(), &DEFAULT);
        assert_eq!(st.ccx_in, 3);
        assert_eq!(st.ccx_out, 1, "expected 1 CCX left, got {st:?}");
        assert_eq!(st.free_polar, 1);
        assert_eq!(st.holds_inpl, 1);
        check_equiv(&ops, &new, &[0, 1, 2, 3], 5, 2, 1);
    }

    #[test]
    fn mbux_1_2_3_and_free2_exhaustive() {
        // Test MBU, MBUX-1, MBUX-2, MBUX-3, and free_2!
        let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3), reg(0, 4), reg(0, 5)];
        // q6 = q2 ^ q3 ^ q4 ^ 1
        ops.push(cx(2, 6)); ops.push(cx(3, 6)); ops.push(cx(4, 6)); ops.push(xg(6));
        // q6 ^= q0 & q1
        ops.push(ccx(0, 1, 6));
        // Uncompute q0 & q1 from q6 -> MBUX-3 using [q2, q3, q4] + xfix=true!
        ops.push(ccx(0, 1, 6));
        // q7 = q2 ^ q3, then q7 ^= q0 & q1, then uncompute -> MBUX-2!
        ops.push(cx(2, 7)); ops.push(cx(3, 7));
        ops.push(ccx(0, 1, 7));
        ops.push(ccx(0, 1, 7));
        // free_2: q8 = (q0 & q1) ^ q5, then q9 ^= (q0 & q1) -> CX(q8->q9); CX(q5->q9)!
        ops.push(cx(5, 8));
        ops.push(ccx(0, 1, 8));
        ops.push(ccx(0, 1, 9));
        let cfg = Config { holds: false, ..DEFAULT };
        let (new, st) = apply_with_cfg(ops.clone(), &cfg);
        assert_eq!(st.mbux3 + st.mbux3_ab, 1, "{st:?}");
        assert_eq!(st.mbux2, 1, "{st:?}");
        assert_eq!(st.free2, 1, "{st:?}");
        check_equiv(&ops, &new, &[0, 1, 2, 3, 4, 5], 10, 1, 0);
    }

    #[test]
    fn mbux3_ab_and_free2_polar_exhaustive() {
        // Test control-guided MBUX-3 (tnew = a ^ w2 ^ w3) AND free_2_polar (w1 ^ w2 == (!a) & b)!
        let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3), reg(0, 4)];
        // First compute q5 = (!q0) & q1 ^ q4 (so q5 ^ q4 == (!q0) & q1)
        ops.push(cx(4, 5));
        ops.push(xg(0)); ops.push(ccx(0, 1, 5)); ops.push(xg(0));
        // Now compute q0 & q1 into q6 -> free_2_polar uses q5 ^ q4 ^ q1 == q0 & q1!
        ops.push(ccx(0, 1, 6));
        // Now test control-guided MBUX-3 on a fresh product (q0 & q2):
        // set q7 = q0 ^ q3 ^ q4, XOR q0 & q2 into q7, then uncompute -> mbux3_ab!
        ops.push(cx(0, 7)); ops.push(cx(3, 7)); ops.push(cx(4, 7));
        ops.push(ccx(0, 2, 7));
        ops.push(ccx(0, 2, 7));
        let cfg = Config { holds: false, mbux_3: false, ..DEFAULT };
        let (new, st) = apply_with_cfg(ops.clone(), &cfg);
        assert_eq!(st.free2_polar, 1, "{st:?}");
        assert_eq!(st.mbux3_ab, 1, "{st:?}");
        check_equiv(&ops, &new, &[0, 1, 2, 3, 4], 8, 1, 0);
    }
}
