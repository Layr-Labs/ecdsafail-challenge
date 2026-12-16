//! Semantic read-free bilinear Toffoli factoring & shared-product coalescing (`factor_pass`, `turbo_v3`).
//!
//! Operates within each uniform condition frame (`depth >= 0`, reset at `PushCondition`/`PopCondition`)
//! on unconditioned (`op.c_condition == NO_BIT`) Toffolis using polarity-complete 128-bit `and_hash`:
//!
//! 1. **Rule C-Run (`ccx_factor`) — Unbounded-distance common-control bilinear factoring:**
//!    Inside any read-free toggle run on target `t`, two Toffolis `CCX(a1, b1 -> t)` (at `i1`) and
//!    `CCX(a2, b2 -> t)` (at `i2`) with `val[a1] == val[a2]` (or `^ ONE`) where `val_at_i1[b1]` is
//!    still held on any live eligible wire `w != t, b2` at `i2` fold into a SINGLE Toffoli:
//!    delete `i1`, replace `i2` with `[polarity X/CX on t]; CX(w -> b2); CCX(a2, b2 -> t); CX(w -> b2)`.
//!    Saves -1 T at +0 Q with zero clean-wire requirement!
//!
//! 2. **Rule B-Run (`ccx_coalesce`) — Unbounded-distance shared-product target coalescing:**
//!    Two Toffolis `CCX(a1, b1 -> t1)` (at `i1`) and `CCX(a2, b2 -> t2)` (at `i2`, `t1 != t2`)
//!    with the same canonical product `prod1 == prod2` (or `^ ONE`):
//!    - Backward coalesce if `t2` is already touched (`first_touch[t2] < i1`) and read-free in `[i1, i2]`
//!      and `t2 != a1, b1`: wrap `i1` with `CX(t1 -> t2); CCX(a1, b1 -> t1); CX(t1 -> t2)` (+ `X(t2)` if neg),
//!      delete `i2`.
//!    - Forward coalesce if `t1` is read-free in `[i1, i2]` and `t1 != a2, b2`: delete `i1`, wrap `i2` with
//!      `CX(t2 -> t1); CCX(a2, b2 -> t2); CX(t2 -> t1)` (+ `X(t1)` if neg).
//!    Saves -1 T at +0 Q with zero clean-wire requirement!
//!
//! Streams directly over `Chunks` + `Pool` (~1x stream RAM).

use super::lane_a_post::counts::Lite as Counts;
use super::lane_a_post::{ChunkOut, Chunks, Drain, FxMap as HashMap, Pool};
use crate::circuit::{Op, OperationType, QubitId, NO_BIT, NO_QUBIT};
use std::time::Instant;

const ONE: u128 = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834;
const NONE: u32 = u32::MAX;
const NO_WIRE: u16 = u16::MAX;

#[inline]
fn mix(mut x: u128) -> u128 {
    x ^= x >> 64;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9_94d0_49bb_1331_11eb);
    x ^= x >> 63;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb_bf58_476d_1ce4_e5b9);
    x ^ (x >> 64)
}

#[inline]
fn canon(x: u128) -> (u128, bool) {
    let nx = x ^ ONE;
    if x <= nx {
        (x, false)
    } else {
        (nx, true)
    }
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
    let (cx, fx) = canon(x);
    let (cy, fy) = canon(y);
    let (lo, hi) = if cx <= cy { (cx, cy) } else { (cy, cx) };
    let mut res = mix(lo.wrapping_mul(0x9e37_79b9_7f4a_7c15_d1b5_4a32_d192_ed03) ^ hi.rotate_left(37));
    if res == 0 || res == ONE {
        res ^= 0x5555_aaaa_3333_cccc_0f0f_f0f0_1234_5678;
    }
    if fx {
        res ^= cy;
    }
    if fy {
        res ^= cx;
    }
    if fx && fy {
        res ^= ONE;
    }
    res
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

/// Zero-heap intrusive doubly-linked-list live wire index: `val[q] -> list of wires q`.
struct LiveMap {
    head: HashMap<u128, u16>,
    prev: Vec<u16>,
    next: Vec<u16>,
    key: Vec<u128>,
    present: Vec<bool>,
}

impl LiveMap {
    fn new(nq: usize) -> Self {
        Self {
            head: HashMap::default(),
            prev: vec![NO_WIRE; nq],
            next: vec![NO_WIRE; nq],
            key: vec![0u128; nq],
            present: vec![false; nq],
        }
    }

    #[inline]
    fn remove(&mut self, q: usize) {
        if !self.present[q] {
            return;
        }
        self.present[q] = false;
        let p = self.prev[q];
        let n = self.next[q];
        if p != NO_WIRE {
            self.next[p as usize] = n;
        } else {
            let k = self.key[q];
            if n != NO_WIRE {
                self.head.insert(k, n);
            } else {
                self.head.remove(&k);
            }
        }
        if n != NO_WIRE {
            self.prev[n as usize] = p;
        }
        self.prev[q] = NO_WIRE;
        self.next[q] = NO_WIRE;
    }

    #[inline]
    fn insert(&mut self, q: usize, k: u128) {
        if self.present[q] {
            if self.key[q] == k {
                return;
            }
            self.remove(q);
        }
        self.key[q] = k;
        self.present[q] = true;
        let old = self.head.insert(k, q as u16).unwrap_or(NO_WIRE);
        self.prev[q] = NO_WIRE;
        self.next[q] = old;
        if old != NO_WIRE {
            self.prev[old as usize] = q as u16;
        }
    }

    #[inline]
    fn find_excl2(&self, k: u128, ex1: usize, ex2: usize, eligible: &[bool]) -> Option<usize> {
        let mut cur = *self.head.get(&k)?;
        while cur != NO_WIRE {
            let w = cur as usize;
            if w != ex1 && w != ex2 && eligible[w] {
                return Some(w);
            }
            cur = self.next[w];
        }
        None
    }
}

#[derive(Clone, Copy)]
struct CtrlEntry {
    idx: u32,
    other_val: u128,
    ctrl_neg: bool,
    orig_other: u16,
}

#[derive(Clone, Copy)]
struct ProdEntry {
    idx: u32,
    a: u16,
    b: u16,
    t: u16,
    neg: bool,
}

#[derive(Clone, Copy)]
struct SandState {
    idx1: u32,
    a: u16,
    b: u16,
    ver_a: u32,
    ver_b: u32,
    par_a1: u8,
    par_b1: u8,
    cx_idx: u32,
    cx_dst: u16,
    z_idx: u32,
    par_a_mid: u8,
    par_b_mid: u8,
}

#[derive(Clone, Copy)]
enum EditAction {
    Delete,
    /// Rule C-Run at `i2`: `[X/CX fixups]; CX(w -> ot); CCX(sh, ot -> t); CX(w -> ot)`
    Factor {
        sh: u16,
        ot: u16,
        w: u16,
        neg_a: bool,
        neg_b: bool,
    },
    /// Rule B-Run wrapper around `CCX(a, b -> t)`: `CX(t -> other_t); CCX; CX(t -> other_t); [X(other_t)]`
    CoalesceWrap {
        other_t: u16,
        neg: bool,
    },
    /// Rule B-Run 4-polarity Clifford fixup replacing `i2` after backward coalesce
    PolFixup {
        a: u16,
        b: u16,
        dfa: bool,
        dfb: bool,
        neg: bool,
    },
    /// Rule S (dirty-wire sandwich): replace `CX(t -> u)` with `CX(t -> u); CCX(a, b -> u)` + optional X-flip fixups
    SandwichCcx {
        a: u16,
        b: u16,
        dca: bool,
        dcb: bool,
    },
    /// Rule S-Z (dirty-wire Z sandwich): replace `Z(t | m)` with `Z(t | m); [X] CZ(a, b | m) [X]`
    SandwichZ {
        a: u16,
        b: u16,
        dca: bool,
        dcb: bool,
    },
    /// Rule S closing CCX with optional X(a)/X(b) flips: Delete / CX(b->t) / CX(a->t) / CX(a->t)+CX(b->t)+X(t)
    SandwichClose {
        a: u16,
        b: u16,
        da: bool,
        db: bool,
    },
}

pub fn run_chunks(chunks: Chunks, pool: &Pool) -> (Chunks, String) {
    let t0 = Instant::now();
    let n = chunks.n as usize;
    if n < 2 {
        return (chunks, "FACTOR_PASS skipped".to_string());
    }

    // Prescan dimensions & inputs
    let (mut nq, mut nb) = (0usize, 0usize);
    let mut qin: Vec<bool> = Vec::new();
    let mut bin: Vec<bool> = Vec::new();
    for op in chunks.iter() {
        for q in [op.q_target, op.q_control1, op.q_control2] {
            if q != NO_QUBIT {
                let u = q.0 as usize;
                if u + 1 > nq {
                    nq = u + 1;
                    qin.resize(nq, false);
                }
            }
        }
        for b in [op.c_target, op.c_condition] {
            if b != NO_BIT {
                let u = b.0 as usize;
                if u + 1 > nb {
                    nb = u + 1;
                    bin.resize(nb, false);
                }
            }
        }
        if op.kind == OperationType::AppendToRegister {
            if op.q_target != NO_QUBIT {
                qin[op.q_target.0 as usize] = true;
            }
            if op.c_target != NO_BIT {
                bin[op.c_target.0 as usize] = true;
            }
        }
    }
    if nq == 0 {
        return (chunks, "FACTOR_PASS skipped".to_string());
    }
    // wire ids are u16 with NO_WIRE = u16::MAX, op indices u32 with NONE = u32::MAX (same class as Carbon review 5 C3)
    assert!(nq < NO_WIRE as usize && n < NONE as usize - 1, "factor_pass: ids out of range");

    let mut fresh_ctr: u128 = 1;
    let mut fresh = || {
        fresh_ctr += 1;
        let h = mix(fresh_ctr ^ 0x6a09_e667_f3bc_c908_bb67_ae85_84ca_a73b);
        if h == 0 || h == ONE {
            2
        } else {
            h
        }
    };

    let mut val = vec![0u128; nq];
    let mut ver = vec![0u32; nq];
    let mut x_par = vec![0u8; nq];
    let mut bits = vec![0u128; nb.max(1)];
    let mut eligible = vec![false; nq];
    let mut first_touch = vec![NONE; nq];
    let mut last_read = vec![NONE; nq];
    let mut holders = LiveMap::new(nq);
    let mut sand: Vec<Option<SandState>> = vec![None; nq];

    for q in 0..nq {
        if qin[q] {
            val[q] = fresh();
            eligible[q] = true;
            first_touch[q] = 0;
            holders.insert(q, val[q]);
        }
    }
    for b in 0..nb {
        if bin[b] {
            bits[b] = fresh();
        }
    }

    // Per-op edit flag: 0 = untouched, 1 = edited
    let mut touched_edit = vec![0u8; n];
    let mut edits: Vec<(u32, EditAction)> = Vec::new();

    // Per-target read-free run map: canon(ctrl_val) -> latest uncond CCX entry in run
    let mut run_ctrl: Vec<HashMap<u128, CtrlEntry>> = (0..nq).map(|_| HashMap::default()).collect();
    // Shared-product map within current condition frame: canon(prod) -> latest uncond CCX
    let mut by_prod: HashMap<u128, ProdEntry> = HashMap::default();

    struct FrameSnap {
        c_hash: u128,
        saved_q: Vec<(u16, u128)>,
        saved_b: Vec<(u32, u128)>,
    }
    let mut frames: Vec<FrameSnap> = Vec::new();
    let mut frame_ids: Vec<u32> = Vec::new();
    let mut q_stamp: Vec<Vec<u32>> = Vec::new();
    let mut b_stamp: Vec<Vec<u32>> = Vec::new();
    let mut next_frame_id = 0u32;
    let mut cond_barrier: u32 = 0;

    let (mut n_factor, mut n_coal_bwd, mut n_coal_fwd, mut n_sand, mut n_sand_pair, mut n_sand_z) =
        (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);

    let clear_frame = |rc: &mut [HashMap<u128, CtrlEntry>],
                       bp: &mut HashMap<u128, ProdEntry>,
                       sd: &mut [Option<SandState>]| {
        for m in rc.iter_mut() {
            if !m.is_empty() {
                m.clear();
            }
        }
        if !bp.is_empty() {
            bp.clear();
        }
        sd.fill(None);
    };

    macro_rules! touch_q {
        ($q:expr) => {{
            let qq = $q;
            for d in 0..frames.len() {
                let fid = frame_ids[d];
                if q_stamp[d][qq] != fid {
                    q_stamp[d][qq] = fid;
                    frames[d].saved_q.push((qq as u16, val[qq]));
                }
            }
        }};
    }
    macro_rules! touch_b {
        ($b:expr) => {{
            let bb = $b;
            for d in 0..frames.len() {
                let fid = frame_ids[d];
                if b_stamp[d][bb] != fid {
                    b_stamp[d][bb] = fid;
                    frames[d].saved_b.push((bb as u32, bits[bb]));
                }
            }
        }};
    }
    macro_rules! set_val {
        ($q:expr, $nv:expr) => {{
            let q = $q;
            let nv = $nv;
            if val[q] != nv {
                touch_q!(q);
                holders.remove(q);
                val[q] = nv;
                ver[q] = ver[q].wrapping_add(1);
                if eligible[q] && nv != 0 && nv != ONE {
                    holders.insert(q, nv);
                }
            }
        }};
    }

    for (idx, op) in chunks.iter().enumerate() {
        let i = idx as u32;
        use OperationType::*;
        match op.kind {
            PushCondition => {
                let c = op.c_condition.0 as usize;
                let c_hash = bits[c];
                let d = frames.len();
                if d >= q_stamp.len() {
                    q_stamp.push(vec![0u32; nq]);
                    b_stamp.push(vec![0u32; nb.max(1)]);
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
                cond_barrier = i + 1;
                clear_frame(&mut run_ctrl, &mut by_prod, &mut sand);
                continue;
            }
            PopCondition => {
                let _fid = frame_ids.pop().unwrap();
                let fr = frames.pop().unwrap();
                for (qu, old_v) in fr.saved_q {
                    let q = qu as usize;
                    let cur_v = val[q];
                    let nv = if fr.c_hash == 0 {
                        old_v
                    } else if fr.c_hash == ONE || cur_v == old_v {
                        cur_v
                    } else {
                        old_v ^ and_hash(fr.c_hash, old_v ^ cur_v)
                    };
                    if val[q] != nv {
                        holders.remove(q);
                        val[q] = nv;
                        ver[q] = ver[q].wrapping_add(1);
                        if eligible[q] && nv != 0 && nv != ONE {
                            holders.insert(q, nv);
                        }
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
                cond_barrier = i + 1;
                clear_frame(&mut run_ctrl, &mut by_prod, &mut sand);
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

        match op.kind {
            BitInvert => {
                let b = op.c_target.0 as usize;
                touch_b!(b);
                bits[b] ^= k;
                continue;
            }
            BitStore0 => {
                let b = op.c_target.0 as usize;
                touch_b!(b);
                bits[b] = if k == ONE { 0 } else { and_hash(k ^ ONE, bits[b]) };
                continue;
            }
            BitStore1 => {
                let b = op.c_target.0 as usize;
                touch_b!(b);
                bits[b] = if k == ONE { ONE } else { and_hash(k ^ ONE, bits[b]) ^ k };
                continue;
            }
            _ => {}
        }

        // Mark touched qubits eligible & record first_touch
        for q in [op.q_target, op.q_control1, op.q_control2] {
            if q != NO_QUBIT {
                let u = q.0 as usize;
                if !eligible[u] {
                    eligible[u] = true;
                    if val[u] != 0 && val[u] != ONE {
                        holders.insert(u, val[u]);
                    }
                }
                if first_touch[u] == NONE {
                    first_touch[u] = i;
                }
            }
        }

        if op.kind == CCX && !has_cc {
            let a = op.q_control1.0 as usize;
            let b = op.q_control2.0 as usize;
            let t = op.q_target.0 as usize;
            let va = val[a];
            let vb = val[b];
            let prod = and_hash(va, vb);

            // Reading controls a, b ends any read-free run & sandwich on a or b
            last_read[a] = i;
            last_read[b] = i;
            sand[a] = None;
            sand[b] = None;
            if !run_ctrl[a].is_empty() {
                run_ctrl[a].clear();
            }
            if !run_ctrl[b].is_empty() {
                run_ctrl[b].clear();
            }

            let mut handled = false;

            // 0. Rule S: Dirty-wire sandwiched copy / Z / X-flipped polarity-pair cancellation
            let (lo_ab, hi_ab) = if a < b { (a as u16, b as u16) } else { (b as u16, a as u16) };
            if let Some(st) = sand[t] {
                if st.idx1 >= cond_barrier
                    && st.a == lo_ab
                    && st.b == hi_ab
                    && ver[st.a as usize] == st.ver_a
                    && ver[st.b as usize] == st.ver_b
                    && touched_edit[st.idx1 as usize] == 0
                {
                    let da = (st.par_a1 ^ x_par[st.a as usize]) != 0;
                    let db = (st.par_b1 ^ x_par[st.b as usize]) != 0;
                    let dca = (st.par_a1 ^ st.par_a_mid) != 0;
                    let dcb = (st.par_b1 ^ st.par_b_mid) != 0;
                    if st.cx_idx != NONE && st.z_idx == NONE && touched_edit[st.cx_idx as usize] == 0 {
                        touched_edit[st.idx1 as usize] = 1;
                        touched_edit[st.cx_idx as usize] = 1;
                        touched_edit[i as usize] = 1;
                        edits.push((st.idx1, EditAction::Delete));
                        edits.push((
                            st.cx_idx,
                            EditAction::SandwichCcx { a: st.a, b: st.b, dca, dcb },
                        ));
                        edits.push((
                            i,
                            EditAction::SandwichClose { a: st.a, b: st.b, da, db },
                        ));
                        sand[t] = None;
                        sand[st.cx_dst as usize] = None;
                        last_read[t] = i;
                        last_read[st.cx_dst as usize] = i;
                        if !run_ctrl[t].is_empty() {
                            run_ctrl[t].clear();
                        }
                        if !run_ctrl[st.cx_dst as usize].is_empty() {
                            run_ctrl[st.cx_dst as usize].clear();
                        }
                        n_sand += 1;
                        handled = true;
                    } else if st.z_idx != NONE && st.cx_idx == NONE && touched_edit[st.z_idx as usize] == 0 {
                        touched_edit[st.idx1 as usize] = 1;
                        touched_edit[st.z_idx as usize] = 1;
                        touched_edit[i as usize] = 1;
                        edits.push((st.idx1, EditAction::Delete));
                        edits.push((
                            st.z_idx,
                            EditAction::SandwichZ { a: st.a, b: st.b, dca, dcb },
                        ));
                        edits.push((
                            i,
                            EditAction::SandwichClose { a: st.a, b: st.b, da, db },
                        ));
                        sand[t] = None;
                        last_read[t] = i;
                        if !run_ctrl[t].is_empty() {
                            run_ctrl[t].clear();
                        }
                        n_sand_z += 1;
                        handled = true;
                    } else if st.cx_idx == NONE && st.z_idx == NONE {
                        // Direct or X-flipped unbounded pair cancellation on read-free t (-2 T, +0 Q!)
                        touched_edit[st.idx1 as usize] = 1;
                        touched_edit[i as usize] = 1;
                        edits.push((st.idx1, EditAction::Delete));
                        edits.push((
                            i,
                            EditAction::SandwichClose { a: st.a, b: st.b, da, db },
                        ));
                        sand[t] = None;
                        last_read[t] = i;
                        if !run_ctrl[t].is_empty() {
                            run_ctrl[t].clear();
                        }
                        n_sand_pair += 1;
                        handled = true;
                    }
                }
            }

            // 1. Rule C-Run: common-control bilinear factoring within read-free run on t
            if !handled && prod != 0 && prod != ONE && va != 0 && va != ONE && vb != 0 && vb != ONE {
                for (sh, ot, vsh, _vot) in [(a, b, va, vb), (b, a, vb, va)] {
                    let (csh, sh_neg) = canon(vsh);
                    if let Some(&e) = run_ctrl[t].get(&csh) {
                        if e.idx >= cond_barrier && touched_edit[e.idx as usize] == 0 {
                            // Find a live eligible wire w holding e.other_val (or ^ ONE), w != t && w != ot
                            let mut found_w: Option<(usize, bool)> = None;
                            let orig = e.orig_other as usize;
                            if orig < nq && orig != t && orig != ot && eligible[orig] {
                                if val[orig] == e.other_val {
                                    found_w = Some((orig, false));
                                } else if val[orig] == (e.other_val ^ ONE) {
                                    found_w = Some((orig, true));
                                }
                            }
                            if found_w.is_none() {
                                if let Some(w) = holders.find_excl2(e.other_val, t, ot, &eligible) {
                                    found_w = Some((w, false));
                                } else if let Some(w) =
                                    holders.find_excl2(e.other_val ^ ONE, t, ot, &eligible)
                                {
                                    found_w = Some((w, true));
                                }
                            }
                            if let Some((w, neg_b)) = found_w {
                                let neg_a = sh_neg != e.ctrl_neg;
                                touched_edit[e.idx as usize] = 1;
                                touched_edit[i as usize] = 1;
                                edits.push((e.idx, EditAction::Delete));
                                edits.push((
                                    i,
                                    EditAction::Factor {
                                        sh: sh as u16,
                                        ot: ot as u16,
                                        w: w as u16,
                                        neg_a,
                                        neg_b,
                                    },
                                ));
                                run_ctrl[t].remove(&csh);
                                // Inserting CX(w -> ot) reads w and touches ot; block backward coalesce across i
                                last_read[w] = i;
                                sand[w] = None;
                                sand[ot] = None;
                                sand[t] = None;
                                if !run_ctrl[w].is_empty() {
                                    run_ctrl[w].clear();
                                }
                                last_read[ot] = i;
                                n_factor += 1;
                                handled = true;
                                break;
                            }
                        }
                    }
                }
            }

            // 2. Rule B-Run: 4-polarity unbounded-distance shared-product target coalescing
            if !handled && prod != 0 && prod != ONE {
                let pol_variants: [(u128, bool, bool); 4] = [
                    (prod, false, false),
                    (and_hash(va ^ ONE, vb), true, false),
                    (and_hash(va, vb ^ ONE), false, true),
                    (and_hash(va ^ ONE, vb ^ ONE), true, true),
                ];
                for &(pv, dfa, dfb) in &pol_variants {
                    if pv == 0 || pv == ONE {
                        continue;
                    }
                    let (ck, pneg) = canon(pv);
                    if let Some(&e) = by_prod.get(&ck) {
                        let t1 = e.t as usize;
                        if e.idx >= cond_barrier && touched_edit[e.idx as usize] == 0 && t1 != t {
                            let neg = pneg != e.neg;
                            let a1 = e.a as usize;
                            let b1 = e.b as usize;
                            // Backward coalesce: wrap e.idx with CX(t1 -> t), replace i with PolFixup (or Delete)
                            let can_bwd = first_touch[t] < e.idx
                                && (last_read[t] == NONE || last_read[t] < e.idx)
                                && t != a1
                                && t != b1;
                            // Forward coalesce (exact polarity only): delete e.idx, wrap i with CX(t -> t1)
                            let can_fwd = !dfa
                                && !dfb
                                && (last_read[t1] == NONE || last_read[t1] < e.idx)
                                && t1 != a
                                && t1 != b;
                            if can_bwd {
                                touched_edit[e.idx as usize] = 1;
                                touched_edit[i as usize] = 1;
                                if !dfa && !dfb {
                                    edits.push((
                                        e.idx,
                                        EditAction::CoalesceWrap {
                                            other_t: t as u16,
                                            neg,
                                        },
                                    ));
                                    edits.push((i, EditAction::Delete));
                                } else {
                                    edits.push((
                                        e.idx,
                                        EditAction::CoalesceWrap {
                                            other_t: t as u16,
                                            neg: false,
                                        },
                                    ));
                                    edits.push((
                                        i,
                                        EditAction::PolFixup {
                                            a: a as u16,
                                            b: b as u16,
                                            dfa,
                                            dfb,
                                            neg,
                                        },
                                    ));
                                }
                                by_prod.remove(&ck);
                                last_read[t] = i;
                                last_read[t1] = i;
                                sand[t] = None;
                                sand[t1] = None;
                                if !run_ctrl[t].is_empty() {
                                    run_ctrl[t].clear();
                                }
                                if !run_ctrl[t1].is_empty() {
                                    run_ctrl[t1].clear();
                                }
                                n_coal_bwd += 1;
                                handled = true;
                                break;
                            } else if can_fwd {
                                touched_edit[e.idx as usize] = 1;
                                touched_edit[i as usize] = 1;
                                edits.push((e.idx, EditAction::Delete));
                                edits.push((
                                    i,
                                    EditAction::CoalesceWrap {
                                        other_t: t1 as u16,
                                        neg,
                                    },
                                ));
                                by_prod.remove(&ck);
                                last_read[t] = i;
                                last_read[t1] = i;
                                sand[t] = None;
                                sand[t1] = None;
                                if !run_ctrl[t].is_empty() {
                                    run_ctrl[t].clear();
                                }
                                if !run_ctrl[t1].is_empty() {
                                    run_ctrl[t1].clear();
                                }
                                n_coal_fwd += 1;
                                handled = true;
                                break;
                            }
                        }
                    }
                }
            }

            // Record untouched CCX into run_ctrl[t] and by_prod
            if !handled && prod != 0 && prod != ONE {
                if va != 0 && va != ONE && vb != 0 && vb != ONE {
                    let (ca, fa) = canon(va);
                    let (cb, fb) = canon(vb);
                    run_ctrl[t].insert(
                        ca,
                        CtrlEntry {
                            idx: i,
                            other_val: vb,
                            ctrl_neg: fa,
                            orig_other: b as u16,
                        },
                    );
                    run_ctrl[t].insert(
                        cb,
                        CtrlEntry {
                            idx: i,
                            other_val: va,
                            ctrl_neg: fb,
                            orig_other: a as u16,
                        },
                    );
                }
                let (ck, pneg) = canon(prod);
                by_prod.insert(
                    ck,
                    ProdEntry {
                        idx: i,
                        a: a as u16,
                        b: b as u16,
                        t: t as u16,
                        neg: pneg,
                    },
                );
                // Start a new dirty-wire sandwich tracker on t (unless an active 1-CX / 1-Z sandwich is waiting!)
                if sand[t].map_or(true, |st| st.cx_idx == NONE && st.z_idx == NONE) {
                    sand[t] = Some(SandState {
                        idx1: i,
                        a: lo_ab,
                        b: hi_ab,
                        ver_a: ver[lo_ab as usize],
                        ver_b: ver[hi_ab as usize],
                        par_a1: x_par[lo_ab as usize],
                        par_b1: x_par[hi_ab as usize],
                        cx_idx: NONE,
                        cx_dst: NO_WIRE,
                        z_idx: NONE,
                        par_a_mid: 0,
                        par_b_mid: 0,
                    });
                }
            }

            // Advance symbolic value of t
            let nv = val[t] ^ and_hash(k, prod);
            set_val!(t, nv);
            continue;
        }

        // All other ops: update last_read, run_ctrl, sand, and symbolic state
        match op.kind {
            X => {
                let t = op.q_target.0 as usize;
                let nv = val[t] ^ k;
                if has_cc {
                    last_read[t] = i;
                    sand[t] = None;
                    run_ctrl[t].clear();
                    set_val!(t, nv);
                } else {
                    // Unconditioned X(t) within the current frame preserves ver[t] and flips x_par[t]
                    x_par[t] ^= 1;
                    if val[t] != nv {
                        touch_q!(t);
                        holders.remove(t);
                        val[t] = nv;
                        if eligible[t] && nv != 0 && nv != ONE {
                            holders.insert(t, nv);
                        }
                    }
                }
            }
            CX => {
                let c = op.q_control1.0 as usize;
                let t = op.q_target.0 as usize;
                last_read[c] = i;
                if !run_ctrl[c].is_empty() {
                    run_ctrl[c].clear();
                }
                if !has_cc {
                    if let Some(ref mut st) = sand[c] {
                        if st.cx_idx == NONE
                            && st.z_idx == NONE
                            && t as u16 != st.a
                            && t as u16 != st.b
                        {
                            st.cx_idx = i;
                            st.cx_dst = t as u16;
                            st.par_a_mid = x_par[st.a as usize];
                            st.par_b_mid = x_par[st.b as usize];
                        } else {
                            sand[c] = None;
                        }
                    }
                } else {
                    sand[c] = None;
                    sand[t] = None;
                    last_read[t] = i;
                    if !run_ctrl[t].is_empty() {
                        run_ctrl[t].clear();
                    }
                }
                let nv = val[t] ^ and_hash(k, val[c]);
                set_val!(t, nv);
            }
            CCX => {
                // Conditioned CCX
                let a = op.q_control1.0 as usize;
                let b = op.q_control2.0 as usize;
                let t = op.q_target.0 as usize;
                for q in [a, b, t] {
                    last_read[q] = i;
                    sand[q] = None;
                    if !run_ctrl[q].is_empty() {
                        run_ctrl[q].clear();
                    }
                }
                let nv = val[t] ^ and_hash(k, and_hash(val[a], val[b]));
                set_val!(t, nv);
            }
            Z => {
                let t = op.q_target.0 as usize;
                last_read[t] = i;
                if let Some(ref mut st) = sand[t] {
                    if st.cx_idx == NONE && st.z_idx == NONE {
                        st.z_idx = i;
                        st.par_a_mid = x_par[st.a as usize];
                        st.par_b_mid = x_par[st.b as usize];
                    } else {
                        sand[t] = None;
                    }
                }
                if !run_ctrl[t].is_empty() {
                    run_ctrl[t].clear();
                }
            }
            CZ => {
                let c = op.q_control1.0 as usize;
                let t = op.q_target.0 as usize;
                last_read[c] = i;
                last_read[t] = i;
                sand[c] = None;
                sand[t] = None;
                if !run_ctrl[c].is_empty() {
                    run_ctrl[c].clear();
                }
                if !run_ctrl[t].is_empty() {
                    run_ctrl[t].clear();
                }
            }
            CCZ => {
                let a = op.q_control1.0 as usize;
                let b = op.q_control2.0 as usize;
                let t = op.q_target.0 as usize;
                for q in [a, b, t] {
                    last_read[q] = i;
                    sand[q] = None;
                    if !run_ctrl[q].is_empty() {
                        run_ctrl[q].clear();
                    }
                }
            }
            Swap => {
                let a = op.q_control1.0 as usize;
                let b = op.q_target.0 as usize;
                last_read[a] = i;
                last_read[b] = i;
                sand[a] = None;
                sand[b] = None;
                if !run_ctrl[a].is_empty() {
                    run_ctrl[a].clear();
                }
                if !run_ctrl[b].is_empty() {
                    run_ctrl[b].clear();
                }
                let m = and_hash(k, val[a] ^ val[b]);
                let na = val[a] ^ m;
                let nb_v = val[b] ^ m;
                set_val!(a, na);
                set_val!(b, nb_v);
            }
            Hmr => {
                let t = op.q_target.0 as usize;
                let bit = op.c_target.0 as usize;
                last_read[t] = i;
                sand[t] = None;
                if !run_ctrl[t].is_empty() {
                    run_ctrl[t].clear();
                }
                touch_b!(bit);
                let bh = fresh();
                bits[bit] = if k == ONE {
                    bh
                } else {
                    bits[bit] ^ and_hash(k, bits[bit] ^ bh)
                };
                let nv = if k == ONE { 0 } else { and_hash(k ^ ONE, val[t]) };
                set_val!(t, nv);
            }
            R => {
                let t = op.q_target.0 as usize;
                last_read[t] = i;
                sand[t] = None;
                if !run_ctrl[t].is_empty() {
                    run_ctrl[t].clear();
                }
                touch_q!(t);
                holders.remove(t);
                eligible[t] = false;
                val[t] = if k == ONE { 0 } else { and_hash(k ^ ONE, val[t]) };
                ver[t] = ver[t].wrapping_add(1);
            }
            _ => {}
        }
    }

    drop(touched_edit);
    drop(run_ctrl);
    drop(by_prod);
    drop(holders);

    if edits.is_empty() {
        return (
            chunks,
            format!(
                "FACTOR_PASS factor=0 coal_bwd=0 coal_fwd=0 wall_s={:.1}",
                t0.elapsed().as_secs_f64()
            ),
        );
    }

    edits.sort_unstable_by_key(|&(idx, _)| idx);

    let (mut cin, mut cout) = (Counts::default(), Counts::default());
    let mut out = ChunkOut::new(pool.clone());
    let mut ei = 0usize;

    for (idx, op) in Drain::new(chunks, pool.clone()).enumerate() {
        let i = idx as u32;
        cin.add(&op);
        if ei < edits.len() && edits[ei].0 == i {
            let act = edits[ei].1;
            ei += 1;
            let mut emit = |o: Op| {
                cout.add(&o);
                out.push(o);
            };
            match act {
                EditAction::Delete => {}
                EditAction::Factor { sh, ot, w, neg_a, neg_b } => {
                    let t = op.q_target.0 as usize;
                    let (sh, ot, w) = (sh as usize, ot as usize, w as usize);
                    // ((sh ^ neg_a) & (w ^ neg_b)) ^ (sh & ot)
                    // = (neg_a & neg_b) ^ (neg_b * sh) ^ (neg_a * w) ^ (sh & (w ^ ot))
                    if neg_a && neg_b {
                        emit(mk_op(OperationType::X, t, usize::MAX, usize::MAX));
                    }
                    if neg_b {
                        emit(mk_op(OperationType::CX, t, sh, usize::MAX));
                    }
                    if neg_a {
                        emit(mk_op(OperationType::CX, t, w, usize::MAX));
                    }
                    emit(mk_op(OperationType::CX, ot, w, usize::MAX));
                    emit(mk_op(OperationType::CCX, t, sh, ot));
                    emit(mk_op(OperationType::CX, ot, w, usize::MAX));
                }
                EditAction::CoalesceWrap { other_t, neg } => {
                    let t = op.q_target.0 as usize;
                    let ot = other_t as usize;
                    emit(mk_op(OperationType::CX, ot, t, usize::MAX));
                    emit(op);
                    emit(mk_op(OperationType::CX, ot, t, usize::MAX));
                    if neg {
                        emit(mk_op(OperationType::X, ot, usize::MAX, usize::MAX));
                    }
                }
                EditAction::PolFixup { a, b, dfa, dfb, neg } => {
                    let t = op.q_target.0 as usize;
                    if dfa {
                        emit(mk_op(OperationType::CX, t, b as usize, usize::MAX));
                    }
                    if dfb {
                        emit(mk_op(OperationType::CX, t, a as usize, usize::MAX));
                    }
                    if (dfa && dfb) ^ neg {
                        emit(mk_op(OperationType::X, t, usize::MAX, usize::MAX));
                    }
                }
                EditAction::SandwichCcx { a, b, dca, dcb } => {
                    let u = op.q_target.0 as usize;
                    emit(op);
                    emit(mk_op(OperationType::CCX, u, a as usize, b as usize));
                    if dca {
                        emit(mk_op(OperationType::CX, u, b as usize, usize::MAX));
                    }
                    if dcb {
                        emit(mk_op(OperationType::CX, u, a as usize, usize::MAX));
                    }
                    if dca && dcb {
                        emit(mk_op(OperationType::X, u, usize::MAX, usize::MAX));
                    }
                }
                EditAction::SandwichZ { a, b, dca, dcb } => {
                    let cc = op.c_condition;
                    emit(op);
                    if dca {
                        emit(mk_op(OperationType::X, a as usize, usize::MAX, usize::MAX));
                    }
                    if dcb {
                        emit(mk_op(OperationType::X, b as usize, usize::MAX, usize::MAX));
                    }
                    let mut cz = mk_op(OperationType::CZ, b as usize, a as usize, usize::MAX);
                    cz.c_condition = cc;
                    emit(cz);
                    if dcb {
                        emit(mk_op(OperationType::X, b as usize, usize::MAX, usize::MAX));
                    }
                    if dca {
                        emit(mk_op(OperationType::X, a as usize, usize::MAX, usize::MAX));
                    }
                }
                EditAction::SandwichClose { a, b, da, db } => {
                    let t = op.q_target.0 as usize;
                    if da {
                        emit(mk_op(OperationType::CX, t, b as usize, usize::MAX));
                    }
                    if db {
                        emit(mk_op(OperationType::CX, t, a as usize, usize::MAX));
                    }
                    if da && db {
                        emit(mk_op(OperationType::X, t, usize::MAX, usize::MAX));
                    }
                }
            }
        } else {
            cout.add(&op);
            out.push(op);
        }
    }
    assert_eq!(ei, edits.len());

    let line = format!(
        "FACTOR_PASS before=({}, {}, {:.1}) after=({}, {}, {:.1}) factor={} coal_bwd={} coal_fwd={} sand={} pair={} sand_z={} wall_s={:.1}",
        cin.ops,
        cin.native,
        cin.expected(),
        cout.ops,
        cout.native,
        cout.expected(),
        n_factor,
        n_coal_bwd,
        n_coal_fwd,
        n_sand,
        n_sand_pair,
        n_sand_z,
        t0.elapsed().as_secs_f64()
    );
    (out.finish(), line)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    fn sim_64(ops: &[Op], nq: usize, nb: usize) -> (Vec<u64>, u64) {
        let mut h = sha3::Shake256::default();
        h.update(b"factor-pass-unit");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(nq, nb.max(8), &mut xof);
        for k in 0..64usize {
            for q in 0..4 {
                if (k >> q) & 1 != 0 {
                    sim.qubits[q] |= 1u64 << k;
                }
            }
            for b in 0..2 {
                if (k >> (4 + b)) & 1 != 0 {
                    sim.bits[b] |= 1u64 << k;
                }
            }
        }
        sim.apply_iter(ops.iter());
        (sim.qubits.clone(), sim.phase)
    }

    #[test]
    fn factor_pass_exact_randomized_6q() {
        let nq = 8usize;
        let mut seed = 0xfeed_face_1234_9999u64;
        let mut rng = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed
        };
        let mut total_saved = 0i64;
        for trial in 0..100 {
            let mut ops = Vec::new();
            let mut reg = Op::empty();
            reg.kind = OperationType::Register;
            reg.r_target = crate::circuit::RegisterId(0);
            ops.push(reg);
            for q in 0..4u64 {
                let mut app = Op::empty();
                app.kind = OperationType::AppendToRegister;
                app.r_target = crate::circuit::RegisterId(0);
                app.q_target = QubitId(q);
                ops.push(app);
            }
            let mut creg = Op::empty();
            creg.kind = OperationType::Register;
            creg.r_target = crate::circuit::RegisterId(1);
            ops.push(creg);
            for b in 0..2u64 {
                let mut app = Op::empty();
                app.kind = OperationType::AppendToRegister;
                app.r_target = crate::circuit::RegisterId(1);
                app.c_target = crate::circuit::BitId(b);
                ops.push(app);
            }
            // Touch all ancillas upfront so backward coalesce can fire freely
            for q in 4..8 {
                ops.push(mk_op(OperationType::X, q, usize::MAX, usize::MAX));
                ops.push(mk_op(OperationType::X, q, usize::MAX, usize::MAX));
            }
            let mut in_frame = false;
            for step in 0..45 {
                if !in_frame && (rng() % 9) == 0 && step < 35 {
                    let mut p = Op::empty();
                    p.kind = OperationType::PushCondition;
                    p.c_condition = crate::circuit::BitId(rng() % 2);
                    ops.push(p);
                    in_frame = true;
                } else if in_frame && ((rng() % 4) == 0 || step == 44) {
                    let mut p = Op::empty();
                    p.kind = OperationType::PopCondition;
                    ops.push(p);
                    in_frame = false;
                }
                let kind = rng() % 6;
                let a = (rng() as usize) % 4;
                let mut b = (rng() as usize) % 4;
                while b == a {
                    b = (rng() as usize) % 4;
                }
                let t = 4 + ((rng() as usize) % 4);
                match kind {
                    0 | 1 | 2 => {
                        ops.push(mk_op(OperationType::CCX, t, a, b));
                    }
                    3 => {
                        ops.push(mk_op(OperationType::X, (rng() as usize) % 8, usize::MAX, usize::MAX));
                    }
                    4 => {
                        let c = (rng() as usize) % 8;
                        let mut tt = (rng() as usize) % 8;
                        if tt == c {
                            tt = (c + 1) % 8;
                        }
                        ops.push(mk_op(OperationType::CX, tt, c, usize::MAX));
                    }
                    _ => {
                        let mut z = mk_op(OperationType::CZ, t, a, usize::MAX);
                        if (rng() & 1) != 0 {
                            z.c_condition = crate::circuit::BitId(rng() % 2);
                        }
                        ops.push(z);
                    }
                }
            }
            if in_frame {
                let mut p = Op::empty();
                p.kind = OperationType::PopCondition;
                ops.push(p);
            }
            let ref_state = sim_64(&ops, nq, 8);
            let before_t = ops.iter().filter(|o| o.kind == OperationType::CCX).count() as i64;
            let pool: Pool = Default::default();
            let (out_c, _) = run_chunks(Chunks::from_vec(ops), &pool);
            let opt = out_c.into_vec(0);
            let after_t = opt.iter().filter(|o| o.kind == OperationType::CCX).count() as i64;
            total_saved += before_t - after_t;
            let opt_state = sim_64(&opt, nq, 8);
            assert_eq!(opt_state, ref_state, "factor_pass mismatch trial {trial}");
        }
        assert!(total_saved > 0, "expected factor_pass to save Toffolis");
        eprintln!("factor_pass_exact_randomized_6q: 100/100 exact, total_saved_T={total_saved}");
    }
}
