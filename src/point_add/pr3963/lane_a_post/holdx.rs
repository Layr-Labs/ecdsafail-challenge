//! Lane A hold analysis with an XOR-of-atoms value model (round 105, our own code). A wire's value is a symbolic XOR
//! of atoms, kept as a 128-bit XOR-homomorphic hash: atoms are opaque values (inputs, measurement outcomes, writes the
//! model does not follow) or AND(u, v) of two values, whose hash is a keyed mix of the operands' hashes. X, CX, CCX
//! and Swap at depth 0 without a condition are followed exactly (t ^= ONE, t ^= c, t ^= AND(a, b), exchange), so a
//! register toggled and toggled back returns to the same hash, and a product of restored values gets the same key.
//! Equal hashes are taken as equal expressions (probability of a false match about n^2 / 2^128); the panels check the
//! result. Classical bits get values too (measurement outcomes are opaque atoms), and a write under condition value k
//! is followed symbolically: X: t ^= k; CX: t ^= AND(k, c); CCX: t ^= AND(k, AND(a, b)); Swap: both ^= AND(k, a ^ b);
//! reset: t = AND(k ^ 1, t). With xcond off conditional writes give fresh atoms instead.
//! Truth-model zeros (tz): the tree's truth-table model is stepped on the same ops and a written wire it proves zero is
//! taken as zero (more idle wires). With tz_thread the model runs on a second thread and hands over one flag byte per
//! op; the flags are the same function of the op sequence either way.
//! Merge lane: lane A's rtool holdx.rs with the I/O abstracted (scan closure, op count), knobs from `HoldCfg`, the
//! truth model's per-op zero flags factored out (`tz_flags`). Logic unchanged.
use super::hold::{touched, Analysis, Cand};
use super::HoldCfg;
use crate::circuit::{BitId, Op, OperationType, QubitId, NO_BIT};
use super::FxMap as HashMap;

const NONE: u32 = u32::MAX;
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
    let (a, b) = if x < y { (x, y) } else { (y, x) };
    let h = mix(mix(a ^ 0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f).wrapping_add(b.rotate_left(17)) ^ 0x2545_f491_4f6c_dd1d);
    if h == 0 || h == ONE {
        1
    } else {
        h
    }
}

/// Membership filter over the keys of `ent` (speed only): a clear bit proves a key absent, so the map lookup it would
/// skip could only have failed; a set bit falls through to the map. Rebuilt after every `retain`.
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

struct Entry {
    holders: Vec<u16>,
    src: u32,
    src_pos: u32,
    src_wire: u16,
    last: u32,
}

/// Synthetic analysis ops with the same analyze_ops result as the whole stream (registers, qubit and bit counts), for
/// the truth model's constructor (lane A's rtool `prescan`).
/// src_wire of a Vorchöchli source: the product is written by the CCX at the source position itself
pub const MAT_WIRE: u16 = u16::MAX;

pub fn prescan<I: Iterator<Item = Op>, F: Fn() -> I>(scan: &F) -> Vec<Op> {
    let mut r = scan();
    let (mut nq, mut nb) = (0u64, 0u64);
    let mut pre: Vec<Op> = Vec::new();
    while let Some(op) = r.next() {
        for q in [op.q_control2.0, op.q_control1.0, op.q_target.0] {
            if q != u64::MAX {
                nq = nq.max(q + 1);
            }
        }
        for b in [op.c_target.0, op.c_condition.0] {
            if b != u64::MAX {
                nb = nb.max(b + 1);
            }
        }
        if op.kind == OperationType::Register || op.kind == OperationType::AppendToRegister {
            pre.push(op);
        }
    }
    // pin the widths with one op on the last qubit and the last bit (none for an empty namespace)
    if nq > 0 {
        let mut x = Op::empty();
        x.kind = OperationType::X;
        x.q_target = QubitId(nq - 1);
        pre.push(x);
    }
    if nb > 0 {
        let mut bi = Op::empty();
        bi.kind = OperationType::BitInvert;
        bi.c_target = BitId(nb - 1);
        pre.push(bi);
    }
    let (pq, pb, _, _) = crate::circuit::analyze_ops(pre.iter());
    assert_eq!((pq, pb), (nq, nb));
    pre
}

type TModel = super::super::truth_simplify::TModel;

/// The truth model as the hold pass uses it: stepped on every op, asked whether a wire is zero.
pub trait ZeroModel {
    fn step_op(&mut self, op: &Op);
    fn zero(&self, q: usize) -> bool;
}
impl ZeroModel for TModel {
    #[inline]
    fn step_op(&mut self, op: &Op) {
        self.step(op)
    }
    #[inline]
    fn zero(&self, q: usize) -> bool {
        self.is_zero(q)
    }
}
impl ZeroModel for super::tzmodel::FastModel {
    #[inline]
    fn step_op(&mut self, op: &Op) {
        self.step(op)
    }
    #[inline]
    fn zero(&self, q: usize) -> bool {
        self.is_zero(q)
    }
}
/// The model the chain uses: the inline-storage port when `fast`, else the tree's own.
pub fn new_model(pre: &[Op], fast: bool) -> Box<dyn ZeroModel> {
    if fast {
        Box::new(super::tzmodel::FastModel::new(pre))
    } else {
        Box::new(TModel::new(pre))
    }
}

/// Zero flags after stepping the truth model on `op`: bit k = written wire k (the order of holdx's `wr`) is zero.
#[inline]
pub fn tz_flags<M: ZeroModel + ?Sized>(m: &M, op: &Op) -> u8 {
    use OperationType::*;
    match op.kind {
        X | CX | CCX | Hmr | R => m.zero(op.q_target.0 as usize) as u8,
        Swap => m.zero(op.q_control1.0 as usize) as u8 | (m.zero(op.q_target.0 as usize) as u8) << 1,
        _ => 0,
    }
}

enum Tz {
    Off,
    Inline(Box<dyn ZeroModel>),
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

pub fn analyze_xor<I, F>(scan: &F, n: u64, cfg: &HoldCfg) -> Analysis
where
    I: Iterator<Item = Op>,
    F: Fn() -> I + Sync,
{
    if !cfg.tz {
        return analyze_inner(scan, n, cfg, Tz::Off);
    }
    let pre = prescan(scan);
    if !cfg.tz_thread {
        return analyze_inner(scan, n, cfg, Tz::Inline(new_model(&pre, cfg.tz_fast)));
    }
    std::thread::scope(|s| {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(64);
        let pre = &pre;
        let fast = cfg.tz_fast;
        let h = s.spawn(move || {
            let t0 = std::time::Instant::now();
            let mut m = new_model(pre, fast);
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
        a.log += &format!(" tz_thread_s {:.1}", tz_s);
        a
    })
}

fn analyze_inner<I: Iterator<Item = Op>, F: Fn() -> I>(scan: &F, n: u64, cfg: &HoldCfg, mut tm: Tz) -> Analysis {
    let t_start = std::time::Instant::now();
    let horizon = cfg.horizon;
    let hold_cond = cfg.hold_cond;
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
    let xcond = cfg.xcond;
    let tz_on = cfg.tz;
    let mut tz_hits = 0u64;
    let mut bits = vec![0u128; nb as usize + 1];
    let mut kstack: Vec<u128> = vec![];
    let mut kbase: u128 = ONE;
    // classical input bits: every register bit slot (declared by AppendToRegister with a bit target) is unknown
    {
        let mut r = scan();
        while let Some(op) = r.next() {
            // wherever it is declared (a register may be declared after the first gate)
            if op.kind == OperationType::AppendToRegister && op.c_target.0 != u64::MAX && bits[op.c_target.0 as usize] == 0 {
                bits[op.c_target.0 as usize] = fresh();
            }
        }
    }
    let mut val = vec![0u128; nq];
    for &q in &input_q {
        if q < nq && val[q] == 0 {
            val[q] = fresh();
        }
    }
    let mut open: Vec<u32> = (0..nq).map(|q| if val[q] == 0 { 0 } else { NONE }).collect();
    let mut pending = vec![false; nq];
    let mut pending_list: Vec<usize> = vec![];
    let mut ent: HashMap<u128, Entry> = HashMap::default();
    let mut filt = Filt::new(27);
    let mut intervals = vec![];
    let mut cands: Vec<Cand> = vec![];
    let mut free = vec![];
    let mut pend: Vec<(Cand, u128, u32)> = vec![];
    let mut rel: u32 = 0;
    // in-place holds: release by Hmr(w->m) at depth 0 followed by the matching CZ fix; m must not be read again before
    // it is written. inplace[src] is decided from that.
    let inplace_on = cfg.inplace;
    let mat_on = cfg.mat;
    let mut nmat = 0u64;
    let mut transient = 0u64;
    let mut inplace: Vec<bool> = vec![];
    let mut ip_pend: Option<(u32, u64, u128)> = None; // (src, bit m, key) waiting for the next op
    let mut bit_watch: HashMap<u64, u32> = HashMap::default();
    let (mut depth, mut frame_start) = (0usize, 0u32);
    // wire ids are packed into u16 and MAT_WIRE marks a Vorchöchli source
    assert!(nq < MAT_WIRE as usize, "hold: qubit ids must fit below u16::MAX");
    // Vorchöchli sources are anchored at unconditional CCX only and are not combined with conditional deliveries
    assert!(!(cfg.hold_cond && cfg.mat), "hold: hold_cond with mat is not supported");
    // position of the write that gave each wire its current value: a release inside a condition frame is anchored at
    // the frame start, which is only right if the wire already held the product there
    let mut acq: Vec<u32> = vec![0; nq];
    // Vorchöchli source -> the source whose delivery is the anchoring CCX itself (select may extend that hold instead)
    let mut mat_pred: Vec<(u32, u32)> = vec![];
    let mut cand_src_here: u32 = NONE;
    let mut checked = 0u64;
    // census (dev): recomputes with no holder and no source ("orphans": the product was only ever toggled into dirty
    // targets), by log2 gap to the previous occurrence; first occurrences into a dirty target; first into zero
    let (mut orph, mut first_dirty, mut first_zero) = (0u64, 0u64, 0u64);
    let mut orph_gap = [0u64; 33];
    let mut orph_tz = 0u64;
    let mut r = scan();
    let mut i: u32 = 0;
    while let Some(op) = r.next() {
        use OperationType::*;
        if !pend.is_empty() {
            let mut k = 0;
            while k < pend.len() {
                if pend[k].2 == i {
                    let (mut cd, key, _) = pend.swap_remove(k);
                    if and_hash(val[cd.a as usize], val[cd.b as usize]) == key {
                        cd.oe = i - 1;
                        cands.push(cd);
                    }
                } else {
                    k += 1;
                }
            }
        }
        let mut cz_ok = false;
        if let Some((src, m, key)) = ip_pend.take() {
            if op.kind == CZ && depth == 0 && op.c_condition.0 == m
                && and_hash(val[op.q_control1.0 as usize], val[op.q_target.0 as usize]) == key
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
            // only a write on every shot ends the watch: a conditional (or in-frame) write leaves the old value of the
            // bit on the shots it skips, so a later read there would still see the release Hmr's outcome
            Hmr | BitStore0 | BitStore1 if depth == 0 && op.c_condition == NO_BIT => {
                bit_watch.remove(&op.c_target.0);
            }
            _ => {}
        }
        if i % (1 << 24) == 0 {
            if i > horizon {
                let lim = i - horizon;
                ent.retain(|_, e| !(e.holders.is_empty() && e.last < lim));
                filt.rebuild(ent.keys());
            }
        }
        let tzf = tm.next(&op);
        match op.kind {
            PushCondition => {
                if depth == 0 {
                    frame_start = i;
                }
                depth += 1;
                kstack.push(kbase);
                kbase = and_hash(kbase, bits[op.c_condition.0 as usize]);
                i += 1;
                continue;
            }
            PopCondition => {
                depth -= 1;
                kbase = kstack.pop().unwrap();
                if depth == 0 {
                    for pd in pend.iter_mut() {
                        if pd.2 == NONE {
                            pd.2 = i + 1;
                        }
                    }
                    for &w in &pending_list {
                        if pending[w] && val[w] == 0 {
                            open[w] = i + 1;
                        }
                        pending[w] = false;
                    }
                    pending_list.clear();
                }
                i += 1;
                continue;
            }
            _ => {}
        }
        let k = if op.c_condition != NO_BIT { and_hash(kbase, bits[op.c_condition.0 as usize]) } else { kbase };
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
            Hmr => bits[op.c_target.0 as usize] = fresh(),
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
            cand_src_here = NONE;
            let (a, b, t) = (tq[0], tq[1], tq[2]);
            let key = and_hash(val[a], val[b]);
            if key != 0 && (!cond || hold_cond) {
                if !cond {
                    checked += 1;
                }
                let found = if filt.may(key) { ent.get_mut(&key) } else { None };
                if let Some(e) = found {
                    let gap = i - e.last;
                    e.last = i;
                    if let Some(&h) = e.holders.iter().find(|&&h| h as usize != t) {
                        free.push((i, h));
                    } else if e.src == NONE && !cond && e.holders.is_empty() {
                        orph += 1;
                        orph_gap[(32 - gap.leading_zeros()) as usize] += 1;
                        if val[t] == 0 {
                            orph_tz += 1;
                        }
                    }
                    let held_elsewhere = e.holders.iter().any(|&h| h as usize != t);
                    if held_elsewhere {
                    } else if e.src != NONE {
                        if !cond {
                            cands.push(Cand { p: e.src_pos, r: i, oe: i, src: e.src, wire: e.src_wire, tzero: val[t] == 0, cond: false, a: 0, b: 0 });
                            cand_src_here = e.src;
                        } else {
                            let cd = Cand { p: e.src_pos, r: i, oe: NONE, src: e.src, wire: e.src_wire, tzero: false, cond: true, a: a as u16, b: b as u16 };
                            pend.push((cd, key, if depth == 0 { i + 1 } else { NONE }));
                        }
                    }
                    // Vorchöchli: re-anchor at this dirty-target toggle (no wire holds the product), so the next
                    // recompute is a delivery from a wire this CCX fills
                    if mat_on && !cond && val[t] != 0 && e.holders.is_empty() {
                        if cand_src_here != NONE {
                            mat_pred.push((rel, cand_src_here));
                        }
                        e.src = rel;
                        rel += 1;
                        e.src_pos = i;
                        e.src_wire = MAT_WIRE;
                        inplace.push(false);
                        nmat += 1;
                    }
                } else if !cond {
                    if val[t] == 0 { first_zero += 1 } else { first_dirty += 1 }
                    let mut en = Entry { holders: vec![], src: NONE, src_pos: 0, src_wire: 0, last: i };
                    if mat_on && val[t] != 0 {
                        en.src = rel;
                        rel += 1;
                        en.src_pos = i;
                        en.src_wire = MAT_WIRE;
                        inplace.push(false);
                        nmat += 1;
                    }
                    ent.insert(key, en);
                    filt.set(key);
                }
            }
            key_here = key;
        }
        for &w in &tq[..nt] {
            if open[w] != NONE {
                if ins > open[w] {
                    intervals.push((open[w], ins, w as u16));
                }
                open[w] = NONE;
            }
            pending[w] = false;
        }
        let mut wr: [(usize, u128); 2] = [(usize::MAX, 0); 2];
        let mut nw = 0;
        let kk = if cond && !xcond { 0 } else { k };
        match op.kind {
            X => {
                let t = tq[0];
                wr[0] = (t, if kk != 0 { val[t] ^ kk } else { fresh() });
                nw = 1;
            }
            CX => {
                let (c, t) = (tq[0], tq[1]);
                wr[0] = (t, if val[c] == 0 { val[t] } else if kk != 0 { val[t] ^ and_hash(kk, val[c]) } else { fresh() });
                nw = 1;
            }
            CCX => {
                let t = tq[2];
                wr[0] = (t, if key_here == 0 { val[t] } else if kk != 0 { val[t] ^ and_hash(kk, key_here) } else { fresh() });
                nw = 1;
            }
            Swap => {
                let (a, b) = (tq[0], tq[1]);
                if val[a] == val[b] {
                    wr[0] = (a, val[a]);
                    wr[1] = (b, val[b]);
                } else if kk != 0 {
                    let m = and_hash(kk, val[a] ^ val[b]);
                    wr[0] = (a, val[a] ^ m);
                    wr[1] = (b, val[b] ^ m);
                } else {
                    wr[0] = (a, fresh());
                    wr[1] = (b, fresh());
                }
                nw = 2;
            }
            Hmr | R => {
                let t = tq[0];
                wr[0] = (t, if !cond || val[t] == 0 { 0 } else if kk != 0 { and_hash(kk ^ ONE, val[t]) } else { fresh() });
                nw = 1;
            }
            _ => {}
        }
        if tz_on {
            for k in 0..nw {
                if wr[k].1 != 0 && (tzf >> k) & 1 == 1 {
                    wr[k].1 = 0;
                    tz_hits += 1;
                }
            }
        }
        for &(w, nv) in &wr[..nw] {
            if nv != val[w] && nv != 0 && filt.may(nv) {
                if let Some(e) = ent.get_mut(&nv) {
                    e.holders.push(w as u16);
                    e.last = i;
                }
            }
        }
        for &(w, nv) in &wr[..nw] {
            let ov = val[w];
            if ov != 0 && nv != ov && filt.may(ov) {
                if let Some(e) = ent.get_mut(&ov) {
                    if let Some(pos) = e.holders.iter().position(|&h| h as usize == w) {
                        e.holders.swap_remove(pos);
                        if e.holders.is_empty() && depth > 0 && acq[w] >= frame_start {
                            // transient holder inside this frame: w did not hold the product at the frame start, so
                            // no copy can be anchored there; the key keeps its older source (still a valid copy)
                            transient += 1;
                        } else if e.holders.is_empty() {
                            e.src = rel;
                            rel += 1;
                            e.src_pos = ins;
                            e.src_wire = w as u16;
                            e.last = i;
                            inplace.push(false);
                            if inplace_on && op.kind == Hmr && !cond {
                                ip_pend = Some((e.src, op.c_target.0, ov));
                            }
                        }
                    }
                }
            }
        }
        for &(w, nv) in &wr[..nw] {
            if nv != val[w] {
                acq[w] = i;
            }
            val[w] = nv;
        }
        for &w in &tq[..nt] {
            if val[w] == 0 {
                if depth == 0 {
                    open[w] = i + 1;
                } else if !pending[w] {
                    pending[w] = true;
                    pending_list.push(w);
                }
            }
        }
        i += 1;
    }
    assert_eq!(depth, 0);
    assert_eq!(i as u64, n);
    for (mut cd, key, e) in pend.drain(..) {
        assert_eq!(e, i);
        if and_hash(val[cd.a as usize], val[cd.b as usize]) == key {
            cd.oe = i - 1;
            cands.push(cd);
        }
    }
    cands.sort_by_key(|c| c.r);
    for w in 0..nq {
        if open[w] != NONE && (n as u32) > open[w] {
            intervals.push((open[w], n as u32, w as u16));
        }
    }
    let log = format!(
        "analyze: ops {} nq {} nb {} intervals {} cands {} free {} releases {} in-place eligible {} truth-zero overrides {} analyze_s {:.1}",
        n, nq, nb, intervals.len(), cands.len(), free.len(), rel, inplace.iter().filter(|&&x| x).count(), tz_hits,
        t_start.elapsed().as_secs_f64()
    );
    let log = format!(
        "{log} | vorchoechli sources {nmat} (after a delivery {}) in-frame transient releases {transient} | census: first-into-zero {first_zero} first-into-dirty {first_dirty} orphan-recomputes {orph} (into zero {orph_tz}) orphan-gap-log2 {:?}",
        mat_pred.len(),
        orph_gap.iter().enumerate().filter(|x| *x.1 > 0).map(|(k, c)| (k, *c)).collect::<Vec<_>>()
    );
    Analysis { intervals, cands, free, n, nq, nb, checked, inplace, mat_pred, log }
}

/// Measurement-based uncompute analysis (dev pass `M`, our own): the same XOR-hash value model (and truth-model zeros)
/// as `analyze_inner`, stepped over the whole stream; reports every CCX whose target is zero after the op on every shot
/// (it uncomputes a product), and every CCX that can never fire (zero toggle). Returns (positions, kinds) sorted by
/// position: kind 0 = uncompute (Hmr + CZ fix), 1 = never fires (drop).
pub fn analyze_mbu<I, F>(scan: &F, n: u64, cfg: &HoldCfg) -> (Vec<(u32, u8)>, u64, String)
where
    I: Iterator<Item = Op>,
    F: Fn() -> I + Sync,
{
    if !cfg.tz {
        return mbu_inner(scan, n, cfg, Tz::Off);
    }
    let pre = prescan(scan);
    if !cfg.tz_thread {
        return mbu_inner(scan, n, cfg, Tz::Inline(new_model(&pre, cfg.tz_fast)));
    }
    std::thread::scope(|s| {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(64);
        let pre = &pre;
        let fast = cfg.tz_fast;
        let h = s.spawn(move || {
            let mut m = new_model(pre, fast);
            let mut blk: Vec<u8> = Vec::with_capacity(TZ_BLOCK);
            for op in scan() {
                m.step_op(&op);
                blk.push(tz_flags(m.as_ref(), &op));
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
        let r = mbu_inner(scan, n, cfg, Tz::Chan { rx, cur: vec![], k: 0 });
        h.join().expect("truth-model thread");
        r
    })
}

fn mbu_inner<I: Iterator<Item = Op>, F: Fn() -> I>(scan: &F, n: u64, cfg: &HoldCfg, mut tm: Tz) -> (Vec<(u32, u8)>, u64, String) {
    let t_start = std::time::Instant::now();
    let (mut nq, mut nb) = (0usize, 0u64);
    let mut input_q: Vec<usize> = vec![];
    for op in scan() {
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
    let xcond = cfg.xcond;
    let mut bits = vec![0u128; nb as usize + 1];
    // classical input bits: every register bit slot, wherever it is declared
    for op in scan() {
        if op.kind == OperationType::AppendToRegister && op.c_target.0 != u64::MAX && bits[op.c_target.0 as usize] == 0 {
            bits[op.c_target.0 as usize] = fresh();
        }
    }
    let mut val = vec![0u128; nq];
    for &q in &input_q {
        if q < nq && val[q] == 0 {
            val[q] = fresh();
        }
    }
    let mut kstack: Vec<u128> = vec![];
    let mut kbase: u128 = ONE;
    let mut depth = 0usize;
    let mut out: Vec<(u32, u8)> = vec![];
    let (mut n_unc0, mut n_uncc, mut n_drop, mut n_tz) = (0u64, 0u64, 0u64, 0u64);
    let mut i: u32 = 0;
    for op in scan() {
        use OperationType::*;
        let tzf = tm.next(&op);
        match op.kind {
            PushCondition => {
                depth += 1;
                kstack.push(kbase);
                kbase = and_hash(kbase, bits[op.c_condition.0 as usize]);
                i += 1;
                continue;
            }
            PopCondition => {
                depth -= 1;
                kbase = kstack.pop().unwrap();
                i += 1;
                continue;
            }
            _ => {}
        }
        let k = if op.c_condition != NO_BIT { and_hash(kbase, bits[op.c_condition.0 as usize]) } else { kbase };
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
            Hmr => bits[op.c_target.0 as usize] = fresh(),
            _ => {}
        }
        let mut tq = [0usize; 3];
        let nt = touched(&op, &mut tq);
        if nt == 0 {
            i += 1;
            continue;
        }
        let cond = depth > 0 || op.c_condition != NO_BIT;
        let kk = if cond && !xcond { 0 } else { k };
        let mut wr: [(usize, u128); 2] = [(usize::MAX, 0); 2];
        let mut nw = 0;
        let mut key_here = 0u128;
        match op.kind {
            X => {
                let t = tq[0];
                wr[0] = (t, if kk != 0 { val[t] ^ kk } else { fresh() });
                nw = 1;
            }
            CX => {
                let (c, t) = (tq[0], tq[1]);
                wr[0] = (t, if val[c] == 0 { val[t] } else if kk != 0 { val[t] ^ and_hash(kk, val[c]) } else { fresh() });
                nw = 1;
            }
            CCX => {
                let t = tq[2];
                key_here = and_hash(val[tq[0]], val[tq[1]]);
                wr[0] = (t, if key_here == 0 { val[t] } else if kk != 0 { val[t] ^ and_hash(kk, key_here) } else { fresh() });
                nw = 1;
            }
            Swap => {
                let (a, b) = (tq[0], tq[1]);
                if val[a] == val[b] {
                    wr[0] = (a, val[a]);
                    wr[1] = (b, val[b]);
                } else if kk != 0 {
                    let m = and_hash(kk, val[a] ^ val[b]);
                    wr[0] = (a, val[a] ^ m);
                    wr[1] = (b, val[b] ^ m);
                } else {
                    wr[0] = (a, fresh());
                    wr[1] = (b, fresh());
                }
                nw = 2;
            }
            Hmr | R => {
                let t = tq[0];
                wr[0] = (t, if !cond || val[t] == 0 { 0 } else if kk != 0 { and_hash(kk ^ ONE, val[t]) } else { fresh() });
                nw = 1;
            }
            _ => {}
        }
        if cfg.tz {
            for k in 0..nw {
                if wr[k].1 != 0 && (tzf >> k) & 1 == 1 {
                    wr[k].1 = 0;
                    n_tz += 1;
                }
            }
        }
        if op.kind == CCX && wr[0].1 == 0 {
            let t = tq[2];
            if val[t] == 0 && (key_here == 0 || (kk != 0 && and_hash(kk, key_here) == 0)) {
                // zero toggle on every shot: the CCX never fires
                out.push((i, 1));
                n_drop += 1;
            } else {
                out.push((i, 0));
                if cond { n_uncc += 1 } else { n_unc0 += 1 }
            }
        }
        for &(w, nv) in &wr[..nw] {
            val[w] = nv;
        }
        i += 1;
    }
    assert_eq!(i as u64, n);
    let log = format!(
        "mbu analyze: ops {} nq {} nb {} uncompute depth0 {} uncompute cond {} never-fires {} tz_zero {} analyze_s {:.1}",
        n, nq, nb, n_unc0, n_uncc, n_drop, n_tz, t_start.elapsed().as_secs_f64()
    );
    (out, nb, log)
}

/// The XOR-hash value model of `mbu_inner` as a reusable stepper (dev passes): qubit and bit values, condition stack.
pub struct ValueModel {
    pub val: Vec<u128>,
    pub bits: Vec<u128>,
    kstack: Vec<u128>,
    kbase: u128,
    pub depth: usize,
    fresh_ctr: u128,
    xcond: bool,
    tz: bool,
    pub nb: u64,
}
/// What one step saw: for a CCX the product key of its controls and the target's value before and after.
#[derive(Clone, Copy, Default)]
pub struct StepInfo {
    pub key: u128,
    pub t_before: u128,
    pub t_after: u128,
    pub cond: bool,
}
impl ValueModel {
    pub fn new<I: Iterator<Item = Op>, F: Fn() -> I>(scan: &F, cfg: &HoldCfg) -> Self {
        let (mut nq, mut nb) = (0usize, 0u64);
        let mut input_q: Vec<usize> = vec![];
        for op in scan() {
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
        let mut m = ValueModel {
            val: vec![0; nq],
            bits: vec![0; nb as usize + 1],
            kstack: vec![],
            kbase: ONE,
            depth: 0,
            fresh_ctr: 1,
            xcond: cfg.xcond,
            tz: cfg.tz,
            nb,
        };
        // classical input bits: every register bit slot, wherever it is declared
        for op in scan() {
            if op.kind == OperationType::AppendToRegister && op.c_target.0 != u64::MAX && m.bits[op.c_target.0 as usize] == 0 {
                let f = m.fresh();
                m.bits[op.c_target.0 as usize] = f;
            }
        }
        for &q in &input_q {
            if q < nq && m.val[q] == 0 {
                m.val[q] = m.fresh();
            }
        }
        m
    }
    fn fresh(&mut self) -> u128 {
        self.fresh_ctr += 1;
        let h = mix(self.fresh_ctr ^ 0x6a09_e667_f3bc_c908_bb67_ae85_84ca_a73b);
        if h == 0 || h == ONE {
            2
        } else {
            h
        }
    }
    #[inline]
    pub fn and(&self, x: u128, y: u128) -> u128 {
        and_hash(x, y)
    }
    /// Step one op (with its truth-model zero flags); returns what a CCX saw.
    pub fn step(&mut self, op: &Op, tzf: u8) -> StepInfo {
        use OperationType::*;
        let mut info = StepInfo::default();
        match op.kind {
            PushCondition => {
                self.depth += 1;
                self.kstack.push(self.kbase);
                self.kbase = and_hash(self.kbase, self.bits[op.c_condition.0 as usize]);
                return info;
            }
            PopCondition => {
                self.depth -= 1;
                self.kbase = self.kstack.pop().unwrap();
                return info;
            }
            _ => {}
        }
        let k = if op.c_condition != NO_BIT { and_hash(self.kbase, self.bits[op.c_condition.0 as usize]) } else { self.kbase };
        match op.kind {
            BitInvert => self.bits[op.c_target.0 as usize] ^= k,
            BitStore0 => {
                let b = op.c_target.0 as usize;
                self.bits[b] = if k == ONE { 0 } else { and_hash(k ^ ONE, self.bits[b]) };
            }
            BitStore1 => {
                let b = op.c_target.0 as usize;
                self.bits[b] = if k == ONE { ONE } else { and_hash(k ^ ONE, self.bits[b]) ^ k };
            }
            Hmr => {
                let f = self.fresh();
                self.bits[op.c_target.0 as usize] = f;
            }
            _ => {}
        }
        let mut tq = [0usize; 3];
        let nt = touched(op, &mut tq);
        if nt == 0 {
            return info;
        }
        let cond = self.depth > 0 || op.c_condition != NO_BIT;
        info.cond = cond;
        let kk = if cond && !self.xcond { 0 } else { k };
        let mut wr: [(usize, u128); 2] = [(usize::MAX, 0); 2];
        let mut nw = 0;
        match op.kind {
            X => {
                let t = tq[0];
                let v = if kk != 0 { self.val[t] ^ kk } else { self.fresh() };
                wr[0] = (t, v);
                nw = 1;
            }
            CX => {
                let (c, t) = (tq[0], tq[1]);
                let v = if self.val[c] == 0 { self.val[t] } else if kk != 0 { self.val[t] ^ and_hash(kk, self.val[c]) } else { self.fresh() };
                wr[0] = (t, v);
                nw = 1;
            }
            CCX => {
                let t = tq[2];
                let key = and_hash(self.val[tq[0]], self.val[tq[1]]);
                info.key = key;
                info.t_before = self.val[t];
                let v = if key == 0 { self.val[t] } else if kk != 0 { self.val[t] ^ and_hash(kk, key) } else { self.fresh() };
                wr[0] = (t, v);
                nw = 1;
            }
            Swap => {
                let (a, b) = (tq[0], tq[1]);
                if self.val[a] == self.val[b] {
                    wr[0] = (a, self.val[a]);
                    wr[1] = (b, self.val[b]);
                } else if kk != 0 {
                    let m = and_hash(kk, self.val[a] ^ self.val[b]);
                    wr[0] = (a, self.val[a] ^ m);
                    wr[1] = (b, self.val[b] ^ m);
                } else {
                    let (f1, f2) = (self.fresh(), self.fresh());
                    wr[0] = (a, f1);
                    wr[1] = (b, f2);
                }
                nw = 2;
            }
            Hmr | R => {
                let t = tq[0];
                let v = if !cond || self.val[t] == 0 { 0 } else if kk != 0 { and_hash(kk ^ ONE, self.val[t]) } else { self.fresh() };
                wr[0] = (t, v);
                nw = 1;
            }
            _ => {}
        }
        if self.tz {
            for k in 0..nw {
                if wr[k].1 != 0 && (tzf >> k) & 1 == 1 {
                    wr[k].1 = 0;
                }
            }
        }
        if op.kind == CCX {
            info.t_after = wr[0].1;
        }
        for &(w, nv) in &wr[..nw] {
            self.val[w] = nv;
        }
        info
    }
}

/// Dead-product analysis (dev pass `K`, our own): with the value model, find a depth-0 unconditional CCX(a,b->t) whose
/// next touch of t is (1) a depth-0 unconditional CCX on t with an equal product: both toggles cancel; or (2) an
/// unconditional Hmr(t->m) at depth 0 directly followed by CZ(c,d) conditioned on m with c.d equal to the product:
/// the CCX and the CZ cancel (the Hmr then measures t without the toggle and the fix it would have needed).
/// Returns the sorted positions to delete.
pub fn analyze_dead<I, F>(scan: &F, n: u64, cfg: &HoldCfg) -> (Vec<u32>, String)
where
    I: Iterator<Item = Op>,
    F: Fn() -> I + Sync,
{
    let t_start = std::time::Instant::now();
    let run = |mut tm: Tz| -> (Vec<u32>, String) {
        let mut vm = ValueModel::new(scan, cfg);
        let nq = vm.val.len();
        // last touch of each qubit, if it was a candidate CCX: (position, product key)
        let mut last: Vec<(u32, u128)> = vec![(NONE, 0); nq];
        let mut del: Vec<u32> = vec![];
        let (mut n_cc, mut n_hz) = (0u64, 0u64);
        // pending Hmr match: (ccx position, key, hmr position, bit m)
        let mut pend: Option<(u32, u128, u32, u64)> = None;
        let mut i: u32 = 0;
        for op in scan() {
            use OperationType::*;
            let tzf = tm.next(&op);
            // resolve a pending Hmr: the op right after it must be CZ(c, d | m) with c.d == key
            if let Some((pc, key, ph, m)) = pend.take() {
                if op.kind == CZ && vm.depth == 0 && op.c_condition.0 == m
                    && vm.and(vm.val[op.q_control1.0 as usize], vm.val[op.q_target.0 as usize]) == key
                {
                    del.push(pc);
                    del.push(i);
                    n_hz += 1;
                    let _ = ph;
                }
            }
            let mut tq = [0usize; 3];
            let nt = touched(&op, &mut tq);
            let depth0 = vm.depth == 0 && op.c_condition == NO_BIT;
            let (pre_key, pre_t) = if op.kind == CCX && depth0 {
                (vm.and(vm.val[tq[0]], vm.val[tq[1]]), tq[2])
            } else {
                (0, usize::MAX)
            };
            let mut consumed = false;
            if op.kind == CCX && depth0 && pre_key != 0 {
                let (pc, key) = last[pre_t];
                if pc != NONE && key == pre_key {
                    del.push(pc);
                    del.push(i);
                    n_cc += 1;
                    consumed = true;
                }
            } else if op.kind == Hmr && depth0 && nt == 1 {
                let (pc, key) = last[tq[0]];
                if pc != NONE {
                    pend = Some((pc, key, i, op.c_target.0));
                }
            }
            let info = vm.step(&op, tzf);
            for &q in &tq[..nt] {
                last[q] = (NONE, 0);
            }
            if op.kind == CCX && depth0 && !consumed && info.key != 0 {
                last[pre_t] = (i, info.key);
            }
            i += 1;
        }
        assert_eq!(i as u64, n);
        del.sort_unstable();
        let log = format!("dead: ccx-ccx {} ccx-hmr-cz {} analyze_s {:.1}", n_cc, n_hz, t_start.elapsed().as_secs_f64());
        (del, log)
    };
    if !cfg.tz {
        return run(Tz::Off);
    }
    let pre = prescan(scan);
    std::thread::scope(|s| {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(64);
        let pre = &pre;
        let fast = cfg.tz_fast;
        let h = s.spawn(move || {
            let mut m = new_model(pre, fast);
            let mut blk: Vec<u8> = Vec::with_capacity(TZ_BLOCK);
            for op in scan() {
                m.step_op(&op);
                blk.push(tz_flags(m.as_ref(), &op));
                if blk.len() == TZ_BLOCK && tx.send(std::mem::replace(&mut blk, Vec::with_capacity(TZ_BLOCK))).is_err() {
                    return;
                }
            }
            if !blk.is_empty() {
                let _ = tx.send(blk);
            }
        });
        let r = run(Tz::Chan { rx, cur: vec![], k: 0 });
        h.join().expect("truth-model thread");
        r
    })
}

/// Toggle-run cancellation (dev pass `R`, our own): between two reads of a qubit t, the depth-0 unconditional toggles
/// of t (X: t ^= 1, CX(c->t): t ^= c, CCX(a,b->t): t ^= a.b) commute as a multiset, because nothing observes t in
/// between. With the value model, two toggles of one run with equal values cancel (only pairs with at least one CCX
/// are taken). A run ended by an unconditional depth-0 Hmr(t->m) directly followed by CZ(c,d | m) loses its CCX whose
/// product equals c.d together with the CZ (the Hmr then needs no fix for it). Removing a pair changes t only inside
/// the run, where nothing reads it, so the model's values stay valid for every later decision.
pub fn analyze_runs<I, F>(scan: &F, n: u64, cfg: &HoldCfg) -> (Vec<u32>, String)
where
    I: Iterator<Item = Op>,
    F: Fn() -> I + Sync,
{
    // a run keeps its last RUN_KEEP toggles (an uncapped map version found 124,989 vs 124,681 pairs at 4x the time)
    const RUN_KEEP: usize = 24;
    let t_start = std::time::Instant::now();
    let run = |mut tm: Tz| -> (Vec<u32>, String) {
        let mut vm = ValueModel::new(scan, cfg);
        let nq = vm.val.len();
        // per qubit: live toggles of the current run (key, position, is_ccx)
        let mut runs: Vec<Vec<(u128, u32, bool)>> = vec![Vec::new(); nq];
        let mut del: Vec<u32> = vec![];
        let (mut n_cc, mut n_cx, mut n_hz) = (0u64, 0u64, 0u64);
        // pending Hmr: (the qubit's CCX toggles at the Hmr, bit m)
        let mut pend: Option<(Vec<(u128, u32)>, u64)> = None;
        let mut i: u32 = 0;
        for op in scan() {
            use OperationType::*;
            let tzf = tm.next(&op);
            if let Some((cands, m)) = pend.take() {
                if op.kind == CZ && vm.depth == 0 && op.c_condition.0 == m {
                    let key = vm.and(vm.val[op.q_control1.0 as usize], vm.val[op.q_target.0 as usize]);
                    if key != 0 {
                        if let Some(&(_, pc)) = cands.iter().find(|c| c.0 == key) {
                            del.push(pc);
                            del.push(i);
                            n_hz += 1;
                        }
                    }
                }
            }
            let mut tq = [0usize; 3];
            let nt = touched(&op, &mut tq);
            let depth0 = vm.depth == 0 && op.c_condition == NO_BIT;
            // a toggle of t: (t, key, is_ccx), keys from the values before the op
            let tog: Option<(usize, u128, bool)> = if !depth0 {
                None
            } else {
                match op.kind {
                    X => Some((tq[0], ONE, false)),
                    CX if tq[0] != tq[1] => Some((tq[1], vm.val[tq[0]], false)),
                    CCX if tq[0] != tq[2] && tq[1] != tq[2] => Some((tq[2], vm.and(vm.val[tq[0]], vm.val[tq[1]]), true)),
                    _ => None,
                }
            };
            if op.kind == Hmr && depth0 && nt == 1 {
                let c: Vec<(u128, u32)> = runs[tq[0]].iter().filter(|e| e.2).map(|e| (e.0, e.1)).collect();
                if !c.is_empty() {
                    pend = Some((c, op.c_target.0));
                }
            }
            // every touched qubit that is not the toggled target is read or rewritten: its run ends
            for &q in &tq[..nt] {
                if tog.map_or(true, |(t, _, _)| t != q) {
                    runs[q].clear();
                }
            }
            if let Some((t, key, is_ccx)) = tog {
                if key != 0 {
                    let r = &mut runs[t];
                    if let Some(k) = r.iter().position(|e| e.0 == key && (e.2 || is_ccx)) {
                        let e = r.swap_remove(k);
                        del.push(e.1);
                        del.push(i);
                        if e.2 && is_ccx { n_cc += 1 } else { n_cx += 1 }
                    } else {
                        if r.len() == RUN_KEEP {
                            r.remove(0);
                        }
                        r.push((key, i, is_ccx));
                    }
                }
            }
            vm.step(&op, tzf);
            i += 1;
        }
        assert_eq!(i as u64, n);
        del.sort_unstable();
        let log = format!(
            "runs: ccx-ccx {} ccx-cx/x {} ccx-hmr-cz {} analyze_s {:.1}",
            n_cc, n_cx, n_hz, t_start.elapsed().as_secs_f64()
        );
        (del, log)
    };
    if !cfg.tz {
        return run(Tz::Off);
    }
    let pre = prescan(scan);
    std::thread::scope(|s| {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(64);
        let pre = &pre;
        let fast = cfg.tz_fast;
        let h = s.spawn(move || {
            let mut m = new_model(pre, fast);
            let mut blk: Vec<u8> = Vec::with_capacity(TZ_BLOCK);
            for op in scan() {
                m.step_op(&op);
                blk.push(tz_flags(m.as_ref(), &op));
                if blk.len() == TZ_BLOCK && tx.send(std::mem::replace(&mut blk, Vec::with_capacity(TZ_BLOCK))).is_err() {
                    return;
                }
            }
            if !blk.is_empty() {
                let _ = tx.send(blk);
            }
        });
        let r = run(Tz::Chan { rx, cur: vec![], k: 0 });
        h.join().expect("truth-model thread");
        r
    })
}

/// One action of the shared-factor fusion pass (dev pass `F`, our own): at `pos` either delete the CCX (`del`), or
/// replace the CCX(a, b -> t) there by CX(v -> w); CCX(u, w -> t); CX(v -> w), where {u, w} = {a, b}.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FuseAct {
    pub pos: u32,
    pub del: bool,
    pub v: u32,
    pub u: u32,
    pub w: u32,
}

/// Shared-factor Toffoli fusion (`Schwiizerchrüz`). Two depth-0 CCX toggles of one target t in one read-free run
/// (t untouched between them except as a toggle target), the earlier toggling x.y and the later x'.y' with x == x' by
/// value, sum to t ^= x.(y ^ y'). If at the later position some wire v still holds y (the earlier CCX's other control,
/// by value) and w holds y', the pair becomes one CCX: CX(v -> w); CCX(u, w -> t); CX(v -> w) (u holds x), and the
/// earlier CCX is deleted. Exact: t's toggles between two reads commute; v and w end unchanged; v's run ends there
/// (the new CX reads it). One Toffoli saved per pair.
pub fn analyze_fuse<I, F>(scan: &F, n: u64, cfg: &HoldCfg) -> (Vec<FuseAct>, String)
where
    I: Iterator<Item = Op>,
    F: Fn() -> I + Sync,
{
    const RUN_KEEP: usize = 24;
    let t_start = std::time::Instant::now();
    let run = |mut tm: Tz| -> (Vec<FuseAct>, String) {
        let mut vm = ValueModel::new(scan, cfg);
        let nq = vm.val.len();
        // per target qubit: live CCX toggles of the current run (pos, wire a, value a, wire b, value b)
        let mut runs: Vec<Vec<(u32, u32, u128, u32, u128)>> = vec![Vec::new(); nq];
        let mut acts: Vec<FuseAct> = vec![];
        let (mut nf, mut ncand) = (0u64, 0u64);
        let mut i: u32 = 0;
        for op in scan() {
            use OperationType::*;
            let tzf = tm.next(&op);
            let mut tq = [0usize; 3];
            let nt = touched(&op, &mut tq);
            let depth0 = vm.depth == 0 && op.c_condition == NO_BIT;
            let tog_t: Option<usize> = if !depth0 {
                None
            } else {
                match op.kind {
                    X => Some(tq[0]),
                    CX if tq[0] != tq[1] => Some(tq[1]),
                    CCX if tq[0] != tq[2] && tq[1] != tq[2] && tq[0] != tq[1] => Some(tq[2]),
                    _ => None,
                }
            };
            let is_ccx_tog = op.kind == CCX && tog_t.is_some();
            let mut fused_v: Option<usize> = None;
            if is_ccx_tog {
                let (a, c, t) = (tq[0], tq[1], tq[2]);
                let (va, vc) = (vm.val[a], vm.val[c]);
                if va != 0 && vc != 0 && vm.and(va, vc) != 0 && !runs[t].is_empty() {
                    ncand += 1;
                    let mut hit: Option<(usize, usize, usize, usize)> = None;
                    'scan: for (k, e) in runs[t].iter().enumerate().rev() {
                        // (shared value of the earlier CCX, its other wire, that wire's value then)
                        for &(sx, ow, ov) in &[(e.2, e.3 as usize, e.4), (e.4, e.1 as usize, e.2)] {
                            for &(u, w, vw) in &[(a, c, vc), (c, a, va)] {
                                if vm.val[u] == sx && ow != u && ow != w && ow != t && vm.val[ow] == ov && ov != vw {
                                    hit = Some((k, ow, u, w));
                                    break 'scan;
                                }
                            }
                        }
                    }
                    if let Some((k, v, u, w)) = hit {
                        let e = runs[t].swap_remove(k);
                        acts.push(FuseAct { pos: e.0, del: true, v: 0, u: 0, w: 0 });
                        acts.push(FuseAct { pos: i, del: false, v: v as u32, u: u as u32, w: w as u32 });
                        nf += 1;
                        fused_v = Some(v);
                    }
                }
            }
            // every touched qubit that is not the toggled target is read or rewritten: its run ends
            for &q in &tq[..nt] {
                if tog_t != Some(q) {
                    runs[q].clear();
                }
            }
            if let Some(v) = fused_v {
                // the new CX(v -> w) reads v here
                runs[v].clear();
            } else if is_ccx_tog {
                let (a, c, t) = (tq[0], tq[1], tq[2]);
                let (va, vc) = (vm.val[a], vm.val[c]);
                if va != 0 && vc != 0 {
                    let r = &mut runs[t];
                    if r.len() == RUN_KEEP {
                        r.remove(0);
                    }
                    r.push((i, a as u32, va, c as u32, vc));
                }
            }
            vm.step(&op, tzf);
            i += 1;
        }
        assert_eq!(i as u64, n);
        acts.sort_unstable_by_key(|a| a.pos);
        let log = format!("fuse: pairs {} ccx-with-run {} analyze_s {:.1}", nf, ncand, t_start.elapsed().as_secs_f64());
        (acts, log)
    };
    if !cfg.tz {
        return run(Tz::Off);
    }
    let pre = prescan(scan);
    std::thread::scope(|s| {
        let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(64);
        let pre = &pre;
        let fast = cfg.tz_fast;
        let h = s.spawn(move || {
            let mut m = new_model(pre, fast);
            let mut blk: Vec<u8> = Vec::with_capacity(TZ_BLOCK);
            for op in scan() {
                m.step_op(&op);
                blk.push(tz_flags(m.as_ref(), &op));
                if blk.len() == TZ_BLOCK && tx.send(std::mem::replace(&mut blk, Vec::with_capacity(TZ_BLOCK))).is_err() {
                    return;
                }
            }
            if !blk.is_empty() {
                let _ = tx.send(blk);
            }
        });
        let r = run(Tz::Chan { rx, cur: vec![], k: 0 });
        h.join().expect("truth-model thread");
        r
    })
}

/// Dev census (token `Y`): for every 16th depth-0 unconditional CCX(a,b->t) with nonzero product k, is k already on a
/// live wire (free), or the XOR of two live wires (affine pair witness: CCX -> two CX, no hold, no capacity)?
pub fn census_affine<I, F>(scan: &F, n: u64, cfg: &HoldCfg) -> String
where
    I: Iterator<Item = Op>,
    F: Fn() -> I + Sync,
{
    let t_start = std::time::Instant::now();
    let mut vm = ValueModel::new(scan, &HoldCfg { tz: false, ..*cfg });
    let nq = vm.val.len();
    let mut cnt: HashMap<u128, u32> = HashMap::default();
    let (mut sampled, mut free, mut pair, mut pair_zero, mut sampled_zero) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut nccx = 0u64;
    let mut i: u32 = 0;
    for op in scan() {
        use OperationType::*;
        let mut tq = [0usize; 3];
        let nt = touched(&op, &mut tq);
        if op.kind == CCX && vm.depth == 0 && op.c_condition == NO_BIT {
            nccx += 1;
            let (a, b, t) = (tq[0], tq[1], tq[2]);
            let k = vm.and(vm.val[a], vm.val[b]);
            if k != 0 && nccx % 16 == 0 {
                sampled += 1;
                let tzero = vm.val[t] == 0;
                if tzero {
                    sampled_zero += 1;
                }
                if (0..nq).any(|w| w != t && vm.val[w] == k) {
                    free += 1;
                } else {
                    let mut hit = false;
                    for w in 0..nq {
                        let v = vm.val[w];
                        if w == t || v == 0 {
                            continue;
                        }
                        let need = k ^ v;
                        if let Some(&c) = cnt.get(&need) {
                            // a holder other than w and t
                            let own = (vm.val[t] == need) as u32;
                            if c > own {
                                hit = true;
                                break;
                            }
                        }
                    }
                    if hit {
                        pair += 1;
                        if tzero {
                            pair_zero += 1;
                        }
                    }
                }
            }
        }
        let old: Vec<(usize, u128)> = tq[..nt].iter().map(|&q| (q, vm.val[q])).collect();
        vm.step(&op, 0);
        for (q, ov) in old {
            let nv = vm.val[q];
            if nv != ov {
                if ov != 0 {
                    if let Some(c) = cnt.get_mut(&ov) {
                        *c -= 1;
                        if *c == 0 {
                            cnt.remove(&ov);
                        }
                    }
                }
                if nv != 0 {
                    *cnt.entry(nv).or_insert(0) += 1;
                }
            }
        }
        i += 1;
    }
    assert_eq!(i as u64, n);
    format!(
        "affine census: ccx {nccx} sampled {sampled} (into zero {sampled_zero}) free {free} pair-witness {pair} (into zero {pair_zero}) s {:.1}",
        t_start.elapsed().as_secs_f64()
    )
}
