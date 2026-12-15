//! Fast `u128` Polar-Canonical Phase-Only AND (`f`) and Measurement Absorption (`r`) Post-Passes.
//!
//! Re-implements the two highest-yield exact levers of `cond_pass.rs` (`f` and `r`) without
//! heap-allocated hash-consed expression arenas (`XSET_CAP = 96`), cutting wall time by ~20x
//! and peak memory by ~3.5x while lifting the expression size cap:
//! - `apply_f`: eliminates depth-0 unconditional `CCX(a, b -> t)` contributions whose target is
//!   read only by `Z` gates before exact cancellation (`CCX`/`CX`) or unconditional `Hmr`/`R`
//!   (preserving guards G1, G2, G3 and conservative interval-overlap exclusion).
//! - `apply_r`: generalizes K3a measurement absorption (moves an unconditional `Hmr`/`R` ahead of
//!   the trailing unread X-type write suffix, converting every `CCX` in that suffix to a
//!   measurement-conditioned `CZ`, following unconditional `Swap`s and conditional writes).
//!
//! Credits: algorithm & safety guards G1–G3 from `src/point_add/cond_pass.rs` (v2) and `mabsorb.rs`.

use crate::circuit::{analyze_ops, BitId, Op, OperationType as K, QubitId, QubitOrBit, NO_BIT, NO_QUBIT};
use super::lane_a_post::FxMap;
use std::collections::{HashMap, HashSet};

const P_ONE: u128 = 1u128 << 127;
const P_MASK: u128 = !P_ONE;
const NONE_U16: u16 = u16::MAX;
const MAX_OPEN_PER_WIRE: usize = 256;
const MAX_Z_READS: usize = 64;

/// Split `ops` from the tail into 4M-op (~224 MB) chunks while shrinking in place so consuming passes keep RSS ~1x.
pub(crate) fn into_chunks(mut ops: Vec<Op>) -> Vec<Vec<Op>> {
    const CHUNK: usize = 1 << 22;
    let mut chunks = Vec::new();
    while ops.len() > CHUNK {
        let tail = ops.split_off(ops.len() - CHUNK);
        ops.shrink_to_fit();
        chunks.push(tail);
    }
    chunks.push(ops);
    chunks
}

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

#[inline]
fn polar_and(x: u128, y: u128) -> (u128, u128) {
    if x == 0 || y == 0 || (x ^ y) == P_ONE { return (0, 0); }
    if x == P_ONE { return (y, 0); }
    if y == P_ONE || x == y { return (x, 0); }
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

#[inline]
fn mk_op(kind: K, t: u32, c1: u32, cc: BitId) -> Op {
    let mut o = Op::empty();
    o.kind = kind;
    if t != u32::MAX { o.q_target = QubitId(t as u64); }
    if c1 != u32::MAX { o.q_control1 = QubitId(c1 as u64); }
    o.c_condition = cc;
    o
}

/// Phase (-1)^(Fa * Fb) as CZ / Z / Neg ops under per-op condition `cc`.
fn phase_ops(fa: &(Vec<u32>, bool), fb: &(Vec<u32>, bool), cc: BitId) -> Vec<Op> {
    let mut pairs: FxMap<(u32, u32), bool> = FxMap::default();
    let mut singles: FxMap<u32, bool> = FxMap::default();
    for &u in &fa.0 {
        for &w in &fb.0 {
            if u == w {
                *singles.entry(u).or_insert(false) ^= true;
            } else {
                let key = if u < w { (u, w) } else { (w, u) };
                *pairs.entry(key).or_insert(false) ^= true;
            }
        }
    }
    if fb.1 {
        for &u in &fa.0 { *singles.entry(u).or_insert(false) ^= true; }
    }
    if fa.1 {
        for &w in &fb.0 { *singles.entry(w).or_insert(false) ^= true; }
    }
    let mut v = Vec::new();
    let mut ps: Vec<_> = pairs.into_iter().filter(|x| x.1).map(|x| x.0).collect();
    ps.sort_unstable();
    for (u, w) in ps { v.push(mk_op(K::CZ, w, u, cc)); }
    let mut ss: Vec<_> = singles.into_iter().filter(|x| x.1).map(|x| x.0).collect();
    ss.sort_unstable();
    for u in ss { v.push(mk_op(K::Z, u, u32::MAX, cc)); }
    if fa.1 && fb.1 { v.push(mk_op(K::Neg, u32::MAX, u32::MAX, cc)); }
    v
}

/// Affine forms of wires `start` (values at depth-0 op `p`) over wires at each op in `at` (sorted, > p).
/// Rejects if any wire in the form is written nonlinearly, under any condition, or measured/reset.
fn forms_at_depth0(ops: &[Op], p: usize, start: [u32; 2], at: &[usize], forbid_wire: u32) -> Option<Vec<[(Vec<u32>, bool); 2]>> {
    let mut fs: [(Vec<u32>, bool); 2] = [(vec![start[0]], false), (vec![start[1]], false)];
    let mut out = Vec::with_capacity(at.len());
    let mut ai = 0;
    let last = *at.last()?;
    let mut depth = 0usize;
    for k in (p + 1)..=last {
        while ai < at.len() && at[ai] == k {
            if fs[0].0.contains(&forbid_wire) || fs[1].0.contains(&forbid_wire) {
                return None;
            }
            let mut f0 = fs[0].0.clone(); f0.sort_unstable();
            let mut f1 = fs[1].0.clone(); f1.sort_unstable();
            out.push([(f0, fs[0].1), (f1, fs[1].1)]);
            ai += 1;
        }
        if ai == at.len() { break; }
        let o = &ops[k];
        match o.kind {
            K::PushCondition => { depth += 1; continue; }
            K::PopCondition => { depth -= 1; continue; }
            _ => {}
        }
        let uncond = depth == 0 && o.c_condition == NO_BIT;
        for f in fs.iter_mut() {
            match o.kind {
                K::CX => {
                    let t = o.q_target.0 as u32;
                    if f.0.contains(&t) {
                        if !uncond { return None; }
                        let c = o.q_control1.0 as u32;
                        if let Some(pos) = f.0.iter().position(|&x| x == c) {
                            f.0.swap_remove(pos);
                        } else {
                            f.0.push(c);
                        }
                    }
                }
                K::X => {
                    let t = o.q_target.0 as u32;
                    if f.0.contains(&t) {
                        if !uncond { return None; }
                        f.1 ^= true;
                    }
                }
                K::CCX | K::R | K::Hmr => {
                    let t = o.q_target.0 as u32;
                    if f.0.contains(&t) { return None; }
                }
                K::Swap => {
                    let (a, b) = (o.q_control1.0 as u32, o.q_target.0 as u32);
                    if f.0.contains(&a) || f.0.contains(&b) {
                        if !uncond { return None; }
                        for w in f.0.iter_mut() {
                            if *w == a { *w = b; } else if *w == b { *w = a; }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    if out.len() != at.len() { return None; }
    Some(out)
}

#[derive(Clone, Copy)]
struct HolderHit {
    wire: u16,
    flip: bool,
}

#[derive(Clone, Copy)]
struct ZRead {
    op: u32,
    cc: BitId,
    ha: HolderHit,
    hb: HolderHit,
}

struct OpenContrib {
    op: u32,
    wire: u16,
    term: u128,
    va: u128,
    vb: u128,
    reads: Vec<ZRead>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EndKind {
    CancelCcx,
    CancelCx,
    Hmr,
    Reset,
}

struct CandSite {
    op: u32,
    wire: u16,
    va: u128,
    vb: u128,
    reads: Vec<ZRead>,
    end_kind: EndKind,
    end_op: u32,
    end_bit: BitId,
    end_ha: HolderHit,
    end_hb: HolderHit,
    fix_cz: Option<u32>,
}

/// Fast `u128` polar-canonical `f` pass (phase-only / dead ANDs -> CZ or cancel).
pub fn apply_f(ops: Vec<Op>) -> Vec<Op> {
    let t0 = std::time::Instant::now();
    let (nq64, nb64, _, regs) = analyze_ops(ops.iter());
    let (nq, nb) = (nq64 as usize, nb64 as usize);
    let mut is_in_q = vec![false; nq];
    let mut is_in_b = vec![false; nb];
    for r in regs {
        for s in r {
            match s {
                QubitOrBit::Qubit(q) => is_in_q[q.0 as usize] = true,
                QubitOrBit::Bit(b) => is_in_b[b.0 as usize] = true,
            }
        }
    }
    let mut fctr: u128 = 1;
    let mut fresh = || -> u128 {
        fctr += 1;
        let h = mix128(fctr ^ 0x6a09_e667_f3bc_c908_bb67_ae85_84ca_a73b) & P_MASK;
        if h == 0 { 2 } else { h }
    };

    let mut val = vec![0u128; nq];
    let mut holders: FxMap<u128, Vec<u16>> = FxMap::default();
    let set_v = |q: usize, nv: u128, val: &mut Vec<u128>, holders: &mut FxMap<u128, Vec<u16>>| {
        let ov = val[q];
        if ov == nv { return; }
        let ob = ov & P_MASK;
        if ob != 0 {
            if let Some(ws) = holders.get_mut(&ob) {
                if let Some(p) = ws.iter().position(|&x| x as usize == q) { ws.swap_remove(p); }
                if ws.is_empty() { holders.remove(&ob); }
            }
        }
        let nbv = nv & P_MASK;
        if nbv != 0 {
            holders.entry(nbv).or_default().push(q as u16);
        }
        val[q] = nv;
    };
    let find_h = |want: u128, skip_w: usize, val: &[u128], holders: &FxMap<u128, Vec<u16>>| -> HolderHit {
        let wb = want & P_MASK;
        if wb == 0 { return HolderHit { wire: NONE_U16, flip: false }; }
        if let Some(ws) = holders.get(&wb) {
            if let Some(&w) = ws.iter().find(|&&w| w as usize != skip_w) {
                let flip = (val[w as usize] >> 127) != (want >> 127);
                return HolderHit { wire: w, flip };
            }
        }
        HolderHit { wire: NONE_U16, flip: false }
    };

    for q in 0..nq {
        if is_in_q[q] {
            set_v(q, fresh(), &mut val, &mut holders);
        }
    }
    let mut bits = vec![0u128; nb + 1];
    for b in 0..nb {
        if is_in_b[b] { bits[b] = fresh(); }
    }
    let mut kbase: u128 = P_ONE;
    let mut kstack: Vec<u128> = Vec::new();
    let mut depth = 0usize;

    let mut open: Vec<Vec<OpenContrib>> = (0..nq).map(|_| Vec::new()).collect();
    let mut cands: Vec<CandSite> = Vec::new();
    // Map classical bit -> list of EndKind::Hmr candidate indices waiting for their fix CZ
    let mut watch_m: FxMap<u64, Vec<usize>> = FxMap::default();

    for (idx, op) in ops.iter().enumerate() {
        let k32 = idx as u32;
        match op.kind {
            K::PushCondition => {
                depth += 1;
                kstack.push(kbase);
                kbase = polar_and(kbase, bits[op.c_condition.0 as usize]).0;
                continue;
            }
            K::PopCondition => {
                depth -= 1;
                kbase = kstack.pop().unwrap();
                continue;
            }
            _ => {}
        }

        let cc = op.c_condition != NO_BIT;
        let keff = if cc { polar_and(kbase, bits[op.c_condition.0 as usize]).0 } else { kbase };

        // Check if this depth-0 CZ matches a watched Hmr fix!
        if op.kind == K::CZ && depth == 0 && cc {
            if let Some(sids) = watch_m.get(&op.c_condition.0) {
                let (x, y) = (val[op.q_control1.0 as usize], val[op.q_target.0 as usize]);
                for &si in sids {
                    let s = &mut cands[si];
                    if s.fix_cz.is_none() && ((x == s.va && y == s.vb) || (x == s.vb && y == s.va)) {
                        s.fix_cz = Some(k32);
                        break;
                    }
                }
            }
        }

        // Process qubit reads BEFORE writes!
        match op.kind {
            K::Z => {
                let t = op.q_target.0 as usize;
                let mut i = 0;
                while i < open[t].len() {
                    if open[t][i].reads.len() < MAX_Z_READS {
                        let (va, vb) = (open[t][i].va, open[t][i].vb);
                        let ha = find_h(va, t, &val, &holders);
                        let hb = find_h(vb, t, &val, &holders);
                        open[t][i].reads.push(ZRead { op: k32, cc: op.c_condition, ha, hb });
                        i += 1;
                    } else {
                        open[t].swap_remove(i);
                    }
                }
            }
            K::CX => { open[op.q_control1.0 as usize].clear(); }
            K::CCX => {
                open[op.q_control1.0 as usize].clear();
                open[op.q_control2.0 as usize].clear();
            }
            K::CZ => {
                open[op.q_control1.0 as usize].clear();
                open[op.q_target.0 as usize].clear();
            }
            K::CCZ => {
                open[op.q_control1.0 as usize].clear();
                open[op.q_control2.0 as usize].clear();
                open[op.q_target.0 as usize].clear();
            }
            K::Swap => {
                // G2: do not follow contributions across swaps
                open[op.q_control1.0 as usize].clear();
                open[op.q_target.0 as usize].clear();
            }
            _ => {}
        }

        // Invalidate bit watches on classical bit writes
        match op.kind {
            K::BitInvert | K::BitStore0 | K::BitStore1 | K::Hmr => {
                if op.c_target != NO_BIT {
                    watch_m.remove(&op.c_target.0);
                }
            }
            _ => {}
        }

        // Process writes and track cancellations / Hmr ends
        match op.kind {
            K::CCX => {
                let (a, b, t) = (op.q_control1.0 as usize, op.q_control2.0 as usize, op.q_target.0 as usize);
                let (va, vb) = (val[a], val[b]);
                let (p, core) = polar_and(va, vb);
                let delta = if keff == P_ONE { p } else { polar_and(keff, p).0 };
                if depth == 0 && !cc && core != 0 {
                    if let Some(pos) = open[t].iter().position(|c| c.term == p) {
                        let c = open[t].remove(pos);
                        cands.push(CandSite {
                            op: c.op, wire: c.wire, va: c.va, vb: c.vb, reads: c.reads,
                            end_kind: EndKind::CancelCcx, end_op: k32, end_bit: NO_BIT,
                            end_ha: HolderHit { wire: NONE_U16, flip: false },
                            end_hb: HolderHit { wire: NONE_U16, flip: false },
                            fix_cz: None,
                        });
                    } else {
                        if open[t].len() >= MAX_OPEN_PER_WIRE {
                            open[t].remove(0);
                        }
                        open[t].push(OpenContrib { op: k32, wire: t as u16, term: p, va, vb, reads: Vec::new() });
                    }
                }
                set_v(t, val[t] ^ delta, &mut val, &mut holders);
            }
            K::CX => {
                let (c, t) = (op.q_control1.0 as usize, op.q_target.0 as usize);
                let vc = val[c];
                let delta = if keff == P_ONE { vc } else { polar_and(keff, vc).0 };
                if depth == 0 && !cc && vc != 0 {
                    if let Some(pos) = open[t].iter().position(|x| x.term == vc) {
                        let oc = open[t].remove(pos);
                        cands.push(CandSite {
                            op: oc.op, wire: oc.wire, va: oc.va, vb: oc.vb, reads: oc.reads,
                            end_kind: EndKind::CancelCx, end_op: k32, end_bit: NO_BIT,
                            end_ha: HolderHit { wire: NONE_U16, flip: false },
                            end_hb: HolderHit { wire: NONE_U16, flip: false },
                            fix_cz: None,
                        });
                    }
                }
                set_v(t, val[t] ^ delta, &mut val, &mut holders);
            }
            K::X => {
                let t = op.q_target.0 as usize;
                set_v(t, val[t] ^ keff, &mut val, &mut holders);
            }
            K::Swap => {
                let (a, b) = (op.q_control1.0 as usize, op.q_target.0 as usize);
                let d = if keff == P_ONE { val[a] ^ val[b] } else { polar_and(keff, val[a] ^ val[b]).0 };
                let (na, nbv) = (val[a] ^ d, val[b] ^ d);
                set_v(a, na, &mut val, &mut holders);
                set_v(b, nbv, &mut val, &mut holders);
            }
            K::Hmr | K::R => {
                let t = op.q_target.0 as usize;
                let closed = std::mem::take(&mut open[t]);
                if depth == 0 && !cc && !closed.is_empty() {
                    let is_hmr = op.kind == K::Hmr;
                    let m = op.c_target;
                    let mut m_list = Vec::new();
                    for oc in closed {
                        // G3: holder must never be wire `t` itself!
                        let end_ha = find_h(oc.va, t, &val, &holders);
                        let end_hb = find_h(oc.vb, t, &val, &holders);
                        let si = cands.len();
                        cands.push(CandSite {
                            op: oc.op, wire: oc.wire, va: oc.va, vb: oc.vb, reads: oc.reads,
                            end_kind: if is_hmr { EndKind::Hmr } else { EndKind::Reset },
                            end_op: k32, end_bit: m, end_ha, end_hb, fix_cz: None,
                        });
                        if is_hmr && m != NO_BIT {
                            m_list.push(si);
                        }
                    }
                    if !m_list.is_empty() {
                        watch_m.insert(m.0, m_list);
                    }
                }
                let nv = if depth == 0 && !cc { 0 } else { polar_and(keff ^ P_ONE, val[t]).0 };
                set_v(t, nv, &mut val, &mut holders);
                if op.kind == K::Hmr && op.c_target != NO_BIT {
                    let b = op.c_target.0 as usize;
                    let r = fresh();
                    bits[b] = if keff == P_ONE { r } else { bits[b] ^ polar_and(keff, bits[b] ^ r).0 };
                }
            }
            K::BitInvert => { bits[op.c_target.0 as usize] ^= keff; }
            K::BitStore0 => {
                let b = op.c_target.0 as usize;
                bits[b] = if keff == P_ONE { 0 } else { polar_and(keff ^ P_ONE, bits[b]).0 };
            }
            K::BitStore1 => {
                let b = op.c_target.0 as usize;
                bits[b] = if keff == P_ONE { P_ONE } else { polar_and(keff ^ P_ONE, bits[b] ^ P_ONE).0 ^ P_ONE };
            }
            _ => {}
        }
    }
    assert_eq!(depth, 0);

    // Build concrete edits for each candidate site (matching cond_pass.rs:385-449!)
    struct BuiltSite {
        wire: u32,
        op: u32,
        end: u32,
        uses: Vec<(u32, u32)>,
        after: Vec<(u32, Vec<Op>)>,
        replace: Vec<(u32, Op)>,
        delete: Vec<u32>,
        saved_ccx: u64,
    }
    let mut next_bit = nb as u64;
    let mut taken: HashSet<u32> = HashSet::new();
    let mut built: Vec<BuiltSite> = Vec::new();

    for c in &cands {
        if taken.contains(&c.op) || taken.contains(&c.end_op) {
            continue;
        }
        let mut s = BuiltSite {
            wire: c.wire as u32,
            op: c.op,
            end: c.end_op,
            uses: Vec::new(),
            after: Vec::new(),
            replace: Vec::new(),
            delete: vec![c.op],
            saved_ccx: 1,
        };
        let mut need: Vec<(usize, BitId)> = Vec::new();

        for zr in &c.reads {
            if zr.ha.wire != NONE_U16 && zr.hb.wire != NONE_U16 {
                let fa = (vec![zr.ha.wire as u32], zr.ha.flip);
                let fb = (vec![zr.hb.wire as u32], zr.hb.flip);
                s.uses.push((zr.ha.wire as u32, zr.op));
                s.uses.push((zr.hb.wire as u32, zr.op));
                s.after.push((zr.op, phase_ops(&fa, &fb, zr.cc)));
            } else {
                need.push((zr.op as usize, zr.cc));
            }
        }

        let mut new_bit_used = false;
        match c.end_kind {
            EndKind::CancelCcx => {
                s.delete.push(c.end_op);
                s.saved_ccx += 1;
            }
            EndKind::CancelCx => {
                s.delete.push(c.end_op);
            }
            EndKind::Hmr => {
                if let Some(fcz) = c.fix_cz {
                    if !taken.contains(&fcz) {
                        s.delete.push(fcz);
                    } else if c.end_ha.wire != NONE_U16 && c.end_hb.wire != NONE_U16 {
                        let fa = (vec![c.end_ha.wire as u32], c.end_ha.flip);
                        let fb = (vec![c.end_hb.wire as u32], c.end_hb.flip);
                        s.uses.push((c.end_ha.wire as u32, c.end_op));
                        s.uses.push((c.end_hb.wire as u32, c.end_op));
                        s.after.push((c.end_op, phase_ops(&fa, &fb, c.end_bit)));
                    } else {
                        need.push((c.end_op as usize, c.end_bit));
                    }
                } else if c.end_ha.wire != NONE_U16 && c.end_hb.wire != NONE_U16 {
                    let fa = (vec![c.end_ha.wire as u32], c.end_ha.flip);
                    let fb = (vec![c.end_hb.wire as u32], c.end_hb.flip);
                    s.uses.push((c.end_ha.wire as u32, c.end_op));
                    s.uses.push((c.end_hb.wire as u32, c.end_op));
                    s.after.push((c.end_op, phase_ops(&fa, &fb, c.end_bit)));
                } else {
                    need.push((c.end_op as usize, c.end_bit));
                }
            }
            EndKind::Reset => {
                let f = BitId(next_bit);
                new_bit_used = true;
                let mut h = ops[c.end_op as usize];
                h.kind = K::Hmr;
                h.c_target = f;
                s.replace.push((c.end_op, h));
                if c.end_ha.wire != NONE_U16 && c.end_hb.wire != NONE_U16 {
                    let fa = (vec![c.end_ha.wire as u32], c.end_ha.flip);
                    let fb = (vec![c.end_hb.wire as u32], c.end_hb.flip);
                    s.uses.push((c.end_ha.wire as u32, c.end_op));
                    s.uses.push((c.end_hb.wire as u32, c.end_op));
                    s.after.push((c.end_op, phase_ops(&fa, &fb, f)));
                } else {
                    need.push((c.end_op as usize, f));
                }
            }
        }

        if !need.is_empty() {
            need.sort_unstable_by_key(|x| x.0);
            let at: Vec<usize> = need.iter().map(|x| x.0).collect();
            let o = ops[c.op as usize];
            let Some(fs) = forms_at_depth0(&ops, c.op as usize, [o.q_control1.0 as u32, o.q_control2.0 as u32], &at, c.wire as u32) else {
                continue;
            };
            for (idx_n, &(tpos, cc_b)) in need.iter().enumerate() {
                for &w in fs[idx_n][0].0.iter().chain(fs[idx_n][1].0.iter()) {
                    s.uses.push((w, tpos as u32));
                }
                s.after.push((tpos as u32, phase_ops(&fs[idx_n][0], &fs[idx_n][1], cc_b)));
            }
        }

        if new_bit_used { next_bit += 1; }
        for &d in &s.delete { taken.insert(d); }
        for &(r, _) in &s.replace { taken.insert(r); }
        built.push(s);
    }

    // Greedy mutual-non-interference overlap check:
    // accept site `s` iff (1) none of `s.uses` reads a wire while an already-accepted site modifies it,
    // AND (2) no already-accepted site's `uses` reads `s.wire` while `s` modifies it on `(s.op, s.end]`.
    let mut acc_iv: FxMap<u32, Vec<(u32, u32)>> = FxMap::default();
    let mut acc_uses: FxMap<u32, Vec<u32>> = FxMap::default();
    let mut delete: HashSet<u32> = HashSet::new();
    let mut replace: HashMap<u32, Op> = HashMap::new();
    let mut after: HashMap<u32, Vec<Op>> = HashMap::new();
    let (mut kept_sites, mut saved_t) = (0usize, 0u64);
    for s in built {
        let hit_fwd = s.uses.iter().any(|&(w, t)| {
            acc_iv.get(&w).is_some_and(|v| v.iter().any(|&(p, e)| p < t && t <= e))
        });
        if hit_fwd { continue; }
        let hit_bwd = acc_uses.get(&s.wire).is_some_and(|v| {
            v.iter().any(|&t| s.op < t && t <= s.end)
        });
        if hit_bwd { continue; }
        acc_iv.entry(s.wire).or_default().push((s.op, s.end));
        for &(w, t) in &s.uses {
            acc_uses.entry(w).or_default().push(t);
        }
        for d in s.delete { delete.insert(d); }
        for (k, r) in s.replace { replace.insert(k, r); }
        for (k, v) in s.after { after.entry(k).or_default().extend(v); }
        kept_sites += 1;
        saved_t += s.saved_ccx;
    }

    if kept_sites == 0 {
        eprintln!("FAST_COND_F sites=0 saved_ccx=0 wall={:.1}s", t0.elapsed().as_secs_f64());
        return ops;
    }

    let mut out = Vec::with_capacity(ops.len() + 2 * kept_sites);
    let mut k = 0usize;
    for chunk in into_chunks(ops).into_iter().rev() {
        for op in chunk {
            let k32 = k as u32;
            k += 1;
            if let Some(r) = replace.remove(&k32) {
                out.push(r);
            } else if !delete.contains(&k32) {
                out.push(op);
            }
            if let Some(v) = after.remove(&k32) {
                out.extend(v);
            }
        }
    }
    eprintln!("FAST_COND_F sites={kept_sites} saved_ccx={saved_t} cands={} wall={:.1}s", cands.len(), t0.elapsed().as_secs_f64());
    out
}

/// Fast `r` pass: measurement absorption before unconditional `Hmr`/`R` (following unconditional swaps
/// and conditional writes inside the suffix).
pub fn apply_r(ops: Vec<Op>) -> Vec<Op> {
    let t0 = std::time::Instant::now();
    let (nq64, nb64, _, _) = analyze_ops(ops.iter());
    let nq = nq64 as usize;
    let mut next_bit = nb64;

    let mut window: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut lo_w: Vec<u32> = vec![0; nq];
    let mut last_touch: Vec<u32> = vec![u32::MAX; nq];
    let mut depth_before: Vec<u8> = Vec::with_capacity(ops.len());
    let mut plan: Vec<(Vec<u32>, u32, u32)> = Vec::new();
    let mut depth = 0usize;

    for (k, o) in ops.iter().enumerate() {
        depth_before.push(depth.min(255) as u8);
        let cond = depth > 0 || o.c_condition != NO_BIT;
        let rd = |q: QubitId, window: &mut Vec<Vec<u32>>| {
            if q != NO_QUBIT { window[q.0 as usize].clear(); }
        };
        match o.kind {
            K::PushCondition => depth += 1,
            K::PopCondition => depth -= 1,
            K::X | K::CX | K::CCX => {
                if o.kind != K::X { rd(o.q_control1, &mut window); }
                if o.kind == K::CCX { rd(o.q_control2, &mut window); }
                let t = o.q_target.0 as usize;
                if window[t].is_empty() {
                    lo_w[t] = if last_touch[t] == u32::MAX { 0 } else { last_touch[t] + 1 };
                }
                window[t].push(k as u32);
            }
            K::CZ => { rd(o.q_control1, &mut window); rd(o.q_target, &mut window); }
            K::CCZ => { rd(o.q_control1, &mut window); rd(o.q_control2, &mut window); rd(o.q_target, &mut window); }
            K::Z => { rd(o.q_target, &mut window); }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                if !cond {
                    window.swap(a, b);
                    lo_w.swap(a, b);
                    for q in [a, b] {
                        if !window[q].is_empty() { window[q].push(k as u32); }
                    }
                } else {
                    rd(o.q_control1, &mut window);
                    rd(o.q_target, &mut window);
                }
            }
            K::Hmr | K::R => {
                let t = o.q_target.0 as usize;
                let w = std::mem::take(&mut window[t]);
                if !cond {
                    if let Some(first_ccx) = w.iter().position(|&j| ops[j as usize].kind == K::CCX) {
                        let mut found: Option<(usize, u32)> = None;
                        let mut i = first_ccx as isize;
                        while i >= 0 {
                            let iu = i as usize;
                            if ops[w[iu] as usize].kind != K::Swap {
                                let lo = if iu == 0 { lo_w[t] as usize } else { w[iu - 1] as usize + 1 };
                                let mut j = w[iu] as usize;
                                let mut ip = u32::MAX;
                                loop {
                                    if depth_before[j] == 0 { ip = j as u32; break; }
                                    if j <= lo { break; }
                                    j -= 1;
                                }
                                if ip != u32::MAX { found = Some((iu, ip)); break; }
                            }
                            i -= 1;
                        }
                        if let Some((iu, ip)) = found {
                            let writes: Vec<u32> = w[iu..].iter().copied().filter(|&j| ops[j as usize].kind != K::Swap).collect();
                            plan.push((writes, k as u32, ip));
                        }
                    }
                }
            }
            _ => {}
        }
        for q in [o.q_control1, o.q_control2, o.q_target] {
            if q != NO_QUBIT { last_touch[q.0 as usize] = k as u32; }
        }
    }

    if plan.is_empty() {
        eprintln!("FAST_COND_R windows=0 saved_ccx=0 wall={:.1}s", t0.elapsed().as_secs_f64());
        return ops;
    }

    let mut before: HashMap<u32, Vec<Op>> = HashMap::new();
    let mut replace: HashMap<u32, Vec<Op>> = HashMap::new();
    let mut nccx = 0usize;

    for (writes, end_op, ip) in &plan {
        let t0_q = ops[writes[0] as usize].q_target;
        let f = BitId(next_bit);
        next_bit += 1;
        let mut hm = Op::empty();
        hm.kind = K::Hmr;
        hm.q_target = t0_q;
        hm.c_target = f;
        before.entry(*ip).or_default().push(hm);

        for &j in writes {
            let x = ops[j as usize];
            let mut p = match x.kind {
                K::X => mk_op(K::Neg, u32::MAX, u32::MAX, NO_BIT),
                K::CX => mk_op(K::Z, x.q_control1.0 as u32, u32::MAX, NO_BIT),
                K::CCX => { nccx += 1; mk_op(K::CZ, x.q_control2.0 as u32, x.q_control1.0 as u32, NO_BIT) }
                _ => unreachable!(),
            };
            let v = if x.c_condition == NO_BIT {
                p.c_condition = f;
                vec![p]
            } else {
                p.c_condition = x.c_condition;
                let mut push = Op::empty(); push.kind = K::PushCondition; push.c_condition = f;
                let mut pop = Op::empty(); pop.kind = K::PopCondition;
                vec![push, p, pop]
            };
            replace.insert(j, v);
        }

        let eo = ops[*end_op as usize];
        if eo.kind == K::Hmr {
            let mut bs0 = Op::empty(); bs0.kind = K::BitStore0; bs0.c_target = eo.c_target;
            let mut bi = Op::empty(); bi.kind = K::BitInvert; bi.c_target = eo.c_target; bi.c_condition = f;
            replace.insert(*end_op, vec![bs0, bi]);
        } else {
            // Reset end: wire is already |0> after moved Hmr (carried through any swaps)!
            replace.insert(*end_op, Vec::new());
        }
    }

    let mut out = Vec::with_capacity(ops.len() + 2 * plan.len());
    let mut k = 0usize;
    for chunk in into_chunks(ops).into_iter().rev() {
        for op in chunk {
            let k32 = k as u32;
            k += 1;
            if let Some(v) = before.remove(&k32) { out.extend(v); }
            if let Some(v) = replace.remove(&k32) { out.extend(v); } else { out.push(op); }
        }
    }
    eprintln!("FAST_COND_R windows={} saved_ccx={nccx} wall={:.1}s", plan.len(), t0.elapsed().as_secs_f64());
    out
}

/// Early `Hmr` hoisting (`HOIST_HMR`): moves EVERY unconditional depth-0 `Hmr`/`R` back to the
/// earliest depth-0 position after the wire's last read (converting any intervening unread X/CX/CCX
/// writes to measurement-conditioned phases, like `apply_r`, AND reclaiming dead-wait intervals
/// where a wire sat untouched before `Hmr` as clean `|0>` idle-wire capacity for `super_hold_ctx`!).
/// Recycles classical scratch bits via a min-heap pool so `nb` barely grows.
pub fn apply_hoist_hmr(ops: Vec<Op>) -> Vec<Op> {
    let t0 = std::time::Instant::now();
    let (nq64, nb64, _, _) = analyze_ops(ops.iter());
    let nq = nq64 as usize;
    let min_gap: u32 = std::env::var("HOIST_MIN_GAP").ok().and_then(|s| s.parse().ok()).unwrap_or(2);

    let mut window: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut lo_w: Vec<u32> = vec![0; nq];
    let mut last_touch: Vec<u32> = vec![u32::MAX; nq];
    let mut last_was_zero: Vec<bool> = vec![true; nq]; // wire already known |0> at last_touch
    // Follow pure dead-wait content through unconditional swaps: (last_real_touch, origin_wire, first_swap_op)
    let mut dead_orig: Vec<(u32, QubitId, u32)> = (0..nq).map(|q| (u32::MAX, QubitId(q as u64), u32::MAX)).collect();
    let mut depth_before: Vec<u8> = Vec::with_capacity(ops.len());
    // (writes, end_op, ip, t0_wire)
    let mut plan: Vec<(Vec<u32>, u32, u32, QubitId)> = Vec::new();
    let mut depth = 0usize;

    for (k, o) in ops.iter().enumerate() {
        depth_before.push(depth.min(255) as u8);
        let cond = depth > 0 || o.c_condition != NO_BIT;
        let rd = |q: QubitId, window: &mut Vec<Vec<u32>>| {
            if q != NO_QUBIT { window[q.0 as usize].clear(); }
        };
        match o.kind {
            K::PushCondition => depth += 1,
            K::PopCondition => depth -= 1,
            K::AppendToRegister => {
                if o.q_target != NO_QUBIT { last_was_zero[o.q_target.0 as usize] = false; }
            }
            K::X | K::CX | K::CCX => {
                if o.kind != K::X { rd(o.q_control1, &mut window); }
                if o.kind == K::CCX { rd(o.q_control2, &mut window); }
                let t = o.q_target.0 as usize;
                if window[t].is_empty() {
                    lo_w[t] = if last_touch[t] == u32::MAX { 0 } else { last_touch[t] + 1 };
                }
                window[t].push(k as u32);
                last_was_zero[t] = false;
            }
            K::CZ => { rd(o.q_control1, &mut window); rd(o.q_target, &mut window); }
            K::CCZ => { rd(o.q_control1, &mut window); rd(o.q_control2, &mut window); rd(o.q_target, &mut window); }
            K::Z => { rd(o.q_target, &mut window); }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                if !cond {
                    window.swap(a, b);
                    lo_w.swap(a, b);
                    last_was_zero.swap(a, b);
                    dead_orig.swap(a, b);
                    for q in [a, b] {
                        if !window[q].is_empty() { window[q].push(k as u32); }
                        if dead_orig[q].2 == u32::MAX { dead_orig[q].2 = k as u32; }
                    }
                } else {
                    rd(o.q_control1, &mut window);
                    rd(o.q_target, &mut window);
                    last_was_zero[a] = false;
                    last_was_zero[b] = false;
                }
            }
            K::Hmr | K::R => {
                let t = o.q_target.0 as usize;
                let w = std::mem::take(&mut window[t]);
                if !cond {
                    if !w.is_empty() {
                        // Find earliest depth-0 ip >= lo_w[t] up to first non-swap write w[0]
                        let first_wr = w.iter().position(|&j| ops[j as usize].kind != K::Swap);
                        if let Some(fi) = first_wr {
                            let lo = if fi == 0 { lo_w[t] as usize } else { w[fi - 1] as usize + 1 };
                            let hi = w[fi] as usize;
                            let mut ip = u32::MAX;
                            for j in lo..=hi {
                                if depth_before[j] == 0 { ip = j as u32; break; }
                            }
                            if ip != u32::MAX {
                                let writes: Vec<u32> = w[fi..].iter().copied().filter(|&j| ops[j as usize].kind != K::Swap).collect();
                                let has_ccx = writes.iter().any(|&j| ops[j as usize].kind == K::CCX);
                                if has_ccx || (k as u32).saturating_sub(ip) >= min_gap {
                                    let t0_q = ops[writes[0] as usize].q_target;
                                    plan.push((writes, k as u32, ip, t0_q));
                                }
                            }
                        }
                    } else if !last_was_zero[t] {
                        // Pure dead-wait hoist (follows unconditional swaps via dead_orig!)
                        let (lo_op, orig_q, first_sw) = dead_orig[t];
                        let mut hoisted = false;
                        if lo_op != u32::MAX {
                            let lo = (lo_op + 1) as usize;
                            let hi = (first_sw as usize).min(k);
                            if lo < hi {
                                let mut ip = u32::MAX;
                                for j in lo..hi {
                                    if depth_before[j] == 0 { ip = j as u32; break; }
                                }
                                if ip != u32::MAX && (k as u32) - ip >= min_gap {
                                    plan.push((Vec::new(), k as u32, ip, orig_q));
                                    hoisted = true;
                                }
                            }
                        }
                        if !hoisted && last_touch[t] != u32::MAX {
                            let lo = (last_touch[t] + 1) as usize;
                            if lo < k {
                                let mut ip = u32::MAX;
                                for j in lo..k {
                                    if depth_before[j] == 0 { ip = j as u32; break; }
                                }
                                if ip != u32::MAX && (k as u32) - ip >= min_gap {
                                    plan.push((Vec::new(), k as u32, ip, o.q_target));
                                }
                            }
                        }
                    }
                    last_was_zero[t] = true;
                } else {
                    last_was_zero[t] = false;
                }
            }
            _ => {}
        }
        let is_uncond_swap = o.kind == K::Swap && !cond;
        for q in [o.q_control1, o.q_control2, o.q_target] {
            if q != NO_QUBIT {
                let qu = q.0 as usize;
                last_touch[qu] = k as u32;
                if !is_uncond_swap {
                    dead_orig[qu] = (k as u32, q, u32::MAX);
                }
            }
        }
    }

    if plan.is_empty() {
        eprintln!("HOIST_HMR hoisted=0 saved_ccx=0 reclaimed_ops=0 bits_added=0 wall={:.1}s", t0.elapsed().as_secs_f64());
        return ops;
    }

    // Sort plan by insertion point `ip` so we can recycle scratch classical bits via a min-heap!
    plan.sort_unstable_by_key(|p| (p.2, p.1));
    let mut next_bit = nb64;
    let mut free_bits: Vec<u64> = Vec::new();
    let mut active: std::collections::BinaryHeap<std::cmp::Reverse<(u32, u64)>> = std::collections::BinaryHeap::new();

    let mut before: HashMap<u32, Vec<Op>> = HashMap::new();
    let mut replace: HashMap<u32, Vec<Op>> = HashMap::new();
    let mut nccx = 0usize;
    let mut reclaimed_ops = 0u64;

    for (writes, end_op, ip, t0_q) in &plan {
        while let Some(&std::cmp::Reverse((e_done, b))) = active.peek() {
            if e_done < *ip {
                active.pop();
                free_bits.push(b);
            } else {
                break;
            }
        }
        let bit_id = match free_bits.pop() {
            Some(b) => b,
            None => { let b = next_bit; next_bit += 1; b }
        };
        active.push(std::cmp::Reverse((*end_op, bit_id)));
        let f = BitId(bit_id);
        reclaimed_ops += (*end_op - *ip) as u64;

        let mut hm = Op::empty();
        hm.kind = K::Hmr;
        hm.q_target = *t0_q;
        hm.c_target = f;
        before.entry(*ip).or_default().push(hm);

        for &j in writes {
            let x = ops[j as usize];
            let mut p = match x.kind {
                K::X => mk_op(K::Neg, u32::MAX, u32::MAX, NO_BIT),
                K::CX => mk_op(K::Z, x.q_control1.0 as u32, u32::MAX, NO_BIT),
                K::CCX => { nccx += 1; mk_op(K::CZ, x.q_control2.0 as u32, x.q_control1.0 as u32, NO_BIT) }
                _ => unreachable!(),
            };
            let v = if x.c_condition == NO_BIT {
                p.c_condition = f;
                vec![p]
            } else {
                p.c_condition = x.c_condition;
                let mut push = Op::empty(); push.kind = K::PushCondition; push.c_condition = f;
                let mut pop = Op::empty(); pop.kind = K::PopCondition;
                vec![push, p, pop]
            };
            replace.insert(j, v);
        }

        let eo = ops[*end_op as usize];
        if eo.kind == K::Hmr {
            let mut bs0 = Op::empty(); bs0.kind = K::BitStore0; bs0.c_target = eo.c_target;
            let mut bi = Op::empty(); bi.kind = K::BitInvert; bi.c_target = eo.c_target; bi.c_condition = f;
            replace.insert(*end_op, vec![bs0, bi]);
        } else {
            replace.insert(*end_op, Vec::new());
        }
    }

    let mut out = Vec::with_capacity(ops.len() + 2 * plan.len());
    let mut k = 0usize;
    for chunk in into_chunks(ops).into_iter().rev() {
        for op in chunk {
            let k32 = k as u32;
            k += 1;
            if let Some(v) = before.remove(&k32) { out.extend(v); }
            if let Some(v) = replace.remove(&k32) { out.extend(v); } else { out.push(op); }
        }
    }
    eprintln!(
        "HOIST_HMR hoisted={} saved_ccx={nccx} reclaimed_ops={reclaimed_ops} bits_added={} wall={:.1}s",
        plan.len(), next_bit - nb64, t0.elapsed().as_secs_f64()
    );
    out
}

/// Symbolic Shared-Control Same-Target Factoring (`SYM_FACTOR`):
/// Finds depth-0 unconditional `CCX(a_i, b_i -> t)` and `CCX(a_j, b_j -> t)` with `t` unread
/// (only X-type writes into `t`) on `(i, j)` and `(val_i[a_i] & P_MASK) == (val_j[a_j] & P_MASK)`:
/// - Same polarity:    `(A & B) ^ (A & C)   = A & (B ^ C)`          (-1 T, or -2 T if B==C or B==!C)
/// - Flipped polarity: `(A & B) ^ (!A & C)  = C ^ (A & (B ^ C))`    (-1 T, or -2 T if B==C or B==!C)
/// Rewrites at `j` (moving `i` forward using any live wire holding `B` at `j`) or at `i` (moving `j`
/// backward using any live wire holding `C` at `i`), with zero donors, zero measurements, zero extra qubits.
pub fn apply_sym_factor(ops: Vec<Op>) -> Vec<Op> {
    let t0 = std::time::Instant::now();
    let (nq64, nb64, _, regs) = analyze_ops(ops.iter());
    let (nq, nb) = (nq64 as usize, nb64 as usize);
    let mut is_in_q = vec![false; nq];
    let mut is_in_b = vec![false; nb];
    for r in regs {
        for s in r {
            match s {
                QubitOrBit::Qubit(q) => is_in_q[q.0 as usize] = true,
                QubitOrBit::Bit(b) => is_in_b[b.0 as usize] = true,
            }
        }
    }
    let mut fctr: u128 = 1;
    let mut fresh = || -> u128 {
        fctr += 1;
        let h = mix128(fctr ^ 0x6a09_e667_f3bc_c908_bb67_ae85_84ca_a73b) & P_MASK;
        if h == 0 { 2 } else { h }
    };
    let mut val = vec![0u128; nq];
    let mut holders: FxMap<u128, Vec<u16>> = FxMap::default();
    let set_v = |q: usize, nv: u128, val: &mut Vec<u128>, holders: &mut FxMap<u128, Vec<u16>>| {
        let ov = val[q];
        if ov == nv { return; }
        let ob = ov & P_MASK;
        if ob != 0 {
            if let Some(ws) = holders.get_mut(&ob) {
                if let Some(p) = ws.iter().position(|&x| x as usize == q) { ws.swap_remove(p); }
                if ws.is_empty() { holders.remove(&ob); }
            }
        }
        let nbv = nv & P_MASK;
        if nbv != 0 { holders.entry(nbv).or_default().push(q as u16); }
        val[q] = nv;
    };
    for q in 0..nq { if is_in_q[q] { set_v(q, fresh(), &mut val, &mut holders); } }
    let mut bits = vec![0u128; nb + 1];
    for b in 0..nb { if is_in_b[b] { bits[b] = fresh(); } }
    let mut kbase: u128 = P_ONE;
    let mut kstack: Vec<u128> = Vec::new();
    let mut depth = 0usize;

    #[derive(Clone, Copy)]
    struct OpenCcx {
        op: u32,
        a: u16,
        b: u16,
        va: u128,
        vb: u128,
    }
    #[derive(Clone, Copy)]
    enum SfKind {
        /// Both cancel completely (-2 T)
        CancelBoth,
        /// Replace anchor with CX(c -> t) [+ X(t)], delete other (-2 T)
        SingleCx { c: u16, xfix: bool },
        /// Replace anchor with X(t); CX(a -> t); CX(b -> t), delete other (-2 T)
        XorTwo { a: u16, b: u16, xfix: bool },
        /// At anchor CCX(sa, sb -> t): [if flip: CX(w->t); if wflip: X(t)]; CX(w->sb); [if wflip: X(sb)]; CCX(sa,sb->t); [if wflip: X(sb)]; CX(w->sb)
        Factor { sa: u16, sb: u16, w: u16, flip: bool, wflip: bool },
    }
    #[derive(Clone, Copy)]
    struct SfCand {
        i: u32,
        j: u32,
        t: u16,
        anchor: u32, // either i or j
        del: u32,    // the other one
        kind: SfKind,
        saved: u64,
    }

    let mut open: Vec<Vec<OpenCcx>> = (0..nq).map(|_| Vec::new()).collect();
    let mut last_write: Vec<u32> = vec![0; nq]; // op index + 1 of last write to wire q (0 = never written)
    let mut used: HashSet<u32> = HashSet::new();
    let mut cands: Vec<SfCand> = Vec::new();

    // Helper: find a live wire holding `want` (up to complement) disjoint from `forbid`
    let find_wit = |want: u128, forbid: [usize; 3], val: &[u128], holders: &FxMap<u128, Vec<u16>>| -> Option<(u16, bool)> {
        let wb = want & P_MASK;
        if wb == 0 { return None; }
        let ws = holders.get(&wb)?;
        let &w = ws.iter().find(|&&w| {
            let wu = w as usize;
            wu != forbid[0] && wu != forbid[1] && wu != forbid[2]
        })?;
        Some((w, (val[w as usize] >> 127) != (want >> 127)))
    };

    for (idx, op) in ops.iter().enumerate() {
        let k32 = idx as u32;
        match op.kind {
            K::PushCondition => { depth += 1; kstack.push(kbase); kbase = polar_and(kbase, bits[op.c_condition.0 as usize]).0; continue; }
            K::PopCondition => { depth -= 1; kbase = kstack.pop().unwrap(); continue; }
            _ => {}
        }
        let cc = op.c_condition != NO_BIT;
        let keff = if cc { polar_and(kbase, bits[op.c_condition.0 as usize]).0 } else { kbase };

        // Clear open lists on any non-X touch!
        match op.kind {
            K::CX => { open[op.q_control1.0 as usize].clear(); }
            K::CCX => {
                open[op.q_control1.0 as usize].clear();
                open[op.q_control2.0 as usize].clear();
            }
            K::Z => { open[op.q_target.0 as usize].clear(); }
            K::CZ => { open[op.q_control1.0 as usize].clear(); open[op.q_target.0 as usize].clear(); }
            K::CCZ => {
                open[op.q_control1.0 as usize].clear();
                open[op.q_control2.0 as usize].clear();
                open[op.q_target.0 as usize].clear();
            }
            K::Swap => { open[op.q_control1.0 as usize].clear(); open[op.q_target.0 as usize].clear(); }
            K::Hmr | K::R => { open[op.q_target.0 as usize].clear(); }
            _ => {}
        }

        match op.kind {
            K::CCX => {
                let (a, b, t) = (op.q_control1.0 as usize, op.q_control2.0 as usize, op.q_target.0 as usize);
                let (va, vb) = (val[a], val[b]);
                let (p, core) = polar_and(va, vb);
                if depth == 0 && !cc && core != 0 {
                    // Check open[t] for a shared control value (exact or complemented!)
                    let mut matched_pos: Option<usize> = None;
                    let mut cand_out: Option<SfCand> = None;
                    for (pos, oc) in open[t].iter().enumerate().rev() {
                        if used.contains(&oc.op) { continue; }
                        // Try all 4 pairings of (shared_i, other_i) vs (shared_j, other_j)
                        let pairings = [
                            (oc.a, oc.va, oc.b, oc.vb, a as u16, va, b as u16, vb),
                            (oc.a, oc.va, oc.b, oc.vb, b as u16, vb, a as u16, va),
                            (oc.b, oc.vb, oc.a, oc.va, a as u16, va, b as u16, vb),
                            (oc.b, oc.vb, oc.a, oc.va, b as u16, vb, a as u16, va),
                        ];
                        for (sai, svai, sbi, svbi, saj, svaj, sbj, svbj) in pairings {
                            if (svai & P_MASK) != (svaj & P_MASK) || (svai & P_MASK) == 0 { continue; }
                            let flip = (svai >> 127) != (svaj >> 127);
                            // Case 1: B == C or B == !C (-2 T, no witness needed! Anchor at j since saj/sbj live at j!)
                            if (svbi & P_MASK) == (svbj & P_MASK) {
                                let bflip = (svbi >> 127) != (svbj >> 127);
                                let kind = match (flip, bflip) {
                                    (false, false) => SfKind::CancelBoth,
                                    (false, true) => SfKind::SingleCx { c: saj, xfix: false }, // A & (B ^ !B) = A
                                    (true, false) => SfKind::SingleCx { c: sbj, xfix: false }, // (A & B) ^ (!A & B) = B
                                    (true, true) => SfKind::XorTwo { a: saj, b: sbj, xfix: true }, // (A & !C) ^ (!A & C) = A ^ C? Wait: check below!
                                };
                                // Exact check for (true, true): svai = !svaj, svbi = !svbj =>
                                // (!Aj & !Bj) ^ (Aj & Bj) = 1 ^ Aj ^ Bj (xfix=true!). Exact!
                                // Check for (false, true): (Aj & !Bj) ^ (Aj & Bj) = Aj (SingleCx saj, xfix=false!). Exact!
                                // Check for (true, false): (!Aj & Bj) ^ (Aj & Bj) = Bj (SingleCx sbj, xfix=false!). Exact!
                                // Check for (false, false): (Aj & Bj) ^ (Aj & Bj) = 0 (CancelBoth!). Exact!
                                let _ = (sai, sbi);
                                cand_out = Some(SfCand { i: oc.op, j: k32, t: t as u16, anchor: k32, del: oc.op, kind, saved: 2 });
                                matched_pos = Some(pos);
                                break;
                            }
                            // Case 2a: Move i FORWARD to j using a live wire `w` at j holding `svbi`!
                            if let Some((w, wflip)) = find_wit(svbi, [t, saj as usize, sbj as usize], &val, &holders) {
                                // At j: we want (svai & svbi) ^ (svaj & svbj).
                                // Let A = svaj (wire saj), C = svbj (wire sbj), B = svbi = val[w] ^ wflip.
                                // If !flip (svai == A): (A & B) ^ (A & C) = A & (B ^ C)
                                // If flip  (svai == !A): (!A & B) ^ (A & C) = B ^ (A & (B ^ C))!
                                cand_out = Some(SfCand {
                                    i: oc.op, j: k32, t: t as u16, anchor: k32, del: oc.op,
                                    kind: SfKind::Factor { sa: saj, sb: sbj, w, flip, wflip },
                                    saved: 1,
                                });
                                matched_pos = Some(pos);
                                break;
                            }
                            // Case 2b (Direction 1): Move j BACK to i if physical wire `sbj` was UNWRITTEN
                            // over [oc.op .. k32) (so at oc.op, wire `sbj` already held `svbj` identically)!
                            if last_write[sbj as usize] <= oc.op
                                && sbj != t as u16
                                && sbj != sai
                                && sbj != sbi
                            {
                                // At i: A = svai (wire sai), B = svbi (wire sbi), C = svbj (wire sbj, wflip=false).
                                // If !flip (svaj == A):  (A & B) ^ (A & C)  = A & (B ^ C)
                                // If flip  (svaj == !A): (A & B) ^ (!A & C) = C ^ (A & (B ^ C))!
                                cand_out = Some(SfCand {
                                    i: oc.op, j: k32, t: t as u16, anchor: oc.op, del: k32,
                                    kind: SfKind::Factor { sa: sai, sb: sbi, w: sbj, flip, wflip: false },
                                    saved: 1,
                                });
                                matched_pos = Some(pos);
                                break;
                            }
                        }
                        if matched_pos.is_some() { break; }
                    }
                    if let (Some(pos), Some(cd)) = (matched_pos, cand_out) {
                        open[t].remove(pos);
                        used.insert(cd.i);
                        used.insert(cd.j);
                        cands.push(cd);
                    } else {
                        if open[t].len() >= 64 { open[t].remove(0); }
                        open[t].push(OpenCcx { op: k32, a: a as u16, b: b as u16, va, vb });
                    }
                }
                let delta = if keff == P_ONE { p } else { polar_and(keff, p).0 };
                set_v(t, val[t] ^ delta, &mut val, &mut holders);
                last_write[t] = k32 + 1;
            }
            K::CX => {
                let (c, t) = (op.q_control1.0 as usize, op.q_target.0 as usize);
                let d = if keff == P_ONE { val[c] } else { polar_and(keff, val[c]).0 };
                set_v(t, val[t] ^ d, &mut val, &mut holders);
                last_write[t] = k32 + 1;
            }
            K::X => {
                let t = op.q_target.0 as usize;
                set_v(t, val[t] ^ keff, &mut val, &mut holders);
                last_write[t] = k32 + 1;
            }
            K::Swap => {
                let (a, b) = (op.q_control1.0 as usize, op.q_target.0 as usize);
                let d = if keff == P_ONE { val[a] ^ val[b] } else { polar_and(keff, val[a] ^ val[b]).0 };
                let (na, nbv) = (val[a] ^ d, val[b] ^ d);
                set_v(a, na, &mut val, &mut holders);
                set_v(b, nbv, &mut val, &mut holders);
                last_write[a] = k32 + 1;
                last_write[b] = k32 + 1;
            }
            K::Hmr | K::R => {
                let t = op.q_target.0 as usize;
                let nv = if depth == 0 && !cc { 0 } else { polar_and(keff ^ P_ONE, val[t]).0 };
                set_v(t, nv, &mut val, &mut holders);
                last_write[t] = k32 + 1;
                if op.kind == K::Hmr && op.c_target != NO_BIT {
                    let b = op.c_target.0 as usize;
                    let r = fresh();
                    bits[b] = if keff == P_ONE { r } else { bits[b] ^ polar_and(keff, bits[b] ^ r).0 };
                }
            }
            K::BitInvert => { bits[op.c_target.0 as usize] ^= keff; }
            K::BitStore0 => { let b = op.c_target.0 as usize; bits[b] = if keff == P_ONE { 0 } else { polar_and(keff ^ P_ONE, bits[b]).0 }; }
            K::BitStore1 => { let b = op.c_target.0 as usize; bits[b] = if keff == P_ONE { P_ONE } else { polar_and(keff ^ P_ONE, bits[b] ^ P_ONE).0 ^ P_ONE }; }
            _ => {}
        }
    }
    assert_eq!(depth, 0);

    // Conservative interval-overlap check: reject any cand whose anchor reads a wire modified by another cand over (i, j]
    let mut iv: FxMap<u16, Vec<(u32, u32)>> = FxMap::default();
    for c in &cands { iv.entry(c.t).or_default().push((c.i, c.j)); }
    let mut del_set: HashSet<u32> = HashSet::new();
    let mut rep_map: HashMap<u32, Vec<Op>> = HashMap::new();
    let (mut kept, mut saved_t, mut n_flip, mut n_2t) = (0usize, 0u64, 0usize, 0usize);

    let overlaps = |w: u16, pos: u32, iv: &FxMap<u16, Vec<(u32, u32)>>| -> bool {
        iv.get(&w).is_some_and(|v| v.iter().any(|&(lo, hi)| lo <= pos && pos <= hi))
    };

    for c in cands {
        let bad = match c.kind {
            SfKind::CancelBoth => false,
            SfKind::SingleCx { c: cw, .. } => overlaps(cw, c.anchor, &iv),
            SfKind::XorTwo { a, b, .. } => overlaps(a, c.anchor, &iv) || overlaps(b, c.anchor, &iv),
            SfKind::Factor { sa, sb, w, .. } => {
                overlaps(sa, c.anchor, &iv) || overlaps(sb, c.anchor, &iv) || overlaps(w, c.anchor, &iv)
            }
        };
        if bad { continue; }
        del_set.insert(c.del);
        let t = c.t as u32;
        let repl = match c.kind {
            SfKind::CancelBoth => { n_2t += 1; Vec::new() }
            SfKind::SingleCx { c: cw, xfix } => {
                n_2t += 1;
                let mut v = vec![mk_op(K::CX, t, cw as u32, NO_BIT)];
                if xfix { v.push(mk_op(K::X, t, u32::MAX, NO_BIT)); }
                v
            }
            SfKind::XorTwo { a, b, xfix } => {
                n_2t += 1;
                let mut v = Vec::with_capacity(3);
                if xfix { v.push(mk_op(K::X, t, u32::MAX, NO_BIT)); }
                v.push(mk_op(K::CX, t, a as u32, NO_BIT));
                v.push(mk_op(K::CX, t, b as u32, NO_BIT));
                v
            }
            SfKind::Factor { sa, sb, w, flip, wflip } => {
                if flip { n_flip += 1; }
                let mut v = Vec::with_capacity(7);
                if flip {
                    v.push(mk_op(K::CX, t, w as u32, NO_BIT));
                    if wflip { v.push(mk_op(K::X, t, u32::MAX, NO_BIT)); }
                }
                v.push(mk_op(K::CX, sb as u32, w as u32, NO_BIT));
                if wflip { v.push(mk_op(K::X, sb as u32, u32::MAX, NO_BIT)); }
                let mut ccx_op = Op::empty();
                ccx_op.kind = K::CCX;
                ccx_op.q_control1 = QubitId(sa as u64);
                ccx_op.q_control2 = QubitId(sb as u64);
                ccx_op.q_target = QubitId(t as u64);
                v.push(ccx_op);
                if wflip { v.push(mk_op(K::X, sb as u32, u32::MAX, NO_BIT)); }
                v.push(mk_op(K::CX, sb as u32, w as u32, NO_BIT));
                v
            }
        };
        rep_map.insert(c.anchor, repl);
        kept += 1;
        saved_t += c.saved;
    }

    if kept == 0 {
        eprintln!("SYM_FACTOR pairs=0 saved_ccx=0 wall={:.1}s", t0.elapsed().as_secs_f64());
        return ops;
    }
    let mut out = Vec::with_capacity(ops.len() + 4 * kept);
    let mut k = 0usize;
    for chunk in into_chunks(ops).into_iter().rev() {
        for op in chunk {
            let k32 = k as u32;
            k += 1;
            if del_set.contains(&k32) { continue; }
            if let Some(v) = rep_map.remove(&k32) { out.extend(v); } else { out.push(op); }
        }
    }
    eprintln!(
        "SYM_FACTOR pairs={kept} saved_ccx={saved_t} polar_mux={n_flip} double_cancel={n_2t} wall={:.1}s",
        t0.elapsed().as_secs_f64()
    );
    out
}

/// Run `apply_f` to fixpoint (up to `max_rounds`, stopping once a round saves `< min_saved` CCXs)
/// so multi-layer dead AND trees peel completely in 0 idle wires without wasting passes on tiny tails.
pub fn apply_f_fixpoint(mut ops: Vec<Op>, max_rounds: usize, min_saved: usize) -> Vec<Op> {
    for _ in 0..max_rounds {
        let before = ops.iter().filter(|o| o.kind == K::CCX || o.kind == K::CCZ).count();
        ops = apply_f(ops);
        let after = ops.iter().filter(|o| o.kind == K::CCX || o.kind == K::CCZ).count();
        if before.saturating_sub(after) < min_saved { break; }
    }
    ops
}

/// Paired `Hmr + CZ` early hoisting (`HOIST_HMR_PAIRED`):
/// Moves adjacent depth-0 unconditional `Hmr(w -> m); CZ(a, b, cc=m)` (where `m` is dead after `k+1`
/// and not an ABI register bit) TOGETHER back to the earliest depth-0 position `ip` after the last
/// touch of `w` and the last writes of `a` and `b`.
/// Uses ONE single scratch classical bit `f = nb` for all hoisted pairs (written at `ip`, consumed at
/// `ip+1`, immediately dead at `ip+2`), preserving adjacent `Hmr+CZ` for `InPlace` holds while
/// reclaiming tens of millions of idle wire-ops BEFORE Round 1 EDF!
pub fn apply_hoist_hmr_paired(ops: Vec<Op>) -> Vec<Op> {
    let t0 = std::time::Instant::now();
    let (nq64, nb64, _, regs) = analyze_ops(ops.iter());
    let (nq, nb) = (nq64 as usize, nb64 as usize);
    let mut is_reg_b = vec![false; nb];
    let mut is_in_q = vec![false; nq];
    for r in regs {
        for s in r {
            match s {
                QubitOrBit::Bit(b) => is_reg_b[b.0 as usize] = true,
                QubitOrBit::Qubit(q) => is_in_q[q.0 as usize] = true,
            }
        }
    }
    let min_gap: u32 = std::env::var("HOIST_PAIRED_MIN_GAP").ok().and_then(|s| s.parse().ok()).unwrap_or(2);

    // Track per-bit deadness: scan forward; whenever a candidate `(k, ip, w, a, b, m)` is recorded,
    // keep `pending_m[m] = Some(cand_idx)` until `m` is next read (invalidates!) or overwritten (confirms!).
    struct PairCand {
        k: u32,
        ip: u32,
        w: u16,
        a: u16,
        b: u16,
        alive: bool,
    }
    let mut cands: Vec<PairCand> = Vec::new();
    let mut pending_m: Vec<Option<usize>> = vec![None; nb];
    let mut last_touch: Vec<u32> = vec![u32::MAX; nq];
    let mut last_write: Vec<u32> = vec![u32::MAX; nq];
    let mut last_was_zero: Vec<bool> = (0..nq).map(|q| !is_in_q[q]).collect();
    let mut depth_before: Vec<u8> = Vec::with_capacity(ops.len());
    let mut depth = 0usize;
    let n = ops.len();
    let mut skip_next_bit_check = false;

    for k in 0..n {
        let o = &ops[k];
        depth_before.push(depth.min(255) as u8);
        let cond = depth > 0 || o.c_condition != NO_BIT;

        // Classical bit liveness check for pending paired hoists
        if !skip_next_bit_check {
            if o.c_condition != NO_BIT {
                let b = o.c_condition.0 as usize;
                if let Some(ci) = pending_m[b].take() {
                    cands[ci].alive = false;
                }
            }
            match o.kind {
                K::BitInvert => {
                    let b = o.c_target.0 as usize;
                    if let Some(ci) = pending_m[b].take() {
                        cands[ci].alive = false;
                    }
                }
                K::Hmr | K::BitStore0 | K::BitStore1 if !cond => {
                    if o.c_target != NO_BIT {
                        pending_m[o.c_target.0 as usize] = None;
                    }
                }
                K::Hmr | K::BitStore0 | K::BitStore1 => {
                    if o.c_target != NO_BIT {
                        if let Some(ci) = pending_m[o.c_target.0 as usize].take() {
                            cands[ci].alive = false;
                        }
                    }
                }
                _ => {}
            }
        }
        skip_next_bit_check = false;

        match o.kind {
            K::PushCondition => { depth += 1; continue; }
            K::PopCondition => { depth -= 1; continue; }
            _ => {}
        }

        // Check for adjacent depth-0 unconditional Hmr(w -> m); CZ(a, b, cc=m)
        if o.kind == K::Hmr && !cond && o.c_target != NO_BIT && k + 1 < n {
            let w = o.q_target.0 as usize;
            let m = o.c_target.0 as usize;
            let o2 = &ops[k + 1];
            if !last_was_zero[w]
                && !is_reg_b[m]
                && o2.kind == K::CZ
                && o2.c_condition == o.c_target
                && o2.q_control1 != o.q_target
                && o2.q_target != o.q_target
            {
                let a = o2.q_control1.0 as usize;
                let b = o2.q_target.0 as usize;
                let lo_w = if last_touch[w] == u32::MAX { 0 } else { last_touch[w] + 1 };
                let lo_a = if last_write[a] == u32::MAX { 0 } else { last_write[a] + 1 };
                let lo_b = if last_write[b] == u32::MAX { 0 } else { last_write[b] + 1 };
                let lo = lo_w.max(lo_a).max(lo_b) as usize;
                if lo + (min_gap as usize) <= k {
                    let mut ip = u32::MAX;
                    for j in lo..k {
                        if depth_before[j] == 0 { ip = j as u32; break; }
                    }
                    if ip != u32::MAX && (k as u32) - ip >= min_gap {
                        let ci = cands.len();
                        cands.push(PairCand {
                            k: k as u32, ip, w: w as u16, a: a as u16, b: b as u16, alive: true,
                        });
                        pending_m[m] = Some(ci);
                        skip_next_bit_check = true; // o2 (k+1) is our own CZ reading m!
                    }
                }
            }
        }

        // Update wire touch / write / zero status
        for q in [o.q_control1, o.q_control2, o.q_target] {
            if q != NO_QUBIT {
                last_touch[q.0 as usize] = k as u32;
            }
        }
        match o.kind {
            K::X | K::CX | K::CCX => {
                let t = o.q_target.0 as usize;
                last_write[t] = k as u32;
                last_was_zero[t] = false;
            }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                last_write[a] = k as u32;
                last_write[b] = k as u32;
                if !cond {
                    last_was_zero.swap(a, b);
                } else {
                    last_was_zero[a] = false;
                    last_was_zero[b] = false;
                }
            }
            K::Hmr | K::R => {
                let t = o.q_target.0 as usize;
                last_write[t] = k as u32;
                last_was_zero[t] = !cond;
            }
            _ => {}
        }
    }
    assert_eq!(depth, 0);

    let kept: Vec<PairCand> = cands.into_iter().filter(|c| c.alive).collect();
    if kept.is_empty() {
        eprintln!("HOIST_HMR_PAIRED hoisted=0 reclaimed_ops=0 wall={:.1}s", t0.elapsed().as_secs_f64());
        return ops;
    }

    let f = BitId(nb64);
    let mut before: HashMap<u32, Vec<Op>> = HashMap::new();
    let mut delete: HashSet<u32> = HashSet::with_capacity(kept.len() * 2);
    let mut reclaimed: u64 = 0;
    for c in &kept {
        reclaimed += (c.k - c.ip) as u64;
        delete.insert(c.k);
        delete.insert(c.k + 1);
        let mut hm = Op::empty();
        hm.kind = K::Hmr;
        hm.q_target = QubitId(c.w as u64);
        hm.c_target = f;
        let cz = mk_op(K::CZ, c.b as u32, c.a as u32, f);
        let v = before.entry(c.ip).or_default();
        v.push(hm);
        v.push(cz);
    }

    let mut out = Vec::with_capacity(ops.len());
    let mut k = 0usize;
    for chunk in into_chunks(ops).into_iter().rev() {
        for op in chunk {
            let k32 = k as u32;
            k += 1;
            if let Some(v) = before.remove(&k32) { out.extend(v); }
            if !delete.contains(&k32) { out.push(op); }
        }
    }
    eprintln!(
        "HOIST_HMR_PAIRED hoisted={} reclaimed_ops={reclaimed} bits_added=1 wall={:.1}s",
        kept.len(), t0.elapsed().as_secs_f64()
    );
    out
}

/// Exact 0-ancilla, 0-idle-wire, 0-phase unitary sandwich collapses (`CX_SANDWICH`):
/// - **Rule S1 (`CX`-sandwich)**:
///   `i: CCX(a, b -> t); ... [only X(t) and clean cluster CX(t -> w_1..w_m)]; j: CCX(a, b -> t)`
///   (with `a, b` unwritten in `(i, j)` and `w_k ∉ {a, b, t}`):
///   Delete `i` and `j`, and after `p_last` emit fan-out `CX(u0->u1..); CCX(a,b->u0); CX(u0->u1..)`
///   over the odd-multiplicity target set `uniq` (`-1` T, or `-2` T if `uniq` is empty!).
/// - **Rule S2 (`CSWAP`-copy-un`CSWAP` sandwich)**:
///   `i: CCX(c, x -> y); i+1: CX(y -> x); ... [only clean CX(x->u_k) / CX(y->v_l)]; j-1: CX(y -> x); j: CCX(c, x -> y)`
///   (with `c` unwritten in `(i, j)`, targets disjoint from `{c, x, y}` and untouched after their CX until `j-1`):
///   Delete `i`, keep `i+1..=j-1`, and replace `j` with fan-out `CCX(c, x -> u0)` over odd-multiplicity targets (`-1` T or `-2` T!).
pub fn apply_cx_sandwich(ops: Vec<Op>) -> Vec<Op> {
    let t0 = std::time::Instant::now();
    let (nq64, _, _, _) = analyze_ops(ops.iter());
    let nq = nq64 as usize;
    let n = ops.len();

    #[derive(Clone)]
    struct OpenS1 {
        i: u32,
        a: u16,
        b: u16,
        xa0: u32,
        xb0: u32,
        cxs: Vec<(u32, u16, u32, u32)>, // (pos, w, x_count[a], x_count[b])
    }
    #[derive(Clone)]
    struct OpenS2 {
        i: u32,
        c: u16,
        x: u16,
        y: u16,
        targets: Vec<(u32, u16)>,
    }
    struct SwCand {
        i: u32,
        j: u32,
        anchor: u32,
        replace_anchor: bool, // false for S1 (insert AFTER anchor), true for S2 (replace j!)
        a: u16,
        b: u16,
        flip_a: bool,
        flip_b: bool,
        mod_wires: [u16; 2],
        n_mod: u8,
        uniq: Vec<u16>,
        reserved_ops: Vec<u32>,
        is_s2: bool,
    }

    let mut s1: Vec<Option<OpenS1>> = vec![None; nq];
    let mut s2: Vec<Option<OpenS2>> = vec![None; nq]; // indexed by y
    let mut s2_by_x: Vec<Vec<u16>> = vec![Vec::new(); nq]; // x -> list of active y's
    let mut last_write: Vec<u32> = vec![0; nq]; // op_idx + 1 of ANY write (for S2)
    let mut last_non_x_write: Vec<u32> = vec![0; nq]; // op_idx + 1 of non-X write (for S1!)
    let mut x_count: Vec<u32> = vec![0; nq]; // count of depth-0 unconditional X(q)
    let mut cands: Vec<SwCand> = Vec::new();
    let mut depth = 0usize;

    let clear_s2 = |y: usize, s2: &mut Vec<Option<OpenS2>>, s2_by_x: &mut Vec<Vec<u16>>| {
        if let Some(old) = s2[y].take() {
            let v = &mut s2_by_x[old.x as usize];
            if let Some(p) = v.iter().position(|&q| q == y as u16) { v.swap_remove(p); }
        }
    };

    let odd_targets = |list: &[(u32, u16)]| -> Vec<u16> {
        let mut uniq: Vec<u16> = Vec::new();
        for &(_, w) in list {
            if let Some(p) = uniq.iter().position(|&x| x == w) {
                uniq.remove(p);
            } else {
                uniq.push(w);
            }
        }
        uniq
    };

    // Helper: check no op in `lo..hi` (excluding `skip_ops`) touches any wire in `wires`!
    let cluster_clean = |ops: &[Op], lo: usize, hi: usize, wires: &[u16], skip_ops: &[(u32, u16)]| -> bool {
        if hi <= lo { return true; }
        if hi - lo > 4096 { return false; } // bounded O(1) verification cost
        for p in lo..hi {
            if skip_ops.iter().any(|&(sp, _)| sp as usize == p) { continue; }
            let o = &ops[p];
            for q in [o.q_control1, o.q_control2, o.q_target] {
                if q != NO_QUBIT && wires.contains(&(q.0 as u16)) {
                    return false;
                }
            }
        }
        true
    };

    for k in 0..n {
        let o = &ops[k];
        let k32 = k as u32;
        match o.kind {
            K::PushCondition => { depth += 1; continue; }
            K::PopCondition => { depth -= 1; continue; }
            _ => {}
        }
        let cond = depth > 0 || o.c_condition != NO_BIT;

        match o.kind {
            K::CCX => {
                let (a, b, t) = (o.q_control1.0 as usize, o.q_control2.0 as usize, o.q_target.0 as usize);
                let (ca, cb) = if a < b { (a as u16, b as u16) } else { (b as u16, a as u16) };

                // Check closing S1 on t (allowing even-parity X flips on a and/or b!)
                let mut closed_s1 = false;
                if !cond {
                    if let Some(st) = s1[t].take() {
                        let (sa, sb) = (st.a as usize, st.b as usize);
                        if st.a == ca && st.b == cb
                            && last_non_x_write[sa] <= st.i + 1 && last_non_x_write[sb] <= st.i + 1
                            && ((x_count[sa].wrapping_sub(st.xa0)) & 1) == 0
                            && ((x_count[sb].wrapping_sub(st.xb0)) & 1) == 0
                            && !st.cxs.is_empty()
                        {
                            let pairs: Vec<(u32, u16)> = st.cxs.iter().map(|&(p, w, _, _)| (p, w)).collect();
                            let ok = if pairs.len() == 1 {
                                true
                            } else {
                                let p0 = pairs[0].0 as usize;
                                let pl = pairs.last().unwrap().0 as usize;
                                let mut ws: Vec<u16> = pairs.iter().map(|x| x.1).collect();
                                ws.sort_unstable(); ws.dedup();
                                cluster_clean(&ops, p0 + 1, pl, &ws, &pairs)
                            };
                            if ok {
                                let uniq = odd_targets(&pairs);
                                let &(pl, _, xal, xbl) = st.cxs.last().unwrap();
                                let flip_a = ((xal.wrapping_sub(st.xa0)) & 1) != 0;
                                let flip_b = ((xbl.wrapping_sub(st.xb0)) & 1) != 0;
                                let mut res: Vec<u32> = pairs.iter().map(|x| x.0).collect();
                                res.push(st.i); res.push(k32);
                                cands.push(SwCand {
                                    i: st.i, j: k32, anchor: pl, replace_anchor: false,
                                    a: st.a, b: st.b, flip_a, flip_b, mod_wires: [t as u16, 0], n_mod: 1,
                                    uniq, reserved_ops: res, is_s2: false,
                                });
                                closed_s1 = true;
                            }
                        }
                    }
                } else {
                    s1[t] = None;
                }

                // Check closing S2 on t (requires prev op k-1 was CX(t -> x)!)
                let mut closed_s2 = false;
                if !cond && !closed_s1 && k >= 3 {
                    let prev = &ops[k - 1];
                    if prev.kind == K::CX && prev.c_condition == NO_BIT && prev.q_control1.0 as usize == t {
                        let px = prev.q_target.0 as usize;
                        if let Some(st) = s2[t].take() {
                            let v = &mut s2_by_x[st.x as usize];
                            if let Some(p) = v.iter().position(|&q| q == t as u16) { v.swap_remove(p); }
                            let match_ab = (a as u16 == st.c && b as u16 == st.x)
                                || (b as u16 == st.c && a as u16 == st.x);
                            if match_ab && px == st.x as usize
                                && last_write[st.c as usize] <= st.i + 1
                                && !st.targets.is_empty()
                            {
                                // Check every target w is untouched from its CX up to k-1 (excluding our own targets)
                                let mut all_clean = true;
                                let mut ws: Vec<u16> = st.targets.iter().map(|x| x.1).collect();
                                ws.sort_unstable(); ws.dedup();
                                // Strict check: no target wire touched in (first_target_pos, k-1) except our own targets!
                                let p0 = st.targets[0].0 as usize;
                                if !cluster_clean(&ops, p0 + 1, k - 1, &ws, &st.targets) {
                                    all_clean = false;
                                }
                                if all_clean {
                                    let uniq = odd_targets(&st.targets);
                                    let mut res: Vec<u32> = st.targets.iter().map(|x| x.0).collect();
                                    res.push(st.i); res.push(st.i + 1); res.push(k32 - 1); res.push(k32);
                                    cands.push(SwCand {
                                        i: st.i, j: k32, anchor: k32, replace_anchor: true,
                                        a: st.c, b: st.x, flip_a: false, flip_b: false, mod_wires: [st.x, st.y], n_mod: 2,
                                        uniq, reserved_ops: res, is_s2: true,
                                    });
                                    closed_s2 = true;
                                }
                            }
                        }
                    }
                }

                // Clear S1/S2 invalidated by reading a, b or writing t
                s1[a] = None;
                s1[b] = None;
                clear_s2(a, &mut s2, &mut s2_by_x);
                clear_s2(b, &mut s2, &mut s2_by_x);
                clear_s2(t, &mut s2, &mut s2_by_x);
                for q in [a, b, t] {
                    let ys = std::mem::take(&mut s2_by_x[q]);
                    for y in ys { s2[y as usize] = None; }
                }

                // Open new S1 and/or S2 at k (if we didn't just close one at k)
                if !cond && !closed_s1 && !closed_s2 {
                    s1[t] = Some(OpenS1 { i: k32, a: ca, b: cb, xa0: x_count[ca as usize], xb0: x_count[cb as usize], cxs: Vec::new() });
                    // Check if k+1 is unconditional CX(t -> a) or CX(t -> b) (CSWAP opener!)
                    if k + 1 < n {
                        let nxt = &ops[k + 1];
                        if nxt.kind == K::CX && nxt.c_condition == NO_BIT && nxt.q_control1.0 as usize == t {
                            let nt = nxt.q_target.0 as usize;
                            if nt == a || nt == b {
                                let c = if nt == a { b as u16 } else { a as u16 };
                                let x = nt as u16;
                                s2[t] = Some(OpenS2 { i: k32, c, x, y: t as u16, targets: Vec::new() });
                                s2_by_x[x as usize].push(t as u16);
                            }
                        }
                    }
                }
                last_write[t] = k32 + 1;
                last_non_x_write[t] = k32 + 1;
            }
            K::CX => {
                let (c, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                if !cond {
                    // S1 update on control c
                    if let Some(ref mut st) = s1[c] {
                        let (sa, sb) = (st.a as usize, st.b as usize);
                        if t != sa && t != sb && t != c
                            && last_non_x_write[sa] <= st.i + 1
                            && last_non_x_write[sb] <= st.i + 1
                        {
                            st.cxs.push((k32, t as u16, x_count[sa], x_count[sb]));
                        } else {
                            s1[c] = None;
                        }
                    }
                    // Any CX writing t invalidates S1 on t (keep S1 airtight!)
                    s1[t] = None;

                    // S2 update:
                    // Check if this CX is the opener i+1 or closer j-1 of s2[c] (CX(y -> x))
                    let mut is_s2_boundary = false;
                    if let Some(ref st) = s2[c] {
                        if t == st.x as usize {
                            if k32 == st.i + 1 {
                                is_s2_boundary = true;
                            } else if k + 1 < n {
                                let nxt = &ops[k + 1];
                                if nxt.kind == K::CCX && nxt.c_condition == NO_BIT
                                    && nxt.q_target.0 as usize == c
                                    && ((nxt.q_control1.0 as u16 == st.c && nxt.q_control2.0 as u16 == st.x)
                                        || (nxt.q_control2.0 as u16 == st.c && nxt.q_control1.0 as u16 == st.x))
                                {
                                    is_s2_boundary = true;
                                }
                            }
                        }
                    }
                    if !is_s2_boundary {
                        // Is this a clean copy CX(y -> w) for s2[c]?
                        if let Some(ref mut st) = s2[c] {
                            if t != st.c as usize && t != st.x as usize && t != c
                                && last_write[st.c as usize] <= st.i + 1
                            {
                                st.targets.push((k32, t as u16));
                            } else {
                                clear_s2(c, &mut s2, &mut s2_by_x);
                            }
                        }
                        // Is this a clean copy CX(x -> w) for any s2 tracked via s2_by_x[c]?
                        let ys: Vec<u16> = s2_by_x[c].clone();
                        for y in ys {
                            let yu = y as usize;
                            let ok = if let Some(ref mut st) = s2[yu] {
                                if t != st.c as usize && t != st.x as usize && t != yu
                                    && last_write[st.c as usize] <= st.i + 1
                                {
                                    st.targets.push((k32, t as u16));
                                    true
                                } else { false }
                            } else { false };
                            if !ok { clear_s2(yu, &mut s2, &mut s2_by_x); }
                        }
                        // Writing t invalidates any s2 whose x == t or y == t!
                        clear_s2(t, &mut s2, &mut s2_by_x);
                        let ys2 = std::mem::take(&mut s2_by_x[t]);
                        for y in ys2 { s2[y as usize] = None; }
                    } else {
                        // Still clear any OTHER s2 whose x == t or y == t (except s2[c]!)
                        clear_s2(t, &mut s2, &mut s2_by_x);
                        let ys2: Vec<u16> = s2_by_x[t].clone();
                        for y in ys2 {
                            if y as usize != c { clear_s2(y as usize, &mut s2, &mut s2_by_x); }
                        }
                    }
                } else {
                    s1[c] = None; s1[t] = None;
                    clear_s2(c, &mut s2, &mut s2_by_x);
                    clear_s2(t, &mut s2, &mut s2_by_x);
                    for q in [c, t] {
                        let ys = std::mem::take(&mut s2_by_x[q]);
                        for y in ys { s2[y as usize] = None; }
                    }
                }
                last_write[t] = k32 + 1;
                last_non_x_write[t] = k32 + 1;
            }
            K::X => {
                let t = o.q_target.0 as usize;
                if cond {
                    s1[t] = None;
                    last_non_x_write[t] = k32 + 1;
                } else {
                    x_count[t] = x_count[t].wrapping_add(1);
                }
                // X(t) commutes with S1, conservatively clear S2 on x or y
                clear_s2(t, &mut s2, &mut s2_by_x);
                let ys = std::mem::take(&mut s2_by_x[t]);
                for y in ys { s2[y as usize] = None; }
                last_write[t] = k32 + 1;
            }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                s1[a] = None; s1[b] = None;
                clear_s2(a, &mut s2, &mut s2_by_x);
                clear_s2(b, &mut s2, &mut s2_by_x);
                for q in [a, b] {
                    let ys = std::mem::take(&mut s2_by_x[q]);
                    for y in ys { s2[y as usize] = None; }
                }
                last_write[a] = k32 + 1; last_write[b] = k32 + 1;
                last_non_x_write[a] = k32 + 1; last_non_x_write[b] = k32 + 1;
            }
            K::Hmr | K::R => {
                let t = o.q_target.0 as usize;
                s1[t] = None;
                clear_s2(t, &mut s2, &mut s2_by_x);
                let ys = std::mem::take(&mut s2_by_x[t]);
                for y in ys { s2[y as usize] = None; }
                last_write[t] = k32 + 1;
                last_non_x_write[t] = k32 + 1;
            }
            K::CZ | K::Z | K::CCZ => {
                for q in [o.q_control1, o.q_control2, o.q_target] {
                    if q != NO_QUBIT {
                        let qu = q.0 as usize;
                        s1[qu] = None;
                        clear_s2(qu, &mut s2, &mut s2_by_x);
                        let ys = std::mem::take(&mut s2_by_x[qu]);
                        for y in ys { s2[y as usize] = None; }
                    }
                }
            }
            _ => {}
        }
    }
    assert_eq!(depth, 0);

    if cands.is_empty() {
        eprintln!("CX_SANDWICH s1=0 s2=0 saved_ccx=0 wall={:.1}s", t0.elapsed().as_secs_f64());
        return ops;
    }

    // Greedy non-interfering acceptance (shortest span first so inner nested sandwiches win cleanly!)
    cands.sort_unstable_by_key(|c| (c.j - c.i, c.i));
    let mut used_ops: HashSet<u32> = HashSet::new();
    let mut mod_iv: Vec<Vec<(u32, u32)>> = vec![Vec::new(); nq];
    let mut anchor_pts: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut del_ops: HashSet<u32> = HashSet::new();
    let mut after_map: HashMap<u32, Vec<Op>> = HashMap::new();
    let mut rep_map: HashMap<u32, Vec<Op>> = HashMap::new();
    let (mut n_s1, mut n_s2, mut saved_t) = (0usize, 0usize, 0u64);

    for c in cands {
        if c.reserved_ops.iter().any(|p| used_ops.contains(p)) { continue; }
        // Check anchor wires (a, b, uniq) not modified over an accepted interval containing c.anchor
        let mut conflict = false;
        for &w in [c.a, c.b].iter().chain(c.uniq.iter()) {
            if mod_iv[w as usize].iter().any(|&(lo, hi)| lo < c.anchor && c.anchor < hi) {
                conflict = true; break;
            }
        }
        // Check our mod_wires don't contain any previously accepted anchor!
        if !conflict {
            for &mw in &c.mod_wires[..c.n_mod as usize] {
                if anchor_pts[mw as usize].iter().any(|&ap| c.i < ap && ap < c.j) {
                    conflict = true; break;
                }
            }
        }
        if conflict { continue; }

        for &p in &c.reserved_ops { used_ops.insert(p); }
        for &mw in &c.mod_wires[..c.n_mod as usize] { mod_iv[mw as usize].push((c.i, c.j)); }
        for &w in [c.a, c.b].iter().chain(c.uniq.iter()) { anchor_pts[w as usize].push(c.anchor); }

        // Build replacement gate sequence for fan-out CCX(a^flip_a, b^flip_b -> uniq)
        let mut repl: Vec<Op> = Vec::new();
        if !c.uniq.is_empty() {
            let u0 = c.uniq[0] as u32;
            if c.flip_a { repl.push(mk_op(K::X, c.a as u32, u32::MAX, NO_BIT)); }
            if c.flip_b { repl.push(mk_op(K::X, c.b as u32, u32::MAX, NO_BIT)); }
            for &uk in &c.uniq[1..] { repl.push(mk_op(K::CX, uk as u32, u0, NO_BIT)); }
            let mut ccx_op = Op::empty();
            ccx_op.kind = K::CCX;
            ccx_op.q_control1 = QubitId(c.a as u64);
            ccx_op.q_control2 = QubitId(c.b as u64);
            ccx_op.q_target = QubitId(u0 as u64);
            repl.push(ccx_op);
            for &uk in c.uniq[1..].iter().rev() { repl.push(mk_op(K::CX, uk as u32, u0, NO_BIT)); }
            if c.flip_b { repl.push(mk_op(K::X, c.b as u32, u32::MAX, NO_BIT)); }
            if c.flip_a { repl.push(mk_op(K::X, c.a as u32, u32::MAX, NO_BIT)); }
            saved_t += 1;
        } else {
            saved_t += 2;
        }

        del_ops.insert(c.i);
        if c.replace_anchor {
            rep_map.insert(c.j, repl);
            n_s2 += 1;
        } else {
            del_ops.insert(c.j);
            if !repl.is_empty() {
                after_map.entry(c.anchor).or_default().extend(repl);
            }
            n_s1 += 1;
        }
    }

    if n_s1 + n_s2 == 0 {
        eprintln!("CX_SANDWICH s1=0 s2=0 saved_ccx=0 wall={:.1}s", t0.elapsed().as_secs_f64());
        return ops;
    }

    let mut out = Vec::with_capacity(ops.len());
    let mut k = 0usize;
    for chunk in into_chunks(ops).into_iter().rev() {
        for op in chunk {
            let k32 = k as u32;
            k += 1;
            if let Some(v) = rep_map.remove(&k32) {
                out.extend(v);
            } else if !del_ops.contains(&k32) {
                out.push(op);
            }
            if let Some(v) = after_map.remove(&k32) {
                out.extend(v);
            }
        }
    }
    eprintln!(
        "CX_SANDWICH s1={n_s1} s2={n_s2} saved_ccx={saved_t} wall={:.1}s",
        t0.elapsed().as_secs_f64()
    );
    out
}

/// Fast single-pass commuting self-inverse Clifford canceller (`CANCEL_CLIFFORD`):
/// Unwinds arbitrarily nested depth-0 unconditional `X`, `Z`, `CX`, `CZ`, `Swap` mirror pairs
/// (removing phantom `X; X` barriers left behind by `FAST_COND_F` / `SYM_FACTOR` so downstream
/// `CX_SANDWICH`, `peep`, and `HOIST_HMR_PAIRED` see clean windows, while shrinking `ops.bin`).
pub fn apply_cancel_clifford(ops: Vec<Op>) -> Vec<Op> {
    let t0 = std::time::Instant::now();
    let (nq64, _, _, _) = analyze_ops(ops.iter());
    let nq = nq64 as usize;
    let n = ops.len();
    // Per-wire stack of active self-inverse op indices (depth-0 unconditional X, Z, CX, CZ, Swap)
    let mut stacks: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut dead: Vec<u64> = vec![0u64; (n + 63) / 64];
    let set_dead = |d: &mut [u64], idx: usize| { d[idx >> 6] |= 1u64 << (idx & 63); };
    let is_dead = |d: &[u64], idx: usize| -> bool { ((d[idx >> 6] >> (idx & 63)) & 1) != 0 };

    let mut depth = 0usize;
    let mut cancelled = 0u64;
    for k in 0..n {
        let o = &ops[k];
        match o.kind {
            K::PushCondition => {
                if depth == 0 { for s in &mut stacks { s.clear(); } }
                depth += 1;
                continue;
            }
            K::PopCondition => {
                depth -= 1;
                if depth == 0 { for s in &mut stacks { s.clear(); } }
                continue;
            }
            _ => {}
        }
        let cond = depth > 0 || o.c_condition != NO_BIT;
        if cond {
            for q in [o.q_control1, o.q_control2, o.q_target] {
                if q != NO_QUBIT { stacks[q.0 as usize].clear(); }
            }
            continue;
        }
        match o.kind {
            K::X | K::Z => {
                let q = o.q_target.0 as usize;
                if let Some(&p) = stacks[q].last() {
                    if ops[p as usize].kind == o.kind && ops[p as usize].q_target == o.q_target {
                        stacks[q].pop();
                        set_dead(&mut dead, p as usize);
                        set_dead(&mut dead, k);
                        cancelled += 2;
                        continue;
                    }
                }
                stacks[q].push(k as u32);
            }
            K::CX => {
                let (c, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                if let (Some(&pc), Some(&pt)) = (stacks[c].last(), stacks[t].last()) {
                    if pc == pt && ops[pc as usize].kind == K::CX
                        && ops[pc as usize].q_control1 == o.q_control1
                        && ops[pc as usize].q_target == o.q_target
                    {
                        stacks[c].pop();
                        stacks[t].pop();
                        set_dead(&mut dead, pc as usize);
                        set_dead(&mut dead, k);
                        cancelled += 2;
                        continue;
                    }
                }
                stacks[c].push(k as u32);
                stacks[t].push(k as u32);
            }
            K::CZ | K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                if let (Some(&pa), Some(&pb)) = (stacks[a].last(), stacks[b].last()) {
                    if pa == pb && ops[pa as usize].kind == o.kind {
                        let po = &ops[pa as usize];
                        let same = (po.q_control1 == o.q_control1 && po.q_target == o.q_target)
                            || (po.q_control1 == o.q_target && po.q_target == o.q_control1);
                        if same {
                            stacks[a].pop();
                            stacks[b].pop();
                            set_dead(&mut dead, pa as usize);
                            set_dead(&mut dead, k);
                            cancelled += 2;
                            continue;
                        }
                    }
                }
                stacks[a].push(k as u32);
                stacks[b].push(k as u32);
            }
            _ => {
                for q in [o.q_control1, o.q_control2, o.q_target] {
                    if q != NO_QUBIT { stacks[q.0 as usize].clear(); }
                }
            }
        }
    }
    if cancelled == 0 {
        return ops;
    }
    let mut out = Vec::with_capacity(n - cancelled as usize);
    let mut k = 0usize;
    for chunk in into_chunks(ops).into_iter().rev() {
        for op in chunk {
            if !is_dead(&dead, k) { out.push(op); }
            k += 1;
        }
    }
    eprintln!("CANCEL_CLIFFORD removed={cancelled} wall={:.1}s", t0.elapsed().as_secs_f64());
    out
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
    fn xg(t: u64) -> Op { Op { kind: K::X, q_target: QubitId(t), ..Op::empty() } }
    fn zg(t: u64) -> Op { Op { kind: K::Z, q_target: QubitId(t), ..Op::empty() } }
    fn sw(a: u64, b: u64) -> Op { Op { kind: K::Swap, q_control1: QubitId(a), q_target: QubitId(b), ..Op::empty() } }
    fn cz(a: u64, b: u64, cc: u64) -> Op { Op { kind: K::CZ, q_control1: QubitId(a), q_target: QubitId(b), c_condition: BitId(cc), ..Op::empty() } }
    fn hmr(t: u64, b: u64) -> Op { Op { kind: K::Hmr, q_target: QubitId(t), c_target: BitId(b), ..Op::empty() } }
    fn reg(r: u64, q: u64) -> Op { Op { kind: K::AppendToRegister, q_target: QubitId(q), r_target: RegisterId(r), ..Op::empty() } }

    fn splitmix(mut x: u64) -> u64 {
        x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = x;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    struct Lanes { q: Vec<u64>, b: Vec<u64>, phase: u64 }

    fn sim(st: &mut Lanes, ops: &[Op], seed: u64) {
        let mut stack = Vec::new();
        let mut base = u64::MAX;
        let mut hcnt = 0u64;
        for op in ops {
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
                    hcnt += 1;
                    let r = splitmix(seed ^ hcnt);
                    let bt = op.c_target.0 as usize;
                    st.b[bt] = (st.b[bt] & !cond) ^ (r & cond);
                    st.phase ^= st.q[qi(op.q_target)] & r & cond;
                    st.q[qi(op.q_target)] &= !cond;
                }
                K::R => {
                    hcnt += 1;
                    let r = splitmix(seed ^ hcnt);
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

    fn check_all_basis(orig: &[Op], new: &[Op], inputs: &[u64], nq: usize) {
        let (nq2, nb2, _, _) = analyze_ops(new.iter());
        let (_, nb1, _, _) = analyze_ops(orig.iter());
        assert!(nq2 as usize <= nq);
        let nb = (nb1.max(nb2) as usize) + 2;
        for seed in 0..32u64 {
            let mut a = Lanes { q: vec![0; nq], b: vec![0; nb], phase: 0 };
            for (k, &q) in inputs.iter().enumerate() {
                let mut w = 0u64;
                for l in 0..64u64 { if ((l >> k) & 1) == 1 { w |= 1 << l; } }
                a.q[q as usize] = w;
            }
            let mut b = Lanes { q: a.q.clone(), b: a.b.clone(), phase: 0 };
            sim(&mut a, orig, seed);
            sim(&mut b, new, seed);
            assert_eq!(a.q, b.q, "qubit mismatch seed={seed}");
            assert_eq!(a.phase, b.phase, "phase mismatch seed={seed}");
        }
    }

    #[test]
    fn fast_cond_f_cancel_and_hmr_exhaustive() {
        let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3)];
        // 1. Z-only CCX cancelled by second CCX (after affine modification of q0 -> tests forms_at!)
        ops.push(ccx(0, 1, 3));
        ops.push(cx(2, 0)); // q0 becomes q0^q2
        ops.push(zg(3));    // Z read while q0 is modified -> forms_at recovers q0^q2 ^ q2!
        ops.push(cx(2, 0)); // restore q0
        ops.push(ccx(0, 1, 3));
        // 2. Z-only CCX ending in Hmr + matching fix CZ (deleted!)
        ops.push(ccx(0, 1, 4));
        ops.push(zg(4));
        ops.push(hmr(4, 0));
        ops.push(cz(0, 1, 0));
        // 3. Z-only CCX ending in Hmr WITHOUT matching CZ (adds CZ fix!)
        ops.push(cx(2, 5));
        ops.push(ccx(0, 1, 5));
        ops.push(zg(5));
        ops.push(hmr(5, 1));
        ops.push(cz(0, 1, 1));
        ops.push(Op { kind: K::Z, q_target: QubitId(2), c_condition: BitId(1), ..Op::empty() });

        let out = apply_f(ops.clone());
        let ccx_out = out.iter().filter(|o| o.kind == K::CCX).count();
        assert_eq!(ccx_out, 0, "expected all 4 CCXs removed, left {ccx_out}");
        check_all_basis(&ops, &out, &[0, 1, 2, 3], 6);
    }

    #[test]
    fn fast_cond_r_swap_and_cond_exhaustive() {
        let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3)];
        // Unread CCX + X + Swap ending in Hmr (with conditional write inside)
        ops.push(hmr(4, 0)); // random bit b0
        ops.push(ccx(0, 1, 3));
        let mut cond_ccx = ccx(0, 2, 3);
        cond_ccx.c_condition = BitId(0);
        ops.push(cond_ccx);
        ops.push(xg(3));
        ops.push(sw(3, 5));
        ops.push(hmr(5, 1));
        // Fix phase of original content q3^q0q1^(b0?q0q2:0)^1 via b1?
        // Actually check_all_basis checks phase with same Hmr stream — wait: apply_r changes Hmr order!
        // Use a self-cancelling Hmr pattern so phase is deterministic across seeds (q3 = 0 before window!):
        let mut ops2 = vec![reg(0, 0), reg(0, 1), reg(0, 2)];
        ops2.push(hmr(3, 0)); // b0 random, q3 = 0
        ops2.push(ccx(0, 1, 3));
        let mut c2 = ccx(0, 2, 3); c2.c_condition = BitId(0);
        ops2.push(c2);
        ops2.push(xg(3));
        ops2.push(sw(3, 4));
        ops2.push(hmr(4, 1));
        // Phase kick from original Hmr(4 -> b1) is b1 * (q0q1 ^ b0*q0q2 ^ 1); cancel it!
        ops2.push(cz(0, 1, 1));
        ops2.push(Op { kind: K::PushCondition, c_condition: BitId(0), ..Op::empty() });
        ops2.push(cz(0, 2, 1));
        ops2.push(Op { kind: K::PopCondition, ..Op::empty() });
        ops2.push(Op { kind: K::Neg, c_condition: BitId(1), ..Op::empty() });

        let out = apply_r(ops2.clone());
        let ccx_out = out.iter().filter(|o| o.kind == K::CCX).count();
        assert_eq!(ccx_out, 0, "expected both CCXs absorbed, left {ccx_out}");
        check_all_basis(&ops2, &out, &[0, 1, 2], 5);

        // Also test apply_hoist_hmr on a pure dead-wait Hmr (no writes between last read and Hmr!)
        let mut ops3 = vec![reg(0, 0), reg(0, 1), reg(0, 2)];
        ops3.push(ccx(0, 1, 3)); // q3 = q0 & q1
        ops3.push(cx(3, 2));     // last read of q3!
        // 5 unrelated ops while q3 sits dead-waiting!
        ops3.push(xg(0)); ops3.push(xg(0));
        ops3.push(ccx(0, 1, 2)); ops3.push(ccx(0, 1, 2));
        ops3.push(hmr(3, 0));
        ops3.push(cz(0, 1, 0));
        let out3 = apply_hoist_hmr(ops3.clone());
        check_all_basis(&ops3, &out3, &[0, 1, 2], 4);
    }

    #[test]
    fn sym_factor_all_polarities_and_mux_exhaustive() {
        // Inputs q0=A, q1=B, q2=C, q3=D, q4=t
        let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3), reg(0, 4)];
        // 1. Polar-mux: (A & B) ^ (!A & C) with A copied to q5 and flipped -> q4 ^= B ^ (A & (B ^ C))
        ops.push(ccx(0, 1, 4));
        ops.push(cx(0, 5)); ops.push(xg(5)); // q5 = !A
        ops.push(cx(3, 4)); // commuting X-type write into t!
        ops.push(ccx(5, 2, 4));
        // 2. Same-polarity with complemented witness: (!B) held on q1 -> (A & !B) ^ (A & C)
        ops.push(xg(1));
        ops.push(ccx(0, 1, 4));
        ops.push(xg(1)); // q1 now holds B = !(!B), so wflip = true!
        ops.push(ccx(0, 2, 4));
        // 3. Double cancel (!A & !C) ^ (A & C) = 1 ^ A ^ C (-2 T!)
        ops.push(xg(2));
        ops.push(ccx(5, 2, 4)); // !A & !C
        ops.push(xg(2));
        ops.push(ccx(0, 2, 4)); // A & C
        // 4. Direction-1 (move j back to i): q6 = B & D, CCX(A, q6 -> t), Hmr(q6) destroys q6, then CCX(!A, C -> t)!
        //    Since q6 is gone at j, Case 2a fails; Case 2b succeeds because C (q2) was unwritten over [i..j)!
        ops.push(ccx(1, 3, 6)); // temp q6 = B & D
        ops.push(ccx(0, 6, 4)); // A & q6 -> t
        ops.push(hmr(6, 0));    // destroy q6
        ops.push(cz(1, 3, 0));  // clean phase of q6
        ops.push(ccx(5, 2, 4)); // !A & C -> t (moves BACK to i!)

        let out = apply_sym_factor(ops.clone());
        let ccx_in = ops.iter().filter(|o| o.kind == K::CCX).count();
        let ccx_out = out.iter().filter(|o| o.kind == K::CCX).count();
        assert_eq!(ccx_in, 9);
        assert_eq!(ccx_out, 4, "expected 9 -> 4 CCX (saved 5), got {ccx_out}");
        check_all_basis(&ops, &out, &[0, 1, 2, 3, 4], 7);
    }

    #[test]
    fn cx_sandwich_s1_s2_and_fuzz_exhaustive() {
        // 1. S1 single CX + X(t) inside (Window 1 / dirty carry ladder!)
        let mut ops1 = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3)];
        ops1.push(ccx(0, 1, 2));
        ops1.push(xg(2));
        ops1.push(cx(2, 3));
        ops1.push(ccx(0, 1, 2));
        let out1 = apply_cx_sandwich(ops1.clone());
        assert_eq!(out1.iter().filter(|o| o.kind == K::CCX).count(), 1);
        check_all_basis(&ops1, &out1, &[0, 1, 2, 3], 4);

        // 2. S1 clean multi-target cluster (2 distinct targets -> 1 CCX via fan-out!)
        let mut ops2 = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3), reg(0, 4)];
        ops2.push(ccx(0, 1, 2));
        ops2.push(cx(2, 3));
        ops2.push(cx(2, 4));
        ops2.push(ccx(0, 1, 2));
        let out2 = apply_cx_sandwich(ops2.clone());
        assert_eq!(out2.iter().filter(|o| o.kind == K::CCX).count(), 1);
        check_all_basis(&ops2, &out2, &[0, 1, 2, 3, 4], 5);

        // 3. S1 even-multiplicity cancel (CX(2->3) twice cleanly -> 0 CCX!)
        let mut ops3 = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3)];
        ops3.push(ccx(0, 1, 2));
        ops3.push(cx(2, 3));
        ops3.push(cx(2, 3));
        ops3.push(ccx(0, 1, 2));
        let out3 = apply_cx_sandwich(ops3.clone());
        assert_eq!(out3.iter().filter(|o| o.kind == K::CCX).count(), 0);
        check_all_basis(&ops3, &out3, &[0, 1, 2, 3], 4);

        // 4. S2 CSWAP-copy-unCSWAP (exact barrel-rot copy pattern from Q=685 10004083..10004110!)
        let mut ops4 = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3), reg(0, 4)];
        ops4.push(cx(2, 1));
        ops4.push(ccx(0, 1, 2));
        ops4.push(cx(2, 1));
        ops4.push(cx(1, 3));
        ops4.push(cx(2, 4));
        ops4.push(cx(2, 1));
        ops4.push(ccx(0, 1, 2));
        ops4.push(cx(2, 1));
        let out4 = apply_cx_sandwich(ops4.clone());
        assert_eq!(out4.iter().filter(|o| o.kind == K::CCX).count(), 1, "expected CSWAP sandwich 2 -> 1 CCX");
        check_all_basis(&ops4, &out4, &[0, 1, 2, 3, 4], 5);

        // 5. Randomized fuzz: 200 random 6-qubit circuits with CCX, CX, X, Swap, Hmr+CZ!
        let mut rng: u64 = 0x5eed_cafe_1234_5678;
        let mut next_u64 = || -> u64 {
            rng = rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = rng;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        let mut total_saved = 0usize;
        for _ in 0..200 {
            let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3), reg(0, 4), reg(0, 5)];
            for _ in 0..28 {
                let kind = next_u64() % 10;
                let a = next_u64() % 6;
                let mut b = next_u64() % 6;
                while b == a { b = next_u64() % 6; }
                let mut t = next_u64() % 6;
                while t == a || t == b { t = next_u64() % 6; }
                match kind {
                    0..=2 => ops.push(ccx(a, b, t)),
                    3..=6 => ops.push(cx(a, b)),
                    7 => ops.push(xg(a)),
                    8 => {
                        // Inject occasional S2-like pattern
                        let mut u = next_u64() % 6;
                        while u == a || u == b || u == t { u = next_u64() % 6; }
                        ops.push(ccx(a, b, t));
                        ops.push(cx(t, b));
                        ops.push(cx(b, u));
                        ops.push(cx(t, b));
                        ops.push(ccx(a, b, t));
                    }
                    _ => ops.push(sw(a, b)),
                }
            }
            let c_in = ops.iter().filter(|o| o.kind == K::CCX).count();
            let out = apply_cx_sandwich(ops.clone());
            let c_out = out.iter().filter(|o| o.kind == K::CCX).count();
            total_saved += c_in - c_out;
            check_all_basis(&ops, &out, &[0, 1, 2, 3, 4, 5], 6);
        }
        assert!(total_saved > 100, "fuzz should exercise many S1/S2 rewrites, saved={total_saved}");

        // 6. S1 with X(a) parity flip between i, CX(t->w), and j!
        let mut ops6 = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3)];
        ops6.push(xg(0));
        ops6.push(ccx(0, 1, 2));
        ops6.push(xg(0));
        ops6.push(cx(2, 3));
        ops6.push(xg(0));
        ops6.push(ccx(0, 1, 2));
        ops6.push(xg(0));
        let out6 = apply_cx_sandwich(ops6.clone());
        assert_eq!(out6.iter().filter(|o| o.kind == K::CCX).count(), 1);
        check_all_basis(&ops6, &out6, &[0, 1, 2, 3], 4);
        let out6_clean = apply_cancel_clifford(out6);
        check_all_basis(&ops6, &out6_clean, &[0, 1, 2, 3], 4);

        // 7. Nested Clifford mirror cancellation fuzz (100 random circuits)
        for _ in 0..100 {
            let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2), reg(0, 3), reg(0, 4)];
            for _ in 0..30 {
                let k = next_u64() % 6;
                let a = next_u64() % 5;
                let mut b = next_u64() % 5;
                while b == a { b = next_u64() % 5; }
                let mut t = next_u64() % 5;
                while t == a || t == b { t = next_u64() % 5; }
                match k {
                    0 => ops.push(xg(a)),
                    1 => ops.push(Op { kind: K::Z, q_target: QubitId(a), ..Op::empty() }),
                    2 => ops.push(cx(a, b)),
                    3 => ops.push(Op { kind: K::CZ, q_control1: QubitId(a), q_target: QubitId(b), ..Op::empty() }),
                    4 => ops.push(sw(a, b)),
                    _ => ops.push(ccx(a, b, t)),
                }
            }
            let out = apply_cancel_clifford(ops.clone());
            check_all_basis(&ops, &out, &[0, 1, 2, 3, 4], 5);
        }
    }

    #[test]
    fn hoist_hmr_paired_exhaustive_and_fuzz() {
        // Explicit paired Hmr+CZ hoist over 2 ancillas (q3, q4) reusing the same bit b0!
        let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2)];
        ops.push(ccx(0, 1, 3)); // q3 = q0 & q1
        ops.push(cx(3, 2));     // last read of q3!
        ops.push(ccx(0, 2, 4)); // q4 = q0 & (q2 ^ q0q1)
        ops.push(xg(2));        // writes q2 AFTER q3's last read, does NOT write q0, q1!
        ops.push(hmr(3, 0));    // paired Hmr+CZ reusing b0!
        ops.push(cz(0, 1, 0));
        ops.push(hmr(4, 0));    // second paired Hmr+CZ reusing b0!
        ops.push(cz(0, 2, 0));
        // Wait: q2 was written by xg(2) before hmr(4), so hmr(4)+cz(0,2) cannot hoist past xg(2),
        // while hmr(3)+cz(0,1) CAN hoist past xg(2) and ccx(0,2,4) right after cx(3,2)!
        // Fix phase of q4 cleanly: undo xg(2) BEFORE hmr(4) so original circuit is phase-clean!
        let mut ops_clean = vec![reg(0, 0), reg(0, 1), reg(0, 2)];
        ops_clean.push(ccx(0, 1, 3));
        ops_clean.push(cx(3, 2));
        ops_clean.push(ccx(0, 2, 4));
        ops_clean.push(cx(4, 5));
        ops_clean.push(hmr(4, 0));
        ops_clean.push(cz(0, 2, 0));
        ops_clean.push(xg(2));
        ops_clean.push(xg(2));
        ops_clean.push(hmr(3, 0));
        ops_clean.push(cz(0, 1, 0));
        let out = apply_hoist_hmr_paired(ops_clean.clone());
        check_all_basis(&ops_clean, &out, &[0, 1, 2], 6);

        // Fuzz 100 random AND/unAND circuits with overlapping Hmr+CZ pairs reusing b0!
        let mut rng: u64 = 0x1234_abcd_9876_5432;
        let mut next_u64 = || -> u64 {
            rng = rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = rng;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        for _ in 0..100 {
            let mut ops = vec![reg(0, 0), reg(0, 1), reg(0, 2)];
            // Compute q3 = a&b, q4 = c&d, do random commuting ops, then uncompute in arbitrary order!
            let (a1, b1) = (next_u64() % 3, (next_u64() % 2 + 1));
            let b1 = (a1 + b1) % 3;
            ops.push(ccx(a1, b1, 3));
            let (a2, b2) = (next_u64() % 3, (next_u64() % 2 + 1));
            let b2 = (a2 + b2) % 3;
            ops.push(ccx(a2, b2, 4));
            ops.push(cx(3, 5));
            ops.push(cx(4, 5));
            for _ in 0..6 {
                let w = next_u64() % 3;
                if w != a1 && w != b1 && w != a2 && w != b2 { ops.push(xg(w)); }
                ops.push(cx(w, 5));
            }
            if next_u64() % 2 == 0 {
                ops.push(hmr(3, 0)); ops.push(cz(a1, b1, 0));
                ops.push(hmr(4, 0)); ops.push(cz(a2, b2, 0));
            } else {
                ops.push(hmr(4, 0)); ops.push(cz(a2, b2, 0));
                ops.push(hmr(3, 0)); ops.push(cz(a1, b1, 0));
            }
            let out = apply_hoist_hmr_paired(ops.clone());
            check_all_basis(&ops, &out, &[0, 1, 2], 6);
        }
    }
}
