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

    // Conservative overlap check (identical to cond_pass.rs:437-449):
    // a phase fix must not read a wire whose value any kept site changes at that op!
    let mut iv: FxMap<u32, Vec<(u32, u32)>> = FxMap::default();
    for s in &built {
        iv.entry(s.wire).or_default().push((s.op, s.end));
    }
    let mut delete: HashSet<u32> = HashSet::new();
    let mut replace: HashMap<u32, Op> = HashMap::new();
    let mut after: HashMap<u32, Vec<Op>> = HashMap::new();
    let (mut kept_sites, mut saved_t) = (0usize, 0u64);
    for s in built {
        if s.uses.iter().any(|&(w, t)| iv.get(&w).is_some_and(|v| v.iter().any(|&(p, e)| p < t && t <= e))) {
            continue;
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
    for (k, op) in ops.into_iter().enumerate() {
        let k32 = k as u32;
        if let Some(r) = replace.remove(&k32) {
            out.push(r);
        } else if !delete.contains(&k32) {
            out.push(op);
        }
        if let Some(v) = after.remove(&k32) {
            out.extend(v);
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
    for (k, op) in ops.into_iter().enumerate() {
        let k32 = k as u32;
        if let Some(v) = before.remove(&k32) { out.extend(v); }
        if let Some(v) = replace.remove(&k32) { out.extend(v); } else { out.push(op); }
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
    for (k, op) in ops.into_iter().enumerate() {
        let k32 = k as u32;
        if let Some(v) = before.remove(&k32) { out.extend(v); }
        if let Some(v) = replace.remove(&k32) { out.extend(v); } else { out.push(op); }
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
    for (k, op) in ops.into_iter().enumerate() {
        let k32 = k as u32;
        if del_set.contains(&k32) { continue; }
        if let Some(v) = rep_map.remove(&k32) { out.extend(v); } else { out.push(op); }
    }
    eprintln!(
        "SYM_FACTOR pairs={kept} saved_ccx={saved_t} polar_mux={n_flip} double_cancel={n_2t} wall={:.1}s",
        t0.elapsed().as_secs_f64()
    );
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
}
