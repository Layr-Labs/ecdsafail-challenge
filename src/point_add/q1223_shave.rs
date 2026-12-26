//! Exact surgical peak-qubit shaving (`ΔQ = -1`, `Q = 1224 -> 1223`) prior to `dec3_pack`.
//!
//! Runs a fast reclaiming dry-run of `dec3_pack` at `cap` to isolate the exact overflow sites,
//! then applies only 100%-exact, locally verified zero-error rewrites strictly at those sites:
//!   1. `match_phase_apex`         (`ΔT =  0`, `ΔQ = -1`): collapses phase-only carry apexes
//!      (`CCX + Z + CZ + Hmr + CZ`) into a single ancilla-free `CCZ` + Clifford `CZ`s.
//!   2. `match_commuting_slide`    (`ΔT =  0`, `ΔQ = -1`): slides a mirror-conjugated `CCX`
//!      atomic block past an imminent unconditional `Hmr` (or widened fallback `Hmr`/`R`) on a disjoint wire.
//!   3. `match_gidney_cuccaro`     (`ΔT = +1`, `ΔQ = -1`): replaces an enclosing Gidney carry step
//!      with an in-place Cuccaro `MAJ`/`UMA` step (`bt_dead` + clean-target verified), eliminating the carry ancilla.
//!   4. `match_folded_gidney_cuccaro` (`ΔT = +1`, `ΔQ = -1`): folded-operand Cuccaro rewrite.
//!   5. `match_bona_dirty_step` / `match_bona_twosided` (`ΔT = +2`, `ΔQ = -1`): fused dirty-ancilla linear toggle.

use std::collections::HashMap;
use std::time::Instant;
#[cfg(test)]
use super::dec3_pack::migration_trace;

use super::dec3_pack::{ExtraRpad, ExtraVfree, MAXW};
use crate::circuit::{BitId, Op, OperationType as K, QubitId, NO_BIT, NO_QUBIT, NO_REG};

type U = u32;
type L = u64;
const UU: U = u32::MAX;
const LL: L = u64::MAX;

#[derive(Clone, Copy)]
struct Gate {
    k: L,
    b: L,
    a: L,
    t: L,
    bt: L,
    cond: L,
}

#[inline]
fn to_gate(op: &Op) -> Gate {
    Gate {
        k: op.kind as u32 as L,
        b: op.q_control2.0,
        a: op.q_control1.0,
        t: op.q_target.0,
        bt: op.c_target.0,
        cond: op.c_condition.0,
    }
}

#[inline]
fn modifies_wire(g: Gate, w: L) -> bool {
    if w == LL {
        return false;
    }
    if g.k == 10 {
        return g.a == w || g.t == w;
    }
    matches!(g.k, 6 | 8 | 11 | 12 | 13) && g.t == w
}

#[inline]
fn writes_q(o: &Op, q: u64) -> bool {
    match o.kind {
        K::X | K::CX | K::CCX | K::Hmr | K::R => o.q_target.0 == q,
        K::Swap => o.q_target.0 == q || o.q_control1.0 == q,
        _ => false,
    }
}

#[inline]
fn reads_q(o: &Op, q: u64) -> bool {
    match o.kind {
        K::Z | K::Hmr | K::R => o.q_target.0 == q,
        K::CX => o.q_control1.0 == q,
        K::CZ | K::Swap => o.q_target.0 == q || o.q_control1.0 == q,
        K::CCX => o.q_control1.0 == q || o.q_control2.0 == q,
        K::CCZ => o.q_target.0 == q || o.q_control1.0 == q || o.q_control2.0 == q,
        _ => false,
    }
}

#[inline]
fn touches_q(o: &Op, q: u64) -> bool {
    o.q_target.0 == q || o.q_control1.0 == q || o.q_control2.0 == q
}

#[inline]
fn eq_cx_x(a: &Op, b: &Op) -> bool {
    a.kind == b.kind
        && a.q_control1 == b.q_control1
        && a.q_target == b.q_target
        && a.c_condition == NO_BIT
        && b.c_condition == NO_BIT
        && matches!(a.kind, K::X | K::CX)
}

/// Returns true iff `post ∘ pre == Id` as an affine GF(2) map over all touched qubits,
/// where every op in `pre` and `post` is an unconditional `X` or `CX`.
fn is_affine_inverse(pre: &[Op], post: &[Op]) -> bool {
    let mut qs: Vec<u64> = Vec::with_capacity((pre.len() + post.len()).min(64));
    for g in pre.iter().chain(post.iter()) {
        if g.c_condition != NO_BIT || !matches!(g.kind, K::X | K::CX) {
            return false;
        }
        let t = g.q_target.0;
        if t == LL {
            return false;
        }
        if !qs.contains(&t) {
            qs.push(t);
        }
        if g.kind == K::CX {
            let a = g.q_control1.0;
            if a == LL || a == t {
                return false;
            }
            if !qs.contains(&a) {
                qs.push(a);
            }
        }
    }
    let m = qs.len();
    if m > 64 {
        return false;
    }
    qs.sort_unstable();
    let mut mask = [0u64; 64];
    let mut cbit = [false; 64];
    for j in 0..m {
        mask[j] = 1u64 << j;
    }
    for g in pre.iter().chain(post.iter()) {
        let t = qs.binary_search(&g.q_target.0).unwrap();
        if g.kind == K::X {
            cbit[t] ^= true;
        } else {
            let a = qs.binary_search(&g.q_control1.0).unwrap();
            mask[t] ^= mask[a];
            cbit[t] ^= cbit[a];
        }
    }
    (0..m).all(|j| mask[j] == (1u64 << j) && !cbit[j])
}

/// Returns true iff classical bit `bt` is dead after `start` on every execution path
/// where the deleted measurement at `start` was active.
/// Tracks `PushCondition`/`PopCondition` relative depth so an overwrite inside a narrower
/// or sibling conditional scope never certifies an unconditional overwrite.
fn is_bit_dead_after(ops: &[Op], start: usize, bt: BitId) -> bool {
    if bt == NO_BIT {
        return true;
    }
    let mut rel_depth: i32 = 0;
    let mut min_rel_depth: i32 = 0;
    for g in &ops[start..] {
        if g.kind == K::PushCondition {
            if g.c_condition == bt {
                return false;
            }
            rel_depth += 1;
            continue;
        }
        if g.kind == K::PopCondition {
            rel_depth -= 1;
            if rel_depth < min_rel_depth {
                min_rel_depth = rel_depth;
            }
            continue;
        }
        if g.c_condition == bt {
            return false;
        }
        if g.c_target == bt {
            if matches!(g.kind, K::Hmr | K::BitStore0 | K::BitStore1) {
                if g.c_condition == NO_BIT && rel_depth == min_rel_depth {
                    return true;
                }
                // Conditional or narrower-scope overwrite does not cover all paths; keep scanning.
                continue;
            }
            return false;
        }
    }
    true
}

/// Returns true iff qubit `m` is provably `0` under the active condition stack at `idx`.
/// Distinguishes clean ancillas (`m >= 512` untouched from entry, or explicitly reset by a
/// dominating unconditional `R(m)`/`Hmr(m)`) from arbitrary dirty input wires (`0..512`).
fn is_clean_zero_at(ops: &[Op], idx: usize, m: u64) -> bool {
    if m == LL {
        return false;
    }
    let mut scope_reset: Vec<bool> = Vec::new();
    for k in (0..idx).rev() {
        let g = &ops[k];
        if g.kind == K::PopCondition {
            scope_reset.push(false);
            continue;
        }
        if g.kind == K::PushCondition {
            scope_reset.pop();
            continue;
        }
        if matches!(g.kind, K::R | K::Hmr) && g.q_target.0 == m {
            if g.c_condition == NO_BIT {
                if scope_reset.is_empty() {
                    return true;
                }
                if let Some(top) = scope_reset.last_mut() {
                    *top = true;
                }
            }
            continue;
        }
        if writes_q(g, m) && !scope_reset.iter().any(|&r| r) {
            return false;
        }
    }
    scope_reset.is_empty() && m >= 512
}

#[inline]
fn mk_x(t: u64) -> Op {
    Op { kind: K::X, q_control2: NO_QUBIT, q_control1: NO_QUBIT, q_target: QubitId(t), c_target: NO_BIT, c_condition: NO_BIT, r_target: NO_REG }
}
#[inline]
fn mk_z(t: u64) -> Op {
    Op { kind: K::Z, q_control2: NO_QUBIT, q_control1: NO_QUBIT, q_target: QubitId(t), c_target: NO_BIT, c_condition: NO_BIT, r_target: NO_REG }
}
#[inline]
fn mk_cx(a: u64, t: u64) -> Op {
    Op { kind: K::CX, q_control2: NO_QUBIT, q_control1: QubitId(a), q_target: QubitId(t), c_target: NO_BIT, c_condition: NO_BIT, r_target: NO_REG }
}
#[inline]
fn mk_cz(a: u64, t: u64) -> Op {
    Op { kind: K::CZ, q_control2: NO_QUBIT, q_control1: QubitId(a), q_target: QubitId(t), c_target: NO_BIT, c_condition: NO_BIT, r_target: NO_REG }
}
#[inline]
fn mk_ccx(a: u64, b: u64, t: u64) -> Op {
    Op { kind: K::CCX, q_control2: QubitId(b), q_control1: QubitId(a), q_target: QubitId(t), c_target: NO_BIT, c_condition: NO_BIT, r_target: NO_REG }
}
#[inline]
fn mk_ccz(a: u64, b: u64, t: u64) -> Op {
    Op { kind: K::CCZ, q_control2: QubitId(b), q_control1: QubitId(a), q_target: QubitId(t), c_target: NO_BIT, c_condition: NO_BIT, r_target: NO_REG }
}


/// 1b) Exact 0-T 2-Wire Comparator Phase-Apex Collapse (`ΔT = 0, ΔQ = -1`, Wave 13 L-R23).
/// Matches:
///   CCX(a, b, t); [CX(c, t);] CX(t, u); CX(t, v); CZ(u, v); CX(t, v/u); CX(t, u/v);
///   [Z(t);] [CX(c, t);] Hmr(t, bt); CZ(a, b | bt)
/// Using `(u^p)(v^p) + p ≡ uv + p(u^v) (mod 2)` with `p = c ^ ab`, `t` initially `|0>`,
/// `bt` dead after trailing `CZ(a, b | bt)`, all 5 (or 6) wires distinct.
fn match_phase_apex_2wire(ops: &[Op], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let o = &ops[i];
    if o.kind != K::CCX || o.c_condition != NO_BIT {
        return None;
    }
    let t = o.q_target.0;
    let a = o.q_control1.0;
    let b = o.q_control2.0;
    if t == a || t == b || a == b {
        return None;
    }
    let mut p = i + 1;
    if p >= ops.len() || ops[p].c_condition != NO_BIT {
        return None;
    }
    // Optional CX(c, t)
    let mut c_opt: Option<u64> = None;
    if ops[p].kind == K::CX && ops[p].q_target.0 == t {
        let c = ops[p].q_control1.0;
        if c == a || c == b || c == t {
            return None;
        }
        c_opt = Some(c);
        p += 1;
    }
    if p + 6 >= ops.len() {
        return None;
    }
    // Two CX(t, u), CX(t, v)
    let (u, v) = {
        let g1 = &ops[p];
        let g2 = &ops[p + 1];
        if g1.kind != K::CX || g1.c_condition != NO_BIT || g1.q_control1.0 != t {
            return None;
        }
        if g2.kind != K::CX || g2.c_condition != NO_BIT || g2.q_control1.0 != t {
            return None;
        }
        (g1.q_target.0, g2.q_target.0)
    };
    if u == v || u == t || v == t || u == a || u == b || v == a || v == b {
        return None;
    }
    if let Some(c) = c_opt {
        if u == c || v == c {
            return None;
        }
    }
    p += 2;
    // Optional X(u) / X(v) is NOT allowed here (keep strictly verified exact form)
    let gcz = &ops[p];
    if gcz.kind != K::CZ
        || gcz.c_condition != NO_BIT
        || !((gcz.q_control1.0 == u && gcz.q_target.0 == v) || (gcz.q_control1.0 == v && gcz.q_target.0 == u))
    {
        return None;
    }
    p += 1;
    // Two uncompute CX(t, v/u)
    let (u2, v2) = {
        let g1 = &ops[p];
        let g2 = &ops[p + 1];
        if g1.kind != K::CX || g1.c_condition != NO_BIT || g1.q_control1.0 != t {
            return None;
        }
        if g2.kind != K::CX || g2.c_condition != NO_BIT || g2.q_control1.0 != t {
            return None;
        }
        (g1.q_target.0, g2.q_target.0)
    };
    if !((u2 == u && v2 == v) || (u2 == v && v2 == u)) {
        return None;
    }
    p += 2;
    // Optional Z(t)
    let mut has_zt = false;
    if p < ops.len() && ops[p].kind == K::Z && ops[p].c_condition == NO_BIT && ops[p].q_target.0 == t {
        has_zt = true;
        p += 1;
    }
    // Matching uncompute CX(c, t)
    if let Some(c) = c_opt {
        if p >= ops.len()
            || ops[p].kind != K::CX
            || ops[p].c_condition != NO_BIT
            || ops[p].q_control1.0 != c
            || ops[p].q_target.0 != t
        {
            return None;
        }
        p += 1;
    }
    // Also allow Z(t) right after CX(c, t) or not present
    if p + 1 >= ops.len() {
        return None;
    }
    let ghm = &ops[p];
    if ghm.kind != K::Hmr || ghm.c_condition != NO_BIT || ghm.q_target.0 != t || ghm.c_target == NO_BIT {
        return None;
    }
    let bt = ghm.c_target;
    p += 1;
    let gfix = &ops[p];
    if gfix.kind != K::CZ
        || gfix.c_condition != bt
        || !((gfix.q_control1.0 == a && gfix.q_target.0 == b) || (gfix.q_control1.0 == b && gfix.q_target.0 == a))
    {
        return None;
    }
    let end_excl = p + 1;
    if !is_bit_dead_after(ops, end_excl, bt) {
        return None;
    }
    if !is_clean_zero_at(ops, i, t) {
        return None;
    }
    // Build exact replacement:
    //   Phase = uv + (c ^ ab)(u ^ v) [+ (c ^ ab) if !has_zt]
    let mut rep = Vec::with_capacity(8);
    rep.push(mk_cz(u, v));
    if let Some(c) = c_opt {
        rep.push(mk_cz(c, u));
        rep.push(mk_cz(c, v));
    }
    rep.push(mk_cx(v, u));
    rep.push(mk_ccz(a, b, u));
    rep.push(mk_cx(v, u));
    if !has_zt {
        if let Some(c) = c_opt {
            rep.push(mk_z(c));
        }
        rep.push(mk_cz(a, b));
    }
    Some((i, end_excl, rep))
}

#[cfg(test)]
#[test]
fn test_phase_apex_2wire_exhaustive() {
    use crate::circuit::OperationType as OpK;
    // Exhaustive over all 2^5 = 32 basis inputs (a=0, b=1, c=2, u=3, v=4), t=5 (clean |0>), 2 Hmr coins,
    // and all 4 (has_c, has_zt) variants = 256 cases.
    fn run_seq(seq: &[Op], init: u8, coin: u8) -> (u8, u8) {
        let mut q = init;
        let mut ph = 0u8;
        let mut bit = 0u8;
        for o in seq {
            if o.c_condition != NO_BIT && ((bit >> o.c_condition.0) & 1) == 0 {
                continue;
            }
            match o.kind {
                OpK::Z => ph ^= (q >> o.q_target.0) & 1,
                OpK::CX => q ^= ((q >> o.q_control1.0) & 1) << o.q_target.0,
                OpK::CZ => ph ^= ((q >> o.q_control1.0) & 1) & ((q >> o.q_target.0) & 1),
                OpK::CCX => q ^= (((q >> o.q_control1.0) & 1) & ((q >> o.q_control2.0) & 1)) << o.q_target.0,
                OpK::CCZ => ph ^= ((q >> o.q_control1.0) & 1) & ((q >> o.q_control2.0) & 1) & ((q >> o.q_target.0) & 1),
                OpK::R => {
                    q &= !(1 << o.q_target.0);
                }
                OpK::Hmr => {
                    let qt = (q >> o.q_target.0) & 1;
                    ph ^= qt & coin;
                    q &= !(1 << o.q_target.0);
                    bit = (bit & !(1 << o.c_target.0)) | (coin << o.c_target.0);
                }
                _ => panic!("unexpected op {:?}", o.kind),
            }
        }
        (q, ph)
    }
    for has_c in [false, true] {
        for has_zt in [false, true] {
            let mut ops = Vec::new();
            let mut rst = Op::empty();
            rst.kind = OpK::R; rst.q_target = QubitId(5);
            ops.push(rst);
            ops.push(mk_ccx(0, 1, 5));
            if has_c { ops.push(mk_cx(2, 5)); }
            ops.push(mk_cx(5, 3));
            ops.push(mk_cx(5, 4));
            ops.push(mk_cz(3, 4));
            ops.push(mk_cx(5, 4));
            ops.push(mk_cx(5, 3));
            if has_zt { ops.push(mk_z(5)); }
            if has_c { ops.push(mk_cx(2, 5)); }
            let mut hm = Op::empty();
            hm.kind = OpK::Hmr; hm.q_target = QubitId(5); hm.c_target = BitId(0);
            ops.push(hm);
            let mut fix = mk_cz(0, 1);
            fix.c_condition = BitId(0);
            ops.push(fix);
            let (s, e, rep) = match_phase_apex_2wire(&ops, 1).expect("must match");
            assert_eq!((s, e), (1, ops.len()));
            for init in 0..32u8 {
                for coin in 0..2u8 {
                    let (q0, p0) = run_seq(&ops[1..], init, coin);
                    let (q1, p1) = run_seq(&rep, init, coin);
                    assert_eq!((q0, p0), (q1, p1), "has_c={has_c} has_zt={has_zt} init={init} coin={coin}");
                    assert_eq!(q1, init);
                }
            }
        }
    }
}

/// 1) Exact 0-T Phase-Apex Collapse (`ΔT = 0, ΔQ = -1`).
fn match_phase_apex(ops: &[Op], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let o = &ops[i];
    if o.kind != K::CCX || o.c_condition != NO_BIT {
        return None;
    }
    let t = o.q_target.0;
    let q1 = o.q_control1.0;
    let q2 = o.q_control2.0;
    if t == q1 || t == q2 || q1 == q2 {
        return None;
    }

    let mut u = usize::MAX;
    for k in (i + 1)..(i + 16).min(ops.len().saturating_sub(4)) {
        if ops[k].kind == K::CX
            && ops[k].c_condition == NO_BIT
            && ops[k].q_target.0 == t
            && (ops[k].q_control1.0 == q1 || ops[k].q_control1.0 == q2)
            && ops[k + 1].kind == K::Z
            && ops[k + 1].c_condition == NO_BIT
            && ops[k + 1].q_target.0 == t
            && ops[k + 2].kind == K::CX
            && ops[k + 2].c_condition == NO_BIT
            && ops[k + 2].q_control1.0 == t
        {
            u = k;
            break;
        }
    }
    if u == usize::MAX {
        return None;
    }
    let prep_len = u - (i + 1);
    if prep_len == 0 || i < prep_len {
        return None;
    }
    let s = i - prep_len;
    let c = ops[u].q_control1.0;
    let b = if c == q1 { q2 } else { q1 };
    let w = ops[u + 2].q_target.0;
    if w == c || w == t {
        return None;
    }
    let w_is_b = w == b;

    for k in s..i {
        let g = &ops[k];
        if !matches!(g.kind, K::X | K::CX) || g.c_condition != NO_BIT || touches_q(g, t) || (!w_is_b && touches_q(g, w)) {
            return None;
        }
    }
    for k in (i + 1)..u {
        let g = &ops[k];
        if !matches!(g.kind, K::X | K::CX) || g.c_condition != NO_BIT || touches_q(g, t) || (!w_is_b && touches_q(g, w)) {
            return None;
        }
    }
    if !is_affine_inverse(&ops[s..i], &ops[(i + 1)..u]) {
        return None;
    }

    let mut p = u + 3;
    let mut s_wires: Vec<u64> = Vec::new();
    let mut r_wires: Vec<u64> = Vec::new();
    let mut has_xw = false;
    let mut has_xt = false;
    let mut found_cz = false;
    while p < (u + 24).min(ops.len()) {
        let g = &ops[p];
        if g.c_condition != NO_BIT {
            return None;
        }
        if g.kind == K::CX && g.q_target.0 == w && g.q_control1.0 != t {
            s_wires.push(g.q_control1.0);
            p += 1;
        } else if g.kind == K::CX && g.q_target.0 == t && g.q_control1.0 != w {
            r_wires.push(g.q_control1.0);
            p += 1;
        } else if g.kind == K::X && g.q_target.0 == w && !has_xw {
            has_xw = true;
            p += 1;
        } else if g.kind == K::X && g.q_target.0 == t && !has_xt {
            has_xt = true;
            p += 1;
        } else if g.kind == K::CZ
            && ((g.q_control1.0 == w && g.q_target.0 == t) || (g.q_control1.0 == t && g.q_target.0 == w))
        {
            found_cz = true;
            break;
        } else {
            return None;
        }
    }
    if !found_cz {
        return None;
    }
    p += 1;
    // Match commuting un-prep of (X(w), X(t), CX(rw, t)) before CX(t, w)
    let mut un_xw = false;
    let mut un_xt = false;
    let mut un_r: Vec<u64> = Vec::new();
    let mut un_s_pre: Vec<u64> = Vec::new();
    while p < ops.len() {
        let g = &ops[p];
        if g.c_condition != NO_BIT {
            return None;
        }
        if g.kind == K::CX && g.q_control1.0 == t && g.q_target.0 == w {
            break;
        } else if g.kind == K::X && g.q_target.0 == w && !un_xw {
            un_xw = true;
            p += 1;
        } else if g.kind == K::X && g.q_target.0 == t && !un_xt {
            un_xt = true;
            p += 1;
        } else if g.kind == K::CX && g.q_target.0 == t && g.q_control1.0 != w {
            un_r.push(g.q_control1.0);
            p += 1;
        } else if g.kind == K::CX && g.q_target.0 == w && g.q_control1.0 != t {
            un_s_pre.push(g.q_control1.0);
            p += 1;
        } else {
            return None;
        }
    }
    if un_xw != has_xw || un_xt != has_xt {
        return None;
    }
    let mut r_sorted = r_wires.clone();
    r_sorted.sort_unstable();
    un_r.sort_unstable();
    if un_r != r_sorted {
        return None;
    }
    if p >= ops.len() || ops[p].kind != K::CX || ops[p].q_control1.0 != t || ops[p].q_target.0 != w || ops[p].c_condition != NO_BIT {
        return None;
    }
    p += 1;
    let mut un_s = un_s_pre;
    while un_s.len() < s_wires.len() {
        if p >= ops.len() || ops[p].kind != K::CX || ops[p].q_target.0 != w || ops[p].q_control1.0 == t || ops[p].c_condition != NO_BIT {
            return None;
        }
        un_s.push(ops[p].q_control1.0);
        p += 1;
    }
    let mut s_sorted = s_wires.clone();
    s_sorted.sort_unstable();
    un_s.sort_unstable();
    if un_s != s_sorted {
        return None;
    }
    if p >= ops.len() || ops[p].kind != K::CX || ops[p].q_control1.0 != c || ops[p].q_target.0 != t || ops[p].c_condition != NO_BIT {
        return None;
    }
    p += 1;
    if p >= ops.len() || ops[p].kind != K::Hmr || ops[p].q_target.0 != t || ops[p].c_condition != NO_BIT || ops[p].c_target == NO_BIT {
        return None;
    }
    let bt = ops[p].c_target;
    p += 1;
    if p + prep_len + 1 + prep_len > ops.len() {
        return None;
    }
    for k in 0..prep_len {
        if !eq_cx_x(&ops[p + k], &ops[s + k]) {
            return None;
        }
    }
    let cz2 = &ops[p + prep_len];
    if cz2.kind != K::CZ
        || cz2.c_condition != bt
        || !((cz2.q_control1.0 == c && cz2.q_target.0 == b) || (cz2.q_control1.0 == b && cz2.q_target.0 == c))
    {
        return None;
    }
    for k in 0..prep_len {
        if !eq_cx_x(&ops[p + prep_len + 1 + k], &ops[i + 1 + k]) {
            return None;
        }
    }
    let end_excl = p + prep_len + 1 + prep_len;

    if !is_bit_dead_after(ops, p + prep_len + 1, bt) {
        return None;
    }
    if !is_clean_zero_at(ops, i, t) {
        return None;
    }
    if s_wires.iter().any(|&x| x == c || x == b || x == w || x == t) {
        return None;
    }
    if r_wires.iter().any(|&x| x == c || x == b || x == w || x == t) {
        return None;
    }

    if w_is_b {
        // Verify ops[s..i] is strictly CX(c, b) before P_X(c), then use exact identity:
        //   (B^C)(C^X)(B^K) == (B^C)(C^X)(X^K)  (since (B^C)(C^X)!=0 => B==X!)
        let mut saw_cb = false;
        let mut x_wires: Vec<u64> = Vec::new();
        let mut has_xx = false;
        for k in s..i {
            let g = &ops[k];
            if g.kind == K::CX && g.q_control1.0 == c && g.q_target.0 == b && !saw_cb {
                if !x_wires.is_empty() || has_xx {
                    return None;
                }
                saw_cb = true;
            } else if g.kind == K::CX && g.q_target.0 == c && g.q_control1.0 != b && g.q_control1.0 != c {
                x_wires.push(g.q_control1.0);
            } else if g.kind == K::X && g.q_target.0 == c && !has_xx {
                has_xx = true;
            } else {
                return None;
            }
        }
        if !saw_cb {
            return None;
        }
        // Compute XOR multiset of (S ^ R ^ X)
        let mut parity: HashMap<u64, u8> = HashMap::new();
        for &qw in s_wires.iter().chain(r_wires.iter()).chain(x_wires.iter()) {
            *parity.entry(qw).or_insert(0) ^= 1;
        }
        let mut xk_wires: Vec<u64> = parity.into_iter().filter(|&(_, p)| p == 1).map(|(qw, _)| qw).collect();
        xk_wires.sort_unstable();
        let k0 = match xk_wires.iter().copied().find(|&qw| {
            qw != b
                && qw != c
                && qw != t
                && !x_wires.contains(&qw)
                && !ops[(i + 1)..u].iter().any(|g| touches_q(g, qw))
        }) {
            Some(v) => v,
            None => return None,
        };
        let k_x = has_xw ^ has_xt ^ has_xx;
        let mut rep = Vec::with_capacity(48);
        // 1) Phase (B ^ S ^ xw)(R ^ xt)
        for &sw in &s_wires {
            rep.push(mk_cx(sw, b));
        }
        if has_xw {
            rep.push(mk_x(b));
        }
        for &rw in &r_wires {
            rep.push(mk_cz(rw, b));
        }
        if has_xt {
            rep.push(mk_z(b));
        }
        if has_xw {
            rep.push(mk_x(b));
        }
        for &sw in &s_wires {
            rep.push(mk_cx(sw, b));
        }
        // 2) Phase C * (B ^ S ^ xw ^ R ^ xt)
        rep.push(mk_cz(c, b));
        for &sw in &s_wires {
            rep.push(mk_cz(c, sw));
        }
        for &rw in &r_wires {
            rep.push(mk_cz(c, rw));
        }
        if has_xw ^ has_xt {
            rep.push(mk_z(c));
        }
        // 3) Phase (B ^ C)(C ^ X)(X ^ K) via single CCZ(c, b, k0)
        for &kw in &xk_wires {
            if kw != k0 {
                rep.push(mk_cx(kw, k0));
            }
        }
        if k_x {
            rep.push(mk_x(k0));
        }
        rep.extend_from_slice(&ops[s..i]);
        rep.push(mk_ccz(c, b, k0));
        rep.extend_from_slice(&ops[(i + 1)..u]);
        if k_x {
            rep.push(mk_x(k0));
        }
        for &kw in &xk_wires {
            if kw != k0 {
                rep.push(mk_cx(kw, k0));
            }
        }
        return Some((s, end_excl, rep));
    }

    let mut rep = Vec::with_capacity(2 * prep_len + 2 * s_wires.len() + 3 * r_wires.len() + 10);
    for &sw in &s_wires {
        rep.push(mk_cx(sw, w));
    }
    if has_xw {
        rep.push(mk_x(w));
    }
    for &rw in &r_wires {
        rep.push(mk_cz(rw, w));
    }
    if has_xt {
        rep.push(mk_z(w));
    }
    for &rw in &r_wires {
        rep.push(mk_cx(rw, w));
    }
    if has_xt {
        rep.push(mk_x(w));
    }
    rep.push(mk_cz(c, w));
    rep.extend_from_slice(&ops[s..i]);
    rep.push(mk_ccz(c, b, w));
    rep.extend_from_slice(&ops[(i + 1)..u]);
    if has_xt {
        rep.push(mk_x(w));
    }
    for &rw in &r_wires {
        rep.push(mk_cx(rw, w));
    }
    if has_xw {
        rep.push(mk_x(w));
    }
    for &sw in &s_wires {
        rep.push(mk_cx(sw, w));
    }

    Some((s, end_excl, rep))
}

/// Parameterized exact 0-T Commuting-Slide (`ΔT = 0, ΔQ = -1`):
/// Slides a mirror-conjugated `CCX` block `[i-r..=i+r]` (`r <= max_r`) past an imminent
/// unconditional `Hmr(w)` (or disjoint slot-releasing `R(w)` when `allow_r` is true)
/// within `+max_reach` ops, preserving barriers, final 96 tail gates, and measurement order.
fn match_commuting_slide_with(
    ops: &[Op],
    i: usize,
    max_r: usize,
    max_reach: usize,
    allow_r: bool,
) -> Option<(usize, usize, Vec<Op>)> {
    let o = &ops[i];
    if o.kind != K::CCX || o.c_condition != NO_BIT {
        return None;
    }
    let t = o.q_target.0;
    let c1 = o.q_control1.0;
    let c2 = o.q_control2.0;
    if t == c1 || t == c2 || c1 == c2 {
        return None;
    }

    for r in 0..=max_r {
        if i < r || i + r >= ops.len() {
            break;
        }
        let lo = i - r;
        let hi = i + r;
        if r > 0 {
            let mut mirror_ok = true;
            for k in 1..=r {
                let a = &ops[i - k];
                let b = &ops[i + k];
                if !eq_cx_x(a, b) || touches_q(a, t) {
                    mirror_ok = false;
                    break;
                }
            }
            if !mirror_ok {
                continue;
            }
        }
        let mut read_set = vec![c1, c2];
        for k in lo..=hi {
            if k == i {
                continue;
            }
            let g = &ops[k];
            for qid in [g.q_control1, g.q_target] {
                if qid != NO_QUBIT && !read_set.contains(&qid.0) {
                    read_set.push(qid.0);
                }
            }
        }
        let max_h = (hi + max_reach).min(ops.len().saturating_sub(97));
        for h in (hi + 1)..=max_h {
            let g = &ops[h];
            if matches!(
                g.kind,
                K::PushCondition | K::PopCondition | K::Register | K::AppendToRegister | K::DebugPrint
            ) {
                break;
            }
            let is_release = g.c_condition == NO_BIT
                && !touches_q(g, t)
                && !read_set.contains(&g.q_target.0)
                && (g.kind == K::Hmr
                    || (allow_r && g.kind == K::R && !is_clean_zero_at(ops, h, g.q_target.0)));
            if is_release {
                let mut rep = Vec::with_capacity(h - lo + 1);
                rep.extend_from_slice(&ops[(hi + 1)..=h]);
                rep.extend_from_slice(&ops[lo..=hi]);
                return Some((lo, h + 1, rep));
            }
            if reads_q(g, t) || read_set.iter().any(|&q| writes_q(g, q)) {
                break;
            }
        }
    }
    None
}

/// 2a) Fast 0-T Commuting-Slide (`r <= 10`, reach `+40`, `Hmr` only).
fn match_commuting_slide(ops: &[Op], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    match_commuting_slide_with(ops, i, 10, 40, false)
}

/// 2b) Widened 0-T Commuting-Slide fallback (`r <= 24`, reach `+160`, `Hmr` or slot-releasing `R`).
fn match_commuting_slide_wide(ops: &[Op], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    match_commuting_slide_with(ops, i, 24, 160, true)
}

/// 3) Exact +1-T General Gidney->Cuccaro (`ΔT = +1, ΔQ = -1`).
fn match_gidney_cuccaro(ops: &[Op], prog: &[Gate], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let lo = i.saturating_sub(32);
    for s in (lo..i).rev() {
        if s + 3 >= i {
            continue;
        }
        let (g0, g1, g2, g3) = (prog[s], prog[s + 1], prog[s + 2], prog[s + 3]);
        if g0.k != 8 || g1.k != 8 || g2.k != 13 || g3.k != 8 {
            continue;
        }
        if g0.cond != LL || g1.cond != LL || g2.cond != LL || g3.cond != LL {
            continue;
        }
        let (c, a0, b0, m) = (g0.a, g0.t, g1.t, g2.t);
        if g1.a != c || a0 == b0 || m == c || m == a0 || m == b0 {
            continue;
        }
        if !((g2.a == a0 && g2.b == b0) || (g2.a == b0 && g2.b == a0)) {
            continue;
        }
        if g3.a != c || g3.t != m {
            continue;
        }
        let hi = (s + 96).min(prog.len().saturating_sub(6));
        for e in (i + 1)..=hi {
            let (e0, e1) = (prog[e], prog[e + 1]);
            if !(e0.k == 8 && e0.a == c && e0.t == m && e0.cond == LL && e1.k == 12 && e1.t == m && e1.cond == LL && e1.bt != LL) {
                continue;
            }
            let bt = e1.bt;
            // Support both inline CZ(a0,b0 if bt) [tail_len=6] and PushCondition(bt); CZ(a0,b0); PopCondition [tail_len=8]
            let (post_cz, end_excl) = if e + 5 < prog.len()
                && prog[e + 2].k == 9
                && prog[e + 2].cond == bt
                && ((prog[e + 2].a == a0 && prog[e + 2].t == b0) || (prog[e + 2].a == b0 && prog[e + 2].t == a0))
            {
                (e + 3, e + 6)
            } else if e + 7 < prog.len()
                && prog[e + 2].k == 15
                && prog[e + 2].cond == bt
                && prog[e + 3].k == 9
                && prog[e + 3].cond == LL
                && ((prog[e + 3].a == a0 && prog[e + 3].t == b0) || (prog[e + 3].a == b0 && prog[e + 3].t == a0))
                && prog[e + 4].k == 16
            {
                (e + 5, e + 8)
            } else {
                continue;
            };
            let (e3, e4, e5) = (prog[post_cz], prog[post_cz + 1], prog[post_cz + 2]);
            if e3.k == 8
                && e3.cond == LL
                && ((e3.a == a0 && e3.t == b0) || (e3.a == b0 && e3.t == a0))
                && e4.k == 8
                && e4.cond == LL
                && e4.a == c
                && e5.k == 8
                && e5.cond == LL
                && e5.a == c
                && ((e4.t == a0 && e5.t == b0) || (e4.t == b0 && e5.t == a0))
            {
                let mut depth = 0i32;
                let mut inner_ok = true;
                for k in (s + 4)..e {
                    let g = prog[k];
                    if g.k == 15 {
                        depth += 1;
                    } else if g.k == 16 {
                        depth -= 1;
                        if depth < 0 {
                            inner_ok = false;
                            break;
                        }
                    }
                    if g.a == c || g.b == c || g.t == c {
                        inner_ok = false;
                        break;
                    }
                    if g.a == a0 || g.b == a0 || g.t == a0 {
                        inner_ok = false;
                        break;
                    }
                    if g.a == b0 || g.b == b0 || g.t == b0 {
                        inner_ok = false;
                        break;
                    }
                    if modifies_wire(g, m) {
                        inner_ok = false;
                        break;
                    }
                }
                if !inner_ok || depth != 0 {
                    continue;
                }
                if !is_bit_dead_after(ops, post_cz, ops[e + 1].c_target) {
                    continue;
                }
                if !is_clean_zero_at(ops, s + 2, m) {
                    continue;
                }
                let keep = e3.a;
                let sum = e3.t;
                let mut rep = Vec::with_capacity((e - (s + 4)) + 6);
                rep.push(mk_cx(keep, sum));
                rep.push(mk_cx(keep, c));
                rep.push(mk_ccx(c, sum, keep));
                for k in (s + 4)..e {
                    let mut op = ops[k];
                    if op.q_control1.0 == m {
                        op.q_control1 = QubitId(keep);
                    }
                    if op.q_control2.0 == m {
                        op.q_control2 = QubitId(keep);
                    }
                    if op.q_target.0 == m {
                        op.q_target = QubitId(keep);
                    }
                    rep.push(op);
                }
                rep.push(mk_ccx(c, sum, keep));
                rep.push(mk_cx(keep, c));
                rep.push(mk_cx(c, sum));
                return Some((s, end_excl, rep));
            }
        }
    }
    None
}

/// Helper: collect a commuting prep block on `target` (`CX(w, target)` + optional `X(target)`).
/// Returns `(wires_sorted_unique, has_x)` if valid (no duplicates, no control == target/forbid).
fn parse_xor_prep(ops: &[Op], lo: usize, hi: usize, target: u64, forbid: u64) -> Option<(Vec<u64>, bool)> {
    if lo >= hi || hi - lo > 16 {
        return None;
    }
    let mut wires: Vec<u64> = Vec::with_capacity(hi - lo);
    let mut has_x = false;
    for k in lo..hi {
        let g = &ops[k];
        if g.c_condition != NO_BIT {
            return None;
        }
        if g.kind == K::CX && g.q_target.0 == target {
            let w = g.q_control1.0;
            if w == target || w == forbid || wires.contains(&w) {
                return None;
            }
            wires.push(w);
        } else if g.kind == K::X && g.q_target.0 == target && !has_x {
            has_x = true;
        } else {
            return None;
        }
    }
    wires.sort_unstable();
    Some((wires, has_x))
}

/// 4) Exact +1-T Folded-Operand Gidney->Cuccaro (`ΔT = +1, ΔQ = -1, -1 Hmr`):
/// Handles folded carry steps `CX(c,a); P_B(c); CCX(a,c,m); P_B(c); CX(c,a); CX(c,m); [inner(m)];
/// CX(c,m); Hmr(m,bt); CX(c,a); P_B(c); CZ(a,c if bt); P_B(c); CX(c,a); [P_B(a); CX(c,a)]`
/// by borrowing an untouched wire `b0 in B` to hold `MAJ(a, B, c)` in-place.
fn match_folded_gidney_cuccaro(ops: &[Op], prog: &[Gate], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let lo = i.saturating_sub(64);
    for s in (lo..i).rev() {
        let g0 = &ops[s];
        if g0.kind != K::CX || g0.c_condition != NO_BIT {
            continue;
        }
        let c = g0.q_control1.0;
        let a = g0.q_target.0;
        if c == a {
            continue;
        }
        // Find CCX(a, c, m) within s+2 .. min(i, s+18)
        let max_ccx = i.min(s + 18);
        let mut ccx_idx = usize::MAX;
        for k in (s + 2)..max_ccx {
            let g = &ops[k];
            if g.kind == K::CCX
                && g.c_condition == NO_BIT
                && ((g.q_control1.0 == a && g.q_control2.0 == c)
                    || (g.q_control1.0 == c && g.q_control2.0 == a))
            {
                ccx_idx = k;
                break;
            }
            if !matches!(g.kind, K::CX | K::X) || g.c_condition != NO_BIT || g.q_target.0 != c {
                break;
            }
        }
        if ccx_idx == usize::MAX {
            continue;
        }
        let m = ops[ccx_idx].q_target.0;
        if m == a || m == c {
            continue;
        }
        let plen = ccx_idx - (s + 1);
        let (b_wires, has_x) = match parse_xor_prep(ops, s + 1, ccx_idx, c, a) {
            Some(v) if !v.0.is_empty() && !v.0.contains(&m) => v,
            _ => continue,
        };
        let fwd_end = ccx_idx + 1 + plen + 2;
        if fwd_end > i || fwd_end >= ops.len() {
            continue;
        }
        // Check symmetric un-prep on c, then CX(c,a), then CX(c,m)
        if parse_xor_prep(ops, ccx_idx + 1, ccx_idx + 1 + plen, c, a) != Some((b_wires.clone(), has_x)) {
            continue;
        }
        let ga = &ops[ccx_idx + 1 + plen];
        let gm = &ops[ccx_idx + 2 + plen];
        if ga.kind != K::CX || ga.c_condition != NO_BIT || ga.q_control1.0 != c || ga.q_target.0 != a {
            continue;
        }
        if gm.kind != K::CX || gm.c_condition != NO_BIT || gm.q_control1.0 != c || gm.q_target.0 != m {
            continue;
        }
        // Scan forward for CX(c,m); Hmr(m, bt) after i
        let max_e = (s + 180).min(ops.len().saturating_sub(2 * plen + 6));
        for e in (i + 1)..=max_e {
            let e0 = &ops[e];
            let e1 = &ops[e + 1];
            if e0.kind != K::CX || e0.c_condition != NO_BIT || e0.q_control1.0 != c || e0.q_target.0 != m {
                continue;
            }
            if e1.kind != K::Hmr || e1.c_condition != NO_BIT || e1.q_target.0 != m || e1.c_target == NO_BIT {
                continue;
            }
            let bt = e1.c_target;
            let e2 = &ops[e + 2];
            if e2.kind != K::CX || e2.c_condition != NO_BIT || e2.q_control1.0 != c || e2.q_target.0 != a {
                continue;
            }
            let cz_idx = e + 3 + plen;
            if cz_idx + 1 + plen >= ops.len() {
                continue;
            }
            if parse_xor_prep(ops, e + 3, cz_idx, c, a) != Some((b_wires.clone(), has_x)) {
                continue;
            }
            let cz = &ops[cz_idx];
            if cz.kind != K::CZ
                || cz.c_condition != bt
                || !((cz.q_control1.0 == a && cz.q_target.0 == c)
                    || (cz.q_control1.0 == c && cz.q_target.0 == a))
            {
                continue;
            }
            if parse_xor_prep(ops, cz_idx + 1, cz_idx + 1 + plen, c, a) != Some((b_wires.clone(), has_x)) {
                continue;
            }
            let post_a = &ops[cz_idx + 1 + plen];
            if post_a.kind != K::CX || post_a.c_condition != NO_BIT || post_a.q_control1.0 != c || post_a.q_target.0 != a {
                continue;
            }
            let p_after = cz_idx + 2 + plen;
            // Check optional sum write: P_B(a) + CX(c, a) in any commuting order
            let mut does_sum = false;
            let mut end_excl = p_after;
            if p_after + plen + 1 <= ops.len() {
                let mut sum_wires: Vec<u64> = Vec::with_capacity(plen + 1);
                let mut sum_x = false;
                let mut sum_c = false;
                let mut ok = true;
                for k in p_after..(p_after + plen + 1) {
                    let g = &ops[k];
                    if g.c_condition != NO_BIT || g.q_target.0 != a {
                        ok = false;
                        break;
                    }
                    if g.kind == K::CX {
                        let w = g.q_control1.0;
                        if w == c && !sum_c {
                            sum_c = true;
                        } else if !sum_wires.contains(&w) {
                            sum_wires.push(w);
                        } else {
                            ok = false;
                            break;
                        }
                    } else if g.kind == K::X && !sum_x {
                        sum_x = true;
                    } else {
                        ok = false;
                        break;
                    }
                }
                sum_wires.sort_unstable();
                if ok && sum_c && sum_x == has_x && sum_wires == b_wires {
                    does_sum = true;
                    end_excl = p_after + plen + 1;
                }
            }
            // Verify inner [fwd_end .. e) safety
            let mut inner_ok = true;
            for k in fwd_end..e {
                let g = &ops[k];
                if matches!(g.kind, K::PushCondition | K::PopCondition)
                    || touches_q(g, a)
                    || touches_q(g, c)
                {
                    inner_ok = false;
                    break;
                }
                if modifies_wire(prog[k], m) {
                    inner_ok = false;
                    break;
                }
            }
            if !inner_ok {
                continue;
            }
            // Verify bt is dead after cz_idx and incoming m is provably zero at compute CCX
            if !is_bit_dead_after(ops, cz_idx + 1, bt) {
                continue;
            }
            if !is_clean_zero_at(ops, ccx_idx, m) {
                continue;
            }
            // Pick a wire b0 in b_wires that is NOT touched in inner, while all other b_wires are NOT modified in inner
            let mut chosen_b0 = u64::MAX;
            for &cand in &b_wires {
                let cand_untouched = (fwd_end..e).all(|k| !touches_q(&ops[k], cand));
                if !cand_untouched {
                    continue;
                }
                let rest_unmod = b_wires.iter().all(|&w| {
                    w == cand || (fwd_end..e).all(|k| !modifies_wire(prog[k], w))
                });
                if rest_unmod {
                    chosen_b0 = cand;
                    break;
                }
            }
            if chosen_b0 == u64::MAX {
                continue;
            }
            // Build exact folded Cuccaro replacement
            let mut rep = Vec::with_capacity((e - fwd_end) + 2 * plen + 8);
            for &w in &b_wires {
                if w != chosen_b0 {
                    rep.push(mk_cx(w, chosen_b0));
                }
            }
            if has_x {
                rep.push(mk_x(chosen_b0));
            }
            rep.push(mk_cx(chosen_b0, a));
            rep.push(mk_cx(chosen_b0, c));
            rep.push(mk_ccx(c, a, chosen_b0));
            for k in fwd_end..e {
                let mut op = ops[k];
                if op.q_control1.0 == m {
                    op.q_control1 = QubitId(chosen_b0);
                }
                if op.q_control2.0 == m {
                    op.q_control2 = QubitId(chosen_b0);
                }
                if op.q_target.0 == m {
                    op.q_target = QubitId(chosen_b0);
                }
                rep.push(op);
            }
            rep.push(mk_ccx(c, a, chosen_b0));
            rep.push(mk_cx(chosen_b0, c));
            if does_sum {
                rep.push(mk_cx(c, a));
            } else {
                rep.push(mk_cx(chosen_b0, a));
            }
            if has_x {
                rep.push(mk_x(chosen_b0));
            }
            for &w in &b_wires {
                if w != chosen_b0 {
                    rep.push(mk_cx(w, chosen_b0));
                }
            }
            return Some((s, end_excl, rep));
        }
    }
    None
}

// With p = B2 and d dirty, add a*B2 ^ (a^B2)*d in one CCX:
//   (a ^ d) * (p ^ d) ^ d = a*p ^ (a ^ p)*d  (since d*d = d over GF(2)).
fn fused_dirty_product(rep: &mut Vec<Op>, a: u64, p: u64, d: u64, dst: u64) {
    rep.push(mk_cx(d, a));
    rep.push(mk_cx(d, p));
    rep.push(mk_ccx(a, p, dst));
    rep.push(mk_cx(d, p));
    rep.push(mk_cx(d, a));
    rep.push(mk_cx(d, dst));
}

/// 5) Exact Bona Dirty-Ancilla Linear Toggle (`ΔT = +2, ΔQ = -1, -1 Hmr, guarded clean-m`):
/// Eliminates a short-lived folded-carry ancilla `m = MAJ(a, B, c)` whose entire inner body
/// `[fwd_end .. e)` is a single linear-in-`m` folded step (`dst ^= MAJ(a2, B2, m)`, optional
/// `a2 ^= B2 ^ m`), by toggling an untouched input qubit `d in 0..512` (`d := D ^ m`, then
/// restoring `d := D`). Matches both directly at `ccx_idx == i` and enclosing `fwd_end <= i`.
fn match_bona_dirty_step(ops: &[Op], _prog: &[Gate], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let lo = i.saturating_sub(40);
    for s in (lo..=i.saturating_sub(1)).rev() {
        let g0 = &ops[s];
        if g0.kind != K::CX || g0.c_condition != NO_BIT {
            continue;
        }
        let c = g0.q_control1.0;
        let a = g0.q_target.0;
        if c == a {
            continue;
        }
        let max_ccx = (i + 1).min(s + 18).min(ops.len());
        let mut ccx_idx = usize::MAX;
        for k in (s + 1)..max_ccx {
            let g = &ops[k];
            if g.kind == K::CCX
                && g.c_condition == NO_BIT
                && ((g.q_control1.0 == a && g.q_control2.0 == c)
                    || (g.q_control1.0 == c && g.q_control2.0 == a))
            {
                ccx_idx = k;
                break;
            }
            if !matches!(g.kind, K::CX | K::X) || g.c_condition != NO_BIT || g.q_target.0 != c {
                break;
            }
        }
        if ccx_idx == usize::MAX {
            continue;
        }
        let m = ops[ccx_idx].q_target.0;
        if m == a || m == c {
            continue;
        }
        let plen = ccx_idx - (s + 1);
        let (b_wires, has_x) = if plen == 0 {
            (Vec::new(), false)
        } else {
            match parse_xor_prep(ops, s + 1, ccx_idx, c, a) {
                Some(v) if !v.0.contains(&m) => v,
                _ => continue,
            }
        };
        let fwd_end = ccx_idx + 1 + plen + 2;
        if fwd_end >= ops.len() || (ccx_idx != i && fwd_end > i) {
            continue;
        }
        if plen > 0 && parse_xor_prep(ops, ccx_idx + 1, ccx_idx + 1 + plen, c, a) != Some((b_wires.clone(), has_x)) {
            continue;
        }
        let ga = &ops[ccx_idx + 1 + plen];
        let gm = &ops[ccx_idx + 2 + plen];
        if ga.kind != K::CX || ga.c_condition != NO_BIT || ga.q_control1.0 != c || ga.q_target.0 != a {
            continue;
        }
        if gm.kind != K::CX || gm.c_condition != NO_BIT || gm.q_control1.0 != c || gm.q_target.0 != m {
            continue;
        }
        // Scan forward for CX(c, m); Hmr(m, bt) within +80 ops
        let max_e = (fwd_end + 80).min(ops.len().saturating_sub(2 * plen + 6));
        let min_e = (i + 1).max(fwd_end + 4);
        if min_e > max_e {
            continue;
        }
        for e in min_e..=max_e {
            let e0 = &ops[e];
            let e1 = &ops[e + 1];
            if e0.kind != K::CX || e0.c_condition != NO_BIT || e0.q_control1.0 != c || e0.q_target.0 != m {
                continue;
            }
            if e1.kind != K::Hmr || e1.c_condition != NO_BIT || e1.q_target.0 != m || e1.c_target == NO_BIT {
                continue;
            }
            let bt = e1.c_target;
            let e2 = &ops[e + 2];
            if e2.kind != K::CX || e2.c_condition != NO_BIT || e2.q_control1.0 != c || e2.q_target.0 != a {
                continue;
            }
            let cz_idx = e + 3 + plen;
            if cz_idx + 1 + plen >= ops.len() {
                continue;
            }
            if plen > 0 && parse_xor_prep(ops, e + 3, cz_idx, c, a) != Some((b_wires.clone(), has_x)) {
                continue;
            }
            let cz = &ops[cz_idx];
            if cz.kind != K::CZ
                || cz.c_condition != bt
                || !((cz.q_control1.0 == a && cz.q_target.0 == c)
                    || (cz.q_control1.0 == c && cz.q_target.0 == a))
            {
                continue;
            }
            if plen > 0 && parse_xor_prep(ops, cz_idx + 1, cz_idx + 1 + plen, c, a) != Some((b_wires.clone(), has_x)) {
                continue;
            }
            let post_a = &ops[cz_idx + 1 + plen];
            if post_a.kind != K::CX || post_a.c_condition != NO_BIT || post_a.q_control1.0 != c || post_a.q_target.0 != a {
                continue;
            }
            let p_after = cz_idx + 2 + plen;
            let mut outer_does_sum = false;
            let mut end_excl = p_after;
            if p_after + plen + 1 <= ops.len() {
                let mut sum_wires: Vec<u64> = Vec::with_capacity(plen + 1);
                let mut sum_x = false;
                let mut sum_c = false;
                let mut ok = true;
                for k in p_after..(p_after + plen + 1) {
                    let g = &ops[k];
                    if g.c_condition != NO_BIT || g.q_target.0 != a {
                        ok = false;
                        break;
                    }
                    if g.kind == K::CX {
                        let w = g.q_control1.0;
                        if w == c && !sum_c {
                            sum_c = true;
                        } else if !sum_wires.contains(&w) {
                            sum_wires.push(w);
                        } else {
                            ok = false;
                            break;
                        }
                    } else if g.kind == K::X && !sum_x {
                        sum_x = true;
                    } else {
                        ok = false;
                        break;
                    }
                }
                sum_wires.sort_unstable();
                if ok && sum_c && sum_x == has_x && sum_wires == b_wires {
                    outer_does_sum = true;
                    end_excl = p_after + plen + 1;
                }
            }
            // Parse inner block [fwd_end .. e) as:
            //   [pre_dst on dst] ; CX(m, a2) ; P_{B2}(m) ; CCX(a2, m, dst) ; P_{B2}(m) ; CX(m, a2) ;
            //   { CX(m, dst) + optional (P_{B2}(a2) + CX(m, a2)) }
            let mut p = fwd_end;
            let mut pre_dst_end = fwd_end;
            while p < e {
                let g = &ops[p];
                if g.kind == K::CX && g.c_condition == NO_BIT && g.q_control1.0 == m {
                    pre_dst_end = p;
                    break;
                }
                if !matches!(g.kind, K::CX | K::X) || g.c_condition != NO_BIT || touches_q(g, m) {
                    pre_dst_end = usize::MAX;
                    break;
                }
                p += 1;
            }
            if pre_dst_end == usize::MAX || p >= e {
                continue;
            }
            let a2 = ops[p].q_target.0;
            if a2 == m || a2 == a || a2 == c || b_wires.contains(&a2) {
                continue;
            }
            let mut ccx2 = usize::MAX;
            for k in (p + 1)..e {
                let g = &ops[k];
                if g.kind == K::CCX
                    && g.c_condition == NO_BIT
                    && ((g.q_control1.0 == a2 && g.q_control2.0 == m)
                        || (g.q_control1.0 == m && g.q_control2.0 == a2))
                {
                    ccx2 = k;
                    break;
                }
                if !matches!(g.kind, K::CX | K::X) || g.c_condition != NO_BIT || g.q_target.0 != m {
                    break;
                }
            }
            if ccx2 == usize::MAX {
                continue;
            }
            let dst = ops[ccx2].q_target.0;
            if dst == m || dst == a2 || dst == a || dst == c || b_wires.contains(&dst) {
                continue;
            }
            // Verify pre_dst ops only target dst and don't touch m/a2/dst as control
            let mut pre_ok = true;
            let mut pre_ctrls: Vec<u64> = Vec::new();
            for k in fwd_end..pre_dst_end {
                let g = &ops[k];
                if g.q_target.0 != dst {
                    pre_ok = false;
                    break;
                }
                if g.kind == K::CX {
                    let w = g.q_control1.0;
                    if w == dst || w == m {
                        pre_ok = false;
                        break;
                    }
                    pre_ctrls.push(w);
                }
            }
            if !pre_ok {
                continue;
            }
            let plen2 = ccx2 - (p + 1);
            let (b2_wires, has_x2) = if plen2 == 0 {
                (Vec::new(), false)
            } else {
                match parse_xor_prep(ops, p + 1, ccx2, m, a2) {
                    Some(v) if !v.0.contains(&dst) => v,
                    _ => continue,
                }
            };
            if ccx2 + 1 + plen2 + 1 >= e {
                continue;
            }
            if plen2 > 0 && parse_xor_prep(ops, ccx2 + 1, ccx2 + 1 + plen2, m, a2) != Some((b2_wires.clone(), has_x2)) {
                continue;
            }
            let un_a2 = &ops[ccx2 + 1 + plen2];
            if un_a2.kind != K::CX || un_a2.c_condition != NO_BIT || un_a2.q_control1.0 != m || un_a2.q_target.0 != a2 {
                continue;
            }
            // Remaining ops [ccx2 + 2 + plen2 .. e): must contain CX(m, dst) once, plus optionally P_{B2}(a2) + CX(m, a2)
            let tail_s = ccx2 + 2 + plen2;
            let mut saw_m_dst = false;
            let mut a2_wires: Vec<u64> = Vec::new();
            let mut a2_x = false;
            let mut a2_m = false;
            let mut tail_ok = true;
            for k in tail_s..e {
                let g = &ops[k];
                if g.c_condition != NO_BIT {
                    tail_ok = false;
                    break;
                }
                if g.kind == K::CX && g.q_control1.0 == m && g.q_target.0 == dst && !saw_m_dst {
                    saw_m_dst = true;
                } else if g.kind == K::CX && g.q_target.0 == a2 {
                    let w = g.q_control1.0;
                    if w == m && !a2_m {
                        a2_m = true;
                    } else if !a2_wires.contains(&w) {
                        a2_wires.push(w);
                    } else {
                        tail_ok = false;
                        break;
                    }
                } else if g.kind == K::X && g.q_target.0 == a2 && !a2_x {
                    a2_x = true;
                } else {
                    tail_ok = false;
                    break;
                }
            }
            if !tail_ok || !saw_m_dst {
                continue;
            }
            let inner_does_sum = if !a2_m && !a2_x && a2_wires.is_empty() {
                false
            } else {
                a2_wires.sort_unstable();
                if a2_m && a2_x == has_x2 && a2_wires == b2_wires {
                    true
                } else {
                    continue;
                }
            };
            // Verify bt dead and incoming m is provably zero at compute CCX
            if !is_bit_dead_after(ops, cz_idx + 1, bt) {
                continue;
            }
            if !is_clean_zero_at(ops, ccx_idx, m) {
                continue;
            }
            // Pick untouched dirty ancilla d in 0..512 (always live input wire)
            let mut d_wire = u64::MAX;
            for cand in 0..512u64 {
                if cand != a
                    && cand != c
                    && cand != m
                    && cand != a2
                    && cand != dst
                    && !b_wires.contains(&cand)
                    && !b2_wires.contains(&cand)
                    && !pre_ctrls.contains(&cand)
                {
                    d_wire = cand;
                    break;
                }
            }
            if d_wire == u64::MAX {
                continue;
            }
            // Build exact Bona dirty-ancilla linear-toggle replacement
            let mut rep: Vec<Op> = Vec::with_capacity(64);
            // 1) Pre-dst ops verbatim
            rep.extend_from_slice(&ops[fwd_end..pre_dst_end]);
            // 2) Fuse the product with the first dirty pass when B2 has a pivot
            if let Some(&b02) = b2_wires.first() {
                for &w in &b2_wires[1..] {
                    rep.push(mk_cx(w, b02));
                }
                if has_x2 {
                    rep.push(mk_x(b02));
                }
                fused_dirty_product(&mut rep, a2, b02, d_wire, dst);
                if has_x2 {
                    rep.push(mk_x(b02));
                }
                for &w in &b2_wires[1..] {
                    rep.push(mk_cx(w, b02));
                }
            } else if has_x2 {
                rep.push(mk_cx(a2, dst));
            }
            // 3) a2 := a2 ^ B2
            for &w in &b2_wires {
                rep.push(mk_cx(w, a2));
            }
            if has_x2 {
                rep.push(mk_x(a2));
            }
            // 4) Separate first pass only for constant B2
            if b2_wires.is_empty() {
                rep.push(mk_ccx(a2, d_wire, dst));
            }
            // 5) Toggle d := D ^ MAJ(a, B, c)
            rep.push(mk_cx(c, a));
            for &w in &b_wires {
                rep.push(mk_cx(w, c));
            }
            if has_x {
                rep.push(mk_x(c));
            }
            rep.push(mk_ccx(a, c, d_wire));
            if has_x {
                rep.push(mk_x(c));
            }
            for &w in &b_wires {
                rep.push(mk_cx(w, c));
            }
            rep.push(mk_cx(c, a));
            rep.push(mk_cx(c, d_wire));
            // 6) Second pass with d = D ^ m
            rep.push(mk_ccx(a2, d_wire, dst));
            if inner_does_sum {
                rep.push(mk_cx(d_wire, a2));
            }
            // 7) Un-toggle d := D
            rep.push(mk_cx(c, d_wire));
            rep.push(mk_cx(c, a));
            for &w in &b_wires {
                rep.push(mk_cx(w, c));
            }
            if has_x {
                rep.push(mk_x(c));
            }
            rep.push(mk_ccx(a, c, d_wire));
            if has_x {
                rep.push(mk_x(c));
            }
            for &w in &b_wires {
                rep.push(mk_cx(w, c));
            }
            rep.push(mk_cx(c, a));
            // 8) Finish a2
            if inner_does_sum {
                rep.push(mk_cx(d_wire, a2));
            } else {
                if has_x2 {
                    rep.push(mk_x(a2));
                }
                for &w in &b2_wires {
                    rep.push(mk_cx(w, a2));
                }
            }
            // 9) Finish outer a
            if outer_does_sum {
                for &w in &b_wires {
                    rep.push(mk_cx(w, a));
                }
                if has_x {
                    rep.push(mk_x(a));
                }
                rep.push(mk_cx(c, a));
            }
            return Some((s, end_excl, rep));
        }
    }
    None
}

#[derive(PartialEq, Eq, Clone)]
struct TwoPrep {
    a_wires: Vec<u64>,
    a_x: bool,
    b_wires: Vec<u64>,
    b_x: bool,
}

/// Parses a two-sided prep/unprep block of `CX`/`X` targeting `a` (requiring `CX(c, a)` once)
/// and `c` (forbidding `CX(a, c)`).
/// When `forward == true`, every op targeting `c` must appear strictly AFTER `CX(c, a)`.
/// When `forward == false` (inverse), every op targeting `c` must appear strictly BEFORE `CX(c, a)`.
fn parse_two_sided(
    ops: &[Op],
    lo: usize,
    hi: usize,
    a: u64,
    c: u64,
    forbid: u64,
    forward: bool,
) -> Option<TwoPrep> {
    if lo >= hi || hi - lo > 24 || a == c || a == forbid || c == forbid {
        return None;
    }
    let mut saw_ca = false;
    let mut a_wires: Vec<u64> = Vec::new();
    let mut b_wires: Vec<u64> = Vec::new();
    let mut a_x = false;
    let mut b_x = false;
    for k in lo..hi {
        let g = &ops[k];
        if g.c_condition != NO_BIT {
            return None;
        }
        if g.q_target.0 == a {
            if g.kind == K::CX {
                let w = g.q_control1.0;
                if w == a || w == forbid {
                    return None;
                }
                if w == c {
                    if saw_ca { return None; }
                    saw_ca = true;
                } else {
                    if a_wires.contains(&w) { return None; }
                    a_wires.push(w);
                }
            } else if g.kind == K::X && !a_x {
                a_x = true;
            } else {
                return None;
            }
        } else if g.q_target.0 == c {
            if forward != saw_ca {
                return None;
            }
            if g.kind == K::CX {
                let w = g.q_control1.0;
                if w == c || w == a || w == forbid || b_wires.contains(&w) {
                    return None;
                }
                b_wires.push(w);
            } else if g.kind == K::X && !b_x {
                b_x = true;
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    if !saw_ca {
        return None;
    }
    a_wires.sort_unstable();
    b_wires.sort_unstable();
    Some(TwoPrep { a_wires, a_x, b_wires, b_x })
}


/// Exhaustively compare both HMR branches on the support of a two-sided
/// replacement. The matcher has checked that the carry enters clean and
/// the removed classical bit is dead after the correction.
#[cfg(test)]
fn check_two_sided(old: &[Op], new: &[Op], carry: u64) {
    let mut support = Vec::new();
    for op in old.iter().chain(new) {
        for q in [op.q_target, op.q_control1, op.q_control2] {
            if q != NO_QUBIT && q.0 != carry && !support.contains(&q.0) {
                support.push(q.0);
            }
        }
    }
    assert!(support.len() <= 16);
    let run = |ops: &[Op], input: usize, coin: bool| {
        let mut q = vec![false; MAXW + 1];
        for (i, &w) in support.iter().enumerate() {
            q[w as usize] = (input >> i) & 1 != 0;
        }
        let mut phase = false;
        let mut enabled = true;
        for op in ops {
            let a = op.q_control1.0 as usize;
            let b = op.q_control2.0 as usize;
            let t = op.q_target.0 as usize;
            match op.kind {
                K::PushCondition => enabled = coin,
                K::PopCondition => enabled = true,
                _ if !enabled || (op.c_condition != NO_BIT && !coin) => (),
                K::X => q[t] ^= true,
                K::CX => q[t] = q[t] ^ q[a],
                K::CCX => q[t] = q[t] ^ (q[a] & q[b]),
                K::CZ => phase ^= q[a] & q[t],
                K::Hmr => {
                    assert_eq!(t, carry as usize);
                    phase ^= q[t] & coin;
                    q[t] = false;
                }
                _ => panic!("unexpected two-sided gate"),
            }
        }
        (q, phase)
    };
    for input in 0..(1 << support.len()) {
        for coin in [false, true] {
            assert!(run(old, input, coin) == run(new, input, coin));
        }
    }
    eprintln!("two-sided parity OK: {} assignments including both coins", 2usize << support.len());
}

/// Pick an outer `b0` wire from `cands` that is NOT a long-lived `dec3_pack` copy-eviction anchor
/// (next modification soon after `end_excl`) and does not collide with `forbid` or `all_rp`.
fn pick_safe_cuccaro_b0(
    cands: &[u64],
    forbid: &[u64],
    p2a: &[u64],
    p2b: &[u64],
    p1a: &[u64],
    s: usize,
    end_excl: usize,
    prog: &[Gate],
    all_rp: &[ExtraRpad],
) -> Option<u64> {
    let s_u = s as U;
    let e_u = end_excl as U;
    let scan_hi = (end_excl + 4096).min(prog.len());
    let mut best: Option<(usize, u64)> = None;
    for &b0 in cands {
        if forbid.contains(&b0) || p1a.contains(&b0) || p2a.contains(&b0) || p2b.contains(&b0) {
            continue;
        }
        if all_rp.iter().any(|r| {
            (r.dq as u64 == b0 || r.aq as u64 == b0) && r.lo <= e_u && (r.hi == 0 || r.hi >= s_u)
        }) {
            continue;
        }
        // Only borrow b0 if it is modified within the next 4096 ops (never shorten a long-lived mig_cp anchor).
        let mut next_m = usize::MAX;
        for k in end_excl..scan_hi {
            if modifies_wire(prog[k], b0) {
                next_m = k;
                break;
            }
        }
        if next_m != usize::MAX {
            if best.is_none() || next_m < best.unwrap().0 {
                best = Some((next_m, b0));
            }
        }
    }
    best.map(|x| x.1)
}

/// 5b) Exact nmod/mig_cp-safe Two-Sided Gidney-Cuccaro (`dT = +1, dQ = -1, -1 Hmr`, beats Bona `+2 T`):
/// Replaces `mk-c1!(U, V, c -> m) -> inner(a2, m, dst) -> er-c1!(m)` with 3 CCXs by storing `m` in-place
/// inside `c` while holding `V` on a short-lived wire `b0 in p1.b_wires` (checked safe vs `mig_cp` / `all_rp`).
/// Supports both standard (`inner` controls `(a2, m)`) and folded-c (`m` folded into `c2`) patterns.
fn match_twosided_gidney_cuccaro(
    ops: &[Op],
    prog: &[Gate],
    i: usize,
    all_rp: &[ExtraRpad],
) -> Option<(usize, usize, Vec<Op>)> {
    if i >= ops.len() || ops[i].kind != K::CCX || ops[i].c_condition != NO_BIT {
        return None;
    }
    let dst = ops[i].q_target.0;
    let q1 = ops[i].q_control1.0;
    let q2 = ops[i].q_control2.0;
    if dst == q1 || dst == q2 || q1 == q2 {
        return None;
    }
    // Try both standard (inner ctl = (a2, m)) and folded-c (inner ctl = (a2, c2) with m in p2.b_wires).
    for &folded in &[false, true] {
        for &(a2, second) in &[(q1, q2), (q2, q1)] {
            let lo_fwd = i.saturating_sub(24);
            for fwd_end in (lo_fwd..i).rev() {
                if fwd_end < 4 {
                    break;
                }
                let plen2 = i - fwd_end;
                let e = i + 1 + plen2 + 1;
                if e + 2 >= ops.len() {
                    continue;
                }
                if ops[i + 1 + plen2].kind != K::CX
                    || ops[i + 1 + plen2].c_condition != NO_BIT
                    || ops[i + 1 + plen2].q_control1.0 != second
                    || ops[i + 1 + plen2].q_target.0 != dst
                {
                    continue;
                }
                let p2 = match parse_two_sided(ops, fwd_end, i, a2, second, dst, true) {
                    Some(v) => v,
                    None => continue,
                };
                if parse_two_sided(ops, i + 1, i + 1 + plen2, a2, second, dst, false).as_ref() != Some(&p2) {
                    continue;
                }
                let gm = &ops[fwd_end - 1];
                if gm.kind != K::CX || gm.c_condition != NO_BIT {
                    continue;
                }
                let c = gm.q_control1.0;
                let m = gm.q_target.0;
                if m == c || m == a2 || m == dst {
                    continue;
                }
                if !folded {
                    if m != second { continue; }
                } else {
                    if m == second || !p2.b_wires.contains(&m) || p2.a_wires.contains(&m) { continue; }
                }
                if ops[e].kind != K::CX
                    || ops[e].c_condition != NO_BIT
                    || ops[e].q_control1.0 != c
                    || ops[e].q_target.0 != m
                    || ops[e + 1].kind != K::Hmr
                    || ops[e + 1].c_condition != NO_BIT
                    || ops[e + 1].q_target.0 != m
                    || ops[e + 1].c_target == NO_BIT
                {
                    continue;
                }
                let bt = ops[e + 1].c_target;
                let mut ccx1 = usize::MAX;
                let mut a = u64::MAX;
                let lo1 = (fwd_end - 1).saturating_sub(26);
                for k in (lo1..(fwd_end - 1)).rev() {
                    let gk = &ops[k];
                    if gk.kind == K::CCX && gk.c_condition == NO_BIT && gk.q_target.0 == m {
                        if gk.q_control1.0 == c {
                            a = gk.q_control2.0; ccx1 = k; break;
                        } else if gk.q_control2.0 == c {
                            a = gk.q_control1.0; ccx1 = k; break;
                        }
                    }
                }
                if ccx1 == usize::MAX || a == c || a == m || a == a2 || a == second || a == dst
                    || c == a2 || c == second || c == dst
                {
                    continue;
                }
                let plen1 = (fwd_end - 1) - (ccx1 + 1);
                if ccx1 < plen1 {
                    continue;
                }
                let s = ccx1 - plen1;
                let p1 = match parse_two_sided(ops, s, ccx1, a, c, m, true) {
                    Some(v) => v,
                    None => continue,
                };
                if parse_two_sided(ops, ccx1 + 1, fwd_end - 1, a, c, m, false).as_ref() != Some(&p1) {
                    continue;
                }
                let cz_idx = e + 2 + plen1;
                if cz_idx >= ops.len() || parse_two_sided(ops, e + 2, cz_idx, a, c, m, true).as_ref() != Some(&p1) {
                    continue;
                }
                let after_cz = if cz_idx + 1 + plen1 <= ops.len()
                    && ops[cz_idx].kind == K::CZ
                    && ops[cz_idx].c_condition == bt
                    && ((ops[cz_idx].q_control1.0 == a && ops[cz_idx].q_target.0 == c)
                        || (ops[cz_idx].q_control1.0 == c && ops[cz_idx].q_target.0 == a))
                {
                    cz_idx + 1
                } else if cz_idx + 3 + plen1 <= ops.len()
                    && ops[cz_idx].kind == K::PushCondition
                    && ops[cz_idx].c_condition == bt
                    && ops[cz_idx + 1].kind == K::CZ
                    && ops[cz_idx + 1].c_condition == NO_BIT
                    && ((ops[cz_idx + 1].q_control1.0 == a && ops[cz_idx + 1].q_target.0 == c)
                        || (ops[cz_idx + 1].q_control1.0 == c && ops[cz_idx + 1].q_target.0 == a))
                    && ops[cz_idx + 2].kind == K::PopCondition
                {
                    cz_idx + 3
                } else {
                    continue;
                };
                let end_excl = after_cz + plen1;
                if end_excl > ops.len() || parse_two_sided(ops, after_cz, end_excl, a, c, m, false).as_ref() != Some(&p1) {
                    continue;
                }
                // Strict disjointness: a and c must not appear in p2; a2, second, dst must not appear in p1.
                if p1.a_wires.contains(&a2) || p1.b_wires.contains(&a2)
                    || p1.a_wires.contains(&second) || p1.b_wires.contains(&second)
                    || p1.a_wires.contains(&dst) || p1.b_wires.contains(&dst)
                    || p2.a_wires.contains(&dst) || p2.b_wires.contains(&dst)
                    || p2.a_wires.contains(&a) || p2.b_wires.contains(&a)
                    || p2.a_wires.contains(&c) || p2.b_wires.contains(&c)
                    || p1.a_wires.contains(&c) || p1.b_wires.contains(&a)
                {
                    continue;
                }
                if !is_bit_dead_after(ops, after_cz, bt) || !is_clean_zero_at(ops, ccx1, m) {
                    continue;
                }
                let forbid = [a, c, m, a2, second, dst];
                let Some(b0) = pick_safe_cuccaro_b0(
                    &p1.b_wires, &forbid, &p2.a_wires, &p2.b_wires, &p1.a_wires,
                    s, end_excl, prog, all_rp,
                ) else {
                    continue;
                };
                let mut rep = Vec::with_capacity(2 * plen1 + 2 * plen2 + 12);
                // 1) prep a -> U = a ^ c ^ R_a1 ^ ax1
                rep.push(mk_cx(c, a));
                for &w in &p1.a_wires { rep.push(mk_cx(w, a)); }
                if p1.a_x { rep.push(mk_x(a)); }
                // 2) prep b0 -> V = b0 ^ c ^ (R_b1 \ {b0}) ^ bx1
                rep.push(mk_cx(c, b0));
                for &w in &p1.b_wires { if w != b0 { rep.push(mk_cx(w, b0)); } }
                if p1.b_x { rep.push(mk_x(b0)); }
                // 3) CCX(a, b0, c) -> c now holds m = c_init ^ (U & V)
                rep.push(mk_ccx(a, b0, c));
                // 4) inner block with `c` substituted for `m`
                for k in fwd_end..e {
                    let mut op = ops[k];
                    if op.q_control1 != NO_QUBIT && op.q_control1.0 == m { op.q_control1 = QubitId(c); }
                    if op.q_control2 != NO_QUBIT && op.q_control2.0 == m { op.q_control2 = QubitId(c); }
                    if op.q_target != NO_QUBIT && op.q_target.0 == m { op.q_target = QubitId(c); }
                    rep.push(op);
                }
                // 5) CCX(a, b0, c) -> restore c_init
                rep.push(mk_ccx(a, b0, c));
                // 6) unprep b0
                if p1.b_x { rep.push(mk_x(b0)); }
                for &w in &p1.b_wires { if w != b0 { rep.push(mk_cx(w, b0)); } }
                rep.push(mk_cx(c, b0));
                // 7) unprep a
                if p1.a_x { rep.push(mk_x(a)); }
                for &w in &p1.a_wires { rep.push(mk_cx(w, a)); }
                rep.push(mk_cx(c, a));
                #[cfg(test)]
                check_two_sided(&ops[s..end_excl], &rep, m);
                return Some((s, end_excl, rep));
            }
        }
    }
    None
}

/// 6) Exact Two-Sided Bona Dirty-Ancilla Linear Toggle (`ΔT = +2, ΔQ = -1, -1 Hmr, guarded clean-m`):
/// Handles two-sided folded outer+inner carry steps (e.g. `divide tick-119, 120, 121` tail carry).
fn match_bona_twosided(ops: &[Op], _prog: &[Gate], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    if ops[i].kind != K::CCX || ops[i].c_condition != NO_BIT {
        return None;
    }
    // `i` is the inner CCX(a2, m, dst); scan backward for CX(c, m) immediately before inner prep.
    let dst = ops[i].q_target.0;
    let q1 = ops[i].q_control1.0;
    let q2 = ops[i].q_control2.0;
    for &(a2, m) in &[(q1, q2), (q2, q1)] {
        // Walk backward through inner prep targeting a2 or m
        let mut fwd_end = i;
        while fwd_end > 0 && i - fwd_end < 24 {
            let g = &ops[fwd_end - 1];
            if g.c_condition == NO_BIT && matches!(g.kind, K::CX | K::X) && (g.q_target.0 == a2 || g.q_target.0 == m) {
                // Stop if this is CX(c, m) where c != a2 and g is preceded by outer un-prep
                if g.kind == K::CX && g.q_target.0 == m && fwd_end >= 4 {
                    if let Some(p2) = parse_two_sided(ops, fwd_end, i, a2, m, dst, true) {
                        let plen2 = i - fwd_end;
                        let e = i + 1 + plen2 + 1;
                        if e + 2 < ops.len()
                            && parse_two_sided(ops, i + 1, i + 1 + plen2, a2, m, dst, false).as_ref() == Some(&p2)
                            && ops[i + 1 + plen2].kind == K::CX
                            && ops[i + 1 + plen2].c_condition == NO_BIT
                            && ops[i + 1 + plen2].q_control1.0 == m
                            && ops[i + 1 + plen2].q_target.0 == dst
                            && ops[e].kind == K::CX
                            && ops[e].c_condition == NO_BIT
                            && ops[e].q_control1.0 == g.q_control1.0
                            && ops[e].q_target.0 == m
                            && ops[e + 1].kind == K::Hmr
                            && ops[e + 1].c_condition == NO_BIT
                            && ops[e + 1].q_target.0 == m
                            && ops[e + 1].c_target != NO_BIT
                        {
                            let c = g.q_control1.0;
                            let bt = ops[e + 1].c_target;
                            // Find outer CCX(a, c, m) before fwd_end - 1
                            let mut ccx1 = usize::MAX;
                            let mut a = u64::MAX;
                            let lo1 = (fwd_end - 1).saturating_sub(26);
                            for k in (lo1..(fwd_end - 1)).rev() {
                                let gk = &ops[k];
                                if gk.kind == K::CCX && gk.c_condition == NO_BIT && gk.q_target.0 == m {
                                    if gk.q_control1.0 == c {
                                        a = gk.q_control2.0;
                                        ccx1 = k;
                                        break;
                                    } else if gk.q_control2.0 == c {
                                        a = gk.q_control1.0;
                                        ccx1 = k;
                                        break;
                                    }
                                }
                            }
                            if ccx1 == usize::MAX || a == c || a == m || a == a2 || a == dst {
                                fwd_end -= 1;
                                continue;
                            }
                            let plen1 = (fwd_end - 1) - (ccx1 + 1);
                            if ccx1 < plen1 {
                                fwd_end -= 1;
                                continue;
                            }
                            let s = ccx1 - plen1;
                            let p1 = match parse_two_sided(ops, s, ccx1, a, c, m, true) {
                                Some(v) => v,
                                None => { fwd_end -= 1; continue; }
                            };
                            if parse_two_sided(ops, ccx1 + 1, fwd_end - 1, a, c, m, false).as_ref() != Some(&p1) {
                                fwd_end -= 1;
                                continue;
                            }
                            // Check outer uncompute: [e+2 .. cz_idx) == p1 (fwd), cz_idx == CZ(a, c if bt), [cz_idx+1 .. cz_idx+1+plen1) == p1 (inv)
                            let cz_idx = e + 2 + plen1;
                            if cz_idx + 1 + plen1 > ops.len() {
                                fwd_end -= 1;
                                continue;
                            }
                            if parse_two_sided(ops, e + 2, cz_idx, a, c, m, true).as_ref() != Some(&p1) {
                                fwd_end -= 1;
                                continue;
                            }
                            let cz = &ops[cz_idx];
                            if cz.kind != K::CZ
                                || cz.c_condition != bt
                                || !((cz.q_control1.0 == a && cz.q_target.0 == c) || (cz.q_control1.0 == c && cz.q_target.0 == a))
                            {
                                fwd_end -= 1;
                                continue;
                            }
                            if parse_two_sided(ops, cz_idx + 1, cz_idx + 1 + plen1, a, c, m, false).as_ref() != Some(&p1) {
                                fwd_end -= 1;
                                continue;
                            }
                            let end_excl = cz_idx + 1 + plen1;
                            // Safety: a2 & dst not modified/read by outer step; bt dead; incoming m provably zero
                            if a2 == a || a2 == c || dst == a || dst == c
                                || p1.a_wires.contains(&a2) || p1.b_wires.contains(&a2)
                                || p1.a_wires.contains(&dst) || p1.b_wires.contains(&dst)
                                || p2.a_wires.contains(&dst) || p2.b_wires.contains(&dst)
                            {
                                fwd_end -= 1;
                                continue;
                            }
                            if !is_bit_dead_after(ops, cz_idx + 1, bt) {
                                fwd_end -= 1;
                                continue;
                            }
                            if !is_clean_zero_at(ops, ccx1, m) {
                                fwd_end -= 1;
                                continue;
                            }
                            // Pick untouched dirty ancilla d in 0..512
                            let mut d_wire = u64::MAX;
                            for cand in 0..512u64 {
                                if cand != a && cand != c && cand != m && cand != a2 && cand != dst
                                    && !p1.a_wires.contains(&cand) && !p1.b_wires.contains(&cand)
                                    && !p2.a_wires.contains(&cand) && !p2.b_wires.contains(&cand)
                                {
                                    d_wire = cand;
                                    break;
                                }
                            }
                            if d_wire == u64::MAX {
                                fwd_end -= 1;
                                continue;
                            }
                            let mut rep: Vec<Op> = Vec::with_capacity(96);
                            // 1) Conjugate a2 by P_{A2}
                            for &w in &p2.a_wires { rep.push(mk_cx(w, a2)); }
                            if p2.a_x { rep.push(mk_x(a2)); }
                            // 2) Fuse the product with the first dirty pass when B2 has a pivot
                            if let Some(&b02) = p2.b_wires.first() {
                                for &w in &p2.b_wires[1..] { rep.push(mk_cx(w, b02)); }
                                if p2.b_x { rep.push(mk_x(b02)); }
                                fused_dirty_product(&mut rep, a2, b02, d_wire, dst);
                                if p2.b_x { rep.push(mk_x(b02)); }
                                for &w in &p2.b_wires[1..] { rep.push(mk_cx(w, b02)); }
                            } else if p2.b_x {
                                rep.push(mk_cx(a2, dst));
                            }
                            // 3) a2 ^= B2
                            for &w in &p2.b_wires { rep.push(mk_cx(w, a2)); }
                            if p2.b_x { rep.push(mk_x(a2)); }
                            // 4) Separate first pass only for constant B2
                            if p2.b_wires.is_empty() {
                                rep.push(mk_ccx(a2, d_wire, dst));
                            }
                            // 5) Toggle d ^= m
                            for &w in &p1.a_wires { rep.push(mk_cx(w, a)); }
                            if p1.a_x { rep.push(mk_x(a)); }
                            rep.push(mk_cx(c, a));
                            for &w in &p1.b_wires { rep.push(mk_cx(w, c)); }
                            if p1.b_x { rep.push(mk_x(c)); }
                            rep.push(mk_ccx(a, c, d_wire));
                            if p1.b_x { rep.push(mk_x(c)); }
                            for &w in &p1.b_wires { rep.push(mk_cx(w, c)); }
                            rep.push(mk_cx(c, a));
                            if p1.a_x { rep.push(mk_x(a)); }
                            for &w in &p1.a_wires { rep.push(mk_cx(w, a)); }
                            rep.push(mk_cx(c, d_wire));
                            // 6) Second pass with d = D ^ m
                            rep.push(mk_ccx(a2, d_wire, dst));
                            // 7) Un-toggle d ^= m
                            rep.push(mk_cx(c, d_wire));
                            for &w in &p1.a_wires { rep.push(mk_cx(w, a)); }
                            if p1.a_x { rep.push(mk_x(a)); }
                            rep.push(mk_cx(c, a));
                            for &w in &p1.b_wires { rep.push(mk_cx(w, c)); }
                            if p1.b_x { rep.push(mk_x(c)); }
                            rep.push(mk_ccx(a, c, d_wire));
                            if p1.b_x { rep.push(mk_x(c)); }
                            for &w in &p1.b_wires { rep.push(mk_cx(w, c)); }
                            rep.push(mk_cx(c, a));
                            if p1.a_x { rep.push(mk_x(a)); }
                            for &w in &p1.a_wires { rep.push(mk_cx(w, a)); }
                            // 8) Un-prep a2
                            if p2.b_x { rep.push(mk_x(a2)); }
                            for &w in &p2.b_wires { rep.push(mk_cx(w, a2)); }
                            if p2.a_x { rep.push(mk_x(a2)); }
                            for &w in &p2.a_wires { rep.push(mk_cx(w, a2)); }
                            return Some((s, end_excl, rep));
                        }
                    }
                }
                fwd_end -= 1;
            } else {
                break;
            }
        }
    }
    None
}

// =========================================================================
// Fast reclaiming dry-run of dec3_pack at `target_cap` to list exact overflows
// =========================================================================

#[derive(Clone, Copy)]
struct Expr {
    op: u8,
    a: U,
    b: U,
}
struct Algebra {
    e: Vec<Expr>,
    xc: HashMap<u64, U>,
    ac: HashMap<u64, U>,
}
impl Algebra {
    fn new() -> Self {
        Self { e: vec![Expr { op: b'c', a: 0, b: 0 }], xc: HashMap::new(), ac: HashMap::new() }
    }
    fn variable(&mut self) -> U {
        self.e.push(Expr { op: b'v', a: 0, b: 0 });
        (self.e.len() as U - 1) * 2
    }
    fn node(&mut self, op: u8, mut a: U, mut b: U) -> U {
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        let k = ((a as u64) << 32) | b as u64;
        if let Some(&id) = if op == b'^' { self.xc.get(&k) } else { self.ac.get(&k) } {
            return id;
        }
        let cache = if op == b'^' { &mut self.xc } else { &mut self.ac };
        if cache.len() > 200000 {
            cache.clear();
        }
        self.e.push(Expr { op, a, b });
        let id = (self.e.len() as U - 1) * 2;
        let cache = if op == b'^' { &mut self.xc } else { &mut self.ac };
        cache.insert(k, id);
        id
    }
    fn xor_child(&self, y: U, x: U) -> Option<U> {
        let n = self.e[(y / 2) as usize];
        if n.op == b'^' && (n.a == x || n.b == x) {
            Some(n.a ^ n.b ^ x)
        } else {
            None
        }
    }
    fn xx(&mut self, mut a: U, mut b: U) -> U {
        let par = (a ^ b) & 1;
        a &= !1u32;
        b &= !1u32;
        if a == 0 || a == b {
            return (a ^ b) ^ par;
        }
        if b == 0 {
            return a ^ par;
        }
        if let Some(z) = self.xor_child(a, b) {
            return z ^ par;
        }
        if let Some(z) = self.xor_child(b, a) {
            return z ^ par;
        }
        self.node(b'^', a, b) ^ par
    }
    fn aa(&mut self, a: U, b: U) -> U {
        if a == 0 || b == 0 || a == (b ^ 1) {
            return 0;
        }
        if a == 1 || a == b {
            return b;
        }
        if b == 1 {
            return a;
        }
        self.node(b'&', a, b)
    }
    fn mux(&mut self, guard: U, old: U, val: U) -> U {
        if guard == 0 || old == val {
            return old;
        }
        if guard == 1 {
            return val;
        }
        let x = self.xx(old, val);
        let y = self.aa(guard, x);
        self.xx(old, y)
    }
}

struct Frame {
    before: Box<[U; MAXW]>,
    // The inactive lanes never execute a guarded uncompute or restore.
    // Preserve the entry slot of every borrowed nonzero wire until Pop.
    borrowed: Vec<(U, U)>,
    condition: U,
    enclosing: U,
}

struct DryPack {
    target_cap: U,
    q: Box<[U; MAXW]>,
    phys: [U; MAXW],
    logical: [U; MAXW],
    ev_kind: [u8; MAXW],
    ev_anc: [U; MAXW],
    ev_neg: [u8; MAXW],
    ev_deadline: [U; MAXW],
    ev_depth: [U; MAXW],
    anc_refcnt: [U; MAXW],
    free_slots: Vec<U>,
    active_rpad_evicted: Vec<U>,
    al: Algebra,
    stack: Vec<Frame>,
    ovf_ops: Vec<usize>,
    max_ovf_hi: U,
}

impl DryPack {
    fn remember_slot(&mut self, w: U, id: U) {
        if self.stack.iter().any(|f| f.before[w as usize] != 0) {
            let loans = &mut self.stack.last_mut().unwrap().borrowed;
            if !loans.iter().any(|&(v, _)| v == w) {
                loans.push((w, id));
            }
        }
    }

    fn clean0(&self, k: usize) -> bool {
        self.q[k] == 0 && self.stack.iter().all(|f| f.before[k] == 0)
    }
    fn clean1(&self, k: usize) -> bool {
        self.q[k] == 1 && self.stack.iter().all(|f| f.before[k] == 1)
    }
    fn relocate(&mut self, pa: U, pb: U) {
        if pa == pb {
            return;
        }
        #[cfg(test)]
        migration_trace::record(6, pa, pb, UU, 0);
        self.logical.swap(pa as usize, pb as usize);
        for p in [pa, pb] {
            let w = self.logical[p as usize];
            if w != UU {
                self.phys[w as usize] = p;
            }
        }
    }

    fn reclaim_ovf(&mut self) {
        if !self.stack.is_empty() {
            return;
        }
        for p in self.target_cap..self.max_ovf_hi {
            let w = self.logical[p as usize];
            if w == UU {
                continue;
            }
            let wu = w as usize;
            if self.anc_refcnt[wu] == 0 && self.clean0(wu) {
                self.phys[wu] = UU;
                self.ev_kind[wu] = 0;
                #[cfg(test)]
                migration_trace::record(0, wu as U, p, UU, 0);
                self.logical[p as usize] = UU;
            } else if let Some(fp) = self.free_slots.pop() {
                self.logical[fp as usize] = w;
                self.phys[wu] = fp;
                self.logical[p as usize] = UU;
            }
        }
        while self.max_ovf_hi > self.target_cap && self.logical[(self.max_ovf_hi - 1) as usize] == UU {
            self.max_ovf_hi -= 1;
        }
    }
    fn try_rpad(&mut self, i: U, g: Gate, forbid_extra: U, max_v: U, touch: &[U; MAXW], nmod: &[U; MAXW], act_rp: &[ExtraRpad]) -> U {
        if !self.stack.is_empty() || g.k == 16 {
            return UU;
        }
        let (mut best_k, mut best_v, mut best_end) = (usize::MAX, UU, 0u32);
        for (k, r) in act_rp.iter().enumerate() {
            if i >= r.hi || r.viol > max_v {
                continue;
            }
            let (v, u0) = (r.dq, r.aq);
            let (vu, u0u) = (v as usize, u0 as usize);
            if self.phys[vu] == UU || self.phys[vu] >= self.target_cap || self.phys[u0u] == UU || self.phys[u0u] >= self.target_cap {
                continue;
            }
            let vl = v as L;
            if vl == g.t || vl == g.a || vl == g.b || v == forbid_extra || self.anc_refcnt[vu] > 0 {
                continue;
            }
            if touch[vu] < r.hi || nmod[u0u] < r.hi {
                continue;
            }
            if best_k == usize::MAX || r.viol < best_v || (r.viol == best_v && r.hi > best_end) {
                best_k = k;
                best_v = r.viol;
                best_end = r.hi;
            }
        }
        if best_k != usize::MAX {
            let r = act_rp[best_k];
            let (v, u0) = (r.dq, r.aq);
            let id = self.phys[v as usize];
            self.phys[v as usize] = UU;
            self.ev_kind[v as usize] = 3;
            #[cfg(test)]
            migration_trace::record(3, v, id, u0, 0);
            self.ev_anc[v as usize] = u0;
            self.ev_neg[v as usize] = 0;
            self.ev_deadline[v as usize] = r.hi;
            self.ev_depth[v as usize] = 0;
            self.anc_refcnt[u0 as usize] += 1;
            self.active_rpad_evicted.push(v);
            return id;
        }
        UU
    }
    fn pre_rpad(&mut self, want: usize, end_i: U, max_v: U, touch: &[U; MAXW], nmod: &[U; MAXW], act_rp: &[ExtraRpad]) {
        if self.free_slots.len() >= want {
            return;
        }
        let mut rp_ord: Vec<usize> = (0..act_rp.len()).collect();
        rp_ord.sort_by(|&a, &b| act_rp[a].viol.cmp(&act_rp[b].viol).then_with(|| act_rp[b].hi.cmp(&act_rp[a].hi)));
        for k in rp_ord {
            if self.free_slots.len() >= want {
                break;
            }
            let r = act_rp[k];
            if r.hi <= end_i || r.viol > max_v {
                continue;
            }
            let (v, u0) = (r.dq, r.aq);
            let (vu, u0u) = (v as usize, u0 as usize);
            if self.phys[vu] == UU || self.phys[vu] >= self.target_cap || self.phys[u0u] == UU || self.phys[u0u] >= self.target_cap {
                continue;
            }
            if self.anc_refcnt[vu] > 0 || touch[vu] <= end_i || nmod[u0u] <= end_i {
                continue;
            }
            let id = self.phys[vu];
            self.logical[id as usize] = UU;
            self.phys[vu] = UU;
            self.ev_kind[vu] = 3;
            #[cfg(test)]
            migration_trace::record(3, vu as U, id, u0, 0);
            self.ev_anc[vu] = u0;
            self.ev_neg[vu] = 0;
            self.ev_deadline[vu] = r.hi;
            self.ev_depth[vu] = 0;
            self.anc_refcnt[u0u] += 1;
            self.active_rpad_evicted.push(v);
            self.free_slots.push(id);
        }
    }
    fn acquire(&mut self, i: U, g: Gate, forbid_extra: U, touch: &[U; MAXW], nmod: &[U; MAXW], act_vf: &[ExtraVfree], act_rp: &[ExtraRpad]) -> U {
        if let Some(id) = self.free_slots.pop() {
            return id;
        }
        let mut best = UU;
        for v in 0..MAXW as U {
            let vu = v as usize;
            let vl = v as L;
            if self.phys[vu] == UU || self.phys[vu] >= self.target_cap || vl == g.t || vl == g.a || vl == g.b || v == forbid_extra || self.anc_refcnt[vu] > 0 || !self.clean0(vu) {
                continue;
            }
            if best == UU || touch[best as usize] < touch[vu] {
                best = v;
            }
        }
        if best != UU {
            let id = self.phys[best as usize];
            self.phys[best as usize] = UU;
            self.ev_kind[best as usize] = 0;
            #[cfg(test)]
            migration_trace::record(0, best, id, UU, 0);
            return id;
        }
        if g.k != 16 {
            for v in 0..MAXW as U {
                let vu = v as usize;
                let vl = v as L;
                if self.phys[vu] == UU || self.phys[vu] >= self.target_cap || vl == g.t || vl == g.a || vl == g.b || v == forbid_extra || self.anc_refcnt[vu] > 0 || !self.clean1(vu) {
                    continue;
                }
                if best == UU || touch[best as usize] < touch[vu] {
                    best = v;
                }
            }
            if best != UU {
                let id = self.phys[best as usize];
                self.phys[best as usize] = UU;
                self.ev_kind[best as usize] = 1;
                #[cfg(test)]
                migration_trace::record(1, best, id, UU, 0);
                self.remember_slot(best, id);
                self.ev_depth[best as usize] = self.stack.len() as U;
                return id;
            }
            let mut val_best_anc: HashMap<U, (U, U)> = HashMap::with_capacity(2048);
            for u0 in 0..MAXW as U {
                let uu = u0 as usize;
                if self.phys[uu] == UU {
                    continue;
                }
                let nm = nmod[uu];
                let qv = self.q[uu];
                match val_best_anc.get_mut(&qv) {
                    Some(e) if e.1 < nm => *e = (u0, nm),
                    None => {
                        val_best_anc.insert(qv, (u0, nm));
                    }
                    _ => {}
                }
            }
            let (mut bv, mut bu, mut bq, mut bn) = (UU, UU, 0u32, 0u8);
            for v in 0..MAXW as U {
                let vu = v as usize;
                let vl = v as L;
                if self.phys[vu] == UU || self.phys[vu] >= self.target_cap || vl == g.t || vl == g.a || vl == g.b || v == forbid_extra || self.anc_refcnt[vu] > 0 || self.q[vu] <= 1 {
                    continue;
                }
                let tv = touch[vu];
                let qv = self.q[vu];
                let qvn = self.al.xx(1, qv);
                for (tval, neg) in [(qv, 0u8), (qvn, 1u8)] {
                    if let Some(&(mut u0, mut nm)) = val_best_anc.get(&tval) {
                        let matches = |u: U| self.stack.iter().all(|f| {
                            f.before[vu] == (f.before[u as usize] ^ neg as U)
                        });
                        if u0 == v || !matches(u0) {
                            let (mut alt, mut anm) = (UU, 0u32);
                            for uu in 0..MAXW as U {
                                if uu != v && matches(uu)
                                    && self.phys[uu as usize] != UU && self.q[uu as usize] == tval && nmod[uu as usize] > anm {
                                    alt = uu;
                                    anm = nmod[uu as usize];
                                }
                            }
                            if alt == UU {
                                continue;
                            }
                            u0 = alt;
                            nm = anm;
                        }
                        let qe = tv.min(nm);
                        if qe <= i {
                            continue;
                        }
                        if bv == UU || qe > bq {
                            bv = v;
                            bu = u0;
                            bn = neg;
                            bq = qe;
                        }
                    }
                }
            }
            if bv != UU {
                let id = self.phys[bv as usize];
                self.phys[bv as usize] = UU;
                self.ev_kind[bv as usize] = 2;
                #[cfg(test)]
                migration_trace::record(2, bv, id, bu, bn);
                self.remember_slot(bv, id);
                self.ev_anc[bv as usize] = bu;
                self.ev_neg[bv as usize] = bn;
                self.ev_depth[bv as usize] = self.stack.len() as U;
                self.anc_refcnt[bu as usize] += 1;
                return id;
            }
        }
        let id = self.try_rpad(i, g, forbid_extra, 0, touch, nmod, act_rp);
        if id != UU {
            return id;
        }
        if self.stack.is_empty() {
            let (mut bv, mut bt) = (UU, 0u32);
            for vf in act_vf {
                if i >= vf.hi {
                    continue;
                }
                let v = vf.q;
                let vu = v as usize;
                let vl = v as L;
                if self.phys[vu] == UU || self.phys[vu] >= self.target_cap || vl == g.t || vl == g.a || vl == g.b || v == forbid_extra || self.anc_refcnt[vu] > 0 || touch[vu] < vf.hi {
                    continue;
                }
                if bv == UU || touch[vu] > bt {
                    bv = v;
                    bt = touch[vu];
                }
            }
            if bv != UU {
                let id = self.phys[bv as usize];
                self.phys[bv as usize] = UU;
                self.ev_kind[bv as usize] = 4;
                #[cfg(test)]
                migration_trace::record(4, bv, id, UU, 0);
                self.q[bv as usize] = 0;
                return id;
            }
        }
        let id = self.try_rpad(i, g, forbid_extra, UU, touch, nmod, act_rp);
        if id != UU {
            return id;
        }
        self.ovf_ops.push(i as usize);
        let mut p = self.target_cap;
        while (p as usize) < MAXW && self.logical[p as usize] != UU {
            p += 1;
        }
        if p + 1 > self.max_ovf_hi {
            self.max_ovf_hi = p + 1;
        }
        p
    }
    fn require(&mut self, i: U, g: Gate, w: U, touch: &[U; MAXW], nmod: &[U; MAXW], act_vf: &[ExtraVfree], act_rp: &[ExtraRpad]) {
        let wu = w as usize;
        if self.phys[wu] != UU {
            return;
        }
        match self.ev_kind[wu] {
            0 | 4 => {
                let id = self.acquire(i, g, w, touch, nmod, act_vf, act_rp);
                self.logical[id as usize] = w;
                self.phys[wu] = id;
                self.ev_kind[wu] = 0;
            }
            1 => {
                let id = self.acquire(i, g, w, touch, nmod, act_vf, act_rp);
                self.logical[id as usize] = w;
                self.phys[wu] = id;
                self.ev_kind[wu] = 0;
                self.ev_depth[wu] = 0;
            }
            2 => {
                let u0 = self.ev_anc[wu];
                let id = self.acquire(i, g, w, touch, nmod, act_vf, act_rp);
                self.anc_refcnt[u0 as usize] -= 1;
                self.logical[id as usize] = w;
                self.phys[wu] = id;
                self.ev_kind[wu] = 0;
                self.ev_anc[wu] = UU;
                self.ev_depth[wu] = 0;
            }
            _ => {
                let u0 = self.ev_anc[wu];
                let id = self.acquire(i, g, w, touch, nmod, act_vf, act_rp);
                self.anc_refcnt[u0 as usize] -= 1;
                self.logical[id as usize] = w;
                self.phys[wu] = id;
                self.ev_kind[wu] = 0;
                self.ev_anc[wu] = UU;
                self.ev_deadline[wu] = UU;
            }
        }
        #[cfg(test)]
        migration_trace::record(5, w, self.phys[wu], UU, 0);
    }
    fn restore_rpad(&mut self, i: U, lim: U, touch: &[U; MAXW], nmod: &[U; MAXW], act_vf: &[ExtraVfree], act_rp: &[ExtraRpad]) {
        if self.active_rpad_evicted.is_empty() {
            return;
        }
        let dummy = Gate { k: 0, b: LL, a: LL, t: LL, bt: LL, cond: LL };
        let prev = std::mem::take(&mut self.active_rpad_evicted);
        let mut keep = Vec::new();
        for w in prev {
            let wu = w as usize;
            if self.phys[wu] != UU || self.ev_kind[wu] != 3 {
                continue;
            }
            if self.ev_deadline[wu] <= lim {
                self.require(i, dummy, w, touch, nmod, act_vf, act_rp);
            } else {
                keep.push(w);
            }
        }
        keep.append(&mut self.active_rpad_evicted);
        self.active_rpad_evicted = keep;
    }
}

fn find_overflows(prog: &[Gate], all_vf: &[ExtraVfree], all_rp: &[ExtraRpad], cap: U) -> Vec<usize> {
    let n = prog.len();
    let mut vf: Vec<ExtraVfree> = all_vf.iter().copied().filter(|v| (v.hi == 0 || v.lo < v.hi) && (v.q as usize) < MAXW).collect();
    let mut rp: Vec<ExtraRpad> = all_rp
        .iter()
        .copied()
        .filter(|r| (r.hi == 0 || r.lo < r.hi) && (r.dq as usize) < MAXW && (r.aq as usize) < MAXW && r.dq != r.aq)
        .collect();
    vf.sort_by_key(|v| v.lo);
    rp.sort_by_key(|r| r.lo);

    let mut next_touch: Vec<[U; 3]> = vec![[0; 3]; n];
    let mut touch: [U; MAXW] = [UU; MAXW];
    let mut next_mod_t: Vec<U> = vec![UU; n];
    let mut next_mod_a: Vec<U> = vec![UU; n];
    let mut nmod: [U; MAXW] = [UU; MAXW];
    let mut max_bt: usize = 59999;
    for i in (0..n).rev() {
        let g = prog[i];
        for (k, q) in [g.b, g.a, g.t].into_iter().enumerate() {
            if q != LL {
                next_touch[i][k] = touch[q as usize];
                touch[q as usize] = i as U;
            }
        }
        if g.t != LL && modifies_wire(g, g.t) {
            next_mod_t[i] = nmod[g.t as usize];
            nmod[g.t as usize] = i as U;
        }
        if g.k == 10 && g.a != LL {
            next_mod_a[i] = nmod[g.a as usize];
            nmod[g.a as usize] = i as U;
        }
        if g.bt != LL {
            max_bt = max_bt.max(g.bt as usize);
        }
        if g.cond != LL {
            max_bt = max_bt.max(g.cond as usize);
        }
    }
    let mut cond_end: Vec<U> = vec![UU; n];
    let mut cstk: Vec<usize> = Vec::new();
    for i in 0..n {
        if prog[i].k == 15 {
            cstk.push(i);
        } else if prog[i].k == 16 {
            cond_end[cstk.pop().unwrap()] = i as U;
        }
    }

    let mut q: Box<[U; MAXW]> = Box::new([0; MAXW]);
    let mut phys: [U; MAXW] = [UU; MAXW];
    let mut logical: [U; MAXW] = [UU; MAXW];
    for k in 0..cap as usize {
        phys[k] = k as U;
        logical[k] = k as U;
    }
    let mut al = Algebra::new();
    for k in 0..512 {
        q[k] = al.variable();
    }
    let mut bits: Vec<U> = (0..=max_bt).map(|_| al.variable()).collect();

    let mut ps = DryPack {
        target_cap: cap,
        q,
        phys,
        logical,
        ev_kind: [0; MAXW],
        ev_anc: [UU; MAXW],
        ev_neg: [0; MAXW],
        ev_deadline: [UU; MAXW],
        ev_depth: [0; MAXW],
        anc_refcnt: [0; MAXW],
        free_slots: Vec::with_capacity(16),
        active_rpad_evicted: Vec::with_capacity(16),
        al,
        stack: Vec::new(),
        ovf_ops: Vec::new(),
        max_ovf_hi: cap,
    };

    let mut guard: U = 1;
    let (mut vf_ptr, mut rp_ptr) = (0usize, 0usize);
    let (mut act_vf, mut act_rp): (Vec<ExtraVfree>, Vec<ExtraRpad>) = (Vec::with_capacity(32), Vec::with_capacity(64));

    for i in 0..n {
        let iu = i as U;
        #[cfg(test)]
        migration_trace::at(iu);
        while vf_ptr < vf.len() && vf[vf_ptr].lo <= iu {
            let mut v = vf[vf_ptr];
            vf_ptr += 1;
            let tv = touch[v.q as usize];
            if v.hi == 0 || tv < v.hi {
                v.hi = tv;
            }
            if v.hi > iu {
                act_vf.push(v);
            }
        }
        while rp_ptr < rp.len() && rp[rp_ptr].lo <= iu {
            let mut r = rp[rp_ptr];
            rp_ptr += 1;
            let lim = touch[r.dq as usize].min(nmod[r.aq as usize]);
            if r.hi == 0 || lim < r.hi {
                r.hi = lim;
            }
            if r.hi > iu {
                act_rp.push(r);
            }
        }
        if !act_vf.is_empty() {
            act_vf.retain(|x| x.hi > iu);
        }
        if !act_rp.is_empty() {
            act_rp.retain(|x| x.hi > iu);
        }
        if ps.stack.is_empty() {
            ps.restore_rpad(iu, iu, &touch, &nmod, &act_vf, &act_rp);
        }
        if ps.max_ovf_hi > ps.target_cap {
            ps.reclaim_ovf();
        }

        let g = prog[i];
        if g.k == 15 {
            let end_i = cond_end[i];
            if ps.stack.is_empty() {
                ps.restore_rpad(iu, end_i, &touch, &nmod, &act_vf, &act_rp);
            }
            let dummy = Gate { k: 0, b: LL, a: LL, t: LL, bt: LL, cond: LL };
            let cur_depth = ps.stack.len() as U;
            for w in 0..MAXW as U {
                let wu = w as usize;
                if ps.phys[wu] == UU && matches!(ps.ev_kind[wu], 1 | 2 | 3) && ps.ev_depth[wu] == cur_depth && touch[wu] < end_i {
                    ps.require(iu, dummy, w, &touch, &nmod, &act_vf, &act_rp);
                }
                if ps.phys[wu] != UU && ps.anc_refcnt[wu] > 0 && nmod[wu] < end_i {
                    for d in 0..MAXW as U {
                        let du = d as usize;
                        if ps.phys[du] == UU && matches!(ps.ev_kind[du], 2 | 3) && ps.ev_depth[du] == cur_depth && ps.ev_anc[du] == w {
                            ps.require(iu, dummy, d, &touch, &nmod, &act_vf, &act_rp);
                        }
                    }
                }
            }
            if ps.stack.is_empty() {
                let mut unm = 0u32;
                for w in 0..MAXW {
                    if ps.phys[w] == UU && touch[w] < end_i {
                        unm += 1;
                    }
                }
                let want = if unm > 0 { unm.max(4).min(12) as usize } else { 0 };
                if want > 0 && ps.free_slots.len() < want {
                    for v in 0..MAXW as U {
                        if ps.free_slots.len() >= want {
                            break;
                        }
                        let vu = v as usize;
                        if ps.phys[vu] == UU || ps.phys[vu] >= ps.target_cap || ps.anc_refcnt[vu] > 0 || touch[vu] <= end_i || !ps.clean1(vu) {
                            continue;
                        }
                        let id = ps.phys[vu];
                        ps.logical[id as usize] = UU;
                        ps.phys[vu] = UU;
                        ps.ev_kind[vu] = 1;
                        #[cfg(test)]
                        migration_trace::record(1, vu as U, id, UU, 0);
                        ps.ev_depth[vu] = 0;
                        ps.free_slots.push(id);
                    }
                    // 2) Quiet sym copies
                    if ps.free_slots.len() < want {
                        let mut val_anc: HashMap<U, U> = HashMap::with_capacity(2048);
                        for u0 in 0..MAXW as U {
                            let uu = u0 as usize;
                            if ps.phys[uu] == UU || ps.phys[uu] >= ps.target_cap || nmod[uu] <= end_i || ps.q[uu] <= 1 {
                                continue;
                            }
                            let qv = ps.q[uu];
                            match val_anc.get_mut(&qv) {
                                Some(cur) if nmod[uu] > nmod[*cur as usize] => {
                                    *cur = u0;
                                }
                                None => {
                                    val_anc.insert(qv, u0);
                                }
                                _ => {}
                            }
                        }
                        for v in 0..MAXW as U {
                            if ps.free_slots.len() >= want {
                                break;
                            }
                            let vu = v as usize;
                            if ps.phys[vu] == UU || ps.phys[vu] >= ps.target_cap || ps.anc_refcnt[vu] > 0 {
                                continue;
                            }
                            if touch[vu] <= end_i || ps.q[vu] <= 1 {
                                continue;
                            }
                            let mut found_u: U = UU;
                            let mut found_neg: u8 = 0;
                            let qv = ps.q[vu];
                            let qv_neg = ps.al.xx(1, qv);
                            for (tv, neg) in [(qv, 0u8), (qv_neg, 1u8)] {
                                if found_u != UU {
                                    break;
                                }
                                if let Some(&cand) = val_anc.get(&tv) {
                                    if cand != v && ps.phys[cand as usize] != UU {
                                        found_u = cand;
                                        found_neg = neg;
                                    } else if cand == v {
                                        for uu in 0..MAXW as U {
                                            let uuu = uu as usize;
                                            if uu != v
                                                && ps.phys[uuu] != UU
                                                && ps.phys[uuu] < ps.target_cap
                                                && nmod[uuu] > end_i
                                                && ps.q[uuu] == tv
                                            {
                                                found_u = uu;
                                                found_neg = neg;
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                            if found_u != UU {
                                let id = ps.phys[vu];
                                let fuu = found_u as usize;
                                ps.logical[id as usize] = UU;
                                ps.phys[vu] = UU;
                                ps.ev_kind[vu] = 2;
                                #[cfg(test)]
                                migration_trace::record(2, vu as U, id, found_u, found_neg);
                                ps.ev_anc[vu] = found_u;
                                ps.ev_neg[vu] = found_neg;
                                ps.ev_depth[vu] = 0;
                                ps.anc_refcnt[fuu] += 1;
                                ps.free_slots.push(id);
                            }
                        }
                    }
                    ps.pre_rpad(want, end_i, 0, &touch, &nmod, &act_rp);
                    if ps.free_slots.len() < want {
                        for vf_e in &act_vf {
                            if ps.free_slots.len() >= want {
                                break;
                            }
                            if vf_e.hi <= end_i {
                                continue;
                            }
                            let v = vf_e.q;
                            let vu = v as usize;
                            if ps.phys[vu] == UU || ps.phys[vu] >= ps.target_cap || ps.anc_refcnt[vu] > 0 || touch[vu] <= end_i {
                                continue;
                            }
                            let id = ps.phys[vu];
                            ps.logical[id as usize] = UU;
                            ps.phys[vu] = UU;
                            ps.ev_kind[vu] = 4;
                            #[cfg(test)]
                            migration_trace::record(4, vu as U, id, UU, 0);
                            ps.q[vu] = 0;
                            ps.free_slots.push(id);
                        }
                    }
                    ps.pre_rpad(want, end_i, UU, &touch, &nmod, &act_rp);
                }
            }
        }
        if g.k == 16 {
            let cur_d = ps.stack.len() as U;
            let dummy = Gate { k: 16, b: LL, a: LL, t: LL, bt: LL, cond: LL };
            for w in 0..MAXW as U {
                let wu = w as usize;
                if ps.phys[wu] == UU && (ps.ev_kind[wu] == 1 || ps.ev_kind[wu] == 2) && ps.ev_depth[wu] == cur_d {
                    ps.require(iu, dummy, w, &touch, &nmod, &act_vf, &act_rp);
                }
            }
            // Restore placement while swaps are still guarded. Active lanes
            // follow the remap; inactive lanes already occupy the entry slots.
            let loans = std::mem::take(&mut ps.stack.last_mut().unwrap().borrowed);
            for (w, id) in loans {
                ps.relocate(id, ps.phys[w as usize]);
            }
        }
        for w in [g.t, if g.k == 10 { g.a } else { LL }] {
            if w != LL && modifies_wire(g, w) && ps.anc_refcnt[w as usize] > 0 {
                for d in 0..MAXW as U {
                    let du = d as usize;
                    if ps.phys[du] == UU && (ps.ev_kind[du] == 2 || ps.ev_kind[du] == 3) && ps.ev_anc[du] == w as U {
                        ps.require(iu, g, d, &touch, &nmod, &act_vf, &act_rp);
                    }
                }
            }
        }
        // Mirror restoration and swaps at the ABI tail before the first spill.
        if i + 96 == n && ps.ovf_ops.is_empty() {
            ps.restore_rpad(iu, UU, &touch, &nmod, &act_vf, &act_rp);
            for v in 0..512u32 {
                ps.require(iu, g, v, &touch, &nmod, &act_vf, &act_rp);
            }
            if ps.ovf_ops.is_empty() {
                for a in 0..512u32 {
                    ps.relocate(a, ps.phys[a as usize]);
                }
            }
        }
        // A zero control makes this CCX an identity. Under pressure its
        // control may itself be the only zero slot, unavailable as a target.
        let skip = g.k == 13 && !ps.stack.is_empty() && ps.free_slots.is_empty()
            && ps.phys[g.t as usize] == UU
            && (ps.q[g.a as usize] == 0 || ps.q[g.b as usize] == 0);
        if !skip {
            if g.b != LL {
                ps.require(iu, g, g.b as U, &touch, &nmod, &act_vf, &act_rp);
            }
            if g.a != LL {
                ps.require(iu, g, g.a as U, &touch, &nmod, &act_vf, &act_rp);
            }
            if g.t != LL {
                ps.require(iu, g, g.t as U, &touch, &nmod, &act_vf, &act_rp);
            }
        }

        for (k, z) in [g.b, g.a, g.t].into_iter().enumerate() {
            if z != LL {
                touch[z as usize] = next_touch[i][k];
            }
        }
        if g.t != LL && modifies_wire(g, g.t) {
            nmod[g.t as usize] = next_mod_t[i];
        }
        if g.k == 10 && g.a != LL {
            nmod[g.a as usize] = next_mod_a[i];
        }

        let local = if g.cond == LL { 1 } else { bits[g.cond as usize] };
        let act = ps.al.aa(guard, local);
        match g.k {
            3 => {
                let b = bits[g.bt as usize];
                bits[g.bt as usize] = ps.al.xx(b, act);
            }
            4 | 5 => {
                let b = bits[g.bt as usize];
                bits[g.bt as usize] = ps.al.mux(act, b, (g.k == 5) as U);
            }
            6 => {
                let t = g.t as usize;
                ps.q[t] = ps.al.xx(ps.q[t], local);
            }
            8 => {
                let (t, a) = (g.t as usize, g.a as usize);
                let y = ps.al.aa(local, ps.q[a]);
                ps.q[t] = ps.al.xx(ps.q[t], y);
            }
            10 => {
                let (t, a) = (g.t as usize, g.a as usize);
                let x = ps.al.xx(ps.q[a], ps.q[t]);
                let z = ps.al.aa(local, x);
                ps.q[a] = ps.al.xx(ps.q[a], z);
                ps.q[t] = ps.al.xx(ps.q[t], z);
            }
            11 | 12 => {
                if g.k == 12 {
                    let b = bits[g.bt as usize];
                    let v = ps.al.variable();
                    bits[g.bt as usize] = ps.al.mux(act, b, v);
                }
                let t = g.t as usize;
                ps.q[t] = ps.al.mux(local, ps.q[t], 0);
            }
            13 => {
                let (t, a, b) = (g.t as usize, g.a as usize, g.b as usize);
                let y = ps.al.aa(ps.q[a], ps.q[b]);
                let y = ps.al.aa(local, y);
                ps.q[t] = ps.al.xx(ps.q[t], y);
            }
            15 => {
                ps.stack.push(Frame { before: ps.q.clone(), borrowed: Vec::new(), condition: local, enclosing: guard });
                guard = act;
            }
            16 => {
                let f = ps.stack.pop().unwrap();
                guard = f.enclosing;
                for v in 0..MAXW {
                    if f.before[v] != ps.q[v] {
                        ps.q[v] = ps.al.mux(f.condition, f.before[v], ps.q[v]);
                    }
                }
            }
            _ => {}
        }
    }
    ps.ovf_ops
}

struct ChosenEdit {
    s: usize,
    e: usize,
    rep: Vec<Op>,
    kind: u8,
    dt: isize,
    deleted_bts: Vec<BitId>,
}

fn deleted_hmr_bits(orig: &[Op], rep: &[Op]) -> Vec<BitId> {
    let mut orig_cnt: HashMap<u64, usize> = HashMap::new();
    for g in orig {
        if g.kind == K::Hmr && g.c_target != NO_BIT {
            *orig_cnt.entry(g.c_target.0).or_insert(0) += 1;
        }
    }
    if orig_cnt.is_empty() {
        return Vec::new();
    }
    let mut rep_cnt: HashMap<u64, usize> = HashMap::new();
    for g in rep {
        if g.kind == K::Hmr && g.c_target != NO_BIT {
            *rep_cnt.entry(g.c_target.0).or_insert(0) += 1;
        }
    }
    let mut out = Vec::new();
    for (bt, c) in orig_cnt {
        if c > rep_cnt.get(&bt).copied().unwrap_or(0) {
            out.push(BitId(bt));
        }
    }
    out
}

/// Checks `bt` liveness starting immediately after `chosen[edit_idx]` against the virtual
/// combined post-edit stream (catching cases where another chosen edit removes a later overwrite).
fn is_bit_dead_in_edited_stream(
    ops: &[Op],
    chosen: &[ChosenEdit],
    edit_idx: usize,
    bt: BitId,
) -> bool {
    if bt == NO_BIT {
        return true;
    }
    let mut rel_depth: i32 = 0;
    let mut min_rel_depth: i32 = 0;
    let mut pos = chosen[edit_idx].e;
    let mut next_ed = edit_idx + 1;

    let step = |g: &Op, rel_depth: &mut i32, min_rel_depth: &mut i32| -> Option<bool> {
        if g.kind == K::PushCondition {
            if g.c_condition == bt {
                return Some(false);
            }
            *rel_depth += 1;
            return None;
        }
        if g.kind == K::PopCondition {
            *rel_depth -= 1;
            if *rel_depth < *min_rel_depth {
                *min_rel_depth = *rel_depth;
            }
            return None;
        }
        if g.c_condition == bt {
            return Some(false);
        }
        if g.c_target == bt {
            if matches!(g.kind, K::Hmr | K::BitStore0 | K::BitStore1) {
                if g.c_condition == NO_BIT && *rel_depth == *min_rel_depth {
                    return Some(true);
                }
                return None;
            }
            return Some(false);
        }
        None
    };

    while next_ed < chosen.len() {
        let ed = &chosen[next_ed];
        for g in &ops[pos..ed.s] {
            if let Some(res) = step(g, &mut rel_depth, &mut min_rel_depth) {
                return res;
            }
        }
        for g in &ed.rep {
            if let Some(res) = step(g, &mut rel_depth, &mut min_rel_depth) {
                return res;
            }
        }
        pos = ed.e;
        next_ed += 1;
    }
    for g in &ops[pos..] {
        if let Some(res) = step(g, &mut rel_depth, &mut min_rel_depth) {
            return res;
        }
    }
    true
}

pub(super) fn apply(
    mut ops: Vec<Op>,
    mut all_vf: Vec<ExtraVfree>,
    mut all_rp: Vec<ExtraRpad>,
    cap: U,
) -> (Vec<Op>, Vec<ExtraVfree>, Vec<ExtraRpad>) {
    let t0 = Instant::now();
    let mut use_wide_slide = true;
    let mut cur_ovfs: Option<Vec<usize>> = None;
    let mut round = 0usize;
    let mut retries = 0usize;
    while round < 8 && retries < 4 {
        let prog: Vec<Gate> = ops.iter().map(to_gate).collect();
        let ovfs = match cur_ovfs.take() {
            Some(v) => v,
            None => find_overflows(&prog, &all_vf, &all_rp, cap),
        };
        if ovfs.is_empty() {
            eprintln!("[q1223_shave round {round}] 0 overflows at cap={cap} in {:.2}s", t0.elapsed().as_secs_f64());
            break;
        }
        let mut edits: Vec<ChosenEdit> = Vec::new();
        let mut n_miss = 0usize;
        let mut missed_ops: Vec<usize> = Vec::new();
        for &oi in &ovfs {
            let matched = if let Some((s, e, rep)) = match_phase_apex(&ops, oi) {
                Some((s, e, rep, 0u8))
            } else if let Some((s, e, rep)) = match_phase_apex_2wire(&ops, oi) {
                Some((s, e, rep, 0u8))
            } else if let Some((s, e, rep)) = match_commuting_slide(&ops, oi) {
                Some((s, e, rep, 1u8))
            } else if use_wide_slide {
                if let Some((s, e, rep)) = match_commuting_slide_wide(&ops, oi) {
                    Some((s, e, rep, 2u8))
                } else if let Some((s, e, rep)) = match_gidney_cuccaro(&ops, &prog, oi) {
                    Some((s, e, rep, 3u8))
                } else if let Some((s, e, rep)) = match_folded_gidney_cuccaro(&ops, &prog, oi) {
                    Some((s, e, rep, 4u8))
                } else if let Some((s, e, rep)) = match_bona_dirty_step(&ops, &prog, oi) {
                    Some((s, e, rep, 5u8))
                } else if let Some((s, e, rep)) = match_twosided_gidney_cuccaro(&ops, &prog, oi, &all_rp) {
                    Some((s, e, rep, 4u8))
                } else if let Some((s, e, rep)) = match_bona_twosided(&ops, &prog, oi) {
                    Some((s, e, rep, 6u8))
                } else {
                    None
                }
            } else if let Some((s, e, rep)) = match_gidney_cuccaro(&ops, &prog, oi) {
                Some((s, e, rep, 3u8))
            } else if let Some((s, e, rep)) = match_folded_gidney_cuccaro(&ops, &prog, oi) {
                Some((s, e, rep, 4u8))
            } else if let Some((s, e, rep)) = match_bona_dirty_step(&ops, &prog, oi) {
                Some((s, e, rep, 5u8))
            } else if let Some((s, e, rep)) = match_twosided_gidney_cuccaro(&ops, &prog, oi, &all_rp) {
                Some((s, e, rep, 4u8))
            } else if let Some((s, e, rep)) = match_bona_twosided(&ops, &prog, oi) {
                Some((s, e, rep, 6u8))
            } else {
                None
            };
            if let Some((s, e, rep, kind)) = matched {
                let t_old = ops[s..e].iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count() as isize;
                let t_new = rep.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count() as isize;
                let deleted_bts = deleted_hmr_bits(&ops[s..e], &rep);
                edits.push(ChosenEdit {
                    s,
                    e,
                    rep,
                    kind,
                    dt: t_new - t_old,
                    deleted_bts,
                });
            } else {
                n_miss += 1;
                missed_ops.push(oi);
            }
        }
        // Rank overlapping proposals by actual avoided T cost first, then matcher priority, then position.
        edits.sort_by_key(|x| (x.dt, x.kind, x.s));
        let mut chosen: Vec<ChosenEdit> = Vec::new();
        for ed in edits {
            if !chosen.iter().any(|c| ed.s < c.e && ed.e > c.s) {
                chosen.push(ed);
            }
        }
        chosen.sort_by_key(|x| x.s);
        // Re-validate liveness of every deleted measurement bit against the final combined edit set.
        loop {
            let mut keep = vec![true; chosen.len()];
            let mut dropped = false;
            for idx in 0..chosen.len() {
                for &bt in &chosen[idx].deleted_bts {
                    if !is_bit_dead_in_edited_stream(&ops, &chosen, idx, bt) {
                        keep[idx] = false;
                        dropped = true;
                        break;
                    }
                }
            }
            if !dropped {
                break;
            }
            let mut filtered = Vec::with_capacity(chosen.len());
            for (ed, k) in chosen.into_iter().zip(keep) {
                if k {
                    filtered.push(ed);
                }
            }
            chosen = filtered;
        }
        let (mut n_ccz, mut n_slide, mut n_wslide, mut n_cucc, mut n_fcucc, mut n_bona) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
        let mut round_dt = 0isize;
        for ed in &chosen {
            round_dt += ed.dt;
            match ed.kind {
                0 => n_ccz += 1,
                1 => n_slide += 1,
                2 => n_wslide += 1,
                3 => n_cucc += 1,
                4 => n_fcucc += 1,
                _ => n_bona += 1,
            }
        }
        eprintln!(
            "[q1223_shave round {round}] cap={cap} ovfs={} -> applied ccz={n_ccz} slide={n_slide} wslide={n_wslide} cuccaro={n_cucc} fcucc={n_fcucc} bona={n_bona} missed={n_miss} dT={round_dt:+} in {:.2}s",
            ovfs.len(),
            t0.elapsed().as_secs_f64()
        );
        if !missed_ops.is_empty() {
            eprintln!("  missed sample ({}): {:?}", missed_ops.len(), &missed_ops[..missed_ops.len().min(30)]);
            if round >= 4 || chosen.is_empty() {
                let mut shown: Vec<usize> = missed_ops.iter().copied().filter(|&x| x < 5_700_000).take(3).collect();
                shown.extend(missed_ops.iter().copied().filter(|&x| x >= 5_700_000).take(3));
                for mi in shown {
                    eprintln!("  --- missed op={mi} ---");
                    let a = mi.saturating_sub(10);
                    let b = (mi + 14).min(ops.len());
                    for k in a..b {
                        let o = &ops[k];
                        let mark = if k == mi { ">>>" } else { "   " };
                        eprintln!("  {mark} {k}: {:?} a={} b={} t={} bt={} cond={}", o.kind, o.q_control1.0 as i64, o.q_control2.0 as i64, o.q_target.0 as i64, o.c_target.0 as i64, o.c_condition.0 as i64);
                    }
                }
            }
        }
        if chosen.is_empty() {
            break;
        }
        let n = ops.len();
        let mut map_lo: Vec<U> = vec![0; n + 1];
        let mut map_hi: Vec<U> = vec![0; n + 1];
        let mut out: Vec<Op> = Vec::with_capacity(n + 1024);
        let mut cur = 0usize;
        for ed in chosen {
            for k in cur..ed.s {
                let np = out.len() as U;
                map_lo[k] = np;
                map_hi[k] = np;
                out.push(ops[k]);
            }
            let out_s = out.len() as U;
            out.extend_from_slice(&ed.rep);
            let out_e = out.len() as U;
            for k in ed.s..ed.e {
                map_lo[k] = out_e;
                map_hi[k] = out_s;
            }
            cur = ed.e;
        }
        for k in cur..n {
            let np = out.len() as U;
            map_lo[k] = np;
            map_hi[k] = np;
            out.push(ops[k]);
        }
        let end_u = out.len() as U;
        map_lo[n] = end_u;
        map_hi[n] = end_u;

        // Conservatively remap donor windows!
        let mut next_vf = if n_wslide > 0 { all_vf.clone() } else { std::mem::take(&mut all_vf) };
        let mut next_rp = if n_wslide > 0 { all_rp.clone() } else { std::mem::take(&mut all_rp) };
        next_vf.retain_mut(|v| {
            let lo = (v.lo as usize).min(n);
            v.lo = map_lo[lo];
            if v.hi != 0 {
                let hi = (v.hi as usize).min(n);
                v.hi = map_hi[hi];
                v.lo < v.hi
            } else {
                true
            }
        });
        next_rp.retain_mut(|r| {
            let lo = (r.lo as usize).min(n);
            r.lo = map_lo[lo];
            if r.hi != 0 {
                let hi = (r.hi as usize).min(n);
                r.hi = map_hi[hi];
                r.lo < r.hi
            } else {
                true
            }
        });
        if n_wslide > 0 {
            let next_prog: Vec<Gate> = out.iter().map(to_gate).collect();
            let next_ovfs = find_overflows(&next_prog, &next_vf, &next_rp, cap);
            if next_ovfs.len() >= ovfs.len() {
                eprintln!(
                    "[q1223_shave round {round}] widened slides failed to lower overflow pressure ({} -> {}); retrying round without wide slides",
                    ovfs.len(),
                    next_ovfs.len()
                );
                use_wide_slide = false;
                cur_ovfs = Some(ovfs);
                retries += 1;
                continue;
            }
            ops = out;
            all_vf = next_vf;
            all_rp = next_rp;
            cur_ovfs = Some(next_ovfs);
        } else {
            ops = out;
            all_vf = next_vf;
            all_rp = next_rp;
        }
        round += 1;
    }
    (ops, all_vf, all_rp)
}

#[cfg(test)]
#[test]
fn pt2_migrations() {
    use super::dec3_pack::{apply_with_cap, guard_tests::circuit, migration_trace as trace};
    let mut events = 0;
    for case in 0..=256 {
        let ops = circuit(case);
        let prog: Vec<_> = ops.iter().map(to_gate).collect();
        trace::start();
        assert!(find_overflows(&prog, &[], &[], 512).is_empty(), "case={case}");
        let dry = trace::take();
        trace::start();
        apply_with_cap(ops, vec![], vec![], 512);
        let actual = trace::take();
        assert_eq!(actual, dry, "case={case}");
        assert!(!actual.is_empty());
        if case != 0 {
            let first = actual[0];
            match case % 8 {
                0 | 4 => {
                    assert_eq!(first.1, 2);
                    assert_eq!(prog[first.0 as usize].k, 15, "quiet copy");
                }
                1 | 5 => assert_ne!(first.2, 0, "mismatched inactive donor"),
                2 | 6 => assert_eq!((first.1, first.5), (2, (case % 8 == 6) as u8)),
                _ => assert_eq!(first.1, 1),
            }
        }
        events += actual.len();
    }
    // Force a real overflow after an earlier successful allocation.
    let mut ops = circuit(0);
    let x = mk_ccx(9, 10, 513);
    ops.insert(8, x);
    let x = mk_ccx(11, 12, 514);
    ops.insert(9, x);
    let prog: Vec<_> = ops.iter().map(to_gate).collect();
    trace::start();
    let first = find_overflows(&prog, &[], &[], 512)[0];
    assert_eq!(first, 9);
    let dry = trace::take();
    trace::start();
    let err = std::panic::catch_unwind(|| apply_with_cap(ops, vec![], vec![], 512)).unwrap_err();
    let msg = err.downcast_ref::<String>().unwrap();
    assert!(msg.starts_with(&format!("NO_FREE op={first} ")), "{msg}");
    let prefix: Vec<_> = dry.into_iter().take_while(|e| e.0 < first as U).collect();
    assert!(!prefix.is_empty());
    assert_eq!(trace::take(), prefix);
    eprintln!("PT2 full_events={events} prefix_events={} first_overflow={first}", prefix.len());
}
