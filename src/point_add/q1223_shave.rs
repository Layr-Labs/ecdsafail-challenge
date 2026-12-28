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
        // Supports both one-sided `CX(c, b); P_X(c)` and two-sided `P_A(b); CX(c, b); P_X(c)`.
        // Since `(B ^ A ^ C)(C ^ X) != 0 => B == X ^ A`, we replace `(B ^ K)` by `(X ^ A ^ K)`.
        let p1 = parse_two_sided(ops, s, i, b, c, t, true)?;
        // Compute XOR multiset of (S ^ R ^ X ^ A)
        let mut parity: HashMap<u64, u8> = HashMap::new();
        for &qw in s_wires
            .iter()
            .chain(r_wires.iter())
            .chain(p1.b_wires.iter())
            .chain(p1.a_wires.iter())
        {
            *parity.entry(qw).or_insert(0) ^= 1;
        }
        let mut xk_wires: Vec<u64> = parity
            .into_iter()
            .filter(|&(_, p)| p == 1)
            .map(|(qw, _)| qw)
            .collect();
        xk_wires.sort_unstable();
        let k_x = has_xw ^ has_xt ^ p1.b_x ^ p1.a_x;
        let k0_opt = if xk_wires.is_empty() {
            None
        } else {
            let k0 = xk_wires.iter().copied().find(|&qw| {
                qw != b
                    && qw != c
                    && qw != t
                    && !p1.a_wires.contains(&qw)
                    && !p1.b_wires.contains(&qw)
                    && !ops[(i + 1)..u].iter().any(|g| touches_q(g, qw))
            })?;
            Some(k0)
        };
        let mut rep = Vec::with_capacity(64);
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
        // 3) Phase (B ^ A ^ C)(C ^ X)(X ^ A ^ K) via single CCZ(c, b, k0) (or CZ/0 if xk empty)
        if let Some(k0) = k0_opt {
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
        } else if k_x {
            rep.extend_from_slice(&ops[s..i]);
            rep.push(mk_cz(c, b));
            rep.extend_from_slice(&ops[(i + 1)..u]);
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

/// 1b) Exact 0-T Unfolded Gidney Phase-Apex Collapse (`ΔT = 0, ΔQ = -1, -1 Hmr`):
/// Collapses `CX(c,a); CX(c,b); CCX(a,b,m); CX(c,m); CX(m,x); CX(m,y); CZ(x,y);
/// {CX(m,y), CX(m,x)}; Z(m); CX(c,m); Hmr(m,bt); [CZ(a,b if bt)]` into ancilla-free
/// `CZ(x,y); CZ(c,x); CZ(c,y); CX(c,a); CX(c,b); CX(y,x); CCZ(a,b,x); CX(y,x)`.
fn match_unfolded_phase_apex(ops: &[Op], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let lo = i.saturating_sub(14);
    let hi_s = i.min(ops.len().saturating_sub(13));
    for s in (lo..=hi_s).rev() {
        if s + 12 >= ops.len() {
            continue;
        }
        let (g0, g1, g2, g3) = (&ops[s], &ops[s + 1], &ops[s + 2], &ops[s + 3]);
        if g0.kind != K::CX || g1.kind != K::CX || g2.kind != K::CCX || g3.kind != K::CX {
            continue;
        }
        if g0.c_condition != NO_BIT || g1.c_condition != NO_BIT || g2.c_condition != NO_BIT || g3.c_condition != NO_BIT {
            continue;
        }
        let c = g0.q_control1.0;
        let a = g0.q_target.0;
        let b = g1.q_target.0;
        let m = g2.q_target.0;
        if g1.q_control1.0 != c || a == b || a == c || b == c || m == a || m == b || m == c {
            continue;
        }
        if !((g2.q_control1.0 == a && g2.q_control2.0 == b) || (g2.q_control1.0 == b && g2.q_control2.0 == a)) {
            continue;
        }
        if g3.q_control1.0 != c || g3.q_target.0 != m {
            continue;
        }
        let (g4, g5, g6, g7, g8, g9, g10, g11) = (
            &ops[s + 4], &ops[s + 5], &ops[s + 6], &ops[s + 7],
            &ops[s + 8], &ops[s + 9], &ops[s + 10], &ops[s + 11],
        );
        if g4.kind != K::CX || g5.kind != K::CX || g6.kind != K::CZ
            || g7.kind != K::CX || g8.kind != K::CX || g9.kind != K::Z
            || g10.kind != K::CX || g11.kind != K::Hmr
        {
            continue;
        }
        if [g4, g5, g6, g7, g8, g9, g10, g11].iter().any(|g| g.c_condition != NO_BIT) {
            continue;
        }
        if g4.q_control1.0 != m || g5.q_control1.0 != m {
            continue;
        }
        let x = g4.q_target.0;
        let y = g5.q_target.0;
        if x == y || [a, b, c, m].contains(&x) || [a, b, c, m].contains(&y) {
            continue;
        }
        if !((g6.q_control1.0 == x && g6.q_target.0 == y) || (g6.q_control1.0 == y && g6.q_target.0 == x)) {
            continue;
        }
        if g7.q_control1.0 != m || g8.q_control1.0 != m {
            continue;
        }
        if !((g7.q_target.0 == y && g8.q_target.0 == x) || (g7.q_target.0 == x && g8.q_target.0 == y)) {
            continue;
        }
        if g9.q_target.0 != m || g10.q_control1.0 != c || g10.q_target.0 != m || g11.q_target.0 != m || g11.c_target == NO_BIT {
            continue;
        }
        let bt = g11.c_target;
        let end_excl = if ops[s + 12].kind == K::CZ
            && ops[s + 12].c_condition == bt
            && ((ops[s + 12].q_control1.0 == a && ops[s + 12].q_target.0 == b)
                || (ops[s + 12].q_control1.0 == b && ops[s + 12].q_target.0 == a))
        {
            s + 13
        } else if s + 14 < ops.len()
            && ops[s + 12].kind == K::PushCondition
            && ops[s + 12].c_condition == bt
            && ops[s + 13].kind == K::CZ
            && ops[s + 13].c_condition == NO_BIT
            && ((ops[s + 13].q_control1.0 == a && ops[s + 13].q_target.0 == b)
                || (ops[s + 13].q_control1.0 == b && ops[s + 13].q_target.0 == a))
            && ops[s + 14].kind == K::PopCondition
        {
            s + 15
        } else {
            continue;
        };
        if i < s || i >= end_excl {
            continue;
        }
        if !is_bit_dead_after(ops, end_excl, bt) {
            continue;
        }
        if !is_clean_zero_at(ops, s + 2, m) {
            continue;
        }
        let rep = vec![
            mk_cz(x, y),
            mk_cz(c, x),
            mk_cz(c, y),
            mk_cx(c, a),
            mk_cx(c, b),
            mk_cx(y, x),
            mk_ccz(a, b, x),
            mk_cx(y, x),
        ];
        return Some((s, end_excl, rep));
    }
    None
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

/// 3) Exact +1-T General Gidney->Cuccaro (`ΔT = +1, ΔQ = -1`, both sum-writing UMA and carry-only MAJ^-1).
fn match_gidney_cuccaro(ops: &[Op], prog: &[Gate], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let lo = i.saturating_sub(160);
    for s in (lo..i).rev() {
        if s + 3 >= ops.len() || (s + 2 != i && s + 3 >= i) {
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
        let hi = (s + 600).min(prog.len().saturating_sub(5));
        let min_e = (i + 1).max(s + 4);
        if min_e > hi {
            continue;
        }
        for e in min_e..=hi {
            let (e0, e1) = (prog[e], prog[e + 1]);
            if !(e0.k == 8 && e0.a == c && e0.t == m && e0.cond == LL && e1.k == 12 && e1.t == m && e1.cond == LL && e1.bt != LL) {
                continue;
            }
            let bt = e1.bt;
            // Support both inline CZ(a0,b0 if bt) and PushCondition(bt); CZ(a0,b0); PopCondition
            let post_cz = if e + 4 < prog.len()
                && prog[e + 2].k == 9
                && prog[e + 2].cond == bt
                && ((prog[e + 2].a == a0 && prog[e + 2].t == b0) || (prog[e + 2].a == b0 && prog[e + 2].t == a0))
            {
                e + 3
            } else if e + 6 < prog.len()
                && prog[e + 2].k == 15
                && prog[e + 2].cond == bt
                && prog[e + 3].k == 9
                && prog[e + 3].cond == LL
                && ((prog[e + 3].a == a0 && prog[e + 3].t == b0) || (prog[e + 3].a == b0 && prog[e + 3].t == a0))
                && prog[e + 4].k == 16
            {
                e + 5
            } else {
                continue;
            };
            // Match either sum-writing uncompute (CX(keep,sum); CX(c,a0); CX(c,b0))
            // or carry-only comparator uncompute (CX(c,a0); CX(c,b0)).
            let (does_sum, keep, sum, end_excl) = if post_cz + 2 < prog.len()
                && prog[post_cz].k == 8
                && prog[post_cz].cond == LL
                && ((prog[post_cz].a == a0 && prog[post_cz].t == b0) || (prog[post_cz].a == b0 && prog[post_cz].t == a0))
                && prog[post_cz + 1].k == 8
                && prog[post_cz + 1].cond == LL
                && prog[post_cz + 1].a == c
                && prog[post_cz + 2].k == 8
                && prog[post_cz + 2].cond == LL
                && prog[post_cz + 2].a == c
                && ((prog[post_cz + 1].t == a0 && prog[post_cz + 2].t == b0)
                    || (prog[post_cz + 1].t == b0 && prog[post_cz + 2].t == a0))
            {
                (true, prog[post_cz].a, prog[post_cz].t, post_cz + 3)
            } else if post_cz + 1 < prog.len()
                && prog[post_cz].k == 8
                && prog[post_cz].cond == LL
                && prog[post_cz].a == c
                && prog[post_cz + 1].k == 8
                && prog[post_cz + 1].cond == LL
                && prog[post_cz + 1].a == c
                && ((prog[post_cz].t == a0 && prog[post_cz + 1].t == b0)
                    || (prog[post_cz].t == b0 && prog[post_cz + 1].t == a0))
            {
                (false, b0, a0, post_cz + 2)
            } else {
                continue;
            };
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
            if does_sum {
                rep.push(mk_cx(c, sum));
            } else {
                rep.push(mk_cx(keep, sum));
            }
            return Some((s, end_excl, rep));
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
/// Handles BOTH one-sided and two-sided folded carry steps:
///   `[p1_fwd(a, c)]; CCX(a, c, m); [p1_rev(a, c)]; CX(c, m); [inner(m)];
///    CX(c, m); Hmr(m, bt); [p1_fwd(a, c)]; CZ(a, c if bt); [p1_rev(a, c)]; [optional sum write]`
/// by borrowing an untouched wire `b0 in p1.b_wires` to hold `MAJ(a ^ A, B, c)` in-place.
fn match_folded_gidney_cuccaro(ops: &[Op], prog: &[Gate], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let lo = i.saturating_sub(240);
    for ccx_idx in (lo..=i).rev() {
        let g = &ops[ccx_idx];
        if g.kind != K::CCX || g.c_condition != NO_BIT {
            continue;
        }
        let m = g.q_target.0;
        let q1 = g.q_control1.0;
        let q2 = g.q_control2.0;
        if m == q1 || m == q2 || q1 == q2 {
            continue;
        }
        for &(a, c) in &[(q1, q2), (q2, q1)] {
            for plen in 1..=24usize {
                if ccx_idx < plen || ccx_idx + 1 + plen >= ops.len() {
                    break;
                }
                let gm = &ops[ccx_idx + 1 + plen];
                if gm.kind != K::CX || gm.c_condition != NO_BIT || gm.q_control1.0 != c || gm.q_target.0 != m {
                    continue;
                }
                let s = ccx_idx - plen;
                let fwd_end = ccx_idx + 2 + plen;
                if fwd_end >= ops.len() || (ccx_idx != i && fwd_end > i) {
                    continue;
                }
                let p1 = match parse_two_sided(ops, s, ccx_idx, a, c, m, true) {
                    Some(v) if !v.b_wires.is_empty() => v,
                    _ => continue,
                };
                if parse_two_sided(ops, ccx_idx + 1, ccx_idx + 1 + plen, a, c, m, false).as_ref() != Some(&p1) {
                    continue;
                }
                let max_e = (fwd_end + 1200).min(ops.len().saturating_sub(2 * plen + 3));
                let min_e = (i + 1).max(fwd_end);
                if min_e > max_e {
                    continue;
                }
                for e in min_e..=max_e {
                    let (e0, e1) = (&ops[e], &ops[e + 1]);
                    if e0.kind != K::CX || e0.c_condition != NO_BIT || e0.q_control1.0 != c || e0.q_target.0 != m {
                        continue;
                    }
                    if e1.kind != K::Hmr || e1.c_condition != NO_BIT || e1.q_target.0 != m || e1.c_target == NO_BIT {
                        continue;
                    }
                    let bt = e1.c_target;
                    let cz_idx = e + 2 + plen;
                    if cz_idx >= ops.len() {
                        continue;
                    }
                    if parse_two_sided(ops, e + 2, cz_idx, a, c, m, true).as_ref() != Some(&p1) {
                        continue;
                    }
                    let (post_cz, p_after) = if cz_idx + 1 + plen <= ops.len()
                        && ops[cz_idx].kind == K::CZ
                        && ops[cz_idx].c_condition == bt
                        && ((ops[cz_idx].q_control1.0 == a && ops[cz_idx].q_target.0 == c)
                            || (ops[cz_idx].q_control1.0 == c && ops[cz_idx].q_target.0 == a))
                    {
                        (cz_idx + 1, cz_idx + 1 + plen)
                    } else if cz_idx + 3 + plen <= ops.len()
                        && ops[cz_idx].kind == K::PushCondition
                        && ops[cz_idx].c_condition == bt
                        && ops[cz_idx + 1].kind == K::CZ
                        && ops[cz_idx + 1].c_condition == NO_BIT
                        && ((ops[cz_idx + 1].q_control1.0 == a && ops[cz_idx + 1].q_target.0 == c)
                            || (ops[cz_idx + 1].q_control1.0 == c && ops[cz_idx + 1].q_target.0 == a))
                        && ops[cz_idx + 2].kind == K::PopCondition
                    {
                        (cz_idx + 3, cz_idx + 3 + plen)
                    } else {
                        continue;
                    };
                    if parse_two_sided(ops, post_cz, p_after, a, c, m, false).as_ref() != Some(&p1) {
                        continue;
                    }
                    // Check optional sum write (only when one-sided: p1.a_wires empty && !p1.a_x)
                    let mut does_sum = false;
                    let mut end_excl = p_after;
                    if p1.a_wires.is_empty() && !p1.a_x {
                        let sum_len = p1.b_wires.len() + (p1.b_x as usize) + 1;
                        if p_after + sum_len <= ops.len() {
                            let mut sum_wires: Vec<u64> = Vec::with_capacity(sum_len);
                            let mut sum_x = false;
                            let mut sum_c = false;
                            let mut ok = true;
                            for k in p_after..(p_after + sum_len) {
                                let gk = &ops[k];
                                if gk.c_condition != NO_BIT || gk.q_target.0 != a {
                                    ok = false;
                                    break;
                                }
                                if gk.kind == K::CX {
                                    let w = gk.q_control1.0;
                                    if w == c && !sum_c {
                                        sum_c = true;
                                    } else if !sum_wires.contains(&w) {
                                        sum_wires.push(w);
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                } else if gk.kind == K::X && !sum_x {
                                    sum_x = true;
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            sum_wires.sort_unstable();
                            if ok && sum_c && sum_x == p1.b_x && sum_wires == p1.b_wires {
                                does_sum = true;
                                end_excl = p_after + sum_len;
                            }
                        }
                    }
                    // Verify inner [fwd_end .. e) safety: balanced conditions, a & c untouched, m read-only
                    let mut depth = 0i32;
                    let mut inner_ok = true;
                    for k in fwd_end..e {
                        let gk = &ops[k];
                        if gk.kind == K::PushCondition {
                            depth += 1;
                        } else if gk.kind == K::PopCondition {
                            depth -= 1;
                            if depth < 0 {
                                inner_ok = false;
                                break;
                            }
                        }
                        if touches_q(gk, a) || touches_q(gk, c) || modifies_wire(prog[k], m) {
                            inner_ok = false;
                            break;
                        }
                    }
                    if !inner_ok || depth != 0 {
                        continue;
                    }
                    if !is_bit_dead_after(ops, post_cz, bt) {
                        continue;
                    }
                    if !is_clean_zero_at(ops, ccx_idx, m) {
                        continue;
                    }
                    // All wires in p1.a_wires must not be modified in inner
                    if !p1.a_wires.iter().all(|&w| (fwd_end..e).all(|k| !modifies_wire(prog[k], w))) {
                        continue;
                    }
                    // Pick a wire b0 in p1.b_wires that is NOT touched in inner, while rest of p1.b_wires are unmodified
                    let mut chosen_b0 = u64::MAX;
                    for &cand in &p1.b_wires {
                        if (fwd_end..e).all(|k| !touches_q(&ops[k], cand)) {
                            let rest_unmod = p1.b_wires.iter().all(|&w| {
                                w == cand || (fwd_end..e).all(|k| !modifies_wire(prog[k], w))
                            });
                            if rest_unmod {
                                chosen_b0 = cand;
                                break;
                            }
                        }
                    }
                    if chosen_b0 == u64::MAX {
                        continue;
                    }
                    // Build exact two-sided folded Cuccaro replacement (ΔT = +1, ΔQ = -1, -1 Hmr)
                    let mut rep = Vec::with_capacity((e - fwd_end) + 2 * plen + 8);
                    for &w in &p1.a_wires {
                        rep.push(mk_cx(w, a));
                    }
                    if p1.a_x {
                        rep.push(mk_x(a));
                    }
                    for &w in &p1.b_wires {
                        if w != chosen_b0 {
                            rep.push(mk_cx(w, chosen_b0));
                        }
                    }
                    if p1.b_x {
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
                    if p1.b_x {
                        rep.push(mk_x(chosen_b0));
                    }
                    for &w in &p1.b_wires {
                        if w != chosen_b0 {
                            rep.push(mk_cx(w, chosen_b0));
                        }
                    }
                    if !does_sum {
                        if p1.a_x {
                            rep.push(mk_x(a));
                        }
                        for &w in &p1.a_wires {
                            rep.push(mk_cx(w, a));
                        }
                    }
                    return Some((s, end_excl, rep));
                }
            }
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

/// Helper: verify that an unconditional op slice `slice` leaves every wire in `watch`
/// equal to its initial value (computational basis), even if `slice` temporarily toggles
/// wires in `watch` and restores them, or contains `CCX` gates targeting non-`watch` wires.
fn is_net_identity_on(slice: &[Op], watch: &[u64]) -> bool {
    let mut qs: Vec<u64> = watch.to_vec();
    for g in slice {
        if g.c_condition != NO_BIT || matches!(g.kind, K::PushCondition | K::PopCondition | K::Hmr | K::R | K::Swap) {
            return false;
        }
        for qid in [g.q_control1, g.q_control2, g.q_target] {
            if qid != NO_QUBIT && !qs.contains(&qid.0) {
                qs.push(qid.0);
            }
        }
    }
    qs.sort_unstable();
    qs.dedup();
    let m = qs.len();
    if m > 64 {
        return false;
    }
    let mut rows = [0u128; 64];
    let mut cbit = [false; 64];
    for j in 0..m {
        rows[j] = 1u128 << j;
    }
    let mut next_opaq = m;
    for g in slice {
        match g.kind {
            K::X => {
                let t = qs.binary_search(&g.q_target.0).unwrap();
                cbit[t] ^= true;
            }
            K::CX => {
                let a = qs.binary_search(&g.q_control1.0).unwrap();
                let t = qs.binary_search(&g.q_target.0).unwrap();
                rows[t] ^= rows[a];
                cbit[t] ^= cbit[a];
            }
            K::CCX => {
                let t_q = g.q_target.0;
                if watch.contains(&t_q) {
                    return false;
                }
                if next_opaq >= 128 {
                    return false;
                }
                let t = qs.binary_search(&t_q).unwrap();
                rows[t] ^= 1u128 << next_opaq;
                next_opaq += 1;
            }
            K::Z | K::CZ | K::CCZ | K::Neg => {}
            _ => return false,
        }
    }
    for &w in watch {
        let idx = qs.binary_search(&w).unwrap();
        if rows[idx] != (1u128 << idx) || cbit[idx] {
            return false;
        }
    }
    true
}

fn emit_two_sided(rep: &mut Vec<Op>, p: &TwoPrep, a: u64, c: u64, forward: bool) {
    if forward {
        for &w in &p.a_wires { rep.push(mk_cx(w, a)); }
        if p.a_x { rep.push(mk_x(a)); }
        rep.push(mk_cx(c, a));
        for &w in &p.b_wires { rep.push(mk_cx(w, c)); }
        if p.b_x { rep.push(mk_x(c)); }
    } else {
        if p.b_x { rep.push(mk_x(c)); }
        for &w in &p.b_wires { rep.push(mk_cx(w, c)); }
        rep.push(mk_cx(c, a));
        if p.a_x { rep.push(mk_x(a)); }
        for &w in &p.a_wires { rep.push(mk_cx(w, a)); }
    }
}

/// 7) Exact Pivoted-on-`A` Two-Sided Bona Dirty-Ancilla Toggle (`ΔT = +2, ΔQ = -1, -1 Hmr`):
/// Handles inner steps of the form:
///   `CX(a2, b02); P_{B2_rest}(b02); CX(m, a2); [X(b02)]; CCX(b02, a2, dst); unprep; CX(a2, dst)`
/// which computes `dst ^= a2 ^ (a2 ^ B2)(a2 ^ m) == MAJ(a2, B2, m)` inside a one- or two-sided
/// outer carry step `m = MAJ(a ^ A1, B1, c)`.
fn match_bona_twosided_pivoted_a(ops: &[Op], _prog: &[Gate], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    if ops[i].kind != K::CCX || ops[i].c_condition != NO_BIT {
        return None;
    }
    let dst = ops[i].q_target.0;
    let q1 = ops[i].q_control1.0;
    let q2 = ops[i].q_control2.0;
    if dst == q1 || dst == q2 || q1 == q2 {
        return None;
    }
    for &(b02, a2) in &[(q1, q2), (q2, q1)] {
        // Scan backward from i through inner prep targeting b02 or a2
        let mut fwd_end = i;
        let mut m_opt: Option<u64> = None;
        let mut saw_a2_b02 = false;
        let mut saw_m_a2_before_a2_b02 = false;
        let mut b2_rest: Vec<u64> = Vec::new();
        let mut has_x2 = false;
        while fwd_end > 0 && i - fwd_end < 28 {
            let g = &ops[fwd_end - 1];
            if g.c_condition != NO_BIT || !matches!(g.kind, K::CX | K::X) {
                break;
            }
            if g.q_target.0 == a2 {
                if g.kind == K::CX && m_opt.is_none() {
                    let mw = g.q_control1.0;
                    if mw == a2 || mw == b02 || mw == dst {
                        break;
                    }
                    // Going backward: CX(m, a2) should be seen BEFORE CX(a2, b02), i.e., in forward
                    // order CX(a2, b02) occurs strictly before CX(m, a2)!
                    if saw_a2_b02 {
                        break;
                    }
                    m_opt = Some(mw);
                    fwd_end -= 1;
                } else {
                    break;
                }
            } else if g.q_target.0 == b02 {
                if g.kind == K::X && !has_x2 {
                    has_x2 = true;
                    fwd_end -= 1;
                } else if g.kind == K::CX {
                    let w = g.q_control1.0;
                    if w == b02 || w == dst {
                        break;
                    }
                    if w == a2 {
                        if saw_a2_b02 {
                            break;
                        }
                        saw_a2_b02 = true;
                        if m_opt.is_some() {
                            saw_m_a2_before_a2_b02 = true;
                        }
                        fwd_end -= 1;
                    } else {
                        if b2_rest.contains(&w) {
                            break;
                        }
                        b2_rest.push(w);
                        fwd_end -= 1;
                    }
                } else {
                    break;
                }
            } else {
                break;
            }
            // Test if we reached the boundary right after outer CX(c, m)
            if saw_a2_b02 && saw_m_a2_before_a2_b02 && fwd_end >= 4 {
                let m = m_opt.unwrap();
                if b2_rest.contains(&m) {
                    continue;
                }
                let prev = &ops[fwd_end - 1];
                if prev.kind != K::CX || prev.c_condition != NO_BIT || prev.q_target.0 != m {
                    continue;
                }
                let c = prev.q_control1.0;
                if c == m || c == a2 || c == b02 || c == dst || b2_rest.contains(&c) {
                    continue;
                }
                let plen2 = i - fwd_end;
                let e = i + 1 + plen2 + 1;
                if e + 3 >= ops.len() {
                    continue;
                }
                // Check exact inverse of inner prep, then CX(a2, dst), then CX(c, m); Hmr(m, bt)
                if !is_affine_inverse(&ops[fwd_end..i], &ops[(i + 1)..(i + 1 + plen2)]) {
                    continue;
                }
                let g_dst = &ops[i + 1 + plen2];
                if g_dst.kind != K::CX || g_dst.c_condition != NO_BIT || g_dst.q_control1.0 != a2 || g_dst.q_target.0 != dst {
                    continue;
                }
                let (e0, e1) = (&ops[e], &ops[e + 1]);
                if e0.kind != K::CX || e0.c_condition != NO_BIT || e0.q_control1.0 != c || e0.q_target.0 != m {
                    continue;
                }
                if e1.kind != K::Hmr || e1.c_condition != NO_BIT || e1.q_target.0 != m || e1.c_target == NO_BIT {
                    continue;
                }
                let bt = e1.c_target;
                // Find outer CCX(a, c, m) before fwd_end - 1
                let mut ccx1 = usize::MAX;
                let mut a = u64::MAX;
                let lo1 = (fwd_end - 1).saturating_sub(28);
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
                if ccx1 == usize::MAX || a == c || a == m || a == a2 || a == b02 || a == dst || b2_rest.contains(&a) {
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
                if cz_idx + 1 + plen1 > ops.len() {
                    continue;
                }
                if parse_two_sided(ops, e + 2, cz_idx, a, c, m, true).as_ref() != Some(&p1) {
                    continue;
                }
                let cz = &ops[cz_idx];
                if cz.kind != K::CZ
                    || cz.c_condition != bt
                    || !((cz.q_control1.0 == a && cz.q_target.0 == c) || (cz.q_control1.0 == c && cz.q_target.0 == a))
                {
                    continue;
                }
                if parse_two_sided(ops, cz_idx + 1, cz_idx + 1 + plen1, a, c, m, false).as_ref() != Some(&p1) {
                    continue;
                }
                let end_excl = cz_idx + 1 + plen1;
                if p1.a_wires.contains(&a2) || p1.b_wires.contains(&a2)
                    || p1.a_wires.contains(&dst) || p1.b_wires.contains(&dst)
                    || p1.a_wires.contains(&b02) || p1.b_wires.contains(&b02)
                {
                    continue;
                }
                if !is_bit_dead_after(ops, cz_idx + 1, bt) {
                    continue;
                }
                if !is_clean_zero_at(ops, ccx1, m) {
                    continue;
                }
                let mut b2_sorted = b2_rest.clone();
                b2_sorted.sort_unstable();
                let mut d_wire = u64::MAX;
                for cand in 0..512u64 {
                    if cand != a && cand != c && cand != m && cand != a2 && cand != b02 && cand != dst
                        && !p1.a_wires.contains(&cand) && !p1.b_wires.contains(&cand)
                        && !b2_sorted.contains(&cand)
                    {
                        d_wire = cand;
                        break;
                    }
                }
                if d_wire == u64::MAX {
                    continue;
                }
                let mut rep: Vec<Op> = Vec::with_capacity(96);
                // 1) b02 := B2
                for &w in &b2_sorted { rep.push(mk_cx(w, b02)); }
                if has_x2 { rep.push(mk_x(b02)); }
                // 2) dst ^= a2*B2 ^ (a2^B2)*D
                fused_dirty_product(&mut rep, a2, b02, d_wire, dst);
                // 3) a2 := a2 ^ B2
                rep.push(mk_cx(b02, a2));
                // 4) restore b02
                if has_x2 { rep.push(mk_x(b02)); }
                for &w in &b2_sorted { rep.push(mk_cx(w, b02)); }
                // 5) toggle d ^= m
                emit_two_sided(&mut rep, &p1, a, c, true);
                rep.push(mk_ccx(a, c, d_wire));
                emit_two_sided(&mut rep, &p1, a, c, false);
                rep.push(mk_cx(c, d_wire));
                // 6) dst ^= (a2^B2)*(D^m) => dst ^= MAJ(a2, B2, m)
                rep.push(mk_ccx(a2, d_wire, dst));
                // 7) un-toggle d ^= m
                rep.push(mk_cx(c, d_wire));
                emit_two_sided(&mut rep, &p1, a, c, true);
                rep.push(mk_ccx(a, c, d_wire));
                emit_two_sided(&mut rep, &p1, a, c, false);
                // 8) restore a2
                rep.push(mk_cx(b02, a2));
                for &w in &b2_sorted { rep.push(mk_cx(w, a2)); }
                if has_x2 { rep.push(mk_x(a2)); }
                return Some((s, end_excl, rep));
            }
        }
    }
    None
}

enum InnerEv {
    Plain(Op),
    MajTog { a2: u64, b2: Vec<u64>, x2: bool, tgt: u64 },
    LinCx { tgt: u64 },
}

fn try_parse_maj_tog(
    ops: &[Op],
    p: usize,
    end: usize,
    m: u64,
) -> Option<(usize, Vec<Op>, u64, Vec<u64>, bool, u64, Vec<Op>)> {
    // Variant A (fwd): CX(m, a2); P_{B2}(m); CCX(a2, m, tgt); P_{B2}(m); CX(m, a2); [P_{A2}(a2)]; CX(m, tgt)
    // Variant B (rev): CX(m, tgt); [P_{A2}(a2)]; CX(m, a2); P_{B2}(m); CCX(a2, m, tgt); P_{B2}(m); CX(m, a2)
    for is_rev in [false, true] {
        let mut q = p;
        let mut pre_plain: Vec<Op> = Vec::new();
        let rev_tgt = if is_rev {
            if q >= end { continue; }
            let g = &ops[q];
            if g.kind != K::CX || g.c_condition != NO_BIT || g.q_control1.0 != m { continue; }
            q += 1;
            let rt = g.q_target.0;
            // Allow 0..16 commuting P_{A2}(a2) ops (all targeting one wire a2 != m, rt; not touching m, rt)
            let mut a2_hint: Option<u64> = None;
            let pre_lim = (q + 16).min(end);
            while q < pre_lim {
                let gk = &ops[q];
                if gk.kind == K::CX && gk.c_condition == NO_BIT && gk.q_control1.0 == m {
                    if let Some(ah) = a2_hint {
                        if gk.q_target.0 != ah {
                            q = usize::MAX;
                        }
                    }
                    break;
                }
                if gk.c_condition != NO_BIT || !matches!(gk.kind, K::CX | K::X) || touches_q(gk, m) || touches_q(gk, rt) {
                    q = usize::MAX;
                    break;
                }
                let tq = gk.q_target.0;
                if let Some(ah) = a2_hint {
                    if tq != ah { q = usize::MAX; break; }
                } else {
                    a2_hint = Some(tq);
                }
                pre_plain.push(*gk);
                q += 1;
            }
            if q >= end { continue; }
            Some(rt)
        } else {
            None
        };
        if q >= end { continue; }
        let g0 = &ops[q];
        if g0.kind != K::CX || g0.c_condition != NO_BIT || g0.q_control1.0 != m { continue; }
        let a2 = g0.q_target.0;
        if a2 == m { continue; }
        let mut ccx_idx = usize::MAX;
        for k in (q + 1)..(q + 18).min(end) {
            let gk = &ops[k];
            if gk.kind == K::CCX
                && gk.c_condition == NO_BIT
                && ((gk.q_control1.0 == a2 && gk.q_control2.0 == m)
                    || (gk.q_control1.0 == m && gk.q_control2.0 == a2))
            {
                ccx_idx = k;
                break;
            }
            if !matches!(gk.kind, K::CX | K::X) || gk.c_condition != NO_BIT || gk.q_target.0 != m {
                break;
            }
        }
        if ccx_idx == usize::MAX { continue; }
        let tgt = ops[ccx_idx].q_target.0;
        if tgt == m || tgt == a2 { continue; }
        if let Some(rt) = rev_tgt {
            if rt != tgt { continue; }
        }
        let plen = ccx_idx - (q + 1);
        let (b2, x2) = if plen == 0 {
            (Vec::new(), false)
        } else {
            match parse_xor_prep(ops, q + 1, ccx_idx, m, a2) {
                Some(v) if !v.0.contains(&tgt) => v,
                _ => continue,
            }
        };
        let after_un = ccx_idx + 1 + plen + 1;
        if after_un > end { continue; }
        if plen > 0 && parse_xor_prep(ops, ccx_idx + 1, ccx_idx + 1 + plen, m, a2) != Some((b2.clone(), x2)) {
            continue;
        }
        let un_a2 = &ops[ccx_idx + 1 + plen];
        if un_a2.kind != K::CX || un_a2.c_condition != NO_BIT || un_a2.q_control1.0 != m || un_a2.q_target.0 != a2 {
            continue;
        }
        let mut post_plain: Vec<Op> = Vec::new();
        let need_end = if !is_rev {
            // Allow 0..16 commuting P_{A2}(a2) ops before CX(m, tgt)
            let mut r = after_un;
            let post_lim = (r + 16).min(end);
            while r < post_lim {
                let gk = &ops[r];
                if gk.kind == K::CX && gk.c_condition == NO_BIT && gk.q_control1.0 == m && gk.q_target.0 == tgt {
                    break;
                }
                if gk.c_condition != NO_BIT
                    || !matches!(gk.kind, K::CX | K::X)
                    || gk.q_target.0 != a2
                    || touches_q(gk, m)
                    || touches_q(gk, tgt)
                {
                    r = usize::MAX;
                    break;
                }
                post_plain.push(*gk);
                r += 1;
            }
            if r >= end || ops[r].kind != K::CX || ops[r].c_condition != NO_BIT || ops[r].q_control1.0 != m || ops[r].q_target.0 != tgt {
                continue;
            }
            r + 1
        } else {
            after_un
        };
        return Some((need_end, pre_plain, a2, b2, x2, tgt, post_plain));
    }
    None
}

/// 8) Exact Chained Bona Dirty-Ancilla Toggle (`ΔT = +3/+4, ΔQ = -1, -1 Hmr`, arbitrary nesting depth):
/// Eliminates an outer one-sided or two-sided folded carry ancilla `m = MAJ(a1 ^ A1, B1, c1)`
/// enclosing one or more Bona-style `tgt ^= MAJ(a2, B2, m)` toggles (including two-sided
/// `P_{A2}(a2)` wrappers and optional `CX(m, tgt)` sum writes) using a fresh untouched dirty
/// input wire `d2 in 0..512`.
fn match_bona_around_bona(ops: &[Op], _prog: &[Gate], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let lo = i.saturating_sub(140);
    for ccx1 in (lo..=i).rev() {
        let g = &ops[ccx1];
        if g.kind != K::CCX || g.c_condition != NO_BIT {
            continue;
        }
        let m = g.q_target.0;
        let q1 = g.q_control1.0;
        let q2 = g.q_control2.0;
        if m == q1 || m == q2 || q1 == q2 {
            continue;
        }
        for &(a1, c1) in &[(q1, q2), (q2, q1)] {
            for plen1 in 1..=24usize {
                if ccx1 < plen1 || ccx1 + 1 + plen1 >= ops.len() {
                    break;
                }
                let gm = &ops[ccx1 + 1 + plen1];
                if gm.kind != K::CX || gm.c_condition != NO_BIT || gm.q_control1.0 != c1 || gm.q_target.0 != m {
                    continue;
                }
                let s = ccx1 - plen1;
                let fwd_end = ccx1 + 2 + plen1;
                if fwd_end >= ops.len() || (ccx1 != i && fwd_end > i) {
                    continue;
                }
                let p1 = match parse_two_sided(ops, s, ccx1, a1, c1, m, true) {
                    Some(v) => v,
                    None => continue,
                };
                if parse_two_sided(ops, ccx1 + 1, ccx1 + 1 + plen1, a1, c1, m, false).as_ref() != Some(&p1) {
                    continue;
                }
                let max_e = (fwd_end + 320).min(ops.len().saturating_sub(2 * plen1 + 3));
                let min_e = (i + 1).max(fwd_end + 4);
                if min_e > max_e {
                    continue;
                }
                for e in min_e..=max_e {
                    let (e0, e1) = (&ops[e], &ops[e + 1]);
                    if e0.kind != K::CX || e0.c_condition != NO_BIT || e0.q_control1.0 != c1 || e0.q_target.0 != m {
                        continue;
                    }
                    if e1.kind != K::Hmr || e1.c_condition != NO_BIT || e1.q_target.0 != m || e1.c_target == NO_BIT {
                        continue;
                    }
                    let bt = e1.c_target;
                    let cz_idx = e + 2 + plen1;
                    if cz_idx >= ops.len() {
                        continue;
                    }
                    if parse_two_sided(ops, e + 2, cz_idx, a1, c1, m, true).as_ref() != Some(&p1) {
                        continue;
                    }
                    let (post_cz, p_after) = if cz_idx + 1 + plen1 <= ops.len()
                        && ops[cz_idx].kind == K::CZ
                        && ops[cz_idx].c_condition == bt
                        && ((ops[cz_idx].q_control1.0 == a1 && ops[cz_idx].q_target.0 == c1)
                            || (ops[cz_idx].q_control1.0 == c1 && ops[cz_idx].q_target.0 == a1))
                    {
                        (cz_idx + 1, cz_idx + 1 + plen1)
                    } else if cz_idx + 3 + plen1 <= ops.len()
                        && ops[cz_idx].kind == K::PushCondition
                        && ops[cz_idx].c_condition == bt
                        && ops[cz_idx + 1].kind == K::CZ
                        && ops[cz_idx + 1].c_condition == NO_BIT
                        && ((ops[cz_idx + 1].q_control1.0 == a1 && ops[cz_idx + 1].q_target.0 == c1)
                            || (ops[cz_idx + 1].q_control1.0 == c1 && ops[cz_idx + 1].q_target.0 == a1))
                        && ops[cz_idx + 2].kind == K::PopCondition
                    {
                        (cz_idx + 3, cz_idx + 3 + plen1)
                    } else {
                        continue;
                    };
                    if parse_two_sided(ops, post_cz, p_after, a1, c1, m, false).as_ref() != Some(&p1) {
                        continue;
                    }
                    let mut outer_does_sum = false;
                    let mut end_excl = p_after;
                    if p1.a_wires.is_empty() && !p1.a_x && p_after + plen1 <= ops.len() {
                        let sum_len = p1.b_wires.len() + (p1.b_x as usize) + 1;
                        if p_after + sum_len <= ops.len() {
                            let mut sum_wires: Vec<u64> = Vec::with_capacity(sum_len);
                            let mut sum_x = false;
                            let mut sum_c = false;
                            let mut ok = true;
                            for k in p_after..(p_after + sum_len) {
                                let gk = &ops[k];
                                if gk.c_condition != NO_BIT || gk.q_target.0 != a1 {
                                    ok = false;
                                    break;
                                }
                                if gk.kind == K::CX {
                                    let w = gk.q_control1.0;
                                    if w == c1 && !sum_c {
                                        sum_c = true;
                                    } else if !sum_wires.contains(&w) {
                                        sum_wires.push(w);
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                } else if gk.kind == K::X && !sum_x {
                                    sum_x = true;
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            sum_wires.sort_unstable();
                            if ok && sum_c && sum_x == p1.b_x && sum_wires == p1.b_wires {
                                outer_does_sum = true;
                                end_excl = p_after + sum_len;
                            }
                        }
                    }
                    let mut outer_watch = vec![a1, c1];
                    outer_watch.extend_from_slice(&p1.a_wires);
                    outer_watch.extend_from_slice(&p1.b_wires);
                    outer_watch.sort_unstable();
                    outer_watch.dedup();
                    // Parse inner body [fwd_end .. e) into Plain / MajTog / LinCx events
                    let mut events: Vec<InnerEv> = Vec::new();
                    let mut n_maj = 0usize;
                    let mut p = fwd_end;
                    let mut ok = true;
                    while p < e {
                        if !touches_q(&ops[p], m) {
                            if ops[p].c_condition != NO_BIT
                                || matches!(ops[p].kind, K::PushCondition | K::PopCondition | K::Hmr | K::R | K::Swap)
                            {
                                ok = false;
                                break;
                            }
                            events.push(InnerEv::Plain(ops[p]));
                            p += 1;
                            continue;
                        }
                        if let Some((nxt, pre_p, a2, b2, x2, tgt, post_p)) = try_parse_maj_tog(ops, p, e, m) {
                            if outer_watch.contains(&a2) || outer_watch.contains(&tgt) {
                                ok = false;
                                break;
                            }
                            for po in pre_p {
                                events.push(InnerEv::Plain(po));
                            }
                            events.push(InnerEv::MajTog { a2, b2, x2, tgt });
                            n_maj += 1;
                            for po in post_p {
                                events.push(InnerEv::Plain(po));
                            }
                            p = nxt;
                        } else if ops[p].kind == K::CX && ops[p].c_condition == NO_BIT && ops[p].q_control1.0 == m {
                            let tgt = ops[p].q_target.0;
                            if tgt == m || outer_watch.contains(&tgt) {
                                ok = false;
                                break;
                            }
                            events.push(InnerEv::LinCx { tgt });
                            p += 1;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if !ok || n_maj == 0 {
                        continue;
                    }
                    // Verify EVERY maximal contiguous Plain run in `events` leaves `outer_watch` net-unchanged!
                    let mut plain_buf: Vec<Op> = Vec::new();
                    let mut runs_ok = true;
                    for ev in &events {
                        match ev {
                            InnerEv::Plain(op) => plain_buf.push(*op),
                            _ => {
                                if !plain_buf.is_empty() && !is_net_identity_on(&plain_buf, &outer_watch) {
                                    runs_ok = false;
                                    break;
                                }
                                plain_buf.clear();
                            }
                        }
                    }
                    if runs_ok && !plain_buf.is_empty() && !is_net_identity_on(&plain_buf, &outer_watch) {
                        runs_ok = false;
                    }
                    if !runs_ok {
                        continue;
                    }
                    if !is_bit_dead_after(ops, post_cz, bt) {
                        continue;
                    }
                    if !is_clean_zero_at(ops, ccx1, m) {
                        continue;
                    }
                    // Pick fresh untouched dirty wire d2 in 0..512 disjoint from EVERYTHING in [s..end_excl)
                    let mut touched_all: Vec<u64> = Vec::with_capacity(64);
                    for gk in &ops[s..end_excl] {
                        for qid in [gk.q_control1, gk.q_control2, gk.q_target] {
                            if qid != NO_QUBIT && qid.0 < 512 && !touched_all.contains(&qid.0) {
                                touched_all.push(qid.0);
                            }
                        }
                    }
                    let Some(d2) = (0..512u64).find(|cand| !touched_all.contains(cand)) else {
                        continue;
                    };
                    let emit_outer_tog = |rep: &mut Vec<Op>, dst_w: u64| {
                        emit_two_sided(rep, &p1, a1, c1, true);
                        rep.push(mk_ccx(a1, c1, dst_w));
                        emit_two_sided(rep, &p1, a1, c1, false);
                        rep.push(mk_cx(c1, dst_w));
                    };
                    let emit_first_half = |rep: &mut Vec<Op>, a2: u64, b2: &[u64], x2: bool, d_w: u64, tgt: u64| {
                        if let Some(&b02) = b2.first() {
                            for &w in &b2[1..] { rep.push(mk_cx(w, b02)); }
                            if x2 { rep.push(mk_x(b02)); }
                            fused_dirty_product(rep, a2, b02, d_w, tgt);
                            if x2 { rep.push(mk_x(b02)); }
                            for &w in &b2[1..] { rep.push(mk_cx(w, b02)); }
                        } else {
                            if x2 { rep.push(mk_cx(a2, tgt)); }
                            if x2 { rep.push(mk_x(a2)); }
                            rep.push(mk_ccx(a2, d_w, tgt));
                            if x2 { rep.push(mk_x(a2)); }
                        }
                    };
                    let emit_second_half = |rep: &mut Vec<Op>, a2: u64, b2: &[u64], x2: bool, d_w: u64, tgt: u64| {
                        for &w in b2 { rep.push(mk_cx(w, a2)); }
                        if x2 { rep.push(mk_x(a2)); }
                        rep.push(mk_ccx(a2, d_w, tgt));
                        if x2 { rep.push(mk_x(a2)); }
                        for &w in b2 { rep.push(mk_cx(w, a2)); }
                    };

                    let mut rep: Vec<Op> = Vec::with_capacity((end_excl - s) + 96);
                    let mut d_toggled = false;
                    let mut rem_maj = n_maj;
                    for ev in events {
                        match ev {
                            InnerEv::Plain(op) => rep.push(op),
                            InnerEv::MajTog { a2, b2, x2, tgt } => {
                                rem_maj -= 1;
                                if !d_toggled && rem_maj >= 1 {
                                    emit_first_half(&mut rep, a2, &b2, x2, d2, tgt);
                                    emit_outer_tog(&mut rep, d2);
                                    d_toggled = true;
                                    emit_second_half(&mut rep, a2, &b2, x2, d2, tgt);
                                } else if d_toggled {
                                    emit_second_half(&mut rep, a2, &b2, x2, d2, tgt);
                                    emit_outer_tog(&mut rep, d2);
                                    d_toggled = false;
                                    emit_first_half(&mut rep, a2, &b2, x2, d2, tgt);
                                } else {
                                    emit_first_half(&mut rep, a2, &b2, x2, d2, tgt);
                                    emit_outer_tog(&mut rep, d2);
                                    emit_second_half(&mut rep, a2, &b2, x2, d2, tgt);
                                    emit_outer_tog(&mut rep, d2);
                                }
                            }
                            InnerEv::LinCx { tgt } => {
                                emit_outer_tog(&mut rep, tgt);
                            }
                        }
                    }
                    if d_toggled {
                        continue;
                    }
                    if outer_does_sum {
                        for &w in &p1.b_wires { rep.push(mk_cx(w, a1)); }
                        if p1.b_x { rep.push(mk_x(a1)); }
                        rep.push(mk_cx(c1, a1));
                    }
                    return Some((s, end_excl, rep));
                }
            }
        }
    }
    None
}

/// 9) Exact Barenco Dirty-Toggle for Gidney Incrementer Apex (`ΔQ = -1, -1 Hmr`):
///  - Depth 1 (`ΔT = +2`): `CCX(a,b,m); CCX(m,x,y); CX(m,x); Hmr(m,bt); CZ(a,b if bt)` -> 6-gate Barenco.
///  - Depth 2 (`ΔT = +4`): wraps a Depth-1 Barenco block inside `CCX(a,b,m); ...; CX(m,b2); Hmr(m,bt); CZ(a,b if bt)`.
fn match_gidney_inc_barenco(ops: &[Op], _prog: &[Gate], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    if ops[i].kind != K::CCX || ops[i].c_condition != NO_BIT {
        return None;
    }
    let a = ops[i].q_control1.0;
    let b = ops[i].q_control2.0;
    let m = ops[i].q_target.0;
    if a == b || a == m || b == m {
        return None;
    }
    if !is_clean_zero_at(ops, i, m) {
        return None;
    }
    // Helper: check Hmr(m, bt) + CZ(a, b if bt) (inline or Push/CZ/Pop) starting at `h`
    let match_uncomp = |h: usize| -> Option<(BitId, usize)> {
        if h + 1 >= ops.len() {
            return None;
        }
        let hm = &ops[h];
        if hm.kind != K::Hmr || hm.c_condition != NO_BIT || hm.q_target.0 != m || hm.c_target == NO_BIT {
            return None;
        }
        let bt = hm.c_target;
        let cz = &ops[h + 1];
        if cz.kind == K::CZ
            && cz.c_condition == bt
            && ((cz.q_control1.0 == a && cz.q_target.0 == b) || (cz.q_control1.0 == b && cz.q_target.0 == a))
        {
            Some((bt, h + 2))
        } else if h + 3 < ops.len()
            && ops[h + 1].kind == K::PushCondition
            && ops[h + 1].c_condition == bt
            && ops[h + 2].kind == K::CZ
            && ops[h + 2].c_condition == NO_BIT
            && ((ops[h + 2].q_control1.0 == a && ops[h + 2].q_target.0 == b)
                || (ops[h + 2].q_control1.0 == b && ops[h + 2].q_target.0 == a))
            && ops[h + 3].kind == K::PopCondition
        {
            Some((bt, h + 4))
        } else {
            None
        }
    };

    // Depth 1: i+1=CCX(m,x,y), i+2=CX(m,x), i+3=Hmr(m,bt), CZ(a,b if bt)
    if i + 4 < ops.len() {
        let (g1, g2) = (&ops[i + 1], &ops[i + 2]);
        if g1.kind == K::CCX
            && g1.c_condition == NO_BIT
            && g2.kind == K::CX
            && g2.c_condition == NO_BIT
            && g2.q_control1.0 == m
        {
            let x = g2.q_target.0;
            let y = g1.q_target.0;
            let ccx_ok = (g1.q_control1.0 == m && g1.q_control2.0 == x)
                || (g1.q_control2.0 == m && g1.q_control1.0 == x);
            if ccx_ok && x != m && y != m && x != y && ![a, b].contains(&x) && ![a, b].contains(&y) {
                if let Some((bt, end_excl)) = match_uncomp(i + 3) {
                    if is_bit_dead_after(ops, end_excl, bt) {
                        if let Some(d) = (0..512u64).find(|&c| ![a, b, m, x, y].contains(&c)) {
                            let rep = vec![
                                mk_ccx(d, x, y),
                                mk_ccx(a, b, d),
                                mk_ccx(d, x, y),
                                mk_cx(d, x),
                                mk_ccx(a, b, d),
                                mk_cx(d, x),
                            ];
                            return Some((i, end_excl, rep));
                        }
                    }
                }
            }
        }
    }

    // Depth 2: wraps a Depth-1 Barenco block (ops[i+1..=i+6]) + CX(m, b2) at i+7 + uncomp at i+8
    if i + 9 < ops.len() {
        let (b0, b1, b2g, b3, b4, b5, b6) = (
            &ops[i + 1], &ops[i + 2], &ops[i + 3], &ops[i + 4], &ops[i + 5], &ops[i + 6], &ops[i + 7],
        );
        if b0.kind == K::CCX && b1.kind == K::CCX && b2g.kind == K::CCX
            && b3.kind == K::CX && b4.kind == K::CCX && b5.kind == K::CX && b6.kind == K::CX
            && [b0, b1, b2g, b3, b4, b5, b6].iter().all(|g| g.c_condition == NO_BIT)
            && b6.q_control1.0 == m
        {
            let d1 = b1.q_target.0;
            let b2 = b6.q_target.0;
            let x = b3.q_target.0;
            let y = b0.q_target.0;
            let ok = b3.q_control1.0 == d1
                && b5.q_control1.0 == d1 && b5.q_target.0 == x
                && ((b0.q_control1.0 == d1 && b0.q_control2.0 == x) || (b0.q_control2.0 == d1 && b0.q_control1.0 == x))
                && b2g.q_target.0 == y
                && ((b2g.q_control1.0 == d1 && b2g.q_control2.0 == x) || (b2g.q_control2.0 == d1 && b2g.q_control1.0 == x))
                && ((b1.q_control1.0 == m && b1.q_control2.0 == b2) || (b1.q_control2.0 == m && b1.q_control1.0 == b2))
                && b4.q_target.0 == d1
                && ((b4.q_control1.0 == m && b4.q_control2.0 == b2) || (b4.q_control2.0 == m && b4.q_control1.0 == b2));
            let used = [a, b, m, d1, b2, x, y];
            let all_distinct = (0..used.len()).all(|u| (u + 1..used.len()).all(|v| used[u] != used[v]));
            if ok && all_distinct {
                if let Some((bt, end_excl)) = match_uncomp(i + 8) {
                    if is_bit_dead_after(ops, end_excl, bt) {
                        if let Some(d2) = (0..512u64).find(|&c| !used.contains(&c)) {
                            let rep = vec![
                                mk_ccx(d1, x, y),
                                mk_ccx(d2, b2, d1),
                                mk_ccx(a, b, d2),
                                mk_ccx(d2, b2, d1),
                                mk_ccx(d1, x, y),
                                mk_cx(d1, x),
                                mk_ccx(d2, b2, d1),
                                mk_ccx(a, b, d2),
                                mk_ccx(d2, b2, d1),
                                mk_cx(d1, x),
                                mk_ccx(a, b, b2),
                            ];
                            return Some((i, end_excl, rep));
                        }
                    }
                }
            }
        }
    }
    None
}

/// 10) Exact 0-T Simple `CCX + CZ + Hmr -> CCZ` Collapse (`ΔT = 0, ΔQ = -1, -1 Hmr`):
/// Collapses `[prep]; CCX(a, b, m); [unprep]; [inner not touching m]; CZ(z, m); Hmr(m, bt);
/// [prep]; CZ(a, b if bt); [unprep]` into `[inner]; [prep]; CCZ(a, b, z); [unprep]`.
fn match_simple_ccx_cz_to_ccz(ops: &[Op], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let o = &ops[i];
    if o.kind != K::CCX || o.c_condition != NO_BIT {
        return None;
    }
    let a = o.q_control1.0;
    let b = o.q_control2.0;
    let m = o.q_target.0;
    if a == b || a == m || b == m || !is_clean_zero_at(ops, i, m) {
        return None;
    }
    for prep_len in 0..=16usize {
        if i < prep_len || i + 1 + prep_len + 2 >= ops.len() {
            break;
        }
        let s = i - prep_len;
        let u = i + 1 + prep_len;
        if prep_len > 0 {
            let prep_ok = ops[s..i]
                .iter()
                .chain(ops[(i + 1)..u].iter())
                .all(|g| matches!(g.kind, K::X | K::CX) && g.c_condition == NO_BIT && !touches_q(g, m));
            if !prep_ok || !is_affine_inverse(&ops[s..i], &ops[(i + 1)..u]) {
                continue;
            }
        }
        let max_cz = (u + 24).min(ops.len().saturating_sub(2 + 2 * prep_len));
        for cz_m in u..max_cz {
            let g = &ops[cz_m];
            if g.kind == K::CZ
                && g.c_condition == NO_BIT
                && (g.q_control1.0 == m || g.q_target.0 == m)
            {
                let z = if g.q_control1.0 == m { g.q_target.0 } else { g.q_control1.0 };
                if z == m || z == a || z == b || ops[s..i].iter().any(|pg| touches_q(pg, z)) {
                    break;
                }
                let hm = &ops[cz_m + 1];
                if hm.kind != K::Hmr || hm.c_condition != NO_BIT || hm.q_target.0 != m || hm.c_target == NO_BIT {
                    break;
                }
                let bt = hm.c_target;
                let p2 = cz_m + 2;
                if p2 + prep_len >= ops.len() {
                    break;
                }
                let mut ok_p = true;
                for k in 0..prep_len {
                    if !eq_cx_x(&ops[p2 + k], &ops[s + k]) {
                        ok_p = false;
                        break;
                    }
                }
                if !ok_p {
                    break;
                }
                let cz_idx = p2 + prep_len;
                let (post_cz, end_excl) = if cz_idx + 1 + prep_len <= ops.len()
                    && ops[cz_idx].kind == K::CZ
                    && ops[cz_idx].c_condition == bt
                    && ((ops[cz_idx].q_control1.0 == a && ops[cz_idx].q_target.0 == b)
                        || (ops[cz_idx].q_control1.0 == b && ops[cz_idx].q_target.0 == a))
                {
                    (cz_idx + 1, cz_idx + 1 + prep_len)
                } else if cz_idx + 3 + prep_len <= ops.len()
                    && ops[cz_idx].kind == K::PushCondition
                    && ops[cz_idx].c_condition == bt
                    && ops[cz_idx + 1].kind == K::CZ
                    && ops[cz_idx + 1].c_condition == NO_BIT
                    && ((ops[cz_idx + 1].q_control1.0 == a && ops[cz_idx + 1].q_target.0 == b)
                        || (ops[cz_idx + 1].q_control1.0 == b && ops[cz_idx + 1].q_target.0 == a))
                    && ops[cz_idx + 2].kind == K::PopCondition
                {
                    (cz_idx + 3, cz_idx + 3 + prep_len)
                } else {
                    break;
                };
                let mut ok_u = true;
                for k in 0..prep_len {
                    if !eq_cx_x(&ops[post_cz + k], &ops[i + 1 + k]) {
                        ok_u = false;
                        break;
                    }
                }
                if !ok_u || !is_bit_dead_after(ops, end_excl, bt) {
                    break;
                }
                let mut watch = vec![a, b, z];
                for pg in &ops[s..i] {
                    for qid in [pg.q_control1, pg.q_target] {
                        if qid != NO_QUBIT && !watch.contains(&qid.0) {
                            watch.push(qid.0);
                        }
                    }
                }
                if !is_net_identity_on(&ops[u..cz_m], &watch) {
                    break;
                }
                let mut rep = Vec::with_capacity((cz_m - u) + 2 * prep_len + 1);
                rep.extend_from_slice(&ops[u..cz_m]);
                rep.extend_from_slice(&ops[s..i]);
                rep.push(mk_ccz(a, b, z));
                rep.extend_from_slice(&ops[(i + 1)..u]);
                return Some((s, end_excl, rep));
            }
            if touches_q(g, m)
                || g.c_condition != NO_BIT
                || !matches!(g.kind, K::X | K::CX | K::Z | K::CZ | K::Neg)
            {
                break;
            }
        }
    }
    None
}

/// 11) Exact Dirty-Ancilla Phase-Apex Parent Collapse (`ΔT = +2, ΔQ = -1, -1 Hmr`):
/// Eliminates an outer carry ancilla `m = MAJ(a1^A1, B1, c1)` whose entire inner body is a
/// pure-phase block (e.g. the output of `match_phase_apex`) containing linear `Z(m)`/`CZ(m, u)`
/// gates and one conjugated `CCZ(m, b2, k0)` (with `parse_two_sided` prep on `(b2, m)`),
/// using the exact GF(2) identity:
///   `(m ^ X)(b ^ A ^ m) * K === (D ^ X)(b ^ A ^ D) * K ^ (D ^ m)(1 ^ b ^ A ^ X) * K`.
fn match_phase_apex_parent(ops: &[Op], _prog: &[Gate], i: usize) -> Option<(usize, usize, Vec<Op>)> {
    let o = &ops[i];
    if o.kind != K::CCX || o.c_condition != NO_BIT {
        return None;
    }
    let m = o.q_target.0;
    let q1 = o.q_control1.0;
    let q2 = o.q_control2.0;
    if m == q1 || m == q2 || q1 == q2 || !is_clean_zero_at(ops, i, m) {
        return None;
    }
    for &(a1, c1) in &[(q1, q2), (q2, q1)] {
        for plen1 in 1..=24usize {
            if i < plen1 || i + 1 + plen1 >= ops.len() {
                break;
            }
            let gm = &ops[i + 1 + plen1];
            if gm.kind != K::CX || gm.c_condition != NO_BIT || gm.q_control1.0 != c1 || gm.q_target.0 != m {
                continue;
            }
            let s = i - plen1;
            let p1 = match parse_two_sided(ops, s, i, a1, c1, m, true) {
                Some(v) => v,
                None => continue,
            };
            if parse_two_sided(ops, i + 1, i + 1 + plen1, a1, c1, m, false).as_ref() != Some(&p1) {
                continue;
            }
            let fwd_end = i + 2 + plen1;
            let max_e = (fwd_end + 240).min(ops.len().saturating_sub(2 * plen1 + 3));
            for e in (fwd_end + 3)..=max_e {
                let (e0, e1) = (&ops[e], &ops[e + 1]);
                if e0.kind != K::CX || e0.c_condition != NO_BIT || e0.q_control1.0 != c1 || e0.q_target.0 != m {
                    continue;
                }
                if e1.kind != K::Hmr || e1.c_condition != NO_BIT || e1.q_target.0 != m || e1.c_target == NO_BIT {
                    continue;
                }
                let bt = e1.c_target;
                let cz_idx = e + 2 + plen1;
                if cz_idx >= ops.len() {
                    continue;
                }
                if parse_two_sided(ops, e + 2, cz_idx, a1, c1, m, true).as_ref() != Some(&p1) {
                    continue;
                }
                let (post_cz, end_excl) = if cz_idx + 1 + plen1 <= ops.len()
                    && ops[cz_idx].kind == K::CZ
                    && ops[cz_idx].c_condition == bt
                    && ((ops[cz_idx].q_control1.0 == a1 && ops[cz_idx].q_target.0 == c1)
                        || (ops[cz_idx].q_control1.0 == c1 && ops[cz_idx].q_target.0 == a1))
                {
                    (cz_idx + 1, cz_idx + 1 + plen1)
                } else if cz_idx + 3 + plen1 <= ops.len()
                    && ops[cz_idx].kind == K::PushCondition
                    && ops[cz_idx].c_condition == bt
                    && ops[cz_idx + 1].kind == K::CZ
                    && ops[cz_idx + 1].c_condition == NO_BIT
                    && ((ops[cz_idx + 1].q_control1.0 == a1 && ops[cz_idx + 1].q_target.0 == c1)
                        || (ops[cz_idx + 1].q_control1.0 == c1 && ops[cz_idx + 1].q_target.0 == a1))
                    && ops[cz_idx + 2].kind == K::PopCondition
                {
                    (cz_idx + 3, cz_idx + 3 + plen1)
                } else {
                    continue;
                };
                if parse_two_sided(ops, post_cz, end_excl, a1, c1, m, false).as_ref() != Some(&p1) {
                    continue;
                }
                // Check inner [fwd_end..e) is pure-phase with at most 1 CCZ touching m
                let mut ccz_idx = usize::MAX;
                let mut inner_valid = true;
                for k in fwd_end..e {
                    let g = &ops[k];
                    if g.c_condition != NO_BIT || !matches!(g.kind, K::X | K::CX | K::Z | K::CZ | K::CCZ | K::Neg) {
                        inner_valid = false;
                        break;
                    }
                    if g.kind == K::CCZ {
                        if touches_q(g, m) && ccz_idx == usize::MAX {
                            ccz_idx = k;
                        } else {
                            inner_valid = false;
                            break;
                        }
                    }
                }
                if !inner_valid {
                    continue;
                }
                // Match inner core: either 1 CCZ(m, b2, k0), or 1 conjugated CZ(m, b2), or pure linear Z/CZ on m!
                let mut matched_inner: Option<(u64, Option<u64>, usize, usize, TwoPrep)> = None;
                if ccz_idx != usize::MAX {
                    let gc = &ops[ccz_idx];
                    let qs3 = [gc.q_control1.0, gc.q_control2.0, gc.q_target.0];
                    let mut others = [0u64; 2];
                    let mut no = 0usize;
                    for &q in &qs3 {
                        if q != m {
                            if no < 2 {
                                others[no] = q;
                            }
                            no += 1;
                        }
                    }
                    if no != 2 || others[0] == others[1] {
                        continue;
                    }
                    'inner_search: for &(b2, k0) in &[(others[0], others[1]), (others[1], others[0])] {
                        for plen2 in 1..=20usize {
                            if ccz_idx < fwd_end + plen2 || ccz_idx + 1 + plen2 > e {
                                break;
                            }
                            let p_lo = ccz_idx - plen2;
                            let p_hi = ccz_idx + 1 + plen2;
                            if let Some(p2) = parse_two_sided(ops, p_lo, ccz_idx, b2, m, k0, true) {
                                if parse_two_sided(ops, ccz_idx + 1, p_hi, b2, m, k0, false).as_ref() == Some(&p2) {
                                    matched_inner = Some((b2, Some(k0), p_lo, p_hi, p2));
                                    break 'inner_search;
                                }
                            }
                        }
                    }
                    if matched_inner.is_none() {
                        continue;
                    }
                } else {
                    // Try conjugated CZ(m, b2) inside two-sided prep (from match_phase_apex with xk_wires=[] & k_x=true)
                    'cz_search: for k in (fwd_end..e).rev() {
                        let g = &ops[k];
                        if g.kind == K::CZ && (g.q_control1.0 == m || g.q_target.0 == m) {
                            let b2 = if g.q_control1.0 == m { g.q_target.0 } else { g.q_control1.0 };
                            for plen2 in 1..=20usize {
                                if k < fwd_end + plen2 || k + 1 + plen2 > e {
                                    break;
                                }
                                let p_lo = k - plen2;
                                let p_hi = k + 1 + plen2;
                                if let Some(p2) = parse_two_sided(ops, p_lo, k, b2, m, u64::MAX, true) {
                                    if parse_two_sided(ops, k + 1, p_hi, b2, m, u64::MAX, false).as_ref() == Some(&p2) {
                                        matched_inner = Some((b2, None, p_lo, p_hi, p2));
                                        break 'cz_search;
                                    }
                                }
                            }
                        }
                    }
                }
                let mut outer_watch = vec![a1, c1];
                outer_watch.extend_from_slice(&p1.a_wires);
                outer_watch.extend_from_slice(&p1.b_wires);
                outer_watch.sort_unstable();
                outer_watch.dedup();
                if !is_bit_dead_after(ops, end_excl, bt) {
                    continue;
                }
                // Pick untouched dirty wire d in 0..512 disjoint from everything in [s..end_excl)
                let mut touched_all: Vec<u64> = Vec::with_capacity(64);
                for g in &ops[s..end_excl] {
                    for qid in [g.q_control1, g.q_control2, g.q_target] {
                        if qid != NO_QUBIT && qid.0 < 512 && !touched_all.contains(&qid.0) {
                            touched_all.push(qid.0);
                        }
                    }
                }
                let Some(d) = (0..512u64).find(|c| !touched_all.contains(c)) else {
                    continue;
                };

                // Case B2: Pure linear Z(m)/CZ(m, u) inner block (ΔT = +1, 0 CCZ)
                if matched_inner.is_none() {
                    let mut lin_lo = usize::MAX;
                    let mut lin_hi = 0usize;
                    let mut lin_ok = true;
                    for k in fwd_end..e {
                        let g = &ops[k];
                        if touches_q(g, m) {
                            if (g.kind == K::Z && g.q_target.0 == m)
                                || (g.kind == K::CZ && (g.q_control1.0 == m || g.q_target.0 == m))
                            {
                                if lin_lo == usize::MAX { lin_lo = k; }
                                lin_hi = k + 1;
                            } else {
                                lin_ok = false;
                                break;
                            }
                        }
                    }
                    if !lin_ok || lin_lo == usize::MAX || ops[lin_lo..lin_hi].iter().any(|g| !touches_q(g, m)) {
                        continue;
                    }
                    if !is_net_identity_on(&ops[fwd_end..lin_lo], &outer_watch) {
                        continue;
                    }
                    let mut rep: Vec<Op> = Vec::with_capacity((end_excl - s) + 32);
                    rep.extend_from_slice(&ops[fwd_end..lin_lo]);
                    for g in &ops[lin_lo..lin_hi] {
                        let mut r = *g;
                        if r.q_control1.0 == m { r.q_control1 = QubitId(d); }
                        if r.q_target.0 == m { r.q_target = QubitId(d); }
                        rep.push(r);
                    }
                    emit_two_sided(&mut rep, &p1, a1, c1, true);
                    rep.push(mk_ccx(a1, c1, d));
                    emit_two_sided(&mut rep, &p1, a1, c1, false);
                    rep.push(mk_cx(c1, d));
                    for g in &ops[lin_lo..lin_hi] {
                        let mut r = *g;
                        if r.q_control1.0 == m { r.q_control1 = QubitId(d); }
                        if r.q_target.0 == m { r.q_target = QubitId(d); }
                        rep.push(r);
                    }
                    rep.push(mk_cx(c1, d));
                    emit_two_sided(&mut rep, &p1, a1, c1, true);
                    rep.push(mk_ccx(a1, c1, d));
                    emit_two_sided(&mut rep, &p1, a1, c1, false);
                    rep.extend_from_slice(&ops[lin_hi..e]);
                    return Some((s, end_excl, rep));
                }

                let (b2, k0_opt, p_lo, p_hi, p2) = matched_inner.unwrap();
                // No op in [p_hi..e) may touch m
                if ops[p_hi..e].iter().any(|g| touches_q(g, m)) {
                    continue;
                }
                // Find contiguous linear-phase span [lin_lo..lin_hi) inside [fwd_end..p_lo)
                let mut lin_lo = usize::MAX;
                let mut lin_hi = 0usize;
                let mut lin_ok = true;
                let mut lin_targets: Vec<u64> = Vec::new();
                for k in fwd_end..p_lo {
                    let g = &ops[k];
                    if touches_q(g, m) {
                        if g.kind == K::Z && g.q_target.0 == m {
                            // ok
                        } else if g.kind == K::CZ && (g.q_control1.0 == m || g.q_target.0 == m) {
                            let u = if g.q_control1.0 == m { g.q_target.0 } else { g.q_control1.0 };
                            if !lin_targets.contains(&u) {
                                lin_targets.push(u);
                            }
                        } else {
                            lin_ok = false;
                            break;
                        }
                        if lin_lo == usize::MAX {
                            lin_lo = k;
                        }
                        lin_hi = k + 1;
                    }
                }
                if !lin_ok {
                    continue;
                }
                if lin_lo == usize::MAX {
                    lin_lo = p_lo;
                    lin_hi = p_lo;
                } else if ops[lin_lo..lin_hi].iter().any(|g| !touches_q(g, m)) {
                    continue;
                }
                let pk_modifies_outer = !is_net_identity_on(&ops[fwd_end..p_lo], &outer_watch);
                let lin_needs_restore = !lin_targets.is_empty() && !is_net_identity_on(&ops[lin_hi..p_lo], &lin_targets);
                if pk_modifies_outer {
                    // Allow [lin_hi..p_lo) = P_K(k0) to modify outer_watch iff [fwd_end..lin_hi) leaves outer_watch
                    // intact and [lin_hi..p_lo) / [p_hi..e) are exact affine {X,CX} inverses!
                    if !is_net_identity_on(&ops[fwd_end..lin_hi], &outer_watch) {
                        continue;
                    }
                    if !is_affine_inverse(&ops[lin_hi..p_lo], &ops[p_hi..e]) {
                        continue;
                    }
                } else if lin_needs_restore {
                    let mut combined = Vec::with_capacity((p_lo - lin_hi) + (e - p_hi));
                    combined.extend_from_slice(&ops[lin_hi..p_lo]);
                    combined.extend_from_slice(&ops[p_hi..e]);
                    if !is_net_identity_on(&combined, &lin_targets) {
                        continue;
                    }
                    if !is_net_identity_on(&ops[p_hi..e], &outer_watch) {
                        continue;
                    }
                }
                let emit_lin_d = |rep: &mut Vec<Op>| {
                    for g in &ops[lin_lo..lin_hi] {
                        let mut r = *g;
                        if r.q_control1.0 == m { r.q_control1 = QubitId(d); }
                        if r.q_target.0 == m { r.q_target = QubitId(d); }
                        rep.push(r);
                    }
                };
                let mut rep: Vec<Op> = Vec::with_capacity((end_excl - s) + 80);
                // 1) Pre-linear + linear(D) + post-linear
                rep.extend_from_slice(&ops[fwd_end..lin_lo]);
                emit_lin_d(&mut rep);
                rep.extend_from_slice(&ops[lin_hi..p_lo]);
                // 2) Pass 1 with d = D: (D ^ X2)(b2 ^ A2 ^ D) * K
                for &w in &p2.a_wires { rep.push(mk_cx(w, b2)); }
                if p2.a_x { rep.push(mk_x(b2)); }
                rep.push(mk_cx(d, b2));
                for &w in &p2.b_wires { rep.push(mk_cx(w, d)); }
                if p2.b_x { rep.push(mk_x(d)); }
                if let Some(k0) = k0_opt {
                    rep.push(mk_ccz(d, b2, k0));
                } else {
                    rep.push(mk_cz(d, b2));
                }
                if p2.b_x { rep.push(mk_x(d)); }
                for &w in &p2.b_wires { rep.push(mk_cx(w, d)); }
                rep.push(mk_cx(d, b2));
                if p2.a_x { rep.push(mk_x(b2)); }
                for &w in &p2.a_wires { rep.push(mk_cx(w, b2)); }
                // 3) Toggle d := D ^ m (temporarily undo P_K if it modified outer_watch!)
                if pk_modifies_outer {
                    rep.extend_from_slice(&ops[p_hi..e]);
                }
                emit_two_sided(&mut rep, &p1, a1, c1, true);
                rep.push(mk_ccx(a1, c1, d));
                emit_two_sided(&mut rep, &p1, a1, c1, false);
                rep.push(mk_cx(c1, d));
                if pk_modifies_outer {
                    rep.extend_from_slice(&ops[lin_hi..p_lo]);
                }
                // 4) Pass 2 with d = D ^ m: (D ^ m)(1 ^ b2 ^ A2 ^ X2) * K
                for &w in &p2.a_wires { rep.push(mk_cx(w, b2)); }
                if p2.a_x { rep.push(mk_x(b2)); }
                for &w in &p2.b_wires { rep.push(mk_cx(w, b2)); }
                if !p2.b_x { rep.push(mk_x(b2)); }
                if let Some(k0) = k0_opt {
                    rep.push(mk_ccz(d, b2, k0));
                } else {
                    rep.push(mk_cz(d, b2));
                }
                if !p2.b_x { rep.push(mk_x(b2)); }
                for &w in &p2.b_wires { rep.push(mk_cx(w, b2)); }
                if p2.a_x { rep.push(mk_x(b2)); }
                for &w in &p2.a_wires { rep.push(mk_cx(w, b2)); }
                // 5) Second linear pass + [p_hi..e) + un-toggle d := D
                if !lin_needs_restore && !pk_modifies_outer {
                    emit_lin_d(&mut rep);
                    rep.push(mk_cx(c1, d));
                    emit_two_sided(&mut rep, &p1, a1, c1, true);
                    rep.push(mk_ccx(a1, c1, d));
                    emit_two_sided(&mut rep, &p1, a1, c1, false);
                    rep.extend_from_slice(&ops[p_hi..e]);
                } else {
                    rep.extend_from_slice(&ops[p_hi..e]);
                    emit_lin_d(&mut rep);
                    rep.push(mk_cx(c1, d));
                    emit_two_sided(&mut rep, &p1, a1, c1, true);
                    rep.push(mk_ccx(a1, c1, d));
                    emit_two_sided(&mut rep, &p1, a1, c1, false);
                }
                return Some((s, end_excl, rep));
            }
        }
    }
    None
}

/// Exhaustive truth-table + exact-phase verifier for all exact shave matchers (both Hmr outcomes `0` & `1`).
#[cfg(test)]
#[test]
fn verify_shave_matchers_exhaustive() {
    let eval_exact = |ops: &[Op], init_q: u64, hmr_out: u8| -> (u64, u8) {
        let mut q = init_q;
        let mut ph = 0u8;
        let mut bits = 0u64;
        for o in ops {
            let cond_ok = o.c_condition == NO_BIT || ((bits >> o.c_condition.0) & 1) != 0;
            if !cond_ok { continue; }
            match o.kind {
                K::X => q ^= 1u64 << o.q_target.0,
                K::Z => ph ^= ((q >> o.q_target.0) & 1) as u8,
                K::CX => { if ((q >> o.q_control1.0) & 1) != 0 { q ^= 1u64 << o.q_target.0; } }
                K::CZ => { if (((q >> o.q_control1.0) & 1) & ((q >> o.q_target.0) & 1)) != 0 { ph ^= 1; } }
                K::CCX => {
                    if (((q >> o.q_control1.0) & 1) & ((q >> o.q_control2.0) & 1)) != 0 {
                        q ^= 1u64 << o.q_target.0;
                    }
                }
                K::CCZ => {
                    if (((q >> o.q_control1.0) & 1) & ((q >> o.q_control2.0) & 1) & ((q >> o.q_target.0) & 1)) != 0 {
                        ph ^= 1;
                    }
                }
                K::Hmr => {
                    let v = ((q >> o.q_target.0) & 1) as u8;
                    ph ^= v & hmr_out;
                    q &= !(1u64 << o.q_target.0);
                    if hmr_out != 0 { bits |= 1u64 << o.c_target.0; } else { bits &= !(1u64 << o.c_target.0); }
                }
                K::Neg => ph ^= 1,
                _ => panic!("unexpected op {:?} in exact verifier", o.kind),
            }
        }
        (q, ph)
    };
    let mk_hmr = |t: u64, bt: u64| Op { kind: K::Hmr, q_control2: NO_QUBIT, q_control1: NO_QUBIT, q_target: QubitId(t), c_target: BitId(bt), c_condition: NO_BIT, r_target: NO_REG };
    let mk_czc = |a: u64, t: u64, bt: u64| Op { kind: K::CZ, q_control2: NO_QUBIT, q_control1: QubitId(a), q_target: QubitId(t), c_target: NO_BIT, c_condition: BitId(bt), r_target: NO_REG };

    // Remap arbitrary wire IDs to dense 0..k for exhaustive 2^k checking (keeping clean m >= 512)
    let check_matcher = |name: &str, orig: &[Op], rep: &[Op], m_wire: u64, live_qs: &[u64]| {
        assert!(!rep.iter().any(|g| touches_q(g, m_wire)), "{name}: m={m_wire} still touched in rep!");
        let mut all_qs: Vec<u64> = live_qs.to_vec();
        for g in orig.iter().chain(rep.iter()) {
            for qid in [g.q_control1, g.q_control2, g.q_target] {
                if qid != NO_QUBIT && !all_qs.contains(&qid.0) { all_qs.push(qid.0); }
            }
        }
        assert!(all_qs.len() <= 16, "{name}: too many wires ({})", all_qs.len());
        let remap = |s: &[Op]| -> Vec<Op> {
            s.iter().map(|g| {
                let mut r = *g;
                let tr = |q: QubitId| if q == NO_QUBIT { NO_QUBIT } else { QubitId(all_qs.iter().position(|&x| x == q.0).unwrap() as u64) };
                r.q_control1 = tr(r.q_control1); r.q_control2 = tr(r.q_control2); r.q_target = tr(r.q_target);
                if r.c_target != NO_BIT { r.c_target = BitId(0); }
                if r.c_condition != NO_BIT { r.c_condition = BitId(0); }
                r
            }).collect()
        };
        let o_d = remap(orig);
        let r_d = remap(rep);
        let m_idx = all_qs.iter().position(|&x| x == m_wire).unwrap();
        let n_in = all_qs.len() - 1;
        for mask in 0..(1u64 << n_in) {
            // place bits skipping m_idx (m starts at 0)
            let mut st = 0u64;
            let mut bi = 0usize;
            for j in 0..all_qs.len() {
                if j == m_idx { continue; }
                if ((mask >> bi) & 1) != 0 { st |= 1u64 << j; }
                bi += 1;
            }
            let (rq, rph) = eval_exact(&r_d, st, 0);
            for hmr_out in [0u8, 1u8] {
                let (oq, oph) = eval_exact(&o_d, st, hmr_out);
                assert_eq!((rq, rph), (oq, oph), "{name}: MISMATCH at st={st:#x} hmr={hmr_out}: rep=({rq:#x},{rph}) vs orig=({oq:#x},{oph})");
            }
        }
        println!("  [EXACT VERIFIED] {name}: all {} states x 2 Hmr outcomes bit+phase identical!", 1u64 << n_in);
    };

    // 1. match_unfolded_phase_apex
    {
        let (c, a, b, x, y, m) = (1, 2, 3, 4, 5, 600);
        let orig = vec![
            mk_cx(c, a), mk_cx(c, b), mk_ccx(a, b, m), mk_cx(c, m),
            mk_cx(m, x), mk_cx(m, y), mk_cz(x, y), mk_cx(m, y), mk_cx(m, x),
            mk_z(m), mk_cx(c, m), mk_hmr(m, 99), mk_czc(a, b, 99),
        ];
        let (s, e, rep) = match_unfolded_phase_apex(&orig, 2).expect("unfolded_phase_apex");
        assert_eq!((s, e), (0, orig.len()));
        check_matcher("match_unfolded_phase_apex", &orig, &rep, m, &[c, a, b, x, y]);
    }
    // 2. match_bona_twosided_pivoted_a (with shared wire w_sh=7 between p1.a_wires & b2_rest and w_sh2=8 between p1.b_wires & b2_rest!)
    {
        let (a, c, w_a, w_b, b02, a2, dst, w_x, m) = (1, 2, 3, 4, 5, 6, 7, 8, 601);
        let orig = vec![
            // outer two-sided prep: CX(w_a, a); CX(c, a); CX(w_b, c); X(c); CCX(a, c, m); unprep; CX(c, m)
            mk_cx(w_a, a), mk_cx(c, a), mk_cx(w_b, c), mk_x(c), mk_ccx(a, c, m),
            mk_x(c), mk_cx(w_b, c), mk_cx(c, a), mk_cx(w_a, a), mk_cx(c, m),
            // inner pivoted-on-a2: CX(a2, b02); CX(w_a, b02); CX(w_b, b02); CX(w_x, b02); CX(m, a2); X(b02); CCX(b02, a2, dst); unprep; CX(a2, dst)
            mk_cx(a2, b02), mk_cx(w_a, b02), mk_cx(w_b, b02), mk_cx(w_x, b02), mk_cx(m, a2), mk_x(b02),
            mk_ccx(b02, a2, dst),
            mk_x(b02), mk_cx(m, a2), mk_cx(a2, b02), mk_cx(w_a, b02), mk_cx(w_b, b02), mk_cx(w_x, b02),
            mk_cx(a2, dst),
            // outer uncompute
            mk_cx(c, m), mk_hmr(m, 99),
            mk_cx(w_a, a), mk_cx(c, a), mk_cx(w_b, c), mk_x(c), mk_czc(a, c, 99),
            mk_x(c), mk_cx(w_b, c), mk_cx(c, a), mk_cx(w_a, a),
        ];
        let prog: Vec<Gate> = orig.iter().map(to_gate).collect();
        let (s, e, rep) = match_bona_twosided_pivoted_a(&orig, &prog, 16).expect("bona_pivoted_a");
        assert_eq!((s, e), (0, orig.len()));
        check_matcher("match_bona_twosided_pivoted_a", &orig, &rep, m, &[0, a, c, w_a, w_b, b02, a2, dst, w_x]);
    }
    // 3. match_bona_around_bona (depth 2, shared B1==B2, prefix modifies B1[0], with inner LinCx AND outer_does_sum!)
    {
        let (c, a1, a2, a3, dst, b0, b1, d1, m) = (1, 2, 3, 4, 5, 6, 7, 0, 602);
        let orig = vec![
            // outer m = MAJ(a1, b0^b1, c)
            mk_cx(c, a1), mk_cx(b0, c), mk_cx(b1, c), mk_ccx(a1, c, m), mk_cx(b0, c), mk_cx(b1, c), mk_cx(c, a1), mk_cx(c, m),
            // prefix (temporarily modifies b0 and restores it, plus CCX into dst)
            mk_cx(b0, dst), mk_cx(b1, dst), mk_cx(b1, b0), mk_cx(d1, a3), mk_cx(d1, b0), mk_ccx(a3, b0, dst),
            mk_cx(d1, b0), mk_cx(d1, a3), mk_cx(d1, dst), mk_cx(b1, b0), mk_cx(b0, a3), mk_cx(b1, a3),
            // TogFwd d1 ^= MAJ(a2, b0^b1, m)
            mk_cx(m, a2), mk_cx(b0, m), mk_cx(b1, m), mk_ccx(a2, m, d1), mk_cx(b0, m), mk_cx(b1, m), mk_cx(m, a2), mk_cx(m, d1),
            // middle
            mk_ccx(a3, d1, dst), mk_cx(d1, a3),
            // TogRev
            mk_cx(m, d1), mk_cx(m, a2), mk_cx(b0, m), mk_cx(b1, m), mk_ccx(a2, m, d1), mk_cx(b0, m), mk_cx(b1, m), mk_cx(m, a2),
            // post_middle + LinCx(a2)
            mk_cx(d1, a3), mk_cx(b0, a2), mk_cx(b1, a2), mk_cx(m, a2),
            // outer uncompute + outer_does_sum
            mk_cx(c, m), mk_hmr(m, 99),
            mk_cx(c, a1), mk_cx(b0, c), mk_cx(b1, c), mk_czc(a1, c, 99), mk_cx(b0, c), mk_cx(b1, c), mk_cx(c, a1),
            mk_cx(b0, a1), mk_cx(b1, a1), mk_cx(c, a1),
        ];
        let prog: Vec<Gate> = orig.iter().map(to_gate).collect();
        let (s, e, rep) = match_bona_around_bona(&orig, &prog, 3).expect("bona_around_bona_at_ccx1");
        assert_eq!((s, e), (0, orig.len()));
        check_matcher("match_bona_around_bona(depth2)", &orig, &rep, m, &[d1, c, a1, a2, a3, dst, b0, b1, 8]);
        // Also verify matching when oi is inside prefix (like 3253123)!
        let (s2, e2, _) = match_bona_around_bona(&orig, &prog, 13).expect("bona_around_bona_at_prefix");
        assert_eq!((s2, e2), (0, orig.len()));
    }
    // 4. match_gidney_inc_barenco (depth 1 AND depth 2!)
    {
        let (a, b, x, y, m) = (1, 2, 3, 4, 603);
        let orig = vec![mk_ccx(a, b, m), mk_ccx(m, x, y), mk_cx(m, x), mk_hmr(m, 99), mk_czc(a, b, 99)];
        let prog: Vec<Gate> = orig.iter().map(to_gate).collect();
        let (s, e, rep1) = match_gidney_inc_barenco(&orig, &prog, 0).expect("inc_barenco_d1");
        assert_eq!((s, e), (0, orig.len()));
        check_matcher("match_gidney_inc_barenco(d1)", &orig, &rep1, m, &[0, a, b, x, y]);
        // Depth 2 wrapping rep1!
        let (ap, bp, mp) = (5, 6, 604);
        let mut orig2 = vec![mk_ccx(ap, bp, mp)];
        for mut g in rep1 {
            if g.q_control1.0 == a { g.q_control1 = QubitId(mp); }
            if g.q_control2.0 == a { g.q_control2 = QubitId(mp); }
            orig2.push(g);
        }
        orig2.push(mk_cx(mp, b));
        orig2.push(mk_hmr(mp, 98));
        orig2.push(mk_czc(ap, bp, 98));
        let prog2: Vec<Gate> = orig2.iter().map(to_gate).collect();
        let (s2, e2, rep2) = match_gidney_inc_barenco(&orig2, &prog2, 0).expect("inc_barenco_d2");
        assert_eq!((s2, e2), (0, orig2.len()));
        check_matcher("match_gidney_inc_barenco(d2)", &orig2, &rep2, mp, &[0, 7, ap, bp, b, x, y]);
    }
    // 5. match_phase_apex (two-sided w_is_b == true, like 2926941!)
    {
        let (c, b, wa, wx, ws, wr, m) = (1, 2, 3, 4, 5, 6, 605);
        let orig = vec![
            mk_cx(c, b), mk_cx(wa, b), mk_cx(wx, c), mk_x(c),
            mk_ccx(b, c, m),
            mk_x(c), mk_cx(wx, c), mk_cx(c, b), mk_cx(wa, b),
            mk_cx(c, m), mk_z(m), mk_cx(m, b),
            mk_cx(ws, b), mk_cx(wr, m), mk_x(b), mk_cz(b, m),
            mk_x(b), mk_cx(wr, m), mk_cx(m, b), mk_cx(ws, b),
            mk_cx(c, m), mk_hmr(m, 97),
            mk_cx(c, b), mk_cx(wa, b), mk_cx(wx, c), mk_x(c),
            mk_czc(b, c, 97),
            mk_x(c), mk_cx(wx, c), mk_cx(c, b), mk_cx(wa, b),
        ];
        let (s, e, rep) = match_phase_apex(&orig, 4).expect("phase_apex_twosided_w_is_b");
        assert_eq!((s, e), (0, orig.len()));
        check_matcher("match_phase_apex(twosided w_is_b)", &orig, &rep, m, &[c, b, wa, wx, ws, wr]);
    }
    // 6. match_simple_ccx_cz_to_ccz (like 7740648!)
    {
        let (a, b, p, z, m) = (1, 2, 3, 4, 606);
        let orig = vec![
            mk_cx(p, a), mk_ccx(a, b, m), mk_cx(p, a),
            mk_x(p), mk_cz(z, p), mk_x(p),
            mk_cz(z, m), mk_hmr(m, 96),
            mk_cx(p, a), mk_czc(a, b, 96), mk_cx(p, a),
        ];
        let (s, e, rep) = match_simple_ccx_cz_to_ccz(&orig, 1).expect("simple_ccx_cz_to_ccz");
        assert_eq!((s, e), (0, orig.len()));
        check_matcher("match_simple_ccx_cz_to_ccz", &orig, &rep, m, &[a, b, p, z]);
    }
    // 7. match_phase_apex_parent (wrapping collapsed match_phase_apex with lin_needs_restore=true AND false!)
    {
        // Case A: lin_needs_restore = true (wraps w_is_b==true collapsed output, like 3515282!)
        let (a1, c1, wa1, wb1, b2, k0, ws, wr, m) = (1, 2, 3, 4, 5, 6, 7, 8, 607);
        let orig = vec![
            // outer two-sided m
            mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(wb1, c1), mk_x(a1),
            mk_ccx(a1, c1, m),
            mk_x(a1), mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(wa1, a1),
            mk_cx(c1, m),
            // inner Part 1 (no m)
            mk_cx(ws, b2), mk_x(b2), mk_cz(wr, b2), mk_x(b2), mk_cx(ws, b2),
            // inner Part 2 (linear Z/CZ on m, including k0!)
            mk_cz(m, b2), mk_cz(m, k0), mk_cz(m, ws), mk_z(m),
            // inner Part 3: P_K(k0) modifies k0 before p_lo, restored in [p_hi..e)!
            mk_cx(ws, k0), mk_x(k0),
            mk_cx(m, b2), mk_cx(wa1, b2), mk_cx(wr, m), mk_x(m),
            mk_ccz(m, b2, k0),
            mk_x(m), mk_cx(wr, m), mk_cx(m, b2), mk_cx(wa1, b2),
            mk_x(k0), mk_cx(ws, k0),
            // outer uncompute
            mk_cx(c1, m), mk_hmr(m, 95),
            mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(wb1, c1), mk_x(a1),
            mk_czc(a1, c1, 95),
            mk_x(a1), mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(wa1, a1),
        ];
        let prog: Vec<Gate> = orig.iter().map(to_gate).collect();
        let (s, e, rep) = match_phase_apex_parent(&orig, &prog, 4).expect("phase_apex_parent_restore");
        assert_eq!((s, e), (0, orig.len()));
        check_matcher("match_phase_apex_parent(lin_restore=true)", &orig, &rep, m, &[0, a1, c1, wa1, wb1, b2, k0, ws, wr]);

        // Case B: lin_needs_restore = false (wraps w_is_b==false collapsed output!)
        let orig_b = vec![
            mk_cx(c1, a1), mk_cx(wb1, c1), mk_ccx(a1, c1, m), mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(c1, m),
            mk_cx(ws, k0), mk_cz(wr, k0), mk_cx(wr, k0),
            mk_cz(m, k0),
            mk_cx(m, b2), mk_cx(wr, m), mk_ccz(m, b2, k0), mk_cx(wr, m), mk_cx(m, b2),
            mk_cx(wr, k0), mk_cx(ws, k0),
            mk_cx(c1, m), mk_hmr(m, 94),
            mk_cx(c1, a1), mk_cx(wb1, c1), mk_czc(a1, c1, 94), mk_cx(wb1, c1), mk_cx(c1, a1),
        ];
        let prog_b: Vec<Gate> = orig_b.iter().map(to_gate).collect();
        let (sb, eb, rep_b) = match_phase_apex_parent(&orig_b, &prog_b, 2).expect("phase_apex_parent_norestore");
        assert_eq!((sb, eb), (0, orig_b.len()));
        check_matcher("match_phase_apex_parent(lin_restore=false)", &orig_b, &rep_b, m, &[0, a1, c1, wb1, b2, k0, ws, wr]);

        // Case C: pk_modifies_outer = true (k0 == wa1 is in outer_watch, like 3516391!)
        let orig_c = vec![
            mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(wb1, c1), mk_x(a1),
            mk_ccx(a1, c1, m),
            mk_x(a1), mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(wa1, a1),
            mk_cx(c1, m),
            mk_cx(ws, b2), mk_x(b2), mk_cz(wr, b2), mk_x(b2), mk_cx(ws, b2),
            mk_cz(m, b2), mk_cz(m, wa1), mk_cz(m, ws), mk_z(m),
            mk_cx(ws, wa1), mk_x(wa1),
            mk_cx(m, b2), mk_cx(wb1, b2), mk_cx(wr, m), mk_x(m),
            mk_ccz(m, b2, wa1),
            mk_x(m), mk_cx(wr, m), mk_cx(m, b2), mk_cx(wb1, b2),
            mk_x(wa1), mk_cx(ws, wa1),
            mk_cx(c1, m), mk_hmr(m, 93),
            mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(wb1, c1), mk_x(a1),
            mk_czc(a1, c1, 93),
            mk_x(a1), mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(wa1, a1),
        ];
        let prog_c: Vec<Gate> = orig_c.iter().map(to_gate).collect();
        let (sc, ec, rep_c) = match_phase_apex_parent(&orig_c, &prog_c, 4).expect("phase_apex_parent_pk_outer");
        assert_eq!((sc, ec), (0, orig_c.len()));
        check_matcher("match_phase_apex_parent(pk_modifies_outer)", &orig_c, &rep_c, m, &[0, a1, c1, wa1, wb1, b2, ws, wr]);

        // Case D: CZ-only (xk_wires empty, k_x=true) + Case E: pure-linear (0 CCZ, 0 CZ in p2)
        let orig_d = vec![
            mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(wb1, c1), mk_ccx(a1, c1, m),
            mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(c1, m),
            mk_cz(m, b2), mk_z(m),
            mk_cx(m, b2), mk_cx(wr, m), mk_cz(m, b2), mk_cx(wr, m), mk_cx(m, b2),
            mk_cx(c1, m), mk_hmr(m, 92),
            mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(wb1, c1), mk_czc(a1, c1, 92),
            mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(wa1, a1),
        ];
        let prog_d: Vec<Gate> = orig_d.iter().map(to_gate).collect();
        let (sd, ed, rep_d) = match_phase_apex_parent(&orig_d, &prog_d, 3).expect("phase_apex_parent_cz_only");
        assert_eq!((sd, ed), (0, orig_d.len()));
        check_matcher("match_phase_apex_parent(cz_only)", &orig_d, &rep_d, m, &[0, a1, c1, wa1, wb1, b2, wr]);

        let orig_e = vec![
            mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(wb1, c1), mk_ccx(a1, c1, m),
            mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(c1, m),
            mk_cz(m, b2), mk_cz(m, wr), mk_z(m),
            mk_cx(c1, m), mk_hmr(m, 91),
            mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(wb1, c1), mk_czc(a1, c1, 91),
            mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(wa1, a1),
        ];
        let prog_e: Vec<Gate> = orig_e.iter().map(to_gate).collect();
        let (se, ee, rep_e) = match_phase_apex_parent(&orig_e, &prog_e, 3).expect("phase_apex_parent_linear_only");
        assert_eq!((se, ee), (0, orig_e.len()));
        check_matcher("match_phase_apex_parent(linear_only)", &orig_e, &rep_e, m, &[0, a1, c1, wa1, wb1, b2, wr]);
    }
    // 8. match_gidney_cuccaro carry-only comparator (MAJ + MAJ^-1, like 3912582!)
    {
        let (c, a0, b0, z, m) = (1, 2, 3, 4, 608);
        let orig = vec![
            mk_cx(c, a0), mk_cx(c, b0), mk_ccx(a0, b0, m), mk_cx(c, m),
            mk_cz(m, z),
            mk_cx(c, m), mk_hmr(m, 90), mk_czc(a0, b0, 90), mk_cx(c, b0), mk_cx(c, a0),
        ];
        let prog: Vec<Gate> = orig.iter().map(to_gate).collect();
        let (s, e, rep) = match_gidney_cuccaro(&orig, &prog, 4).expect("gidney_cuccaro_carry_only");
        assert_eq!((s, e), (0, orig.len()));
        check_matcher("match_gidney_cuccaro(carry_only)", &orig, &rep, m, &[c, a0, b0, z]);
    }
    // 9. match_bona_around_bona two-sided outer + two-sided inner (like 3912931!)
    {
        let (a1, c1, wa1, wb1, a2, a3, dst, d1, m) = (1, 2, 3, 4, 5, 6, 7, 0, 609);
        let orig = vec![
            // outer two-sided m = MAJ(a1 ^ wa1 ^ 1, wb1, c1)
            mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(wb1, c1), mk_x(a1), mk_ccx(a1, c1, m),
            mk_x(a1), mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(c1, m),
            // prefix (fused_dirty_product using d1)
            mk_cx(d1, a3), mk_cx(d1, wb1), mk_ccx(a3, wb1, dst), mk_cx(d1, wb1), mk_cx(d1, a3), mk_cx(d1, dst),
            // inner two-sided TogFwd: P_{A2}(a2) ; CX(m,a2) ; P_{B2}(m) ; CCX(a2,m,d1) ; P_{B2}(m) ; CX(m,a2) ; P_{A2}(a2) ; CX(m,d1)
            mk_cx(wa1, a2), mk_x(a2), mk_cx(m, a2), mk_cx(wb1, m), mk_ccx(a2, m, d1),
            mk_cx(wb1, m), mk_cx(m, a2), mk_x(a2), mk_cx(wa1, a2), mk_cx(m, d1),
            // middle
            mk_ccx(a3, d1, dst),
            // inner two-sided TogRev: CX(m,d1) ; P_{A2}(a2) ; CX(m,a2) ; P_{B2}(m) ; CCX(a2,m,d1) ; P_{B2}(m) ; CX(m,a2) ; P_{A2}(a2)
            mk_cx(m, d1), mk_cx(wa1, a2), mk_x(a2), mk_cx(m, a2), mk_cx(wb1, m), mk_ccx(a2, m, d1),
            mk_cx(wb1, m), mk_cx(m, a2), mk_x(a2), mk_cx(wa1, a2),
            // outer uncompute
            mk_cx(c1, m), mk_hmr(m, 89),
            mk_cx(c1, a1), mk_cx(wa1, a1), mk_cx(wb1, c1), mk_x(a1), mk_czc(a1, c1, 89),
            mk_x(a1), mk_cx(wb1, c1), mk_cx(c1, a1), mk_cx(wa1, a1),
        ];
        let prog: Vec<Gate> = orig.iter().map(to_gate).collect();
        let (s, e, rep) = match_bona_around_bona(&orig, &prog, 12).expect("bona_around_bona_twosided");
        assert_eq!((s, e), (0, orig.len()));
        check_matcher("match_bona_around_bona(twosided)", &orig, &rep, m, &[d1, a1, c1, wa1, wb1, a2, a3, dst, 8]);
    }
    // 10. match_folded_gidney_cuccaro two-sided (including b0 shared with a_wires!)
    {
        let (a, c, wa, b0, b1, z, dst, m) = (1, 2, 3, 4, 5, 6, 7, 610);
        let orig = vec![
            mk_cx(c, a), mk_cx(wa, a), mk_cx(b0, a), mk_cx(b0, c), mk_cx(b1, c), mk_x(a), mk_x(c),
            mk_ccx(a, c, m),
            mk_x(c), mk_x(a), mk_cx(b1, c), mk_cx(b0, c), mk_cx(c, a), mk_cx(b0, a), mk_cx(wa, a),
            mk_cx(c, m),
            // inner touches b1, wa, z, dst (does NOT touch a, c, b0; does NOT modify b1, wa)
            mk_ccx(m, b1, dst), mk_cz(m, z), mk_cx(wa, dst),
            mk_cx(c, m), mk_hmr(m, 88),
            mk_cx(c, a), mk_cx(wa, a), mk_cx(b0, a), mk_cx(b0, c), mk_cx(b1, c), mk_x(a), mk_x(c),
            mk_czc(a, c, 88),
            mk_x(c), mk_x(a), mk_cx(b1, c), mk_cx(b0, c), mk_cx(c, a), mk_cx(b0, a), mk_cx(wa, a),
        ];
        let prog: Vec<Gate> = orig.iter().map(to_gate).collect();
        let (s, e, rep) = match_folded_gidney_cuccaro(&orig, &prog, 7).expect("folded_gidney_cuccaro_twosided");
        assert_eq!((s, e), (0, orig.len()));
        check_matcher("match_folded_gidney_cuccaro(twosided b0-in-A)", &orig, &rep, m, &[a, c, wa, b0, b1, z, dst]);
    }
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
    let max_rounds = 18usize;
    while round < max_rounds && retries < 4 {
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
        for &oi in &ovfs {
            let try_bona_twosided_any = |idx: usize| -> Option<(usize, usize, Vec<Op>)> {
                if let Some(r) = match_bona_twosided(&ops, &prog, idx) {
                    return Some(r);
                }
                if ops[idx].kind == K::CCX && ops[idx].c_condition == NO_BIT {
                    let lim = (idx + 48).min(ops.len());
                    for k in (idx + 2)..lim {
                        if ops[k].kind == K::CCX && ops[k].c_condition == NO_BIT {
                            if let Some((s, e, rep)) = match_bona_twosided(&ops, &prog, k) {
                                if s <= idx && idx < e {
                                    return Some((s, e, rep));
                                }
                            }
                        }
                    }
                }
                None
            };
            let try_bona_pivoted_any = |idx: usize| -> Option<(usize, usize, Vec<Op>)> {
                if let Some(r) = match_bona_twosided_pivoted_a(&ops, &prog, idx) {
                    return Some(r);
                }
                if ops[idx].kind == K::CCX && ops[idx].c_condition == NO_BIT {
                    let lim = (idx + 48).min(ops.len());
                    for k in (idx + 2)..lim {
                        if ops[k].kind == K::CCX && ops[k].c_condition == NO_BIT {
                            if let Some((s, e, rep)) = match_bona_twosided_pivoted_a(&ops, &prog, k) {
                                if s <= idx && idx < e {
                                    return Some((s, e, rep));
                                }
                            }
                        }
                    }
                }
                None
            };
            let matched = if let Some((s, e, rep)) = match_phase_apex(&ops, oi) {
                Some((s, e, rep, 0u8))
            } else if let Some((s, e, rep)) = match_unfolded_phase_apex(&ops, oi) {
                Some((s, e, rep, 0u8))
            } else if let Some((s, e, rep)) = match_simple_ccx_cz_to_ccz(&ops, oi) {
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
                } else if let Some((s, e, rep)) = try_bona_twosided_any(oi) {
                    Some((s, e, rep, 6u8))
                } else if let Some((s, e, rep)) = try_bona_pivoted_any(oi) {
                    Some((s, e, rep, 7u8))
                } else if let Some((s, e, rep)) = match_gidney_inc_barenco(&ops, &prog, oi) {
                    Some((s, e, rep, 8u8))
                } else if let Some((s, e, rep)) = match_phase_apex_parent(&ops, &prog, oi) {
                    Some((s, e, rep, 9u8))
                } else if let Some((s, e, rep)) = match_bona_around_bona(&ops, &prog, oi) {
                    Some((s, e, rep, 10u8))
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
            } else if let Some((s, e, rep)) = try_bona_twosided_any(oi) {
                Some((s, e, rep, 6u8))
            } else if let Some((s, e, rep)) = try_bona_pivoted_any(oi) {
                Some((s, e, rep, 7u8))
            } else if let Some((s, e, rep)) = match_gidney_inc_barenco(&ops, &prog, oi) {
                Some((s, e, rep, 8u8))
            } else if let Some((s, e, rep)) = match_phase_apex_parent(&ops, &prog, oi) {
                Some((s, e, rep, 9u8))
            } else if let Some((s, e, rep)) = match_bona_around_bona(&ops, &prog, oi) {
                Some((s, e, rep, 10u8))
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

pub fn dry_run_overflows(
    ops: &[Op],
    all_vf: &[ExtraVfree],
    all_rp: &[ExtraRpad],
    cap: u32,
) -> Vec<usize> {
    let prog: Vec<Gate> = ops.iter().map(to_gate).collect();
    find_overflows(&prog, all_vf, all_rp, cap)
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
