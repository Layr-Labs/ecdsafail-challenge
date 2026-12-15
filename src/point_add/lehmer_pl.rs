//! Macro-Block Payload Carrier for Self-Dual Bounded-Overshoot Lehmer 3-of-4 Euclid Inversion:
//!   F_pl = H_pl^{-1} o SWITCH_pl o H_pl : (x, dy) -> (+-1/x, +-dy/x mod p)
//!
//! Payload register `p_reg[0..259]` layout at every column boundary (holding `(d_{j-1}, L_{j-1})`):
//!   - `d_{j-1}` in `p_reg[0 .. 257 - bl(t_j))` (LSB-first, `0 <= d_{j-1} < r_{j-1}`)
//!   - `|L_{j-1}|` reversed from `p_reg[257]` downwards: bit `k` at `p_reg[257 - k]` (`0 <= k < bl(t_j)`)
//!   - `l_sign = p_reg[258]` (`0` if `L >= 0`, `1` if `L < 0`; canonical `|L| == 0 => l_sign == 0`)
//! Since `r_{j-1} * t_j < p < 2^{256}`, `bl(r_{j-1}) + bl(t_j) <= 257` unconditionally, leaving at
//! least one guaranteed zero gap qubit `p_reg[257 - bl(t_j)]` between `d_{j-1}` and `|L_{j-1}|`!

#![allow(dead_code)]

use super::arith::cswap_regs;
use super::builder::B;
use super::lehmer_inv::{
    add_const_1_pool, add_prod_signed, add_signed_tail, add_uncontrolled_tail, barrel_rot,
    cadd_fast, check_t_next0_fits_inplace, clz_probe_pool, compute_c_from_bd, csub_fast,
    div_exact_inplace, div_rem_fixed, div_rem_inv, div_rem_nr,
    div_rem_nr_inv, div_rem_nr_inv_with_pad, div_rem_nr_inv_zero_q,
    div_rem_nr_inv_zero_q_with_pad, div_rem_nr_inv_zero_q_with_pad_ex, div_rem_nr_with_pad,
    div_rem_nr_zero_hi, fib_u_ge_v_redundant, fib_v_drop,
    ge_probe_pool, map_cp_exact_g, map_cp_fast, map_cp_fast_g, mcx_pool, mul_exact_inplace,
    mul_odd_small_exact, neg_mod2k_pool, nz_probe_pool, should_use_map_cp_exact, step0_predict_q0,
    step0_predict_q0_fused, substep11_predict_only_256_cp, swap_rotate_left, top_prod_acc,
    top_prod_acc_signed, top_prod_acc_signed_zero_out, v2_probe_pool, ColSpec,
};
use super::mask::ge_const;
use crate::circuit::QubitId;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::OnceLock;

/// Exact adaptive minimum-Toffoli binary decision-tree QROM node with don't-care minimization (credit: lane-A-v8c-census fa0f314).
/// Each internal `Split` uses at most 1 `and_c`/`and_u` Toffoli (0 at root; 0 on uncompute),
/// and falls back cleanly to `mcx_pool` with `dirty` if clean `anc` is exhausted.
#[derive(Clone, Debug)]
enum QromNode {
    Leaf(u64),
    Split {
        var: usize,
        xor_parent: u64,
        child0: Option<Box<QromNode>>,
        child1: Option<Box<QromNode>>,
    },
}

fn qrom_merge_dc(xs: &[(u32, u64, u64)]) -> Option<u64> {
    let mut ones = 0u64;
    let mut zeros = 0u64;
    for &(_, val, care) in xs {
        ones |= val & care;
        zeros |= (!val) & care;
    }
    if (ones & zeros) == 0 { Some(ones) } else { None }
}

fn qrom_conflict_bits(xs: &[(u32, u64, u64)]) -> u32 {
    let mut ones = 0u64;
    let mut zeros = 0u64;
    for &(_, val, care) in xs {
        ones |= val & care;
        zeros |= (!val) & care;
    }
    (ones & zeros).count_ones()
}

fn qrom_distinct_score(xs: &[(u32, u64, u64)]) -> usize {
    if qrom_merge_dc(xs).is_some() { return 0; }
    let mut pairs: Vec<(u64, u64)> = xs
        .iter()
        .filter(|&&(_, _, c)| c != 0)
        .map(|&(_, v, c)| (v & c, c))
        .collect();
    pairs.sort_unstable();
    pairs.dedup();
    pairs.len()
}

fn build_qrom_tree_dc(n_in: usize, entries: &[(u32, u64, u64)], is_root: bool) -> QromNode {
    if let Some(v0) = qrom_merge_dc(entries) {
        return QromNode::Leaf(v0);
    }
    let mut best: Option<((usize, u32, usize), usize, Vec<(u32, u64, u64)>, Vec<(u32, u64, u64)>)> = None;
    for v in 0..n_in {
        let mut s0 = Vec::new();
        let mut s1 = Vec::new();
        for &e in entries {
            if ((e.0 >> v) & 1) == 0 { s0.push(e); } else { s1.push(e); }
        }
        if s0.is_empty() || s1.is_empty() { continue; }
        let d0 = qrom_distinct_score(&s0);
        let d1 = qrom_distinct_score(&s1);
        let cb = qrom_conflict_bits(&s0) + qrom_conflict_bits(&s1);
        let bal = s0.len().abs_diff(s1.len());
        let score = (d0 + d1, cb, bal);
        if best.as_ref().is_none_or(|b| score < b.0) {
            best = Some((score, v, s0, s1));
        }
    }
    let (_, var, mut s0, mut s1) = best.expect("build_qrom_tree_dc: conflicting duplicate input state");

    if is_root {
        let c0 = build_qrom_tree_dc(n_in, &s0, false);
        let c1 = build_qrom_tree_dc(n_in, &s1, false);
        return QromNode::Split {
            var,
            xor_parent: 0,
            child0: if matches!(c0, QromNode::Leaf(0)) { None } else { Some(Box::new(c0)) },
            child1: if matches!(c1, QromNode::Leaf(0)) { None } else { Some(Box::new(c1)) },
        };
    }

    let m0 = qrom_merge_dc(&s0);
    let m1 = qrom_merge_dc(&s1);
    let (xor_parent, child0, child1) = match (m0, m1) {
        (Some(v0), Some(v1)) => {
            let diff = v0 ^ v1;
            if diff == 0 { return QromNode::Leaf(v0); }
            (v0, None, Some(Box::new(QromNode::Leaf(diff))))
        }
        (Some(v0), None) => {
            if v0 != 0 { for e in &mut s1 { e.1 ^= v0; } }
            (v0, None, Some(Box::new(build_qrom_tree_dc(n_in, &s1, false))))
        }
        (None, Some(v1)) => {
            if v1 != 0 { for e in &mut s0 { e.1 ^= v1; } }
            (v1, Some(Box::new(build_qrom_tree_dc(n_in, &s0, false))), None)
        }
        (None, None) => (
            0,
            Some(Box::new(build_qrom_tree_dc(n_in, &s0, false))),
            Some(Box::new(build_qrom_tree_dc(n_in, &s1, false))),
        ),
    };
    QromNode::Split { var, xor_parent, child0, child1 }
}

fn qrom_xor_targets(b: &mut B, parent: Option<QubitId>, targets: &[QubitId], mask: u64) {
    if mask == 0 { return; }
    match parent {
        Some(p) => {
            for (j, &t) in targets.iter().enumerate() {
                if ((mask >> j) & 1) == 1 { b.cx(p, t); }
            }
        }
        None => {
            for (j, &t) in targets.iter().enumerate() {
                if ((mask >> j) & 1) == 1 { b.x(t); }
            }
        }
    }
}

fn emit_qrom_dirty(
    b: &mut B,
    node: &QromNode,
    inputs: &[QubitId],
    targets: &[QubitId],
    p: QubitId,
    lits: &mut Vec<(usize, bool)>,
    dirty: &[QubitId],
) {
    let apply_mask = |b: &mut B, mask: u64, lits: &[(usize, bool)]| {
        if mask == 0 { return; }
        let mut ctrls = Vec::with_capacity(1 + lits.len());
        ctrls.push(p);
        for &(idx, pol) in lits {
            if !pol { b.x(inputs[idx]); }
            ctrls.push(inputs[idx]);
        }
        for (j, &t) in targets.iter().enumerate() {
            if ((mask >> j) & 1) == 1 { mcx_pool(b, &ctrls, t, &[], dirty); }
        }
        for &(idx, pol) in lits {
            if !pol { b.x(inputs[idx]); }
        }
    };
    match node {
        QromNode::Leaf(m) => apply_mask(b, *m, lits),
        QromNode::Split { var, xor_parent, child0, child1 } => {
            apply_mask(b, *xor_parent, lits);
            if let Some(c1) = child1 {
                lits.push((*var, true));
                emit_qrom_dirty(b, c1, inputs, targets, p, lits, dirty);
                lits.pop();
            }
            if let Some(c0) = child0 {
                lits.push((*var, false));
                emit_qrom_dirty(b, c0, inputs, targets, p, lits, dirty);
                lits.pop();
            }
        }
    }
}

fn emit_qrom_node(
    b: &mut B,
    node: &QromNode,
    inputs: &[QubitId],
    targets: &[QubitId],
    parent: Option<QubitId>,
    anc: &[QubitId],
    dirty: &[QubitId],
) {
    match node {
        QromNode::Leaf(m) => qrom_xor_targets(b, parent, targets, *m),
        QromNode::Split { var, xor_parent, child0, child1 } => {
            qrom_xor_targets(b, parent, targets, *xor_parent);
            match parent {
                None => {
                    if let Some(c1) = child1 {
                        emit_qrom_node(b, c1, inputs, targets, Some(inputs[*var]), anc, dirty);
                    }
                    if let Some(c0) = child0 {
                        b.x(inputs[*var]);
                        emit_qrom_node(b, c0, inputs, targets, Some(inputs[*var]), anc, dirty);
                        b.x(inputs[*var]);
                    }
                }
                Some(p) => {
                    if child0.is_none() {
                        if let Some(c1) = child1 {
                            if let QromNode::Leaf(m) = **c1 {
                                if m.count_ones() == 1 {
                                    b.ccx(p, inputs[*var], targets[m.trailing_zeros() as usize]);
                                    return;
                                }
                            }
                        }
                    } else if child1.is_none() {
                        if let Some(c0) = child0 {
                            if let QromNode::Leaf(m) = **c0 {
                                if m.count_ones() == 1 {
                                    b.x(inputs[*var]);
                                    b.ccx(p, inputs[*var], targets[m.trailing_zeros() as usize]);
                                    b.x(inputs[*var]);
                                    return;
                                }
                            }
                        }
                    }
                    if anc.is_empty() {
                        let mut lits = Vec::new();
                        if let Some(c1) = child1 {
                            lits.push((*var, true));
                            emit_qrom_dirty(b, c1, inputs, targets, p, &mut lits, dirty);
                            lits.pop();
                        }
                        if let Some(c0) = child0 {
                            lits.push((*var, false));
                            emit_qrom_dirty(b, c0, inputs, targets, p, &mut lits, dirty);
                            lits.pop();
                        }
                        return;
                    }
                    let ch = anc[0];
                    let rest = &anc[1..];
                    match (child0, child1) {
                        (None, Some(c1)) => {
                            b.and_c(p, inputs[*var], ch);
                            emit_qrom_node(b, c1, inputs, targets, Some(ch), rest, dirty);
                            b.and_u(p, inputs[*var], ch);
                        }
                        (Some(c0), None) => {
                            b.x(inputs[*var]);
                            b.and_c(p, inputs[*var], ch);
                            emit_qrom_node(b, c0, inputs, targets, Some(ch), rest, dirty);
                            b.and_u(p, inputs[*var], ch);
                            b.x(inputs[*var]);
                        }
                        (Some(c0), Some(c1)) => {
                            b.and_c(p, inputs[*var], ch);
                            emit_qrom_node(b, c1, inputs, targets, Some(ch), rest, dirty);
                            b.cx(p, ch);
                            emit_qrom_node(b, c0, inputs, targets, Some(ch), rest, dirty);
                            b.cx(p, ch);
                            b.and_u(p, inputs[*var], ch);
                        }
                        (None, None) => {}
                    }
                }
            }
        }
    }
}

fn qrom_node_cost_dirty(node: &QromNode, k_ctrls: usize) -> usize {
    let mcx_c = |k: usize| -> usize {
        if k <= 1 { 0 } else if k == 2 { 1 } else if k == 3 { 4 } else { 4 * (k - 2) }
    };
    match node {
        QromNode::Leaf(m) => (m.count_ones() as usize) * mcx_c(k_ctrls),
        QromNode::Split { xor_parent, child0, child1, .. } => {
            let mut t = (xor_parent.count_ones() as usize) * mcx_c(k_ctrls);
            if let Some(c1) = child1 { t += qrom_node_cost_dirty(c1, k_ctrls + 1); }
            if let Some(c0) = child0 { t += qrom_node_cost_dirty(c0, k_ctrls + 1); }
            t
        }
    }
}

fn qrom_node_cost_t(node: &QromNode, is_root: bool, n_anc: usize) -> usize {
    match node {
        QromNode::Leaf(_) => 0,
        QromNode::Split { child0, child1, .. } => {
            if is_root {
                let t1 = child1.as_ref().map_or(0, |c| qrom_node_cost_t(c, false, n_anc));
                let t0 = child0.as_ref().map_or(0, |c| qrom_node_cost_t(c, false, n_anc));
                return t0 + t1;
            }
            if child0.is_none() {
                if let Some(c1) = child1 {
                    if let QromNode::Leaf(m) = **c1 {
                        if m.count_ones() == 1 { return 1; }
                    }
                }
            } else if child1.is_none() {
                if let Some(c0) = child0 {
                    if let QromNode::Leaf(m) = **c0 {
                        if m.count_ones() == 1 { return 1; }
                    }
                }
            }
            if n_anc == 0 {
                let t1 = child1.as_ref().map_or(0, |c| qrom_node_cost_dirty(c, 2));
                let t0 = child0.as_ref().map_or(0, |c| qrom_node_cost_dirty(c, 2));
                return t0 + t1;
            }
            let t1 = child1.as_ref().map_or(0, |c| qrom_node_cost_t(c, false, n_anc - 1));
            let t0 = child0.as_ref().map_or(0, |c| qrom_node_cost_t(c, false, n_anc - 1));
            1 + t0 + t1
        }
    }
}

#[derive(Clone, Debug)]
struct EuclidStateRow {
    x: u32,
    m: usize,
    qs: Vec<u32>,
    c_a: Vec<u32>,
    c_b: Vec<u32>,
}

fn enumerate_euclid_states(b_step: usize, m_lim: usize) -> Vec<EuclidStateRow> {
    let lim = 1u32 << b_step;
    let mut out = Vec::new();
    out.push(EuclidStateRow {
        x: 0,
        m: 0,
        qs: vec![],
        c_a: vec![0; m_lim],
        c_b: vec![0; m_lim],
    });
    fn dfs(
        b: u32,
        d: u32,
        mp_p: u32,
        qs: &mut Vec<u32>,
        b_step: usize,
        lim: u32,
        m_lim: usize,
        out: &mut Vec<EuclidStateRow>,
    ) {
        let x = b | (d << b_step) | ((mp_p ^ 1) << (2 * b_step));
        let mut a_c = vec![0u32; m_lim];
        let mut b_c = vec![0u32; m_lim];
        for (s, &q) in qs.iter().enumerate() {
            let mut nb = vec![0u32; m_lim];
            for k in 0..m_lim {
                nb[k] = (b_c[k] + q * a_c[k] + if k == s { 1 } else { 0 }) & (lim - 1);
            }
            b_c = a_c;
            a_c = nb;
        }
        out.push(EuclidStateRow { x, m: qs.len(), qs: qs.clone(), c_a: b_c, c_b: a_c });
        let mut q = 1u32;
        while b + q * d < lim {
            qs.push(q);
            dfs(d, b + q * d, mp_p ^ 1, qs, b_step, lim, m_lim, out);
            qs.pop();
            q += 1;
        }
    }
    let mut qs = Vec::new();
    dfs(0, 1, 0, &mut qs, b_step, lim, m_lim, &mut out);
    out
}

struct B4QromTables {
    q0: QromNode,
    q1: QromNode,
    q2: QromNode,
    q3: QromNode,
    ok2: QromNode,
    ok3: QromNode,
    ok4: QromNode,
    ca_all: QromNode,
    cb_all: QromNode,
    cab_all: QromNode,
    ca0: QromNode,
    ca1_ok4: QromNode,
    ca2: QromNode,
    cb0: QromNode,
    cb1: QromNode,
    cb2_31: QromNode,
}

fn b4_qrom_tables() -> &'static B4QromTables {
    static CELL: OnceLock<B4QromTables> = OnceLock::new();
    CELL.get_or_init(|| {
        let rows = enumerate_euclid_states(4, 6);
        let mk_q = |s: usize, w: usize| -> QromNode {
            let mask = (1u64 << w) - 1;
            let ent: Vec<(u32, u64, u64)> = rows
                .iter()
                .map(|r| if s + 1 < r.m { (r.x, r.qs[s] as u64, mask) } else { (r.x, 0, 0) })
                .collect();
            build_qrom_tree_dc(9, &ent, true)
        };
        let mk_ok = |s: usize| -> QromNode {
            let ent: Vec<(u32, u64, u64)> = rows
                .iter()
                .map(|r| (r.x, if s < r.m { 1 } else { 0 }, 1))
                .collect();
            build_qrom_tree_dc(9, &ent, true)
        };
        let ca_ent: Vec<(u32, u64, u64)> = rows
            .iter()
            .map(|r| {
                let mut v = if 4 < r.m { 1u64 } else { 0u64 };
                if 0 < r.m { v |= (r.c_a[0] as u64) << 1; }
                if 1 < r.m { v |= (r.c_a[1] as u64) << 5; }
                if 2 < r.m { v |= (r.c_a[2] as u64) << 8; }
                (r.x, v, 0x3FFu64)
            })
            .collect();
        let cb_ent: Vec<(u32, u64, u64)> = rows
            .iter()
            .map(|r| {
                let mut v = 0u64;
                if 0 < r.m { v |= r.c_b[0] as u64; }
                if 1 < r.m { v |= (r.c_b[1] as u64) << 4; }
                if 2 < r.m { v |= (r.c_b[2] as u64) << 7; }
                if 3 < r.m { v |= (r.c_b[3] as u64) << 10; }
                (r.x, v, 0xFFFu64)
            })
            .collect();
        let cab_ent: Vec<(u32, u64, u64)> = ca_ent
            .iter()
            .zip(cb_ent.iter())
            .map(|(&(x, va, ca), &(_, vb, cb))| (x, va | (vb << 10), ca | (cb << 10)))
            .collect();
        let ca0_ent: Vec<(u32, u64, u64)> = rows
            .iter()
            .map(|r| (r.x, if 0 < r.m { r.c_a[0] as u64 } else { 0 }, 0xF))
            .collect();
        let ca1_ok4_ent: Vec<(u32, u64, u64)> = rows
            .iter()
            .map(|r| {
                let mut v = if 4 < r.m { 1u64 } else { 0u64 };
                if 1 < r.m { v |= (r.c_a[1] as u64) << 1; }
                (r.x, v, 0xFu64)
            })
            .collect();
        let ca2_ent: Vec<(u32, u64, u64)> = rows
            .iter()
            .map(|r| (r.x, if 2 < r.m { r.c_a[2] as u64 } else { 0 }, 0x3))
            .collect();
        let cb0_ent: Vec<(u32, u64, u64)> = rows
            .iter()
            .map(|r| (r.x, if 0 < r.m { r.c_b[0] as u64 } else { 0 }, 0xF))
            .collect();
        let cb1_ent: Vec<(u32, u64, u64)> = rows
            .iter()
            .map(|r| (r.x, if 1 < r.m { r.c_b[1] as u64 } else { 0 }, 0x7))
            .collect();
        let cb2_31_ent: Vec<(u32, u64, u64)> = rows
            .iter()
            .map(|r| {
                let mut v = 0u64;
                if 2 < r.m { v |= r.c_b[2] as u64; }
                if 3 < r.m { v |= (r.c_b[3] as u64) << 3; }
                (r.x, v, 0x1Fu64)
            })
            .collect();
        B4QromTables {
            q0: mk_q(0, 4),
            q1: mk_q(1, 4),
            q2: mk_q(2, 3),
            q3: mk_q(3, 2),
            ok2: mk_ok(2),
            ok3: mk_ok(3),
            ok4: mk_ok(4),
            ca_all: build_qrom_tree_dc(9, &ca_ent, true),
            cb_all: build_qrom_tree_dc(9, &cb_ent, true),
            cab_all: build_qrom_tree_dc(9, &cab_ent, true),
            ca0: build_qrom_tree_dc(9, &ca0_ent, true),
            ca1_ok4: build_qrom_tree_dc(9, &ca1_ok4_ent, true),
            ca2: build_qrom_tree_dc(9, &ca2_ent, true),
            cb0: build_qrom_tree_dc(9, &cb0_ent, true),
            cb1: build_qrom_tree_dc(9, &cb1_ent, true),
            cb2_31: build_qrom_tree_dc(9, &cb2_31_ent, true),
        }
    })
}

#[derive(Clone, Copy, Debug, Default)]
pub struct PlStageProf {
    pub s10_t: u64,
    pub s11_t: u64,
    pub s24_t: u64,
    pub s5_t: u64,
    pub post_t: u64,
    pub p1: u64,
    pub p2: u64,
    pub p3: u64,
    pub p4: u64,
    pub p_end: u64,
}

thread_local! {
    static LAST_PL_STAGE_PROF: std::cell::Cell<PlStageProf> =
        std::cell::Cell::new(PlStageProf::default());
}

pub fn last_pl_stage_prof() -> PlStageProf {
    LAST_PL_STAGE_PROF.with(|c| c.get())
}

/// Target peak qubit cap for adaptive clean `andc`/`anc` pool sizing.
pub const LEHMER_Q_CAP: usize = 720;

static ACTIVE_Q_CAP: AtomicUsize = AtomicUsize::new(0);

pub fn set_lehmer_q_cap(cap: usize) {
    ACTIVE_Q_CAP.store(cap, Ordering::Relaxed);
}

#[inline]
pub fn lehmer_q_cap() -> usize {
    let cur = ACTIVE_Q_CAP.load(Ordering::Relaxed);
    if cur != 0 {
        return cur;
    }
    let val = std::env::var("LEHMER_Q_CAP")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v >= 680)
        .unwrap_or(LEHMER_Q_CAP);
    ACTIVE_Q_CAP.store(val, Ordering::Relaxed);
    val
}

#[inline]
fn extra_pool(b: &B, cap: usize, reserve: usize, max_extra: usize) -> usize {
    cap.saturating_sub(b.live as usize + reserve).min(max_extra)
}

/// Exact Fibonacci upper bound on `bl(e_s)` at Lehmer step `s` inside a `B`-bit macro-block:
/// `t_{j+1+s} >= F_{s+1} * Tprev` and `t_{j+2+s} = q_s * t_{j+1+s} + t_{j+s} < 2^B * Tprev`,
/// with `0 <= dw_s <= u_s => e_s = dw_s // v_s <= u_s // v_s = q_s <= (2^B - 1 - F_s) / F_{s+1}`.
#[inline]
pub fn fib_e_bits(b_step: usize, s: usize) -> usize {
    const FIB: [usize; 28] = [
        0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181,
        6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418,
    ];
    let f_prev = if s == 0 { 0 } else { FIB[s.min(27)] };
    let f_cur = FIB[(s + 1).min(27)];
    let lim = ((1usize << b_step).saturating_sub(1 + f_prev)) / f_cur;
    if lim == 0 { 1 } else { (usize::BITS - lim.leading_zeros()) as usize }
}

/// Exact Fibonacci upper bound on `m_lim` for a `B`-bit macro-block (`F_{m_lim + 1} < 2^B <= F_{m_lim + 2}`).
#[inline]
pub fn m_lim_for_b(b_step: usize) -> usize {
    const FIB: [usize; 28] = [
        0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181,
        6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418,
    ];
    let limit = 1usize << b_step;
    let mut k = 1usize;
    while k + 1 < FIB.len() && FIB[k + 1] < limit {
        k += 1;
    }
    k.saturating_sub(1).max(1)
}

/// Tie-breaker mode for `W0 = s_k * L - t_{k-1} + t_k - tie_bit`:
///   - `ExactFromParity`: `tie_bit = [s_k == +1]` (100% exact on forward `H_pl` and known-`s_y` `H_pl^{-1}`)
///   - `Zero`: `tie_bit = 0` (used on `col >= 2` of unknown-`s_y` `T1`'s `H_pl^{-1}`, boundary rate < 2^{-15})
///   - `ExactFromLowProbe`: probes exact `[k is odd]` from `(t_k, t_{k-1})` (used on `col 0, 1` of `T1`'s `H_pl^{-1}`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TieMode {
    ExactFromParity,
    Zero,
    ExactFromLowProbe,
    Step0LowProbeOnly,
    ExternalParity(QubitId),
    Step0ExternalAndUncompute(QubitId),
}

/// Exact small-width Euclid parity probe (`w <= 31` bits):
/// Given coprime `(a_reg = t_k, b_reg = t_{k-1})` (`a_reg >= 1`, `0 <= b_reg < a_reg`),
/// computes `steps_par_out ^= (k - 1) & 1` (= `[(k - 1) is odd]` = `![k is odd]`).
/// Automatically selects zero-`b_p` `q_hist` mode, hybrid `ok[n_steps] + b_p/d_p` mode, or
/// compact `step_cnt` (`5*w + cnt_w + 2` Q, `ok_cur = [step_cnt == s + 1]`, credit: Lane B `32ba696`) mode
/// so `w <= 30` fits under `Q = 720..764` with zero added peak qubits!
pub fn low_euclid_parity_probe(
    b: &mut B,
    a_reg: &[QubitId], // len w <= 31
    b_reg: &[QubitId], // len <= w
    steps_par_out: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let w = a_reg.len();
    assert!(w >= 1 && w <= 31);
    if b_reg.is_empty() {
        // t_0 = 0, t_1 = 1 -> k = 1 -> (k - 1) & 1 = 0 -> NO-OP!
        return;
    }
    const FIB: [u64; 48] = [
        0, 1, 1, 2, 3, 5, 8, 13,
        21, 34, 55, 89, 144, 233, 377, 610,
        987, 1597, 2584, 4181, 6765, 10946, 17711, 28657,
        46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346269,
        2178309, 3524578, 5702887, 9227465, 14930352, 24157817, 39088169, 63245986,
        102334155, 165580141, 267914296, 433494437, 701408733, 1134903170, 1836311903, 2971215073,
    ];
    let max_val: u64 = (1u64 << w) - 1;
    let mut steps: Vec<(usize, usize)> = Vec::with_capacity(46);
    for s in 0..46 {
        let lim = max_val / FIB[s + 1];
        if lim < 2 { break; }
        let uw = ((u64::BITS - lim.leading_zeros()) as usize).min(w);
        let vlim = max_val / FIB[s + 2];
        let vw = if vlim == 0 { 1 } else { ((u64::BITS - vlim.leading_zeros()) as usize).min(w) };
        steps.push((uw, vw));
    }
    let n_steps = steps.len();
    if n_steps == 0 { return; }

    let cap = lehmer_q_cap();
    let q_end = n_steps - 1;
    let sum_all_q: usize = steps[..q_end].iter().map(|&(uw, _)| uw).sum();
    let free0 = cap.saturating_sub(b.live as usize);
    let need_unpacked_ok_bp = 5 * w + n_steps + 2;

    // Compact `step_cnt` mode (`5*w + cnt_w + 2` Q, saving ~35 Q vs `ok[n_steps]`):
    // Used whenever `w > 20` or `ok[n_steps]` + `b_p/d_p` leaves < 6 pool qubits!
    let use_step_cnt = (sum_all_q + 2 * w + n_steps + 9 > free0)
        && (need_unpacked_ok_bp + 6 > free0 || w > 20);

    if use_step_cnt {
        let cnt_w = ((usize::BITS - n_steps.leading_zeros()) as usize).max(1);
        // Hybrid q_hist tail inside compact step_cnt: store q_hist[s_qh_c..q_end] whenever free0 allows (>= w+8 pool kept)
        // -> eliminates b_p/d_p updates on tail steps AND runs ungated 1.0-T/bit div_rem_nr(None) on both u//v and b_p/d_p!
        let avail_q = free0.saturating_sub(4 * w + cnt_w + 2 + w + 8);
        let mut s_qh_c = q_end;
        for cand in 1..=q_end {
            let qh_sum: usize = steps[cand..q_end].iter().map(|&(uw, _)| uw).sum();
            let q_need = if cand <= 1 { qh_sum } else { qh_sum.max(steps[1].0) };
            if q_need <= avail_q {
                s_qh_c = cand;
                break;
            }
        }
        let q_hist_len: usize = steps[s_qh_c..q_end].iter().map(|&(uw, _)| uw).sum();
        let q_buf_len = if s_qh_c > 1 { q_hist_len.max(steps[1].0) } else { q_hist_len };
        let mut q_off: Vec<usize> = vec![0; q_end];
        {
            let mut cur = 0usize;
            for s in s_qh_c..q_end {
                q_off[s] = cur;
                cur += steps[s].0;
            }
        }
        let u = b.alloc_n(w);
        let v = b.alloc_n(w);
        let b_p = b.alloc_n(w);
        let d_p = b.alloc_n(w);
        let q_buf = b.alloc_n(q_buf_len);
        let step_cnt = b.alloc_n(cnt_w);
        let ok_cur = b.alloc();
        let tmp_q = b.alloc();
        let p_extra = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut base_lp: Vec<QubitId> = Vec::with_capacity(pool.len() + p_extra.len());
        base_lp.extend_from_slice(pool);
        base_lp.extend_from_slice(&p_extra);

        b.begin();
        for i in 0..w { b.cx(a_reg[i], u[i]); }
        for (i, &q) in b_reg.iter().enumerate() { if i < w { b.cx(q, v[i]); } }
        b.x(d_p[0]);

        for s in 0..n_steps {
            let (uw, vw) = steps[s];
            let u_sl = &u[..uw];
            let v_sl = &v[..vw];
            let v_zeros = &v[vw..w];

            if s + 1 == n_steps {
                let mut f_pool: Vec<QubitId> = Vec::with_capacity(base_lp.len() + v_zeros.len() + if s_qh_c == q_end { q_buf.len() } else { 0 });
                f_pool.extend_from_slice(&base_lp);
                f_pool.extend_from_slice(v_zeros);
                if s_qh_c == q_end { f_pool.extend_from_slice(&q_buf); }
                nz_probe_pool(b, v_sl, ok_cur, None, &f_pool, dirty);
                break;
            }

            // Direct-write s == 0 into b_p[..uw], lending all of q_buf into free_pad!
            let (q_sl, q_idle): (&[QubitId], &[QubitId]) = if s >= s_qh_c {
                let st = q_off[s];
                (&q_buf[st..st + uw], &q_buf[st + uw..])
            } else if s == 0 {
                (&b_p[..uw], &q_buf[..])
            } else {
                (&q_buf[..uw], &q_buf[uw..])
            };

            let mut free_pad: Vec<QubitId> = Vec::with_capacity(q_idle.len() + v_zeros.len());
            free_pad.extend_from_slice(q_idle);
            free_pad.extend_from_slice(v_zeros);
            let mut lp_pool: Vec<QubitId> = Vec::with_capacity(base_lp.len() + free_pad.len());
            lp_pool.extend_from_slice(&base_lp);
            lp_pool.extend_from_slice(&free_pad);

            nz_probe_pool(b, v_sl, ok_cur, None, &lp_pool, dirty);
            let use_nr_u = lp_pool.len() >= vw + 1;
            if s >= s_qh_c {
                if use_nr_u {
                    div_rem_nr_with_pad(b, u_sl, v_sl, q_sl, None, c0, h, &base_lp, dirty, &free_pad);
                } else {
                    div_rem_fixed(b, u_sl, v_sl, q_sl, Some(ok_cur), c0, h, &lp_pool, dirty);
                }
            } else if use_nr_u {
                div_rem_nr_with_pad(b, u_sl, v_sl, q_sl, Some(ok_cur), c0, h, &base_lp, dirty, &free_pad);
            } else {
                div_rem_fixed(b, u_sl, v_sl, q_sl, Some(ok_cur), c0, h, &lp_pool, dirty);
            }
            cswap_regs(b, ok_cur, &u[..vw], v_sl);

            if s < s_qh_c {
                // Exact theorem: for all a_reg > b_reg >= 0 and all s >= 1 (after s==1 q_0==1 adjust),
                // d_p >= 1, 0 <= b_p < d_p, and (ok_cur == 0 => q_sl == 0), so div_rem_nr_inv(None) is 1.0-T/bit exact!
                let use_nr_b = lp_pool.len() >= uw + 1;
                if s == 0 {
                    // Direct-write into b_p[..uw] already placed q_0 in b_p!
                } else if s == 1 {
                    let mut d_ctrls = Vec::with_capacity(w);
                    d_ctrls.push(ok_cur);
                    for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                    mcx_pool(b, &d_ctrls, tmp_q, &lp_pool, dirty);
                    for &q in &d_p[1..] { b.x(q); }
                    b.cx(tmp_q, b_p[0]);
                    if use_nr_b {
                        div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, None, c0, h, &base_lp, dirty, &free_pad);
                    } else {
                        div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok_cur), c0, h, &lp_pool, dirty);
                    }
                    add_const_1_pool(b, &b_p, Some(tmp_q), false, &lp_pool, dirty);
                    let mut d_ctrls2 = Vec::with_capacity(w);
                    d_ctrls2.push(ok_cur);
                    for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                    mcx_pool(b, &d_ctrls2, tmp_q, &lp_pool, dirty);
                    for &q in &d_p[1..] { b.x(q); }
                } else if use_nr_b {
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, None, c0, h, &base_lp, dirty, &free_pad);
                } else {
                    div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok_cur), c0, h, &lp_pool, dirty);
                }
                if s + 1 < s_qh_c {
                    cswap_regs(b, ok_cur, &b_p, &d_p);
                }
            }

            // Increment monotone step_cnt += ok_cur and erase ok_cur ^= [step_cnt == s + 1] (0-leak exact!)
            let mut cnt_pool: Vec<QubitId> = Vec::with_capacity(lp_pool.len() + if s > 0 && s < s_qh_c { uw } else { 0 });
            cnt_pool.extend_from_slice(&lp_pool);
            if s > 0 && s < s_qh_c { cnt_pool.extend_from_slice(q_sl); }
            if s == 0 {
                b.cx(ok_cur, step_cnt[0]);
                b.cx(step_cnt[0], ok_cur);
            } else {
                add_const_1_pool(b, &step_cnt, Some(ok_cur), false, &cnt_pool, dirty);
                let target = s + 1;
                for bit in 0..cnt_w {
                    if ((target >> bit) & 1) == 0 { b.x(step_cnt[bit]); }
                }
                mcx_pool(b, &step_cnt, ok_cur, &cnt_pool, dirty);
                for bit in 0..cnt_w {
                    if ((target >> bit) & 1) == 0 { b.x(step_cnt[bit]); }
                }
            }
        }
        let rec = b.end();
        b.play(&rec, false);
        b.cx(step_cnt[0], steps_par_out);
        b.cx(ok_cur, steps_par_out);
        b.play(&rec, true);

        b.free_n(&p_extra);
        b.free(tmp_q);
        b.free(ok_cur);
        b.free_n(&step_cnt);
        b.free_n(&q_buf);
        b.free_n(&d_p);
        b.free_n(&b_p);
        b.free_n(&v);
        b.free_n(&u);
        return;
    }

    let u = b.alloc_n(w);
    let v = b.alloc_n(w);
    let ok = b.alloc_n(n_steps);
    let spar = b.alloc();

    // Final step (n_steps - 1) only probes ok[last] = [v != 0] -> needs ZERO q_sl, ZERO div_rem_nr, ZERO b_p/d_p!
    // Choose earliest s_qh in 0..n_steps-1 where q_hist[s_qh..n_steps-1] fits in free qubits (credit: lane-A-v8c-census 1ab440c).
    let avail_no_bp = cap.saturating_sub(b.live as usize);
    let (s_qh, need_bp) = if sum_all_q + 8 <= avail_no_bp {
        (0usize, false)
    } else {
        let avail_bp = avail_no_bp.saturating_sub(2 * w + 1);
        let mut best_sq = q_end;
        for cand in 1..=q_end {
            let qh_sum: usize = steps[cand..q_end].iter().map(|&(uw, _)| uw).sum();
            let q_need = if cand <= 1 { qh_sum } else { qh_sum.max(steps[1].0) };
            if q_need + 8 <= avail_bp {
                best_sq = cand;
                break;
            }
        }
        (best_sq, true)
    };
    let b_p = if need_bp { b.alloc_n(w) } else { vec![] };
    let d_p = if need_bp { b.alloc_n(w) } else { vec![] };
    let tmp = if need_bp { Some(b.alloc()) } else { None };
    let q_hist_len: usize = steps[s_qh..q_end].iter().map(|&(uw, _)| uw).sum();
    let q_buf_len = if need_bp && s_qh > 1 { q_hist_len.max(steps[1].0) } else { q_hist_len };
    let q_buf = b.alloc_n(q_buf_len);
    let mut q_off: Vec<usize> = vec![0; q_end];
    {
        let mut cur = 0usize;
        for s in s_qh..q_end {
            q_off[s] = cur;
            cur += steps[s].0;
        }
    }
    let p_extra = b.alloc_n(extra_pool(b, cap, 0, 256));
    let mut base_lp: Vec<QubitId> = Vec::with_capacity(pool.len() + p_extra.len());
    base_lp.extend_from_slice(pool);
    base_lp.extend_from_slice(&p_extra);

    b.begin();
    for i in 0..w { b.cx(a_reg[i], u[i]); }
    for (i, &q) in b_reg.iter().enumerate() { if i < w { b.cx(q, v[i]); } }
    if need_bp { b.x(d_p[0]); }

    for s in 0..n_steps {
        let (uw, vw) = steps[s];
        let u_sl = &u[..uw];
        let v_sl = &v[..vw];
        let v_zeros = &v[vw..w];

        if s + 1 == n_steps {
            let mut lp_pool = Vec::with_capacity(base_lp.len() + v_zeros.len());
            lp_pool.extend_from_slice(&base_lp);
            lp_pool.extend_from_slice(v_zeros);
            nz_probe_pool(b, v_sl, ok[s], None, &lp_pool, dirty);
            b.cx(ok[s], spar);
            break;
        }

        let (q_sl, q_idle): (&[QubitId], &[QubitId]) = if s >= s_qh {
            let st = q_off[s];
            (&q_buf[st..st + uw], &q_buf[st + uw..])
        } else if s == 0 {
            (&b_p[..uw], &q_buf[..])
        } else {
            (&q_buf[..uw], &q_buf[uw..])
        };
        let mut free_pad: Vec<QubitId> = Vec::with_capacity(n_steps + q_idle.len() + v_zeros.len());
        free_pad.extend_from_slice(&ok[s + 1..]);
        free_pad.extend_from_slice(q_idle);
        free_pad.extend_from_slice(v_zeros);
        let mut lp_pool = Vec::with_capacity(base_lp.len() + free_pad.len());
        lp_pool.extend_from_slice(&base_lp);
        lp_pool.extend_from_slice(&free_pad);
        let use_nr = lp_pool.len() >= uw + 1;

        nz_probe_pool(b, v_sl, ok[s], None, &lp_pool, dirty);
        if s >= s_qh {
            // Exact: uw <= vw + uw always, so div_rem_nr(None) has dirty_lent==0, pad_dirty==0 on all 2^{uw+vw} states
            // incl. v==0 (ok[s]==0), and b.play(&rec, true) reverses it bit-identically!
            if use_nr {
                div_rem_nr_with_pad(b, u_sl, v_sl, q_sl, None, c0, h, &base_lp, dirty, &free_pad);
            } else {
                div_rem_fixed(b, u_sl, v_sl, q_sl, Some(ok[s]), c0, h, &lp_pool, dirty);
            }
        } else if use_nr {
            div_rem_nr_with_pad(b, u_sl, v_sl, q_sl, Some(ok[s]), c0, h, &base_lp, dirty, &free_pad);
        } else {
            div_rem_fixed(b, u_sl, v_sl, q_sl, Some(ok[s]), c0, h, &lp_pool, dirty);
        }
        cswap_regs(b, ok[s], &u[..vw], v_sl);

        if s < s_qh {
            let tmp_q = tmp.unwrap();
            if s == 0 {
                // Direct-write into b_p[..uw] already placed q_0 in b_p!
            } else if s == 1 {
                let mut d_ctrls = Vec::with_capacity(w);
                d_ctrls.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                mcx_pool(b, &d_ctrls, tmp_q, &lp_pool, dirty);
                for &q in &d_p[1..] { b.x(q); }
                b.cx(tmp_q, b_p[0]);
                if use_nr {
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, &base_lp, dirty, &free_pad);
                } else {
                    div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, &lp_pool, dirty);
                }
                add_const_1_pool(b, &b_p, Some(tmp_q), false, &lp_pool, dirty);
                let mut d_ctrls2 = Vec::with_capacity(w);
                d_ctrls2.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                mcx_pool(b, &d_ctrls2, tmp_q, &lp_pool, dirty);
                for &q in &d_p[1..] { b.x(q); }
            } else {
                if use_nr {
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, &base_lp, dirty, &free_pad);
                } else {
                    div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, &lp_pool, dirty);
                }
            }
            if s + 1 < s_qh {
                cswap_regs(b, ok[s], &b_p, &d_p);
            }
        }
        b.cx(ok[s], spar);
    }
    let rec = b.end();
    b.play(&rec, false);
    b.cx(spar, steps_par_out);
    b.play(&rec, true);

    b.free_n(&p_extra);
    b.free_n(&q_buf);
    if let Some(tq) = tmp { b.free(tq); }
    b.free_n(&d_p);
    b.free_n(&b_p);
    b.free(spar);
    b.free_n(&ok);
    b.free_n(&v);
    b.free_n(&u);
}

/// Controlled swap of two single qubits `a <-> b` controlled on `ctl`.
#[inline]
fn cswap_bit(b: &mut B, ctl: QubitId, a: QubitId, q: QubitId) {
    b.cx(q, a);
    b.ccx(ctl, a, q);
    b.cx(q, a);
}

/// Step 0 payload advance (`k = j`):
///   Entry: `step0_ok` already computed, `y_reg[..tprev] = t_{j-1}`, `q_reg[..b_len] = t_j`,
///          `r_reg = r_j`, `sign_lane = (j - 1) & 1`, `p_reg` holds `(d_{j-1}, L_{j-1})`,
///          `l_pad` (`b_step` clean `|0>` qubits).
///   Exit (when `step0_ok == 1`):
///          `p_reg[0..256-tprev]` holds `d_j < r_j`,
///          `l_work = [p_reg[257..256-tprev], l_pad]` + `p_reg[258]` holds `L_j` (signed-mag),
///          with `e_j` simultaneously computed AND erased via ONE `div_rem_inv`!
///   Exit (when `step0_ok == 0`): exact NO-OP!
pub fn step0_payload_advance(
    b: &mut B,
    r_reg: &[QubitId], // len 256 - tprev, holds r_j
    tm1: &[QubitId],   // len tprev, holds t_{j-1}
    tj: &[QubitId],    // len b_len = max(1, tprev), holds t_j
    p_reg: &[QubitId], // len 259
    l_pad: &[QubitId], // len b_step (clean |0> on entry, holds overflow bits of |L_j| on exit!)
    tprev: usize,
    ti: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId], // len >= 4
    dirty_d: &[QubitId], // disjoint from p_reg[0..256-tprev], r_reg, d_hi, e_j, pool, c0, h
    dirty_l: &[QubitId], // len >= ti + 5, disjoint from l_work, l_sign, tm1, tj, pool, c0, h
) {
    let a_len = 256 - tprev;
    let b_len = tj.len();
    let l_sign = p_reg[258];

    // l_work: [p[257], p[256], ..., p[256-tprev], l_pad[0..b_step]], len = tprev + 2 + b_step = ti + 2
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 2) {
        l_work.push(p_reg[257 - k]);
    }
    l_work.extend_from_slice(l_pad);
    assert_eq!(l_work.len(), ti + 2);

    // 0. Hoist low_euclid_parity_probe BEFORE e_j allocation (saves 23 Q at peak so w=20 fits Q <= 720!)
    let use_low_probe = tie_mode == TieMode::ExactFromLowProbe || tie_mode == TieMode::Step0LowProbeOnly;
    let tie_q = if use_low_probe { Some(b.alloc()) } else { None };
    if let Some(tq) = tie_q {
        // tq = [j is odd] = 1 ^ ((j - 1) & 1)
        b.x(tq);
        low_euclid_parity_probe(b, tj, tm1, tq, c0, h, pool, dirty_l);
    }

    // 1. Divide d_{j-1} by r_j -> d_j (< r_j < 2^{a_len}) and e_j (when step0_ok == 1)!
    //    Exact bound: when step0_ok == 1, 0 <= e_j <= q_j < 2^{ti}, so e_j needs at most e_bits = q0_bits.min(ti) bits!
    //    Also l_pad is unconditionally |0> throughout Step 1 -> lend it into p_div for +b_step clean andc lanes!
    let e_bits = q0_bits.min(ti);
    let e_j = if tprev == 0 {
        let e_j = b.alloc_n(e_bits);
        let p_div_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        let mut p_div = Vec::with_capacity(pool.len() + l_pad.len() + p_div_ex.len());
        p_div.extend_from_slice(pool);
        p_div.extend_from_slice(l_pad);
        p_div.extend_from_slice(&p_div_ex);
        div_rem_nr(b, &p_reg[0..256], r_reg, &e_j, Some(step0_ok), c0, h, &p_div, dirty_d);
        b.free_n(&p_div_ex);
        e_j
    } else {
        // Exact Bezout bound: when step0_ok == 1, t_{j+1} >= 2^{tprev} and q_j < 2^{e_bits} =>
        // t_j >= 2^{tprev - e_bits} + 1 => lzt <= e_bits - 1 => d_{j-1} < r_{j-1} < 2^{a_len + e_bits}!
        let lzt_max = e_bits.saturating_sub(1).min(b_len.saturating_sub(1)).min(30);
        let k_lim = lzt_max.min(257usize.saturating_sub(a_len));
        let d_hi = b.alloc_n(lzt_max + 1);
        let p_therm_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, k_lim));
        let mut p_therm: Vec<QubitId> = Vec::with_capacity(pool.len() + l_pad.len() + p_therm_ex.len());
        p_therm.extend_from_slice(pool);
        p_therm.extend_from_slice(l_pad);
        p_therm.extend_from_slice(&p_therm_ex);

        if p_therm.len() >= k_lim {
            // Direct thermometer prefix-AND: p_k = step0_ok & [lzt >= k] -> 2*k_lim T (10x faster, -7 Q vs clz+ge_const!)
            for k in 1..=k_lim {
                let prev = if k == 1 { step0_ok } else { p_therm[k - 2] };
                let tbit = tj[b_len - k];
                b.x(tbit);
                b.and_c(prev, tbit, p_therm[k - 1]);
                b.x(tbit);
            }
            for k in 0..=k_lim {
                let sw_g = if k == 0 { step0_ok } else { p_therm[k - 1] };
                cswap_bit(b, sw_g, p_reg[a_len + k], d_hi[k]);
            }
            for k in (1..=k_lim).rev() {
                let prev = if k == 1 { step0_ok } else { p_therm[k - 2] };
                let tbit = tj[b_len - k];
                b.x(tbit);
                b.and_u(prev, tbit, p_therm[k - 1]);
                b.x(tbit);
            }
            b.free_n(&p_therm_ex);
        } else {
            b.free_n(&p_therm_ex);
            let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
            let lzt = b.alloc_n(lzt_w);
            let cmp = b.alloc();
            let do_sw = b.alloc();
            let p_clz_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, lzt_max));
            let mut p_clz = Vec::with_capacity(pool.len() + l_pad.len() + p_clz_ex.len());
            p_clz.extend_from_slice(pool);
            p_clz.extend_from_slice(l_pad);
            p_clz.extend_from_slice(&p_clz_ex);

            b.begin();
            clz_probe_pool(b, tj, &lzt, lzt_max, None, cmp, &p_clz, dirty_l);
            let clz_rec = b.end();
            b.play(&clz_rec, false);

            for k in 0..=lzt_max {
                if a_len + k >= 258 { break; }
                ge_const(b, &lzt, k as isize, cmp, &p_clz);
                b.and_c(step0_ok, cmp, do_sw);
                cswap_bit(b, do_sw, p_reg[a_len + k], d_hi[k]);
                b.and_u(step0_ok, cmp, do_sw);
                ge_const(b, &lzt, k as isize, cmp, &p_clz);
            }

            b.play(&clz_rec, true);
            b.free_n(&p_clz_ex);
            b.free(do_sw);
            b.free(cmp);
            b.free_n(&lzt);
        }

        let e_j = b.alloc_n(e_bits);
        let mut d_full: Vec<QubitId> = Vec::with_capacity(a_len + d_hi.len());
        d_full.extend_from_slice(&p_reg[0..a_len]);
        d_full.extend_from_slice(&d_hi);
        let p_div_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        let mut p_div = Vec::with_capacity(pool.len() + l_pad.len() + p_div_ex.len());
        p_div.extend_from_slice(pool);
        p_div.extend_from_slice(l_pad);
        p_div.extend_from_slice(&p_div_ex);
        div_rem_nr_zero_hi(b, &d_full, r_reg, &e_j, Some(step0_ok), c0, h, &p_div, dirty_d);
        b.free_n(&p_div_ex);

        b.free_n(&d_hi);
        e_j
    };

    // 2. Update L_{j-1} -> L_j AND erase e_j -> |0> in ONE div_rem_inv!
    // Reclaim freed d_hi qubits into local pool for 1.0-T/bit d_g-masked div_rem_nr_inv!
    let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
    l_ext.extend_from_slice(&l_work);
    l_ext.push(l_sign);

    let g_tmp = b.alloc();
    let e_nz = b.alloc();
    let p_l_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
    let mut p_l_all: Vec<QubitId> = Vec::with_capacity(pool.len() + p_l_extra.len());
    p_l_all.extend_from_slice(pool);
    p_l_all.extend_from_slice(&p_l_extra);
    let pool_l: &[QubitId] = &p_l_all;

    let emit_w0_prep = |b: &mut B, pl: &[QubitId]| {
        // Ungated w0_prep (exact identity U^dag U = I when step0_ok == 0 since e_nz == 0 & g_tmp == 0!):
        // 2a. Signed-mag -> two's comp, then bitwise XOR with sign_lane (carry +sign_lane fused into +tj -> DELETES 130-bit neg_mod2k_pool! credit: t3j 055bc05)
        neg_mod2k_pool(b, &l_work, Some(l_sign), pl, dirty_l);
        for &q in &l_ext { b.cx(sign_lane, q); }

        // 2c. l_ext += -tm1 + tj + sign_lane - tie_bit (1.0 T/bit uncontrolled adders; -tie_bit & +sign_lane folded into c0 for ZERO extra T!)
        if tprev > 0 {
            match tie_mode {
                TieMode::ExactFromParity => {
                    b.x(c0);
                    b.cx(sign_lane, c0);
                    add_uncontrolled_tail(b, true, &l_ext[..tprev], tm1, &l_ext[tprev..], c0, h, pl, dirty_l);
                    b.cx(sign_lane, c0);
                    b.x(c0);
                }
                TieMode::ExternalParity(kp) | TieMode::Step0ExternalAndUncompute(kp) => {
                    b.x(c0);
                    b.cx(kp, c0);
                    add_uncontrolled_tail(b, true, &l_ext[..tprev], tm1, &l_ext[tprev..], c0, h, pl, dirty_l);
                    b.cx(kp, c0);
                    b.x(c0);
                }
                TieMode::ExactFromLowProbe | TieMode::Step0LowProbeOnly => {
                    let tq = tie_q.unwrap();
                    b.cx(tq, c0);
                    add_uncontrolled_tail(b, true, &l_ext[..tprev], tm1, &l_ext[tprev..], c0, h, pl, dirty_l);
                    b.cx(tq, c0);
                }
                TieMode::Zero => {
                    add_uncontrolled_tail(b, true, &l_ext[..tprev], tm1, &l_ext[tprev..], c0, h, pl, dirty_l);
                }
            }
            b.cx(sign_lane, c0);
            add_uncontrolled_tail(b, false, &l_ext[..b_len], tj, &l_ext[b_len..], c0, h, pl, dirty_l);
            b.cx(sign_lane, c0);
        } else {
            b.cx(sign_lane, c0);
            add_uncontrolled_tail(b, false, &l_ext[..b_len], tj, &l_ext[b_len..], c0, h, pl, dirty_l);
            b.cx(sign_lane, c0);
            match tie_mode {
                TieMode::ExactFromParity => {
                    b.x(sign_lane);
                    add_const_1_pool(b, &l_ext, Some(sign_lane), true, pl, dirty_l);
                    b.x(sign_lane);
                }
                TieMode::ExternalParity(kp) | TieMode::Step0ExternalAndUncompute(kp) => {
                    b.x(kp);
                    add_const_1_pool(b, &l_ext, Some(kp), true, pl, dirty_l);
                    b.x(kp);
                }
                TieMode::Zero => {}
                TieMode::ExactFromLowProbe | TieMode::Step0LowProbeOnly => {
                    let tq = tie_q.unwrap();
                    add_const_1_pool(b, &l_ext, Some(tq), true, pl, dirty_l);
                }
            }
        }
    };

    emit_w0_prep(b, pool_l);

    // Compute e_nz = [e_j != 0] (already 0 whenever step0_ok == 0!)
    nz_probe_pool(b, &e_j, e_nz, None, pool_l, dirty_l);
    // Single 1.0-T/bit non-restoring div_rem_nr_inv_zero_q (e_nz == 0 => e_j == 0!) -> adds e_j * tj AND erases e_j -> |0>!
    div_rem_nr_inv_zero_q(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, pool_l, dirty_l);

    // Uncompute e_nz = step0_ok & !l_ext[msb] & [l_ext[..ti+2] >= tj]!
    // e_j is now |0> -> lend it into ge_probe_pool, then free (e_j, e_nz, g_tmp) BEFORE reversing w0_prep (+25 clean Q)!
    let mut ge_pool = Vec::with_capacity(pool_l.len() + e_j.len());
    ge_pool.extend_from_slice(pool_l);
    ge_pool.extend_from_slice(&e_j);
    b.x(l_ext[ti + 2]);
    b.and_c(step0_ok, l_ext[ti + 2], g_tmp);
    ge_probe_pool(b, &l_ext[..ti + 2], tj, e_nz, Some(g_tmp), c0, &ge_pool, dirty_l);
    b.and_u(step0_ok, l_ext[ti + 2], g_tmp);
    b.x(l_ext[ti + 2]);

    b.free_n(&p_l_extra);
    b.free(e_nz);
    b.free(g_tmp);
    b.free_n(&e_j);

    // Reverse w0_prep with reclaimed (e_j, e_nz, g_tmp) clean pool: restores L_j into canonical signed-magnitude!
    let p_l_extra2 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
    let mut p_l_all2: Vec<QubitId> = Vec::with_capacity(pool.len() + p_l_extra2.len());
    p_l_all2.extend_from_slice(pool);
    p_l_all2.extend_from_slice(&p_l_extra2);
    b.begin();
    emit_w0_prep(b, &p_l_all2);
    let w0_prep_rev = b.end();
    b.play(&w0_prep_rev, true);
    b.free_n(&p_l_extra2);
    if let Some(tq) = tie_q {
        low_euclid_parity_probe(b, tj, tm1, tq, c0, h, pool, dirty_l);
        b.x(tq);
        b.free(tq);
    }
}

/// 100% EXACT Step 0 quotient computation / erasure at `tprev >= 125`:
/// Uses exact `map_cp_fast` (`y_ext: t_{j-1} -> r_{j-1} = (p - t_{j-1} * r_j) / t_j`) + `div_rem_fixed` / `div_rem_inv`.
/// - `!erase` (`gate == None`): computes exact `q0 = floor(r_{j-1} / r_j)` into `q0`, restoring `y_base = t_{j-1}`.
/// - `erase` (`gate == Some(act)`): erases `q0` to `|0>` when `act == 1`; exact identity when `act == 0` (`q0 == 0`).
fn step0_exact_q0(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    tj: &[QubitId],
    q0: &[QubitId],
    gate: Option<QubitId>,
    erase: bool,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let a_len = r_sl.len();
    let tprev = y_base.len();
    let q0_bits = q0.len();
    let y_div_len = a_len + q0_bits;
    assert!(y_div_len > tprev);
    let y_pad_len = y_div_len - tprev;
    let emax_ex = 19usize;

    let y_pad = b.alloc_n(y_pad_len);
    let y_v2 = b.alloc_n(emax_ex);
    let ez = b.alloc_n(5);
    let tmp = b.alloc();
    let one_c = b.alloc();
    let p_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(2));

    let mut y_div = Vec::with_capacity(y_div_len);
    y_div.extend_from_slice(y_base);
    y_div.extend_from_slice(&y_pad);

    let mut y_ext = Vec::with_capacity(y_div_len + emax_ex);
    y_ext.extend_from_slice(&y_div);
    y_ext.extend_from_slice(&y_v2);

    b.begin();
    b.x(one_c);
    map_cp_fast(b, &y_ext, r_sl, tj, &[one_c], one_c, emax_ex, 28, &ez, tmp, c0, h, &p_ex, dirty);
    b.x(one_c);
    let mcp_rec = b.end();

    b.play(&mcp_rec, false);
    if !erase {
        div_rem_nr_with_pad(b, &y_div, r_sl, q0, gate, c0, h, &p_ex, dirty, &y_v2);
        let mut add_pool = p_ex.clone();
        add_pool.extend_from_slice(&y_v2);
        add_prod_signed(b, &y_div, r_sl, q0, false, c0, h, &add_pool, dirty);
    } else {
        // NOTE: `y_v2` is NOT guaranteed |0> on inactive shots; `div_rem_nr_inv_zero_q` uses 1.0-T/bit!
        add_prod_signed(b, &y_div, r_sl, q0, true, c0, h, &p_ex, dirty);
        div_rem_nr_inv_zero_q(b, &y_div, r_sl, q0, gate, c0, h, &p_ex, dirty);
    }
    b.play(&mcp_rec, true);

    b.free_n(&p_ex);
    b.free(one_c);
    b.free(tmp);
    b.free_n(&ez);
    b.free_n(&y_v2);
    b.free_n(&y_pad);
}

/// Complete Step 1.0 of `h_col_pl`: predicts `q0`, computes `step0_ok`, executes Step 0 payload
/// BEFORE mutating `(y_reg, q_reg)`, then advances `(y_reg, q_reg)` to `(t_j, t_{j+1})` and erases `q0`.
/// Note: `y_ovf` returns `|0>` after `cswap_regs` for ALL `B >= 1`; `l_pad` returns `|0>` after
/// `step0_payload_advance` iff `B <= 2` (`|L_j| < 2^{ti} <= 2^{tprev + 2}`).
pub fn step0_predict_and_advance_pl(
    b: &mut B,
    r_reg: &[QubitId],
    y_base: &[QubitId],            // len tprev
    y_ovf_ext: Option<&[QubitId]>, // Some(y_ovf) at tprev == 0 (since t_1 = 1 sits in y_ovf[0]!); None for tprev >= 1!
    q_reg: &[QubitId],             // len ti
    p_reg: &[QubitId],
    tprev: usize,
    ti: usize,
    w: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId],
) -> Vec<QubitId> {
    let b_len = tprev.max(1);
    let b_step = ti - tprev;
    let a_len = 256 - tprev;
    let q0 = b.alloc_n(q0_bits);
    let g0 = 2usize;
    let cap = lehmer_q_cap();
    // Zero-overhead fused Step 0 reuses q_reg[tprev..ti] as y_ovf (0 alloc!) and [u_hi(2), active, prev_neg, tmp] as ovf_cnt(5)!
    // Defer l_pad (b_step - 2 Q) until Step 3 -> +(b_step - 2) clean lanes in p_q0!
    let barrel_res = 2 * (w + g0) + 7;
    let barrel_ok = q0_bits >= 4 && (w + g0 + q0_bits) >= 32 && (b.live as usize + barrel_res + q0_bits.max(6)) <= cap;
    let fused_res = if barrel_ok { barrel_res } else { 2 * (w + g0) + 11 };
    let use_fused = (b.live as usize + fused_res) <= cap;
    let nr_res = if use_fused { 11usize } else { 9usize };
    let y_ovf_step0: &[QubitId] = y_ovf_ext.unwrap_or(&q_reg[tprev..ti]);

    if use_fused {
        // Zero-overhead fused single-pass Step 0: computes BOTH step0_ok and q0 = step0_ok ? q0_pred : 0 in ONE pass!
        let p_q0 = b.alloc_n(extra_pool(b, cap, fused_res, 256));
        step0_predict_q0_fused(
            b, r_reg, y_base, y_ovf_step0, &q_reg[..b_len], ti, w, &q0, step0_ok, c0, h, &p_q0, p_reg,
        );
        b.free_n(&p_q0);
    } else {
        // 1. Predict q0 (tight restoring fallback when slack < 2*(w+2)+11)
        {
            let p_q0 = b.alloc_n(extra_pool(b, lehmer_q_cap(), nr_res + 2 * (w + g0), 256));
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, None, false, c0, h, &p_q0, p_reg);
            b.free_n(&p_q0);
        }

        // 2. Check step0_ok = [t_{j-1} + q0 * t_j < 2^{ti}] in-place (only 5 ancillas, reuses q_reg[tprev..ti] as y_ovf!)
        {
            let p_ck = b.alloc_n(extra_pool(b, lehmer_q_cap(), 5, 256));
            check_t_next0_fits_inplace(b, y_base, y_ovf_step0, &q_reg[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, p_reg);
            b.free_n(&p_ck);
        }
    }

    // 3. Execute Step 0 payload while y_base == t_{j-1} and q_reg[..b_len] == t_j!
    //    For B >= 3, ONLY the low (b_step - 2) overflow bits survive Step 0; top 2 bits return |0> on exit -> allocate/free locally!
    let l_pad_keep = if b_step >= 3 { b.alloc_n(b_step - 2) } else { vec![] };
    {
        let l_pad_local = b.alloc_n(b_step - l_pad_keep.len());
        let mut l_pad_full: Vec<QubitId> = Vec::with_capacity(b_step);
        l_pad_full.extend_from_slice(&l_pad_keep);
        l_pad_full.extend_from_slice(&l_pad_local);
        let l_pad_ref: &[QubitId] = &l_pad_full;
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + b_len + tprev + 6);
        dirty_d.extend_from_slice(y_base);
        dirty_d.extend_from_slice(&q_reg[..b_len]);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        let e_bits = q0_bits.min(ti);
        let d_extra = if dirty_d.len() < e_bits + 4 { b.alloc_n(e_bits + 4 - dirty_d.len()) } else { vec![] };
        dirty_d.extend_from_slice(&d_extra);

        // q_reg[b_len..ti] is unconditionally |0> throughout step0_payload_advance -> lend into p_pl!
        let q_zeros = &q_reg[b_len..ti];
        let lzt_max = e_bits.min(b_len.saturating_sub(1)).min(30);
        let lp_res = match tie_mode {
            TieMode::ExactFromLowProbe => 4 * b_len + 26,
            TieMode::Step0LowProbeOnly => 4 * b_len + 24,
            _ => 0,
        };
        let res_pl = (e_bits + lzt_max + 2).max(lzt_max + 9).max(lp_res + 4);
        let need_min = 4usize.saturating_sub(q_zeros.len());
        let p_pl_alloc = b.alloc_n(extra_pool(b, lehmer_q_cap(), res_pl, 4).max(need_min));
        let mut p_pl: Vec<QubitId> = Vec::with_capacity(q_zeros.len() + p_pl_alloc.len());
        p_pl.extend_from_slice(q_zeros);
        p_pl.extend_from_slice(&p_pl_alloc);
        step0_payload_advance(
            b, r_reg, y_base, &q_reg[..b_len], p_reg, l_pad_ref,
            tprev, ti, q0_bits, step0_ok, sign_lane, tie_mode, c0, h, &p_pl, &dirty_d, dirty_l,
        );
        b.free_n(&p_pl_alloc);
        b.free_n(&d_extra);
        b.free_n(&l_pad_local);
        // Hoist Step0ExternalAndUncompute(kp) AFTER freeing p_pl_alloc/d_extra/l_pad_local (+6..10 free Q for low_euclid_parity_probe!)
        if let TieMode::Step0ExternalAndUncompute(kp) = tie_mode {
            low_euclid_parity_probe(b, &q_reg[..b_len], y_base, kp, c0, h, q_zeros, dirty_l);
        }
    }

    // 4. Advance (y_reg, q_reg) -> (t_j, t_{j+1}) using temporary y_ovf (returns |0> after cswap_regs for tprev >= 1!)
    {
        let y_ovf_local = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_local);
        let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
        y_full.extend_from_slice(y_base);
        y_full.extend_from_slice(y_ovf_ref);
        let p_adv = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
        if use_fused {
            // Exact theorem: 0 <= t_{j-1} < t_j ALWAYS holds for xr in (0, p/2], and q0 == 0 when step0_ok == 0 -> gate = None!
            div_rem_nr_inv_zero_q(b, &y_full, &q_reg[..b_len], &q0, None, c0, h, &p_adv, p_reg);
        } else {
            div_rem_nr_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
        }
        cswap_regs(b, step0_ok, &y_full, q_reg);
        b.free_n(&p_adv);
        b.free_n(&y_ovf_local);
    }

    // 5. Erase q0 on inactive shots (!step0_ok) ONLY if non-fused path was taken!
    if !use_fused {
        let p_q0 = b.alloc_n(extra_pool(b, lehmer_q_cap(), nr_res + 2 * (w + g0), 256));
        b.x(step0_ok);
        step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, Some(step0_ok), true, c0, h, &p_q0, p_reg);
        b.x(step0_ok);
        b.free_n(&p_q0);
    }
    b.free_n(&q0);
    l_pad_keep
}

/// Read-only Sub-step 1.1 prediction for `h_col_pl`:
/// Outputs `(a_col, c_col, m_par_col, a_pl_col, b_pl_col)` using `(D0, U1, dw)` top-slice Lehmer!
/// Frees ALL internal `S1.1` scratch before returning.
pub fn substep11_predict_only_pl(
    b: &mut B,
    r_reg: &[QubitId],
    y_base: &[QubitId],
    y_ovf_ext: Option<&[QubitId]>,
    q_reg: &[QubitId],
    d_base: &[QubitId],
    p_reg: &[QubitId],
    tprev: usize,
    ti: usize,
    b_step: usize,
    w: usize,
    m_lim: usize,
    step0_ok: QubitId,
    a_col: &[QubitId],
    c_col: &[QubitId],
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>) {
    let (a_pl, b_pl, _) = substep11_predict_only_pl_cp(
        b, r_reg, y_base, y_ovf_ext, q_reg, d_base, p_reg,
        tprev, ti, b_step, w, m_lim, step0_ok, a_col, c_col, None, m_par_col, c0, h, pool,
    );
    (a_pl, b_pl)
}

/// Read-only Sub-step 1.1 prediction for `h_col_pl` with optional direct `c_p_col` emission
/// (tracks `(a_p, c_p)` inside `part_fused` to eliminate `compute_c_from_bd` in Step A!).
pub fn substep11_predict_only_pl_cp(
    b: &mut B,
    r_reg: &[QubitId],              // len a_len = 256 - tprev, holds r_j
    y_base: &[QubitId],             // len tprev, holds t_j when step0_ok == 1 (for tprev >= 1)
    y_ovf_ext: Option<&[QubitId]>,  // Some(y_ovf) at tprev == 0; None for tprev >= 1 (freed before Pass 2 -> -b_step Q!)
    q_reg: &[QubitId],              // len ti, holds t_{j+1} when step0_ok == 1
    d_base: &[QubitId],             // len a_len = 256 - tprev, holds d_j when step0_ok == 1
    p_reg: &[QubitId],              // full 259-Q passenger (for building disjoint dirty slice)
    tprev: usize,
    ti: usize,
    b_step: usize,
    w: usize,
    m_lim: usize,
    step0_ok: QubitId,
    a_col: &[QubitId],    // len b_step, |0> -> a_col
    c_col: &[QubitId],    // len b_step, |0> -> c_col
    c_p_col: Option<&[QubitId]>, // optional len b_step, |0> -> c_p_col when emitted
    m_par_col: QubitId,   // |0> -> m_par_col
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>, bool) {
    let a_len = r_reg.len();
    let b_len = tprev.max(1);
    let guard = 2usize;
    let use_signed = w >= 21;
    let bias = (w + guard) / 4 + 1;
    let lzt_max = (if tprev < 64 {
        22usize
    } else if tprev < 92 || lehmer_q_cap() >= 730 {
        19usize
    } else {
        17usize
    })
    .min(b_len.saturating_sub(1));
    let guard_v = if b_len < 40 { 5usize } else { 4usize };
    // Exact Bezout theorem: step0_ok == 1 => r_j > 2^{255 - ti} => clz_{a_len}(r_j) <= b_step (<= 7 -> 3-bit lzr!)
    // Preserve full (w + guard_v + 2) precision in r_top after left-shift by lzr <= lzr_max!
    let lzr_max = b_step.min(a_len.saturating_sub(1));
    let lzr_w = if lzr_max <= 7 { 3usize } else if lzr_max <= 15 { 4usize } else { 5usize };
    let sr = a_len.min(w + guard_v + lzr_max + 2);
    let st = b_len.min(w + guard + lzt_max + 2);
    let r_top = &r_reg[a_len - sr..];
    let d_top = &d_base[a_len - sr..];
    let tj_top = if tprev == 0 { &y_ovf_ext.unwrap()[0..1] } else { &y_base[b_len - st..b_len] };

    // Disjoint dirty slice for do_uv_pl (all p_reg outside d_top: >= 200 wires!)
    let mut dirty_pl: Vec<QubitId> = Vec::with_capacity(p_reg.len() - sr);
    dirty_pl.extend_from_slice(&p_reg[0..a_len - sr]);
    dirty_pl.extend_from_slice(&p_reg[a_len..]);
    let p_reg: &[QubitId] = &dirty_pl;

    let q_cap = lehmer_q_cap();
    let lzt_w = if st <= 1 { 0usize } else if lzt_max <= 15 { 4usize } else { 5usize };

    let emit_v_core = |b: &mut B, v_ext: &[QubitId], lzt_sl: &[QubitId], q_pad: &[QubitId], vp: &[QubitId]| {
        let l_v = w + guard_v;
        let q_lo = (b_len + 1).saturating_sub(l_v + lzt_max);
        let s_v = (sr + b_len).saturating_sub(l_v);
        let s_v_sub = s_v.saturating_sub(q_lo);
        let mut q_sh: Vec<QubitId> = Vec::with_capacity(ti - q_lo + lzt_max);
        q_sh.extend_from_slice(&q_reg[q_lo..ti]);
        q_sh.extend_from_slice(q_pad);
        if lzt_max > 0 && !lzt_sl.is_empty() { barrel_rot(b, &q_sh, lzt_sl, false); }
        if use_signed {
            if q_sh.len() >= r_top.len() {
                top_prod_acc_signed_zero_out(b, v_ext, &q_sh, r_top, s_v_sub, false, c0, h, vp, &dirty_pl);
            } else {
                top_prod_acc_signed_zero_out(b, v_ext, r_top, &q_sh, s_v_sub, false, c0, h, vp, &dirty_pl);
            }
        } else {
            top_prod_acc(b, v_ext, r_top, &q_sh, s_v_sub, false, c0, h, vp, &dirty_pl);
        }
        for &q in v_ext { b.x(q); }
        if lzt_max > 0 && !lzt_sl.is_empty() { barrel_rot(b, &q_sh, lzt_sl, true); }
    };

    let emit_u_core = |b: &mut B, u_ext: &[QubitId], up: &[QubitId]| {
        let s_d = (sr + st).saturating_sub(w + guard);
        if s_d > 0 && !use_signed {
            for bit in 0..5 {
                if ((bias >> bit) & 1) == 1 { b.x(u_ext[bit]); }
            }
        }
        if use_signed {
            top_prod_acc_signed_zero_out(b, u_ext, r_top, tj_top, s_d, false, c0, h, up, &dirty_pl);
        } else {
            top_prod_acc(b, u_ext, r_top, tj_top, s_d, false, c0, h, up, &dirty_pl);
        }
    };

    let emit_dw_core = |b: &mut B, dw_ext: &[QubitId], dp: &[QubitId]| {
        let s_d = (sr + st).saturating_sub(w + guard);
        if s_d > 0 && !use_signed {
            for bit in 0..5 {
                if ((bias >> bit) & 1) == 1 { b.x(dw_ext[bit]); }
            }
        }
        if use_signed {
            top_prod_acc_signed_zero_out(b, dw_ext, d_top, tj_top, s_d, false, c0, h, dp, &dirty_pl);
        } else {
            top_prod_acc(b, dw_ext, d_top, tj_top, s_d, false, c0, h, dp, &dirty_pl);
        }
    };

    // Exact adaptive mode selection: Fused Single-Pass S1.1 (B >= 3, deletes all of Pass 2!) + v_ext/q_pad compression
    // + Local `q_hist` tape (Tier 1) + direct-write q_hist[0] (b_p) & q_hist[1] (a_p when emit_cp) + hoisted (lzr, lzt)!
    let last_is_q1_pre = m_lim > 0 && fib_e_bits(b_step, m_lim - 1) == 1;
    let direct_q0_cand = !(m_lim == 1 && last_is_q1_pre);
    let direct_q1_base = direct_q0_cand && m_lim >= 2 && !(m_lim == 2 && last_is_q1_pre);
    let e_fib: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
    let q_fib_no_cp: usize = (0..m_lim)
        .filter(|&s| !(direct_q0_cand && s == 0))
        .map(|s| fib_e_bits(b_step, s))
        .sum();
    let q_fib_cp: usize = (0..m_lim)
        .filter(|&s| !(direct_q0_cand && s == 0) && !(direct_q1_base && s == 1))
        .map(|s| fib_e_bits(b_step, s))
        .sum();
    let mut pf_min_qh = 1usize;
    let mut pf_min_qt = 1usize;
    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        if s + 1 == m_lim && qs_w == 1 { continue; }
        let future_e: usize = (s + 1..m_lim).map(|k| fib_e_bits(b_step, k)).sum();
        let future_q: usize = (s + 1..m_lim)
            .filter(|&k| !(direct_q1_base && c_p_col.is_some() && k == 1))
            .map(|k| fib_e_bits(b_step, k))
            .sum();
        let fut_ok = m_lim - 1 - s;
        // Step 1a 1-CNOT Zero-Tail needs `qs_w` pad qubits on `al == dl`!
        pf_min_qh = pf_min_qh.max(qs_w.saturating_sub(future_q + future_e + fut_ok));
        pf_min_qt = pf_min_qt.max(qs_w.saturating_sub((b_step - qs_w) + future_e + fut_ok));
    }
    let borrow_q_p2 = b_step >= 4
        && m_lim >= 3
        && fib_e_bits(b_step, m_lim - 1) == 1
        && (0..m_lim - 1).all(|s| {
            let qs_w = fib_e_bits(b_step, s);
            let fut = (s + 1..m_lim).map(|k| fib_e_bits(b_step, k)).sum::<usize>() + (m_lim - 1 - s);
            fut >= qs_w + if s == 1 { 1 } else { 0 }
        });
    let y_ovf_n = if y_ovf_ext.is_none() { b_step } else { 0 };
    // Disjoint q_pad vs u_ext/dw_ext in prep/unprep: peak during direct prep is max(v_ext+q_pad+lzr_w+1+lzt_w, v_ext+u_ext+dw_opt+lzr_w+1+lzt_w)!
    let prep_direct_extra = lzt_max.saturating_sub(w + guard) + lzr_w + 1 + lzt_w;
    let fused_qh_body = ((w + guard) + 5 * b_step + y_ovf_n + m_lim + q_fib_no_cp + e_fib + 5 + pf_min_qh)
        .max((w + guard) + 2 * b_step + lzr_w + 1 + lzt_w)
        .max(prep_direct_extra);
    let p1_body = 4 * b_step + y_ovf_n + m_lim + 6;
    let p2_body = 2 * b_step + if b_step == 2 && m_lim == 3 {
        (w + guard) + 12
    } else if b_step == 3 && m_lim == 4 {
        (w + guard) + 14
    } else if b_step == 4 && m_lim == 6 {
        (w + guard) + 18
    } else if borrow_q_p2 {
        (w + guard) + 2 * b_step + (m_lim - 1) + e_fib
    } else {
        (w + guard) + 3 * b_step + m_lim + e_fib + 1 + pf_min_qt
    };
    let twopass_peak = prep_direct_extra.max(p1_body).max(p2_body);

    let live0 = b.live as usize;
    let direct_uv = (w + guard_v) + (w + guard);
    let sep_uv = w + (w + guard);
    // Include 2*b_step (a_pl_col, b_pl_col) live during unprep_sep_v!
    let sep_v_ok = (live0 + 2 * b_step + w + (w + guard_v) + lzt_max + lzr_w + 1 + lzt_w) <= q_cap;
    let (use_fused, use_direct_v, use_q_hist) = if b_step >= 3 && (live0 + direct_uv + fused_qh_body) <= q_cap {
        (true, true, true)
    } else if b_step >= 4 && sep_v_ok && (live0 + sep_uv + fused_qh_body + 22) <= q_cap {
        (true, false, true)
    } else if (live0 + direct_uv + twopass_peak) <= q_cap {
        (false, true, false)
    } else if b_step >= 5 && sep_v_ok && (live0 + sep_uv + fused_qh_body) <= q_cap {
        (true, false, true)
    } else {
        (false, false, false)
    };

    // Hoist lzr (lzr_w=3 Q, keeps r_top + d_top rotated) and lzt (lzt_w Q) strictly gated on slack!
    let uv_chosen = if use_direct_v { direct_uv } else { sep_uv };
    let body_chosen = if use_fused {
        let cp_ex = if c_p_col.is_some() { (2 * b_step).saturating_sub(q_fib_no_cp - q_fib_cp) } else { 0 };
        fused_qh_body + cp_ex
    } else {
        let p1_qh_tot = 3 * b_step + y_ovf_n + m_lim + q_fib_no_cp + 7;
        let sep_unprep_peak = if !use_direct_v {
            (2 * b_step + w + (w + guard_v) + lzt_max + lzr_w + 1 + lzt_w).saturating_sub(sep_uv)
        } else {
            0
        };
        twopass_peak.max(p1_qh_tot).max(sep_unprep_peak)
    };
    let s11_slack = q_cap.saturating_sub(live0 + uv_chosen + body_chosen);
    let hoist_lzr = s11_slack >= lzr_w + 2;
    let hoist_lzt = st > 1 && hoist_lzr && s11_slack >= lzr_w + lzt_w + 4;

    let lzr_hoist = if hoist_lzr { b.alloc_n(lzr_w) } else { vec![] };
    let lzt_hoist = if hoist_lzt { b.alloc_n(lzt_w) } else { vec![] };
    if hoist_lzr {
        let tmp_h = b.alloc();
        let p_h = b.alloc_n(extra_pool(b, q_cap, 0, 64));
        clz_probe_pool(b, r_top, &lzr_hoist, lzr_max, Some(step0_ok), tmp_h, &p_h, &dirty_pl);
        if hoist_lzt {
            clz_probe_pool(b, tj_top, &lzt_hoist, lzt_max, Some(step0_ok), tmp_h, &p_h, &dirty_pl);
        }
        barrel_rot(b, r_top, &lzr_hoist, false);
        b.free_n(&p_h);
        b.free(tmp_h);
    }

    let prep_all_new = |b: &mut B, with_dw: bool| -> (Vec<QubitId>, Vec<QubitId>, Vec<QubitId>) {
        let lzr_loc = if hoist_lzr { vec![] } else { b.alloc_n(lzr_w) };
        let lzt_loc = if hoist_lzt || lzt_w == 0 { vec![] } else { b.alloc_n(lzt_w) };
        let lzr_sl: &[QubitId] = if hoist_lzr { &lzr_hoist } else { &lzr_loc };
        let lzt_sl: &[QubitId] = if hoist_lzt { &lzt_hoist } else { &lzt_loc };
        let tmp = if !hoist_lzr || (!hoist_lzt && lzt_w > 0) { Some(b.alloc()) } else { None };

        let v_storage = if use_direct_v {
            let v_ext = b.alloc_n(w + guard_v);
            let q_pad = b.alloc_n(lzt_max);
            let p_uv = b.alloc_n(extra_pool(b, q_cap, 0, w + guard_v + 8));
            if !hoist_lzr || (!hoist_lzt && lzt_w > 0) {
                let mut p_lz = Vec::with_capacity(p_uv.len() + v_ext.len() + q_pad.len());
                p_lz.extend_from_slice(&p_uv);
                p_lz.extend_from_slice(&v_ext);
                p_lz.extend_from_slice(&q_pad);
                if !hoist_lzr {
                    clz_probe_pool(b, r_top, lzr_sl, lzr_max, Some(step0_ok), tmp.unwrap(), &p_lz, &dirty_pl);
                    barrel_rot(b, r_top, lzr_sl, false);
                }
                if !hoist_lzt && lzt_w > 0 {
                    clz_probe_pool(b, tj_top, lzt_sl, lzt_max, Some(step0_ok), tmp.unwrap(), &p_lz, &dirty_pl);
                }
            }
            emit_v_core(b, &v_ext, lzt_sl, &q_pad, &p_uv);
            b.free_n(&p_uv);
            b.free_n(&q_pad);
            v_ext
        } else {
            let v_reg = b.alloc_n(w);
            let v_ext = b.alloc_n(w + guard_v);
            let q_pad = b.alloc_n(lzt_max);
            let p_uv = b.alloc_n(extra_pool(b, q_cap, 0, w + guard_v + 8));
            if !hoist_lzr || (!hoist_lzt && lzt_w > 0) {
                let mut p_lz = Vec::with_capacity(p_uv.len() + v_reg.len() + v_ext.len() + q_pad.len());
                p_lz.extend_from_slice(&p_uv);
                p_lz.extend_from_slice(&v_reg);
                p_lz.extend_from_slice(&v_ext);
                p_lz.extend_from_slice(&q_pad);
                if !hoist_lzr {
                    clz_probe_pool(b, r_top, lzr_sl, lzr_max, Some(step0_ok), tmp.unwrap(), &p_lz, &dirty_pl);
                    barrel_rot(b, r_top, lzr_sl, false);
                }
                if !hoist_lzt && lzt_w > 0 {
                    clz_probe_pool(b, tj_top, lzt_sl, lzt_max, Some(step0_ok), tmp.unwrap(), &p_lz, &dirty_pl);
                }
            }
            let mut p_v1 = Vec::with_capacity(p_uv.len() + v_reg.len());
            p_v1.extend_from_slice(&p_uv);
            p_v1.extend_from_slice(&v_reg);
            b.begin(); emit_v_core(b, &v_ext, lzt_sl, &q_pad, &p_v1); let vf = b.end();
            b.begin(); emit_v_core(b, &v_ext, lzt_sl, &q_pad, &p_uv); let vr = b.end();
            b.play(&vf, false);
            for i in 0..w { b.cx(v_ext[guard_v + i], v_reg[i]); }
            b.play(&vr, true);
            b.free_n(&p_uv);
            b.free_n(&q_pad);
            b.free_n(&v_ext);
            v_reg
        };

        let u_ext = b.alloc_n(w + guard);
        let dw_ext = if with_dw { b.alloc_n(w + guard) } else { vec![] };
        {
            let p_uv = b.alloc_n(extra_pool(b, q_cap, 0, w + guard + 8));
            let mut p_u = Vec::with_capacity(p_uv.len() + dw_ext.len());
            p_u.extend_from_slice(&p_uv);
            p_u.extend_from_slice(&dw_ext);
            if st > 1 { barrel_rot(b, tj_top, lzt_sl, false); }
            emit_u_core(b, &u_ext, &p_u);
            if !hoist_lzr { barrel_rot(b, r_top, lzr_sl, true); }
            if with_dw {
                barrel_rot(b, d_top, lzr_sl, false);
                emit_dw_core(b, &dw_ext, &p_uv);
                if !hoist_lzr { barrel_rot(b, d_top, lzr_sl, true); }
            }
            if st > 1 { barrel_rot(b, tj_top, lzt_sl, true); }
            if !hoist_lzt && lzt_w > 0 {
                clz_probe_pool(b, tj_top, lzt_sl, lzt_max, Some(step0_ok), tmp.unwrap(), &p_uv, &dirty_pl);
            }
            if !hoist_lzr {
                clz_probe_pool(b, r_top, lzr_sl, lzr_max, Some(step0_ok), tmp.unwrap(), &p_uv, &dirty_pl);
            }
            b.free_n(&p_uv);
        }
        if let Some(t) = tmp { b.free(t); }
        b.free_n(&lzt_loc);
        b.free_n(&lzr_loc);
        (v_storage, u_ext, dw_ext)
    };

    let unprep_all_new = |b: &mut B, v_storage: Vec<QubitId>, u_ext: Vec<QubitId>, dw_ext: Vec<QubitId>, d_is_rot: bool, tj_is_rot: bool| {
        let with_dw = !dw_ext.is_empty();
        let lzr_loc = if hoist_lzr { vec![] } else { b.alloc_n(lzr_w) };
        let lzt_loc = if hoist_lzt || lzt_w == 0 { vec![] } else { b.alloc_n(lzt_w) };
        let lzr_sl: &[QubitId] = if hoist_lzr { &lzr_hoist } else { &lzr_loc };
        let lzt_sl: &[QubitId] = if hoist_lzt { &lzt_hoist } else { &lzt_loc };
        let tmp = if !hoist_lzr || (!hoist_lzt && lzt_w > 0) { Some(b.alloc()) } else { None };

        {
            let p_uv = b.alloc_n(extra_pool(b, q_cap, 0, w + guard + 8));
            if !hoist_lzr {
                clz_probe_pool(b, r_top, lzr_sl, lzr_max, Some(step0_ok), tmp.unwrap(), &p_uv, &dirty_pl);
            }
            if !hoist_lzt && lzt_w > 0 {
                clz_probe_pool(b, tj_top, lzt_sl, lzt_max, Some(step0_ok), tmp.unwrap(), &p_uv, &dirty_pl);
            }
            if st > 1 && !tj_is_rot {
                barrel_rot(b, tj_top, lzt_sl, false);
            }
            if with_dw {
                if !d_is_rot {
                    barrel_rot(b, d_top, lzr_sl, false);
                }
                b.begin();
                emit_dw_core(b, &dw_ext, &p_uv);
                let dw_rec = b.end();
                b.play(&dw_rec, true);
                barrel_rot(b, d_top, lzr_sl, true);
            }
            b.free_n(&p_uv);
        }
        b.free_n(&dw_ext);

        {
            let p_uv = b.alloc_n(extra_pool(b, q_cap, 0, w + guard + 8));
            if !hoist_lzr {
                barrel_rot(b, r_top, lzr_sl, false);
            }
            b.begin();
            emit_u_core(b, &u_ext, &p_uv);
            let u_rec = b.end();
            b.play(&u_rec, true);
            if st > 1 {
                barrel_rot(b, tj_top, lzt_sl, true);
            }
            b.free_n(&p_uv);
        }
        b.free_n(&u_ext);

        if use_direct_v {
            let q_pad = b.alloc_n(lzt_max);
            let p_uv = b.alloc_n(extra_pool(b, q_cap, 0, w + guard_v + 8));
            b.begin();
            emit_v_core(b, &v_storage, lzt_sl, &q_pad, &p_uv);
            let v_rec = b.end();
            b.play(&v_rec, true);
            if !hoist_lzr { barrel_rot(b, r_top, lzr_sl, true); }
            if !hoist_lzr || (!hoist_lzt && lzt_w > 0) {
                let mut p_lz = Vec::with_capacity(p_uv.len() + v_storage.len() + q_pad.len());
                p_lz.extend_from_slice(&p_uv);
                p_lz.extend_from_slice(&v_storage);
                p_lz.extend_from_slice(&q_pad);
                if !hoist_lzt && lzt_w > 0 {
                    clz_probe_pool(b, tj_top, lzt_sl, lzt_max, Some(step0_ok), tmp.unwrap(), &p_lz, &dirty_pl);
                }
                if !hoist_lzr {
                    clz_probe_pool(b, r_top, lzr_sl, lzr_max, Some(step0_ok), tmp.unwrap(), &p_lz, &dirty_pl);
                }
            }
            b.free_n(&p_uv);
            b.free_n(&q_pad);
        } else {
            let v_ext = b.alloc_n(w + guard_v);
            let q_pad = b.alloc_n(lzt_max);
            let p_uv = b.alloc_n(extra_pool(b, q_cap, 0, w + guard_v + 8));
            let mut p_v1 = Vec::with_capacity(p_uv.len() + v_storage.len());
            p_v1.extend_from_slice(&p_uv);
            p_v1.extend_from_slice(&v_storage);
            b.begin(); emit_v_core(b, &v_ext, lzt_sl, &q_pad, &p_uv); let vf = b.end();
            b.begin(); emit_v_core(b, &v_ext, lzt_sl, &q_pad, &p_v1); let vr = b.end();
            b.play(&vf, false);
            for i in 0..w { b.cx(v_ext[guard_v + i], v_storage[i]); }
            b.play(&vr, true);
            if !hoist_lzr { barrel_rot(b, r_top, lzr_sl, true); }
            if !hoist_lzr || (!hoist_lzt && lzt_w > 0) {
                let mut p_lz = Vec::with_capacity(p_v1.len() + v_ext.len() + q_pad.len());
                p_lz.extend_from_slice(&p_v1);
                p_lz.extend_from_slice(&v_ext);
                p_lz.extend_from_slice(&q_pad);
                if !hoist_lzt && lzt_w > 0 {
                    clz_probe_pool(b, tj_top, lzt_sl, lzt_max, Some(step0_ok), tmp.unwrap(), &p_lz, &dirty_pl);
                }
                if !hoist_lzr {
                    clz_probe_pool(b, r_top, lzr_sl, lzr_max, Some(step0_ok), tmp.unwrap(), &p_lz, &dirty_pl);
                }
            }
            b.free_n(&p_uv);
            b.free_n(&q_pad);
            b.free_n(&v_ext);
        }
        if let Some(t) = tmp { b.free(t); }
        b.free_n(&lzt_loc);
        b.free_n(&lzr_loc);
        b.free_n(&v_storage);
    };

    let finish_hoist = |b: &mut B| {
        if hoist_lzr {
            let tmp_h = b.alloc();
            let p_h = b.alloc_n(extra_pool(b, q_cap, 0, 64));
            barrel_rot(b, r_top, &lzr_hoist, true);
            if hoist_lzt {
                clz_probe_pool(b, tj_top, &lzt_hoist, lzt_max, Some(step0_ok), tmp_h, &p_h, &dirty_pl);
            }
            clz_probe_pool(b, r_top, &lzr_hoist, lzr_max, Some(step0_ok), tmp_h, &p_h, &dirty_pl);
            b.free_n(&p_h);
            b.free(tmp_h);
        }
        b.free_n(&lzt_hoist);
        b.free_n(&lzr_hoist);
    };

    if use_fused {
        let (v_storage, u_ext, dw_ext) = prep_all_new(b, true);
        let a_pl_col = b.alloc_n(b_step);
        let b_pl_col = b.alloc_n(b_step);
        let v_reg: &[QubitId] = if use_direct_v {
            &v_storage[guard_v..guard_v + w]
        } else {
            &v_storage
        };
        let u_reg = &u_ext[guard..];
        let dw_reg = &dw_ext[guard..];

        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let m_par_p = b.alloc();
        let ok = b.alloc_n(m_lim);
        let e_hist: Vec<Vec<QubitId>> = (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect();
        let v_nz = b.alloc();
        let g_run = b.alloc();
        let g_undo = b.alloc();
        let tmp = b.alloc();
        let u_ge_v = g_undo;

        let y_ovf_p1 = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_p1);
        let mut y_p1 = Vec::with_capacity(ti);
        y_p1.extend_from_slice(y_base);
        y_p1.extend_from_slice(y_ovf_ref);
        let ck_w = 28usize;
        let ck_sh = ti.saturating_sub(ck_w);
        let ti_hi_bits = ti - ck_sh;
        let th_prev = &y_p1[ck_sh..ti];
        let th_cur = &q_reg[ck_sh..ti];
        let th_ovf = b.alloc_n(b_step);
        let mut th_ext = Vec::with_capacity(ti_hi_bits + b_step);
        th_ext.extend_from_slice(th_prev);
        th_ext.extend_from_slice(&th_ovf);

        let pf_min = if use_q_hist { pf_min_qh } else { pf_min_qt };
        let direct_q0 = use_q_hist && direct_q0_cand;
        let emit_cp = c_p_col.is_some()
            && use_q_hist
            && (b.live as usize + 2 * b_step + q_fib_cp + pf_min) <= q_cap;
        let direct_q1 = emit_cp && direct_q1_base;
        let a_p = if emit_cp { b.alloc_n(b_step) } else { vec![] };
        let c_p = if emit_cp { b.alloc_n(b_step) } else { vec![] };
        let q_hist: Vec<Vec<QubitId>> = if use_q_hist {
            (0..m_lim)
                .map(|s| {
                    if (direct_q0 && s == 0) || (direct_q1 && s == 1) {
                        vec![]
                    } else {
                        b.alloc_n(fib_e_bits(b_step, s))
                    }
                })
                .collect()
        } else {
            vec![]
        };
        let q_tmp = if use_q_hist { vec![] } else { b.alloc_n(b_step) };
        // Exact Fibonacci u_ge_v pruning + strictly-local history bits (credit: lane-A-v8c-census 3cf75cb):
        let mut uge_slot: Vec<Option<usize>> = vec![None; m_lim];
        let mut n_uge_need = 0usize;
        for s in 0..m_lim {
            let is_last_q1 = s + 1 == m_lim && fib_e_bits(b_step, s) == 1;
            if !is_last_q1 && !fib_u_ge_v_redundant(b_step, s) {
                uge_slot[s] = Some(n_uge_need);
                n_uge_need += 1;
            }
        }
        let last_is_q1 = m_lim > 0 && fib_e_bits(b_step, m_lim - 1) == 1;
        let n_vnz_hist = if last_is_q1 { m_lim.saturating_sub(1) } else { m_lim };
        let n_qnz_hist = if last_is_q1 { m_lim.saturating_sub(1) } else { m_lim };
        let keep_vnz = n_vnz_hist > 0 && q_cap.saturating_sub(b.live as usize) >= n_vnz_hist + pf_min.max(w.saturating_sub(4));
        let v_nz_hist = if keep_vnz { b.alloc_n(n_vnz_hist) } else { vec![] };
        let keep_uge = n_uge_need > 0 && q_cap.saturating_sub(b.live as usize) >= n_uge_need + pf_min.max(w.saturating_sub(4));
        let u_ge_hist = if keep_uge { b.alloc_n(n_uge_need) } else { vec![] };
        let keep_qnz = n_qnz_hist > 0 && q_cap.saturating_sub(b.live as usize) >= n_qnz_hist + pf_min.max(w + 4);
        let q_nz_hist = if keep_qnz { b.alloc_n(n_qnz_hist) } else { vec![] };
        let pf_extra = b.alloc_n(extra_pool(b, q_cap, 0, 256).max(pf_min));
        let mut pf_pool = pool.to_vec();
        pf_pool.extend_from_slice(&pf_extra);

        // Keep S1.1 pools strictly disjoint from output cols so rare T4 w-rounding errors never hit Hmr(and_u) as cl=0 phase-only!
        // Forward-only write_pl updates (a_pl_col, b_pl_col) directly (-2*b_step Q & 2x fewer payload updates! credit: lane-A fa0f314).
        let run_fused = |b: &mut B, base_pool: &[QubitId], write_pl: bool| {
            b.cx(step0_ok, d_p[0]);

            for s in 0..m_lim {
                let qs_w = fib_e_bits(b_step, s);
                let q_sl: &[QubitId] = if direct_q0 && s == 0 {
                    &b_p[..qs_w]
                } else if direct_q1 && s == 1 {
                    &a_p[..qs_w]
                } else if use_q_hist {
                    &q_hist[s]
                } else {
                    &q_tmp[..qs_w]
                };
                let mut free_pad: Vec<QubitId> = Vec::with_capacity(2 * e_fib + m_lim + n_vnz_hist + n_uge_need + n_qnz_hist + 2 * b_step);
                if use_q_hist {
                    for qh in &q_hist[s + 1..] { free_pad.extend_from_slice(qh); }
                } else {
                    free_pad.extend_from_slice(&q_tmp[qs_w..]);
                }
                for future_e in &e_hist[s + 1..] {
                    free_pad.extend_from_slice(future_e);
                }
                free_pad.extend_from_slice(&ok[s + 1..]);
                if keep_vnz && s + 1 < v_nz_hist.len() {
                    free_pad.extend_from_slice(&v_nz_hist[s + 1..]);
                }
                if keep_uge {
                    for k in s + 1..m_lim {
                        if let Some(idx) = uge_slot[k] { free_pad.push(u_ge_hist[idx]); }
                    }
                }
                if keep_qnz && s + 1 < q_nz_hist.len() {
                    free_pad.extend_from_slice(&q_nz_hist[s + 1..]);
                }
                let mat_pad_len = free_pad.len();
                // Strictly internal zeroed scratch at s == 0, 1 (disjoint from all outputs -> ZERO Hmr risk!):
                if s == 0 {
                    if !direct_q0 {
                        free_pad.extend_from_slice(&b_p);
                    } else if qs_w < b_step {
                        free_pad.extend_from_slice(&b_p[qs_w..]);
                    }
                    free_pad.extend_from_slice(&d_p[1..]);
                    if emit_cp {
                        free_pad.extend_from_slice(&a_p);
                        free_pad.extend_from_slice(&c_p);
                    }
                } else if s == 1 {
                    if !direct_q0 {
                        free_pad.extend_from_slice(&b_p[1..]);
                    }
                    if emit_cp {
                        if direct_q1 && qs_w < b_step {
                            free_pad.extend_from_slice(&a_p[qs_w..]);
                        }
                        free_pad.extend_from_slice(&c_p[1..]);
                    }
                }
                let mat_pad = &free_pad[..mat_pad_len];
                let mut m_pool = Vec::with_capacity(base_pool.len() + mat_pad.len());
                m_pool.extend_from_slice(base_pool);
                m_pool.extend_from_slice(mat_pad);

                // Before `dw // v`, `e_hist[s]` is ALSO |0>!
                let mut u_pad: Vec<QubitId> = Vec::with_capacity(free_pad.len() + e_hist[s].len());
                u_pad.extend_from_slice(&free_pad);
                u_pad.extend_from_slice(&e_hist[s]);
                let mut u_pool = Vec::with_capacity(base_pool.len() + u_pad.len());
                u_pool.extend_from_slice(base_pool);
                u_pool.extend_from_slice(&u_pad);

                let mut s_pool = Vec::with_capacity(base_pool.len() + free_pad.len());
                s_pool.extend_from_slice(base_pool);
                s_pool.extend_from_slice(&free_pad);

                let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
                let wu = if s == 0 { w } else { w - fib_v_drop(s - 1) };
                let wv = w - fib_v_drop(s);

                // Final-step qs_w == 1 shortcut: skip trailing uncompute of (u_ge_v, tmp, g_run, v_nz) — part_fused_rev(true) reverses them automatically!
                if s + 1 == m_lim && qs_w == 1 {
                    nz_probe_pool(b, &v_reg[..wv], v_nz, None, &u_pool, p_reg);
                    b.and_c(prev_ok, v_nz, g_run);
                    ge_probe_pool(b, &u_reg[..wu], &v_reg[..wv], q_sl[0], Some(g_run), c0, &u_pool, p_reg);
                    if wv < w {
                        ge_probe_pool(b, &u_reg[1..wu], &v_reg[..wv], u_ge_v, Some(q_sl[0]), c0, &u_pool, p_reg);
                    } else {
                        b.x(v_reg[w - 1]);
                        b.and_c(q_sl[0], v_reg[w - 1], tmp);
                        b.x(v_reg[w - 1]);
                        ge_probe_pool(b, &u_reg[1..], &v_reg[..w - 1], u_ge_v, Some(tmp), c0, &u_pool, p_reg);
                    }
                    add_uncontrolled_tail(b, false, &th_ext[..ti_hi_bits], th_cur, &th_ext[ti_hi_bits..], c0, h, &u_pool, p_reg);
                    let mut ctrls = Vec::with_capacity(2 + th_ovf.len());
                    ctrls.push(q_sl[0]);
                    b.x(u_ge_v); ctrls.push(u_ge_v);
                    for &q in &th_ovf { b.x(q); ctrls.push(q); }
                    mcx_pool(b, &ctrls, ok[s], &u_pool, p_reg);
                    for &q in &th_ovf { b.x(q); }
                    b.x(u_ge_v);

                    ge_probe_pool(b, &dw_reg[..wu], &v_reg[..wv], e_hist[s][0], Some(ok[s]), c0, &s_pool, p_reg);
                    if write_pl {
                        cadd_fast(b, ok[s], &b_pl_col, &a_pl_col, b_step, c0, h, &m_pool, p_reg);
                        add_const_1_pool(b, &b_pl_col, Some(e_hist[s][0]), false, &m_pool, p_reg);
                    }
                    cadd_fast(b, ok[s], &b_p, &d_p, b_step, c0, h, &m_pool, p_reg);
                    if emit_cp {
                        if s == 0 {
                            b.cx(ok[0], c_p[0]);
                        } else {
                            cadd_fast(b, ok[s], &a_p, &c_p, b_step, c0, h, &m_pool, p_reg);
                        }
                    }
                    cswap_regs(b, ok[s], &b_p, &d_p);
                    if emit_cp && s > 0 { cswap_regs(b, ok[s], &a_p, &c_p); }
                    if write_pl { cswap_regs(b, ok[s], &a_pl_col, &b_pl_col); }
                    b.cx(ok[s], m_par_p);
                    continue;
                }

                let v_nz_q = if keep_vnz { v_nz_hist[s] } else { v_nz };
                let need_uge = uge_slot[s].is_some();
                let uge_q = if let Some(idx) = uge_slot[s] {
                    if keep_uge { u_ge_hist[idx] } else { u_ge_v }
                } else {
                    u_ge_v
                };
                let qnz_q = if keep_qnz { q_nz_hist[s] } else { tmp };

                if use_q_hist {
                    // V11-3a: Ungated zero-tail div_rem_nr(None) with al==dl==wu (100% overflow-exact for fib_u_ge_v_redundant!)
                    let mut div_u_pad = Vec::with_capacity(u_pad.len() + 4);
                    div_u_pad.extend_from_slice(&u_pad);
                    div_u_pad.push(g_run);
                    div_u_pad.push(v_nz_q);
                    div_u_pad.push(qnz_q);
                    if need_uge || !keep_uge {
                        div_u_pad.push(uge_q);
                    }
                    let mut th_pool = Vec::with_capacity(base_pool.len() + div_u_pad.len());
                    th_pool.extend_from_slice(base_pool);
                    th_pool.extend_from_slice(&div_u_pad);
                    div_rem_nr_with_pad(b, &u_reg[..wu], &v_reg[..wu], q_sl, None, c0, h, base_pool, p_reg, &div_u_pad);
                    add_prod_signed(b, &th_ext, th_cur, q_sl, false, c0, h, &th_pool, p_reg);
                    nz_probe_pool(b, &v_reg[..wv], v_nz_q, None, &u_pool, p_reg);
                    b.and_c(prev_ok, v_nz_q, g_run);
                } else {
                    nz_probe_pool(b, &v_reg[..wv], v_nz_q, None, &u_pool, p_reg);
                    b.and_c(prev_ok, v_nz_q, g_run);

                    div_rem_nr_with_pad(b, &u_reg[..wu], &v_reg[..wu], q_sl, Some(g_run), c0, h, base_pool, p_reg, &u_pad);
                    add_prod_signed(b, &th_ext, th_cur, q_sl, false, c0, h, &u_pool, p_reg);
                }
                if need_uge {
                    ge_probe_pool(b, &u_reg[..wu], &v_reg[..wv], uge_q, None, c0, &u_pool, p_reg);
                }
                nz_probe_pool(b, q_sl, qnz_q, None, &u_pool, p_reg);
                let mut ctrls = Vec::with_capacity(3 + th_ovf.len());
                ctrls.push(g_run);
                if need_uge { b.x(uge_q); ctrls.push(uge_q); }
                ctrls.push(qnz_q);
                for &q in &th_ovf { b.x(q); ctrls.push(q); }
                mcx_pool(b, &ctrls, ok[s], &u_pool, p_reg);
                for &q in &th_ovf { b.x(q); }
                if need_uge { b.x(uge_q); }
                if !keep_qnz {
                    nz_probe_pool(b, q_sl, qnz_q, None, &u_pool, p_reg);
                }
                if need_uge && !keep_uge {
                    ge_probe_pool(b, &u_reg[..wu], &v_reg[..wv], uge_q, None, c0, &u_pool, p_reg);
                }

                // Zero-Undo Theorem (V8-T3): when use_q_hist == true, leave (u_reg, th_ext, q_hist[s*]) untouched on rejected step s*!
                if !use_q_hist {
                    b.x(ok[s]);
                    b.and_c(g_run, ok[s], g_undo);
                    b.x(ok[s]);
                    if qs_w >= 3 && u_pool.len() >= qs_w + 3 {
                        let gq = &u_pool[..qs_w];
                        let p_sub = &u_pool[qs_w..];
                        for i in 0..qs_w { b.and_c(g_undo, q_sl[i], gq[i]); }
                        add_prod_signed(b, &th_ext, th_cur, gq, true, c0, h, p_sub, p_reg);
                        for i in (0..qs_w).rev() { b.and_u(g_undo, q_sl[i], gq[i]); }
                    } else {
                        for (k, &qk) in q_sl.iter().enumerate() {
                            if k < th_ext.len() {
                                let nm = th_cur.len().min(th_ext.len() - k);
                                b.and_c(g_undo, qk, tmp);
                                csub_fast(b, tmp, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, &u_pool, p_reg);
                                b.and_u(g_undo, qk, tmp);
                            }
                        }
                    }
                    div_rem_nr_inv_with_pad(b, &u_reg[..wu], &v_reg[..wu], q_sl, Some(g_undo), c0, h, base_pool, p_reg, &u_pad);
                    b.x(ok[s]);
                    b.and_u(g_run, ok[s], g_undo);
                    b.x(ok[s]);
                }

                b.and_u(prev_ok, v_nz_q, g_run);
                if !keep_vnz {
                    nz_probe_pool(b, &v_reg[..wv], v_nz_q, None, &u_pool, p_reg);
                }

                // Payload step: V11-3a ungated zero-tail div_rem_nr(None) on dw // v (eliminates al>dl inc_mixed!), gate write_pl on ok[s]!
                let eh = &e_hist[s];
                let ungated_dw = !(s + 1 == m_lim && eh.len() == 1) && wu <= wv + eh.len();
                if s + 1 == m_lim && eh.len() == 1 {
                    ge_probe_pool(b, &dw_reg[..wu], &v_reg[..wv], eh[0], Some(ok[s]), c0, &s_pool, p_reg);
                } else if ungated_dw {
                    let mut dw_pad = Vec::with_capacity(free_pad.len() + 2);
                    dw_pad.extend_from_slice(&free_pad);
                    dw_pad.push(g_run);
                    if !keep_vnz { dw_pad.push(v_nz); }
                    div_rem_nr_with_pad(b, &dw_reg[..wu], &v_reg[..wv], eh, None, c0, h, base_pool, p_reg, &dw_pad);
                } else {
                    div_rem_nr_with_pad(b, &dw_reg[..wu], &v_reg[..wv], eh, Some(ok[s]), c0, h, base_pool, p_reg, &free_pad);
                }
                let emit_add_eh = |b: &mut B| {
                    if ungated_dw {
                        if s == 0 {
                            for i in 0..eh.len() { b.ccx(ok[0], eh[i], b_pl_col[i]); }
                        } else if m_pool.len() >= eh.len() + 1 {
                            let e_ok = &m_pool[..eh.len()];
                            let p_e = &m_pool[eh.len()..];
                            for i in 0..eh.len() { b.and_c(ok[s], eh[i], e_ok[i]); }
                            add_uncontrolled_tail(b, false, &b_pl_col[..eh.len()], e_ok, &b_pl_col[eh.len()..], c0, h, p_e, p_reg);
                            for i in (0..eh.len()).rev() { b.and_u(ok[s], eh[i], e_ok[i]); }
                        } else {
                            cadd_fast(b, ok[s], &b_pl_col, eh, b_step, c0, h, &m_pool, p_reg);
                        }
                    } else if s == 0 {
                        for i in 0..eh.len() { b.cx(eh[i], b_pl_col[i]); }
                    } else {
                        add_uncontrolled_tail(b, false, &b_pl_col[..eh.len()], eh, &b_pl_col[eh.len()..], c0, h, &m_pool, p_reg);
                    }
                };
                if use_q_hist {
                    if s == 0 {
                        if write_pl { emit_add_eh(b); }
                        if !direct_q0 {
                            for i in 0..q_sl.len().min(b_step) { b.ccx(ok[0], q_sl[i], b_p[i]); }
                        }
                    } else if m_pool.len() >= qs_w + 1 {
                        let q_ok = &m_pool[..qs_w];
                        let p_r = &m_pool[qs_w..];
                        for i in 0..qs_w { b.and_c(ok[s], q_sl[i], q_ok[i]); }
                        if write_pl {
                            add_prod_signed(b, &b_pl_col, &a_pl_col, q_ok, false, c0, h, p_r, p_reg);
                        }
                        add_prod_signed(b, &b_p, &d_p, q_ok, false, c0, h, p_r, p_reg);
                        if emit_cp {
                            if s == 1 {
                                if !direct_q1 {
                                    for i in 0..qs_w.min(b_step) { b.cx(q_ok[i], a_p[i]); }
                                }
                            } else {
                                add_prod_signed(b, &a_p, &c_p, q_ok, false, c0, h, p_r, p_reg);
                            }
                        }
                        for i in (0..qs_w).rev() { b.and_u(ok[s], q_sl[i], q_ok[i]); }
                        if write_pl { emit_add_eh(b); }
                    } else {
                        for (k, &qk) in q_sl.iter().enumerate() {
                            b.and_c(ok[s], qk, tmp);
                            if k < b_step {
                                if write_pl {
                                    cadd_fast(b, tmp, &b_pl_col[k..], &a_pl_col[..(b_step - k)], b_step - k, c0, h, &m_pool, p_reg);
                                }
                                cadd_fast(b, tmp, &b_p[k..], &d_p[..(b_step - k)], b_step - k, c0, h, &m_pool, p_reg);
                                if emit_cp {
                                    if s == 1 {
                                        if !direct_q1 {
                                            b.cx(tmp, a_p[k]);
                                        }
                                    } else {
                                        cadd_fast(b, tmp, &a_p[k..], &c_p[..(b_step - k)], b_step - k, c0, h, &m_pool, p_reg);
                                    }
                                }
                            }
                            b.and_u(ok[s], qk, tmp);
                        }
                        if write_pl { emit_add_eh(b); }
                    }
                } else {
                    if write_pl {
                        if s == 0 {
                            emit_add_eh(b);
                        } else {
                            add_prod_signed(b, &b_pl_col, &a_pl_col, q_sl, false, c0, h, &m_pool, p_reg);
                            emit_add_eh(b);
                        }
                    }
                    if s == 0 {
                        cswap_regs(b, ok[0], &b_p, q_sl);
                    } else if s == 1 {
                        let mut d_ctrls = Vec::with_capacity(b_step);
                        d_ctrls.push(ok[1]);
                        for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                        mcx_pool(b, &d_ctrls, tmp, &m_pool, p_reg);
                        for &q in &d_p[1..] { b.x(q); }
                        b.cx(tmp, b_p[0]);
                        div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, base_pool, p_reg, mat_pad);
                        add_const_1_pool(b, &b_p, Some(tmp), false, &m_pool, p_reg);
                        let mut d_ctrls2 = Vec::with_capacity(b_step);
                        d_ctrls2.push(ok[1]);
                        for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                        mcx_pool(b, &d_ctrls2, tmp, &m_pool, p_reg);
                        for &q in &d_p[1..] { b.x(q); }
                    } else {
                        div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, base_pool, p_reg, mat_pad);
                    }
                }

                cswap_regs(b, ok[s], &u_reg[..wv], &v_reg[..wv]);
                cswap_regs(b, ok[s], th_prev, th_cur);
                cswap_regs(b, ok[s], &b_p, &d_p);
                if emit_cp {
                    if s == 0 {
                        b.cx(ok[0], c_p[0]);
                    } else {
                        cswap_regs(b, ok[s], &a_p, &c_p);
                    }
                }
                if write_pl { cswap_regs(b, ok[s], &a_pl_col, &b_pl_col); }
                b.cx(ok[s], m_par_p);
            }
        };

        b.begin();
        run_fused(b, &pf_pool, true);
        let part_fused_fwd = b.end();
        b.begin();
        run_fused(b, &pf_pool, false);
        let part_fused_rev = b.end();
        b.play(&part_fused_fwd, false);
        for i in 0..b_step {
            if direct_q0 {
                b.ccx(ok[0], b_p[i], a_col[i]);
            } else {
                b.cx(b_p[i], a_col[i]);
            }
            b.cx(d_p[i], c_col[i]);
        }
        if emit_cp {
            let cp_dst = c_p_col.unwrap();
            for i in 0..b_step { b.cx(c_p[i], cp_dst[i]); }
        }
        b.cx(m_par_p, m_par_col);
        b.cx(step0_ok, m_par_col);
        b.play(&part_fused_rev, true);

        b.free_n(&pf_extra);
        b.free_n(&q_nz_hist);
        b.free_n(&u_ge_hist);
        b.free_n(&v_nz_hist);
        b.free_n(&c_p);
        b.free_n(&a_p);
        b.free_n(&th_ovf);
        b.free_n(&y_ovf_p1);
        b.free(tmp);
        b.free(g_undo);
        b.free(g_run);
        b.free(v_nz);
        for eh in e_hist.iter().rev() { b.free_n(eh); }
        b.free_n(&q_tmp);
        for qh in q_hist.iter().rev() { b.free_n(qh); }
        b.free_n(&ok);
        b.free(m_par_p);
        b.free_n(&d_p);
        b.free_n(&b_p);

        unprep_all_new(b, v_storage, u_ext, dw_ext, hoist_lzr, false);
        finish_hoist(b);
        return (a_pl_col, b_pl_col, emit_cp);
    }

    // Two-pass path: prep (v, u) ONLY so Pass 1 keeps +28 Q pool, then dw_prep(false) leaves (d_top, tj_top)
    // rotated across Pass 2 when hoisted, and unified unprep_all_new fuses (dw + u + v) in ONE clz pass!
    let (v_storage, u_ext, _) = prep_all_new(b, false);
    let v_reg: &[QubitId] = if use_direct_v {
        &v_storage[guard_v..guard_v + w]
    } else {
        &v_storage
    };
    let u_reg = &u_ext[guard..];

    // === PASS 1: Compute (a_col, c_col, [c_p_col], m_par_col) with running (th_prev, th_cur) — ZERO dw/e_hist/a_pl/b_pl! ===
    // Uses local q_hist + direct-write q_hist[0]/q_hist[1] + Zero-Undo Theorem (V8-T3) + exact Fib u_ge_v pruning!
    let p1_emit_cp = {
        let p1_use_qh = (b.live as usize + 3 * b_step + y_ovf_n + m_lim + q_fib_no_cp + 7) <= q_cap;
        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let m_par_p = b.alloc();
        let ok = b.alloc_n(m_lim);
        let v_nz = b.alloc();
        let g_run = b.alloc();
        let g_undo = b.alloc();
        let tmp = b.alloc();
        let u_ge_v = g_undo;

        // Zero-allocation in-place top-slice (th_prev, th_cur) directly on (y_base + y_ovf_p1, q_reg) (-50 Q!)
        // y_ovf_p1 is freed BEFORE Pass 2 -> saves -b_step Q at Pass 2 peak!
        let y_ovf_p1 = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_p1);
        let mut y_p1 = Vec::with_capacity(ti);
        y_p1.extend_from_slice(y_base);
        y_p1.extend_from_slice(y_ovf_ref);
        let ck_w = 28usize;
        let ck_sh = ti.saturating_sub(ck_w);
        let ti_hi_bits = ti - ck_sh;
        let th_prev = &y_p1[ck_sh..ti];
        let th_cur = &q_reg[ck_sh..ti];
        let th_ovf = b.alloc_n(b_step);
        let mut th_ext = Vec::with_capacity(ti_hi_bits + b_step);
        th_ext.extend_from_slice(th_prev);
        th_ext.extend_from_slice(&th_ovf);

        let direct_q0 = p1_use_qh && direct_q0_cand;
        let emit_cp = c_p_col.is_some()
            && p1_use_qh
            && (b.live as usize + 2 * b_step + q_fib_cp + 1) <= q_cap;
        let direct_q1 = emit_cp && direct_q1_base;
        let a_p = if emit_cp { b.alloc_n(b_step) } else { vec![] };
        let c_p = if emit_cp { b.alloc_n(b_step) } else { vec![] };
        let q_hist_p1: Vec<Vec<QubitId>> = if p1_use_qh {
            (0..m_lim)
                .map(|s| {
                    if (direct_q0 && s == 0) || (direct_q1 && s == 1) {
                        vec![]
                    } else {
                        b.alloc_n(fib_e_bits(b_step, s))
                    }
                })
                .collect()
        } else {
            vec![]
        };
        let q_tmp = if p1_use_qh { vec![] } else { b.alloc_n(b_step) };

        let mut uge_slot: Vec<Option<usize>> = vec![None; m_lim];
        let mut n_uge_need = 0usize;
        for s in 0..m_lim {
            let is_last_q1 = s + 1 == m_lim && fib_e_bits(b_step, s) == 1;
            if !is_last_q1 && !fib_u_ge_v_redundant(b_step, s) {
                uge_slot[s] = Some(n_uge_need);
                n_uge_need += 1;
            }
        }
        let last_is_q1 = m_lim > 0 && fib_e_bits(b_step, m_lim - 1) == 1;
        let n_vnz_hist = if last_is_q1 { m_lim.saturating_sub(1) } else { m_lim };
        let n_qnz_hist = if last_is_q1 { m_lim.saturating_sub(1) } else { m_lim };
        let keep_vnz = n_vnz_hist > 0 && q_cap.saturating_sub(b.live as usize) >= n_vnz_hist + w.saturating_sub(4).max(1);
        let v_nz_hist = if keep_vnz { b.alloc_n(n_vnz_hist) } else { vec![] };
        let keep_uge = n_uge_need > 0 && q_cap.saturating_sub(b.live as usize) >= n_uge_need + w.saturating_sub(4).max(1);
        let u_ge_hist = if keep_uge { b.alloc_n(n_uge_need) } else { vec![] };
        let keep_qnz = n_qnz_hist > 0 && q_cap.saturating_sub(b.live as usize) >= n_qnz_hist + (w + 4);
        let q_nz_hist = if keep_qnz { b.alloc_n(n_qnz_hist) } else { vec![] };

        let p1_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
        let mut p1_pool = pool.to_vec();
        p1_pool.extend_from_slice(&p1_extra);

        let run_p1 = |b: &mut B, base_p1_pool: &[QubitId]| {
            b.cx(step0_ok, d_p[0]);

            for s in 0..m_lim {
                let qs_w = fib_e_bits(b_step, s);
                let q_sl: &[QubitId] = if direct_q0 && s == 0 {
                    &b_p[..qs_w]
                } else if direct_q1 && s == 1 {
                    &a_p[..qs_w]
                } else if p1_use_qh {
                    &q_hist_p1[s]
                } else {
                    &q_tmp[..qs_w]
                };
                let mut free_pad: Vec<QubitId> = Vec::with_capacity(e_fib + m_lim + n_vnz_hist + n_uge_need + n_qnz_hist + 2 * b_step);
                if p1_use_qh {
                    for qh in &q_hist_p1[s + 1..] { free_pad.extend_from_slice(qh); }
                } else {
                    free_pad.extend_from_slice(&q_tmp[qs_w..]);
                }
                free_pad.extend_from_slice(&ok[s + 1..]);
                if keep_vnz && s + 1 < v_nz_hist.len() {
                    free_pad.extend_from_slice(&v_nz_hist[s + 1..]);
                }
                if keep_uge {
                    for k in s + 1..m_lim {
                        if let Some(idx) = uge_slot[k] { free_pad.push(u_ge_hist[idx]); }
                    }
                }
                if keep_qnz && s + 1 < q_nz_hist.len() {
                    free_pad.extend_from_slice(&q_nz_hist[s + 1..]);
                }
                let mat_pad_len = free_pad.len();
                    // Strictly internal zeroed scratch at s == 0, 1 (credit: t3j 055bc05):
                if s == 0 {
                    if !direct_q0 {
                        free_pad.extend_from_slice(&b_p);
                    } else if qs_w < b_step {
                        free_pad.extend_from_slice(&b_p[qs_w..]);
                    }
                    free_pad.extend_from_slice(&d_p[1..]);
                    if emit_cp {
                        free_pad.extend_from_slice(&a_p);
                        free_pad.extend_from_slice(&c_p);
                    }
                } else if s == 1 {
                    if !direct_q0 {
                        free_pad.extend_from_slice(&b_p[1..]);
                    }
                    if emit_cp {
                        if direct_q1 && qs_w < b_step {
                            free_pad.extend_from_slice(&a_p[qs_w..]);
                        }
                        free_pad.extend_from_slice(&c_p[1..]);
                    }
                }
                let mat_pad = &free_pad[..mat_pad_len];
                let mut m_pool = Vec::with_capacity(base_p1_pool.len() + mat_pad.len());
                m_pool.extend_from_slice(base_p1_pool);
                m_pool.extend_from_slice(mat_pad);

                let mut s_pool = Vec::with_capacity(base_p1_pool.len() + free_pad.len());
                s_pool.extend_from_slice(base_p1_pool);
                s_pool.extend_from_slice(&free_pad);
                let pool = &s_pool;
                let use_nr_s = pool.len() >= qs_w;
                let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
                let wu = if s == 0 { w } else { w - fib_v_drop(s - 1) };
                let wv = w - fib_v_drop(s);

                if s + 1 == m_lim && qs_w == 1 {
                    nz_probe_pool(b, &v_reg[..wv], v_nz, None, pool, p_reg);
                    b.and_c(prev_ok, v_nz, g_run);
                    ge_probe_pool(b, &u_reg[..wu], &v_reg[..wv], q_sl[0], Some(g_run), c0, pool, p_reg);
                    if wv < w {
                        ge_probe_pool(b, &u_reg[1..wu], &v_reg[..wv], u_ge_v, Some(q_sl[0]), c0, pool, p_reg);
                    } else {
                        b.x(v_reg[w - 1]);
                        b.and_c(q_sl[0], v_reg[w - 1], tmp);
                        b.x(v_reg[w - 1]);
                        ge_probe_pool(b, &u_reg[1..], &v_reg[..w - 1], u_ge_v, Some(tmp), c0, pool, p_reg);
                    }
                    add_uncontrolled_tail(b, false, &th_ext[..ti_hi_bits], th_cur, &th_ext[ti_hi_bits..], c0, h, pool, p_reg);
                    let mut ctrls = Vec::with_capacity(2 + th_ovf.len());
                    ctrls.push(q_sl[0]);
                    b.x(u_ge_v); ctrls.push(u_ge_v);
                    for &q in &th_ovf { b.x(q); ctrls.push(q); }
                    mcx_pool(b, &ctrls, ok[s], pool, p_reg);
                    for &q in &th_ovf { b.x(q); }
                    b.x(u_ge_v);

                    cadd_fast(b, ok[s], &b_p, &d_p, b_step, c0, h, &m_pool, p_reg);
                    if emit_cp {
                        if s == 0 {
                            b.cx(ok[0], c_p[0]);
                        } else {
                            cadd_fast(b, ok[s], &a_p, &c_p, b_step, c0, h, &m_pool, p_reg);
                        }
                    }
                    cswap_regs(b, ok[s], &b_p, &d_p);
                    if emit_cp && s > 0 { cswap_regs(b, ok[s], &a_p, &c_p); }
                    b.cx(ok[s], m_par_p);
                    continue;
                }

                let v_nz_q = if keep_vnz { v_nz_hist[s] } else { v_nz };
                let need_uge = uge_slot[s].is_some();
                let uge_q = if let Some(idx) = uge_slot[s] {
                    if keep_uge { u_ge_hist[idx] } else { u_ge_v }
                } else {
                    u_ge_v
                };
                let qnz_q = if keep_qnz { q_nz_hist[s] } else { tmp };

                if p1_use_qh && use_nr_s {
                    let mut div_pad_u = Vec::with_capacity(free_pad.len() + 4);
                    div_pad_u.extend_from_slice(&free_pad);
                    div_pad_u.push(g_run);
                    div_pad_u.push(v_nz_q);
                    div_pad_u.push(qnz_q);
                    if need_uge || !keep_uge {
                        div_pad_u.push(uge_q);
                    }
                    let mut th_pool = Vec::with_capacity(base_p1_pool.len() + div_pad_u.len());
                    th_pool.extend_from_slice(base_p1_pool);
                    th_pool.extend_from_slice(&div_pad_u);
                    div_rem_nr_with_pad(b, &u_reg[..wu], &v_reg[..wu], q_sl, None, c0, h, base_p1_pool, p_reg, &div_pad_u);
                    add_prod_signed(b, &th_ext, th_cur, q_sl, false, c0, h, &th_pool, p_reg);
                    nz_probe_pool(b, &v_reg[..wv], v_nz_q, None, pool, p_reg);
                    b.and_c(prev_ok, v_nz_q, g_run);
                } else {
                    nz_probe_pool(b, &v_reg[..wv], v_nz_q, None, pool, p_reg);
                    b.and_c(prev_ok, v_nz_q, g_run);

                    if use_nr_s {
                        div_rem_nr_with_pad(b, &u_reg[..wu], &v_reg[..wu], q_sl, Some(g_run), c0, h, base_p1_pool, p_reg, &free_pad);
                    } else {
                        div_rem_fixed(b, &u_reg[..wu], &v_reg[..wu], q_sl, Some(g_run), c0, h, pool, p_reg);
                    }
                    add_prod_signed(b, &th_ext, th_cur, q_sl, false, c0, h, pool, p_reg);
                }
                if need_uge {
                    ge_probe_pool(b, &u_reg[..wu], &v_reg[..wv], uge_q, None, c0, pool, p_reg);
                }
                nz_probe_pool(b, q_sl, qnz_q, None, pool, p_reg);
                let mut ctrls = Vec::with_capacity(3 + th_ovf.len());
                ctrls.push(g_run);
                if need_uge { b.x(uge_q); ctrls.push(uge_q); }
                ctrls.push(qnz_q);
                for &q in &th_ovf { b.x(q); ctrls.push(q); }
                mcx_pool(b, &ctrls, ok[s], pool, p_reg);
                for &q in &th_ovf { b.x(q); }
                if need_uge { b.x(uge_q); }
                if !keep_qnz {
                    nz_probe_pool(b, q_sl, qnz_q, None, pool, p_reg);
                }
                if need_uge && !keep_uge {
                    ge_probe_pool(b, &u_reg[..wu], &v_reg[..wv], uge_q, None, c0, pool, p_reg);
                }

                if !p1_use_qh {
                    b.x(ok[s]);
                    b.and_c(g_run, ok[s], g_undo);
                    b.x(ok[s]);
                    if qs_w >= 3 && pool.len() >= qs_w + 3 {
                        let gq = &pool[..qs_w];
                        let p_sub = &pool[qs_w..];
                        for i in 0..qs_w { b.and_c(g_undo, q_sl[i], gq[i]); }
                        add_prod_signed(b, &th_ext, th_cur, gq, true, c0, h, p_sub, p_reg);
                        for i in (0..qs_w).rev() { b.and_u(g_undo, q_sl[i], gq[i]); }
                    } else {
                        for (k, &qk) in q_sl.iter().enumerate() {
                            if k < th_ext.len() {
                                let nm = th_cur.len().min(th_ext.len() - k);
                                b.and_c(g_undo, qk, tmp);
                                csub_fast(b, tmp, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, pool, p_reg);
                                b.and_u(g_undo, qk, tmp);
                            }
                        }
                    }
                    if use_nr_s {
                        div_rem_nr_inv_with_pad(b, &u_reg[..wu], &v_reg[..wu], q_sl, Some(g_undo), c0, h, base_p1_pool, p_reg, &free_pad);
                    } else {
                        div_rem_inv(b, &u_reg[..wu], &v_reg[..wu], q_sl, Some(g_undo), c0, h, pool, p_reg);
                    }
                    b.x(ok[s]);
                    b.and_u(g_run, ok[s], g_undo);
                    b.x(ok[s]);
                }

                b.and_u(prev_ok, v_nz_q, g_run);
                if !keep_vnz {
                    nz_probe_pool(b, &v_reg[..wv], v_nz_q, None, pool, p_reg);
                }

                if p1_use_qh {
                    if s == 0 {
                        if !direct_q0 {
                            for i in 0..q_sl.len().min(b_step) { b.ccx(ok[0], q_sl[i], b_p[i]); }
                        }
                    } else if m_pool.len() >= qs_w + 1 {
                        let q_ok = &m_pool[..qs_w];
                        let p_r = &m_pool[qs_w..];
                        for i in 0..qs_w { b.and_c(ok[s], q_sl[i], q_ok[i]); }
                        add_prod_signed(b, &b_p, &d_p, q_ok, false, c0, h, p_r, p_reg);
                        if emit_cp {
                            if s == 1 {
                                if !direct_q1 {
                                    for i in 0..qs_w.min(b_step) { b.cx(q_ok[i], a_p[i]); }
                                }
                            } else {
                                add_prod_signed(b, &a_p, &c_p, q_ok, false, c0, h, p_r, p_reg);
                            }
                        }
                        for i in (0..qs_w).rev() { b.and_u(ok[s], q_sl[i], q_ok[i]); }
                    } else {
                        for (k, &qk) in q_sl.iter().enumerate() {
                            b.and_c(ok[s], qk, tmp);
                            if k < b_step {
                                cadd_fast(b, tmp, &b_p[k..], &d_p[..(b_step - k)], b_step - k, c0, h, &m_pool, p_reg);
                                if emit_cp {
                                    if s == 1 {
                                        if !direct_q1 {
                                            b.cx(tmp, a_p[k]);
                                        }
                                    } else {
                                        cadd_fast(b, tmp, &a_p[k..], &c_p[..(b_step - k)], b_step - k, c0, h, &m_pool, p_reg);
                                    }
                                }
                            }
                            b.and_u(ok[s], qk, tmp);
                        }
                    }
                } else if s == 0 {
                    cswap_regs(b, ok[0], &b_p, q_sl);
                } else if s == 1 {
                    let mut d_ctrls = Vec::with_capacity(b_step);
                    d_ctrls.push(ok[1]);
                    for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                    mcx_pool(b, &d_ctrls, tmp, &m_pool, p_reg);
                    for &q in &d_p[1..] { b.x(q); }
                    b.cx(tmp, b_p[0]);
                    if use_nr_s {
                        div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, base_p1_pool, p_reg, mat_pad);
                    } else {
                        div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, &m_pool, p_reg);
                    }
                    add_const_1_pool(b, &b_p, Some(tmp), false, &m_pool, p_reg);
                    let mut d_ctrls2 = Vec::with_capacity(b_step);
                    d_ctrls2.push(ok[1]);
                    for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                    mcx_pool(b, &d_ctrls2, tmp, &m_pool, p_reg);
                    for &q in &d_p[1..] { b.x(q); }
                } else {
                    if use_nr_s {
                        div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, base_p1_pool, p_reg, mat_pad);
                    } else {
                        div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, &m_pool, p_reg);
                    }
                }

                cswap_regs(b, ok[s], &u_reg[..wv], &v_reg[..wv]);
                cswap_regs(b, ok[s], th_prev, th_cur);
                cswap_regs(b, ok[s], &b_p, &d_p);
                if emit_cp {
                    if s == 0 {
                        b.cx(ok[0], c_p[0]);
                    } else {
                        cswap_regs(b, ok[s], &a_p, &c_p);
                    }
                }
                b.cx(ok[s], m_par_p);
            }
        };

        b.begin();
        run_p1(b, &p1_pool);
        let part1 = b.end();
        b.play(&part1, false);
        for i in 0..b_step {
            if direct_q0 {
                b.ccx(ok[0], b_p[i], a_col[i]);
            } else {
                b.cx(b_p[i], a_col[i]);
            }
            b.cx(d_p[i], c_col[i]);
        }
        if emit_cp {
            let cp_dst = c_p_col.unwrap();
            for i in 0..b_step { b.cx(c_p[i], cp_dst[i]); }
        }
        b.cx(m_par_p, m_par_col);
        b.cx(step0_ok, m_par_col);
        b.play(&part1, true);

        b.free_n(&p1_extra);
        b.free_n(&q_nz_hist);
        b.free_n(&u_ge_hist);
        b.free_n(&v_nz_hist);
        b.free_n(&c_p);
        b.free_n(&a_p);
        b.free_n(&th_ovf);
        b.free_n(&y_ovf_p1);
        b.free(tmp);
        b.free(g_undo);
        b.free(g_run);
        b.free(v_nz);
        b.free_n(&q_tmp);
        for qh in q_hist_p1.iter().rev() { b.free_n(qh); }
        b.free_n(&ok);
        b.free(m_par_p);
        b.free_n(&d_p);
        b.free_n(&b_p);
        emit_cp
    };

    // === PASS 2: Compute (a_pl_col, b_pl_col) guided by (a_col, c_col) ===
    // Prepare dw_local BEFORE alloc(a_pl_col, b_pl_col), keeping (d_top, tj_top) rotated across Pass 2 when hoisted!
    let dw_local = {
        let d = b.alloc_n(w + guard);
        let lzr_loc = if hoist_lzr { vec![] } else { b.alloc_n(lzr_w) };
        let lzt_loc = if hoist_lzt || lzt_w == 0 { vec![] } else { b.alloc_n(lzt_w) };
        let lzr_sl: &[QubitId] = if hoist_lzr { &lzr_hoist } else { &lzr_loc };
        let lzt_sl: &[QubitId] = if hoist_lzt { &lzt_hoist } else { &lzt_loc };
        let tmp = if !hoist_lzr || (!hoist_lzt && lzt_w > 0) { Some(b.alloc()) } else { None };
        let p_uv = b.alloc_n(extra_pool(b, q_cap, 0, w + guard + 8));
        if !hoist_lzr || (!hoist_lzt && lzt_w > 0) {
            let mut p_lz = Vec::with_capacity(p_uv.len() + d.len());
            p_lz.extend_from_slice(&p_uv);
            p_lz.extend_from_slice(&d);
            if !hoist_lzr {
                clz_probe_pool(b, r_top, lzr_sl, lzr_max, Some(step0_ok), tmp.unwrap(), &p_lz, &dirty_pl);
            }
            if !hoist_lzt && lzt_w > 0 {
                clz_probe_pool(b, tj_top, lzt_sl, lzt_max, Some(step0_ok), tmp.unwrap(), &p_lz, &dirty_pl);
            }
        }
        if st > 1 { barrel_rot(b, tj_top, lzt_sl, false); }
        barrel_rot(b, d_top, lzr_sl, false);
        emit_dw_core(b, &d, &p_uv);
        if !hoist_lzr { barrel_rot(b, d_top, lzr_sl, true); }
        if !hoist_lzt && st > 1 { barrel_rot(b, tj_top, lzt_sl, true); }
        if !hoist_lzt && lzt_w > 0 {
            clz_probe_pool(b, tj_top, lzt_sl, lzt_max, Some(step0_ok), tmp.unwrap(), &p_uv, &dirty_pl);
        }
        if !hoist_lzr {
            clz_probe_pool(b, r_top, lzr_sl, lzr_max, Some(step0_ok), tmp.unwrap(), &p_uv, &dirty_pl);
        }
        b.free_n(&p_uv);
        if let Some(t) = tmp { b.free(t); }
        b.free_n(&lzt_loc);
        b.free_n(&lzr_loc);
        d
    };
    let dw_reg: &[QubitId] = &dw_local[guard..];
    let a_pl_col = b.alloc_n(b_step);
    let b_pl_col = b.alloc_n(b_step);
    if b_step == 2 && m_lim == 3 {
        // Exact 7-case decoded B=2 Pass 2: ZERO u//v division, ZERO b_p/d_p/q_tmp/a_pl/b_pl -> -10 Q & ~15k T/col!

        let ok0 = b.alloc();
        let ok1 = b.alloc();
        let ok2 = b.alloc();
        let q0_2 = b.alloc();
        let e0 = b.alloc_n(2);
        let e1 = b.alloc_n(2);
        let e2 = b.alloc();
        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(3));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);
        let pool = &p2_pool;

        let run_p2 = |b: &mut B, lp: &[QubitId]| {
            // ok0 = [a_col != 0] = !( !a0 & !a1 )
            b.x(a_col[0]); b.x(a_col[1]);
            b.and_c(a_col[0], a_col[1], ok0);
            b.x(ok0);
            b.x(a_col[0]); b.x(a_col[1]);
            // ok1 = a1 ^ (a0 & m_par_col), ok2 = a1 & !m_par_col, q0_2 = a1 & m_par_col
            b.and_c(a_col[0], m_par_col, ok1);
            b.cx(a_col[1], ok1);
            b.x(m_par_col);
            b.and_c(a_col[1], m_par_col, ok2);
            b.x(m_par_col);
            b.and_c(a_col[1], m_par_col, q0_2);

            // Step 0: e0 = dw // v (V11-3a ungated zero-tail None! e1 + e2 are |0> -> +3 clean wires!)
            let mut p2_e0 = lp.to_vec();
            p2_e0.extend_from_slice(&e1);
            p2_e0.push(e2);
            div_rem_nr(b, dw_reg, &v_reg, &e0, None, c0, h, &p2_e0, p_reg);

            // Compute v1 = u - q0 * v in u_reg (q0 = 1 if ok1 ^ q0_2, q0 = 2 if q0_2)
            b.cx(q0_2, ok1);
            csub_fast(b, ok1, &u_reg, &v_reg, w, c0, h, &p2_e0, p_reg);
            b.cx(q0_2, ok1);
            csub_fast(b, q0_2, &u_reg[1..], &v_reg[..w - 1], w - 1, c0, h, &p2_e0, p_reg);

            // Step 1: e1 = dw // v1 (V11-3a ungated zero-tail None! eliminates al=w > dl=w-1 inc_mixed!)
            let mut p2_e1 = lp.to_vec();
            p2_e1.push(e2);
            div_rem_nr(b, dw_reg, &u_reg[..w - 1], &e1, None, c0, h, &p2_e1, p_reg);

            // Step 2 (case 7 only, ok2 == 1): v2 = v - v1 in v_reg, e2 = [dw >= v2] (dw, v2 < 2^{w-1}!)
            csub_fast(b, ok2, &v_reg, &u_reg[..w - 1], w, c0, h, lp, p_reg);
            ge_probe_pool(b, &dw_reg[..w - 1], &v_reg[..w - 1], e2, Some(ok2), c0, lp, p_reg);
        };

        b.begin();
        run_p2(b, pool);
        let part2 = b.end();
        b.play(&part2, false);

        // Copy b_pl_col = ok1 ? (e0 + ok2 * e1[0]) : 0
        b.ccx(ok1, e0[0], b_pl_col[0]);
        b.ccx(ok1, e0[1], b_pl_col[1]);
        b.and_c(ok2, e1[0], pool[0]);
        b.ccx(pool[0], b_pl_col[0], b_pl_col[1]);
        b.cx(pool[0], b_pl_col[0]);
        b.and_u(ok2, e1[0], pool[0]);

        // Copy a_pl_col = (dbl ? 2*e0 : e0) + e1 + e2 (mod 4), where dbl = ok2 ^ (a0 & c0 & c1 & m_par_col)
        b.and_c(a_col[0], m_par_col, pool[1]);
        b.and_c(c_col[0], c_col[1], pool[2]);
        b.and_c(pool[1], pool[2], pool[0]);
        b.cx(ok2, pool[0]);
        b.ccx(ok0, e0[0], a_pl_col[0]);
        b.ccx(ok0, e0[1], a_pl_col[1]);
        b.ccx(pool[0], e0[0], a_pl_col[0]);
        b.ccx(pool[0], e0[0], a_pl_col[1]);
        b.cx(ok2, pool[0]);
        b.and_u(pool[1], pool[2], pool[0]);
        b.and_u(c_col[0], c_col[1], pool[2]);
        b.and_u(a_col[0], m_par_col, pool[1]);
        cadd_fast(b, ok1, &a_pl_col, &e1, 2, c0, h, pool, p_reg);
        b.ccx(e2, a_pl_col[0], a_pl_col[1]);
        b.cx(e2, a_pl_col[0]);

        b.play(&part2, true);

        b.free_n(&p2_extra);
        b.free(e2);
        b.free_n(&e1);
        b.free_n(&e0);
        b.free(q0_2);
        b.free(ok2);
        b.free(ok1);
        b.free(ok0);

    } else if b_step == 3 && m_lim == 4 {
        // Exact 37-state decoded B=3 Pass 2: ZERO u//v division, ZERO b_p/d_p/q_tmp/a_pl/b_pl, ungated e0/e1/e2 & ZERO ok0/ok1!

        let ok2 = b.alloc();
        let ok3 = b.alloc();
        let e0 = b.alloc_n(3);
        let e1 = b.alloc_n(3);
        let e2 = b.alloc_n(2);
        let e3 = b.alloc();
        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(2));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);
        let pool = &p2_pool;

        let inp: [QubitId; 7] = [
            a_col[0], a_col[1], a_col[2], c_col[0], c_col[1], c_col[2], m_par_col,
        ];
        let xor_esop = |b: &mut B, target: QubitId, terms: &[&[(usize, bool)]], lp: &[QubitId]| {
            for &lits in terms {
                if lits.is_empty() {
                    b.x(target);
                    continue;
                }
                let mut ctrls = Vec::with_capacity(lits.len());
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                    ctrls.push(inp[idx]);
                }
                mcx_pool(b, &ctrls, target, lp, p_reg);
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                }
            }
        };

        // Verified exact ESOP decoders across all 37 reachable B=3 states (0=a0..2=a2, 3=c0..5=c2, 6=mp):
        const T_OK3: &[&[(usize, bool)]] = &[
            &[(1, false), (2, true), (3, true), (4, true), (6, true)],
            &[(0, true), (1, true), (3, true), (4, false), (6, true)],
        ];
        const T_Q2_2: &[&[(usize, bool)]] = &[&[(0, true), (2, true), (3, true), (6, true)]];
        const T_Q0_0: &[&[(usize, bool)]] = &[
            &[(0, true), (6, true)],
            &[(0, false), (3, true), (6, false)],
            &[(0, true), (1, true), (6, false)],
            &[(2, true), (3, false), (6, false)],
            &[(0, false), (1, false), (4, true), (6, true)],
            &[(0, true), (1, true), (3, true), (4, false), (6, false)],
        ];
        const T_Q0_1: &[&[(usize, bool)]] = &[
            &[(1, true), (6, true)],
            &[(0, true), (1, true), (3, true), (4, false)],
            &[(1, false), (2, true), (3, true), (4, true), (6, false)],
        ];
        const T_Q0_2: &[&[(usize, bool)]] = &[
            &[(2, true), (6, true)],
            &[(1, false), (2, true), (3, true), (4, true), (6, true)],
        ];
        const T_Q1_0: &[&[(usize, bool)]] = &[
            &[(0, false), (3, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false)],
            &[(0, true), (2, true), (3, true), (6, true)],
        ];
        const T_Q1_1: &[&[(usize, bool)]] = &[
            &[(0, true), (1, true), (6, false)],
            &[(2, true), (4, false), (6, false)],
            &[(0, false), (1, false), (4, true), (6, true)],
            &[(0, true), (2, true), (3, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false), (6, false)],
        ];
        const T_Q1_2: &[&[(usize, bool)]] = &[
            &[(2, true), (6, false)],
            &[(1, false), (2, true), (3, true), (6, false)],
        ];
        const T_CA0_0: &[&[(usize, bool)]] = &[
            &[(6, true)],
            &[(0, false), (3, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false)],
            &[(4, false), (5, false), (6, true)],
        ];
        const T_CA0_1: &[&[(usize, bool)]] = &[
            &[(0, true), (2, true), (3, true)],
            &[(0, true), (1, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false)],
            &[(2, true), (4, false)],
            &[(0, false), (1, false), (2, true), (6, true)],
        ];
        const T_CB0_0: &[&[(usize, bool)]] = &[
            &[(0, true)],
            &[(3, true), (4, true), (6, true)],
            &[(1, true), (3, true), (4, false), (6, false)],
            &[(1, false), (3, true), (4, false), (5, true), (6, true)],
        ];
        const T_CB0_1: &[&[(usize, bool)]] = &[
            &[(1, true)],
            &[(3, false), (4, false), (6, true)],
            &[(3, true), (4, true), (5, false), (6, true)],
            &[(3, true), (4, true), (5, true), (6, false)],
            &[(1, true), (2, true)],
            &[(1, false), (2, false), (3, true), (4, true), (5, true)],
        ];
        const T_CB0_2: &[&[(usize, bool)]] = &[
            &[(1, false), (3, true), (5, true), (6, true)],
            &[(1, true), (4, true), (5, true), (6, false)],
            &[(2, true), (4, false)],
            &[(2, true), (3, false)],
            &[(3, false), (4, true), (5, true), (6, true)],
        ];
        const T_CB1_0: &[&[(usize, bool)]] = &[
            &[(5, true)],
            &[(1, false), (2, false), (5, true), (6, false)],
            &[(4, true), (5, false), (6, true)],
            &[(1, true), (5, false), (6, false)],
            &[(0, false), (1, false), (4, true), (6, true)],
            &[(0, false), (1, true), (4, false), (6, false)],
            &[(0, true), (1, true), (4, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false), (6, true)],
        ];
        const T_CB1_1: &[&[(usize, bool)]] = &[
            &[(0, false), (2, false), (5, true), (6, false)],
            &[(1, false), (2, true), (3, true), (4, true), (6, true)],
            &[(0, true), (1, true), (4, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false), (6, true)],
        ];

        let run_p2 = |b: &mut B, lp: &[QubitId]| {
            let mut p2_e0 = Vec::with_capacity(lp.len() + 6);
            p2_e0.extend_from_slice(lp);
            p2_e0.extend_from_slice(&e1);
            p2_e0.extend_from_slice(&e2);
            p2_e0.push(e3);
            let mut p2_e1 = Vec::with_capacity(lp.len() + 3);
            p2_e1.extend_from_slice(lp);
            p2_e1.extend_from_slice(&e2);
            p2_e1.push(e3);
            let mut p2_e2 = Vec::with_capacity(lp.len() + 1);
            p2_e2.extend_from_slice(lp);
            p2_e2.push(e3);

            // ok3 = T_OK3, ok2 = ok3 ^ (!mp & (a1 | a2)) (ok0/ok1 deleted — e0/e1/e2 run ungated zero-tail None!)
            xor_esop(b, ok3, T_OK3, &p2_e0);
            b.cx(ok3, ok2);
            b.x(m_par_col);
            b.cx(m_par_col, ok2);
            b.x(a_col[1]); b.x(a_col[2]);
            mcx_pool(b, &[m_par_col, a_col[1], a_col[2]], ok2, &p2_e0, p_reg);
            b.x(a_col[1]); b.x(a_col[2]);
            b.x(m_par_col);

            // Step 0: e0 = dw // v (ungated zero-tail None! All T_CA0/T_CB0 == 0 on m==0!), then v1 = u - q0 * v in u_reg
            div_rem_nr(b, dw_reg, &v_reg, &e0, None, c0, h, &p2_e0, p_reg);
            xor_esop(b, e1[0], T_Q0_0, &p2_e1);
            xor_esop(b, e1[1], T_Q0_1, &p2_e1);
            xor_esop(b, e1[2], T_Q0_2, &p2_e1);
            add_prod_signed(b, &u_reg, &v_reg, &e1, true, c0, h, &p2_e1, p_reg);
            xor_esop(b, e1[2], T_Q0_2, &p2_e1);
            xor_esop(b, e1[1], T_Q0_1, &p2_e1);
            xor_esop(b, e1[0], T_Q0_0, &p2_e1);

            // Step 1: e1 = dw // v1 (ungated zero-tail None! All T_CB1 == 0 on m<=1, q2_2 gated by ok2!), then v2 = v - q1 * v1
            div_rem_nr(b, dw_reg, &u_reg[..w - 1], &e1, None, c0, h, &p2_e1, p_reg);
            let q1_buf = [e2[0], e2[1], e3];
            xor_esop(b, q1_buf[0], T_Q1_0, lp);
            xor_esop(b, q1_buf[1], T_Q1_1, lp);
            xor_esop(b, q1_buf[2], T_Q1_2, lp);
            add_prod_signed(b, &v_reg, &u_reg[..w - 1], &q1_buf, true, c0, h, lp, p_reg);
            xor_esop(b, q1_buf[2], T_Q1_2, lp);
            xor_esop(b, q1_buf[1], T_Q1_1, lp);
            xor_esop(b, q1_buf[0], T_Q1_0, lp);

            // Step 2: e2 = dw // v2 (ungated zero-tail None; dw, v2 < 2^{w-1}!), then v3 = v1 - q2 * v2 in u_reg (q2 in {1, 2} when ok3==1; reuse idle e3!)
            div_rem_nr(b, &dw_reg[..w - 1], &v_reg[..w - 1], &e2, None, c0, h, &p2_e2, p_reg);
            xor_esop(b, e3, T_Q2_2, lp);
            csub_fast(b, e3, &u_reg[1..], &v_reg[..w - 1], w - 1, c0, h, lp, p_reg);
            b.cx(e3, ok3);
            csub_fast(b, ok3, &u_reg[..w - 1], &v_reg[..w - 1], w - 1, c0, h, lp, p_reg);
            b.cx(e3, ok3);
            xor_esop(b, e3, T_Q2_2, lp);

            // Step 3 (m==4 only, ok3 == 1): e3 = [dw >= v3] (dw < 2^{w-1}, v3 < 2^{w-2}!)
            ge_probe_pool(b, &dw_reg[..w - 1], &u_reg[..w - 2], e3, Some(ok3), c0, lp, p_reg);
        };

        b.begin();
        run_p2(b, pool);
        let part2 = b.end();
        b.play(&part2, false);

        // Accumulate b_pl_col = (cA0 * e0 + ok2 * (1 + q2_is_2) * e1 + ok3 * e2) mod 8
        cadd_fast(b, ok3, &b_pl_col, &e2, 3, c0, h, pool, p_reg);
        {
            let q2_raw = pool[0];
            let q2_g = pool[1];
            let p_rem = &pool[2..];
            xor_esop(b, q2_raw, T_Q2_2, &pool[1..]);
            b.and_c(ok2, q2_raw, q2_g);
            b.cx(q2_g, ok2);
            cadd_fast(b, ok2, &b_pl_col, &e1, 3, c0, h, p_rem, p_reg);
            cadd_fast(b, q2_g, &b_pl_col[1..3], &e1[..2], 2, c0, h, p_rem, p_reg);
            b.cx(q2_g, ok2);
            b.and_u(ok2, q2_raw, q2_g);
            xor_esop(b, q2_raw, T_Q2_2, &pool[1..]);
        }
        {
            let bit_q = pool[0];
            let p_rem = &pool[1..];
            for (k, terms) in [T_CA0_0, T_CA0_1, T_Q1_2].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &b_pl_col[k..], &e0[..3 - k], 3 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
        }

        // Accumulate a_pl_col = (cB0 * e0 + cB1 * e1 + ok2 * e2 + e3) mod 8 (e3==0 when !ok3!)
        cadd_fast(b, ok2, &a_pl_col, &e2, 3, c0, h, pool, p_reg);
        add_const_1_pool(b, &a_pl_col, Some(e3), false, pool, p_reg);
        {
            let bit_q = pool[0];
            let p_rem = &pool[1..];
            for (k, terms) in [T_CB1_0, T_CB1_1].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &a_pl_col[k..], &e1[..3 - k], 3 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            for (k, terms) in [T_CB0_0, T_CB0_1, T_CB0_2].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &a_pl_col[k..], &e0[..3 - k], 3 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
        }

        b.play(&part2, true);

        b.free_n(&p2_extra);
        b.free(e3);
        b.free_n(&e2);
        b.free_n(&e1);
        b.free_n(&e0);
        b.free(ok3);
        b.free(ok2);

    } else if b_step == 4 && m_lim == 6 {
        // Exact 145-state decoded B=4 Pass 2: ZERO u//v division, ZERO b_p/d_p/q_tmp/a_pl/b_pl,
        // and Step 4+5 (e4, e5) separated from QROM(e0..e3) -> +3 Q QROM pool & -1 Q peak!
        let ok_cur = b.alloc();
        let e0 = b.alloc_n(4);
        let e1 = b.alloc_n(4);
        let e2 = b.alloc_n(3);
        let e3 = b.alloc_n(3);
        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(3));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);
        let pool = &p2_pool;

        let inp: [QubitId; 9] = [
            a_col[0], a_col[1], a_col[2], a_col[3], c_col[0], c_col[1], c_col[2], c_col[3], m_par_col,
        ];
        let xor_esop = |b: &mut B, target: QubitId, terms: &[&[(usize, bool)]], lp: &[QubitId]| {
            for &lits in terms {
                if lits.is_empty() {
                    b.x(target);
                    continue;
                }
                let mut ctrls = Vec::with_capacity(lits.len());
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                    ctrls.push(inp[idx]);
                }
                mcx_pool(b, &ctrls, target, lp, p_reg);
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                }
            }
        };

        // Exhaustively verified exact ESOP decoders across all 145 reachable B=4 states (0..3=a, 4..7=c, 8=mp):
        const T_OK2: &[&[(usize, bool)]] = &[
            &[(8, false)],
            &[(3, true), (8, true)],
            &[(0, true), (2, true), (7, true), (8, true)],
            &[(1, false), (2, false), (3, false), (8, false)],
            &[(1, false), (3, true), (6, false), (8, true)],
            &[(1, true), (2, true), (7, false), (8, true)],
            &[(1, true), (3, false), (4, false), (8, true)],
            &[(2, true), (3, true), (5, false), (8, true)],
            &[(2, true), (4, true), (5, true), (8, true)],
            &[(0, true), (1, true), (5, true), (6, false), (8, true)],
            &[(1, true), (4, false), (5, false), (6, true), (8, true)],
            &[(3, true), (4, true), (5, true), (6, false), (8, true)],
            &[(0, true), (1, true), (4, true), (5, false), (7, false), (8, true)],
        ];
        const T_OK3: &[&[(usize, bool)]] = &[
            &[(2, true), (8, true)],
            &[(3, true), (8, true)],
            &[(2, true), (3, true), (5, false)],
            &[(3, true), (5, false), (6, false)],
            &[(0, false), (1, false), (3, true), (8, false)],
            &[(0, false), (2, true), (7, true), (8, true)],
            &[(1, false), (2, true), (4, false), (8, false)],
            &[(1, false), (2, true), (7, false), (8, true)],
            &[(1, true), (3, true), (6, false), (8, true)],
            &[(1, true), (4, false), (5, false), (8, true)],
            &[(2, true), (4, false), (6, true), (8, false)],
            &[(2, true), (4, true), (5, true), (8, true)],
            &[(3, true), (4, false), (6, false), (8, true)],
            &[(0, true), (1, true), (4, true), (5, true), (6, false)],
            &[(1, true), (3, false), (4, false), (6, true), (8, true)],
            &[(2, false), (3, true), (5, true), (6, true), (8, false)],
            &[(0, true), (1, true), (2, false), (4, true), (6, false), (8, false)],
            &[(0, true), (1, true), (4, true), (5, false), (7, false), (8, true)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
        ];
        const T_OK4: &[&[(usize, bool)]] = &[
            &[(1, false), (2, true), (4, false), (8, false)],
            &[(2, true), (4, false), (6, true), (8, false)],
            &[(0, false), (1, false), (2, false), (5, false), (6, true)],
            &[(0, false), (1, false), (2, false), (5, true), (8, false)],
            &[(2, false), (3, true), (5, true), (6, true), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, true), (6, false), (8, false)],
        ];
        const T_OK5: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false), (2, false), (5, false), (6, true), (8, true)],
        ];
        const T_Q0_0: &[&[(usize, bool)]] = &[
            &[],
            &[(0, false), (8, true)],
            &[(2, true), (3, true), (4, false)],
            &[(0, true), (1, false), (6, true), (8, false)],
            &[(0, true), (2, false), (7, true), (8, false)],
            &[(0, true), (4, true), (5, false), (8, false)],
            &[(1, false), (2, true), (4, false), (8, true)],
            &[(1, false), (4, false), (7, false), (8, false)],
            &[(2, true), (4, false), (6, true), (8, true)],
            &[(0, false), (1, false), (5, true), (6, true), (8, true)],
            &[(0, false), (2, false), (3, true), (5, false), (6, true)],
            &[(0, false), (2, true), (5, true), (6, false), (8, true)],
            &[(1, true), (2, false), (3, true), (6, true), (8, false)],
            &[(2, false), (4, false), (5, true), (6, false), (8, false)],
            &[(3, true), (4, false), (5, true), (6, true), (8, true)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, true)],
        ];
        const T_Q0_1: &[&[(usize, bool)]] = &[
            &[(1, true), (8, true)],
            &[(1, false), (4, false), (8, false)],
            &[(1, false), (5, true), (8, false)],
            &[(1, true), (2, false), (3, true)],
            &[(0, false), (3, true), (5, true), (6, false)],
            &[(0, true), (1, true), (2, false), (7, true)],
            &[(0, true), (1, true), (4, true), (5, false)],
            &[(1, false), (2, true), (4, false), (6, false)],
            &[(1, true), (4, false), (5, true), (6, false)],
            &[(0, false), (1, true), (2, true), (6, false), (8, true)],
            &[(0, false), (1, false), (2, false), (5, false), (6, true), (8, false)],
            &[(0, true), (1, false), (2, true), (5, true), (6, false), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, true)],
        ];
        const T_Q0_2: &[&[(usize, bool)]] = &[
            &[(0, false), (2, true), (8, true)],
            &[(2, true), (4, false), (7, false)],
            &[(0, false), (1, true), (2, true), (6, false)],
            &[(0, true), (2, true), (5, true), (6, true)],
            &[(1, false), (2, true), (5, true), (8, true)],
            &[(1, false), (3, true), (4, false), (6, true)],
            &[(0, true), (1, false), (4, true), (5, false), (8, false)],
            &[(0, true), (2, true), (4, true), (6, true), (8, false)],
            &[(1, false), (2, false), (5, true), (6, true), (8, false)],
            &[(1, true), (2, true), (4, false), (5, false), (6, false), (8, true)],
        ];
        const T_Q0_3: &[&[(usize, bool)]] = &[
            &[(2, true), (3, true), (8, true)],
            &[(3, true), (6, false), (8, true)],
            &[(3, true), (4, false), (5, false), (8, true)],
            &[(1, false), (3, true), (4, true), (5, true), (8, true)],
            &[(0, false), (1, false), (2, false), (5, true), (6, true), (8, true)],
        ];
        const T_Q1_0: &[&[(usize, bool)]] = &[
            &[],
            &[(0, false), (8, true)],
            &[(0, true), (5, true), (8, false)],
            &[(1, false), (3, false), (4, false)],
            &[(2, true), (4, false), (7, true)],
            &[(4, false), (6, true), (8, false)],
            &[(0, false), (1, false), (2, false), (5, false)],
            &[(0, false), (2, false), (3, false), (7, true)],
            &[(0, false), (2, false), (6, false), (8, true)],
            &[(1, false), (2, false), (5, false), (8, false)],
            &[(1, true), (2, true), (4, false), (5, true), (8, false)],
            &[(2, false), (3, false), (4, true), (7, true), (8, false)],
        ];
        const T_Q1_1: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false)],
            &[(1, true), (4, false)],
            &[(2, false), (4, false), (6, true)],
            &[(3, true), (6, false), (8, true)],
            &[(4, false), (6, true), (8, false)],
            &[(0, false), (1, false), (5, true), (8, false)],
            &[(0, true), (5, true), (6, true), (8, false)],
            &[(1, false), (4, false), (5, true), (8, true)],
            &[(2, false), (3, true), (5, false), (6, true)],
            &[(0, false), (1, true), (2, true), (6, false), (8, false)],
            &[(0, true), (1, false), (4, true), (6, false), (8, true)],
            &[(0, true), (1, true), (2, false), (5, false), (7, true)],
            &[(1, true), (2, true), (4, true), (6, false), (8, false)],
        ];
        const T_Q1_2: &[&[(usize, bool)]] = &[
            &[(1, true), (2, true), (6, true)],
            &[(2, true), (3, true), (4, false)],
            &[(3, true), (5, false), (6, false)],
            &[(0, false), (1, true), (2, true), (8, true)],
            &[(0, true), (1, false), (7, false), (8, false)],
            &[(1, true), (2, true), (4, false), (5, false)],
            &[(0, false), (2, false), (5, true), (6, true), (8, true)],
            &[(0, true), (1, false), (4, true), (5, true), (8, false)],
            &[(0, true), (1, true), (3, true), (4, true), (5, false), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, false), (6, true), (8, false)],
        ];
        const T_Q1_3: &[&[(usize, bool)]] = &[
            &[(0, false), (2, true), (3, true)],
            &[(1, true), (3, true), (6, false)],
            &[(3, true), (4, false), (5, true)],
            &[(2, false), (3, true), (4, false), (6, true)],
        ];
        const T_Q2_0: &[&[(usize, bool)]] = &[
            &[],
            &[(1, true), (2, true), (4, false)],
            &[(3, true), (6, false), (8, true)],
            &[(4, false), (6, true), (8, true)],
            &[(0, true), (1, false), (2, false), (5, false)],
            &[(0, true), (5, true), (6, true), (8, true)],
        ];
        const T_Q2_1: &[&[(usize, bool)]] = &[
            &[(1, false), (4, false)],
            &[(1, true), (3, true)],
            &[(4, false), (6, false)],
            &[(0, true), (1, false), (5, true)],
            &[(0, true), (3, true), (5, false)],
            &[(1, true), (5, false), (6, false)],
            &[(1, true), (6, true), (8, false)],
            &[(3, true), (6, false), (8, true)],
        ];
        const T_Q2_2: &[&[(usize, bool)]] = &[
            &[(0, true), (3, true), (5, false)],
            &[(0, true), (1, false), (3, true), (4, true)],
        ];
        const T_Q3_0: &[&[(usize, bool)]] = &[
            &[],
            &[(2, false), (4, true), (5, true)],
        ];
        const T_Q3_1: &[&[(usize, bool)]] = &[
            &[(0, true), (2, false)],
            &[(1, false), (5, true)],
        ];
        const T_CA0_0: &[&[(usize, bool)]] = &[
            &[],
            &[(0, true), (8, false)],
            &[(1, true), (4, false)],
            &[(0, true), (2, true), (5, false)],
            &[(0, true), (1, true), (3, true), (5, false)],
            &[(0, true), (1, true), (5, false), (7, false)],
            &[(0, true), (1, true), (5, true), (6, false)],
            &[(1, false), (3, true), (4, false), (6, true)],
            &[(1, false), (2, true), (4, false), (6, true), (7, true)],
        ];
        const T_CA0_1: &[&[(usize, bool)]] = &[
            &[(0, false), (8, true)],
            &[(1, true), (8, true)],
            &[(3, true), (5, false)],
            &[(0, true), (1, true), (5, false)],
            &[(1, true), (4, false), (6, false)],
            &[(2, true), (4, false), (5, false)],
            &[(0, false), (1, false), (3, false), (5, false)],
            &[(0, true), (1, true), (4, true), (7, false)],
            &[(0, true), (2, true), (4, true), (6, true)],
            &[(2, false), (3, true), (4, false), (6, true)],
        ];
        const T_CA0_2: &[&[(usize, bool)]] = &[
            &[(0, true), (3, true), (4, true)],
            &[(1, true), (2, true), (8, false)],
            &[(0, false), (1, true), (2, true), (6, false)],
            &[(0, true), (1, true), (3, true), (5, true)],
            &[(1, false), (3, true), (6, false), (8, false)],
            &[(0, false), (2, false), (3, true), (6, true), (8, true)],
            &[(0, true), (1, false), (2, false), (3, true), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, false)],
            &[(1, false), (2, true), (4, false), (5, true), (8, false)],
            &[(2, true), (3, false), (4, false), (5, true), (7, true)],
            &[(0, true), (1, false), (2, true), (5, true), (6, false), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, false), (8, true)],
        ];
        const T_CA0_3: &[&[(usize, bool)]] = &[
            &[(2, true), (3, true), (8, false)],
            &[(3, true), (4, false), (8, false)],
            &[(1, true), (3, true), (6, false), (8, false)],
            &[(0, true), (3, true), (5, true), (6, true), (8, false)],
        ];
        const T_CA1_0: &[&[(usize, bool)]] = &[
            &[(8, false)],
            &[(0, false), (2, true), (8, true)],
            &[(1, true), (4, false), (8, true)],
            &[(2, true), (5, false), (8, true)],
            &[(3, true), (6, true), (8, true)],
            &[(4, false), (6, false), (8, false)],
            &[(0, true), (1, false), (3, true), (5, false)],
            &[(0, true), (1, true), (5, true), (6, false)],
            &[(1, true), (2, true), (7, false), (8, true)],
            &[(2, true), (3, true), (4, true), (8, true)],
            &[(0, true), (1, true), (5, false), (7, false), (8, true)],
            &[(1, false), (2, false), (5, false), (6, true), (8, false)],
            &[(1, true), (3, true), (5, true), (6, true), (8, true)],
            &[(1, true), (4, false), (5, false), (6, false), (8, false)],
            &[(2, false), (3, true), (4, false), (5, true), (8, false)],
            &[(2, true), (4, false), (6, true), (7, true), (8, true)],
            &[(0, true), (1, true), (2, false), (4, true), (6, false), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
        ];
        const T_CA1_1: &[&[(usize, bool)]] = &[
            &[(1, true), (2, true), (4, false)],
            &[(3, true), (4, true), (6, false)],
            &[(0, false), (1, false), (2, false), (5, false)],
            &[(0, true), (1, false), (6, false), (8, false)],
            &[(0, true), (2, true), (6, false), (8, false)],
            &[(1, true), (2, false), (3, true), (5, true)],
            &[(1, true), (2, true), (5, false), (6, false)],
            &[(2, true), (4, false), (5, false), (6, false)],
            &[(2, true), (4, false), (5, false), (8, true)],
            &[(0, false), (1, true), (3, true), (5, false), (8, true)],
            &[(0, true), (1, false), (3, true), (4, true), (8, true)],
            &[(0, true), (2, true), (4, true), (7, false), (8, true)],
            &[(2, false), (3, true), (4, false), (5, true), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
        ];
        const T_CA1_2: &[&[(usize, bool)]] = &[
            &[(3, true), (4, false), (8, true)],
            &[(0, true), (1, true), (3, true), (8, true)],
            &[(0, true), (3, true), (5, true), (8, true)],
            &[(1, true), (3, true), (4, false), (5, true)],
        ];
        const T_CA2_0: &[&[(usize, bool)]] = &[
            &[(8, true)],
            &[(1, false), (3, false), (4, false), (8, false)],
            &[(2, true), (4, false), (6, true), (8, false)],
            &[(0, false), (1, false), (2, false), (5, false), (6, true)],
            &[(3, true), (4, false), (5, true), (6, true), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, true), (6, false), (8, false)],
        ];
        const T_CA2_1: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false), (5, false), (8, true)],
            &[(0, false), (3, true), (5, true), (6, false), (8, false)],
            &[(1, true), (2, false), (3, true), (5, true), (8, false)],
        ];
        // cB_0 == c_p identically for all m >= 1!
        const T_CB0_0: &[&[(usize, bool)]] = &[
            &[(0, false)],
            &[(8, false)],
            &[(4, false), (8, true)],
            &[(0, false), (5, true), (6, false)],
            &[(3, false), (4, true), (5, false)],
            &[(0, true), (2, false), (4, true), (5, false)],
            &[(1, false), (3, true), (5, false), (6, true)],
            &[(1, true), (4, true), (5, true), (6, false)],
            &[(0, false), (1, false), (2, true), (5, false), (6, true)],
            &[(0, true), (1, true), (4, true), (5, false), (7, false)],
        ];
        const T_CB0_1: &[&[(usize, bool)]] = &[
            &[(0, false), (5, true)],
            &[(0, false), (6, true)],
            &[(2, true), (7, false)],
            &[(3, true), (6, true)],
            &[(4, false), (8, true)],
            &[(5, true), (8, true)],
            &[(0, true), (1, true), (5, false), (7, true)],
            &[(1, false), (2, true), (4, false), (5, true)],
            &[(1, true), (2, false), (4, false), (6, true)],
            &[(1, true), (3, false), (4, false), (5, true)],
            &[(2, true), (4, true), (5, false), (6, false)],
            &[(0, true), (1, true), (2, false), (4, true), (5, false)],
        ];
        const T_CB0_2: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false), (6, true)],
            &[(0, false), (1, false), (7, false)],
            &[(0, true), (5, false), (6, false)],
            &[(2, true), (4, false), (7, true)],
            &[(3, true), (4, true), (5, true)],
            &[(0, true), (3, true), (5, false), (8, true)],
            &[(1, false), (2, true), (4, false), (5, true)],
            &[(1, false), (4, true), (6, true), (8, true)],
            &[(1, true), (2, false), (4, true), (7, true)],
            &[(1, true), (3, true), (6, true), (8, true)],
            &[(1, true), (4, false), (6, false), (8, false)],
            &[(2, true), (3, true), (4, false), (8, false)],
            &[(0, false), (1, false), (3, false), (5, false), (8, false)],
            &[(0, false), (1, false), (5, false), (7, false), (8, true)],
            &[(0, true), (1, false), (5, false), (6, false), (8, false)],
            &[(1, true), (3, false), (5, true), (6, true), (8, false)],
            &[(4, false), (5, true), (6, true), (7, false), (8, true)],
            &[(0, true), (2, false), (4, true), (5, false), (6, false), (8, true)],
            &[(0, true), (1, true), (2, false), (3, false), (4, true), (5, false), (7, true), (8, false)],
            &[(1, false), (2, false), (3, false), (4, false), (5, true), (6, true), (7, true), (8, true)],
        ];
        const T_CB0_3: &[&[(usize, bool)]] = &[
            &[(3, true), (4, false)],
            &[(2, true), (5, false), (7, false)],
            &[(2, true), (7, true), (8, true)],
            &[(0, false), (3, true), (6, true), (8, true)],
            &[(0, true), (2, true), (5, true), (6, false)],
            &[(2, false), (3, true), (4, false), (8, true)],
            &[(2, true), (3, false), (5, false), (8, true)],
            &[(3, true), (5, false), (6, false), (8, false)],
            &[(0, true), (1, false), (3, true), (5, false), (8, true)],
            &[(0, true), (1, true), (2, true), (4, true), (6, true)],
            &[(1, false), (2, false), (3, false), (7, true), (8, true)],
            &[(1, true), (2, true), (4, false), (5, true), (8, false)],
            &[(1, true), (3, true), (4, true), (5, true), (8, false)],
            &[(2, true), (4, true), (5, false), (6, true), (8, false)],
            &[(1, false), (2, false), (4, false), (5, false), (6, false), (8, true)],
            &[(1, true), (3, false), (4, false), (5, true), (6, true), (8, true)],
            &[(0, false), (1, true), (2, false), (5, true), (6, true), (7, true), (8, false)],
            &[(0, true), (1, true), (2, false), (3, false), (4, true), (5, false), (7, true), (8, false)],
        ];
        const T_CB1_0: &[&[(usize, bool)]] = &[
            &[],
            &[(0, false), (1, true)],
            &[(0, false), (6, false)],
            &[(1, true), (4, true), (8, true)],
            &[(0, false), (1, true), (3, true), (5, false)],
            &[(0, false), (2, false), (6, false), (8, true)],
            &[(0, false), (5, true), (6, true), (8, true)],
            &[(1, false), (2, true), (6, false), (8, true)],
            &[(1, true), (2, true), (4, false), (6, true)],
            &[(1, true), (4, true), (5, true), (6, true)],
            &[(2, false), (5, false), (6, false), (8, false)],
            &[(2, true), (3, true), (4, false), (8, true)],
            &[(0, true), (1, false), (2, true), (5, true), (6, false)],
            &[(3, false), (4, false), (6, true), (7, true), (8, false)],
            &[(3, true), (4, false), (5, true), (6, true), (8, true)],
            &[(0, true), (2, false), (3, false), (4, true), (5, false), (7, true), (8, false)],
            &[(0, true), (1, true), (2, false), (3, false), (4, true), (5, false), (7, true), (8, true)],
        ];
        const T_CB1_1: &[&[(usize, bool)]] = &[
            &[(0, true), (2, true), (8, true)],
            &[(1, false), (3, false), (8, false)],
            &[(1, true), (3, true), (4, false)],
            &[(2, true), (7, false), (8, false)],
            &[(0, false), (1, false), (5, true), (8, true)],
            &[(0, true), (1, true), (4, true), (8, false)],
            &[(0, true), (2, false), (3, true), (6, true)],
            &[(1, true), (2, false), (4, false), (6, false)],
            &[(1, true), (2, true), (6, false), (8, true)],
            &[(2, true), (4, false), (5, true), (8, true)],
            &[(0, false), (1, true), (3, false), (6, true), (8, false)],
            &[(0, false), (2, true), (5, true), (6, false), (8, true)],
            &[(0, true), (3, false), (4, true), (5, false), (8, false)],
            &[(1, false), (2, false), (5, false), (6, true), (8, false)],
            &[(1, true), (4, false), (5, true), (6, false), (8, true)],
            &[(2, true), (3, false), (5, true), (7, true), (8, true)],
            &[(0, true), (1, true), (4, true), (5, false), (7, false), (8, true)],
            &[(1, false), (2, true), (4, false), (5, false), (6, true), (8, true)],
        ];
        const T_CB1_2: &[&[(usize, bool)]] = &[
            &[(3, true), (5, false)],
            &[(0, false), (1, false), (2, false), (5, true)],
            &[(1, false), (3, true), (4, true), (8, true)],
            &[(1, true), (4, false), (6, true), (7, true)],
            &[(2, false), (4, true), (7, true), (8, false)],
            &[(2, true), (3, true), (5, false), (8, false)],
            &[(0, true), (1, true), (2, false), (4, true), (6, false)],
            &[(2, true), (4, false), (5, false), (6, true), (8, true)],
            &[(3, true), (4, true), (5, true), (6, false), (8, false)],
            &[(0, false), (1, false), (2, false), (5, false), (6, true), (8, true)],
            &[(0, true), (1, true), (4, true), (5, false), (6, false), (8, true)],
            &[(0, false), (1, false), (2, true), (5, true), (6, true), (7, true), (8, true)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
        ];
        const T_CB2_0: &[&[(usize, bool)]] = &[
            &[],
            &[(4, false), (8, true)],
            &[(1, true), (2, true), (4, false)],
            &[(1, false), (2, true), (6, false), (8, true)],
            &[(2, true), (4, false), (6, false), (8, false)],
            &[(1, false), (2, true), (4, true), (5, false), (8, true)],
            &[(2, false), (3, true), (4, false), (5, true), (6, true)],
            &[(0, false), (1, false), (2, false), (5, false), (6, true), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, true), (6, false), (8, false)],
        ];
        const T_CB2_1: &[&[(usize, bool)]] = &[
            &[(1, false), (2, false), (6, false)],
            &[(1, false), (4, false), (8, false)],
            &[(2, false), (6, false), (8, true)],
            &[(0, false), (1, false), (2, false), (5, false)],
            &[(1, false), (3, false), (7, true), (8, true)],
            &[(1, false), (5, false), (6, false), (8, true)],
            &[(2, true), (4, false), (6, true), (8, false)],
            &[(0, true), (2, false), (3, true), (5, true), (8, false)],
            &[(2, false), (3, true), (4, false), (5, true), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, true), (6, false), (8, false)],
        ];
        const T_CB2_2: &[&[(usize, bool)]] = &[
            &[(1, true), (3, true), (4, false), (5, true)],
            &[(1, true), (2, false), (4, false), (5, true), (8, true)],
        ];
        const T_CB3_1: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false), (5, false)],
            &[(4, true), (5, false), (8, false)],
        ];

        let qt = b4_qrom_tables();

        let cost_comb = if pool.len() >= 26 {
            2 * qrom_node_cost_t(&qt.cab_all, true, pool.len() - 22)
        } else {
            usize::MAX
        };
        let cost_split = if pool.len() >= 16 {
            2 * qrom_node_cost_t(&qt.ca_all, true, pool.len() - 10)
                + 2 * qrom_node_cost_t(&qt.cb_all, true, pool.len() - 12)
        } else {
            usize::MAX
        };
        let cost_chunk = if pool.len() >= 9 {
            2 * (qrom_node_cost_t(&qt.ca0, true, pool.len() - 4)
                + qrom_node_cost_t(&qt.ca1_ok4, true, pool.len() - 4)
                + qrom_node_cost_t(&qt.ca2, true, pool.len() - 2)
                + qrom_node_cost_t(&qt.cb0, true, pool.len() - 4)
                + qrom_node_cost_t(&qt.cb1, true, pool.len() - 3)
                + qrom_node_cost_t(&qt.cb2_31, true, pool.len() - 5))
        } else {
            usize::MAX
        };
        let cost_esop = 1394usize;
        // When QROM accumulation fires, all c_a/c_b outputs are zero-masked on s >= r.m,
        // so e0..e3 run UNGATED zero-tail div_rem_nr(None) and ALL ok0..ok3 lookups are deleted!
        let use_ungated_b4 = cost_comb.min(cost_split).min(cost_chunk) < cost_esop;

        let run_p2 = |b: &mut B, lp: &[QubitId]| {
            let mut p2_e0 = Vec::with_capacity(lp.len() + 10);
            p2_e0.extend_from_slice(lp);
            p2_e0.extend_from_slice(&e1);
            p2_e0.extend_from_slice(&e2);
            p2_e0.extend_from_slice(&e3);
            if use_ungated_b4 { p2_e0.push(ok_cur); }
            let mut p2_q0 = Vec::with_capacity(lp.len() + 7);
            p2_q0.extend_from_slice(lp);
            p2_q0.push(ok_cur);
            p2_q0.extend_from_slice(&e2);
            p2_q0.extend_from_slice(&e3);
            let mut p2_e1 = Vec::with_capacity(lp.len() + 6);
            p2_e1.extend_from_slice(lp);
            p2_e1.extend_from_slice(&e2);
            p2_e1.extend_from_slice(&e3);
            if use_ungated_b4 { p2_e1.push(ok_cur); }
            let mut p2_q1 = Vec::with_capacity(lp.len() + 3);
            p2_q1.extend_from_slice(lp);
            p2_q1.push(ok_cur);
            p2_q1.push(e3[1]);
            p2_q1.push(e3[2]);
            let mut p2_e2 = Vec::with_capacity(lp.len() + 3);
            p2_e2.extend_from_slice(lp);
            p2_e2.extend_from_slice(&e3);
            if use_ungated_b4 { p2_e2.push(ok_cur); }
            let mut p2_q2 = Vec::with_capacity(lp.len() + 1);
            p2_q2.extend_from_slice(lp);
            p2_q2.push(ok_cur);
            let q3_buf = &lp[0..2];
            let mut p2_q3 = Vec::with_capacity(lp.len());
            p2_q3.extend_from_slice(&lp[2..]);
            p2_q3.push(ok_cur);

            // Step 0: e0 = dw // v, then v1 = u - q0 * v (reusing idle e1[0..4]!)
            if use_ungated_b4 {
                div_rem_nr(b, dw_reg, &v_reg, &e0, None, c0, h, &p2_e0, p_reg);
            } else {
                nz_probe_pool(b, a_col, ok_cur, None, &p2_e0, p_reg);
                div_rem_nr(b, dw_reg, &v_reg, &e0, Some(ok_cur), c0, h, &p2_e0, p_reg);
                nz_probe_pool(b, a_col, ok_cur, None, &p2_e0, p_reg);
            }
            if qrom_node_cost_t(&qt.q0, true, p2_q0.len()) < 142 {
                emit_qrom_node(b, &qt.q0, &inp, &e1, None, &p2_q0, p_reg);
                add_prod_signed(b, &u_reg, &v_reg, &e1, true, c0, h, &p2_q0, p_reg);
                emit_qrom_node(b, &qt.q0, &inp, &e1, None, &p2_q0, p_reg);
            } else {
                xor_esop(b, e1[0], T_Q0_0, &p2_q0);
                xor_esop(b, e1[1], T_Q0_1, &p2_q0);
                xor_esop(b, e1[2], T_Q0_2, &p2_q0);
                xor_esop(b, e1[3], T_Q0_3, &p2_q0);
                add_prod_signed(b, &u_reg, &v_reg, &e1, true, c0, h, &p2_q0, p_reg);
                xor_esop(b, e1[3], T_Q0_3, &p2_q0);
                xor_esop(b, e1[2], T_Q0_2, &p2_q0);
                xor_esop(b, e1[1], T_Q0_1, &p2_q0);
                xor_esop(b, e1[0], T_Q0_0, &p2_q0);
            }

            // Step 1: e1 = dw // v1 (v1 < 2^{w-1}!), then v2 = v - q1 * v1 (reusing idle [e2[0..3], e3[0]]!)
            if use_ungated_b4 {
                div_rem_nr(b, dw_reg, &u_reg[..w - 1], &e1, None, c0, h, &p2_e1, p_reg);
            } else {
                nz_probe_pool(b, a_col, ok_cur, None, &p2_e1, p_reg);
                xor_esop(b, ok_cur, &[&[(0, true), (1, false), (2, false), (3, false), (8, false)]], &p2_e1);
                div_rem_nr(b, dw_reg, &u_reg[..w - 1], &e1, Some(ok_cur), c0, h, &p2_e1, p_reg);
                xor_esop(b, ok_cur, &[&[(0, true), (1, false), (2, false), (3, false), (8, false)]], &p2_e1);
                nz_probe_pool(b, a_col, ok_cur, None, &p2_e1, p_reg);
            }
            let q1_buf = [e2[0], e2[1], e2[2], e3[0]];
            if qrom_node_cost_t(&qt.q1, true, p2_q1.len()) < 108 {
                emit_qrom_node(b, &qt.q1, &inp, &q1_buf, None, &p2_q1, p_reg);
                add_prod_signed(b, &v_reg, &u_reg[..w - 1], &q1_buf, true, c0, h, &p2_q1, p_reg);
                emit_qrom_node(b, &qt.q1, &inp, &q1_buf, None, &p2_q1, p_reg);
            } else {
                xor_esop(b, q1_buf[0], T_Q1_0, &p2_q1);
                xor_esop(b, q1_buf[1], T_Q1_1, &p2_q1);
                xor_esop(b, q1_buf[2], T_Q1_2, &p2_q1);
                xor_esop(b, q1_buf[3], T_Q1_3, &p2_q1);
                add_prod_signed(b, &v_reg, &u_reg[..w - 1], &q1_buf, true, c0, h, &p2_q1, p_reg);
                xor_esop(b, q1_buf[3], T_Q1_3, &p2_q1);
                xor_esop(b, q1_buf[2], T_Q1_2, &p2_q1);
                xor_esop(b, q1_buf[1], T_Q1_1, &p2_q1);
                xor_esop(b, q1_buf[0], T_Q1_0, &p2_q1);
            }

            // Step 2: e2 = dw // v2 (dw, v2 < 2^{w-1}!), then v3 = v1 - q2 * v2 (reusing idle e3[0..3]!)
            if use_ungated_b4 {
                div_rem_nr(b, &dw_reg[..w - 1], &v_reg[..w - 1], &e2, None, c0, h, &p2_e2, p_reg);
            } else if qrom_node_cost_t(&qt.ok2, true, p2_e2.len()) < 39 {
                emit_qrom_node(b, &qt.ok2, &inp, &[ok_cur], None, &p2_e2, p_reg);
                div_rem_nr(b, &dw_reg[..w - 1], &v_reg[..w - 1], &e2, Some(ok_cur), c0, h, &p2_e2, p_reg);
                emit_qrom_node(b, &qt.ok2, &inp, &[ok_cur], None, &p2_e2, p_reg);
            } else {
                xor_esop(b, ok_cur, T_OK2, &p2_e2);
                div_rem_nr(b, &dw_reg[..w - 1], &v_reg[..w - 1], &e2, Some(ok_cur), c0, h, &p2_e2, p_reg);
                xor_esop(b, ok_cur, T_OK2, &p2_e2);
            }
            if qrom_node_cost_t(&qt.q2, true, p2_q2.len()) < 30 {
                emit_qrom_node(b, &qt.q2, &inp, &e3, None, &p2_q2, p_reg);
                add_prod_signed(b, &u_reg[..w - 1], &v_reg[..w - 1], &e3, true, c0, h, &p2_q2, p_reg);
                emit_qrom_node(b, &qt.q2, &inp, &e3, None, &p2_q2, p_reg);
            } else {
                xor_esop(b, e3[0], T_Q2_0, &p2_q2);
                xor_esop(b, e3[1], T_Q2_1, &p2_q2);
                xor_esop(b, e3[2], T_Q2_2, &p2_q2);
                add_prod_signed(b, &u_reg[..w - 1], &v_reg[..w - 1], &e3, true, c0, h, &p2_q2, p_reg);
                xor_esop(b, e3[2], T_Q2_2, &p2_q2);
                xor_esop(b, e3[1], T_Q2_1, &p2_q2);
                xor_esop(b, e3[0], T_Q2_0, &p2_q2);
            }

            // Step 3: e3 = dw // v3 (dw < 2^{w-1}, v3 < 2^{w-2}!), then v4 = v2 - q3 * v3 (reuse lp[0..2]!)
            if use_ungated_b4 {
                div_rem_nr(b, &dw_reg[..w - 1], &u_reg[..w - 2], &e3, None, c0, h, &p2_q2, p_reg);
            } else if qrom_node_cost_t(&qt.ok3, true, lp.len()) < 61 {
                emit_qrom_node(b, &qt.ok3, &inp, &[ok_cur], None, lp, p_reg);
                div_rem_nr(b, &dw_reg[..w - 1], &u_reg[..w - 2], &e3, Some(ok_cur), c0, h, lp, p_reg);
                emit_qrom_node(b, &qt.ok3, &inp, &[ok_cur], None, lp, p_reg);
            } else {
                xor_esop(b, ok_cur, T_OK3, lp);
                div_rem_nr(b, &dw_reg[..w - 1], &u_reg[..w - 2], &e3, Some(ok_cur), c0, h, lp, p_reg);
                xor_esop(b, ok_cur, T_OK3, lp);
            }
            if qrom_node_cost_t(&qt.q3, true, p2_q3.len()) < 4 {
                emit_qrom_node(b, &qt.q3, &inp, q3_buf, None, &p2_q3, p_reg);
                add_prod_signed(b, &v_reg[..w - 1], &u_reg[..w - 2], q3_buf, true, c0, h, &p2_q3, p_reg);
                emit_qrom_node(b, &qt.q3, &inp, q3_buf, None, &p2_q3, p_reg);
            } else {
                xor_esop(b, q3_buf[0], T_Q3_0, &p2_q3);
                xor_esop(b, q3_buf[1], T_Q3_1, &p2_q3);
                add_prod_signed(b, &v_reg[..w - 1], &u_reg[..w - 2], q3_buf, true, c0, h, &p2_q3, p_reg);
                xor_esop(b, q3_buf[1], T_Q3_1, &p2_q3);
                xor_esop(b, q3_buf[0], T_Q3_0, &p2_q3);
            }
        };

        b.begin();
        run_p2(b, pool);
        let part2 = b.end();
        b.play(&part2, false);

        // Accumulate e0..e3 into (b_pl_col, a_pl_col) FIRST while full `pool` (+3 Q from deferred e4, e5!) is free!
        if cost_comb <= cost_split && cost_comb <= cost_chunk && cost_comb < cost_esop {
            let out_ab = &pool[..22];
            let p_rem = &pool[22..];
            emit_qrom_node(b, &qt.cab_all, &inp, out_ab, None, p_rem, p_reg);
            cadd_fast(b, out_ab[0], &b_pl_col, &e3, 4, c0, h, p_rem, p_reg);
            add_prod_signed(b, &b_pl_col, &e2, &out_ab[8..10], false, c0, h, p_rem, p_reg);
            add_prod_signed(b, &b_pl_col, &e1, &out_ab[5..8], false, c0, h, p_rem, p_reg);
            add_prod_signed(b, &b_pl_col, &e0, &out_ab[1..5], false, c0, h, p_rem, p_reg);
            cadd_fast(b, out_ab[20], &a_pl_col, &e3, 4, c0, h, p_rem, p_reg);
            cadd_fast(b, out_ab[21], &a_pl_col[1..], &e3[..3], 3, c0, h, p_rem, p_reg);
            add_prod_signed(b, &a_pl_col, &e2, &out_ab[17..20], false, c0, h, p_rem, p_reg);
            add_prod_signed(b, &a_pl_col, &e1, &out_ab[14..17], false, c0, h, p_rem, p_reg);
            add_prod_signed(b, &a_pl_col, &e0, &out_ab[10..14], false, c0, h, p_rem, p_reg);
            emit_qrom_node(b, &qt.cab_all, &inp, out_ab, None, p_rem, p_reg);
        } else if cost_split <= cost_chunk && cost_split < cost_esop {
            let out_a = &pool[..10];
            let p_a = &pool[10..];
            emit_qrom_node(b, &qt.ca_all, &inp, out_a, None, p_a, p_reg);
            cadd_fast(b, out_a[0], &b_pl_col, &e3, 4, c0, h, p_a, p_reg);
            add_prod_signed(b, &b_pl_col, &e2, &out_a[8..10], false, c0, h, p_a, p_reg);
            add_prod_signed(b, &b_pl_col, &e1, &out_a[5..8], false, c0, h, p_a, p_reg);
            add_prod_signed(b, &b_pl_col, &e0, &out_a[1..5], false, c0, h, p_a, p_reg);
            emit_qrom_node(b, &qt.ca_all, &inp, out_a, None, p_a, p_reg);

            let out_b = &pool[..12];
            let p_b = &pool[12..];
            emit_qrom_node(b, &qt.cb_all, &inp, out_b, None, p_b, p_reg);
            cadd_fast(b, out_b[10], &a_pl_col, &e3, 4, c0, h, p_b, p_reg);
            cadd_fast(b, out_b[11], &a_pl_col[1..], &e3[..3], 3, c0, h, p_b, p_reg);
            add_prod_signed(b, &a_pl_col, &e2, &out_b[7..10], false, c0, h, p_b, p_reg);
            add_prod_signed(b, &a_pl_col, &e1, &out_b[4..7], false, c0, h, p_b, p_reg);
            add_prod_signed(b, &a_pl_col, &e0, &out_b[0..4], false, c0, h, p_b, p_reg);
            emit_qrom_node(b, &qt.cb_all, &inp, out_b, None, p_b, p_reg);
        } else if cost_chunk < cost_esop {
            {
                let (o, p) = pool.split_at(4);
                emit_qrom_node(b, &qt.ca0, &inp, o, None, p, p_reg);
                add_prod_signed(b, &b_pl_col, &e0, o, false, c0, h, p, p_reg);
                emit_qrom_node(b, &qt.ca0, &inp, o, None, p, p_reg);
            }
            {
                let (o, p) = pool.split_at(4);
                emit_qrom_node(b, &qt.ca1_ok4, &inp, o, None, p, p_reg);
                cadd_fast(b, o[0], &b_pl_col, &e3, 4, c0, h, p, p_reg);
                add_prod_signed(b, &b_pl_col, &e1, &o[1..4], false, c0, h, p, p_reg);
                emit_qrom_node(b, &qt.ca1_ok4, &inp, o, None, p, p_reg);
            }
            {
                let (o, p) = pool.split_at(2);
                emit_qrom_node(b, &qt.ca2, &inp, o, None, p, p_reg);
                add_prod_signed(b, &b_pl_col, &e2, o, false, c0, h, p, p_reg);
                emit_qrom_node(b, &qt.ca2, &inp, o, None, p, p_reg);
            }
            {
                let (o, p) = pool.split_at(4);
                emit_qrom_node(b, &qt.cb0, &inp, o, None, p, p_reg);
                add_prod_signed(b, &a_pl_col, &e0, o, false, c0, h, p, p_reg);
                emit_qrom_node(b, &qt.cb0, &inp, o, None, p, p_reg);
            }
            {
                let (o, p) = pool.split_at(3);
                emit_qrom_node(b, &qt.cb1, &inp, o, None, p, p_reg);
                add_prod_signed(b, &a_pl_col, &e1, o, false, c0, h, p, p_reg);
                emit_qrom_node(b, &qt.cb1, &inp, o, None, p, p_reg);
            }
            {
                let (o, p) = pool.split_at(5);
                emit_qrom_node(b, &qt.cb2_31, &inp, o, None, p, p_reg);
                cadd_fast(b, o[3], &a_pl_col, &e3, 4, c0, h, p, p_reg);
                cadd_fast(b, o[4], &a_pl_col[1..], &e3[..3], 3, c0, h, p, p_reg);
                add_prod_signed(b, &a_pl_col, &e2, &o[0..3], false, c0, h, p, p_reg);
                emit_qrom_node(b, &qt.cb2_31, &inp, o, None, p, p_reg);
            }
        } else {
            let bit_q = pool[0];
            let p_rem = &pool[1..];
            xor_esop(b, bit_q, T_OK4, p_rem);
            cadd_fast(b, bit_q, &b_pl_col, &e3, 4, c0, h, p_rem, p_reg);
            xor_esop(b, bit_q, T_OK4, p_rem);

            for (k, terms) in [T_CA2_0, T_CA2_1].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &b_pl_col[k..], &e2[..3.min(4 - k)], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            for (k, terms) in [T_CA1_0, T_CA1_1, T_CA1_2].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &b_pl_col[k..], &e1[..4 - k], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            for (k, terms) in [T_CA0_0, T_CA0_1, T_CA0_2, T_CA0_3].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &b_pl_col[k..], &e0[..4 - k], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            xor_esop(b, bit_q, T_CB3_1, p_rem);
            cadd_fast(b, bit_q, &a_pl_col[1..], &e3[..3], 3, c0, h, p_rem, p_reg);
            b.x(bit_q);
            cadd_fast(b, bit_q, &a_pl_col, &e3, 4, c0, h, p_rem, p_reg);
            b.x(bit_q);
            xor_esop(b, bit_q, T_CB3_1, p_rem);

            for (k, terms) in [T_CB2_0, T_CB2_1, T_CB2_2].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &a_pl_col[k..], &e2[..3.min(4 - k)], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            for (k, terms) in [T_CB1_0, T_CB1_1, T_CB1_2].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &a_pl_col[k..], &e1[..4 - k], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            for (k, terms) in [T_CB0_0, T_CB0_1, T_CB0_2, T_CB0_3].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &a_pl_col[k..], &e0[..4 - k], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
        }

        // Deferred Step 4 + Step 5 (borrows e4 = pool[0..2], e5 = pool[2], p45 = pool[3..]):
        {
            let e4 = &pool[0..2];
            let e5 = pool[2];
            let p45 = &pool[3..];
            let p_e4 = &pool[2..]; // includes e5 (|0> during Step 4!)
            let ungated_e4 = !p45.is_empty();
            b.begin();
            if ungated_e4 {
                let mut pe4_u = Vec::with_capacity(p_e4.len() + 1);
                pe4_u.extend_from_slice(p_e4);
                pe4_u.push(ok_cur);
                div_rem_nr(b, &dw_reg[..w - 2], &v_reg[..w - 3], e4, None, c0, h, &pe4_u, p_reg);
            } else if qrom_node_cost_t(&qt.ok4, true, p_e4.len()) < 30 {
                emit_qrom_node(b, &qt.ok4, &inp, &[ok_cur], None, p_e4, p_reg);
                div_rem_nr(b, &dw_reg[..w - 2], &v_reg[..w - 3], e4, Some(ok_cur), c0, h, p_e4, p_reg);
                emit_qrom_node(b, &qt.ok4, &inp, &[ok_cur], None, p_e4, p_reg);
            } else {
                xor_esop(b, ok_cur, T_OK4, p_e4);
                div_rem_nr(b, &dw_reg[..w - 2], &v_reg[..w - 3], e4, Some(ok_cur), c0, h, p_e4, p_reg);
                xor_esop(b, ok_cur, T_OK4, p_e4);
            }
            xor_esop(b, ok_cur, T_OK5, p_e4);
            csub_fast(b, ok_cur, &u_reg[..w - 2], &v_reg[..w - 3], w - 2, c0, h, p_e4, p_reg);
            ge_probe_pool(b, &dw_reg[..w - 3], &u_reg[..w - 3], e5, Some(ok_cur), c0, p45, p_reg);
            let s45 = b.end();
            b.play(&s45, false);
            cadd_fast(b, ok_cur, &b_pl_col, e4, 4, c0, h, p45, p_reg);
            add_const_1_pool(b, &a_pl_col, Some(e5), false, p45, p_reg);
            if ungated_e4 {
                let ok4_q = p45[0];
                let p_ok4 = &p45[1..];
                if qrom_node_cost_t(&qt.ok4, true, p_ok4.len()) < 30 {
                    emit_qrom_node(b, &qt.ok4, &inp, &[ok4_q], None, p_ok4, p_reg);
                    cadd_fast(b, ok4_q, &a_pl_col, e4, 4, c0, h, p_ok4, p_reg);
                    emit_qrom_node(b, &qt.ok4, &inp, &[ok4_q], None, p_ok4, p_reg);
                } else {
                    xor_esop(b, ok4_q, T_OK4, p_ok4);
                    cadd_fast(b, ok4_q, &a_pl_col, e4, 4, c0, h, p_ok4, p_reg);
                    xor_esop(b, ok4_q, T_OK4, p_ok4);
                }
            } else {
                add_uncontrolled_tail(b, false, &a_pl_col[..2], e4, &a_pl_col[2..4], c0, h, p45, p_reg);
            }
            b.play(&s45, true);
        }

        b.play(&part2, true);

        b.free_n(&p2_extra);
        b.free_n(&e3);
        b.free_n(&e2);
        b.free_n(&e1);
        b.free_n(&e0);
        b.free(ok_cur);

    } else if borrow_q_p2 {
        // Zero-q_tmp, zero-tmp, zero-a_pl/b_pl, zero-ok[0] generic Pass 2 for B >= 4 (-3*B-2 Q vs generic! credit: lane-A fa0f314):
        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let ok_hi = b.alloc_n(m_lim - 1); // ok_hi[s - 1] = ok[s] for 1 <= s < m_lim; ok[0] = [a_col != 0]!
        let e_hist: Vec<Vec<QubitId>> = (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect();

        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);

        let run_p2 = |b: &mut B, base_p2_pool: &[QubitId], write_pl: bool| {
            b.cx(step0_ok, d_p[0]);

            for s in 0..m_lim {
                let qs_w = fib_e_bits(b_step, s);
                let mut fut_all: Vec<QubitId> = Vec::with_capacity(e_fib + m_lim);
                for future_e in &e_hist[s + 1..] {
                    fut_all.extend_from_slice(future_e);
                }
                if s == 0 {
                    fut_all.extend_from_slice(&ok_hi[1..]); // ok_hi[0] used as temporary ok[0]
                } else {
                    fut_all.extend_from_slice(&ok_hi[s..]);
                }

                let mut e_pool = Vec::with_capacity(base_p2_pool.len() + fut_all.len());
                e_pool.extend_from_slice(base_p2_pool);
                e_pool.extend_from_slice(&fut_all);

                let cur_ok = if s == 0 {
                    let ok0_q = ok_hi[0];
                    nz_probe_pool(b, a_col, ok0_q, None, &e_pool, p_reg);
                    ok0_q
                } else if s == 1 {
                    let ok1_q = ok_hi[0];
                    let prev_tmp = ok_hi[1];
                    let mut p_no_prev = Vec::with_capacity(base_p2_pool.len() + e_fib + m_lim);
                    p_no_prev.extend_from_slice(base_p2_pool);
                    for future_e in &e_hist[2..] { p_no_prev.extend_from_slice(future_e); }
                    p_no_prev.extend_from_slice(&ok_hi[2..]);
                    nz_probe_pool(b, a_col, prev_tmp, None, &p_no_prev, p_reg);
                    for i in 0..b_step {
                        b.cx(a_col[i], b_p[i]);
                        b.cx(c_col[i], d_p[i]);
                    }
                    b.cx(prev_tmp, ok1_q);
                    let mut eq_ctrls = Vec::with_capacity(1 + 2 * b_step);
                    eq_ctrls.push(prev_tmp);
                    for &q in &b_p { b.x(q); eq_ctrls.push(q); }
                    for &q in &d_p { b.x(q); eq_ctrls.push(q); }
                    mcx_pool(b, &eq_ctrls, ok1_q, &p_no_prev, p_reg);
                    for &q in &d_p { b.x(q); }
                    for &q in &b_p { b.x(q); }
                    for i in 0..b_step {
                        b.cx(a_col[i], b_p[i]);
                        b.cx(c_col[i], d_p[i]);
                    }
                    nz_probe_pool(b, a_col, prev_tmp, None, &p_no_prev, p_reg);
                    ok1_q
                } else {
                    let prev_ok = ok_hi[s - 2];
                    let ok_s = ok_hi[s - 1];
                    for i in 0..b_step {
                        b.cx(a_col[i], b_p[i]);
                        b.cx(c_col[i], d_p[i]);
                    }
                    b.cx(prev_ok, ok_s);
                    let mut eq_ctrls = Vec::with_capacity(1 + 2 * b_step);
                    eq_ctrls.push(prev_ok);
                    for &q in &b_p { b.x(q); eq_ctrls.push(q); }
                    for &q in &d_p { b.x(q); eq_ctrls.push(q); }
                    mcx_pool(b, &eq_ctrls, ok_s, &e_pool, p_reg);
                    for &q in &d_p { b.x(q); }
                    for &q in &b_p { b.x(q); }
                    for i in 0..b_step {
                        b.cx(a_col[i], b_p[i]);
                        b.cx(c_col[i], d_p[i]);
                    }
                    ok_s
                };

                let wu = if s == 0 { w } else { w - fib_v_drop(s - 1) };
                let wv = w - fib_v_drop(s);
                if s + 1 == m_lim {
                    // Final step (qs_w == 1): exact q_s == cur_ok -> ZERO u//v division, ZERO b_p/d_p update!
                    ge_probe_pool(b, &dw_reg[..wu], &v_reg[..wv], e_hist[s][0], Some(cur_ok), c0, &e_pool, p_reg);
                    if write_pl {
                        cadd_fast(b, cur_ok, &b_pl_col, &a_pl_col, b_step, c0, h, &e_pool, p_reg);
                        add_const_1_pool(b, &b_pl_col, Some(e_hist[s][0]), false, &e_pool, p_reg);
                        cswap_regs(b, cur_ok, &a_pl_col, &b_pl_col);
                    }
                    continue;
                }

                // Borrow q_sl from fut_all[..qs_w]; lend e_hist[s] + fut_all[qs_w..] (+ idle internal b_p/d_p at s=0,1!) as div_u_pad!
                let q_sl = &fut_all[..qs_w];
                let rem_fut = &fut_all[qs_w..];
                let mut u_pad: Vec<QubitId> = Vec::with_capacity(e_hist[s].len() + rem_fut.len());
                u_pad.extend_from_slice(&e_hist[s]);
                u_pad.extend_from_slice(rem_fut);
                let mut div_u_pad: Vec<QubitId> = Vec::with_capacity(u_pad.len() + 2 * b_step);
                div_u_pad.extend_from_slice(&u_pad);
                if s == 0 {
                    div_u_pad.extend_from_slice(&b_p);
                    div_u_pad.extend_from_slice(&d_p[1..]);
                } else if s == 1 {
                    div_u_pad.extend_from_slice(&b_p[1..]);
                }
                let mut u_pool = Vec::with_capacity(base_p2_pool.len() + u_pad.len());
                u_pool.extend_from_slice(base_p2_pool);
                u_pool.extend_from_slice(&u_pad);

                div_rem_nr_with_pad(b, &u_reg[..wu], &v_reg[..wv], q_sl, Some(cur_ok), c0, h, base_p2_pool, p_reg, &div_u_pad);
                if write_pl && s >= 1 {
                    add_prod_signed(b, &b_pl_col, &a_pl_col, q_sl, false, c0, h, &u_pool, p_reg);
                }

                // Update (b_p, d_p) and erase q_sl -> |0> BEFORE dividing dw // v!
                if s == 0 {
                    cswap_regs(b, cur_ok, &b_p, q_sl);
                } else if s == 1 {
                    let tmp_s1 = rem_fut[0];
                    let mut pad_s1: Vec<QubitId> = Vec::with_capacity(e_hist[1].len() + rem_fut.len() - 1);
                    pad_s1.extend_from_slice(&e_hist[1]);
                    pad_s1.extend_from_slice(&rem_fut[1..]);
                    let mut pool_s1 = Vec::with_capacity(base_p2_pool.len() + pad_s1.len());
                    pool_s1.extend_from_slice(base_p2_pool);
                    pool_s1.extend_from_slice(&pad_s1);
                    let mut d_ctrls = Vec::with_capacity(b_step);
                    d_ctrls.push(cur_ok);
                    for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                    mcx_pool(b, &d_ctrls, tmp_s1, &pool_s1, p_reg);
                    for &q in &d_p[1..] { b.x(q); }
                    b.cx(tmp_s1, b_p[0]);
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(cur_ok), c0, h, base_p2_pool, p_reg, &pad_s1);
                    add_const_1_pool(b, &b_p, Some(tmp_s1), false, &pool_s1, p_reg);
                    let mut d_ctrls2 = Vec::with_capacity(b_step);
                    d_ctrls2.push(cur_ok);
                    for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                    mcx_pool(b, &d_ctrls2, tmp_s1, &pool_s1, p_reg);
                    for &q in &d_p[1..] { b.x(q); }
                } else {
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(cur_ok), c0, h, base_p2_pool, p_reg, &u_pad);
                }

                // Now q_sl is back to |0> -> full fut_all available for ungated zero-tail dw // v (eliminates al>dl inc_mixed!)
                let eh = &e_hist[s];
                let ungated_dw = wu <= wv + eh.len();
                if ungated_dw {
                    div_rem_nr_with_pad(b, &dw_reg[..wu], &v_reg[..wv], eh, None, c0, h, base_p2_pool, p_reg, &fut_all);
                } else {
                    div_rem_nr_with_pad(b, &dw_reg[..wu], &v_reg[..wv], eh, Some(cur_ok), c0, h, base_p2_pool, p_reg, &fut_all);
                }
                if write_pl {
                    if ungated_dw {
                        if s == 0 {
                            for i in 0..eh.len() { b.ccx(cur_ok, eh[i], b_pl_col[i]); }
                        } else if e_pool.len() >= eh.len() + 1 {
                            let e_ok = &e_pool[..eh.len()];
                            let p_e = &e_pool[eh.len()..];
                            for i in 0..eh.len() { b.and_c(cur_ok, eh[i], e_ok[i]); }
                            add_uncontrolled_tail(b, false, &b_pl_col[..eh.len()], e_ok, &b_pl_col[eh.len()..], c0, h, p_e, p_reg);
                            for i in (0..eh.len()).rev() { b.and_u(cur_ok, eh[i], e_ok[i]); }
                        } else {
                            cadd_fast(b, cur_ok, &b_pl_col, eh, b_step, c0, h, &e_pool, p_reg);
                        }
                    } else if s == 0 {
                        for i in 0..eh.len() { b.cx(eh[i], b_pl_col[i]); }
                    } else {
                        add_uncontrolled_tail(b, false, &b_pl_col[..eh.len()], eh, &b_pl_col[eh.len()..], c0, h, &e_pool, p_reg);
                    }
                }

                cswap_regs(b, cur_ok, &u_reg[..wv], &v_reg[..wv]);
                cswap_regs(b, cur_ok, &b_p, &d_p);
                if write_pl {
                    cswap_regs(b, cur_ok, &a_pl_col, &b_pl_col);
                }
                if s == 0 {
                    nz_probe_pool(b, a_col, cur_ok, None, &e_pool, p_reg);
                }
            }
        };

        b.begin();
        run_p2(b, &p2_pool, true);
        let part2_fwd = b.end();
        b.begin();
        run_p2(b, &p2_pool, false);
        let part2_rev = b.end();
        b.play(&part2_fwd, false);
        b.play(&part2_rev, true);

        b.free_n(&p2_extra);
        for eh in e_hist.iter().rev() { b.free_n(eh); }
        b.free_n(&ok_hi);
        b.free_n(&d_p);
        b.free_n(&b_p);

    } else {
        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let ok = b.alloc_n(m_lim);
        let q_tmp = b.alloc_n(b_step);
        let e_hist: Vec<Vec<QubitId>> = (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect();
        let tmp = b.alloc();

        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(pf_min_qt));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);
        let base_p2_pool = &p2_pool;

        let run_p2_gen = |b: &mut B, write_pl: bool| {
            b.cx(step0_ok, d_p[0]);

            for s in 0..m_lim {
                let qs_w = fib_e_bits(b_step, s);
                let q_sl = &q_tmp[..qs_w];
                let mut free_pad: Vec<QubitId> = Vec::with_capacity((b_step - qs_w) + e_fib + m_lim);
                free_pad.extend_from_slice(&q_tmp[qs_w..]);
                for future_e in &e_hist[s + 1..] {
                    free_pad.extend_from_slice(future_e);
                }
                free_pad.extend_from_slice(&ok[s + 1..]);
                let mut s_pool = Vec::with_capacity(base_p2_pool.len() + free_pad.len());
                s_pool.extend_from_slice(base_p2_pool);
                s_pool.extend_from_slice(&free_pad);
                let pool = &s_pool;
                let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
                // ok[s] = prev_ok & !([b_p == a_col] & [d_p == c_col])
                for i in 0..b_step {
                    b.cx(a_col[i], b_p[i]);
                    b.cx(c_col[i], d_p[i]);
                }
                b.cx(prev_ok, ok[s]);
                let mut eq_ctrls = Vec::with_capacity(1 + 2 * b_step);
                eq_ctrls.push(prev_ok);
                for &q in &b_p { b.x(q); eq_ctrls.push(q); }
                for &q in &d_p { b.x(q); eq_ctrls.push(q); }
                mcx_pool(b, &eq_ctrls, ok[s], pool, p_reg);
                for &q in &d_p { b.x(q); }
                for &q in &b_p { b.x(q); }
                for i in 0..b_step {
                    b.cx(a_col[i], b_p[i]);
                    b.cx(c_col[i], d_p[i]);
                }

                // Divide u // v and dw // v gated directly on ok[s] (no rejected steps to undo!)
                let wu = if s == 0 { w } else { w - fib_v_drop(s - 1) };
                let wv = w - fib_v_drop(s);
                div_rem_nr_with_pad(b, &u_reg[..wu], &v_reg[..wv], q_sl, Some(ok[s]), c0, h, base_p2_pool, p_reg, &free_pad);
                if s + 1 == m_lim && e_hist[s].len() == 1 {
                    ge_probe_pool(b, &dw_reg[..wu], &v_reg[..wv], e_hist[s][0], Some(ok[s]), c0, pool, p_reg);
                } else {
                    div_rem_nr_with_pad(b, &dw_reg[..wu], &v_reg[..wv], &e_hist[s], Some(ok[s]), c0, h, base_p2_pool, p_reg, &free_pad);
                }

                if write_pl {
                    let eh = &e_hist[s];
                    if s == 0 {
                        for i in 0..eh.len() { b.cx(eh[i], b_pl_col[i]); }
                    } else {
                        add_prod_signed(b, &b_pl_col, &a_pl_col, q_sl, false, c0, h, pool, p_reg);
                        add_uncontrolled_tail(b, false, &b_pl_col[..eh.len()], eh, &b_pl_col[eh.len()..], c0, h, pool, p_reg);
                    }
                }

                // Update (b_p, d_p) and erase q_sl -> |0>
                if s == 0 {
                    cswap_regs(b, ok[0], &b_p, q_sl);
                } else if s == 1 {
                    let mut d_ctrls = Vec::with_capacity(b_step);
                    d_ctrls.push(ok[1]);
                    for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                    mcx_pool(b, &d_ctrls, tmp, pool, p_reg);
                    for &q in &d_p[1..] { b.x(q); }
                    b.cx(tmp, b_p[0]);
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, base_p2_pool, p_reg, &free_pad);
                    add_const_1_pool(b, &b_p, Some(tmp), false, pool, p_reg);
                    let mut d_ctrls2 = Vec::with_capacity(b_step);
                    d_ctrls2.push(ok[1]);
                    for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                    mcx_pool(b, &d_ctrls2, tmp, pool, p_reg);
                    for &q in &d_p[1..] { b.x(q); }
                } else {
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, base_p2_pool, p_reg, &free_pad);
                }

                cswap_regs(b, ok[s], &u_reg[..wv], &v_reg[..wv]);
                cswap_regs(b, ok[s], &b_p, &d_p);
                if write_pl {
                    cswap_regs(b, ok[s], &a_pl_col, &b_pl_col);
                }
            }
        };

        b.begin();
        run_p2_gen(b, true);
        let part2_fwd = b.end();
        b.begin();
        run_p2_gen(b, false);
        let part2_rev = b.end();
        b.play(&part2_fwd, false);
        b.play(&part2_rev, true);

        b.free_n(&p2_extra);
        b.free(tmp);
        for eh in e_hist.iter().rev() { b.free_n(eh); }
        b.free_n(&q_tmp);
        b.free_n(&ok);
        b.free_n(&d_p);
        b.free_n(&b_p);
    }
    unprep_all_new(b, v_storage, u_ext, dw_local, hoist_lzr, hoist_lzt && st > 1);
    finish_hoist(b);
    (a_pl_col, b_pl_col, p1_emit_cp)
}

/// Stage 5 of `h_col_pl`: exact in-place reverse Euclid on `(q_sl = t_{jp}, y_sl = t_{jp-1})`
/// AND simultaneous `L`-only unwind on `(l_work, l_sign)` stopping at `y_sl < Tprev`
/// -> erases `(a_col, c_col, m_par_col, a_pl_col, b_pl_col)` to `|0>`, then restores `(q_sl, y_sl, l_work, l_sign)`!
pub fn stage5_reverse_euclid_uncompute_pl(
    b: &mut B,
    q_reg: &[QubitId],    // len ti, holds t_{jp}
    y_reg: &[QubitId],    // len ti, holds t_{jp-1}
    l_work: &[QubitId],   // len ti + 2, holds |L_{jp-1}|
    l_sign: QubitId,      // sign bit of L_{jp-1}
    sign_lane: QubitId,   // holds (jp - 1) & 1
    tprev: usize,
    ti: usize,
    b_step: usize,
    m_lim: usize,
    a_col: &[QubitId],
    c_col: &[QubitId],
    c_p_col: Option<&[QubitId]>,
    m_par_col: QubitId,
    a_pl_col: &[QubitId],
    b_pl_col: &[QubitId],
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty_l: &[QubitId], // len >= ti + 5, disjoint from q_reg, y_reg, l_work, l_sign, pool, c0, h
) {
    stage5_reverse_euclid_uncompute_pl_inner(
        b, q_reg, y_reg, l_work, l_sign, sign_lane,
        tprev, ti, b_step, m_lim, a_col, c_col, c_p_col, m_par_col, a_pl_col, b_pl_col,
        tie_mode, false, c0, h, pool, dirty_l,
    );
}

/// Top-Slice Stage 5 shift `S = tprev.saturating_sub(gap + b_step)` (Tier B, default `gap = 44`).
/// Stage 5 reverse-Euclid uncomputation runs on the top `(ti - S)` bits `[S..ti]` of `(q_reg, y_reg, l_work)`.
/// Because `s5_rev` is the exact mirror of `s5_fwd` on the identical slice, all registers and ancillas restore
/// 100% bit-exact unconditionally, while `gap = 44` has ~10^-12/shot boundary probability (0 / 4,067,066 active cols).
pub(crate) fn s5_topslice_shift(tprev: usize, b_step: usize) -> usize {
    let gap: usize = std::env::var("S5_TOPSLICE_GAP")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(44);
    if gap == 0 {
        0
    } else {
        tprev.saturating_sub(gap + b_step)
    }
}

fn stage5_reverse_euclid_uncompute_pl_inner(
    b: &mut B,
    q_reg: &[QubitId],
    y_reg: &[QubitId],
    l_work: &[QubitId],
    l_sign: QubitId,
    sign_lane: QubitId,
    tprev: usize,
    ti: usize,
    b_step: usize,
    m_lim: usize,
    a_col: &[QubitId],
    c_col: &[QubitId],
    c_p_col: Option<&[QubitId]>,
    m_par_col: QubitId,
    a_pl_col: &[QubitId],
    b_pl_col: &[QubitId],
    tie_mode: TieMode,
    l_already_twos_comp: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty_l: &[QubitId],
) {
    let s5_shift = s5_topslice_shift(tprev, b_step);
    let q_reg = &q_reg[s5_shift..ti];
    let y_reg = &y_reg[s5_shift..ti];
    let l_work = &l_work[s5_shift..ti + 2];
    let tprev = tprev - s5_shift;
    let ti = ti - s5_shift;
    let tie_mode = if s5_shift > 0 { TieMode::Zero } else { tie_mode };
    let tprev_cut = if tprev > 0 { tprev } else { 1 };
    let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
    l_ext.extend_from_slice(l_work);
    l_ext.push(l_sign);

    // Hoist k_odd_q probe BEFORE allocating ra..rd/e_hist to save 24+ Q!
    let k_odd_q = if tie_mode == TieMode::ExactFromLowProbe { Some(b.alloc()) } else { None };
    if let Some(kq) = k_odd_q {
        let p_lp = b.alloc_n(extra_pool(b, lehmer_q_cap(), 6 * q_reg.len() + 38, 32).max(1));
        low_euclid_parity_probe(b, q_reg, y_reg, kq, c0, h, &p_lp, dirty_l);
        b.free_n(&p_lp);
    }
    let cap = lehmer_q_cap();
    // Direct-write Stage 5 PL (V9-E): s==0 writes q_0 directly into rb (unconditionally |0>!),
    // s==1 writes q_1 directly into rd (unconditionally |0> after 0-T cx(!ok[0], rd[0])!) -> DELETES q_hist[0] & q_hist[1] (-2*B Q!)!
    let qh_w = |s: usize| -> usize {
        let w = fib_e_bits(b_step, s);
        if s < 2 || w == 1 { 0 } else { w }
    };
    let hist_e_sum: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
    let hist_q_sum: usize = (0..m_lim).map(qh_w).sum();
    const FIB_S5: [usize; 18] = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597];
    let mut s5_min_qh = 1usize;
    let mut s5_min_qt = 1usize;
    let mut s5_min_bq = 1usize;
    let mut can_borrow_q_s5 = true;
    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        let future_e: usize = (s + 1..m_lim).map(|k| fib_e_bits(b_step, k)).sum();
        let future_q: usize = (s + 1..m_lim).map(qh_w).sum();
        let fut_ok = m_lim - 1 - s;
        let f_sh = (usize::BITS - 1 - FIB_S5[(s + 2).min(17)].leading_zeros()) as usize;
        let y_w_s = ti.saturating_sub(f_sh).max(tprev_cut).min(ti);
        let y_z = ti - y_w_s;
        let s_int_z = if s == 0 { 3 * b_step - 2 } else if s == 1 { b_step - 1 } else { 0 };
        if !(qs_w == 1 && s >= 2) {
            s5_min_qh = s5_min_qh.max((qs_w + 1).saturating_sub(future_q + future_e + fut_ok + y_z + s_int_z));
            s5_min_qt = s5_min_qt.max((qs_w + 1).saturating_sub((if s < 2 { b_step } else { b_step - qs_w }) + future_e + fut_ok + y_z + s_int_z));
            if s >= 2 {
                let fut_tot = future_e + fut_ok + y_z;
                if fut_tot < qs_w {
                    can_borrow_q_s5 = false;
                }
                s5_min_bq = s5_min_bq.max((qs_w + 1).saturating_sub(fut_tot.saturating_sub(qs_w)));
            } else {
                s5_min_bq = s5_min_bq.max((qs_w + 1).saturating_sub(future_e + fut_ok + y_z + s_int_z));
            }
        }
    }
    // Deleted a_rec + b_rec (-2*b_step Q!): subtract directly from a_pl_col/b_pl_col ONCE on forward pass!
    let body_qh = 4 * b_step + m_lim + hist_q_sum + hist_e_sum + 3;
    let avail_qh = cap.saturating_sub(b.live as usize + body_qh) + pool.len();
    let use_q_hist = (b.live as usize + body_qh + s5_min_qh) <= cap && (avail_qh + 4 >= ti || hist_q_sum == 0 || b_step <= 3);
    // Zero-q_tmp borrow mode: when !use_q_hist, s==0/1 write directly into rb/rd and s>=2 borrows q_sl from free_pad[..qs_w]!
    let borrow_q_s5 = !use_q_hist && can_borrow_q_s5;

    let ra = b.alloc_n(b_step);
    let rb = b.alloc_n(b_step);
    let rc = b.alloc_n(b_step);
    let rd = b.alloc_n(b_step);
    let m_par_s5 = b.alloc();
    let s_cur_neg = b.alloc();
    let ok = b.alloc_n(m_lim);
    let q_hist: Vec<Vec<QubitId>> = if use_q_hist {
        (0..m_lim).map(|s| b.alloc_n(qh_w(s))).collect()
    } else {
        vec![]
    };
    let q_tmp = if use_q_hist || borrow_q_s5 { vec![] } else { b.alloc_n(b_step) };
    let e_hist: Vec<Vec<QubitId>> = (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect();
    let g_tmp = b.alloc(); // disjoint from q_ge when !ungated_s5_q
    let s5_min = if use_q_hist { s5_min_qh } else if borrow_q_s5 { s5_min_bq } else { s5_min_qt };
    let s5_extra = b.alloc_n(extra_pool(b, cap, 0, 256).max(s5_min));
    let mut s5_pool = pool.to_vec();
    s5_pool.extend_from_slice(&s5_extra);
    // V11-3b: Hoist q_ge from s5_pool (0 extra peak Q!) -> enables ungated zero-tail div_rem_nr(None) on q_reg // y_reg!
    let ungated_s5_q = s5_pool.len() >= s5_min + 1;
    let (q_ge, base_s5_pool) = if ungated_s5_q {
        let q = s5_pool[s5_pool.len() - 1];
        (q, &s5_pool[..s5_pool.len() - 1])
    } else {
        (g_tmp, &s5_pool[..])
    };

    let sub_q_with_tie = |b: &mut B, tp: &[QubitId]| match tie_mode {
        TieMode::ExactFromParity => {
            b.x(c0);
            b.cx(s_cur_neg, c0);
            add_uncontrolled_tail(b, true, &l_ext[..ti], q_reg, &l_ext[ti..], c0, h, tp, dirty_l);
            b.cx(s_cur_neg, c0);
            b.x(c0);
        }
        TieMode::ExternalParity(kp) => {
            b.cx(kp, c0);
            add_uncontrolled_tail(b, true, &l_ext[..ti], q_reg, &l_ext[ti..], c0, h, tp, dirty_l);
            b.cx(kp, c0);
        }
        TieMode::ExactFromLowProbe => {
            let kq = k_odd_q.unwrap();
            b.cx(kq, c0);
            add_uncontrolled_tail(b, true, &l_ext[..ti], q_reg, &l_ext[ti..], c0, h, tp, dirty_l);
            b.cx(kq, c0);
        }
        TieMode::Zero | TieMode::Step0LowProbeOnly | TieMode::Step0ExternalAndUncompute(_) => {
            add_uncontrolled_tail(b, true, &l_ext[..ti], q_reg, &l_ext[ti..], c0, h, tp, dirty_l);
        }
    };
    // Exact fused Z_s -> Z_{s+1} = -(W' - y_reg) - tie_bit = (~W') + y_reg + (1 - tie_bit) mod 2^N!
    // Deletes 120-bit add_const_1_pool (neg_with_tie) on EVERY s < m_lim - 1 step!
    let adv_z_with_tie = |b: &mut B, y_w_s: usize, tp: &[QubitId]| {
        for &q in &l_ext { b.x(q); }
        match tie_mode {
            TieMode::ExactFromParity => {
                b.cx(s_cur_neg, c0);
                add_uncontrolled_tail(b, false, &l_ext[..y_w_s], &y_reg[..y_w_s], &l_ext[y_w_s..], c0, h, tp, dirty_l);
                b.cx(s_cur_neg, c0);
            }
            TieMode::ExternalParity(kp) => {
                b.x(c0);
                b.cx(kp, c0);
                add_uncontrolled_tail(b, false, &l_ext[..y_w_s], &y_reg[..y_w_s], &l_ext[y_w_s..], c0, h, tp, dirty_l);
                b.cx(kp, c0);
                b.x(c0);
            }
            TieMode::ExactFromLowProbe => {
                let kq = k_odd_q.unwrap();
                b.x(c0);
                b.cx(kq, c0);
                add_uncontrolled_tail(b, false, &l_ext[..y_w_s], &y_reg[..y_w_s], &l_ext[y_w_s..], c0, h, tp, dirty_l);
                b.cx(kq, c0);
                b.x(c0);
            }
            TieMode::Zero | TieMode::Step0LowProbeOnly | TieMode::Step0ExternalAndUncompute(_) => {
                b.x(c0);
                add_uncontrolled_tail(b, false, &l_ext[..y_w_s], &y_reg[..y_w_s], &l_ext[y_w_s..], c0, h, tp, dirty_l);
                b.x(c0);
            }
        }
    };

    let do_init = |b: &mut B, bp: &[QubitId]| {
        b.cx(sign_lane, s_cur_neg);
        b.x(s_cur_neg);
        if !l_already_twos_comp {
            neg_mod2k_pool(b, l_work, Some(l_sign), bp, dirty_l);
            for &q in &l_ext { b.cx(s_cur_neg, q); }
        }
        // Carry +s_cur_neg folded into +y_reg via c0 -> DELETES 2x 130-bit neg_mod2k_pool(&l_ext, Some(s_cur_neg))! (credit: t3j 055bc05)
        b.cx(s_cur_neg, c0);
        add_uncontrolled_tail(b, false, &l_ext[..ti], y_reg, &l_ext[ti..], c0, h, bp, dirty_l);
        b.cx(s_cur_neg, c0);
        b.x(ra[0]);
        b.x(rd[0]);
    };

    let run_step = |b: &mut B, s: usize, erase_pl: bool, bp: &[QubitId]| {
        let qs_w = fib_e_bits(b_step, s);
        let f_sh = (usize::BITS - 1 - FIB_S5[(s + 2).min(17)].leading_zeros()) as usize;
        let q_w_s = if s == 0 { ti } else { ti.saturating_sub(fib_v_drop(s - 1)).max(tprev_cut).min(ti) };
        let l_w_s = (q_w_s + 1).min(ti + 2);
        let y_w_s = ti.saturating_sub(f_sh).max(tprev_cut).min(ti);
        let y_zeros = &y_reg[y_w_s..ti];
        let mut free_pad: Vec<QubitId> = Vec::with_capacity(hist_q_sum + hist_e_sum + m_lim + y_zeros.len() + b_step);
        if use_q_hist {
            for qh in &q_hist[s + 1..] { free_pad.extend_from_slice(qh); }
        } else if !borrow_q_s5 {
            if s < 2 {
                free_pad.extend_from_slice(&q_tmp);
            } else {
                free_pad.extend_from_slice(&q_tmp[qs_w..]);
            }
        }
        for future_e in &e_hist[s + 1..] {
            free_pad.extend_from_slice(future_e);
        }
        free_pad.extend_from_slice(&ok[s + 1..]);
        free_pad.extend_from_slice(y_zeros);

        // Strictly internal zeroed matrix wires at s == 0, 1 (excluding rb at s==0 and rd at s==1 since they hold q_0/q_1 directly!):
        let mut div_pad_extra: Vec<QubitId> = Vec::new();
        if s == 0 {
            div_pad_extra.extend_from_slice(&ra[1..]);
            div_pad_extra.extend_from_slice(&rc);
            div_pad_extra.extend_from_slice(&rd[1..]);
        } else if s == 1 {
            if !ungated_s5_q {
                div_pad_extra.extend_from_slice(&rb[1..]);
            }
            div_pad_extra.extend_from_slice(&rc[1..]);
        }
        let mut l_pad_s: Vec<QubitId> = Vec::with_capacity(free_pad.len() + div_pad_extra.len());
        l_pad_s.extend_from_slice(&free_pad);
        l_pad_s.extend_from_slice(&div_pad_extra);

        let mut u_pad: Vec<QubitId> = Vec::with_capacity(l_pad_s.len() + e_hist[s].len());
        u_pad.extend_from_slice(&l_pad_s);
        u_pad.extend_from_slice(&e_hist[s]);
        let mut u_pool = Vec::with_capacity(bp.len() + u_pad.len());
        u_pool.extend_from_slice(bp);
        u_pool.extend_from_slice(&u_pad);

        let mut l_pool = Vec::with_capacity(bp.len() + l_pad_s.len());
        l_pool.extend_from_slice(bp);
        l_pool.extend_from_slice(&l_pad_s);

        let mut s_pool = Vec::with_capacity(bp.len() + free_pad.len());
        s_pool.extend_from_slice(bp);
        s_pool.extend_from_slice(&free_pad);
        let pool = &s_pool;

        if tprev_cut < y_w_s {
            nz_probe_pool(b, &y_reg[tprev_cut..y_w_s], ok[s], None, &u_pool, dirty_l);
        }
        if qs_w == 1 && s >= 2 {
            if s + 1 == m_lim {
                sub_q_with_tie(b, &u_pool);
                add_uncontrolled_tail(b, false, &l_ext[..y_w_s], &y_reg[..y_w_s], &l_ext[y_w_s..], c0, h, &u_pool, dirty_l);
                b.x(l_ext[ti + 2]);
                b.and_c(ok[s], l_ext[ti + 2], g_tmp);
                ge_probe_pool(b, &l_ext[..l_w_s], &y_reg[..y_w_s], e_hist[s][0], Some(g_tmp), c0, pool, dirty_l);
                b.and_u(ok[s], l_ext[ti + 2], g_tmp);
                b.x(l_ext[ti + 2]);
            } else {
                // q_s == ok[s] identically for any qs_w == 1 (s >= 2): skip div_rem_nr on q_reg and q_hist[s]!
                csub_fast(b, ok[s], &q_reg[..q_w_s], &y_reg[..y_w_s], q_w_s, c0, h, &u_pool, dirty_l);
                sub_q_with_tie(b, &u_pool);
                b.x(l_ext[ti + 2]);
                b.and_c(ok[s], l_ext[ti + 2], g_tmp);
                div_rem_nr_with_pad(b, &l_ext[..l_w_s], &y_reg[..y_w_s], &e_hist[s], Some(g_tmp), c0, h, bp, dirty_l, &free_pad);
                b.and_u(ok[s], l_ext[ti + 2], g_tmp);
                b.x(l_ext[ti + 2]);
                adv_z_with_tie(b, y_w_s, pool);
                cswap_regs(b, ok[s], &q_reg[..y_w_s], &y_reg[..y_w_s]);
            }
            if erase_pl {
                csub_fast(b, e_hist[s][0], a_pl_col, &ra, b_step, c0, h, pool, dirty_l);
                csub_fast(b, e_hist[s][0], b_pl_col, &rc, b_step, c0, h, pool, dirty_l);
            }
            cadd_fast(b, ok[s], &rb, &ra, b_step, c0, h, pool, dirty_l);
            cadd_fast(b, ok[s], &rd, &rc, b_step, c0, h, pool, dirty_l);
            cswap_regs(b, ok[s], &ra, &rb);
            cswap_regs(b, ok[s], &rc, &rd);
            b.cx(ok[s], m_par_s5);
            b.cx(ok[s], s_cur_neg);
            if let Some(kq) = k_odd_q { b.cx(ok[s], kq); }
            if let TieMode::ExternalParity(kp) = tie_mode { b.cx(ok[s], kp); }
            return;
        }
        if s == 0 {
            // rb is unconditionally |0> -> write q_0 directly into rb (ungated None when q_ge hoisted!)
            if ungated_s5_q && q_w_s <= y_w_s + b_step {
                div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], &rb, None, c0, h, bp, dirty_l, &u_pad);
            } else {
                div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], &rb, Some(ok[0]), c0, h, bp, dirty_l, &u_pad);
            }
        } else if s == 1 {
            // Flip rd[0] on !ok[0] -> rd is unconditionally |0> -> write q_1 directly into rd[..qs_w]!
            b.x(ok[0]);
            b.cx(ok[0], rd[0]);
            b.x(ok[0]);
            if ungated_s5_q && q_w_s <= y_w_s + qs_w {
                div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], &rd[..qs_w], None, c0, h, bp, dirty_l, &u_pad);
            } else {
                div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], &rd[..qs_w], Some(ok[1]), c0, h, bp, dirty_l, &u_pad);
            }
        } else if borrow_q_s5 {
            // Borrow q_sl from free_pad[..qs_w], divide q_reg // y_reg, immediately update (rb, rd) & erase q_sl -> |0>
            // BEFORE sub_q_with_tie, l_ext // y_reg, and adv_z_with_tie!
            let q_sl = &free_pad[..qs_w];
            let mut bq_pad: Vec<QubitId> = Vec::with_capacity(free_pad.len() - qs_w + e_hist[s].len());
            bq_pad.extend_from_slice(&free_pad[qs_w..]);
            bq_pad.extend_from_slice(&e_hist[s]);
            let mut bq_pool = Vec::with_capacity(bp.len() + bq_pad.len());
            bq_pool.extend_from_slice(bp);
            bq_pool.extend_from_slice(&bq_pad);

            div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], q_sl, Some(ok[s]), c0, h, bp, dirty_l, &bq_pad);
            add_prod_signed(b, &rd, &rc, q_sl, false, c0, h, &bq_pool, dirty_l);
            div_rem_nr_inv_zero_q_with_pad(b, &rb, &ra, q_sl, Some(ok[s]), c0, h, bp, dirty_l, &bq_pad);
        } else {
            let q_sl: &[QubitId] = if use_q_hist { &q_hist[s] } else { &q_tmp[..qs_w] };
            if use_q_hist && ungated_s5_q && q_w_s <= y_w_s + qs_w {
                div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], q_sl, None, c0, h, bp, dirty_l, &u_pad);
            } else {
                div_rem_nr_with_pad(b, &q_reg[..q_w_s], &y_reg[..y_w_s], q_sl, Some(ok[s]), c0, h, bp, dirty_l, &u_pad);
            }
        }

        // UNGATED Telescoped W = Z_s - t_{k-1} - tie_bit (tie_bit folded into c0 for 0 extra T!)
        sub_q_with_tie(b, &u_pool);

        b.x(l_ext[ti + 2]);
        b.and_c(ok[s], l_ext[ti + 2], g_tmp);
        div_rem_nr_with_pad(b, &l_ext[..l_w_s], &y_reg[..y_w_s], &e_hist[s], Some(g_tmp), c0, h, bp, dirty_l, &l_pad_s);
        b.and_u(ok[s], l_ext[ti + 2], g_tmp);
        b.x(l_ext[ti + 2]);

        // Advance Z_s -> Z_{s+1} = (~W') + y_reg + (1 - tie_bit) mod 2^N (0 extra T for tie, zero add_const_1_pool!)
        if s + 1 < m_lim {
            adv_z_with_tie(b, y_w_s, &l_pool);
        }

        // Directly erase a_pl_col -= e_hist[s] * ra, b_pl_col -= e_hist[s] * rc ONCE on forward pass (0 a_rec/b_rec!)
        if erase_pl {
            if s == 0 {
                add_uncontrolled_tail(b, true, a_pl_col, &e_hist[0], &[], c0, h, &l_pool, dirty_l);
            } else if s == 1 {
                add_prod_signed(b, a_pl_col, &ra, &e_hist[1], true, c0, h, &l_pool, dirty_l);
                add_uncontrolled_tail(b, true, &b_pl_col[..e_hist[1].len()], &e_hist[1], &b_pl_col[e_hist[1].len()..], c0, h, &l_pool, dirty_l);
            } else {
                add_prod_signed(b, a_pl_col, &ra, &e_hist[s], true, c0, h, pool, dirty_l);
                add_prod_signed(b, b_pl_col, &rc, &e_hist[s], true, c0, h, pool, dirty_l);
            }
        }

        cswap_regs(b, ok[s], &q_reg[..y_w_s], &y_reg[..y_w_s]);
        if s == 0 {
            // rb ALREADY holds q_0!
        } else if s == 1 {
            // rd[..qs_w] ALREADY holds q_1! Update rb += (ok[1] ? q_1 : 0) * ra and restore rd[0] on !ok[0]!
            if ungated_s5_q && q_w_s <= y_w_s + qs_w {
                if pool.len() >= qs_w + 1 {
                    let q_ok = &pool[..qs_w];
                    let p_r = &pool[qs_w..];
                    for i in 0..qs_w { b.and_c(ok[1], rd[i], q_ok[i]); }
                    add_prod_signed(b, &rb, &ra, q_ok, false, c0, h, p_r, dirty_l);
                    for i in (0..qs_w).rev() { b.and_u(ok[1], rd[i], q_ok[i]); }
                } else {
                    for k in 0..qs_w.min(b_step) {
                        b.and_c(ok[1], rd[k], g_tmp);
                        cadd_fast(b, g_tmp, &rb[k..], &ra[..b_step - k], b_step - k, c0, h, pool, dirty_l);
                        b.and_u(ok[1], rd[k], g_tmp);
                    }
                }
            } else {
                add_prod_signed(b, &rb, &ra, &rd[..qs_w], false, c0, h, pool, dirty_l);
            }
            b.x(ok[0]);
            b.cx(ok[0], rd[0]);
            b.x(ok[0]);
        } else if !borrow_q_s5 {
            let q_sl: &[QubitId] = if use_q_hist { &q_hist[s] } else { &q_tmp[..qs_w] };
            if use_q_hist {
                if ungated_s5_q && q_w_s <= y_w_s + qs_w {
                    if pool.len() >= qs_w + 1 {
                        let q_ok = &pool[..qs_w];
                        let p_r = &pool[qs_w..];
                        for i in 0..qs_w { b.and_c(ok[s], q_sl[i], q_ok[i]); }
                        add_prod_signed(b, &rb, &ra, q_ok, false, c0, h, p_r, dirty_l);
                        add_prod_signed(b, &rd, &rc, q_ok, false, c0, h, p_r, dirty_l);
                        for i in (0..qs_w).rev() { b.and_u(ok[s], q_sl[i], q_ok[i]); }
                    } else {
                        for k in 0..qs_w.min(b_step) {
                            b.and_c(ok[s], q_sl[k], g_tmp);
                            cadd_fast(b, g_tmp, &rb[k..], &ra[..b_step - k], b_step - k, c0, h, pool, dirty_l);
                            cadd_fast(b, g_tmp, &rd[k..], &rc[..b_step - k], b_step - k, c0, h, pool, dirty_l);
                            b.and_u(ok[s], q_sl[k], g_tmp);
                        }
                    }
                } else {
                    add_prod_signed(b, &rb, &ra, q_sl, false, c0, h, pool, dirty_l);
                    add_prod_signed(b, &rd, &rc, q_sl, false, c0, h, pool, dirty_l);
                }
            } else {
                add_prod_signed(b, &rd, &rc, q_sl, false, c0, h, pool, dirty_l);
                div_rem_nr_inv_zero_q_with_pad(b, &rb, &ra, q_sl, Some(ok[s]), c0, h, bp, dirty_l, &free_pad);
            }
        }
        cswap_regs(b, ok[s], &ra, &rb);
        cswap_regs(b, ok[s], &rc, &rd);
        b.cx(ok[s], m_par_s5);
        b.cx(ok[s], s_cur_neg);
        if let Some(kq) = k_odd_q { b.cx(ok[s], kq); }
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(ok[s], kp); }
    };

    // Forward pass (simultaneously zeroes a_pl_col & b_pl_col -> |0>!)
    // Keep Stage 5 pools strictly disjoint from output cols (a_col, c_col, c_p_col, m_par_col, a_pl_col, b_pl_col)
    // so any rare S1.0/S1.1 mismatch residual can never be silently reset by Hmr(and_u) into a cl=0 phase-only failure!
    // During do_init (before ra[0]/rd[0] are set), all internal Stage 5 scratch regs are |0> -> lend for saturated andc! (credit: t3j 055bc05)
    let mut init_pool: Vec<QubitId> = Vec::with_capacity(base_s5_pool.len() + 4 * b_step + m_lim + hist_e_sum + hist_q_sum + b_step + 2);
    init_pool.extend_from_slice(base_s5_pool);
    init_pool.extend_from_slice(&ra);
    init_pool.extend_from_slice(&rb);
    init_pool.extend_from_slice(&rc);
    init_pool.extend_from_slice(&rd);
    init_pool.push(m_par_s5);
    init_pool.extend_from_slice(&ok);
    for eh in &e_hist { init_pool.extend_from_slice(eh); }
    init_pool.extend_from_slice(&q_tmp);
    for qh in &q_hist { init_pool.extend_from_slice(qh); }
    if ungated_s5_q {
        nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, &init_pool, dirty_l);
    }
    b.begin();
    do_init(b, &init_pool);
    let init_rec = b.end();
    b.play(&init_rec, false);
    for s in 0..m_lim {
        run_step(b, s, true, base_s5_pool);
    }

    // Erase (a_col, c_col, c_p_col, m_par_col) -> |0>!
    if !ungated_s5_q {
        nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, base_s5_pool, dirty_l);
    }
    for i in 0..b_step {
        b.ccx(q_ge, rc[i], a_col[i]);
        b.ccx(q_ge, ra[i], c_col[i]);
    }
    if let Some(cp) = c_p_col {
        if ungated_s5_q {
            if m_lim > 0 {
                b.and_c(q_ge, ok[0], g_tmp);
                for i in 0..b_step {
                    b.ccx(g_tmp, rb[i], cp[i]);
                }
                b.and_u(q_ge, ok[0], g_tmp);
            }
        } else {
            for i in 0..b_step {
                b.ccx(q_ge, rb[i], cp[i]);
            }
        }
    }
    b.cx(q_ge, m_par_col);
    b.ccx(q_ge, m_par_s5, m_par_col);
    if !ungated_s5_q {
        nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, base_s5_pool, dirty_l);
    }

    // Reverse pass (exact mirror of forward pass minus erase_pl, using strictly disjoint base_s5_pool!)
    for s in (0..m_lim).rev() {
        b.begin();
        run_step(b, s, false, base_s5_pool);
        let step_rec = b.end();
        b.play(&step_rec, true);
    }
    b.play(&init_rec, true);
    if ungated_s5_q {
        nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, &init_pool, dirty_l);
    }

    b.free_n(&s5_extra);
    b.free(g_tmp);
    for eh in e_hist.iter().rev() { b.free_n(eh); }
    b.free_n(&q_tmp);
    for qh in q_hist.iter().rev() { b.free_n(qh); }
    b.free_n(&ok);
    b.free(s_cur_neg);
    b.free(m_par_s5);
    b.free_n(&rd);
    b.free_n(&rc);
    b.free_n(&rb);
    b.free_n(&ra);
    if let Some(kq) = k_odd_q {
        let p_lp = b.alloc_n(extra_pool(b, lehmer_q_cap(), 6 * q_reg.len() + 38, 32).max(1));
        low_euclid_parity_probe(b, q_reg, y_reg, kq, c0, h, &p_lp, dirty_l);
        b.free_n(&p_lp);
        b.free(kq);
    }
}

/// Complete Macro-Block Payload Column `h_col_pl` (default `ExactFromParity`, no extra parity lane).
pub fn h_col_pl(
    b: &mut B,
    ring: &[QubitId],  // exact len 256!
    q_reg: &[QubitId], // len >= ti
    p_reg: &[QubitId], // exact len 259!
    cs: &ColSpec,
    sign_lane: QubitId,
) {
    h_col_pl_mode(b, ring, q_reg, p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
}

/// Parameterized Macro-Block Payload Column `h_col_pl_mode`:
///   - `s_parity`: parity lane controlling `s_k` sign of `L` (flipped by `m_par_col`)
///   - `extra_par`: optional second parity lane also flipped by `m_par_col` (tracks `s_y` during `T1`'s `H_pl^{-1}`)
///   - `tie_mode`: `ExactFromParity`, `Zero`, or `ExactFromLowProbe`
pub fn h_col_pl_mode(
    b: &mut B,
    ring: &[QubitId],  // exact len 256!
    q_reg: &[QubitId], // len >= ti
    p_reg: &[QubitId], // exact len 259!
    cs: &ColSpec,
    sign_lane: QubitId,
    extra_par: Option<QubitId>,
    tie_mode: TieMode,
) {
    assert_eq!(ring.len(), 256);
    assert_eq!(p_reg.len(), 259);
    let (tprev, ti, b_step, w, q0_bits_raw, m_lim, emax, tail) =
        (cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim, cs.emax, cs.tail);
    let q0_bits = q0_bits_raw.min(ti + 1); // Exact: step0_ok==1 => q0 < 2^{ti} and u0/d0 > 0.5 => sh0 <= ti < ti + 1!
    let a_len = 256 - tprev;
    let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
    let d_base: &[QubitId] = &p_reg[0..a_len];
    let l_sign = p_reg[258];

    let c0 = b.alloc();
    let h = b.alloc();
    let step0_ok = b.alloc();

    // dirty_l: disjoint from l_work, l_sign, y_sl, q_sl, pool, c0, h (uses r_sl + d_base -> >= 256 wires!)
    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(2 * a_len);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(d_base);

    let t0 = b.tof;
    // Allocate y_ovf BEFORE Step 1.0 at tprev == 0 (since t_1 = 1 lands in y_ovf[0]!);
    // defer l_pad (b_step - 2 Q) inside step0_predict_and_advance_pl until AFTER step0_predict_q0_fused!
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };

    // --- Stage 1.0: Step 0 on (r, t) + Step 0 (k = j) on (d, L) ---
    let w0 = if tprev >= 126 { 20usize } else if tprev >= 123 { 21usize } else if tprev >= 121 { 22usize } else if tprev >= 118 { 23usize } else if tprev >= 111 { 24usize } else if tprev >= 104 { 25usize } else if tprev >= 97 { 26usize } else if tprev >= 45 { 27usize } else { 28usize };
    let w0_fit = lehmer_q_cap().saturating_sub(b.live as usize + q0_bits + 13) / 2;
    let w0 = w0.max(w0_fit.min(26));
    let mut l_pad = step0_predict_and_advance_pl(
        b, &r_sl, &y_base,
        if tprev == 0 { Some(&y_ovf) } else { None },
        &q_sl, p_reg,
        tprev, ti, w0, q0_bits, step0_ok, sign_lane, tie_mode, c0, h, &dirty_l,
    );
    let t1 = b.tof; let p1 = b.peak;

    // For B == 1, allocate l_pad now; for B >= 2, defer remaining l_pad (top 2 bits!) AND y_ovf until AFTER S1.1 (-2 Q at S1.1 peak!)
    if b_step == 1 {
        l_pad = b.alloc_n(1);
    }

    // l_work for B == 1 only (rebuilt for B >= 2 after S1.1 allocates remaining l_pad!)
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 2) { l_work.push(p_reg[257 - k]); }
    l_work.extend_from_slice(&l_pad);

    // === ULTRA-LEAN B == 1 FAST PATH (ZERO Lehmer loop, ZERO Stage 5 reverse Euclid!) ===
    if b_step == 1 {
        if tprev >= 1 { y_ovf = b.alloc_n(1); }
        let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
        y_sl.extend_from_slice(&y_base);
        y_sl.extend_from_slice(&y_ovf);
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(2 * ti + tprev + b_step + 3);
        dirty_d.extend_from_slice(&y_sl);
        dirty_d.extend_from_slice(&q_sl);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        dirty_d.extend_from_slice(&l_pad);
        let m_p = b.alloc();
        // 1. Compute m_p = step0_ok & [y_sl + q_sl < 2^{ti}] & [bit 257 of r_sl * (2*q_sl + y_sl) == 0]
        {
            let sum_ovf = b.alloc();
            let sum_fits = b.alloc();
            let acc = b.alloc_n(40);
            let p_b1 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            let mut y_ext = Vec::with_capacity(ti + 1);
            y_ext.extend_from_slice(&y_sl);
            y_ext.push(sum_ovf);

            b.begin();
            cadd_fast(b, step0_ok, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, p_reg);
            b.x(sum_ovf);
            b.and_c(step0_ok, sum_ovf, sum_fits);
            b.x(sum_ovf);
            // When sum_fits == 1: y_ext = y_sl + q_sl < 2^{ti} (sum_ovf == 0), so y_ext + q_sl = 2*q_sl + y_sl < 2^{ti+1}!
            cadd_fast(b, sum_fits, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, p_reg);
            top_prod_acc_signed_zero_out(b, &acc, &r_sl, &y_ext, 258 - 40, false, c0, h, &p_b1, p_reg);
            let b1_rec = b.end();

            b.play(&b1_rec, false);
            b.x(acc[39]);
            b.ccx(sum_fits, acc[39], m_p);
            b.x(acc[39]);
            b.play(&b1_rec, true);

            b.free_n(&p_b1);
            b.free_n(&acc);
            b.free(sum_fits);
            b.free(sum_ovf);
        }

        // 2. Compute e_bit = m_p & [d_j * t_j + r_j * t_{j+1} >= p] (Corollary 1c: exact 1-bit payload criterion without r_{j+1}!)
        let e_bit = b.alloc();
        {
            let w_e = 40usize; // 40-bit signed -> < 2^{-39} even under large q0!
            let u_ext = b.alloc_n(w_e + 1); // u_ext[w_e] is overflow bit >= 2^{256}
            let p_e = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            let mut dirty_e1: Vec<QubitId> = Vec::with_capacity(ti + tprev + 10);
            dirty_e1.extend_from_slice(&q_sl);
            dirty_e1.extend_from_slice(&p_reg[a_len..]);
            dirty_e1.extend_from_slice(&l_pad);
            let mut dirty_e2: Vec<QubitId> = Vec::with_capacity(a_len + tprev + 10);
            dirty_e2.extend_from_slice(d_base);
            dirty_e2.extend_from_slice(&p_reg[a_len..]);
            dirty_e2.extend_from_slice(&l_pad);

            b.begin();
            top_prod_acc_signed_zero_out(b, &u_ext, &y_sl, d_base, 256 - w_e, false, c0, h, &p_e, &dirty_e1);
            top_prod_acc_signed(b, &u_ext, &r_sl, &q_sl, 256 - w_e, false, c0, h, &p_e, &dirty_e2);
            let e_rec = b.end();

            b.play(&e_rec, false);
            b.ccx(m_p, u_ext[w_e], e_bit);
            b.play(&e_rec, true);

            b.free_n(&p_e);
            b.free_n(&u_ext);
        }

        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();
        let d_sgn = b.alloc();
        let z_pad = b.alloc_n(emax);
        let full_pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 1, 256));
        let mut z_ext = Vec::with_capacity(a_len + emax);
        z_ext.extend_from_slice(&r_sl);
        z_ext.extend_from_slice(&z_pad);
        let mut d_ext = Vec::with_capacity(a_len + 1);
        d_ext.extend_from_slice(d_base);
        d_ext.push(d_sgn);
        let mut map_dirty: Vec<QubitId> = p_reg.to_vec();
        if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
            map_dirty.extend_from_slice(&q_reg[ti..]);
        }

        // 3a. Pre-subtract e_bit * r_j from d_ext (Corollary 1b: d_j - e*r_{j+1} = d_j - e*r_j + e*r_{j+2}!)
        csub_fast(b, e_bit, &d_ext, &r_sl, a_len + 1, c0, h, &full_pool, &dirty_d);

        // 3b. Direct t_j-preserving B=1 advance (credit: Lane B d4e1e07):
        //     q_sl <- t_{j+2} (y_sl stays t_j!), map_cp, then y_sl <- t_{j+1} = q_sl - y_sl!
        cadd_fast(b, m_p, &q_sl, &y_sl, ti, c0, h, &full_pool, p_reg);
        b.x(m_p); // m_par = !m_p (1 if m==1 -> r_{j+1}, 0 if m==2 -> r_{j+2}); c=&[] is literal 1!
        map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &[], m_p, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
        b.x(m_p);
        neg_mod2k_pool(b, &y_sl, Some(m_p), &full_pool, p_reg);
        cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &full_pool, p_reg);

        // 3c. Post-add e_bit * r_{j+2} to d_ext -> exact d_{j+1}, restoring d_sgn cleanly to |0>!
        cadd_fast(b, e_bit, &d_ext, &r_sl, a_len + 1, c0, h, &full_pool, &dirty_d);

        // Update sign_lane ^= step0_ok (so sign_lane holds parity for step k = j + 1!)
        b.cx(step0_ok, sign_lane);
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(step0_ok, kp); }

        // 4. Exact 1-bit L update & e_bit erasure (when m_p == 1: y_sl = t_{j+1}, q_sl = t_{j+2} = t_{j+1} + t_j,
        //    so -t_j + t_{j+1} = 2*y_sl - q_sl, and L += s_{j+1} * e_bit * y_sl!)
        {
            let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
            l_ext.extend_from_slice(&l_work);
            l_ext.push(l_sign);

            b.begin();
            // Ungated w1_prep (exact identity when m_p == 0 since e_bit == 0 & g_and == 0!)
            neg_mod2k_pool(b, &l_work, Some(l_sign), &full_pool, &dirty_l);
            neg_mod2k_pool(b, &l_ext, Some(sign_lane), &full_pool, &dirty_l);

            // l_ext += 2 * y_sl - q_sl - tie_bit (tie_bit folded into c0 for 0 extra T!)
            match tie_mode {
                TieMode::ExactFromParity => {
                    b.x(c0);
                    b.cx(sign_lane, c0);
                    add_uncontrolled_tail(b, true, &l_ext[..ti], &q_sl, &l_ext[ti..], c0, h, &full_pool, &dirty_l);
                    b.cx(sign_lane, c0);
                    b.x(c0);
                }
                TieMode::ExternalParity(kp) => {
                    b.x(c0);
                    b.cx(kp, c0);
                    add_uncontrolled_tail(b, true, &l_ext[..ti], &q_sl, &l_ext[ti..], c0, h, &full_pool, &dirty_l);
                    b.cx(kp, c0);
                    b.x(c0);
                }
                _ => {
                    add_uncontrolled_tail(b, true, &l_ext[..ti], &q_sl, &l_ext[ti..], c0, h, &full_pool, &dirty_l);
                }
            }
            add_uncontrolled_tail(b, false, &l_ext[1..1 + ti], &y_sl, &l_ext[1 + ti..], c0, h, &full_pool, &dirty_l);
            let w1_prep = b.end();

            b.play(&w1_prep, false);
            cadd_fast(b, e_bit, &l_ext[..ti + 2], &y_sl, ti + 2, c0, h, &full_pool, &dirty_l);
            // Uncompute e_bit = m_p & !l_ext[msb] & [l_ext[..ti+2] >= y_sl]!
            b.x(l_ext[ti + 2]);
            b.and_c(m_p, l_ext[ti + 2], g_and);
            ge_probe_pool(b, &l_ext[..ti + 2], &y_sl, e_bit, Some(g_and), c0, &full_pool, &dirty_l);
            b.and_u(m_p, l_ext[ti + 2], g_and);
            b.x(l_ext[ti + 2]);
            b.play(&w1_prep, true);
        }

        // Final parity update
        b.cx(m_p, sign_lane);
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(m_p, kp); }
        if let Some(ep) = extra_par {
            b.cx(step0_ok, ep);
            b.cx(m_p, ep);
        }

        b.free_n(&full_pool);
        b.free_n(&z_pad);
        b.free(d_sgn);
        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
        b.free(e_bit);

        // 5. ZERO-HISTORY UNCOMPUTE IN 2 CNOTs!
        b.cx(y_sl[tprev], m_p);
        b.cx(q_sl[tprev], step0_ok);
        b.free(m_p);
        b.free(step0_ok);

        if std::env::var("LEHMER_PROF").is_ok() {
            eprintln!("    [PL B=1 PROF tprev={}->{}] S1.0={}T(pk={}) | TOTAL={}T(pk={})", tprev, ti, t1 - t0, p1, b.tof - t0, b.peak);
        }

        b.swap(y_ovf[0], ring[255 - tprev]);
        b.free_n(&l_pad);
        b.free_n(&y_ovf);
        b.free(h);
        b.free(c0);
        return;
    }

    let a_col = b.alloc_n(b_step);
    let c_col = b.alloc_n(b_step);
    let m_par_col = b.alloc();

    // --- Stage 1.1: Read-only prediction of (a_col, c_col, [c_p_pre], m_par_col, A_col, B_col) ---
    // Exact pre_cp sizing (matches substep11_predict_only_pl_cp direct_q0/direct_q1/lzr_w=3/prep_direct_extra!)
    let pre_cp = if b_step >= 5 {
        let cap = lehmer_q_cap();
        let b_len_s = tprev.max(1);
        let gv_s = if b_len_s < 40 { 5usize } else { 4usize };
        let lzt_s = (if tprev < 64 { 22usize } else if tprev < 92 || cap >= 730 { 19usize } else { 17usize })
            .min(b_len_s.saturating_sub(1));
        let lzr_w_s = if b_step.min(a_len.saturating_sub(1)) <= 7 { 3usize } else { 4usize };
        let lzt_w_s = if b_len_s <= 1 { 0usize } else if lzt_s <= 15 { 4usize } else { 5usize };
        let e_fib_s: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
        let q_fib_no_cp_s: usize = (1..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
        let q_fib_cp_s: usize = (2..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
        let cp_body_ex = b_step + (2 * b_step).saturating_sub(q_fib_no_cp_s - q_fib_cp_s);
        let y_ovf_s = if tprev == 0 { 0 } else { b_step };
        let prep_ex = lzt_s.saturating_sub(w + 2) + lzr_w_s + 1 + lzt_w_s;
        let body_qh = ((w + 2) + 5 * b_step + y_ovf_s + m_lim + q_fib_no_cp_s + e_fib_s + 6)
            .max((w + 2) + 2 * b_step + lzr_w_s + 1 + lzt_w_s)
            .max(prep_ex);
        let p2_b5 = (w + 2) + 4 * b_step + m_lim + e_fib_s + 2;
        let p1_b5 = 3 * b_step + y_ovf_s + m_lim + q_fib_no_cp_s + 7;
        let direct_uv = (w + gv_s) + (w + 2);
        let sep_uv = w + (w + 2);
        let sep_v_need = 2 * b_step + w + (w + gv_s) + lzt_s + lzr_w_s + 1 + lzt_w_s;
        let live0 = b.live as usize;
        if (live0 + direct_uv + body_qh) <= cap {
            (live0 + direct_uv + body_qh + cp_body_ex) <= cap
        } else if (live0 + sep_v_need) <= cap && (live0 + sep_uv + body_qh + 22) <= cap {
            (live0 + sep_v_need + b_step) <= cap && (live0 + sep_uv + body_qh + cp_body_ex + 22) <= cap
        } else if (live0 + direct_uv + p2_b5.max(p1_b5)) <= cap {
            (live0 + direct_uv + (p2_b5 + b_step).max(p1_b5 + cp_body_ex)) <= cap
        } else {
            (live0 + sep_v_need + b_step) <= cap
                && (live0 + sep_uv + (p2_b5 + b_step).max(p1_b5 + cp_body_ex)) <= cap
        }
    } else {
        false
    };
    let c_p_pre = if pre_cp { b.alloc_n(b_step) } else { vec![] };
    let (a_pl_col, b_pl_col, cp_ready) = substep11_predict_only_pl_cp(
        b, &r_sl, &y_base, if tprev == 0 { Some(&y_ovf) } else { None },
        &q_sl, d_base, p_reg,
        tprev, ti, b_step, w, m_lim, step0_ok,
        &a_col, &c_col, if pre_cp { Some(&c_p_pre) } else { None }, m_par_col, c0, h, &[],
    );
    let t2 = b.tof; let p2 = b.peak;

    // Defer remaining top 2 bits of l_pad until Step D (+2 clean andc lanes across ALL of Steps A, B1, B2, B3, C!)
    // and defer y_ovf (for tprev >= 1) until Step C (+B clean andc lanes in Step A & B)!
    let y_short: &[QubitId] = if tprev == 0 { &y_ovf[0..1] } else { &y_base };
    let mut dirty_d: Vec<QubitId> = Vec::with_capacity(2 * ti + tprev + b_step + 3);
    dirty_d.extend_from_slice(&y_base);
    if tprev == 0 { dirty_d.extend_from_slice(&y_ovf); }
    dirty_d.extend_from_slice(&q_sl);
    dirty_d.extend_from_slice(&p_reg[a_len..]);
    dirty_d.extend_from_slice(&l_pad);

    // --- Stage 2-4: Direct t_j-Preserving Transport (ZERO qy_to_tj_fast_g forward/inverse, ZERO has_m2, 1.0-T/bit add_prod_signed!) ---
    let mut c_p_kept: Vec<QubitId> = vec![];
    let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
    let s24_res = {
        let need_dd = (q0_bits + 4).max(36);
        let d_extra = if dirty_d.len() < need_dd { b.alloc_n(need_dd - dirty_d.len()) } else { vec![] };
        let mut dirty_d_s2 = dirty_d.clone();
        dirty_d_s2.extend_from_slice(&d_extra);
        let dirty_d = &dirty_d_s2;

        let ec_lim = b_step - 1;
        let mut d_mul_dirty: Vec<QubitId> = dirty_d.clone();
        d_mul_dirty.extend_from_slice(&r_sl);

        // Step A: q_sl <- c_col * t_{j+1} + c_p_out * t_j (= t_{jp} < 2^{ti}, exact NO-OP when step0_ok==0 or m==0!)
        // Skips compute_c_from_bd completely when S1.1 emitted c_p_pre AND Step B / Stage 5 stay saturated!
        {
            let cap = lehmer_q_cap();
            let c_p_out = if c_p_pre.is_empty() { b.alloc_n(b_step) } else { c_p_pre };
            let ac_hist: usize = (0..m_lim).map(|s| {
                let w = fib_e_bits(b_step, s);
                if s >= 2 && w == 1 { 0 } else { w }
            }).sum();
            let ac_res_qh = 4 * b_step + m_lim + ac_hist + 9;
            let ac_res = if (b_step == 2 && m_lim == 3) || (b_step == 3 && m_lim == 4) || (b_step == 4 && m_lim == 6) {
                0
            } else if (b.live as usize + ac_res_qh) <= cap {
                ac_res_qh
            } else {
                6 * b_step + m_lim + 7
            };
            let free_b2_cp = cap.saturating_sub(b.live as usize + b_step + 1);
            let use_exact_b2 = should_use_map_cp_exact(a_len, ti, y_short.len(), emax, tail, free_b2_cp, p_reg.len());
            let cp_cost_est = match b_step { 4 => 184usize, 5 => 900, 6 => 1480, _ => 2050 };
            let hold_cost_est = if use_exact_b2 {
                let p_with = free_b2_cp.saturating_sub(ti) + 2;
                let p_no = p_with + b_step;
                let yl_s = y_short.len();
                let d_mul = a_len * (ti.min(p_no) - ti.min(p_with));
                let d_div = a_len * (yl_s.min(p_no + ti - yl_s) - yl_s.min(p_with + ti - yl_s));
                d_mul + d_div
            } else {
                let p_with = free_b2_cp.saturating_sub(emax + 6) + 2;
                let p_no = p_with + b_step;
                let l_f = a_len + emax;
                let mut dc = 0usize;
                for m_w in [ti.saturating_sub(2), y_short.len().saturating_sub(2)] {
                    for i in 0..l_f.saturating_sub(1) {
                        let nm = m_w.min(l_f - 1 - i);
                        let rem_t = l_f - 1 - i - nm;
                        let nt = if rem_t <= tail + emax { rem_t } else { tail };
                        let anc = nt.saturating_sub(2);
                        let a_no = p_no.saturating_sub(anc).min(nm);
                        let a_wi = p_with.saturating_sub(anc).min(nm);
                        dc += a_no.saturating_sub(a_wi);
                    }
                }
                dc
            };
            let map_ok_cp = if use_exact_b2 { free_b2_cp >= ti + 4 } else { free_b2_cp >= emax + 12 };
            let keep_cp = b_step >= 4
                && (b.live as usize + 4 * b_step + m_lim + 2 * ac_hist + 12 + if b_step == 4 { ti } else { 0 }) <= cap
                && map_ok_cp
                && hold_cost_est < cp_cost_est;
            if !cp_ready {
                b.cx(step0_ok, m_par_col); // m_par_col temporarily holds m_par_p = m_par_col ^ step0_ok!
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 256));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, p_reg);
                b.free_n(&p_ac);
                b.cx(step0_ok, m_par_col);
            }
            {
                if (b.live as usize + b_step + 1) <= cap {
                    let q_pad = b.alloc_n(b_step);
                    let p_a = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                    let mut q_ext: Vec<QubitId> = Vec::with_capacity(ti + b_step);
                    q_ext.extend_from_slice(&q_pad);
                    q_ext.extend_from_slice(&q_sl);
                    b.x(step0_ok);
                    b.cx(step0_ok, c_col[0]);
                    b.x(step0_ok);
                    mul_exact_inplace(b, &q_ext, &c_col, ti, c0, h, &p_a, p_reg);
                    swap_rotate_left(b, &q_ext, ti);
                    b.x(step0_ok);
                    b.cx(step0_ok, c_col[0]);
                    b.x(step0_ok);
                    let mut p_add: Vec<QubitId> = Vec::with_capacity(p_a.len() + q_pad.len());
                    p_add.extend_from_slice(&p_a);
                    p_add.extend_from_slice(&q_pad);
                    if tprev == 0 {
                        cadd_fast(b, y_ovf[0], &q_sl, &c_p_out, ti, c0, h, &p_add, p_reg);
                    } else {
                        add_prod_signed(b, &q_sl, &y_base, &c_p_out, false, c0, h, &p_add, p_reg);
                    }
                    b.free_n(&p_a);
                    b.free_n(&q_pad);
                } else {
                    let ez_a = b.alloc_n(4);
                    let tmp_a = b.alloc();
                    let g_and_a = b.alloc();
                    let p_a = b.alloc_n(extra_pool(b, cap, 0, 256));
                    b.begin();
                    v2_probe_pool(b, &c_col, &ez_a, ec_lim, Some(step0_ok), tmp_a, &p_a, &d_mul_dirty);
                    let pc_a = b.end();
                    b.play(&pc_a, false);
                    barrel_rot(b, &c_col, &ez_a, true);
                    barrel_rot(b, &q_sl, &ez_a, false);
                    mul_odd_small_exact(b, &q_sl, &c_col, None, g_and_a, c0, h, &p_a, p_reg);
                    barrel_rot(b, &c_col, &ez_a, false);
                    b.play(&pc_a, true);
                    if tprev == 0 {
                        cadd_fast(b, y_ovf[0], &q_sl, &c_p_out, ti, c0, h, &p_a, p_reg);
                    } else {
                        add_prod_signed(b, &q_sl, &y_base, &c_p_out, false, c0, h, &p_a, p_reg);
                    }
                    b.free_n(&p_a);
                    b.free(g_and_a);
                    b.free(tmp_a);
                    b.free_n(&ez_a);
                }
            }
            if !keep_cp {
                b.cx(step0_ok, m_par_col);
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 256));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, p_reg);
                b.free_n(&p_ac);
                b.cx(step0_ok, m_par_col);
                b.free_n(&c_p_out);
            } else {
                c_p_kept = c_p_out;
            }
        }

        let g_and = b.alloc();

        // Update global parity
        b.cx(m_par_col, sign_lane);
        if let Some(ep) = extra_par { b.cx(m_par_col, ep); }
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(m_par_col, kp); }

        // Step B: Theorem 1 payload d transport + direct map_cp (exact-integer or 2-adic auto-selected!)
        {
            let cap = lehmer_q_cap();
            let d_pad = b.alloc_n(b_step);
            // Layout [d_pad, d_base]: mul_exact_inplace(B1) and div_exact_inplace(B3) work with ZERO swaps!
            let mut d_ext = Vec::with_capacity(a_len + b_step);
            d_ext.extend_from_slice(&d_pad);
            d_ext.extend_from_slice(d_base);

            // 1. Pre-transform d_ext <- c_col * d_j - A_col * r_j (1.0*a_len*B exact, ZERO v2_probe/barrel_rot!)
            {
                let p_d1 = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                b.x(step0_ok);
                b.cx(step0_ok, c_col[0]);
                b.x(step0_ok);
                mul_exact_inplace(b, &d_ext, &c_col, a_len, c0, h, &p_d1, &d_mul_dirty);
                b.x(step0_ok);
                b.cx(step0_ok, c_col[0]);
                b.x(step0_ok);
                add_prod_signed(b, &d_ext, &r_sl, &a_pl_col, true, c0, h, &p_d1, &dirty_d);
                b.free_n(&p_d1);
            }

            // 2. ONE SINGLE map_cp directly with (q_sl = t_{jp}, y_short = t_j) — exact-integer when cheaper!
            {
                let mut map_dirty: Vec<QubitId> = p_reg.to_vec();
                if map_dirty.len() < a_len + ti.max(emax) + 2 && q_reg.len() > ti {
                    map_dirty.extend_from_slice(&q_reg[ti..]);
                }
                let free_b2 = cap.saturating_sub(b.live as usize);
                if should_use_map_cp_exact(a_len, ti, y_short.len(), emax, tail, free_b2, map_dirty.len()) {
                    let z_pad = b.alloc_n(ti);
                    let p_map = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                    map_cp_exact_g(b, &r_sl, &z_pad, &q_sl, y_short, &c_col, m_par_col, step0_ok, g_and, c0, h, &p_map, &map_dirty);
                    b.free_n(&p_map);
                    b.free_n(&z_pad);
                } else {
                    let ez = b.alloc_n(5);
                    let tmp = b.alloc();
                    let z_pad = b.alloc_n(emax);
                    let mut z_ext = Vec::with_capacity(a_len + emax);
                    z_ext.extend_from_slice(&r_sl);
                    z_ext.extend_from_slice(&z_pad);
                    let p_map = b.alloc_n(extra_pool(b, cap, 0, 256));
                    map_cp_fast_g(b, &z_ext, &q_sl, y_short, &c_col, m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &p_map, &map_dirty);
                    b.free_n(&p_map);
                    b.free_n(&z_pad);
                    b.free(tmp);
                    b.free_n(&ez);
                }
            }

            // 3. Post-transform d_ext <- (d_ext + (A_col * a_col - B_col * c_col) * r_{jp}) / c_col = d_{jp}!
            //    Proven exact bound: -c_{m-1} <= A_col * a_col - B_col * c_col <= c_m < 2^B => kw = b_step!
            {
                let kw = b_step;
                let k_reg = b.alloc_n(kw + 1);
                let k_sgn = k_reg[kw];
                let p_d2 = b.alloc_n(extra_pool(b, cap, 0, 256));
                b.begin();
                add_prod_signed(b, &k_reg, &a_pl_col, &a_col, false, c0, h, &p_d2, &dirty_d);
                add_prod_signed(b, &k_reg, &b_pl_col, &c_col, true, c0, h, &p_d2, &dirty_d);
                neg_mod2k_pool(b, &k_reg[..kw], Some(k_sgn), &p_d2, &dirty_d);
                let k_rec = b.end();

                b.play(&k_rec, false);
                for &q in &d_ext { b.cx(k_sgn, q); }
                // Exact slice (credit: t3j): after Step B2, r_{jp} < 2^{a_len - b_step} when step0_ok == 1,
                // and k_reg == 0 when step0_ok == 0 -> exact NO-OP regardless of r_sl length!
                add_prod_signed(b, &d_ext, &r_sl[..a_len - b_step], &k_reg[..kw], false, c0, h, &p_d2, &dirty_d);
                for &q in &d_ext { b.cx(k_sgn, q); }
                b.play(&k_rec, true);
                b.free_n(&p_d2);
                b.free_n(&k_reg);
            }
            {
                let p_d3 = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                b.x(step0_ok);
                b.cx(step0_ok, c_col[0]);
                b.x(step0_ok);
                div_exact_inplace(b, &d_ext, &c_col, a_len, c0, h, &p_d3, &d_mul_dirty);
                b.x(step0_ok);
                b.cx(step0_ok, c_col[0]);
                b.x(step0_ok);
                b.free_n(&p_d3);
            }
            b.free_n(&d_pad);
        }

        // For tprev >= 1, ring[256 - ti .. 256 - tprev] is ALREADY |0> after Step B2 (r_{jp} < 2^{256 - ti})!
        // Build y_sl directly in-place on ring[255 - k] (ZERO y_ovf alloc -> +b_step clean Q in Step C, Step D, Stage 5! credit: t3j 055bc05)
        let mut dirty_l_post: Vec<QubitId> = Vec::with_capacity(2 * (a_len - b_step));
        if tprev >= 1 {
            for k in 0..ti { y_sl.push(ring[255 - k]); }
            dirty_l_post.extend_from_slice(&r_sl[..a_len - b_step]);
            dirty_l_post.extend_from_slice(&d_base[..a_len - b_step]);
        } else {
            y_sl.extend_from_slice(&y_base);
            y_sl.extend_from_slice(&y_ovf);
            dirty_l_post.extend_from_slice(&dirty_l);
        }

        // Step C: Transform y_sl: t_j -> t_{jp-1} = ((-1)^{m_par_p} * t_j + a_col * t_{jp}) / c_col!
        {
            let y_pad = b.alloc_n(b_step);
            let mut y_ext = Vec::with_capacity(ti + b_step);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            let p_c = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));

            b.cx(step0_ok, m_par_col);
            neg_mod2k_pool(b, &y_ext, Some(m_par_col), &p_c, p_reg);
            b.cx(step0_ok, m_par_col);

            add_prod_signed(b, &y_ext, &q_sl, &a_col, false, c0, h, &p_c, p_reg);

            b.x(step0_ok);
            b.cx(step0_ok, c_col[0]);
            b.x(step0_ok);
            div_exact_inplace(b, &y_ext, &c_col, ti, c0, h, &p_c, p_reg);
            swap_rotate_left(b, &y_ext, b_step);
            b.x(step0_ok);
            b.cx(step0_ok, c_col[0]);
            b.x(step0_ok);

            b.free_n(&p_c);
            b.free_n(&y_pad);
        }

        b.free(g_and);
        b.free_n(&d_extra);

        // Uncompute step0_ok = [c_col != 0] BEFORE Step D + Stage 5 (+1 clean Q and keeps p_reg untouched during two's-comp l_ext!)
        {
            let p_nz = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, b_step));
            nz_probe_pool(b, &c_col, step0_ok, None, &p_nz, p_reg);
            b.free_n(&p_nz);
        }
        b.free(step0_ok);

        // Allocate deferred top 2 bits of l_pad right before Step D!
        {
            let l_pad_hi = b.alloc_n(b_step - l_pad.len());
            l_pad.extend_from_slice(&l_pad_hi);
            l_work.extend_from_slice(&l_pad_hi);
        }
        // Step D + Stage 5 fused l_prep: bitwise XOR with !sign_lane (carry +s_cur_neg folded into Stage 5 do_init +y_reg -> DELETES 2x 130-bit neg_mod2k_pool! credit: t3j 055bc05)
        let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
        l_ext.extend_from_slice(&l_work);
        l_ext.push(l_sign);
        {
            let p_l = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            neg_mod2k_pool(b, &l_work, Some(l_sign), &p_l, &dirty_l_post);
            b.x(sign_lane);
            for &q in &l_ext { b.cx(sign_lane, q); }
            b.x(sign_lane);
            add_prod_signed(b, &l_ext, &y_sl, &a_pl_col, false, c0, h, &p_l, &dirty_l_post);
            add_prod_signed(b, &l_ext, &q_sl, &b_pl_col, true, c0, h, &p_l, &dirty_l_post);
            b.free_n(&p_l);
        }
        let t3_loc = b.tof;
        let p3_loc = b.peak;

        // --- Stage 5: Exact reverse Euclid + L-only unwind directly on two's-comp M - s_cur_neg ---
        stage5_reverse_euclid_uncompute_pl_inner(
            b, &q_sl, &y_sl, &l_work, l_sign, sign_lane,
            tprev, ti, b_step, m_lim, &a_col, &c_col,
            if c_p_kept.is_empty() { None } else { Some(&c_p_kept) },
            m_par_col, &a_pl_col, &b_pl_col,
            tie_mode, true, c0, h, &[], &dirty_l_post,
        );
        // Replay exact same l_prep inverse using fresh p_l2!
        {
            let p_l2 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            b.begin();
            neg_mod2k_pool(b, &l_work, Some(l_sign), &p_l2, &dirty_l_post);
            b.x(sign_lane);
            for &q in &l_ext { b.cx(sign_lane, q); }
            b.x(sign_lane);
            let rec_back = b.end();
            b.play(&rec_back, true);
            b.free_n(&p_l2);
        }
        (t3_loc, p3_loc)
    };
    let (t3, p3) = s24_res;
    let t4 = b.tof; let p4 = b.peak;

    if std::env::var("LEHMER_PROF").is_ok() {
        eprintln!(
            "    [PL PROF tprev={}->{} B={}] S1.0={}T(pk={}) | S1.1={}T(pk={}) | S2-4={}T(pk={}) | S5={}T(pk={})",
            tprev, ti, b_step, t1 - t0, p1, t2 - t1, p2, t3 - t2, p3, t4 - t3, p4
        );
    }

    b.free_n(&c_p_kept);

    b.free(m_par_col);
    b.free_n(&b_pl_col);
    b.free_n(&a_pl_col);
    b.free_n(&c_col);
    b.free_n(&a_col);

    // Move y_ovf[0..b_step] into ring[255 - tprev .. 256 - ti] (for tprev >= 1, y_sl was already built in-place on ring!)
    if tprev == 0 {
        for k in 0..b_step {
            b.swap(y_ovf[k], ring[255 - tprev - k]);
        }
    }

    // Move l_pad[m] (`0 <= m < b_step - 2`) into p_reg[255 - tprev - m] controlled on `tprev + 2 + m < bl(t_{jp})`!
    // Thresholds are strictly `1..=n_move`, so `clz` only needs `lzt_max = n_move` (~6 T via clz_probe_pool vs ~740 T)!
    let n_move = b_step.saturating_sub(2);
    if n_move > 0 {
        let lzt_max = n_move.min(ti.saturating_sub(1));
        let lzt_new = b.alloc_n(4);
        let cmp = b.alloc();
        let ge_chain = b.alloc_n(4);
        let p_post_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, lzt_max.saturating_sub(4)));
        let mut p_post = Vec::with_capacity(4 + p_post_ex.len());
        p_post.extend_from_slice(&ge_chain);
        p_post.extend_from_slice(&p_post_ex);

        b.begin();
        clz_probe_pool(b, &q_sl, &lzt_new, lzt_max, None, cmp, &p_post, &dirty_l);
        let clz_rec = b.end();
        b.play(&clz_rec, false);

        // tprev + 2 + m < ti - lzt_new  <=>  lzt_new < b_step - 2 - m  <=>  !(lzt_new >= b_step - 2 - m)
        for m in 0..n_move {
            let thresh = (b_step - 2 - m) as isize;
            ge_const(b, &lzt_new, thresh, cmp, &ge_chain);
            b.x(cmp); // cmp = [lzt_new < thresh]
            cswap_bit(b, cmp, l_pad[m], p_reg[255 - tprev - m]);
            b.x(cmp);
            ge_const(b, &lzt_new, thresh, cmp, &ge_chain);
        }

        b.play(&clz_rec, true);
        b.free_n(&p_post_ex);
        b.free_n(&ge_chain);
        b.free(cmp);
        b.free_n(&lzt_new);
    }

    b.free_n(&l_pad);
    b.free_n(&y_ovf);
    b.free(h);
    b.free(c0);
    LAST_PL_STAGE_PROF.with(|c| {
        c.set(PlStageProf {
            s10_t: t1 - t0,
            s11_t: t2 - t1,
            s24_t: t3 - t2,
            s5_t: t4 - t3,
            post_t: b.tof - t4,
            p1,
            p2,
            p3,
            p4,
            p_end: b.peak,
        });
    });
}

/// Exact midpoint involution `SWITCH_pl` at `t_j < 2^{128} <= t_{j+1}` with known `s_y_in = (N - 2) & 1`:
///   - Entry: `ring[0..128] = r_j`, `ring[255..128] = t_{j-1}`, `q_reg[0..128] = t_j`,
///            `p_reg[0..259]` holds `(d_{j-1}, L_{j-1})`, `sign_lane = (j - 1) & 1`.
///   - Exit:  `ring[0..128] = ry[ky]`, `ring[255..128] = ty[ky-1]`, `q_reg[0..128] = ty[ky]`,
///            `p_reg[0..259]` holds exact canonical `(d_{ky-1}^y, L_{ky-1}^y)` for `(s_mid * lam) % p`,
///            `sign_lane = (ky - 1) & 1`, `m_bit_out ^= (j - 1 + delta) & 1` (`[s_mid == -1]`)!
pub fn switch_midpoint_pl(
    b: &mut B,
    ring: &[QubitId],  // len 256
    q_reg: &[QubitId], // len 128
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    s_y_in: Option<QubitId>,
    m_bit_out: Option<QubitId>,
    q0_bits: usize,
    emax: usize,
    tail: usize,
) {
    assert_eq!(ring.len(), 256);
    assert_eq!(q_reg.len(), 128);
    assert_eq!(p_reg.len(), 259);
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();
    let l_sign = p_reg[258];

    let c0 = b.alloc();
    let h = b.alloc();
    let b_sw = b.alloc();

    let mut dirty_d: Vec<QubitId> = Vec::with_capacity(256);
    dirty_d.extend_from_slice(&y_sl);
    dirty_d.extend_from_slice(&q_sl);

    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(256);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(&p_reg[0..128]);

    // 1. Compute b_sw = delta = [p - y_sl * r_sl < q_sl << 128] WITHOUT modifying y_sl!
    {
        let w_ck = 30usize;
        let guard = 3usize;
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        b.begin();
        top_prod_acc_signed_zero_out(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, false, c0, h, &p_sw, p_reg);
        for &q in &u_ck { b.x(q); }
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe_pool(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, p_reg);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }

    // Output m_bit_out ^= (j - 1 + delta) & 1 = sign_lane ^ b_sw (when caller does not derive it via s_rel_lane)!
    if let Some(mb) = m_bit_out {
        b.cx(sign_lane, mb);
        b.cx(b_sw, mb);
    }

    // 2. If b_sw == 0 (delta == 0): execute single Step 0 payload k = j -> (d_j, L_j),
    //    then TUCK l_sw_pad into p_reg[127 - m] (`lzr >= m + 2`) and FREE l_sw_pad BEFORE Step 3 (-20 Q!!)!
    {
        let l_sw_pad = b.alloc_n(q0_bits + 2);
        b.x(b_sw); // b_sw == 1 now means delta == 0!
        {
            let lzt_max = q0_bits.min(30);
            let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), (q0_bits + lzt_max + 2).max(lzt_max + 9), 256).max(4));
            step0_payload_advance(
                b, &r_sl, &y_sl, &q_sl, p_reg, &l_sw_pad,
                128, 128 + q0_bits + 2, q0_bits, b_sw, sign_lane, TieMode::ExactFromParity, c0, h, &p_sw, &dirty_d, &dirty_l,
            );
            b.free_n(&p_sw);
        }

        // Tuck l_sw_pad[m] (0 <= m < q0_bits) into p_reg[127 - m] controlled on b_sw (delta==0) & [r_sl[126 - m .. 128] == 0]!
        // Direct prefix-AND thermometer (43 T vs ~2,500 T for clz + 42x ge_const!).
        if (b.live as usize + q0_bits + 1) <= lehmer_q_cap() {
            let th = b.alloc_n(q0_bits + 1);
            b.x(r_sl[127]);
            b.and_c(b_sw, r_sl[127], th[0]);
            b.x(r_sl[127]);
            for m in 0..q0_bits {
                let bit = r_sl[126 - m];
                b.x(bit);
                b.and_c(th[m], bit, th[m + 1]);
                b.x(bit);
                cswap_bit(b, th[m + 1], l_sw_pad[m], p_reg[127 - m]);
            }
            for m in (0..q0_bits).rev() {
                let bit = r_sl[126 - m];
                b.x(bit);
                b.and_u(th[m], bit, th[m + 1]);
                b.x(bit);
            }
            b.x(r_sl[127]);
            b.and_u(b_sw, r_sl[127], th[0]);
            b.x(r_sl[127]);
            b.free_n(&th);
        } else {
            let lzr_max = (q0_bits + 2).min(30);
            let lzr_w = if lzr_max <= 15 { 4usize } else { 5usize };
            let lzr = b.alloc_n(lzr_w);
            let cmp = b.alloc();
            let do_sw = b.alloc();
            let ge_chain = b.alloc_n(4);
            let p_clz_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, lzr_max.saturating_sub(4)));
            let mut p_clz = Vec::with_capacity(4 + p_clz_ex.len());
            p_clz.extend_from_slice(&ge_chain);
            p_clz.extend_from_slice(&p_clz_ex);
            b.begin();
            clz_probe_pool(b, &r_sl, &lzr, lzr_max, None, cmp, &p_clz, &dirty_d);
            let clz_rec = b.end();
            b.play(&clz_rec, false);
            for m in 0..q0_bits {
                ge_const(b, &lzr, (m + 2) as isize, cmp, &ge_chain);
                b.and_c(b_sw, cmp, do_sw);
                cswap_bit(b, do_sw, l_sw_pad[m], p_reg[127 - m]);
                b.and_u(b_sw, cmp, do_sw);
                ge_const(b, &lzr, (m + 2) as isize, cmp, &ge_chain);
            }
            b.play(&clz_rec, true);
            b.free_n(&p_clz_ex);
            b.free_n(&ge_chain);
            b.free(do_sw);
            b.free(cmp);
            b.free_n(&lzr);
        }

        b.x(b_sw); // restore b_sw == delta!
        b.free_n(&l_sw_pad);
    }

    // 3. Run standard midpoint SWITCH on (r_sl, y_sl, q_sl) + sign_lane ^= b_sw!
    //    Allocate ez/tmp/g_and/one ONLY around map_cp calls (free before Step 3.2 step0_predict_q0 -> -8 Q!)
    {
        let y_pad = b.alloc_n(q0_bits);
        // 3.1 y_ext <- r_{j-1} = (p - t_{j-1} * r_j) / t_j (c=&[], m_par==one_act -> literal 1, -1 Q!)
        {
            let ez = b.alloc_n(5);
            let tmp = b.alloc();
            let g_and = b.alloc();
            let one_act = b.alloc();
            let y_v2 = b.alloc_n(emax);
            let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            let mut y_ext = Vec::with_capacity(128 + q0_bits + emax);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            y_ext.extend_from_slice(&y_v2);
            b.x(one_act);
            map_cp_fast_g(b, &y_ext, &r_sl, &q_sl, &[], one_act, one_act, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, p_reg);
            b.x(one_act);
            b.free_n(&p_sw);
            b.free_n(&y_v2);
            b.free(one_act);
            b.free(g_and);
            b.free(tmp);
            b.free_n(&ez);
        }

        b.cx(b_sw, sign_lane);

        // 3.2 If b_sw == 0 (delta == 0): y_div -> r_{j+1}, swap(r_sl, q_sl), exact q_sw erasure!
        {
            let q_sw = b.alloc_n(q0_bits);
            let mut y_div = Vec::with_capacity(128 + q0_bits);
            y_div.extend_from_slice(&y_sl);
            y_div.extend_from_slice(&y_pad);
            b.x(b_sw);
            {
                let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(2));
                div_rem_nr_zero_hi(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, p_reg);
                b.free_n(&p_sw);
            }
            cswap_regs(b, b_sw, &r_sl, &q_sl);
            // Fast q_sw erasure: y_pad is unconditionally |0> after div_rem_nr on BOTH b_sw==0 and b_sw==1!
            // Since r_j*t_{j+1} + r_{j+1}*t_j = p, q_sw = floor(t_{j+1}/t_j) = floor((p - t_j*r_{j+1})/(t_j*r_j)),
            // which step0_predict_q0(r_sl=t_j, y_sl=r_{j+1}, q_sl=r_j, w_sw=28..36) computes in ~5k T vs ~105k T (2x map_cp)
            // with 32x-8000x HIGHER precision than emax=21 map_cp_fast_g!
            let cap_sw = lehmer_q_cap();
            let free_after_ypad = cap_sw.saturating_sub((b.live as usize).saturating_sub(y_pad.len()));
            let w_sw = ((free_after_ypad.saturating_sub(15)) / 2).saturating_sub(2).min(36);
            if w_sw >= 28 {
                b.free_n(&y_pad);
                let sw_res = if free_after_ypad >= 2 * (w_sw + 2) + 7 + q0_bits + 4 {
                    2 * (w_sw + 2) + 7
                } else {
                    2 * (w_sw + 2) + 11
                };
                let p_sw = b.alloc_n(extra_pool(b, cap_sw, sw_res, 256).max(2));
                step0_predict_q0(b, &r_sl, &y_sl, &q_sl, w_sw, &q_sw, Some(b_sw), true, c0, h, &p_sw, p_reg);
                b.free_n(&p_sw);
            } else {
                let y_v2 = b.alloc_n(emax);
                let ez = b.alloc_n(5);
                let tmp = b.alloc();
                let g_and = b.alloc();
                let p_sw = b.alloc_n(extra_pool(b, cap_sw, 0, 256).max(1));
                let mut y_ext = Vec::with_capacity(128 + q0_bits + emax);
                y_ext.extend_from_slice(&y_div);
                y_ext.extend_from_slice(&y_v2);

                b.begin();
                map_cp_fast_g(b, &y_ext, &r_sl, &q_sl, &[], b_sw, b_sw, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, p_reg);
                let mcp_rec = b.end();

                b.play(&mcp_rec, false);
                let mut sub_pool = p_sw.clone();
                sub_pool.extend_from_slice(&y_v2);
                add_prod_signed(b, &y_div, &r_sl, &q_sw, true, c0, h, &sub_pool, p_reg);
                div_rem_nr_inv_zero_q_with_pad_ex(b, &y_div, &r_sl, &q_sw, Some(b_sw), true, c0, h, &p_sw, p_reg, &y_v2);
                b.play(&mcp_rec, true);

                b.free_n(&p_sw);
                b.free(g_and);
                b.free(tmp);
                b.free_n(&ez);
                b.free_n(&y_v2);
                b.free_n(&y_pad);
            }
            b.x(b_sw);
            b.free_n(&q_sw);
        }

        // 3.3 If b_sw == 1 (delta == 1): q_sl -> t_{j-1}, permute (r_j, r_{j-1}, t_{j-1}) -> (t_{j-1}, r_j, r_{j-1})!
        {
            let ez = b.alloc_n(5);
            let tmp = b.alloc();
            let g_and = b.alloc();
            let q_v2 = b.alloc_n(emax);
            let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            let mut q_ext = Vec::with_capacity(128 + emax);
            q_ext.extend_from_slice(&q_sl);
            q_ext.extend_from_slice(&q_v2);
            map_cp_fast_g(b, &q_ext, &y_sl, &r_sl, &[], b_sw, b_sw, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, p_reg);
            b.free_n(&p_sw);
            b.free_n(&q_v2);
            b.free(g_and);
            b.free(tmp);
            b.free_n(&ez);
            cswap_regs(b, b_sw, &r_sl, &q_sl);
            cswap_regs(b, b_sw, &y_sl, &q_sl);
        }
    }

    // 3.5 Re-allocate l_sw_pad and UNTUCK from p_reg[127 - m] using direct prefix-AND on q_sl (q_sl == r_j when delta == 0!)
    let l_sw_pad = b.alloc_n(q0_bits + 2);
    {
        b.x(b_sw); // b_sw == 1 means delta == 0!
        if (b.live as usize + q0_bits + 1) <= lehmer_q_cap() {
            let th = b.alloc_n(q0_bits + 1);
            b.x(q_sl[127]);
            b.and_c(b_sw, q_sl[127], th[0]);
            b.x(q_sl[127]);
            for m in 0..q0_bits {
                let bit = q_sl[126 - m];
                b.x(bit);
                b.and_c(th[m], bit, th[m + 1]);
                b.x(bit);
                cswap_bit(b, th[m + 1], l_sw_pad[m], p_reg[127 - m]);
            }
            for m in (0..q0_bits).rev() {
                let bit = q_sl[126 - m];
                b.x(bit);
                b.and_u(th[m], bit, th[m + 1]);
                b.x(bit);
            }
            b.x(q_sl[127]);
            b.and_u(b_sw, q_sl[127], th[0]);
            b.x(q_sl[127]);
            b.free_n(&th);
        } else {
            let lzr_max = (q0_bits + 2).min(30);
            let lzr_w = if lzr_max <= 15 { 4usize } else { 5usize };
            let lzr = b.alloc_n(lzr_w);
            let cmp = b.alloc();
            let do_sw = b.alloc();
            let ge_chain = b.alloc_n(4);
            let p_clz_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, lzr_max.saturating_sub(4)));
            let mut p_clz = Vec::with_capacity(4 + p_clz_ex.len());
            p_clz.extend_from_slice(&ge_chain);
            p_clz.extend_from_slice(&p_clz_ex);
            b.begin();
            clz_probe_pool(b, &q_sl, &lzr, lzr_max, None, cmp, &p_clz, &dirty_l);
            let clz_rec = b.end();
            b.play(&clz_rec, false);
            for m in 0..q0_bits {
                ge_const(b, &lzr, (m + 2) as isize, cmp, &ge_chain);
                b.and_c(b_sw, cmp, do_sw);
                cswap_bit(b, do_sw, l_sw_pad[m], p_reg[127 - m]);
                b.and_u(b_sw, cmp, do_sw);
                ge_const(b, &lzr, (m + 2) as isize, cmp, &ge_chain);
            }
            b.play(&clz_rec, true);
            b.free_n(&p_clz_ex);
            b.free_n(&ge_chain);
            b.free(do_sw);
            b.free(cmp);
            b.free_n(&lzr);
        }
        b.x(b_sw);
    }

    // 4. Uncompute b_sw = [p - r_sl * y_sl < q_sl << 128] NOW (frees b_sw before payload swap!)
    {
        let w_ck = 30usize;
        let guard = 3usize;
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        b.begin();
        top_prod_acc_signed_zero_out(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, false, c0, h, &p_sw, p_reg);
        for &q in &u_ck { b.x(q); }
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe_pool(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, p_reg);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }
    b.free(b_sw);

    // 5. UNIFIED 1-LINE SWITCH_pl PAYLOAD SWAP!
    let l_sw_len = 130 + q0_bits + 2;
    let mut l_sw: Vec<QubitId> = Vec::with_capacity(l_sw_len);
    for k in 0..130 { l_sw.push(p_reg[257 - k]); }
    l_sw.extend_from_slice(&l_sw_pad);
    let mut l_sw_ext: Vec<QubitId> = Vec::with_capacity(l_sw_len + 1);
    l_sw_ext.extend_from_slice(&l_sw);
    l_sw_ext.push(l_sign);

    // 5a. Compute d0_pos = s_mid * L_old + ry[ky] >= 0 in l_sw_ext (l_sign returns |0>!)
    // Fuse +sign_lane of two's-comp negation (~l_sw_ext + sign_lane) directly into add_uncontrolled_tail's c0!
    {
        let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        neg_mod2k_pool(b, &l_sw, Some(l_sign), &p_sw, &dirty_l);
        for &q in &l_sw_ext { b.cx(sign_lane, q); }
        b.cx(sign_lane, c0);
        add_uncontrolled_tail(b, false, &l_sw_ext[..128], &r_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
        b.cx(sign_lane, c0);
        b.free_n(&p_sw);
    }

    // 5b-5d. Divide d0_pos by ry[ky] into e_plus1, swap d_old <-> d_sw, L_pos = d_old + e_plus1 * ty[ky]!
    {
        let e_plus1 = b.alloc_n(q0_bits + 1);
        let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
        if p_sw.len() >= 2 {
            div_rem_nr(b, &l_sw, &r_sl, &e_plus1, None, c0, h, &p_sw, &dirty_l);
        } else {
            div_rem_fixed(b, &l_sw, &r_sl, &e_plus1, None, c0, h, &p_sw, &dirty_l);
        }
        for k in 0..128 {
            b.swap(p_reg[k], l_sw[k]);
        }
        if p_sw.len() >= 2 {
            div_rem_nr_inv(b, &l_sw, &q_sl, &e_plus1, None, c0, h, &p_sw, &dirty_l);
        } else {
            div_rem_inv(b, &l_sw, &q_sl, &e_plus1, None, c0, h, &p_sw, &dirty_l);
        }
        b.free_n(&p_sw);
        b.free_n(&e_plus1);
    }

    // 5e + 6a FUSED: leave l_sw_ext in two's-comp across Step 5e -> 6a (cancels 2x 153-bit neg_mod2k_pool!)
    {
        let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        add_uncontrolled_tail(b, true, &l_sw_ext[..128], &q_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
        if let Some(sy) = s_y_in {
            b.cx(sy, sign_lane); // sign_lane now holds (ky - 1) & 1!
        }
        b.free_n(&p_sw);
    }

    // 6. UNWIND step k = ky (EXACT inverse of step0_payload_advance at tprev = 128)!
    {
        let e_ky = b.alloc_n(q0_bits);
        {
            let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
            b.begin();
            add_uncontrolled_tail(b, true, &l_sw_ext[..128], &y_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
            add_uncontrolled_tail(b, false, &l_sw_ext[..128], &q_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
            if s_y_in.is_some() {
                b.x(sign_lane);
                add_const_1_pool(b, &l_sw_ext, Some(sign_lane), true, &p_sw, &dirty_l);
                b.x(sign_lane);
            }
            let w_add = b.end();

            b.play(&w_add, false);
            b.x(l_sw_ext[l_sw_len]);
            if p_sw.len() >= 2 {
                div_rem_nr(b, &l_sw, &q_sl, &e_ky, Some(l_sw_ext[l_sw_len]), c0, h, &p_sw, &dirty_l);
            } else {
                div_rem_fixed(b, &l_sw, &q_sl, &e_ky, Some(l_sw_ext[l_sw_len]), c0, h, &p_sw, &dirty_l);
            }
            b.x(l_sw_ext[l_sw_len]);
            b.play(&w_add, true);
            // Convert final two's-comp l_sw_ext back to signed-magnitude (l_sw, l_sign)!
            if s_y_in.is_some() {
                neg_mod2k_pool(b, &l_sw_ext, Some(sign_lane), &p_sw, &dirty_l);
            }
            neg_mod2k_pool(b, &l_sw, Some(l_sign), &p_sw, &dirty_l);
            b.free_n(&p_sw);
        }

        // 6b. Add e_ky * ry[ky] into [p[0..128], d_hi] AND erase e_ky -> |0> in ONE div_rem_nr_inv!
        let lzt_max = q0_bits.min(30);
        let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
        let d_hi = b.alloc_n(lzt_max + 1);

        let mut d_full: Vec<QubitId> = Vec::with_capacity(128 + d_hi.len());
        d_full.extend_from_slice(&p_reg[0..128]);
        d_full.extend_from_slice(&d_hi);
        {
            let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            if p_sw.len() >= 2 {
                div_rem_nr_inv(b, &d_full, &r_sl, &e_ky, None, c0, h, &p_sw, &dirty_d);
            } else {
                div_rem_inv(b, &d_full, &r_sl, &e_ky, None, c0, h, &p_sw, &dirty_d);
            }
            b.free_n(&p_sw);
        }
        b.free_n(&e_ky);

        // Direct prefix-AND thermometer untuck for d_hi[k] <-> p_reg[128 + k] iff q_sl[128 - k .. 128] == 0 (41 T vs ~2,500 T!)
        if lzt_max >= 2 && (b.live as usize + lzt_max - 1) <= lehmer_q_cap() {
            b.swap(p_reg[128], d_hi[0]);
            b.x(q_sl[127]);
            cswap_bit(b, q_sl[127], p_reg[129], d_hi[1]);
            let th = b.alloc_n(lzt_max - 1);
            for k in 2..=lzt_max {
                if 128 + k >= 258 { break; }
                let prev = if k == 2 { q_sl[127] } else { th[k - 3] };
                let bit = q_sl[128 - k];
                b.x(bit);
                b.and_c(prev, bit, th[k - 2]);
                b.x(bit);
                cswap_bit(b, th[k - 2], p_reg[128 + k], d_hi[k]);
            }
            let k_end = lzt_max.min(257 - 128);
            for k in (2..=k_end).rev() {
                let prev = if k == 2 { q_sl[127] } else { th[k - 3] };
                let bit = q_sl[128 - k];
                b.x(bit);
                b.and_u(prev, bit, th[k - 2]);
                b.x(bit);
            }
            b.free_n(&th);
            b.x(q_sl[127]);
        } else {
            let lzt = b.alloc_n(lzt_w);
            let cmp = b.alloc();
            let ge_chain = b.alloc_n(4);
            let p_clz_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, lzt_max.saturating_sub(4)));
            let mut p_clz = Vec::with_capacity(4 + p_clz_ex.len());
            p_clz.extend_from_slice(&ge_chain);
            p_clz.extend_from_slice(&p_clz_ex);
            b.begin();
            clz_probe_pool(b, &q_sl, &lzt, lzt_max, None, cmp, &p_clz, &dirty_l);
            let clz_rec = b.end();
            b.play(&clz_rec, false);
            for k in 0..=lzt_max {
                if 128 + k >= 258 { break; }
                ge_const(b, &lzt, k as isize, cmp, &ge_chain);
                cswap_bit(b, cmp, p_reg[128 + k], d_hi[k]);
                ge_const(b, &lzt, k as isize, cmp, &ge_chain);
            }
            b.play(&clz_rec, true);
            b.free_n(&p_clz_ex);
            b.free_n(&ge_chain);
            b.free(cmp);
            b.free_n(&lzt);
        }
        b.free_n(&d_hi);
    }

    b.free_n(&l_sw_pad);
    b.free(h);
    b.free(c0);
}

/// Complete Self-Dual Macro-Block Payload Inverter (with known `s_y_in = (N - 2) & 1`, e.g. `T4`):
///   `F_pl = H_pl^{-1} o SWITCH_pl o H_pl`
///   - Entry: `ring[0..256] = x` (`0 < x <= p/2`), `p_reg[0..256] = dy`, `p_reg[256..259] = 0`,
///            `sign_lane = 0`, `s_y_in = (N - 2) & 1`, `m_bit_out = 0`.
///   - Exit:  `ring[0..256] = y` (`x * y === (-1)^{s_y_in} mod p`),
///            `p_reg[0..256] = ((-1)^{m_bit_out} * dy / x) mod p`, `p_reg[256..259] = 0`,
///            `sign_lane = 0`, `m_bit_out = (j_mid - 1 + delta) & 1`!
pub fn f_self_dual_pl_known_sy(
    b: &mut B,
    ring: &[QubitId],  // len 256
    p_reg: &[QubitId], // len 259
    s_y_in: QubitId,
    m_bit_out: QubitId,
    sched: &[ColSpec],
) {
    let sign_lane = b.alloc();
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut col_recs: Vec<(usize, Vec<super::builder::G>)> = Vec::with_capacity(sched.len());

    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;
    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        b.begin();
        h_col_pl(b, ring, &q_reg, p_reg, cs, sign_lane);
        let rec = b.end();
        b.play(&rec, false);
        col_recs.push((grow, rec));
    }
    b.allow_rec_free = prev_allow;

    let last = sched.last().unwrap();
    switch_midpoint_pl(b, ring, &q_reg, p_reg, sign_lane, Some(s_y_in), Some(m_bit_out), 21, 20, last.tail);

    for (idx, (grow, rec)) in col_recs.into_iter().enumerate().rev() {
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    assert!(q_reg.is_empty());
    b.free(sign_lane);
}

/// Complete Self-Dual Macro-Block Payload Division `T1` (NO prior `s_y` required!):
///   `(|x>, |dy>, |0>, |0>) -> (|y>, |(-1)^{m_bit} * dy / x mod p>, |s_y>, |m_bit>)`
/// where `x * y === (-1)^{s_y} (mod p)` and `0 < x, y <= p/2`!
pub fn f_self_dual_pl(
    b: &mut B,
    ring: &[QubitId],  // len 256
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    m_bit_out: QubitId,
    sched: &[ColSpec],
) {
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    // 1. Forward half H_pl (exact parity tie-breaker)
    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
    }

    // 2. Midpoint SWITCH_pl (unknown s_y; m_bit_out stays |0> and is reused directly as s_rel_lane -> -1 Q!)
    let last = sched.last().unwrap();
    switch_midpoint_pl(b, ring, &q_reg, p_reg, sign_lane, None, None, 21, 20, last.tail);

    // 3. Inverse half H_pl^{-1} using m_bit_out directly as relative sign `s_rel_lane` (0 -> (ky - 1) & 1)!
    //    Between-column exact parity probe at k_cut <= low_probe_max (Bug #9 fix, credit: Lane B 32ba696):
    //    Eliminates Step0ExternalAndUncompute's Stage-5 tie gap completely and raises exact tie handling to t <= 27..30
    //    (silent tie rate <= 1.5e-8/shot at k_cut=27, <= 1.9e-9/shot at k_cut=30, +0 peak Q!).
    let low_probe_max = 30usize.min(lehmer_q_cap().saturating_sub(535) / 6);
    let k_cut: usize = sched.iter().filter(|cs| cs.ti <= low_probe_max).map(|cs| cs.ti).max().unwrap_or(0);
    let mut k_par: Option<QubitId> = None;
    for (idx, cs) in sched.iter().enumerate().rev() {
        if cs.ti == k_cut && k_cut > 0 && k_par.is_none() {
            let kp = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let tm1: Vec<QubitId> = (0..k_cut).map(|k| ring[255 - k]).collect();
            low_euclid_parity_probe(b, &q_reg, &tm1, kp, c0, h, &[], p_reg);
            b.free(h);
            b.free(c0);
            k_par = Some(kp);
        }
        let tm = if let Some(kp) = k_par {
            TieMode::ExternalParity(kp)
        } else {
            TieMode::Zero
        };
        b.begin();
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, m_bit_out, Some(sign_lane), tm);
        let rec = b.end();
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let grow = cs.ti - cs.tprev;
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    if let Some(kp) = k_par { b.free(kp); }
    assert!(q_reg.is_empty());

    // 4. Convert m_bit_out from (ky - 1) & 1 to m_bit = ((ky - 1) ^ s_y) & 1 = (j_mid - 1 + delta) & 1!
    b.cx(sign_lane, m_bit_out);
    b.allow_rec_free = prev_allow;
}

/// Exact gate-for-gate inverse of `f_self_dual_pl` (`T4 = T1^{-1}`):
///   `(|y>, |(-1)^{m_bit} * lam>, |s_y>, |m_bit>) -> (|x>, |lam * x mod p>, |0>, |0>)`!
pub fn f_self_dual_pl_inv(
    b: &mut B,
    ring: &[QubitId],  // len 256
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    m_bit_out: QubitId,
    sched: &[ColSpec],
) {
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    // Reverse of step 4: convert m_bit_out from m_bit to (ky - 1) & 1 = m_bit ^ sign_lane!
    b.cx(sign_lane, m_bit_out);

    // Reverse of step 3: forward play of inverse-half columns (uncomputes m_bit_out -> |0>!)
    let low_probe_max = 30usize.min(lehmer_q_cap().saturating_sub(535) / 6);
    let k_cut: usize = sched.iter().filter(|cs| cs.ti <= low_probe_max).map(|cs| cs.ti).max().unwrap_or(0);
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut k_par: Option<QubitId> = if k_cut > 0 { Some(b.alloc()) } else { None };
    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        let tm = if let Some(kp) = k_par {
            TieMode::ExternalParity(kp)
        } else {
            TieMode::Zero
        };
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, m_bit_out, Some(sign_lane), tm);
        if cs.ti == k_cut && k_cut > 0 {
            if let Some(kp) = k_par.take() {
                let c0 = b.alloc();
                let h = b.alloc();
                let tm1: Vec<QubitId> = (0..k_cut).map(|k| ring[255 - k]).collect();
                low_euclid_parity_probe(b, &q_reg, &tm1, kp, c0, h, &[], p_reg);
                b.free(h);
                b.free(c0);
                b.free(kp);
            }
        }
    }
    assert!(k_par.is_none());

    // Reverse of step 2: exact inverse of switch_midpoint_pl
    let last = sched.last().unwrap();
    b.begin();
    switch_midpoint_pl(b, ring, &q_reg, p_reg, sign_lane, None, None, 21, 20, last.tail);
    let sw_rec = b.end();
    b.play(&sw_rec, true);

    // Reverse of step 1: exact inverse of forward-half H_pl columns
    for (idx, cs) in sched.iter().enumerate().rev() {
        b.begin();
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
        let rec = b.end();
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let grow = cs.ti - cs.tprev;
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    assert!(q_reg.is_empty());
    b.allow_rec_free = prev_allow;
}

/// Zero-ring-overhead no-payload column `h_col_256` (`ring.len() == 256`, temp `y_ovf` of `b_step` Q).
pub fn h_col_256(
    b: &mut B,
    ring: &[QubitId],  // exact len 256
    q_reg: &[QubitId], // len >= ti
    cs: &ColSpec,
    sign_lane: QubitId,
    dirty: &[QubitId], // len >= 259
) {
    use super::lehmer_inv::stage5_reverse_euclid_uncompute_cp;
    let (tprev, ti, b_step, w, q0_bits_raw, m_lim, emax, tail) =
        (cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim, cs.emax, cs.tail);
    let q0_bits = q0_bits_raw.min(ti + 1); // Exact: step0_ok==1 => q0 < 2^{ti} and u0/d0 > 0.5 => sh0 <= ti < ti + 1!
    let a_len = 256 - tprev;
    let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();

    let c0 = b.alloc();
    let h = b.alloc();
    let step0_ok = b.alloc();

    let w0 = if tprev >= 126 { 21usize } else if tprev >= 124 { 22usize } else if tprev >= 122 { 23usize } else if tprev >= 116 { 24usize } else if tprev >= 108 { 25usize } else if tprev >= 99 { 26usize } else if tprev >= 45 { 27usize } else { 28usize };
    let w0_fit = lehmer_q_cap().saturating_sub(b.live as usize + q0_bits + 13) / 2;
    let w0 = w0.max(w0_fit.min(26));
    let g0 = 2usize;
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    {
        let b_len = tprev.max(1);
        let q0 = b.alloc_n(q0_bits);
        let cap = lehmer_q_cap();
        let barrel_res = 2 * (w0 + g0) + 7;
        let barrel_ok = q0_bits >= 4 && (w0 + g0 + q0_bits) >= 32 && (b.live as usize + barrel_res + q0_bits.max(6)) <= cap;
        let fused_res = if barrel_ok { barrel_res } else { 2 * (w0 + g0) + 11 };
        let use_fused = (b.live as usize + fused_res) <= cap;
        let nr_res = if use_fused { 11usize } else { 9usize };
        let y_step0_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &q_sl[tprev..ti] };
        if use_fused {
            let p_q0 = b.alloc_n(extra_pool(b, cap, fused_res, 256));
            step0_predict_q0_fused(
                b, &r_sl, &y_base, y_step0_ref, &q_sl[..b_len], ti, w0, &q0, step0_ok, c0, h, &p_q0, dirty,
            );
            b.free_n(&p_q0);
            let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
            let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
            let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
            y_full.extend_from_slice(&y_base);
            y_full.extend_from_slice(y_ref);
            let p_adv = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
            // Exact theorem: 0 <= t_{j-1} < t_j ALWAYS holds for xr in (0, p/2], and q0 == 0 when step0_ok == 0 -> gate = None!
            div_rem_nr_inv_zero_q(b, &y_full, &q_sl[..b_len], &q0, None, c0, h, &p_adv, dirty);
            cswap_regs(b, step0_ok, &y_full, &q_sl);
            b.free_n(&p_adv);
            b.free_n(&y_loc);
        } else {
            {
                let p_q0 = b.alloc_n(extra_pool(b, lehmer_q_cap(), nr_res + 2 * (w0 + g0), 256));
                step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, None, false, c0, h, &p_q0, dirty);
                b.free_n(&p_q0);
            }
            {
                let p_ck = b.alloc_n(extra_pool(b, lehmer_q_cap(), 5, 256));
                check_t_next0_fits_inplace(b, &y_base, y_step0_ref, &q_sl[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, dirty);
                b.free_n(&p_ck);
                let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
                let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(y_ref);
                let p_adv = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
                div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                cswap_regs(b, step0_ok, &y_full, &q_sl);
                b.free_n(&p_adv);
                b.free_n(&y_loc);
            }
            {
                let p_q0 = b.alloc_n(extra_pool(b, lehmer_q_cap(), nr_res + 2 * (w0 + g0), 256));
                b.x(step0_ok);
                step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, Some(step0_ok), true, c0, h, &p_q0, dirty);
                b.x(step0_ok);
                b.free_n(&p_q0);
            }
        }
        b.free_n(&q0);
    }
    // === ULTRA-LEAN B == 1 FAST PATH FOR NO-PAYLOAD h_col_256 (1 single map_cp, ZERO Lehmer, ZERO Stage 5!) ===
    if b_step == 1 {
        if tprev >= 1 {
            y_ovf = b.alloc_n(1);
        }
        let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
        y_sl.extend_from_slice(&y_base);
        y_sl.extend_from_slice(&y_ovf);
        let m_p = b.alloc();
        {
            let sum_ovf = b.alloc();
            let sum_fits = b.alloc();
            let acc = b.alloc_n(40);
            let p_b1 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            let mut y_ext = Vec::with_capacity(ti + 1);
            y_ext.extend_from_slice(&y_sl);
            y_ext.push(sum_ovf);

            b.begin();
            cadd_fast(b, step0_ok, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, dirty);
            b.x(sum_ovf);
            b.and_c(step0_ok, sum_ovf, sum_fits);
            b.x(sum_ovf);
            cadd_fast(b, sum_fits, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, dirty);
            top_prod_acc_signed_zero_out(b, &acc, &r_sl, &y_ext, 258 - 40, false, c0, h, &p_b1, dirty);
            let b1_rec = b.end();

            b.play(&b1_rec, false);
            b.x(acc[39]);
            b.ccx(sum_fits, acc[39], m_p);
            b.x(acc[39]);
            b.play(&b1_rec, true);

            b.free_n(&p_b1);
            b.free_n(&acc);
            b.free(sum_fits);
            b.free(sum_ovf);
        }

        // Advance (y_sl, q_sl) -> (t_{jp-1}, t_{jp}) controlled on m_p, then ONE single map_cp(c=1, m_par=!m_p)!
        {
            let ez = b.alloc_n(5);
            let tmp = b.alloc();
            let g_and = b.alloc();
            let z_pad = b.alloc_n(emax);
            let full_pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            let mut z_ext = Vec::with_capacity(a_len + emax);
            z_ext.extend_from_slice(&r_sl);
            z_ext.extend_from_slice(&z_pad);
            let mut map_dirty: Vec<QubitId> = dirty.to_vec();
            if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }

            // Direct t_j-preserving B=1 advance: q_sl <- t_{j+2} (y_sl stays t_j!), map_cp, then y_sl <- t_{j+1} = q_sl - y_sl!
            cadd_fast(b, m_p, &q_sl, &y_sl, ti, c0, h, &full_pool, dirty);
            b.x(m_p); // m_par = !m_p (1 if m==1, 0 if m==2); c=&[] is literal 1!
            map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &[], m_p, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
            b.x(m_p);
            neg_mod2k_pool(b, &y_sl, Some(m_p), &full_pool, dirty);
            cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &full_pool, dirty);

            b.free_n(&full_pool);
            b.free_n(&z_pad);
            b.free(g_and);
            b.free(tmp);
            b.free_n(&ez);
        }

        b.cx(step0_ok, sign_lane);
        b.cx(m_p, sign_lane);
        b.cx(y_sl[tprev], m_p);
        b.cx(q_sl[tprev], step0_ok);
        b.free(m_p);
        b.free(step0_ok);
        b.swap(y_ovf[0], ring[255 - tprev]);
        b.free_n(&y_ovf);
        b.free(h);
        b.free(c0);
        return;
    }

    let a_col = b.alloc_n(b_step);
    let c_col = b.alloc_n(b_step);
    let m_par_col = b.alloc();
    let pre_cp = if b_step >= 5 {
        let cap = lehmer_q_cap();
        let b_len_s = tprev.max(1);
        let gv_s = if b_len_s < 40 { 5usize } else { 4usize };
        let lzt_s = (if tprev < 64 { 22usize } else { 19usize }).min(b_len_s.saturating_sub(1));
        let lzr_w_s = if b_step.min(a_len.saturating_sub(1)) <= 7 { 3usize } else { 4usize };
        let lzt_w_s = if b_len_s <= 1 { 0usize } else if lzt_s <= 15 { 4usize } else { 5usize };
        let hist_no_cp_s: usize = (1..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
        let hist_cp_s: usize = (2..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
        let cp_body_ex = b_step + (2 * b_step).saturating_sub(hist_no_cp_s - hist_cp_s);
        let y_ovf_s = if tprev >= 1 { b_step } else { 0 };
        let prep_ex = lzt_s.saturating_sub(w + 2) + lzr_w_s + 1 + lzt_w_s;
        let qh_body = (3 * b_step + m_lim + hist_no_cp_s + 6).max(prep_ex);
        let qt_body = (4 * b_step + m_lim + 6).max(prep_ex);
        let direct_uv = (w + gv_s) + (w + 2);
        let sep_uv = w + (w + 2);
        let sep_v_need = w + (w + gv_s) + lzt_s + lzr_w_s + 1 + lzt_w_s;
        let live0 = b.live as usize + y_ovf_s;
        if (live0 + direct_uv + qh_body + 16) <= cap {
            (live0 + direct_uv + qh_body + cp_body_ex + 16) <= cap
        } else if b_step >= 4 && (live0 + sep_v_need) <= cap && (live0 + sep_uv + qh_body) <= cap {
            (live0 + sep_v_need + b_step) <= cap && (live0 + sep_uv + qh_body + cp_body_ex) <= cap
        } else if (live0 + direct_uv + qh_body) <= cap {
            (live0 + direct_uv + qh_body + cp_body_ex) <= cap
        } else if (live0 + direct_uv + qt_body) <= cap {
            false
        } else {
            (live0 + sep_v_need + b_step) <= cap && (live0 + sep_uv + qh_body + cp_body_ex) <= cap
        }
    } else {
        false
    };
    let c_p_pre = if pre_cp { b.alloc_n(b_step) } else { vec![] };
    let cp_ready = {
        let y_ovf_s11 = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_ovf_s11 };
        let mut y_s11: Vec<QubitId> = Vec::with_capacity(ti);
        y_s11.extend_from_slice(&y_base);
        y_s11.extend_from_slice(y_ovf_ref);
        let emitted = substep11_predict_only_256_cp(
            b, &r_sl, &y_s11, &q_sl, tprev, ti, b_step, w, m_lim,
            step0_ok, &a_col, &c_col, if pre_cp { Some(&c_p_pre) } else { None }, m_par_col, c0, h, &[], dirty,
        );
        b.free_n(&y_ovf_s11);
        emitted
    };
    b.cx(m_par_col, sign_lane);

    // Direct t_j-preserving Stage 2-4 (ZERO qy_to_tj_fast_g forward/inverse, y_ovf deferred to Step C -> +B clean andc lanes!)
    let y_short: &[QubitId] = if tprev == 0 { &y_ovf[0..1] } else { &y_base };
    let mut c_p_kept: Vec<QubitId> = vec![];
    let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
    {
        let ec_lim = b_step - 1;

        // Step A: q_sl: t_{j+1} -> t_{jp} = c_col * t_{j+1} + c_p_out * t_j (y_short stays t_j!)
        {
            let cap = lehmer_q_cap();
            let c_p_out = if c_p_pre.is_empty() { b.alloc_n(b_step) } else { c_p_pre };
            let ac_hist: usize = (0..m_lim).map(|s| {
                let w = fib_e_bits(b_step, s);
                if s >= 2 && w == 1 { 0 } else { w }
            }).sum();
            let ac_res_qh = 4 * b_step + m_lim + ac_hist + 9;
            let ac_res = if (b_step == 2 && m_lim == 3) || (b_step == 3 && m_lim == 4) || (b_step == 4 && m_lim == 6) {
                0
            } else if (b.live as usize + ac_res_qh) <= cap {
                ac_res_qh
            } else {
                6 * b_step + m_lim + 7
            };
            let free_b_cp = cap.saturating_sub(b.live as usize + 1);
            let use_exact_b = should_use_map_cp_exact(a_len, ti, y_short.len(), emax, tail, free_b_cp, dirty.len());
            let cp_cost_est = match b_step { 4 => 184usize, 5 => 900, 6 => 1480, _ => 2050 };
            let hold_cost_est = if use_exact_b {
                let p_with = free_b_cp.saturating_sub(ti) + 2;
                let p_no = p_with + b_step;
                let yl_s = y_short.len();
                let d_mul = a_len * (ti.min(p_no) - ti.min(p_with));
                let d_div = a_len * (yl_s.min(p_no + ti - yl_s) - yl_s.min(p_with + ti - yl_s));
                d_mul + d_div
            } else {
                let p_with = free_b_cp.saturating_sub(emax + 6) + 2;
                let p_no = p_with + b_step;
                let l_f = a_len + emax;
                let mut dc = 0usize;
                for m_w in [ti.saturating_sub(2), y_short.len().saturating_sub(2)] {
                    for i in 0..l_f.saturating_sub(1) {
                        let nm = m_w.min(l_f - 1 - i);
                        let rem_t = l_f - 1 - i - nm;
                        let nt = if rem_t <= tail + emax { rem_t } else { tail };
                        let anc = nt.saturating_sub(2);
                        let a_no = p_no.saturating_sub(anc).min(nm);
                        let a_wi = p_with.saturating_sub(anc).min(nm);
                        dc += a_no.saturating_sub(a_wi);
                    }
                }
                dc
            };
            let map_ok_cp = if use_exact_b { free_b_cp >= ti + 4 } else { free_b_cp >= emax + 12 };
            let keep_cp = b_step >= 4
                && (b.live as usize + 5 * b_step + m_lim + ac_hist + 10 + if b_step == 4 { ti } else { 0 }) <= cap
                && map_ok_cp
                && hold_cost_est < cp_cost_est;
            if !cp_ready {
                b.cx(step0_ok, m_par_col);
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 256));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, dirty);
                b.free_n(&p_ac);
                b.cx(step0_ok, m_par_col);
            }
            {
                if (b.live as usize + b_step + 1) <= cap {
                    let q_pad = b.alloc_n(b_step);
                    let p_a = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                    let mut q_ext: Vec<QubitId> = Vec::with_capacity(ti + b_step);
                    q_ext.extend_from_slice(&q_pad);
                    q_ext.extend_from_slice(&q_sl);
                    b.x(step0_ok);
                    b.cx(step0_ok, c_col[0]);
                    b.x(step0_ok);
                    mul_exact_inplace(b, &q_ext, &c_col, ti, c0, h, &p_a, dirty);
                    swap_rotate_left(b, &q_ext, ti);
                    b.x(step0_ok);
                    b.cx(step0_ok, c_col[0]);
                    b.x(step0_ok);
                    let mut p_add: Vec<QubitId> = Vec::with_capacity(p_a.len() + q_pad.len());
                    p_add.extend_from_slice(&p_a);
                    p_add.extend_from_slice(&q_pad);
                    if tprev == 0 {
                        cadd_fast(b, y_ovf[0], &q_sl, &c_p_out, ti, c0, h, &p_add, dirty);
                    } else {
                        add_prod_signed(b, &q_sl, &y_base, &c_p_out, false, c0, h, &p_add, dirty);
                    }
                    b.free_n(&p_a);
                    b.free_n(&q_pad);
                } else {
                    let ez_a = b.alloc_n(4);
                    let tmp_a = b.alloc();
                    let g_and_a = b.alloc();
                    let p_a = b.alloc_n(extra_pool(b, cap, 0, 256));
                    b.begin();
                    v2_probe_pool(b, &c_col, &ez_a, ec_lim, Some(step0_ok), tmp_a, &p_a, dirty);
                    let pc_a = b.end();
                    b.play(&pc_a, false);
                    barrel_rot(b, &c_col, &ez_a, true);
                    barrel_rot(b, &q_sl, &ez_a, false);
                    mul_odd_small_exact(b, &q_sl, &c_col, None, g_and_a, c0, h, &p_a, dirty);
                    barrel_rot(b, &c_col, &ez_a, false);
                    b.play(&pc_a, true);
                    if tprev == 0 {
                        cadd_fast(b, y_ovf[0], &q_sl, &c_p_out, ti, c0, h, &p_a, dirty);
                    } else {
                        add_prod_signed(b, &q_sl, &y_base, &c_p_out, false, c0, h, &p_a, dirty);
                    }
                    b.free_n(&p_a);
                    b.free(g_and_a);
                    b.free(tmp_a);
                    b.free_n(&ez_a);
                }
            }
            if !keep_cp {
                b.cx(step0_ok, m_par_col);
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 256));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, dirty);
                b.free_n(&p_ac);
                b.cx(step0_ok, m_par_col);
                b.free_n(&c_p_out);
            } else {
                c_p_kept = c_p_out;
            }
        }

        let g_and = b.alloc();

        // Step B: ONE direct map_cp with (q_sl = t_{jp}, y_short = t_j) — exact-integer when cheaper!
        {
            let cap = lehmer_q_cap();
            let mut map_dirty: Vec<QubitId> = dirty.to_vec();
            if map_dirty.len() < a_len + ti.max(emax) + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }
            let free_b = cap.saturating_sub(b.live as usize);
            if should_use_map_cp_exact(a_len, ti, y_short.len(), emax, tail, free_b, map_dirty.len()) {
                let z_pad = b.alloc_n(ti);
                let p_map = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                map_cp_exact_g(b, &r_sl, &z_pad, &q_sl, y_short, &c_col, m_par_col, step0_ok, g_and, c0, h, &p_map, &map_dirty);
                b.free_n(&p_map);
                b.free_n(&z_pad);
            } else {
                let ez = b.alloc_n(5);
                let tmp = b.alloc();
                let z_pad = b.alloc_n(emax);
                let mut z_ext = Vec::with_capacity(a_len + emax);
                z_ext.extend_from_slice(&r_sl);
                z_ext.extend_from_slice(&z_pad);
                let p_map = b.alloc_n(extra_pool(b, cap, 0, 256));
                map_cp_fast_g(b, &z_ext, &q_sl, y_short, &c_col, m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &p_map, &map_dirty);
                b.free_n(&p_map);
                b.free_n(&z_pad);
                b.free(tmp);
                b.free_n(&ez);
            }
        }

        if tprev >= 1 {
            for k in 0..ti { y_sl.push(ring[255 - k]); }
        } else {
            y_sl.extend_from_slice(&y_base);
            y_sl.extend_from_slice(&y_ovf);
        }

        // Step C: y_ext: t_j -> t_{jp-1} = ((-1)^{m_par_p} * t_j + a_col * t_{jp}) / c_col
        {
            let y_pad = b.alloc_n(b_step);
            let mut y_ext = Vec::with_capacity(ti + b_step);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            let p_c = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));

            b.cx(step0_ok, m_par_col);
            neg_mod2k_pool(b, &y_ext, Some(m_par_col), &p_c, dirty);
            b.cx(step0_ok, m_par_col);

            add_prod_signed(b, &y_ext, &q_sl, &a_col, false, c0, h, &p_c, dirty);

            b.x(step0_ok);
            b.cx(step0_ok, c_col[0]);
            b.x(step0_ok);
            div_exact_inplace(b, &y_ext, &c_col, ti, c0, h, &p_c, dirty);
            swap_rotate_left(b, &y_ext, b_step);
            b.x(step0_ok);
            b.cx(step0_ok, c_col[0]);
            b.x(step0_ok);

            b.free_n(&p_c);
            b.free_n(&y_pad);
        }

        b.free(g_and);
    }

    {
        let p_nz = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, b_step));
        nz_probe_pool(b, &c_col, step0_ok, None, &p_nz, dirty);
        b.free_n(&p_nz);
    }
    b.free(step0_ok);
    {
        stage5_reverse_euclid_uncompute_cp(
            b, &q_sl, &y_sl, tprev, b_step, m_lim, &a_col, &c_col,
            if c_p_kept.is_empty() { None } else { Some(&c_p_kept) },
            m_par_col, c0, h, &[], dirty,
        );
    }

    b.free_n(&c_p_kept);

    b.free(m_par_col);
    b.free_n(&c_col);
    b.free_n(&a_col);
    if tprev == 0 {
        for k in 0..b_step { b.swap(y_ovf[k], ring[255 - tprev - k]); }
    }
    b.free_n(&y_ovf);
    b.free(h);
    b.free(c0);
}

/// Zero-ring-overhead midpoint SWITCH (no payload) that ALSO outputs `m_bit_out ^= (j_mid - 1 + delta) & 1`!
pub fn switch_midpoint_256(
    b: &mut B,
    ring: &[QubitId],  // exact len 256
    q_reg: &[QubitId], // exact len 128
    q0_bits: usize,
    emax: usize,
    tail: usize,
    sign_lane: QubitId,
    m_bit_out: QubitId,
    dirty: &[QubitId],
) {
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();

    let c0 = b.alloc();
    let h = b.alloc();
    let b_sw = b.alloc();

    let y_pad = b.alloc_n(q0_bits);
    {
        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();
        let one_act = b.alloc();
        let y_v2 = b.alloc_n(emax);
        let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        let mut y_ext = Vec::with_capacity(128 + q0_bits + emax);
        y_ext.extend_from_slice(&y_sl);
        y_ext.extend_from_slice(&y_pad);
        y_ext.extend_from_slice(&y_v2);

        b.x(one_act);
        map_cp_fast_g(b, &y_ext, &r_sl, &q_sl, &[], one_act, one_act, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, dirty);
        b.x(one_act);
        b.free_n(&p_sw);
        b.free_n(&y_v2);
        b.free(one_act);
        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
    }

    {
        let p_mcx = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, q0_bits));
        let mut ctrls = Vec::with_capacity(q0_bits);
        for &q in &y_pad { b.x(q); ctrls.push(q); }
        mcx_pool(b, &ctrls, b_sw, &p_mcx, dirty);
        for &q in &y_pad { b.x(q); }
        b.free_n(&p_mcx);
    }
    b.cx(b_sw, sign_lane);
    b.cx(sign_lane, m_bit_out);

    {
        let q_sw = b.alloc_n(q0_bits);
        let mut y_div = Vec::with_capacity(128 + q0_bits);
        y_div.extend_from_slice(&y_sl);
        y_div.extend_from_slice(&y_pad);
        b.x(b_sw);
        {
            let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(2));
            div_rem_nr_zero_hi(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, dirty);
            b.free_n(&p_sw);
        }
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        let cap_sw = lehmer_q_cap();
        let free_after_ypad = cap_sw.saturating_sub((b.live as usize).saturating_sub(y_pad.len()));
        let w_sw = ((free_after_ypad.saturating_sub(15)) / 2).saturating_sub(2).min(36);
        if w_sw >= 28 {
            b.free_n(&y_pad);
            let sw_res = if free_after_ypad >= 2 * (w_sw + 2) + 7 + q0_bits + 4 {
                2 * (w_sw + 2) + 7
            } else {
                2 * (w_sw + 2) + 11
            };
            let p_sw = b.alloc_n(extra_pool(b, cap_sw, sw_res, 256).max(2));
            step0_predict_q0(b, &r_sl, &y_sl, &q_sl, w_sw, &q_sw, Some(b_sw), true, c0, h, &p_sw, dirty);
            b.free_n(&p_sw);
        } else {
            let y_v2 = b.alloc_n(emax);
            let ez = b.alloc_n(5);
            let tmp = b.alloc();
            let g_and = b.alloc();
            let p_sw = b.alloc_n(extra_pool(b, cap_sw, 0, 256).max(1));
            let mut y_ext = Vec::with_capacity(128 + q0_bits + emax);
            y_ext.extend_from_slice(&y_div);
            y_ext.extend_from_slice(&y_v2);

            b.begin();
            map_cp_fast_g(b, &y_ext, &r_sl, &q_sl, &[], b_sw, b_sw, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, dirty);
            let mcp_rec = b.end();

            b.play(&mcp_rec, false);
            let mut sub_pool = p_sw.clone();
            sub_pool.extend_from_slice(&y_v2);
            add_prod_signed(b, &y_div, &r_sl, &q_sw, true, c0, h, &sub_pool, dirty);
            div_rem_nr_inv_zero_q_with_pad_ex(b, &y_div, &r_sl, &q_sw, Some(b_sw), true, c0, h, &p_sw, dirty, &y_v2);
            b.play(&mcp_rec, true);

            b.free_n(&p_sw);
            b.free(g_and);
            b.free(tmp);
            b.free_n(&ez);
            b.free_n(&y_v2);
            b.free_n(&y_pad);
        }
        b.x(b_sw);
        b.free_n(&q_sw);
    }

    {
        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();
        let q_v2 = b.alloc_n(emax);
        let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        let mut q_ext = Vec::with_capacity(128 + emax);
        q_ext.extend_from_slice(&q_sl);
        q_ext.extend_from_slice(&q_v2);
        map_cp_fast_g(b, &q_ext, &y_sl, &r_sl, &[], b_sw, b_sw, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, dirty);
        b.free_n(&p_sw);
        b.free_n(&q_v2);
        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        cswap_regs(b, b_sw, &y_sl, &q_sl);
    }

    {
        let w_ck = 30usize;
        let guard = 3usize;
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        b.begin();
        top_prod_acc_signed_zero_out(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, false, c0, h, &p_sw, dirty);
        for &q in &u_ck { b.x(q); }
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe_pool(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, dirty);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }

    b.free(b_sw);
    b.free(h);
    b.free(c0);
}

/// Ultra-low-qubit tapered payload schedule (`Q <= 715`, 54 cols!) with `B = 6 -> 5 -> 4 -> 3 -> 2 -> 1`,
/// hitting `ti = 16` cleanly for `ExactFromLowProbe`!
pub fn tapered_schedule_q725() -> Vec<ColSpec> {
    pl_sched_q715()
}

pub fn pl_sched_q715() -> Vec<ColSpec> {
    let mut v = Vec::new();
    let mut cur = 0usize;
    // t = 0..25: 5 x B=5 (tapered w = 28 -> 28 -> 28 -> 27 -> 26, q0 = 23, guard=2, STRICT Q <= 720!)
    for i in 0..5 {
        let w = if i < 3 { 28 } else if i == 3 { 27 } else { 26 };
        v.push(ColSpec { tprev: cur, ti: cur + 5, b_step: 5, w, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 });
        cur += 5;
    }
    // t = 25..45: 5 x B=4 (tapered w = 27 -> 27 -> 27 -> 27 -> 25, q0 = 23, guard=2, STRICT Q <= 720!)
    for i in 0..5 {
        let w = if i < 4 { 27 } else { 25 };
        v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 });
        cur += 4;
    }
    // t = 45..69: 8 x B=3 (tapered w = 25 -> 24, q0 = 23, guard=2, STRICT Q <= 720!)
    for i in 0..8 {
        let w = if i < 7 { 25 } else { 24 };
        v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 });
        cur += 3;
    }
    // t = 69..97: 14 x B=2 (tapered w = 24 -> 23 -> 22 -> 21, q0 = 23, STRICT Q <= 720!)
    for i in 0..14 {
        let w = if i < 9 { 24 } else if i < 11 { 23 } else if i < 12 { 22 } else { 21 };
        v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 });
        cur += 2;
    }
    // t = 97..110: 13 x B=1 (q0 = 23, ol0 = 29/27 NR -> STRICT Q <= 720!)
    for _ in 0..13 {
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    // t = 110..114: 4 x B=1 (q0 = 22, ol0 = 27 NR / 26 -> STRICT Q <= 720!)
    for _ in 0..4 {
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: 22, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    // t = 114..118: 4 x B=1 (q0 = 20, ol0 = 26 -> Q=720)
    for _ in 0..4 {
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    // t = 118..123: 5 x B=1 (q0 = 19, ol0 = 25/24 -> Q=720)
    for _ in 0..5 {
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    // t = 123..128: 5 x B=1 (q0 = 18, ol0 = 23/22 -> Q=720)
    for _ in 0..5 {
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: 18, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    assert_eq!(cur, 128);
    v
}

/// Dedicated aggressive NO-PAYLOAD schedule for `T2` and `T3` (STRICT `Q <= 720`, 39 cols!)
pub fn inv_sched_q715() -> Vec<ColSpec> {
    let mut v = Vec::new();
    let mut cur = 0usize;
    // t = 0..24: 4 x B=6 (w=29, guard=2 -> w-B=23, q0=23)
    for _ in 0..4 {
        v.push(ColSpec { tprev: cur, ti: cur + 6, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 });
        cur += 6;
    }
    // t = 24..79: 11 x B=5 (w=28, guard=2 -> w-B=23, q0=23..24, STRICT Q <= 720!)
    for _ in 0..11 {
        let q0 = if cur < 69 { 23 } else { 24 };
        v.push(ColSpec { tprev: cur, ti: cur + 5, b_step: 5, w: 28, q0_bits: q0, m_lim: 7, emax: 22, tail: 31 });
        cur += 5;
    }
    // t = 79..99: 5 x B=4 (w=27, guard=2 -> w-B=23, q0=24!)
    for _ in 0..5 {
        v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w: 27, q0_bits: 24, m_lim: 6, emax: 22, tail: 31 });
        cur += 4;
    }
    // t = 99..105: 2 x B=3 (tapered w = 25 -> 24, q0=24, STRICT Q <= 720!)
    for i in 0..2 {
        let w = if i == 0 { 25 } else { 24 };
        v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 24, m_lim: 4, emax: 22, tail: 31 });
        cur += 3;
    }
    // t = 105..108: 1 x B=3 (w=24, q0=24, STRICT Q <= 720!)
    v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w: 24, q0_bits: 24, m_lim: 4, emax: 22, tail: 31 });
    cur += 3;
    // t = 108..114: 3 x B=2 (tapered w = 24 -> 23 -> 22, q0=22, ol0=27 NR, STRICT Q <= 720!)
    for i in 0..3 {
        let w = 24 - i;
        v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: 22, m_lim: 3, emax: 22, tail: 31 });
        cur += 2;
    }
    // t = 114..128: 14 x B=1 (q0 = 20 at 114..116 NR, 21 at 116..118, 19 at 118..128 -> Q <= 720!)
    for _ in 0..14 {
        let q0 = if cur < 116 { 20 } else if cur < 118 { 21 } else { 19 };
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: q0, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    assert_eq!(cur, 128);
    v
}

/// No-payload Self-Dual Inverter `T3` (`ring.len() == 256`) outputting `(y, sign_lane = s_y, m_bit_out = m_bit)`.
/// Note: Because `H^{-1} o SWITCH o H` is self-dual, `T2 = T3^{-1}` is exact inverse (uncomputes `s_y` and `m_bit`)!
pub fn f_self_dual_inv_256(
    b: &mut B,
    ring: &[QubitId],
    sign_lane: QubitId,
    m_bit_out: QubitId,
    sched: &[ColSpec],
    dirty: &[QubitId],
    invert: bool,
) {
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut col_recs: Vec<(usize, Vec<super::builder::G>)> = Vec::with_capacity(sched.len());
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        b.begin();
        h_col_256(b, ring, &q_reg, cs, sign_lane, dirty);
        let rec = b.end();
        b.play(&rec, false);
        col_recs.push((grow, rec));
    }

    let last = sched.last().unwrap();
    if !invert {
        switch_midpoint_256(b, ring, &q_reg, 22, 21, last.tail, sign_lane, m_bit_out, dirty);
    } else {
        b.begin();
        switch_midpoint_256(b, ring, &q_reg, 22, 21, last.tail, sign_lane, m_bit_out, dirty);
        let sw_rec = b.end();
        b.play(&sw_rec, true);
    }

    for (idx, (grow, rec)) in col_recs.into_iter().enumerate().rev() {
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    assert!(q_reg.is_empty());
    b.allow_rec_free = prev_allow;
}

/// Exact 1.0-T/bit addition/subtraction of a 128-bit compile-time constant into `out`,
/// loading chunks into clean `pool` wires (0 Toffolis to load/clear, 1.0 T/bit add).
fn add_const_u128_pool(
    b: &mut B,
    out: &[QubitId],
    val: u128,
    sub: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if val == 0 || out.is_empty() { return; }
    let chunk_w = (pool.len() / 2).clamp(1, 32);
    let mut bit = 0usize;
    while bit < 128 && bit < out.len() {
        let w = chunk_w.min(128 - bit).min(out.len() - bit);
        let slice = (val >> bit) & if w == 128 { u128::MAX } else { (1u128 << w) - 1 };
        if slice != 0 {
            let cw = &pool[..w];
            let p_sub = &pool[w..];
            for i in 0..w {
                if ((slice >> i) & 1) == 1 { b.x(cw[i]); }
            }
            add_uncontrolled_tail(b, sub, &out[bit..bit + w], cw, &out[bit + w..], c0, h, p_sub, dirty);
            for i in 0..w {
                if ((slice >> i) & 1) == 1 { b.x(cw[i]); }
            }
        }
        bit += w;
    }
}

/// Exact zero-initialized 64- or 65-bit square `out[0..2n] <- w^2` (`out` MUST be `|0>` on entry, `out.len() >= 2n + 2`):
/// Uses the exact signed-binary half-triangle identity `w^2 = sum_{j=1}^{n-1} (2*w_j-1)*2^j*w[0..j] + 2^n*w - Q(w)`
/// with a 0-Toffoli `+2^{2j}` running bias so every row has `nt == 2` (1 T) and lends `out[2j+2..]` as clean `andc`!
fn add_sq_zero_out(
    b: &mut B,
    out: &[QubitId],
    w: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let n = w.len();
    assert!(n == 64 || n == 65);
    assert!(out.len() >= 2 * n + 2 && pool.len() >= 32);
    let ol = out.len();
    for j in 1..n {
        // By induction, S_{j-1} < (2/3)*4^j < 2^{2j}, so out[2j] is guaranteed |0>!
        b.x(out[2 * j]);
        let tl = &out[2 * j..2 * j + 2];
        let mut lp: Vec<QubitId> = Vec::with_capacity(pool.len() + (ol - (2 * j + 2)));
        lp.extend_from_slice(pool);
        lp.extend_from_slice(&out[2 * j + 2..ol]);
        let andc = &lp[..lp.len().min(j)];
        b.x(w[j]);
        b.cx(w[j], c0);
        add_signed_tail(b, w[j], c0, &out[j..2 * j], &w[0..j], tl, h, &[], dirty, andc);
        b.cx(w[j], c0);
        b.x(w[j]);
    }
    // + 2^n * w
    add_uncontrolled_tail(b, false, &out[n..2 * n], w, &out[2 * n..ol], c0, h, pool, dirty);
    // - Q(w) = - sum_{j=0}^{n-1} w_j * 4^j (split into two 63-bit halves using 31 clean |0> wires from pool[..31])
    let zeros = &pool[..31];
    let p_q = &pool[31..];
    let mut q_lo: Vec<QubitId> = Vec::with_capacity(63);
    for j in 0..32usize {
        q_lo.push(w[j]);
        if j < 31 { q_lo.push(zeros[j]); }
    }
    add_uncontrolled_tail(b, true, &out[0..63], &q_lo, &out[63..ol], c0, h, p_q, dirty);
    let mut q_hi: Vec<QubitId> = Vec::with_capacity(63);
    for j in 0..32usize {
        q_hi.push(w[32 + j]);
        if j < 31 { q_hi.push(zeros[j]); }
    }
    add_uncontrolled_tail(b, true, &out[64..127], &q_hi, &out[127..ol], c0, h, p_q, dirty);
    if n == 65 {
        add_const_1_pool(b, &out[128..ol], Some(w[64]), true, pool, dirty);
    }
    // Remove exact running bias sum_{j=1}^{n-1} 2^{2j} = (4^n - 4) / 3
    const BIAS_SQ64: u128 = 0x5555_5555_5555_5555_5555_5555_5555_5554u128;
    add_const_u128_pool(b, out, BIAS_SQ64, true, c0, h, pool, dirty);
    if n == 65 {
        add_const_1_pool(b, &out[128..ol], None, true, pool, dirty);
    }
}

/// Exact zero-initialized 64x64 product `out[0..128] <- a * b_reg` (`out` MUST be `|0>` on entry, `out.len() >= 129`):
/// Uses signed-binary with a 0-Toffoli `+2^{63+k}` running bias so every row has `nt == 2` and lends `out[65+k..]`!
fn add_mul64_zero_out(
    b: &mut B,
    out: &[QubitId],
    a: &[QubitId],
    b_reg: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    assert_eq!(a.len(), 64);
    assert_eq!(b_reg.len(), 64);
    assert!(out.len() >= 129);
    let ol = out.len();
    for k in 1..64usize {
        let sh = k - 1;
        if k > 1 {
            b.cx(out[63 + k], out[64 + k]);
        }
        b.x(out[63 + k]);
        let tl = &out[63 + k..65 + k];
        let mut lp: Vec<QubitId> = Vec::with_capacity(pool.len() + (ol - (65 + k)));
        lp.extend_from_slice(pool);
        lp.extend_from_slice(&out[65 + k..ol]);
        let andc = &lp[..lp.len().min(64)];
        b.x(b_reg[k]);
        b.cx(b_reg[k], c0);
        add_signed_tail(b, b_reg[k], c0, &out[sh..sh + 64], a, tl, h, &[], dirty, andc);
        b.cx(b_reg[k], c0);
        b.x(b_reg[k]);
    }
    add_uncontrolled_tail(b, false, &out[63..127], a, &out[127..ol], c0, h, pool, dirty);
    b.x(b_reg[0]);
    csub_fast(b, b_reg[0], out, a, ol, c0, h, pool, dirty);
    b.x(b_reg[0]);
    // Remove bias 2^{127} - 2^{64} -> add +2^{64}, sub 2^{127}
    add_const_1_pool(b, &out[64..ol], None, false, pool, dirty);
    add_const_1_pool(b, &out[127..ol], None, true, pool, dirty);
}

/// Exact reversible modular addition `x <- (x + (v << sh)) mod p` (`x` in `[0, p)`, `0 <= (v << sh) < p`,
/// i.e. `sh + v.len() <= 255` or `(sh + v.len() == 256 && sh >= 33)`), using `p = 2^{256} - C` (`C = 2^{32} + 977`).
/// Uses 10-bit `C` loading + single-pass `nz_probe_pool` wrap detection + single conditional `+C` (~2x cheaper and -20 Q vs 33-bit `c_reg`!).
fn modadd_shifted_p(
    b: &mut B,
    x: &[QubitId],
    v: &[QubitId],
    sh: usize,
    sub: bool,
    cout: QubitId,
    hi_nz: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    use super::frogdrop::{inc_mixed, inc_mixed_x};
    assert_eq!(x.len(), 256);
    let vl = v.len();
    if vl == 0 { return; }
    assert!(sh + vl <= 255 || (sh + vl == 256 && sh >= 33));
    assert!(pool.len() >= 14);
    const C10_BITS: [usize; 6] = [0, 4, 6, 7, 8, 9]; // 977 = 0x3D1

    let do_add = |b: &mut B| {
        let mut x_full: Vec<QubitId> = Vec::with_capacity(257);
        x_full.extend_from_slice(x);
        x_full.push(cout);

        // 1. x_full <- x + (v << sh)
        add_uncontrolled_tail(b, false, &x[sh..sh + vl], v, &x_full[sh + vl..257], c0, h, pool, dirty);

        // 2. Compute wrap = cout ^ ([x[33..256] == all-1s] & [x[0..33] >= 2^{32} - 977]) in ONE nz_probe_pool pass!
        //    Since x < p and (v<<sh) < p, cout==1 and [x>=p] are strictly mutually exclusive!
        {
            let c33_flag = pool[0];
            let tmp_m = pool[1];
            let tmp_lo = pool[2];
            let tmp_and = pool[3];
            let p_w = &pool[4..];
            b.begin();
            for &q in &x[10..32] { b.x(q); }
            nz_probe_pool(b, &x[10..32], tmp_m, None, p_w, dirty);
            b.x(tmp_m); // tmp_m == [x[10..32] == all-1s]
            for &q in &x[10..32] { b.x(q); }
            ge_const(b, &x[0..10], (1024 - 977) as isize, tmp_lo, p_w);
            b.and_c(tmp_m, tmp_lo, tmp_and);
            // c33_flag = x[32] | tmp_and = 1 ^ (!x[32] & !tmp_and)
            b.x(x[32]);
            b.x(tmp_and);
            b.and_c(x[32], tmp_and, c33_flag);
            b.x(c33_flag);
            b.x(tmp_and);
            b.x(x[32]);
            let c33_rec = b.end();

            b.play(&c33_rec, false);
            for &q in &x[33..256] { b.x(q); }
            b.cx(c33_flag, cout);
            nz_probe_pool(b, &x[33..256], cout, Some(c33_flag), p_w, dirty);
            for &q in &x[33..256] { b.x(q); }
            b.play(&c33_rec, true);
        }

        // 3. If cout == 1 (wrap): x[0..256] += 977 + 2^{32} (mod 2^{256}) using ONLY 10-bit c_reg + ONE 223-bit inc!
        {
            let c10 = &pool[0..10];
            let c32 = pool[10];
            let c33 = pool[11];
            let tmp_b = pool[12];
            let p_c = &pool[13..];

            for &bit in &C10_BITS { b.cx(cout, c10[bit]); }
            let mut tl32: Vec<QubitId> = Vec::with_capacity(23);
            tl32.extend_from_slice(&x[10..32]);
            tl32.push(c32);
            add_uncontrolled_tail(b, false, &x[0..10], c10, &tl32, c0, h, p_c, dirty);

            // c33 = cout & (x[32] | c32), x[32] ^= cout ^ c32 (c32 <= cout always!)
            b.x(x[32]);
            b.x(c32);
            b.and_c(x[32], c32, tmp_b);
            b.x(c32);
            b.x(x[32]);
            b.x(tmp_b);
            b.and_c(cout, tmp_b, c33);
            b.x(tmp_b);
            // Uncompute tmp_b = !x[32]_old & !c32 BEFORE mutating x[32]
            b.x(x[32]);
            b.x(c32);
            b.and_u(x[32], c32, tmp_b);
            b.x(c32);
            b.x(x[32]);

            b.cx(cout, x[32]);
            b.cx(c32, x[32]);

            if super::devsw_d2::on(4) {
                inc_mixed_x(b, c33, &x[33..256], p_c, dirty, &[cout]);
            } else {
                inc_mixed(b, c33, &x[33..256], p_c, dirty);
            }

            // Uncompute c33 = cout & (!x[32]_new | c32) = cout & !(x[32]_new & !c32)
            b.x(c32);
            b.and_c(x[32], c32, tmp_b);
            b.x(c32);
            b.x(tmp_b);
            b.and_u(cout, tmp_b, c33);
            b.x(tmp_b);
            b.x(c32);
            b.and_u(x[32], c32, tmp_b);
            b.x(c32);

            // Uncompute c32 = cout & [x[0..32] < 977] in ONE ge_probe_pool pass (deletes 2x nz_probe_pool(22)!)
            let mut p_u: Vec<QubitId> = Vec::with_capacity(pool.len() - 10);
            p_u.extend_from_slice(&pool[11..]);
            p_u.push(hi_nz);
            b.cx(cout, c32);
            ge_probe_pool(b, &x[0..32], c10, c32, Some(cout), c0, &p_u, dirty);

            for &bit in &C10_BITS { b.cx(cout, c10[bit]); }
        }

        // 4. Uncompute cout = [x_new < (v << sh)] = [x_new[sh..256] < v] in ONE ge_probe_pool pass!
        let mut p_u4: Vec<QubitId> = Vec::with_capacity(pool.len() + 1);
        p_u4.extend_from_slice(pool);
        p_u4.push(hi_nz);
        b.x(cout);
        ge_probe_pool(b, &x[sh..256], v, cout, None, c0, &p_u4, dirty);
    };

    if !sub {
        do_add(b);
    } else {
        b.begin();
        do_add(b);
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Exact reversible modular addition `x <- (x +/- (v * 2^s)) mod p` for arbitrary compile-time shift `s`,
/// recursively folding bits `>= 256` via `2^{256} == C = 2^{32} + 2^{10} - 2^5 - 2^4 + 1 (mod p)`.
fn modadd_2pow_p(
    b: &mut B,
    x: &[QubitId],
    v: &[QubitId],
    s: usize,
    sub: bool,
    cout: QubitId,
    hi_nz: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if v.is_empty() { return; }
    if s < 256 {
        let cap_lo = if s >= 33 { 256 - s } else { 255 - s };
        let n_lo = v.len().min(cap_lo);
        if n_lo > 0 {
            modadd_shifted_p(b, x, &v[..n_lo], s, sub, cout, hi_nz, c0, h, pool, dirty);
        }
        if n_lo < v.len() {
            modadd_2pow_p(b, x, &v[n_lo..], s + n_lo, sub, cout, hi_nz, c0, h, pool, dirty);
        }
    } else {
        let sp = s - 256;
        // Precompute `chunk * C` (`cw + 33` Q) leaving >= 14 Q for modadd_shifted_p -> cuts 3 chunks to 2 on Q>=755!
        let max_cw = pool.len().saturating_sub(47);
        if max_cw >= 2 && (v.len() <= max_cw || max_cw * 4 >= v.len()) {
            let mut pos = 0usize;
            while pos < v.len() {
                let mut cw = max_cw.min(v.len() - pos);
                let cur_sp = sp + pos;
                // Avoid tiny 1..8-bit spills over 256 when trimming cw avoids a 5-term recursive split!
                if cur_sp < 256 - 33 && cur_sp + cw + 33 > 256 && cur_sp + cw + 33 <= 256 + 16 {
                    let trimmed = 256 - 33 - cur_sp;
                    if trimmed >= 2 { cw = trimmed; }
                }
                let vc = &v[pos..pos + cw];
                let tl_len = cw + 33;
                let tmp_c = &pool[..tl_len];
                let p_rem = &pool[tl_len..];
                b.begin();
                // Compute 977 * vc into tmp_c[..cw+11] FIRST while tmp_c[cw+11..tl_len] is |0> (+22 clean Q & -22 tail bits!),
                // then add +2^{32}*vc LAST (1-bit tail!).
                let mut p_977: Vec<QubitId> = Vec::with_capacity(p_rem.len() + 22);
                p_977.extend_from_slice(p_rem);
                p_977.extend_from_slice(&tmp_c[cw + 11..tl_len]);
                for i in 0..cw { b.cx(vc[i], tmp_c[i]); }
                add_uncontrolled_tail(b, false, &tmp_c[10..10 + cw], vc, &tmp_c[10 + cw..cw + 11], c0, h, &p_977, dirty);
                add_uncontrolled_tail(b, true, &tmp_c[5..5 + cw], vc, &tmp_c[5 + cw..cw + 11], c0, h, &p_977, dirty);
                add_uncontrolled_tail(b, true, &tmp_c[4..4 + cw], vc, &tmp_c[4 + cw..cw + 11], c0, h, &p_977, dirty);
                add_uncontrolled_tail(b, false, &tmp_c[32..32 + cw], vc, &tmp_c[32 + cw..tl_len], c0, h, p_rem, dirty);
                let rec = b.end();
                b.play(&rec, false);
                modadd_2pow_p(b, x, tmp_c, cur_sp, sub, cout, hi_nz, c0, h, p_rem, dirty);
                b.play(&rec, true);
                pos += cw;
            }
            return;
        }
        // 2^{256} == 2^{32} + 2^{10} - 2^5 - 2^4 + 1 (mod p)
        modadd_2pow_p(b, x, v, sp + 32, sub, cout, hi_nz, c0, h, pool, dirty);
        modadd_2pow_p(b, x, v, sp + 10, sub, cout, hi_nz, c0, h, pool, dirty);
        modadd_2pow_p(b, x, v, sp + 5, !sub, cout, hi_nz, c0, h, pool, dirty);
        modadd_2pow_p(b, x, v, sp + 4, !sub, cout, hi_nz, c0, h, pool, dirty);
        modadd_2pow_p(b, x, v, sp, sub, cout, hi_nz, c0, h, pool, dirty);
    }
}

/// Exact 100%-reversible fast secp256k1 modular squarer `x <- (lam^2 - x) mod p` (`lam` untouched, `0 <= x, lam < p`):
/// Splits `lam` into four 64-bit limbs, computes each shift group into a zero-initialized 131-bit buffer at 1.0 T/bit,
/// folds mod `p = 2^{256} - (2^{32} + 977)` via `modadd_2pow_p`, and uncomputes the buffer.
/// Cuts outer EC squaring from 905,920 T (`sq_horner`) down to ~80k T (-825k T exact!) with peak <= `lehmer_q_cap()`.
pub fn sq_modp_fast(b: &mut B, x: &[QubitId], lam: &[QubitId]) {
    use super::modp_frogdrop::ctrl_neg_nm;
    use super::pointadd_frogdrop::sq_horner;
    assert_eq!(x.len(), 256);
    assert_eq!(lam.len(), 256);

    let cap = lehmer_q_cap();
    // Need 131 (buf) + 4 (cout, hi_nz, c0, h) + >= 32 (pool) = 167 clean qubits; falls back cleanly on ultra-narrow Q!
    if (b.live as usize + 167) > cap {
        let d_sq = b.alloc();
        sq_horner(b, x, lam, d_sq);
        b.free(d_sq);
        return;
    }

    // 1. x <- (-x) mod p strictly in [0, p) (0 -> 0, x != 0 -> p - x; ctrl_neg_nm alone maps 0 -> p!)
    let buf = b.alloc_n(131);
    let cout = b.alloc();
    let hi_nz = b.alloc();
    let c0 = b.alloc();
    let h = b.alloc();
    let pool = b.alloc_n(extra_pool(b, cap, 0, 256).max(32));

    {
        let mut neg_pool: Vec<QubitId> = Vec::with_capacity(buf.len() + pool.len());
        neg_pool.extend_from_slice(&buf);
        neg_pool.extend_from_slice(&pool);
        nz_probe_pool(b, x, hi_nz, None, &neg_pool, lam);
        ctrl_neg_nm(b, x, Some(hi_nz), lam);
        nz_probe_pool(b, x, hi_nz, None, &neg_pool, lam);
    }

    let w0 = &lam[0..64];
    let w1 = &lam[64..128];
    let w2 = &lam[128..192];
    let w3 = &lam[192..256];

    let apply_group = |b: &mut B, len: usize, shift: usize, build_fn: &dyn Fn(&mut B)| {
        b.begin();
        build_fn(b);
        let rec = b.end();
        b.play(&rec, false);
        modadd_2pow_p(b, x, &buf[..len], shift, false, cout, hi_nz, c0, h, &pool, lam);
        b.play(&rec, true);
    };

    // Pure zero-out 10-term split: eliminates ALL THREE expensive non-zero add_prod_signed calls!
    apply_group(b, 128, 0, &|b| { add_sq_zero_out(b, &buf, w0, c0, h, &pool, x); });
    apply_group(b, 128, 65, &|b| { add_mul64_zero_out(b, &buf, w0, w1, c0, h, &pool, x); });
    apply_group(b, 128, 128, &|b| { add_sq_zero_out(b, &buf, w1, c0, h, &pool, x); });
    apply_group(b, 128, 129, &|b| { add_mul64_zero_out(b, &buf, w0, w2, c0, h, &pool, x); });
    apply_group(b, 128, 193, &|b| { add_mul64_zero_out(b, &buf, w0, w3, c0, h, &pool, x); });
    apply_group(b, 128, 193, &|b| { add_mul64_zero_out(b, &buf, w1, w2, c0, h, &pool, x); });
    apply_group(b, 128, 256, &|b| { add_sq_zero_out(b, &buf, w2, c0, h, &pool, x); });
    apply_group(b, 128, 257, &|b| { add_mul64_zero_out(b, &buf, w1, w3, c0, h, &pool, x); });
    apply_group(b, 128, 321, &|b| { add_mul64_zero_out(b, &buf, w2, w3, c0, h, &pool, x); });
    apply_group(b, 128, 384, &|b| { add_sq_zero_out(b, &buf, w3, c0, h, &pool, x); });

    b.free_n(&pool);
    b.free(h);
    b.free(c0);
    b.free(hi_nz);
    b.free(cout);
    b.free_n(&buf);
}

/// Complete 256-bit secp256k1 Quantum Affine EC Point Addition `(x, y) += (ox, oy)` using
/// Self-Dual Bounded-Overshoot Lehmer 3-of-4 Euclid + Macro-Block Payload!
/// Four traversals: `T1 = F_pl`, `T2 = F^{-1}`, `sq_horner`, `T3 = F`, `T4 = T1^{-1}`!
pub fn point_add_lehmer(b: &mut B, sched: &[ColSpec]) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_lehmer_pair(b, sched, &inv_sched_q715())
}

pub fn point_add_lehmer_pair(
    b: &mut B,
    pl_sched: &[ColSpec],
    inv_sched: &[ColSpec],
) -> (Vec<QubitId>, Vec<QubitId>) {
    use super::modp_frogdrop::ctrl_neg_nm;
    use super::pointadd_frogdrop::modadd_cl;
    use crate::circuit::BitId;

    let x = b.alloc_n(256);
    let y = b.alloc_n(256);
    b.declare_qubits(0, &x);
    b.declare_qubits(1, &y);
    let ox: Vec<BitId> = b.declare_bits(2, 256);
    let oy: Vec<BitId> = b.declare_bits(3, 256);

    let cl_op = |b: &mut B, z: &[QubitId], c: &[BitId], sub: bool, dirty: &[QubitId]| {
        let t = b.alloc_n(128);
        let f = b.alloc_n(3);
        modadd_cl(b, z, c, sub, &t, f[0], f[1], f[2], dirty);
        b.free_n(&f);
        b.free_n(&t);
    };

    // 1. dx = x - ox, dy = y - oy
    cl_op(b, &x, &ox, true, &y);
    cl_op(b, &y, &oy, true, &x);

    let refl_x = b.alloc();
    let sign_lane = b.alloc();
    let m_bit = b.alloc();

    // 2. Reflect dx -> xr in (0, p/2]
    b.cx(x[255], refl_x);
    ctrl_neg_nm(b, &x, Some(refl_x), &y);

    // 3. T1 = F_pl(xr, dy) -> (inv_xr, (-1)^{m_bit + refl_x} * lambda, s_y, m_bit)
    let t0 = b.tof;
    {
        let p_pad = b.alloc_n(3);
        let mut p_reg = y.clone();
        p_reg.extend_from_slice(&p_pad);
        f_self_dual_pl(b, &x, &p_reg, sign_lane, m_bit, pl_sched);
        b.free_n(&p_pad);
    }
    let t1 = b.tof;

    // 4. Fix lambda sign -> y[0..256] = +lambda
    ctrl_neg_nm(b, &y, Some(m_bit), &x);
    ctrl_neg_nm(b, &y, Some(refl_x), &x);

    // 5. T2 = F^{-1}(inv_xr) -> restores xr, uncomputes sign_lane and m_bit! (p_pad freed -> +3 Q!)
    f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_sched, &y, true);
    let t2 = b.tof;

    // Unreflect xr -> dx
    ctrl_neg_nm(b, &x, Some(refl_x), &y);
    b.cx(x[255], refl_x);

    // 6. x <- dx' = lambda^2 - dx - 3*ox
    sq_modp_fast(b, &x, &y);
    for _ in 0..3 {
        cl_op(b, &x, &ox, true, &y);
    }

    // 7. Reflect dx' -> xr' in (0, p/2]
    b.cx(x[255], refl_x);
    ctrl_neg_nm(b, &x, Some(refl_x), &y);

    // 8. T3 = F(xr') -> (inv_xr', s_y', m_bit') (p_pad freed -> +3 Q!)
    let t2b = b.tof;
    f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_sched, &y, false);
    let t3 = b.tof;

    // 9. Pre-sign lambda -> (-1)^{m_bit' + refl_x'} * lambda
    ctrl_neg_nm(b, &y, Some(m_bit), &x);
    ctrl_neg_nm(b, &y, Some(refl_x), &x);

    // 10. T4 = T1^{-1}(inv_xr', ...) -> (xr', lambda * dx', |0>, |0>)!
    {
        let p_pad = b.alloc_n(3);
        let mut p_reg = y.clone();
        p_reg.extend_from_slice(&p_pad);
        f_self_dual_pl_inv(b, &x, &p_reg, sign_lane, m_bit, pl_sched);
        b.free_n(&p_pad);
    }
    let t4 = b.tof;

    if std::env::var("LEHMER_PROF").is_ok() {
        eprintln!(
            "=== BREAKDOWN: T1={} | T2={} | T3={} | T4={} | peak={} ===",
            t1 - t0, t2 - t1, t3 - t2b, t4 - t3, b.peak
        );
    }

    // Unreflect xr' -> dx'
    ctrl_neg_nm(b, &x, Some(refl_x), &y);
    b.cx(x[255], refl_x);

    b.free(m_bit);
    b.free(sign_lane);
    b.free(refl_x);

    // 11. y3 = -(lambda * dx') - oy, x3 = dx' + ox
    ctrl_neg_nm(b, &y, None, &x);
    cl_op(b, &x, &ox, false, &y);
    cl_op(b, &y, &oy, true, &x);

    b.x_barrier(QubitId(super::NONCE as u64));
    b.x_barrier(QubitId(super::NONCE as u64));
    (x, y)
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::frogdrop_sched::{p, N};
    use super::super::lehmer_inv::tapered_schedule_24;
    use super::super::tests_frogdrop::{run, Rng};

    fn put_n(w: &mut [u64], qs: &[QubitId], shot: usize, v: &N) {
        for (i, &q) in qs.iter().enumerate() {
            if v.bit(i) { w[q.0 as usize] |= 1 << shot } else { w[q.0 as usize] &= !(1 << shot) }
        }
    }
    fn get_n(w: &mut [u64], qs: &[QubitId], shot: usize) -> N {
        let mut v = N::ZERO;
        for (i, &q) in qs.iter().enumerate() {
            if (w[q.0 as usize] >> shot) & 1 == 1 { v |= N::from(1u64) << i; }
        }
        v
    }

    fn euclid_walk(xr: N, pp: N) -> (Vec<N>, Vec<N>) {
        let (mut r, mut t) = (vec![pp, xr], vec![N::ZERO, N::from(1u64)]);
        while !r[r.len() - 1].is_zero() {
            let n = r.len();
            let q = r[n - 2] / r[n - 1];
            let rn = r[n - 2] - q * r[n - 1];
            let tn = t[n - 2] + q * t[n - 1];
            r.push(rn);
            t.push(tn);
        }
        (r, t)
    }

    /// Encode signed-mag (d, L_abs, L_neg) into 259-Q `p_reg`!
    fn put_pl(w: &mut [u64], p_reg: &[QubitId], shot: usize, d: &N, l_abs: &N, l_neg: bool) {
        for i in 0..259 { w[p_reg[i].0 as usize] &= !(1 << shot); }
        for i in 0..256 {
            if d.bit(i) { w[p_reg[i].0 as usize] |= 1 << shot; }
        }
        for k in 0..256 {
            if l_abs.bit(k) {
                assert!(257 - k >= d.bit_len(), "overlap d/L in put_pl!");
                w[p_reg[257 - k].0 as usize] |= 1 << shot;
            }
        }
        if l_neg { w[p_reg[258].0 as usize] |= 1 << shot; }
    }

    /// Signed (d_{k-1}, |L_{k-1}|, L_neg) after steps 1..k-1
    fn payload_to(dy: N, r: &[N], t: &[N], j_stop: usize) -> (N, N, bool) {
        let mut d = dy;
        let mut l_abs = N::ZERO;
        let mut l_neg = false;
        for k in 1..j_stop {
            let e = d / r[k];
            d -= e * r[k];
            let term = e * t[k];
            let term_neg = k % 2 == 0;
            if term.is_zero() { continue; }
            if l_abs.is_zero() {
                l_abs = term;
                l_neg = term_neg;
            } else if l_neg == term_neg {
                l_abs += term;
            } else if l_abs >= term {
                l_abs -= term;
                if l_abs.is_zero() { l_neg = false; }
            } else {
                l_abs = term - l_abs;
                l_neg = term_neg;
            }
        }
        (d, l_abs, l_neg)
    }

    /// 64-shot exact quantum gate test of `h_col_pl` across 4 representative columns (col 0, col 8, col 14, col 16)!
    #[test]
    fn lehmer_h_col_pl_gate_test() {
        let pp = p();
        let mut rng = Rng::new(202699);

        let configs = [
            ("COL-0  (t=0->8, B=8)",    ColSpec { tprev: 0,   ti: 8,   b_step: 8, w: 26, q0_bits: 18, m_lim: 11, emax: 16, tail: 26 }),
            ("COL-8  (t=56->64, B=8)",  ColSpec { tprev: 56,  ti: 64,  b_step: 8, w: 26, q0_bits: 18, m_lim: 11, emax: 16, tail: 26 }),
            ("COL-14 (t=112->116, B=4)",ColSpec { tprev: 112, ti: 116, b_step: 4, w: 20, q0_bits: 16, m_lim: 6,  emax: 16, tail: 26 }),
            ("COL-16 (t=126->128, B=2)",ColSpec { tprev: 126, ti: 128, b_step: 2, w: 16, q0_bits: 15, m_lim: 3,  emax: 16, tail: 26 }),
        ];

        for (label, cs) in configs {
            let tprev_lim = if cs.tprev == 0 { N::from(1u64) } else { N::from(1u64) << cs.tprev };
            let ti_lim = N::from(1u64) << cs.ti;

            struct Case {
                rj: N, tm1: N, tj: N, dj: N, lj_abs: N, lj_neg: bool, sl_in: u64,
                rjp: N, tjp1: N, tjp: N, djp: N, ljp_abs: N, ljp_neg: bool, sl_out: u64,
            }
            let mut cases = Vec::new();
            while cases.len() < 64 {
                let mut xr = rng.below(256);
                if xr.is_zero() || xr >= pp { continue; }
                if xr > (pp >> 1) { xr = pp - xr; }
                let mut dy = rng.below(256);
                if dy >= pp { dy -= pp; }
                let (r, t) = euclid_walk(xr, pp);
                let nn = r.len() - 1;
                let mut j = 1usize;
                while j + 1 < nn && t[j + 1] < tprev_lim { j += 1; }
                let mut jp = j;
                while jp + 1 < nn && t[jp + 1] < ti_lim { jp += 1; }
                // Skip rare huge q0 > 2^{q0_bits}
                if (r[j - 1] / r[j]).bit_len() > cs.q0_bits { continue; }
                if t[jp].trailing_zeros() > cs.emax || t[j].trailing_zeros() > cs.emax { continue; }
                let (dj, lj_abs, lj_neg) = payload_to(dy, &r, &t, j);
                let (djp, ljp_abs, ljp_neg) = payload_to(dy, &r, &t, jp);
                cases.push(Case {
                    rj: r[j], tm1: t[j - 1], tj: t[j], dj, lj_abs, lj_neg, sl_in: ((j - 1) & 1) as u64,
                    rjp: r[jp], tjp1: t[jp - 1], tjp: t[jp], djp, ljp_abs, ljp_neg, sl_out: ((jp - 1) & 1) as u64,
                });
            }

            let mut b = B::new();
            let ring = b.alloc_n(256);
            let q_reg = b.alloc_n(cs.ti);
            let p_reg = b.alloc_n(259);
            let sign_lane = b.alloc();

            let tof0 = b.tof;
            h_col_pl(&mut b, &ring, &q_reg, &p_reg, &cs, sign_lane);
            b.flush_dependency();
            eprintln!(
                "=== {} === peak_Q={} | live_end={} | TOTAL={} T | ops={}",
                label, b.peak, b.live, b.tof - tof0, b.ops.len()
            );

            let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w_sim, &ring[0..256 - cs.tprev], s, &c.rj);
                    for k in 0..cs.tprev {
                        if c.tm1.bit(k) { w_sim[ring[255 - k].0 as usize] |= 1 << s; }
                    }
                    put_n(w_sim, &q_reg[0..cs.tprev.max(1)], s, &c.tj);
                    put_pl(w_sim, &p_reg, s, &c.dj, &c.lj_abs, c.lj_neg);
                    if c.sl_in == 1 { w_sim[sign_lane.0 as usize] |= 1 << s; }
                }
            });

            assert_eq!(sim.phase, 0, "{label}: PHASE ERROR {:016x}", sim.phase);
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &ring[0..256 - cs.ti], s);
                let mut gtm1 = N::ZERO;
                for k in 0..cs.ti {
                    if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; }
                }
                let gtjp = get_n(&mut sim.q, &q_reg, s);
                let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;

                // Expected p_reg bit-for-bit!
                let mut exp_p = vec![0u64; 259];
                for i in 0..256 { if c.djp.bit(i) { exp_p[i] = 1; } }
                for k in 0..256 { if c.ljp_abs.bit(k) { exp_p[257 - k] = 1; } }
                if c.ljp_neg { exp_p[258] = 1; }
                let mut got_p = vec![0u64; 259];
                for i in 0..259 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }

                assert_eq!(gr, c.rjp, "{label} shot {s}: r_jp mismatch");
                assert_eq!(gtm1, c.tjp1, "{label} shot {s}: t_{{jp-1}} mismatch");
                assert_eq!(gtjp, c.tjp, "{label} shot {s}: t_jp mismatch");
                assert_eq!(gsl, c.sl_out, "{label} shot {s}: sign_lane mismatch");
                assert_eq!(got_p, exp_p, "{label} shot {s}: p_reg (d, L) mismatch!");
            }
            eprintln!("  >>> ALL 64 SHOTS OF {} PASSED 100.000% (ZERO PHASE, ZERO GARBAGE)!", label);
        }
    }

    /// 64-shot exact quantum gate test of the ENTIRE 256-bit `f_self_dual_pl_known_sy`!
    /// Verifies BOTH `x * y === (-1)^{s_y} mod p` AND `p_out === (-1)^{m_bit} * dy / x mod p`!
    #[test]
    fn lehmer_full_f_pl_gate_test() {
        let pp = p();
        let mut rng = Rng::new(20261214);
        let sched = tapered_schedule_24();

        struct FullCase { x: N, dy: N, y: N, sy_neg: u64, lam: N }
        let mut cases = Vec::new();
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let mut dy = rng.below(256);
            if dy >= pp { dy -= pp; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let y = t[nn - 1];
            let sy_neg = ((nn - 2) & 1) as u64;
            // lam = dy / xr mod p = (-1)^{sy_neg} * dy * y mod p
            let mut lam = dy.mul_mod(y, pp);
            if sy_neg == 1 && !lam.is_zero() { lam = pp - lam; }
            assert_eq!(lam.mul_mod(xr, pp), dy);
            cases.push(FullCase { x: xr, dy, y, sy_neg, lam });
        }

        let mut b = B::new();
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(259);
        let s_y_in = b.alloc();
        let m_bit = b.alloc();

        let tof0 = b.tof;
        f_self_dual_pl_known_sy(&mut b, &ring, &p_reg, s_y_in, m_bit, &sched);
        b.flush_dependency();
        eprintln!(
            "=== FULL 256-BIT SECP256K1 SELF-DUAL PAYLOAD INVERTER F_pl ===\n  cols={} | peak_Q={} | live_end={} | TOTAL_F_PL_TOF={} T | ops={}",
            sched.len(), b.peak, b.live, b.tof - tof0, b.ops.len()
        );

        let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
            for (s, c) in cases.iter().enumerate() {
                put_n(w_sim, &ring, s, &c.x);
                put_n(w_sim, &p_reg[0..256], s, &c.dy);
                if c.sy_neg == 1 { w_sim[s_y_in.0 as usize] |= 1 << s; }
            }
        });

        let mut mm_y = 0usize;
        let mut mm_lam = 0usize;
        let mut gap_err = 0usize;
        for (s, c) in cases.iter().enumerate() {
            let gy = get_n(&mut sim.q, &ring, s);
            let glam = get_n(&mut sim.q, &p_reg[0..256], s);
            let p_hi = get_n(&mut sim.q, &p_reg[256..259], s);
            let mb = (sim.q[m_bit.0 as usize] >> s) & 1;
            if gy != c.y { mm_y += 1; }
            let exp_lam = if mb == 1 && !c.lam.is_zero() { pp - c.lam } else { c.lam };
            if glam != exp_lam {
                mm_lam += 1;
                if mm_lam <= 5 {
                    eprintln!("  SHOT {s} LAM MISMATCH: mb={mb} got={glam} exp={exp_lam}");
                }
            }
            if !p_hi.is_zero() { gap_err += 1; }
        }
        eprintln!(
            "=== 64-SHOT EXACT QUANTUM RESULT: mm_y={}/64 | mm_lam={}/64 | phase={:016x} | gap_err={} ===",
            mm_y, mm_lam, sim.phase, gap_err
        );
        assert_eq!(sim.phase, 0, "PHASE ERROR: {:016x}", sim.phase);
        assert_eq!(mm_y, 0, "INVERSE MISMATCHES: {mm_y}/64");
        assert_eq!(mm_lam, 0, "PAYLOAD LAMBDA MISMATCHES: {mm_lam}/64");
        assert_eq!(gap_err, 0, "P_REG HI GARBAGE: {gap_err}");
    }

    /// 64-shot exact quantum gate test of `T1 = f_self_dual_pl` (UNKNOWN `s_y` on entry!)
    /// AND its exact inverse `T4 = f_self_dual_pl_inv`!
    #[test]
    fn lehmer_t1_unknown_sy_gate_test() {
        let pp = p();
        let mut rng = Rng::new(20261215);
        let sched = tapered_schedule_q725();

        struct T1Case { x: N, dy: N, y: N, sy_neg: u64, lam: N }
        let mut cases = Vec::new();
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let mut dy = rng.below(256);
            if dy >= pp { dy -= pp; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let y = t[nn - 1];
            let sy_neg = ((nn - 2) & 1) as u64;
            let mut lam = dy.mul_mod(y, pp);
            if sy_neg == 1 && !lam.is_zero() { lam = pp - lam; }
            cases.push(T1Case { x: xr, dy, y, sy_neg, lam });
        }

        let mut b = B::new();
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(259);
        let sign_lane = b.alloc();
        let m_bit = b.alloc();

        let tof0 = b.tof;
        f_self_dual_pl(&mut b, &ring, &p_reg, sign_lane, m_bit, &sched);
        b.flush_dependency();
        eprintln!(
            "=== FULL T1 (UNKNOWN s_y!) F_pl ===\n  cols={} | peak_Q={} | live_end={} | TOTAL_T1_TOF={} T | ops={}",
            sched.len(), b.peak, b.live, b.tof - tof0, b.ops.len()
        );

        let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
            for (s, c) in cases.iter().enumerate() {
                put_n(w_sim, &ring, s, &c.x);
                put_n(w_sim, &p_reg[0..256], s, &c.dy);
            }
        });

        let mut mm_y = 0usize;
        let mut mm_sy = 0usize;
        let mut mm_lam = 0usize;
        let mut gap_err = 0usize;
        for (s, c) in cases.iter().enumerate() {
            let gy = get_n(&mut sim.q, &ring, s);
            let glam = get_n(&mut sim.q, &p_reg[0..256], s);
            let p_hi = get_n(&mut sim.q, &p_reg[256..259], s);
            let gsy = (sim.q[sign_lane.0 as usize] >> s) & 1;
            let mb = (sim.q[m_bit.0 as usize] >> s) & 1;
            if gy != c.y { mm_y += 1; }
            if gsy != c.sy_neg { mm_sy += 1; }
            let exp_lam = if mb == 1 && !c.lam.is_zero() { pp - c.lam } else { c.lam };
            if glam != exp_lam {
                mm_lam += 1;
                if mm_lam <= 5 { eprintln!("  SHOT {s} T1 LAM MISMATCH: mb={mb} gsy={gsy}/{} got={glam} exp={exp_lam}", c.sy_neg); }
            }
            if !p_hi.is_zero() { gap_err += 1; }
        }
        eprintln!(
            "=== T1 64-SHOT RESULT: mm_y={}/64 | mm_sy={}/64 | mm_lam={}/64 | phase={:016x} | gap_err={} ===",
            mm_y, mm_sy, mm_lam, sim.phase, gap_err
        );
        assert_eq!(sim.phase, 0, "PHASE ERROR: {:016x}", sim.phase);
        assert_eq!(mm_y, 0);
        assert_eq!(mm_sy, 0);
        assert_eq!(mm_lam, 0);
        assert_eq!(gap_err, 0);
    }

    /// 64-shot exact quantum end-to-end test of COMPLETE 256-bit secp256k1 EC Point Addition
    /// `(x1, y1) + (x2, y2) = (x3, y3)` using `point_add_lehmer` on the official `Simulator`!
    #[test]
    fn lehmer_full_ec_point_add_gate_test() {
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
        use sha3::digest::{ExtendableOutput, Update};
        type U = ruint::aliases::U256;
        let to_u = |v: &N| -> U { U::from_limbs(v.as_limbs()[0..4].try_into().unwrap()) };
        let hx = |h: &str| U::from_str_radix(h, 16).unwrap();
        let curve = WeierstrassEllipticCurve {
            modulus: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
            a: U::ZERO, b: U::from(7u64),
            gx: hx("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
            gy: hx("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
            order: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
        };

        let sched = tapered_schedule_q725();
        let mut b = B::new();
        let (xq, yq) = point_add_lehmer(&mut b, &sched);
        b.flush_dependency();
        let nq = b.width() as usize;
        eprintln!(
            "=== FULL SECP256K1 EC POINT ADDITION (point_add_lehmer) ===\n  width={} | peak={} | emitted_tof={} | ops={}",
            nq, b.peak, b.tof, b.ops.len()
        );

        let mut rng = Rng::new(2026);
        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let k1 = to_u(&(rng.below(250) + N::from(1u64)));
            let k2 = to_u(&(rng.below(250) + N::from(1u64)));
            let t = curve.mul(curve.gx, curve.gy, k1);
            let o = curve.mul(curve.gx, curve.gy, k2);
            let e = curve.add(t.0, t.1, o.0, o.1);
            cases.push((t, o, e));
        }

        let a = crate::circuit::analyze_ops(b.ops.iter());
        let regs = a.3;
        let mut h = sha3::Shake256::default();
        h.update(b"lehmer-ec-e2e");
        let mut xof = h.finalize_xof();
        let mut sim = crate::sim::Simulator::new(nq, (b.bits_end().max(a.1) as usize).max(4004), &mut xof);
        for (k, (t, o, _)) in cases.iter().enumerate() {
            sim.set_register(&regs[0], t.0, k);
            sim.set_register(&regs[1], t.1, k);
            sim.set_register(&regs[2], o.0, k);
            sim.set_register(&regs[3], o.1, k);
        }
        sim.apply_iter(b.ops.iter());

        let mut bad = 0usize;
        for (k, (_, _, e)) in cases.iter().enumerate() {
            let gx = sim.get_register(&regs[0], k);
            let gy = sim.get_register(&regs[1], k);
            if gx != e.0 || gy != e.1 {
                bad += 1;
                if bad <= 5 {
                    eprintln!("  shot {k} WRONG (x_ok={}, y_ok={})", gx == e.0, gy == e.1);
                }
            }
        }
        let regq: std::collections::HashSet<u64> = xq.iter().chain(yq.iter()).map(|q| q.0).collect();
        let anc: Vec<usize> = (0..nq).filter(|&q| !regq.contains(&(q as u64)) && sim.qubits[q] != 0).collect();
        eprintln!(
            "=== LEHMER EC POINT ADD 64-SHOT E2E: bad={}/64 | phase={:#x} | anc_garbage={} | avg_T={} | avg_Clifford={} ===",
            bad, sim.phase, anc.len(), sim.stats.toffoli_gates / 64, sim.stats.clifford_gates / 64
        );
        assert_eq!(sim.phase, 0, "phase garbage");
        assert!(anc.is_empty(), "ancilla garbage: {:?}", &anc[..anc.len().min(10)]);
        assert_eq!(bad, 0, "EC point add mismatches: {bad}/64");
    }

    #[test]
    fn lehmer_sq_modp_fast_exact_test() {
        let pm = p();
        for cap in [720usize, 764] {
            set_lehmer_q_cap(cap);
            let mut b = B::new();
            let x = b.alloc_n(256);
            let lam = b.alloc_n(256);
            let t0 = b.tof;
            sq_modp_fast(&mut b, &x, &lam);
            let tof = b.tof - t0;
            let pk = b.peak as usize;
            assert!(pk <= cap, "sq_modp_fast peak {pk} > cap {cap}");
            let mut rng = Rng::new(0x51a7_cafe_beef_1234u64 ^ cap as u64);
            let mut xs = Vec::with_capacity(64);
            let mut ls = Vec::with_capacity(64);
            let edge_x = [
                N::ZERO, N::from(1u64), pm - N::from(1u64), pm - N::from(2u64),
                N::ZERO, N::from(1u64), pm - N::from(1u64),
                N::from(0x1_0000_03D1u64), pm - N::from(0x1_0000_03D1u64), pm - N::from(0x1_0000_03D0u64),
            ];
            let edge_l = [
                N::ZERO, N::from(1u64), pm - N::from(1u64), pm - N::from(1u64),
                pm - N::from(1u64), N::ZERO, N::from(1u64),
                N::from(u64::MAX), (N::from(1u64) << 128) - N::from(1u64), pm - N::from(2u64),
            ];
            for s in 0..64 {
                let (xv, lv) = if s < edge_x.len() {
                    (edge_x[s], edge_l[s])
                } else {
                    (rng.below(256) % pm, rng.below(256) % pm)
                };
                xs.push(xv);
                ls.push(lv);
            }
            b.flush_dependency();
            let mut sim = run(&b.ops, b.width() as usize, &|w| {
                for s in 0..64 {
                    put_n(w, &x, s, &xs[s]);
                    put_n(w, &lam, s, &ls[s]);
                }
            });
            assert_eq!(sim.phase, 0, "sq_modp_fast cap={cap}: nonzero phase {:#x}", sim.phase);
            for q in 512..sim.q.len() {
                assert_eq!(sim.q[q], 0, "sq_modp_fast cap={cap}: ancilla garbage on q={q}: {:#x}", sim.q[q]);
            }
            for s in 0..64 {
                let got_x = get_n(&mut sim.q, &x, s);
                let got_l = get_n(&mut sim.q, &lam, s);
                assert_eq!(got_l, ls[s], "sq_modp_fast shot {s}: lam mutated");
                let l2 = ls[s].mul_mod(ls[s], pm);
                let exp_x = if l2 >= xs[s] { l2 - xs[s] } else { l2 + pm - xs[s] };
                assert_eq!(got_x, exp_x, "sq_modp_fast cap={cap} shot {s}: mismatch");
            }
            eprintln!("lehmer_sq_modp_fast_exact_test cap={cap}: PASS 64/64 (T={tof}, peak={pk}, saved={} vs 905,920)", 905920i64 - tof as i64);
        }
    }

    #[test]
    #[ignore]
    fn lehmer_1486_prof() {
        const M_LIM: [usize; 11] = [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15];
        let mk = |spec: &[(usize, usize, usize)], emax: usize, tail: usize| -> Vec<ColSpec> {
            let mut v = Vec::new();
            let mut cur = 0;
            for &(b_step, w, q0_bits) in spec {
                v.push(ColSpec { tprev: cur, ti: cur + b_step, b_step, w, q0_bits, m_lim: M_LIM[b_step], emax, tail });
                cur += b_step;
            }
            assert_eq!(cur, 128);
            v
        };
        // t12x out/756 and out/764 exact schedules (plus B=6/7 probe)
        let pl756 = mk(&[
            (5,28,23),(5,28,23),(5,28,23),(5,27,23),(5,27,23),(5,27,23),(6,26,23),
            (5,25,23),(5,25,23),(5,25,23),(5,25,23),(5,25,23),(5,25,23),
            (4,24,23),(4,24,23),(4,24,23),(4,24,23),(4,24,23),(4,24,21),
            (3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),
            (2,22,21),(2,22,21),(2,22,21),(2,22,21),(2,22,21),(2,22,21),(2,22,21),
        ], 22, 31);
        let inv756 = mk(&[
            (5,28,23),(7,30,23),(7,30,23),(7,30,23),(7,30,23),(7,27,23),(7,27,23),
            (6,26,23),(6,26,23),(6,26,23),(6,26,23),
            (5,25,24),(5,25,24),(5,25,24),(5,25,22),(5,25,22),(5,25,22),
            (4,24,22),(4,24,22),(4,24,21),(4,24,21),(4,24,21),(4,24,21),(3,23,21),
        ], 22, 31);
        let pl764 = mk(&[
            (5,28,23),(5,28,23),(5,28,23),(5,27,23),(6,28,23),(6,28,23),(6,26,23),(6,26,23),
            (5,25,23),(5,25,23),(5,25,23),(5,25,23),(5,25,23),(5,25,23),
            (4,24,23),(4,24,23),(4,24,23),(4,24,21),(4,24,21),(4,24,21),
            (3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),
            (2,22,21),(2,22,21),(2,22,21),
        ], 22, 31);
        let inv764 = mk(&[
            (5,28,23),(7,30,23),(7,30,23),(7,30,23),(7,30,23),(7,27,23),(7,27,23),(7,27,23),
            (6,26,23),(6,26,23),(6,26,23),
            (5,25,24),(5,25,24),(5,25,24),(5,25,22),(5,25,22),(5,25,22),(5,25,22),(5,25,22),
            (4,24,21),(4,24,21),(4,24,21),(4,24,21),
        ], 22, 31);

        for (cap, pl_s, inv_s) in [(756usize, &pl756, &inv756), (764usize, &pl764, &inv764)] {
            set_lehmer_q_cap(cap);
            let (mut pl_tot, mut pl_pk) = (0u64, 0usize);
            eprintln!("=== PROFILE Q={cap} PL ({} cols) ===", pl_s.len());
            for cs in pl_s {
                let mut b = B::new();
                b.allow_rec_free = true;
                let ring = b.alloc_n(256); let p_reg = b.alloc_n(259);
                let _r = b.alloc(); let sl = b.alloc(); let _m = b.alloc();
                let q_reg = b.alloc_n(cs.ti);
                let t0 = b.tof;
                h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, sl, None, TieMode::ExactFromParity);
                let c_fwd = b.tof - t0;
                pl_pk = pl_pk.max(b.peak as usize);
                // inverse half (2x total across T1+T4: 2*fwd + 2*inv)
                let mut b2 = B::new();
                b2.allow_rec_free = true;
                let ring2 = b2.alloc_n(256); let p_reg2 = b2.alloc_n(259);
                let _r2 = b2.alloc(); let sl2 = b2.alloc(); let m2 = b2.alloc();
                let q_reg2 = b2.alloc_n(cs.ti);
                let tm = if cs.ti <= 20 { TieMode::Zero } else { TieMode::Zero };
                let _ = tm;
                let t1 = b2.tof;
                h_col_pl_mode(&mut b2, &ring2, &q_reg2, &p_reg2, cs, m2, Some(sl2), TieMode::Zero);
                let c_inv = b2.tof - t1;
                pl_pk = pl_pk.max(b2.peak as usize);
                pl_tot += 2 * (c_fwd + c_inv);
            }
            let (mut inv_tot, mut inv_pk) = (0u64, 0usize);
            eprintln!("=== PROFILE Q={cap} INV ({} cols) ===", inv_s.len());
            for cs in inv_s {
                let mut b = B::new();
                b.allow_rec_free = true;
                let ring = b.alloc_n(256); let dirty = b.alloc_n(256);
                let _r = b.alloc(); let sl = b.alloc(); let _m = b.alloc();
                let q_reg = b.alloc_n(cs.ti);
                let t0 = b.tof;
                h_col_256(&mut b, &ring, &q_reg, cs, sl, &dirty);
                let c = b.tof - t0;
                inv_pk = inv_pk.max(b.peak as usize);
                inv_tot += 4 * c;
            }
            eprintln!(">>> Q={cap}: PL_4x={pl_tot} (pk={pl_pk}) | INV_4x={inv_tot} (pk={inv_pk}) | SUM={} (+SW+Shell~2.0M)", pl_tot + inv_tot);
        }
    }

    #[test]
    fn lehmer_bug9_parity_probe_regression_test() {
        use super::super::lehmer_presets::pl_sched_q764;
        let prev_cap = lehmer_q_cap();
        let pp = p();

        // 1. Exhaustive 64-shot test of compact step_cnt low_euclid_parity_probe at w=27 (cap=720) & w=30 (cap=750),
        //    including b=0 and worst-case Fibonacci pairs (FIB[38],FIB[37]) and (FIB[44],FIB[43])!
        for &(w_test, cap_t, fa, fb) in &[
            (27usize, 720usize, 102334155u64, 63245986u64),
            (30usize, 750usize, 701408733u64, 433494437u64),
        ] {
            set_lehmer_q_cap(cap_t);
            let mut rng = Rng::new(9090 + w_test as u64);
            let mut pairs: Vec<(u64, u64, u64)> = Vec::with_capacity(64);
            pairs.push((1, 0, 0));
            let mut uu = fa; let mut vv = fb; let mut st = 0u64;
            while vv != 0 { let r = uu % vv; uu = vv; vv = r; st += 1; }
            pairs.push((fa, fb, st & 1));
            let lim = 1u64 << w_test;
            while pairs.len() < 64 {
                let mut x = rng.below(256);
                if x.is_zero() || x >= pp { continue; }
                if x > (pp >> 1) { x = pp - x; }
                let (_r, t) = euclid_walk(x, pp);
                let mut k = 1usize;
                while k + 1 < t.len() && t[k + 1] < N::from(lim) { k += 1; }
                let a_v = t[k].as_limbs()[0];
                let b_v = t[k - 1].as_limbs()[0];
                if a_v == 0 || a_v >= lim || b_v >= a_v { continue; }
                let mut u0 = a_v; let mut v0 = b_v; let mut s0 = 0u64;
                while v0 != 0 { let r = u0 % v0; u0 = v0; v0 = r; s0 += 1; }
                pairs.push((a_v, b_v, s0 & 1));
            }
            let mut bp = B::new();
            let a_q = bp.alloc_n(w_test);
            let b_q = bp.alloc_n(w_test);
            let kp_q = bp.alloc();
            let c0_q = bp.alloc();
            let h_q = bp.alloc();
            let dummy_live = bp.alloc_n(518 - w_test); // mirrors ring(256)+p_reg(259)+flags(3)+q_reg(w_test) = 518 + w_test
            let dirty_q = &dummy_live[..259];
            low_euclid_parity_probe(&mut bp, &a_q, &b_q, kp_q, c0_q, h_q, &[], dirty_q);
            bp.flush_dependency();
            assert!(bp.peak as usize <= cap_t, "low_euclid_parity_probe(w={w_test}) peak {} > {cap_t}", bp.peak);
            let sim_lp = run(&bp.ops, bp.peak as usize, &|w_sim| {
                for (s, &(av, bv, _)) in pairs.iter().enumerate() {
                    put_n(w_sim, &a_q, s, &N::from(av));
                    put_n(w_sim, &b_q, s, &N::from(bv));
                }
            });
            assert_eq!(sim_lp.phase, 0, "low_euclid_parity_probe(w={w_test}) phase={:#018x}", sim_lp.phase);
            for (s, &(av, bv, exp_p)) in pairs.iter().enumerate() {
                let got_p = (sim_lp.q[kp_q.0 as usize] >> s) & 1;
                assert_eq!(got_p, exp_p, "low_euclid_parity_probe(w={w_test}) shot {s} (a={av}, b={bv}): got {got_p} exp {exp_p}");
            }
        }

        // 2. Lane B Bug #9 shot 1443 exact-tie regression on f_self_dual_pl (q764, k_cut=27)!
        set_lehmer_q_cap(764);
        let h_u = |s: &str| N::from_str_radix(s, 16).unwrap();
        let sub_mod = |a: N, b: N| if a >= b { a - b } else { pp - (b - a) };
        let tx = h_u("766927f2601d572f38e505446a6baa4e21fc730a33ae06d6c824e078f208aab6");
        let ty = h_u("a6e517b481a0e5c568fe7e6860e6f30e4db8d36b205b04c0553df0fe997bea4d");
        let ox = h_u("9ed6b234626d71add394dc8d84a7e5736b53cd81c55dec297fed050d3bd05cfe");
        let oy = h_u("1aa5d342c5b08981dc0274d86479232e43667f9915d470bb31469c6c5c98378a");
        let dx = sub_mod(tx, ox);
        let dy = sub_mod(ty, oy);
        let xr1 = if dx > (pp >> 1) { pp - dx } else { dx };
        let (r1, t1) = euclid_walk(xr1, pp);
        let y1 = t1[r1.len() - 2];
        let lam_raw = dy.mul_mod(y1, pp);

        let mut bt = B::new();
        let ring = bt.alloc_n(256);
        let p_reg = bt.alloc_n(259);
        let _refl = bt.alloc();
        let sl = bt.alloc();
        let mb = bt.alloc();
        f_self_dual_pl(&mut bt, &ring, &p_reg, sl, mb, &pl_sched_q764());
        bt.flush_dependency();
        assert!(bt.peak <= 764, "Bug #9 T1 peak {} > 764", bt.peak);
        let mut sim_t = run(&bt.ops, bt.peak as usize, &|w_sim| {
            for s in 0..64 {
                put_n(w_sim, &ring, s, &xr1);
                put_n(w_sim, &p_reg[..256], s, &dy);
            }
        });
        assert_eq!(sim_t.phase, 0, "Bug #9 shot 1443 T1 phase={:#018x}", sim_t.phase);
        assert_eq!(get_n(&mut sim_t.q, &ring, 0), y1, "Bug #9 shot 1443 T1 y1 mismatch");
        assert_eq!(get_n(&mut sim_t.q, &p_reg[..256], 0), lam_raw, "Bug #9 shot 1443 T1 lam_raw mismatch");

        set_lehmer_q_cap(prev_cap);
    }
}
