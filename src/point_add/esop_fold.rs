//! `ESOP_FOLD` (Clean-MBU Exact Multi-Term ESOP / Prefix-Tree / Symplectic Degree-2 Resynthesis,
//! `turbo_v6`): exact, zero-extra-qubit, zero-extra-classical-bit, 1x-RAM chunk-streamed post-pass.
//!
//! Detects maximal contiguous clean-MBU ESOP blocks `[start..end)` inside a single uniform condition
//! frame (`depth >= 0`, unconditioned `c_condition == NO_BIT`) targeting a single read-free wire
//! `t_main`, where every scratch wire `tmp` allocated inside the block starts at `|0>` and is
//! explicitly MBU-uncomputed (`Hmr(tmp -> m); CZ(a, b | m)` with verified matching origin `(a, b)`
//! and unchanged operand polarity) before `end`, and every classical bit `m` written by `Hmr` inside
//! the block is verified dead at `end` via a full backward liveness pass.
//!
//! For each clean-MBU block, extracts the exact Boolean function `t_main ^= F(x)` as a list of
//! cubes relative to block-entry polarities, simplifies cubes to fixpoint (duplicate cancellation,
//! contradiction drop, `S*x ^ S*!x = S`, `S*x ^ S = S*!x`), and synthesizes a provably 0-T-uncompute
//! circuit using ONLY the block's own clean scratch wires (`+0 Q`, `+0` classical bits):
//!   1. **Top-Down Prefix-Tree:** internal nodes `tmp = prefix * lit` (`1 T` compute, `0 T` MBU
//!      `Hmr + CZ` uncompute).
//!   2. **Symplectic Degree-2 MBU Leaf:** exact GF(2) symplectic Gaussian elimination decomposes any
//!      quadratic polynomial `c0 ^ L(x) ^ sum A_{ij} x_i x_j` into the provably minimum
//!      `r = rank(A) / 2` products `L_{2k-1}(x) * L_{2k}(x)` computed in-place with zero wire
//!      collisions (`r` CCXs compute, `0 T` MBU uncompute via linear undo + `Hmr` + `r` `CZ|m`!).
//!      Covers `MUX3` (`4 T -> 2 T`), `MAJ3` (`3 T -> 1 T`), quadratic factoring, and degree-3+
//!      constant-comparator / prefix-OR cascades (e.g. `30 T -> 12 T`).
//!   3. **Exact polarity restoration:** emits net trailing `X(q)` flips matching block-end parities.

use super::lane_a_post::{ChunkOut, Chunks, Drain, Pool};
use crate::circuit::{BitId, Op, OperationType as K, QubitId, NO_BIT, NO_QUBIT};
use std::collections::{BTreeMap, VecDeque};
use std::time::Instant;

const LA: usize = 2048;
const MAX_CUBES: usize = 256;
const MAX_VARS: usize = 64;
const MAX_IDLE_BORROW: usize = 16;

#[inline]
fn mk_x(t: usize) -> Op {
    let mut o = Op::empty();
    o.kind = K::X;
    o.q_target = QubitId(t as u64);
    o
}

#[inline]
fn mk_cx(c1: usize, t: usize) -> Op {
    let mut o = Op::empty();
    o.kind = K::CX;
    o.q_control1 = QubitId(c1 as u64);
    o.q_target = QubitId(t as u64);
    o
}

#[inline]
fn mk_ccx(c1: usize, c2: usize, t: usize) -> Op {
    let mut o = Op::empty();
    o.kind = K::CCX;
    o.q_control1 = QubitId(c1 as u64);
    o.q_control2 = QubitId(c2 as u64);
    o.q_target = QubitId(t as u64);
    o
}

#[inline]
fn mk_hmr(t: usize, m: BitId) -> Op {
    let mut o = Op::empty();
    o.kind = K::Hmr;
    o.q_target = QubitId(t as u64);
    o.c_target = m;
    o
}

#[inline]
fn mk_cz_cond(c1: usize, t: usize, m: BitId) -> Op {
    let mut o = Op::empty();
    o.kind = K::CZ;
    o.q_control1 = QubitId(c1 as u64);
    o.q_target = QubitId(t as u64);
    o.c_condition = m;
    o
}

#[cfg(test)]
#[inline]
fn mk_swap(a: usize, b: usize) -> Op {
    let mut o = Op::empty();
    o.kind = K::Swap;
    o.q_control1 = QubitId(a as u64);
    o.q_target = QubitId(b as u64);
    o
}

/// Simplify a list of cubes (each a Vec<(var, neg)>):
///   1. Sort/dedup literals, drop contradictions `x & !x`, cancel duplicate cubes mod 2.
///   2. Cube absorption to fixpoint: `S*x ^ S*!x = S`, `S*x ^ S = S*!x`.
fn simplify_cubes(cubes: &[Vec<(usize, bool)>]) -> Vec<Vec<(usize, bool)>> {
    let mut map: BTreeMap<Vec<(usize, bool)>, usize> = BTreeMap::new();
    for c in cubes {
        let mut sc = c.clone();
        sc.sort_unstable();
        sc.dedup();
        let mut contra = false;
        for w in sc.windows(2) {
            if w[0].0 == w[1].0 && w[0].1 != w[1].1 {
                contra = true;
                break;
            }
        }
        if contra {
            continue;
        }
        *map.entry(sc).or_insert(0) += 1;
    }
    let mut active: Vec<Vec<(usize, bool)>> = map
        .into_iter()
        .filter(|&(_, cnt)| cnt % 2 == 1)
        .map(|(c, _)| c)
        .collect();
    if active.len() <= 1 {
        return active;
    }

    loop {
        let mut changed = false;
        'outer: for i in 0..active.len() {
            for j in (i + 1)..active.len() {
                let (a, b) = (&active[i], &active[j]);
                if a.len() == b.len() {
                    let mut diff = None;
                    let mut ok = true;
                    for k in 0..a.len() {
                        if a[k].0 != b[k].0 {
                            ok = false;
                            break;
                        }
                        if a[k].1 != b[k].1 {
                            if diff.is_some() {
                                ok = false;
                                break;
                            }
                            diff = Some(k);
                        }
                    }
                    if ok {
                        if let Some(dk) = diff {
                            let mut merged = a.clone();
                            merged.remove(dk);
                            active.remove(j);
                            active[i] = merged;
                            changed = true;
                            break 'outer;
                        }
                    }
                }
                if a.len().abs_diff(b.len()) == 1 {
                    let (sh, lg) = if a.len() < b.len() { (a, b) } else { (b, a) };
                    let mut extra = None;
                    let mut si = 0;
                    let mut ok = true;
                    for &lit in lg {
                        if si < sh.len() && sh[si] == lit {
                            si += 1;
                        } else if extra.is_none() {
                            extra = Some(lit);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok && si == sh.len() {
                        if let Some((eq, epol)) = extra {
                            let mut merged = sh.clone();
                            merged.push((eq, !epol));
                            merged.sort_unstable();
                            active.remove(j);
                            active[i] = merged;
                            changed = true;
                            break 'outer;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
        let mut map2: BTreeMap<Vec<(usize, bool)>, usize> = BTreeMap::new();
        for c in active {
            *map2.entry(c).or_insert(0) += 1;
        }
        active = map2
            .into_iter()
            .filter(|&(_, cnt)| cnt % 2 == 1)
            .map(|(c, _)| c)
            .collect();
        if active.len() <= 1 {
            break;
        }
    }
    active.sort_unstable();
    active
}

/// Bottom-up 0-T-uncompute Boolean DAG node (`DAG_FOLD`, `turbo_v7`).
/// Every node materializes its value onto the LAST wire of its allocated clean-wire slice
/// (`wires[wires.len() - 1]`) and uncomputes ALL wires in exact reverse topological order back to
/// `|0>` with `+1` exact phase for `0.0 T` via `Hmr + CZ`!
#[derive(Clone, Debug)]
enum DagNode {
    Linear {
        c0: bool,
        vars: Vec<usize>,
    },
    Cube {
        lits: Vec<(usize, bool)>,
    },
    Deg2 {
        c0: bool,
        lin: Vec<usize>,
        pairs: Vec<(usize, usize, Vec<usize>, Vec<usize>)>,
    },
    /// `dst = base_lin ^ (s ^ sneg) * child` (`1 T` + child cost, `1 + child.wires` total).
    LinearMux {
        s: (usize, bool),
        base_c0: bool,
        base_vars: Vec<usize>,
        child: Box<DagNode>,
    },
    /// `dst = child0 ^ s * (lin_c0 ^ XOR(lin_vars))` (`child0.cost + (0|1) T`, `1 + child0.wires`).
    ChildPlusLin {
        s: usize,
        lin_c0: bool,
        lin_vars: Vec<usize>,
        child0: Box<DagNode>,
    },
    /// 2-child Shannon MUX: `dst = child0 ^ s * (child1 ^ child0)` (`1 + c0 + c1 T`, `w0 + w1 + 1`).
    ShannonMux {
        s: usize,
        child0: Box<DagNode>,
        child1: Box<DagNode>,
    },
}

impl DagNode {
    fn wires_needed(&self) -> usize {
        match self {
            DagNode::Linear { .. } | DagNode::Deg2 { .. } => 1,
            DagNode::Cube { lits } => lits.len() - 1,
            DagNode::LinearMux { child, .. } => child.wires_needed() + 1,
            DagNode::ChildPlusLin { child0, .. } => child0.wires_needed() + 1,
            DagNode::ShannonMux { child0, child1, .. } => {
                child0.wires_needed() + child1.wires_needed() + 1
            }
        }
    }
}

#[derive(Clone, Debug)]
enum Plan {
    Empty,
    Linear {
        c0: bool,
        vars: Vec<usize>,
    },
    SingleCube {
        lits: Vec<(usize, bool)>,
    },
    /// Exact GF(2) symplectic decomposition of a degree <= 2 polynomial:
    /// `c0 ^ XOR(lin) ^ XOR_k (x_{u_k} ^ XOR(nv_k)) * (x_{v_k} ^ XOR(nu_k))`.
    Deg2Symplectic {
        c0: bool,
        lin: Vec<usize>,
        pairs: Vec<(usize, usize, Vec<usize>, Vec<usize>)>,
    },
    /// Bottom-up 0-T-uncompute Shannon-MUX / Symplectic DAG leaf (`DAG_FOLD`, `turbo_v7`).
    DagMbuLeaf(DagNode),
    PrefixBranch {
        lit: (usize, bool),
        with_l: Box<Plan>,
        rest: Box<Plan>,
    },
    Split(Box<Plan>, Box<Plan>),
}

/// Exact GF(2) symplectic Gaussian elimination for any degree <= 2 polynomial.
/// Returns `(c0, lin_vars, pairs)` where each pair `(u, v, nv_list, nu_list)` uses original qubit
/// indices and satisfies `u != v`, `u, v not in nv_list`, `u, v not in nu_list`.
fn build_symplectic_deg2(
    cubes: &[Vec<(usize, bool)>],
) -> (bool, Vec<usize>, Vec<(usize, usize, Vec<usize>, Vec<usize>)>) {
    let mut vars: Vec<usize> = Vec::new();
    for c in cubes {
        for &(q, _) in c {
            vars.push(q);
        }
    }
    vars.sort_unstable();
    vars.dedup();
    let nv = vars.len();
    let mut adj: Vec<Vec<bool>> = vec![vec![false; nv]; nv];
    let mut lin: Vec<bool> = vec![false; nv];
    let mut c0 = false;

    let idx = |q: usize| vars.binary_search(&q).unwrap();

    for c in cubes {
        match c.len() {
            0 => {
                c0 = !c0;
            }
            1 => {
                let (q, neg) = c[0];
                let qi = idx(q);
                lin[qi] = !lin[qi];
                if neg {
                    c0 = !c0;
                }
            }
            2 => {
                let (q1, n1) = c[0];
                let (q2, n2) = c[1];
                let i1 = idx(q1);
                let i2 = idx(q2);
                if n1 && n2 {
                    c0 = !c0;
                }
                if n2 {
                    lin[i1] = !lin[i1];
                }
                if n1 {
                    lin[i2] = !lin[i2];
                }
                adj[i1][i2] = !adj[i1][i2];
                adj[i2][i1] = !adj[i2][i1];
            }
            _ => unreachable!("build_symplectic_deg2 called on deg > 2"),
        }
    }

    let mut pairs = Vec::new();
    loop {
        let mut pivot = None;
        'find: for u in 0..nv {
            for v in (u + 1)..nv {
                if adj[u][v] {
                    pivot = Some((u, v));
                    break 'find;
                }
            }
        }
        let Some((u, v)) = pivot else { break };
        let mut nu = Vec::new();
        let mut nv_list = Vec::new();
        for w in 0..nv {
            if w != v && adj[u][w] {
                nu.push(w);
            }
            if w != u && adj[v][w] {
                nv_list.push(w);
            }
        }
        for w in 0..nv {
            adj[u][w] = false;
            adj[w][u] = false;
            adj[v][w] = false;
            adj[w][v] = false;
        }
        for &w in &nv_list {
            for &z in &nu {
                if w == z {
                    lin[w] = !lin[w];
                } else {
                    adj[w][z] = !adj[w][z];
                    adj[z][w] = !adj[z][w];
                }
            }
        }
        let nv_q: Vec<usize> = nv_list.iter().map(|&w| vars[w]).collect();
        let nu_q: Vec<usize> = nu.iter().map(|&z| vars[z]).collect();
        pairs.push((vars[u], vars[v], nv_q, nu_q));
    }

    let lin_q: Vec<usize> = (0..nv).filter(|&i| lin[i]).map(|i| vars[i]).collect();
    (c0, lin_q, pairs)
}

fn extract_linear(cubes: &[Vec<(usize, bool)>]) -> (bool, Vec<usize>) {
    let mut c0 = false;
    let mut vmap: BTreeMap<usize, bool> = BTreeMap::new();
    for c in cubes {
        if c.is_empty() {
            c0 = !c0;
        } else {
            debug_assert_eq!(c.len(), 1);
            let (q, neg) = c[0];
            if neg {
                c0 = !c0;
            }
            let e = vmap.entry(q).or_insert(false);
            *e = !*e;
        }
    }
    let mut vars: Vec<usize> = vmap
        .into_iter()
        .filter(|&(_, b)| b)
        .map(|(q, _)| q)
        .collect();
    vars.sort_unstable();
    (c0, vars)
}

/// Construct an exact 0-T-uncompute bottom-up DAG (`DagNode`) materializing `F = XOR(active)` onto
/// one clean output wire using at most `k_avail` clean wires total (including the output wire).
/// Returns `Some((ccx_cost, wires_used, dag))`.
fn plan_dag_materialize(
    active: &[Vec<(usize, bool)>],
    k_avail: usize,
    drec: usize,
    budget: &mut usize,
) -> Option<(usize, usize, DagNode)> {
    if k_avail == 0 {
        return None;
    }
    if active.is_empty() {
        return Some((
            0,
            1,
            DagNode::Linear {
                c0: false,
                vars: Vec::new(),
            },
        ));
    }
    let max_d = active.iter().map(|c| c.len()).max().unwrap_or(0);
    if max_d <= 1 {
        let (c0, vars) = extract_linear(active);
        return Some((0, 1, DagNode::Linear { c0, vars }));
    }
    if max_d == 2 {
        let (c0, lin, pairs) = build_symplectic_deg2(active);
        if pairs.is_empty() {
            return Some((0, 1, DagNode::Linear { c0, vars: lin }));
        }
        let r = pairs.len();
        return Some((r, 1, DagNode::Deg2 { c0, lin, pairs }));
    }
    if active.len() == 1 {
        let d = active[0].len();
        if d - 1 <= k_avail {
            return Some((
                d - 1,
                d - 1,
                DagNode::Cube {
                    lits: active[0].clone(),
                },
            ));
        }
        return None;
    }
    if drec >= 10 || *budget == 0 {
        return None;
    }
    *budget -= 1;

    let mut v_pos: BTreeMap<usize, usize> = BTreeMap::new();
    let mut v_neg: BTreeMap<usize, usize> = BTreeMap::new();
    for c in active {
        for &(v, pol) in c {
            if pol {
                *v_neg.entry(v).or_insert(0) += 1;
            } else {
                *v_pos.entry(v).or_insert(0) += 1;
            }
        }
    }
    let mut all_vars: Vec<usize> = v_pos.keys().chain(v_neg.keys()).copied().collect();
    all_vars.sort_unstable();
    all_vars.dedup();

    let mut cands: Vec<(usize, usize, usize)> = all_vars
        .into_iter()
        .map(|v| {
            let cp = *v_pos.get(&v).unwrap_or(&0);
            let cn = *v_neg.get(&v).unwrap_or(&0);
            let bipolar = if cp > 0 && cn > 0 { 1 } else { 0 };
            (bipolar, cp + cn, v)
        })
        .collect();
    cands.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| a.2.cmp(&b.2))
    });

    let mut best: Option<(usize, usize, DagNode)> = None;
    let take_k = if drec < 2 { 2 } else { 1 };
    let mut consider = |cand: (usize, usize, DagNode)| {
        if best
            .as_ref()
            .map_or(true, |b| cand.0 < b.0 || (cand.0 == b.0 && cand.1 < b.1))
        {
            best = Some(cand);
        }
    };

    for &(_, _, s) in cands.iter().take(take_k) {
        let mut f0_raw = Vec::new();
        let mut f1_raw = Vec::new();
        for c in active {
            if let Some(pos) = c.iter().position(|&(v, _)| v == s) {
                let pol = c[pos].1;
                let mut nc = c.clone();
                nc.remove(pos);
                if pol {
                    f0_raw.push(nc);
                } else {
                    f1_raw.push(nc);
                }
            } else {
                f0_raw.push(c.clone());
                f1_raw.push(c.clone());
            }
        }
        let f0 = simplify_cubes(&f0_raw);
        let f1 = simplify_cubes(&f1_raw);
        let mut fx_raw = f0.clone();
        fx_raw.extend(f1.iter().cloned());
        let fx = simplify_cubes(&fx_raw);

        let d0 = f0.iter().map(|c| c.len()).max().unwrap_or(0);
        let d1 = f1.iter().map(|c| c.len()).max().unwrap_or(0);
        let dx = fx.iter().map(|c| c.len()).max().unwrap_or(0);

        // S1: f0 linear/const -> dst = f0 ^ s * child(fx)
        if d0 <= 1 && dx >= 2 && k_avail >= 2 {
            if let Some((cx, wx, dag_x)) = plan_dag_materialize(&fx, k_avail - 1, drec + 1, budget)
            {
                let (base_c0, base_vars) = extract_linear(&f0);
                consider((
                    cx + 1,
                    wx + 1,
                    DagNode::LinearMux {
                        s: (s, false),
                        base_c0,
                        base_vars,
                        child: Box::new(dag_x),
                    },
                ));
            }
        }
        // S1b: f1 linear/const -> dst = f1 ^ (!s) * child(fx)
        if d1 <= 1 && dx >= 2 && k_avail >= 2 {
            if let Some((cx, wx, dag_x)) = plan_dag_materialize(&fx, k_avail - 1, drec + 1, budget)
            {
                let (base_c0, base_vars) = extract_linear(&f1);
                consider((
                    cx + 1,
                    wx + 1,
                    DagNode::LinearMux {
                        s: (s, true),
                        base_c0,
                        base_vars,
                        child: Box::new(dag_x),
                    },
                ));
            }
        }
        // S2: fx linear/const -> dst = child0(f0) ^ s * fx
        if dx <= 1 && d0 >= 2 && k_avail >= 2 {
            if let Some((c0, w0, dag0)) = plan_dag_materialize(&f0, k_avail - 1, drec + 1, budget)
            {
                let (lin_c0, lin_vars) = extract_linear(&fx);
                let step_c = if lin_vars.is_empty() { 0 } else { 1 };
                consider((
                    c0 + step_c,
                    w0 + 1,
                    DagNode::ChildPlusLin {
                        s,
                        lin_c0,
                        lin_vars,
                        child0: Box::new(dag0),
                    },
                ));
            }
        }
        // S3: General 2-child Shannon MUX -> dst = child0(f0) ^ s * (child1(f1) ^ child0(f0))
        if d0 >= 2 && d1 >= 2 && k_avail >= 3 {
            if let Some((c0, w0, dag0)) = plan_dag_materialize(&f0, k_avail - 2, drec + 1, budget)
            {
                if k_avail > w0 + 1 {
                    if let Some((c1, w1, dag1)) =
                        plan_dag_materialize(&f1, k_avail - 1 - w0, drec + 1, budget)
                    {
                        consider((
                            c0 + c1 + 1,
                            w0 + w1 + 1,
                            DagNode::ShannonMux {
                                s,
                                child0: Box::new(dag0),
                                child1: Box::new(dag1),
                            },
                        ));
                    }
                }
            }
        }
    }
    best
}

/// Construct an exact 0-T-uncompute synthesis plan for `t_main ^= prefix * XOR(cubes)` using at
/// most `k_avail` clean scratch wires. Returns `Some((ccx_cost, plan))` or `None` if infeasible.
fn plan_esop(
    cubes: &[Vec<(usize, bool)>],
    has_prefix: bool,
    k_avail: usize,
    rec: usize,
) -> Option<(usize, Plan)> {
    let active = simplify_cubes(cubes);
    if active.is_empty() {
        return Some((0, Plan::Empty));
    }

    let max_d = active.iter().map(|c| c.len()).max().unwrap_or(0);

    // Base Case 1: purely linear / constant (deg <= 1)
    if max_d <= 1 {
        let mut c0 = false;
        let mut vmap: BTreeMap<usize, bool> = BTreeMap::new();
        for c in &active {
            if c.is_empty() {
                c0 = !c0;
            } else {
                let (q, neg) = c[0];
                if neg {
                    c0 = !c0;
                }
                let e = vmap.entry(q).or_insert(false);
                *e = !*e;
            }
        }
        let mut vars: Vec<usize> = vmap.into_iter().filter(|&(_, b)| b).map(|(q, _)| q).collect();
        vars.sort_unstable();
        if !c0 && vars.is_empty() {
            return Some((0, Plan::Empty));
        }
        let cost = if !has_prefix || vars.is_empty() { 0 } else { 1 };
        return Some((cost, Plan::Linear { c0, vars }));
    }

    // Base Case 2: single cube of degree d >= 2
    if active.len() == 1 {
        let d = active[0].len();
        let need_k = if has_prefix { d - 1 } else { d - 2 };
        if need_k > k_avail {
            return None;
        }
        let cost = if has_prefix { d } else { d - 1 };
        return Some((
            cost,
            Plan::SingleCube {
                lits: active[0].clone(),
            },
        ));
    }

    // Base Case 3: max_d == 2 -> Exact Symplectic Degree-2 MBU Leaf!
    if max_d == 2 {
        let (c0, lin, pairs) = build_symplectic_deg2(&active);
        if pairs.is_empty() {
            // Quadratic terms canceled out completely!
            if !c0 && lin.is_empty() {
                return Some((0, Plan::Empty));
            }
            let cost = if !has_prefix || lin.is_empty() { 0 } else { 1 };
            return Some((cost, Plan::Linear { c0, vars: lin }));
        }
        let r = pairs.len();
        if !has_prefix {
            // Direct into t_main: r CCXs, 0 scratch wires!
            return Some((r, Plan::Deg2Symplectic { c0, lin, pairs }));
        } else {
            let mut best: Option<(usize, Plan)> = if k_avail >= 1 {
                Some((r + 1, Plan::Deg2Symplectic { c0, lin, pairs }))
            } else {
                None
            };
            // Also check prefix branching in case factoring a single literal matches/beats r+1
            if k_avail >= 1 && rec < 4 {
                if let Some(cand) = plan_prefix_branch(&active, true, k_avail, rec) {
                    if best.as_ref().map_or(true, |b| cand.0 < b.0) {
                        best = Some(cand);
                    }
                }
            }
            return best;
        }
    }

    // General Case: max_d >= 3
    // Baseline: evaluate each cube independently
    let mut best: Option<(usize, Plan)> = {
        let mut ok = true;
        let mut total_c = 0usize;
        let mut acc: Option<Plan> = None;
        for c in &active {
            let d = c.len();
            let (cc, pl) = if d <= 1 {
                let mut c0 = false;
                let mut vars = Vec::new();
                if d == 0 {
                    c0 = true;
                } else {
                    if c[0].1 {
                        c0 = true;
                    }
                    vars.push(c[0].0);
                }
                let cost = if !has_prefix || vars.is_empty() { 0 } else { 1 };
                (cost, Plan::Linear { c0, vars })
            } else {
                let need_k = if has_prefix { d - 1 } else { d - 2 };
                if need_k > k_avail {
                    ok = false;
                    break;
                }
                let cost = if has_prefix { d } else { d - 1 };
                (cost, Plan::SingleCube { lits: c.clone() })
            };
            total_c += cc;
            acc = Some(match acc {
                None => pl,
                Some(prev) => Plan::Split(Box::new(prev), Box::new(pl)),
            });
        }
        if ok {
            Some((total_c, acc.unwrap_or(Plan::Empty)))
        } else {
            None
        }
    };

    // Option 0 (`DAG_FOLD`, `turbo_v7`/`v8`): Bottom-Up Shannon-MUX / Symplectic 0-T-Uncompute DAG leaf!
    if ((rec <= 4 && active.len() <= 64) || active.len() <= 16) && k_avail >= 2 {
        let mut budget = 48usize;
        if let Some((cd, _wd, dag)) = plan_dag_materialize(&active, k_avail, 0, &mut budget) {
            let tot = if has_prefix { cd + 1 } else { cd };
            if best.as_ref().map_or(true, |b| tot < b.0) {
                best = Some((tot, Plan::DagMbuLeaf(dag)));
            }
        }
    }

    // Option 1: Split deg <= 2 vs deg >= 3
    if rec < 6 {
        let deg2: Vec<Vec<(usize, bool)>> = active.iter().filter(|c| c.len() <= 2).cloned().collect();
        let deg3: Vec<Vec<(usize, bool)>> = active.iter().filter(|c| c.len() >= 3).cloned().collect();
        if !deg2.is_empty() && !deg3.is_empty() {
            if let (Some((c2, p2)), Some((c3, p3))) = (
                plan_esop(&deg2, has_prefix, k_avail, rec + 1),
                plan_esop(&deg3, has_prefix, k_avail, rec + 1),
            ) {
                let tot = c2 + c3;
                if best.as_ref().map_or(true, |b| tot < b.0) {
                    best = Some((tot, Plan::Split(Box::new(p2), Box::new(p3))));
                }
            }
        }
    }

    // Option 2: Top-Down Prefix-Tree Branching (deep greedy descent up to rec < 28!)
    if rec < 28 {
        if let Some(cand) = plan_prefix_branch(&active, has_prefix, k_avail, rec) {
            if best.as_ref().map_or(true, |b| cand.0 < b.0) {
                best = Some(cand);
            }
        }
    }

    best
}

fn plan_prefix_branch(
    active: &[Vec<(usize, bool)>],
    has_prefix: bool,
    k_avail: usize,
    rec: usize,
) -> Option<(usize, Plan)> {
    if has_prefix && k_avail == 0 {
        return None;
    }
    let mut lit_cnt: BTreeMap<(usize, bool), usize> = BTreeMap::new();
    for c in active {
        for &lit in c {
            *lit_cnt.entry(lit).or_insert(0) += 1;
        }
    }
    let mut cands: Vec<((usize, bool), usize)> =
        lit_cnt.into_iter().filter(|&(_, cnt)| cnt >= 2).collect();
    if cands.is_empty() {
        return None;
    }
    cands.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    // Explore top-3 for shallow levels (rec < 3), top-2 at rec == 3, greedy top-1 for deep trees!
    let branch_k = if rec < 3 {
        3
    } else if rec == 3 {
        2
    } else {
        1
    };

    let mut best: Option<(usize, Plan)> = None;
    for &(lit, _) in cands.iter().take(branch_k) {
        let mut with_l = Vec::new();
        let mut rest = Vec::new();
        for c in active {
            if let Some(pos) = c.iter().position(|&x| x == lit) {
                let mut nc = c.clone();
                nc.remove(pos);
                with_l.push(nc);
            } else {
                rest.push(c.clone());
            }
        }
        let (step_cost, next_k): (usize, usize) = if has_prefix {
            (1, k_avail - 1)
        } else {
            (0, k_avail)
        };
        let Some((c_with, p_with)) = plan_esop(&with_l, true, next_k, rec + 1) else {
            continue;
        };
        let Some((c_rest, p_rest)) = plan_esop(&rest, has_prefix, k_avail, rec + 1) else {
            continue;
        };
        let tot = step_cost + c_with + c_rest;
        if best.as_ref().map_or(true, |b| tot < b.0) {
            best = Some((
                tot,
                Plan::PrefixBranch {
                    lit,
                    with_l: Box::new(p_with),
                    rest: Box::new(p_rest),
                },
            ));
        }
    }
    best
}

/// Emit exact operations for `plan` computing `t_main ^= prefix * F(x)` with zero net change to
/// inputs and all `tmps` restored to `|0>` with exact `+1` phase. Returns emitted CCX count.
fn emit_plan(
    plan: &Plan,
    p_wire: Option<usize>,
    tmps: &[usize],
    m_use: BitId,
    t_main: usize,
    out: &mut Vec<Op>,
) -> usize {
    match plan {
        Plan::Empty => 0,
        Plan::Linear { c0, vars } => match p_wire {
            None => {
                if *c0 {
                    out.push(mk_x(t_main));
                }
                for &v in vars {
                    out.push(mk_cx(v, t_main));
                }
                0
            }
            Some(p) => {
                if *c0 {
                    out.push(mk_cx(p, t_main));
                }
                if vars.is_empty() {
                    0
                } else if vars.len() == 1 {
                    out.push(mk_ccx(p, vars[0], t_main));
                    1
                } else {
                    let u = vars[0];
                    for &w in &vars[1..] {
                        out.push(mk_cx(w, u));
                    }
                    out.push(mk_ccx(p, u, t_main));
                    for &w in vars[1..].iter().rev() {
                        out.push(mk_cx(w, u));
                    }
                    1
                }
            }
        },
        Plan::SingleCube { lits } => {
            let d = lits.len();
            debug_assert!(d >= 2);
            for &(v, neg) in lits {
                if neg {
                    out.push(mk_x(v));
                }
            }
            let ccx_cnt = match p_wire {
                None => {
                    if d == 2 {
                        out.push(mk_ccx(lits[0].0, lits[1].0, t_main));
                        1
                    } else {
                        debug_assert!(tmps.len() >= d - 2);
                        out.push(mk_ccx(lits[0].0, lits[1].0, tmps[0]));
                        for k in 1..(d - 2) {
                            out.push(mk_ccx(tmps[k - 1], lits[k + 1].0, tmps[k]));
                        }
                        out.push(mk_ccx(tmps[d - 3], lits[d - 1].0, t_main));
                        for k in (1..(d - 2)).rev() {
                            out.push(mk_hmr(tmps[k], m_use));
                            out.push(mk_cz_cond(tmps[k - 1], lits[k + 1].0, m_use));
                        }
                        out.push(mk_hmr(tmps[0], m_use));
                        out.push(mk_cz_cond(lits[0].0, lits[1].0, m_use));
                        d - 1
                    }
                }
                Some(p) => {
                    debug_assert!(tmps.len() >= d - 1);
                    out.push(mk_ccx(p, lits[0].0, tmps[0]));
                    for k in 1..(d - 1) {
                        out.push(mk_ccx(tmps[k - 1], lits[k].0, tmps[k]));
                    }
                    out.push(mk_ccx(tmps[d - 2], lits[d - 1].0, t_main));
                    for k in (1..(d - 1)).rev() {
                        out.push(mk_hmr(tmps[k], m_use));
                        out.push(mk_cz_cond(tmps[k - 1], lits[k].0, m_use));
                    }
                    out.push(mk_hmr(tmps[0], m_use));
                    out.push(mk_cz_cond(p, lits[0].0, m_use));
                    d
                }
            };
            for &(v, neg) in lits.iter().rev() {
                if neg {
                    out.push(mk_x(v));
                }
            }
            ccx_cnt
        }
        Plan::Deg2Symplectic { c0, lin, pairs } => match p_wire {
            None => {
                if *c0 {
                    out.push(mk_x(t_main));
                }
                for &w in lin {
                    out.push(mk_cx(w, t_main));
                }
                for (u, v, nv_list, nu_list) in pairs {
                    for &w in nv_list {
                        out.push(mk_cx(w, *u));
                    }
                    for &z in nu_list {
                        out.push(mk_cx(z, *v));
                    }
                    out.push(mk_ccx(*u, *v, t_main));
                    for &z in nu_list.iter().rev() {
                        out.push(mk_cx(z, *v));
                    }
                    for &w in nv_list.iter().rev() {
                        out.push(mk_cx(w, *u));
                    }
                }
                pairs.len()
            }
            Some(p) => {
                debug_assert!(!tmps.is_empty());
                let tmp = tmps[0];
                // Step A: compute tmp = c0 ^ lin ^ sum L_1*L_2
                if *c0 {
                    out.push(mk_x(tmp));
                }
                for &w in lin {
                    out.push(mk_cx(w, tmp));
                }
                for (u, v, nv_list, nu_list) in pairs {
                    for &w in nv_list {
                        out.push(mk_cx(w, *u));
                    }
                    for &z in nu_list {
                        out.push(mk_cx(z, *v));
                    }
                    out.push(mk_ccx(*u, *v, tmp));
                    for &z in nu_list.iter().rev() {
                        out.push(mk_cx(z, *v));
                    }
                    for &w in nv_list.iter().rev() {
                        out.push(mk_cx(w, *u));
                    }
                }
                // Step B: apply p * tmp -> t_main
                out.push(mk_ccx(p, tmp, t_main));
                // Step C: exact 0-T MBU uncompute of tmp (undo linear, Hmr, r conditioned CZs)
                for &w in lin.iter().rev() {
                    out.push(mk_cx(w, tmp));
                }
                if *c0 {
                    out.push(mk_x(tmp));
                }
                out.push(mk_hmr(tmp, m_use));
                for (u, v, nv_list, nu_list) in pairs {
                    for &w in nv_list {
                        out.push(mk_cx(w, *u));
                    }
                    for &z in nu_list {
                        out.push(mk_cx(z, *v));
                    }
                    out.push(mk_cz_cond(*u, *v, m_use));
                    for &z in nu_list.iter().rev() {
                        out.push(mk_cx(z, *v));
                    }
                    for &w in nv_list.iter().rev() {
                        out.push(mk_cx(w, *u));
                    }
                }
                pairs.len() + 1
            }
        },
        Plan::DagMbuLeaf(dag) => {
            let nw = dag.wires_needed();
            debug_assert!(tmps.len() >= nw);
            let dwires = &tmps[..nw];
            let (dst, mut ccx) = emit_dag_compute(dag, dwires, out);
            match p_wire {
                None => {
                    out.push(mk_cx(dst, t_main));
                }
                Some(p) => {
                    out.push(mk_ccx(p, dst, t_main));
                    ccx += 1;
                }
            }
            emit_dag_uncompute(dag, dwires, m_use, out);
            ccx
        }
        Plan::PrefixBranch { lit, with_l, rest } => {
            let (v, neg) = *lit;
            let mut ccx = 0usize;
            if neg {
                out.push(mk_x(v));
            }
            match p_wire {
                None => {
                    ccx += emit_plan(with_l, Some(v), tmps, m_use, t_main, out);
                }
                Some(p) => {
                    debug_assert!(!tmps.is_empty());
                    let tmp = tmps[0];
                    out.push(mk_ccx(p, v, tmp));
                    ccx += 1;
                    ccx += emit_plan(with_l, Some(tmp), &tmps[1..], m_use, t_main, out);
                    out.push(mk_hmr(tmp, m_use));
                    out.push(mk_cz_cond(p, v, m_use));
                }
            }
            if neg {
                out.push(mk_x(v));
            }
            ccx += emit_plan(rest, p_wire, tmps, m_use, t_main, out);
            ccx
        }
        Plan::Split(a, b) => {
            let c1 = emit_plan(a, p_wire, tmps, m_use, t_main, out);
            let c2 = emit_plan(b, p_wire, tmps, m_use, t_main, out);
            c1 + c2
        }
    }
}

/// Forward compute of a 0-T-uncompute `DagNode` using `wires` (all starting at `|0>`).
/// Leaves the materialized result on `wires[wires.len() - 1]` and returns `(dst_wire, ccx_cnt)`.
fn emit_dag_compute(node: &DagNode, wires: &[usize], out: &mut Vec<Op>) -> (usize, usize) {
    let nw = wires.len();
    let dst = wires[nw - 1];
    match node {
        DagNode::Linear { c0, vars } => {
            debug_assert_eq!(nw, 1);
            if *c0 {
                out.push(mk_x(dst));
            }
            for &v in vars {
                out.push(mk_cx(v, dst));
            }
            (dst, 0)
        }
        DagNode::Cube { lits } => {
            let d = lits.len();
            debug_assert_eq!(nw, d - 1);
            for &(v, neg) in lits {
                if neg {
                    out.push(mk_x(v));
                }
            }
            out.push(mk_ccx(lits[0].0, lits[1].0, wires[0]));
            for k in 1..(d - 1) {
                out.push(mk_ccx(wires[k - 1], lits[k + 1].0, wires[k]));
            }
            for &(v, neg) in lits.iter().rev() {
                if neg {
                    out.push(mk_x(v));
                }
            }
            (dst, d - 1)
        }
        DagNode::Deg2 { c0, lin, pairs } => {
            debug_assert_eq!(nw, 1);
            if *c0 {
                out.push(mk_x(dst));
            }
            for &w in lin {
                out.push(mk_cx(w, dst));
            }
            for (u, v, nv_list, nu_list) in pairs {
                for &w in nv_list {
                    out.push(mk_cx(w, *u));
                }
                for &z in nu_list {
                    out.push(mk_cx(z, *v));
                }
                out.push(mk_ccx(*u, *v, dst));
                for &z in nu_list.iter().rev() {
                    out.push(mk_cx(z, *v));
                }
                for &w in nv_list.iter().rev() {
                    out.push(mk_cx(w, *u));
                }
            }
            (dst, pairs.len())
        }
        DagNode::LinearMux {
            s: (sv, sneg),
            base_c0,
            base_vars,
            child,
        } => {
            let nc = child.wires_needed();
            debug_assert_eq!(nw, nc + 1);
            let (c_dst, ccx) = emit_dag_compute(child, &wires[..nc], out);
            if *base_c0 {
                out.push(mk_x(dst));
            }
            for &v in base_vars {
                out.push(mk_cx(v, dst));
            }
            if *sneg {
                out.push(mk_x(*sv));
            }
            out.push(mk_ccx(*sv, c_dst, dst));
            if *sneg {
                out.push(mk_x(*sv));
            }
            (dst, ccx + 1)
        }
        DagNode::ChildPlusLin {
            s,
            lin_c0,
            lin_vars,
            child0,
        } => {
            let n0 = child0.wires_needed();
            debug_assert_eq!(nw, n0 + 1);
            let (c0_dst, mut ccx) = emit_dag_compute(child0, &wires[..n0], out);
            out.push(mk_cx(c0_dst, dst));
            if *lin_c0 {
                out.push(mk_cx(*s, dst));
            }
            if !lin_vars.is_empty() {
                let u = lin_vars[0];
                for &w in &lin_vars[1..] {
                    out.push(mk_cx(w, u));
                }
                out.push(mk_ccx(*s, u, dst));
                for &w in lin_vars[1..].iter().rev() {
                    out.push(mk_cx(w, u));
                }
                ccx += 1;
            }
            (dst, ccx)
        }
        DagNode::ShannonMux { s, child0, child1 } => {
            let n0 = child0.wires_needed();
            let n1 = child1.wires_needed();
            debug_assert_eq!(nw, n0 + n1 + 1);
            let (w0, c0) = emit_dag_compute(child0, &wires[..n0], out);
            let (w1, c1) = emit_dag_compute(child1, &wires[n0..n0 + n1], out);
            out.push(mk_cx(w0, dst));
            out.push(mk_cx(w0, w1));
            out.push(mk_ccx(*s, w1, dst));
            out.push(mk_cx(w0, w1));
            (dst, c0 + c1 + 1)
        }
    }
}

/// Exact 0-T reverse-topological MBU uncomputation of `DagNode` restoring ALL `wires` to `|0>`
/// with exact `+1` phase.
fn emit_dag_uncompute(node: &DagNode, wires: &[usize], m_use: BitId, out: &mut Vec<Op>) {
    let nw = wires.len();
    let dst = wires[nw - 1];
    match node {
        DagNode::Linear { c0, vars } => {
            for &v in vars.iter().rev() {
                out.push(mk_cx(v, dst));
            }
            if *c0 {
                out.push(mk_x(dst));
            }
        }
        DagNode::Cube { lits } => {
            let d = lits.len();
            for &(v, neg) in lits {
                if neg {
                    out.push(mk_x(v));
                }
            }
            for k in (1..(d - 1)).rev() {
                out.push(mk_hmr(wires[k], m_use));
                out.push(mk_cz_cond(wires[k - 1], lits[k + 1].0, m_use));
            }
            out.push(mk_hmr(wires[0], m_use));
            out.push(mk_cz_cond(lits[0].0, lits[1].0, m_use));
            for &(v, neg) in lits.iter().rev() {
                if neg {
                    out.push(mk_x(v));
                }
            }
        }
        DagNode::Deg2 { c0, lin, pairs } => {
            for &w in lin.iter().rev() {
                out.push(mk_cx(w, dst));
            }
            if *c0 {
                out.push(mk_x(dst));
            }
            out.push(mk_hmr(dst, m_use));
            for (u, v, nv_list, nu_list) in pairs {
                for &w in nv_list {
                    out.push(mk_cx(w, *u));
                }
                for &z in nu_list {
                    out.push(mk_cx(z, *v));
                }
                out.push(mk_cz_cond(*u, *v, m_use));
                for &z in nu_list.iter().rev() {
                    out.push(mk_cx(z, *v));
                }
                for &w in nv_list.iter().rev() {
                    out.push(mk_cx(w, *u));
                }
            }
        }
        DagNode::LinearMux {
            s: (sv, sneg),
            base_c0,
            base_vars,
            child,
        } => {
            let nc = child.wires_needed();
            let c_dst = wires[nc - 1];
            for &v in base_vars.iter().rev() {
                out.push(mk_cx(v, dst));
            }
            if *base_c0 {
                out.push(mk_x(dst));
            }
            out.push(mk_hmr(dst, m_use));
            if *sneg {
                out.push(mk_x(*sv));
            }
            out.push(mk_cz_cond(*sv, c_dst, m_use));
            if *sneg {
                out.push(mk_x(*sv));
            }
            emit_dag_uncompute(child, &wires[..nc], m_use, out);
        }
        DagNode::ChildPlusLin {
            s,
            lin_c0,
            lin_vars,
            child0,
        } => {
            let n0 = child0.wires_needed();
            let c0_dst = wires[n0 - 1];
            out.push(mk_cx(c0_dst, dst));
            if *lin_c0 {
                out.push(mk_cx(*s, dst));
            }
            if !lin_vars.is_empty() {
                out.push(mk_hmr(dst, m_use));
                let u = lin_vars[0];
                for &w in &lin_vars[1..] {
                    out.push(mk_cx(w, u));
                }
                out.push(mk_cz_cond(*s, u, m_use));
                for &w in lin_vars[1..].iter().rev() {
                    out.push(mk_cx(w, u));
                }
            }
            emit_dag_uncompute(child0, &wires[..n0], m_use, out);
        }
        DagNode::ShannonMux { s, child0, child1 } => {
            let n0 = child0.wires_needed();
            let n1 = child1.wires_needed();
            let w0 = wires[n0 - 1];
            let w1 = wires[n0 + n1 - 1];
            out.push(mk_cx(w0, dst));
            out.push(mk_hmr(dst, m_use));
            out.push(mk_cx(w0, w1));
            out.push(mk_cz_cond(*s, w1, m_use));
            out.push(mk_cx(w0, w1));
            emit_dag_uncompute(child1, &wires[n0..n0 + n1], m_use, out);
            emit_dag_uncompute(child0, &wires[..n0], m_use, out);
        }
    }
}

#[derive(Clone, Copy)]
struct WinOp {
    op: Op,
    depth: u16,
    target_was_zero: bool,
}

struct EsopBlock {
    start: u32,
    end: u32,
    t_main: usize,
    tmps: Vec<usize>,
    prefix_ops: Vec<Op>,
    plan: Plan,
    end_x: Vec<usize>,
    hmr_bits: Vec<BitId>,
    orig_ccx: usize,
    opt_ccx: usize,
}

const MAX_TMP_CUBES: usize = 64;

fn canon_cube(mut lits: Vec<(usize, bool)>) -> Option<Vec<(usize, bool)>> {
    lits.sort_unstable();
    let mut out: Vec<(usize, bool)> = Vec::with_capacity(lits.len());
    for (q, neg) in lits {
        if let Some(&(pq, pneg)) = out.last() {
            if pq == q {
                if pneg != neg {
                    return None; // q & !q == 0
                }
                continue; // q & q == q
            }
        }
        out.push((q, neg));
    }
    Some(out)
}

/// XOR-combine canonical cube `c` into `dst` (mod 2). Returns false if `dst.len() > MAX_TMP_CUBES`.
fn esop_xor_cube(dst: &mut Vec<Vec<(usize, bool)>>, c: Vec<(usize, bool)>) -> bool {
    if let Some(pos) = dst.iter().position(|x| x == &c) {
        dst.swap_remove(pos);
        true
    } else {
        if dst.len() >= MAX_TMP_CUBES {
            return false;
        }
        dst.push(c);
        true
    }
}

/// XOR-combine ESOP `add` into `dst` (mod 2). Returns false if `dst.len() > MAX_TMP_CUBES`.
fn esop_xor(dst: &mut Vec<Vec<(usize, bool)>>, add: &[Vec<(usize, bool)>]) -> bool {
    for c in add {
        if !esop_xor_cube(dst, c.clone()) {
            return false;
        }
    }
    true
}

/// Distribute `a * b` over XOR (mod 2). Returns None if cube count exceeds MAX_TMP_CUBES.
fn esop_mul(
    a: &[Vec<(usize, bool)>],
    b: &[Vec<(usize, bool)>],
) -> Option<Vec<Vec<(usize, bool)>>> {
    let mut out: Vec<Vec<(usize, bool)>> = Vec::new();
    for ca in a {
        for cb in b {
            let mut merged = Vec::with_capacity(ca.len() + cb.len());
            merged.extend_from_slice(ca);
            merged.extend_from_slice(cb);
            if let Some(cc) = canon_cube(merged) {
                if !esop_xor_cube(&mut out, cc) {
                    return None;
                }
            }
        }
    }
    Some(out)
}

#[inline]
fn op_touches(op: &Op, q: usize) -> bool {
    let qid = QubitId(q as u64);
    op.q_target == qid || op.q_control1 == qid || op.q_control2 == qid
}

/// Check whether the next op touching `q` within `p+1..p+8` (same frame, unconditioned) is `CCX(_, _ -> q)`.
fn next_is_clean_tmp_ccx(buf: &VecDeque<WinOp>, p: usize, d: u16, q: usize) -> bool {
    let lim = buf.len().min(p + 8);
    let qid = QubitId(q as u64);
    for k in (p + 1)..lim {
        let wk = buf[k];
        if wk.depth != d || wk.op.c_condition != NO_BIT {
            return false;
        }
        if op_touches(&wk.op, q) {
            return wk.op.kind == K::CCX
                && wk.op.q_target == qid
                && wk.op.q_control1 != qid
                && wk.op.q_control2 != qid;
        }
    }
    false
}

/// Check whether `t` is immediately fed into a HOLD_V3 loan-clear Swap (`[CX/X on t]* ; Swap(_, t)`).
fn is_followed_by_swap(buf: &VecDeque<WinOp>, p: usize, d: u16, t: usize) -> bool {
    let lim = buf.len().min(p + 4);
    let qid = QubitId(t as u64);
    for k in (p + 1)..lim {
        let wk = buf[k];
        if wk.depth != d || wk.op.c_condition != NO_BIT {
            return false;
        }
        match wk.op.kind {
            K::Swap if wk.op.q_target == qid || wk.op.q_control1 == qid => return true,
            K::X if wk.op.q_target == qid => continue,
            K::CX if wk.op.q_target == qid && wk.op.q_control1 != qid => continue,
            _ => return false,
        }
    }
    false
}

/// Reusable O(1)-reset per-qubit scratch state for the speculative block parser (zero per-op allocs!).
struct ScanScratch {
    stamp: u32,
    seen: Vec<u32>,
    in_prefix: Vec<u32>,
    first_seen_p: Vec<u16>,
    role: Vec<u8>, // 0=unused, 1=input, 2=local_tmp, 3=t_main
    local_z: Vec<bool>,
    local_x: Vec<bool>,
    x_touched: Vec<bool>,
    live_tmp: Vec<bool>,
    tmp_has_ccx: Vec<bool>,
    tmp_x_off: Vec<bool>,
    tmp_cx_off: Vec<Vec<(usize, u32)>>,
    wire_ver: Vec<u32>,
    origin_a: Vec<usize>,
    origin_b: Vec<usize>,
    origin_va: Vec<u32>,
    origin_vb: Vec<u32>,
    local_expr: Vec<Vec<Vec<(usize, bool)>>>,
    x_list: Vec<usize>,
}

impl ScanScratch {
    fn new(nq: usize) -> Self {
        Self {
            stamp: 0,
            seen: vec![0; nq],
            in_prefix: vec![0; nq],
            first_seen_p: vec![u16::MAX; nq],
            role: vec![0; nq],
            local_z: vec![false; nq],
            local_x: vec![false; nq],
            x_touched: vec![false; nq],
            live_tmp: vec![false; nq],
            tmp_has_ccx: vec![false; nq],
            tmp_x_off: vec![false; nq],
            tmp_cx_off: vec![Vec::new(); nq],
            wire_ver: vec![0; nq],
            origin_a: vec![0; nq],
            origin_b: vec![0; nq],
            origin_va: vec![0; nq],
            origin_vb: vec![0; nq],
            local_expr: vec![Vec::new(); nq],
            x_list: Vec::new(),
        }
    }

    #[inline]
    fn reset(&mut self) {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.seen.fill(0);
            self.in_prefix.fill(0);
            self.stamp = 1;
        }
        self.x_list.clear();
    }

    #[inline]
    fn touch(&mut self, q: usize, p: usize) {
        if self.seen[q] != self.stamp {
            self.seen[q] = self.stamp;
            self.first_seen_p[q] = p as u16;
            self.role[q] = 0;
            self.local_z[q] = false;
            self.local_x[q] = false;
            self.x_touched[q] = false;
            self.live_tmp[q] = false;
            self.tmp_has_ccx[q] = false;
            self.tmp_x_off[q] = false;
            self.tmp_cx_off[q].clear();
            self.local_expr[q].clear();
            self.wire_ver[q] = 0;
        }
    }

    #[inline]
    fn get_role(&self, q: usize) -> u8 {
        if self.seen[q] == self.stamp {
            self.role[q]
        } else {
            0
        }
    }
}

struct Checkpoint {
    end_idx: usize,
    cubes_len: usize,
    blk_ccx: usize,
    tmps_len: usize,
    prefix_ops_len: usize,
    hmr_bits_len: usize,
    end_x_par: Vec<usize>,
}

fn try_match_block(
    buf: &VecDeque<WinOp>,
    head_idx: usize,
    z_head: &[bool],
    qubit_used: &[bool],
    sc: &mut ScanScratch,
) -> Option<EsopBlock> {
    let w0 = buf[0];
    if w0.op.c_condition != NO_BIT || !matches!(w0.op.kind, K::X | K::CX | K::CCX) {
        return None;
    }
    let d = w0.depth;
    let blen = buf.len();
    // Fast pre-check: must have at least 2 unconditioned CCXs within the first 24 ops of same frame
    // (avoids scanning long Clifford-only stretches!).
    if w0.op.kind != K::CCX {
        let mut saw_ccx = false;
        for k in 1..blen.min(8) {
            let wk = buf[k];
            if wk.depth != d || wk.op.c_condition != NO_BIT {
                break;
            }
            if wk.op.kind == K::CCX {
                saw_ccx = true;
                break;
            }
            if !matches!(wk.op.kind, K::X | K::CX) {
                break;
            }
        }
        if !saw_ccx {
            return None;
        }
    }

    sc.reset();
    let mut t_main: Option<usize> = None;
    let mut live_cnt = 0usize;
    let mut tmps_pool: Vec<usize> = Vec::new();
    let mut prefix_ops: Vec<Op> = Vec::new();
    let mut cubes: Vec<Vec<(usize, bool)>> = Vec::new();
    let mut hmr_bits: Vec<BitId> = Vec::new();
    let mut checkpoints: Vec<Checkpoint> = Vec::new();
    let mut blk_ccx = 0usize;
    let mut n_inputs = 0usize;

    let mut p = 0usize;
    while p < blen && p < LA {
        let wp = buf[p];
        if wp.depth != d || wp.op.c_condition != NO_BIT {
            break;
        }
        let op = wp.op;
        match op.kind {
            K::X => {
                let q = op.q_target.0 as usize;
                // Hoist untouched HOLD_V3 loan-setup X(q) (part of `[CX(d->q);] X(q); Swap(tmp, q)`)
                if sc.seen[q] != sc.stamp
                    && (sc.in_prefix[q] == sc.stamp || is_followed_by_swap(buf, p, d, q))
                {
                    prefix_ops.push(op);
                    sc.in_prefix[q] = sc.stamp;
                    p += 1;
                    continue;
                }
                sc.touch(q, p);
                match sc.role[q] {
                    2 => {
                        // X on a local_tmp: exact NAND/inverted-AND support!
                        if !sc.live_tmp[q] {
                            if !sc.local_z[q] {
                                break;
                            }
                            sc.local_z[q] = false;
                            sc.live_tmp[q] = true;
                            live_cnt += 1;
                            sc.tmp_has_ccx[q] = false;
                            sc.tmp_x_off[q] = true;
                            sc.tmp_cx_off[q].clear();
                            sc.local_expr[q].clear();
                            sc.local_expr[q].push(Vec::new());
                        } else {
                            sc.tmp_x_off[q] = !sc.tmp_x_off[q];
                            if !esop_xor_cube(&mut sc.local_expr[q], Vec::new()) {
                                break;
                            }
                            if !sc.tmp_has_ccx[q] && !sc.tmp_x_off[q] && sc.tmp_cx_off[q].is_empty()
                            {
                                sc.live_tmp[q] = false;
                                sc.local_z[q] = true;
                                live_cnt -= 1;
                            }
                        }
                        sc.wire_ver[q] = sc.wire_ver[q].wrapping_add(1);
                        p += 1;
                    }
                    3 => {
                        // X(t_main) = constant 1 cube
                        if cubes.len() >= MAX_CUBES {
                            break;
                        }
                        cubes.push(Vec::new());
                        p += 1;
                        if live_cnt == 0 && blk_ccx >= 2 {
                            let end_x_par: Vec<usize> = sc
                                .x_list
                                .iter()
                                .copied()
                                .filter(|&xq| sc.local_x[xq])
                                .collect();
                            checkpoints.push(Checkpoint {
                                end_idx: head_idx + p,
                                cubes_len: cubes.len(),
                                blk_ccx,
                                tmps_len: tmps_pool.len(),
                                prefix_ops_len: prefix_ops.len(),
                                hmr_bits_len: hmr_bits.len(),
                                end_x_par,
                            });
                        }
                    }
                    0 if wp.target_was_zero
                        && !sc.x_touched[q]
                        && Some(q) != t_main
                        && next_is_clean_tmp_ccx(buf, p, d, q) =>
                    {
                        // Fresh clean |0> scratch wire initialized via X(q); CCX(a, b -> q) (NAND node!)
                        sc.role[q] = 2;
                        tmps_pool.push(q);
                        sc.local_z[q] = false;
                        sc.live_tmp[q] = true;
                        live_cnt += 1;
                        sc.tmp_has_ccx[q] = false;
                        sc.tmp_x_off[q] = true;
                        sc.tmp_cx_off[q].clear();
                        sc.local_expr[q].clear();
                        sc.local_expr[q].push(Vec::new());
                        sc.wire_ver[q] = sc.wire_ver[q].wrapping_add(1);
                        p += 1;
                    }
                    _ => {
                        if !sc.x_touched[q] {
                            sc.x_touched[q] = true;
                            sc.x_list.push(q);
                        }
                        sc.local_x[q] = !sc.local_x[q];
                        sc.wire_ver[q] = sc.wire_ver[q].wrapping_add(1);
                        p += 1;
                    }
                }
            }
            K::CCX => {
                let a = op.q_control1.0 as usize;
                let b = op.q_control2.0 as usize;
                let t = op.q_target.0 as usize;
                if a == b || a == t || b == t || Some(a) == t_main || Some(b) == t_main {
                    break;
                }
                sc.touch(a, p);
                sc.touch(b, p);
                sc.touch(t, p);
                // If a or b is a freed (non-live) local_tmp, stop (would read |0> which shouldn't happen)
                if (sc.role[a] == 2 && !sc.live_tmp[a]) || (sc.role[b] == 2 && !sc.live_tmp[b]) {
                    break;
                }
                let t_is_clean = if sc.role[t] == 2 {
                    sc.local_z[t]
                } else {
                    wp.target_was_zero && sc.role[t] == 0 && !sc.x_touched[t]
                };
                let t_is_preloaded_tmp = sc.role[t] == 2 && sc.live_tmp[t] && !sc.tmp_has_ccx[t];

                // Build multi-cube ESOP for a * b
                let esop_a: Vec<Vec<(usize, bool)>> = if sc.role[a] == 2 {
                    sc.local_expr[a].clone()
                } else {
                    if sc.role[a] == 0 {
                        n_inputs += 1;
                        if n_inputs > MAX_VARS {
                            break;
                        }
                        sc.role[a] = 1;
                    }
                    vec![vec![(a, sc.local_x[a])]]
                };
                let esop_b: Vec<Vec<(usize, bool)>> = if sc.role[b] == 2 {
                    sc.local_expr[b].clone()
                } else {
                    if sc.role[b] == 0 {
                        n_inputs += 1;
                        if n_inputs > MAX_VARS {
                            break;
                        }
                        sc.role[b] = 1;
                    }
                    vec![vec![(b, sc.local_x[b])]]
                };
                let Some(prod_esop) = esop_mul(&esop_a, &esop_b) else {
                    break;
                };

                if t_is_preloaded_tmp {
                    // Clean tmp pre-loaded with X/CX (e.g. X(t); CCX(a,b->t)): attach MBU origin!
                    if !esop_xor(&mut sc.local_expr[t], &prod_esop) {
                        break;
                    }
                    sc.tmp_has_ccx[t] = true;
                    sc.wire_ver[t] = sc.wire_ver[t].wrapping_add(1);
                    sc.origin_a[t] = a;
                    sc.origin_b[t] = b;
                    sc.origin_va[t] = sc.wire_ver[a];
                    sc.origin_vb[t] = sc.wire_ver[b];
                    blk_ccx += 1;
                    p += 1;
                } else if t_is_clean && Some(t) != t_main {
                    if sc.role[t] == 1 || sc.x_touched[t] {
                        break;
                    }
                    if sc.role[t] == 0 {
                        sc.role[t] = 2;
                        tmps_pool.push(t);
                    }
                    sc.local_z[t] = false;
                    sc.live_tmp[t] = true;
                    sc.tmp_has_ccx[t] = true;
                    sc.tmp_x_off[t] = false;
                    sc.tmp_cx_off[t].clear();
                    live_cnt += 1;
                    sc.wire_ver[t] = sc.wire_ver[t].wrapping_add(1);
                    sc.origin_a[t] = a;
                    sc.origin_b[t] = b;
                    sc.origin_va[t] = sc.wire_ver[a];
                    sc.origin_vb[t] = sc.wire_ver[b];
                    sc.local_expr[t] = prod_esop;
                    blk_ccx += 1;
                    p += 1;
                } else {
                    if sc.role[t] == 2 {
                        break; // second CCX into an already-CCX live tmp
                    }
                    if t_main.is_none() {
                        if sc.role[t] != 0 || sc.x_touched[t] {
                            break;
                        }
                        sc.role[t] = 3;
                        t_main = Some(t);
                    } else if t_main != Some(t) {
                        break;
                    }
                    if cubes.len() + prod_esop.len() > MAX_CUBES {
                        break;
                    }
                    cubes.extend(prod_esop);
                    blk_ccx += 1;
                    p += 1;
                    if live_cnt == 0 && blk_ccx >= 2 {
                        let end_x_par: Vec<usize> = sc
                            .x_list
                            .iter()
                            .copied()
                            .filter(|&xq| sc.local_x[xq])
                            .collect();
                        checkpoints.push(Checkpoint {
                            end_idx: head_idx + p,
                            cubes_len: cubes.len(),
                            blk_ccx,
                            tmps_len: tmps_pool.len(),
                            prefix_ops_len: prefix_ops.len(),
                            hmr_bits_len: hmr_bits.len(),
                            end_x_par,
                        });
                    }
                }
            }
            K::CX => {
                let a = op.q_control1.0 as usize;
                let t = op.q_target.0 as usize;
                if a == t || Some(a) == t_main {
                    break;
                }
                // Check if CX(a -> t) is a clean local_tmp pre-load (CX(a->t); CCX(u,v->t)) FIRST,
                // otherwise if untouched by ESOP and part of HOLD_V3 loan-clear (or t_main already set),
                // hoist into prefix_ops!
                let is_fresh_tmp_preload = sc.get_role(t) == 0
                    && wp.target_was_zero
                    && (sc.seen[t] != sc.stamp || !sc.x_touched[t])
                    && Some(t) != t_main
                    && next_is_clean_tmp_ccx(buf, p, d, t);
                if !is_fresh_tmp_preload
                    && sc.seen[a] != sc.stamp
                    && sc.seen[t] != sc.stamp
                    && (t_main.is_some() || is_followed_by_swap(buf, p, d, t))
                {
                    prefix_ops.push(op);
                    sc.in_prefix[a] = sc.stamp;
                    sc.in_prefix[t] = sc.stamp;
                    p += 1;
                    continue;
                }
                sc.touch(a, p);
                sc.touch(t, p);
                if sc.role[a] == 2 && !sc.live_tmp[a] {
                    break;
                }
                let esop_a: Vec<Vec<(usize, bool)>> = if sc.role[a] == 2 {
                    sc.local_expr[a].clone()
                } else {
                    if sc.role[a] == 0 {
                        n_inputs += 1;
                        if n_inputs > MAX_VARS {
                            break;
                        }
                        sc.role[a] = 1;
                    }
                    vec![vec![(a, sc.local_x[a])]]
                };
                if is_fresh_tmp_preload {
                    sc.role[t] = 2;
                    tmps_pool.push(t);
                    sc.local_z[t] = false;
                    sc.live_tmp[t] = true;
                    live_cnt += 1;
                    sc.tmp_has_ccx[t] = false;
                    sc.tmp_x_off[t] = false;
                    sc.tmp_cx_off[t].clear();
                    sc.tmp_cx_off[t].push((a, sc.wire_ver[a]));
                    sc.local_expr[t] = esop_a;
                    sc.wire_ver[t] = sc.wire_ver[t].wrapping_add(1);
                    p += 1;
                    continue;
                }
                if sc.role[t] == 2 {
                    // Linear CX(a -> t) on a local_tmp (e.g. Gidney carry / MUX uncompute!)
                    if !sc.live_tmp[t] {
                        if !sc.local_z[t] {
                            break;
                        }
                        sc.local_z[t] = false;
                        sc.live_tmp[t] = true;
                        live_cnt += 1;
                        sc.tmp_has_ccx[t] = false;
                        sc.tmp_x_off[t] = false;
                        sc.tmp_cx_off[t].clear();
                        sc.tmp_cx_off[t].push((a, sc.wire_ver[a]));
                        sc.local_expr[t] = esop_a;
                    } else {
                        let key = (a, sc.wire_ver[a]);
                        if let Some(pos) = sc.tmp_cx_off[t].iter().position(|&x| x == key) {
                            sc.tmp_cx_off[t].swap_remove(pos);
                        } else {
                            sc.tmp_cx_off[t].push(key);
                        }
                        if !esop_xor(&mut sc.local_expr[t], &esop_a) {
                            break;
                        }
                        if !sc.tmp_has_ccx[t] && !sc.tmp_x_off[t] && sc.tmp_cx_off[t].is_empty() {
                            sc.live_tmp[t] = false;
                            sc.local_z[t] = true;
                            live_cnt -= 1;
                        }
                    }
                    sc.wire_ver[t] = sc.wire_ver[t].wrapping_add(1);
                    p += 1;
                    continue;
                }
                if t_main.is_none() {
                    if sc.role[t] != 0 || sc.x_touched[t] {
                        break;
                    }
                    sc.role[t] = 3;
                    t_main = Some(t);
                } else if t_main != Some(t) {
                    break;
                }
                if cubes.len() + esop_a.len() > MAX_CUBES {
                    break;
                }
                cubes.extend(esop_a);
                p += 1;
                if live_cnt == 0 && blk_ccx >= 2 {
                    let end_x_par: Vec<usize> = sc
                        .x_list
                        .iter()
                        .copied()
                        .filter(|&xq| sc.local_x[xq])
                        .collect();
                    checkpoints.push(Checkpoint {
                        end_idx: head_idx + p,
                        cubes_len: cubes.len(),
                        blk_ccx,
                        tmps_len: tmps_pool.len(),
                        prefix_ops_len: prefix_ops.len(),
                        hmr_bits_len: hmr_bits.len(),
                        end_x_par,
                    });
                }
            }
            K::Hmr => {
                let t = op.q_target.0 as usize;
                let m = op.c_target;
                if m == NO_BIT
                    || sc.get_role(t) != 2
                    || !sc.live_tmp[t]
                    || !sc.tmp_has_ccx[t]
                    || sc.tmp_x_off[t]
                    || !sc.tmp_cx_off[t].is_empty()
                {
                    break;
                }
                if p + 1 >= blen {
                    break;
                }
                let wnext = buf[p + 1];
                if wnext.depth != d || wnext.op.kind != K::CZ || wnext.op.c_condition != m {
                    break;
                }
                // Verify CZ operands EXACTLY match tmp_origin[t] and neither operand changed since CCX!
                let ca = wnext.op.q_control1.0 as usize;
                let cb = wnext.op.q_target.0 as usize;
                let oa = sc.origin_a[t];
                let ob = sc.origin_b[t];
                let pair_ok = (ca == oa && cb == ob) || (ca == ob && cb == oa);
                if !pair_ok
                    || sc.wire_ver[oa] != sc.origin_va[t]
                    || sc.wire_ver[ob] != sc.origin_vb[t]
                {
                    break;
                }
                sc.live_tmp[t] = false;
                sc.local_z[t] = true;
                sc.tmp_has_ccx[t] = false;
                sc.tmp_x_off[t] = false;
                sc.tmp_cx_off[t].clear();
                sc.local_expr[t].clear();
                sc.wire_ver[t] = sc.wire_ver[t].wrapping_add(1);
                live_cnt -= 1;
                if !hmr_bits.contains(&m) {
                    hmr_bits.push(m);
                }
                p += 2;
                if live_cnt == 0 && t_main.is_some() && blk_ccx >= 2 {
                    let end_x_par: Vec<usize> = sc
                        .x_list
                        .iter()
                        .copied()
                        .filter(|&xq| sc.local_x[xq])
                        .collect();
                    checkpoints.push(Checkpoint {
                        end_idx: head_idx + p,
                        cubes_len: cubes.len(),
                        blk_ccx,
                        tmps_len: tmps_pool.len(),
                        prefix_ops_len: prefix_ops.len(),
                        hmr_bits_len: hmr_bits.len(),
                        end_x_par,
                    });
                }
            }
            K::Swap => {
                // Hoist untouched clean-scratch relocation Swaps (from HOLD_V3) to block start!
                // If neither a nor b has been touched by any non-prefix op in [start..p), Swap(a, b)
                // commutes unconditionally past all earlier non-prefix ops in the block.
                let a = op.q_control1.0 as usize;
                let b = op.q_target.0 as usize;
                if a == b || sc.seen[a] == sc.stamp || sc.seen[b] == sc.stamp {
                    break;
                }
                prefix_ops.push(op);
                sc.in_prefix[a] = sc.stamp;
                sc.in_prefix[b] = sc.stamp;
                p += 1;
            }
            _ => break,
        }
    }

    let t_main = t_main?;
    if checkpoints.is_empty() {
        return None;
    }

    // Evaluate the longest checkpoint first, plus up to 2 earlier checkpoints if helpful,
    // picking the checkpoint with maximum strict CCX savings!
    let mut best_block: Option<EsopBlock> = None;
    let mut best_save = 0usize;
    let nc = checkpoints.len();
    let cand_indices: Vec<usize> = if nc <= 3 {
        (0..nc).rev().collect()
    } else {
        vec![nc - 1, nc - 2, nc / 2]
    };

    for ci in cand_indices {
        let cp = &checkpoints[ci];
        if cp.blk_ccx <= best_save {
            continue;
        }
        let sub_cubes = &cubes[..cp.cubes_len];
        let mut avail_tmps: Vec<usize> = tmps_pool[..cp.tmps_len].to_vec();
        // Borrow up to MAX_IDLE_BORROW proved-clean idle wires from z_head at +0 Q, +0 bits!
        // Only borrow when the original block already wrote an Hmr bit (verified dead at block.end)
        // and only pick wires that are used in the stream (never growing distinct qubit width on
        // sparse circuits), proved |0> at head_idx, untouched in [start..p), and not in prefix_ops!
        if cp.hmr_bits_len > 0 {
            let pops = &prefix_ops[..cp.prefix_ops_len];
            let cp_len = (cp.end_idx - head_idx) as u16;
            let mut borrowed = 0usize;
            for q in 0..z_head.len() {
                if qubit_used[q]
                    && z_head[q]
                    && (sc.seen[q] != sc.stamp || sc.first_seen_p[q] >= cp_len)
                    && !pops.iter().any(|po| op_touches(po, q))
                {
                    avail_tmps.push(q);
                    borrowed += 1;
                    if borrowed >= MAX_IDLE_BORROW {
                        break;
                    }
                }
            }
        }
        let Some((opt_ccx, plan)) = plan_esop(sub_cubes, false, avail_tmps.len(), 0) else {
            continue;
        };
        if opt_ccx < cp.blk_ccx {
            let save = cp.blk_ccx - opt_ccx;
            if save > best_save {
                best_save = save;
                let mut end_x = cp.end_x_par.clone();
                end_x.sort_unstable();
                best_block = Some(EsopBlock {
                    start: head_idx as u32,
                    end: cp.end_idx as u32,
                    t_main,
                    tmps: avail_tmps,
                    prefix_ops: prefix_ops[..cp.prefix_ops_len].to_vec(),
                    plan,
                    end_x,
                    hmr_bits: hmr_bits[..cp.hmr_bits_len].to_vec(),
                    orig_ccx: cp.blk_ccx,
                    opt_ccx,
                });
            }
        }
    }

    best_block
}

#[inline]
fn read_bit(op: &Op, live: &mut [bool]) {
    let mut mark = |b: BitId| {
        if b != NO_BIT && (b.0 as usize) < live.len() {
            live[b.0 as usize] = true;
        }
    };
    mark(op.c_condition);
    if matches!(op.kind, K::BitInvert | K::AppendToRegister) {
        mark(op.c_target);
    }
}

#[inline]
fn write_bit_kill(op: &Op, live: &mut [bool]) {
    if op.c_condition != NO_BIT {
        return;
    }
    if matches!(op.kind, K::Hmr | K::BitStore0 | K::BitStore1)
        && op.c_target != NO_BIT
        && (op.c_target.0 as usize) < live.len()
    {
        live[op.c_target.0 as usize] = false;
    }
}

pub fn run_chunks(chunks: Chunks, pool: &Pool) -> (Chunks, String) {
    let t0 = Instant::now();
    let n_total = chunks.n as usize;
    if n_total < 4 {
        return (chunks, "esop_fold: skipped (tiny)".to_string());
    }

    // Pass 1: global qubit/bit counts + Register/AppendToRegister scan (inputs start dirty!)
    let mut nq = 0usize;
    let mut nb = 0usize;
    for op in chunks.iter() {
        for q in [op.q_target, op.q_control1, op.q_control2] {
            if q != NO_QUBIT {
                nq = nq.max(q.0 as usize + 1);
            }
        }
        for b in [op.c_target, op.c_condition] {
            if b != NO_BIT {
                nb = nb.max(b.0 as usize + 1);
            }
        }
    }
    let mut is_reg_q = vec![false; nq];
    let mut qubit_used = vec![false; nq];
    for op in chunks.iter() {
        for q in [op.q_target, op.q_control1, op.q_control2] {
            if q != NO_QUBIT {
                qubit_used[q.0 as usize] = true;
            }
        }
        if matches!(op.kind, K::Register | K::AppendToRegister) && op.q_target != NO_QUBIT {
            is_reg_q[op.q_target.0 as usize] = true;
        }
    }

    // Pass 2: forward streaming sliding-window ESOP block finder with frame-exact z_stack
    // (z_cur at back of sliding window for target_was_zero; z_head at front for idle clean borrows!)
    let mut z_cur: Vec<bool> = is_reg_q.iter().map(|&r| !r).collect();
    let mut z_stack: Vec<Vec<bool>> = Vec::new();
    let mut z_head: Vec<bool> = z_cur.clone();
    let mut z_head_stack: Vec<Vec<bool>> = Vec::new();
    let mut depth: u16 = 0;

    #[inline]
    fn advance_z_head(op: &Op, z: &mut [bool], z_stack: &mut Vec<Vec<bool>>) {
        match op.kind {
            K::PushCondition => z_stack.push(z.to_vec()),
            K::PopCondition => {
                if let Some(prev) = z_stack.pop() {
                    for q in 0..z.len() {
                        z[q] = prev[q] && z[q];
                    }
                }
            }
            K::X | K::CX | K::CCX => {
                z[op.q_target.0 as usize] = false;
            }
            K::Swap => {
                let a = op.q_control1.0 as usize;
                let b = op.q_target.0 as usize;
                if op.c_condition == NO_BIT {
                    z.swap(a, b);
                } else if !z[a] || !z[b] {
                    z[a] = false;
                    z[b] = false;
                }
            }
            K::Hmr | K::R => {
                if op.c_condition == NO_BIT && op.q_target != NO_QUBIT {
                    z[op.q_target.0 as usize] = true;
                }
            }
            _ => {}
        }
    }

    let mut buf: VecDeque<WinOp> = VecDeque::with_capacity(LA + 4);
    let mut head_idx = 0usize;
    let mut skip_until = 0usize;
    let mut sc = ScanScratch::new(nq);
    let mut cand_blocks: Vec<EsopBlock> = Vec::new();

    for op in chunks.iter() {
        let mut target_was_zero = false;
        match op.kind {
            K::PushCondition => {
                depth = depth.saturating_add(1);
                z_stack.push(z_cur.clone());
            }
            K::PopCondition => {
                depth = depth.saturating_sub(1);
                if let Some(prev) = z_stack.pop() {
                    for q in 0..nq {
                        z_cur[q] = prev[q] && z_cur[q];
                    }
                }
            }
            K::X | K::CX | K::CCX => {
                let t = op.q_target.0 as usize;
                target_was_zero = z_cur[t];
                z_cur[t] = false;
            }
            K::Swap => {
                let a = op.q_control1.0 as usize;
                let b = op.q_target.0 as usize;
                if op.c_condition == NO_BIT {
                    z_cur.swap(a, b);
                } else if !z_cur[a] || !z_cur[b] {
                    z_cur[a] = false;
                    z_cur[b] = false;
                }
            }
            K::Hmr | K::R => {
                if op.c_condition == NO_BIT && op.q_target != NO_QUBIT {
                    z_cur[op.q_target.0 as usize] = true;
                }
            }
            _ => {}
        }

        buf.push_back(WinOp {
            op,
            depth,
            target_was_zero,
        });

        while buf.len() >= LA {
            if head_idx >= skip_until {
                if let Some(blk) = try_match_block(&buf, head_idx, &z_head, &qubit_used, &mut sc) {
                    skip_until = blk.end as usize;
                    cand_blocks.push(blk);
                }
            }
            let popped = buf.pop_front().unwrap();
            advance_z_head(&popped.op, &mut z_head, &mut z_head_stack);
            head_idx += 1;
        }
    }
    while !buf.is_empty() {
        if head_idx >= skip_until {
            if let Some(blk) = try_match_block(&buf, head_idx, &z_head, &qubit_used, &mut sc) {
                skip_until = blk.end as usize;
                cand_blocks.push(blk);
            }
        }
        let popped = buf.pop_front().unwrap();
        advance_z_head(&popped.op, &mut z_head, &mut z_head_stack);
        head_idx += 1;
    }

    if cand_blocks.is_empty() {
        let log = format!(
            "esop_fold: blocks=0 saved_T=0 wall_s={:.1}",
            t0.elapsed().as_secs_f64()
        );
        return (chunks, log);
    }

    // Pass 3: backward classical-bit liveness filter (every Hmr bit overwritten inside a rewritten
    // block MUST be dead at block.end!). Only unconditional writes at frame depth 0 kill liveness!
    let mut keep = vec![true; cand_blocks.len()];
    let mut live_bit = vec![false; nb];
    let mut rev_depth = 0usize;
    let mut bi = cand_blocks.len();
    let mut idx = n_total;
    for chunk in chunks.v.iter().rev() {
        for &op in chunk.iter().rev() {
            // Check blocks ending at `idx` (right before op at `idx`, i.e., after op at `idx - 1`)
            while bi > 0 && cand_blocks[bi - 1].end as usize == idx {
                bi -= 1;
                let blk = &cand_blocks[bi];
                if blk
                    .hmr_bits
                    .iter()
                    .any(|&b| (b.0 as usize) < nb && live_bit[b.0 as usize])
                {
                    keep[bi] = false;
                }
            }
            // Update liveness across `op` (backward: kill write only at rev_depth==0, then add reads)
            if op.kind == K::PopCondition {
                rev_depth += 1;
            } else if op.kind == K::PushCondition {
                rev_depth = rev_depth.saturating_sub(1);
                read_bit(&op, &mut live_bit);
            } else {
                if rev_depth == 0 {
                    write_bit_kill(&op, &mut live_bit);
                }
                read_bit(&op, &mut live_bit);
            }
            idx -= 1;
        }
    }
    while bi > 0 && cand_blocks[bi - 1].end as usize == 0 {
        bi -= 1;
    }

    let accepted: Vec<EsopBlock> = cand_blocks
        .into_iter()
        .zip(keep)
        .filter_map(|(b, k)| if k { Some(b) } else { None })
        .collect();

    if accepted.is_empty() {
        let log = format!(
            "esop_fold: blocks=0 (all bit-live rejected) saved_T=0 wall_s={:.1}",
            t0.elapsed().as_secs_f64()
        );
        return (chunks, log);
    }

    // Pass 4: streaming rewrite via Drain + ChunkOut
    let mut out = ChunkOut::new(pool.clone());
    let mut ai = 0usize;
    let mut cur_idx = 0usize;
    let mut total_orig = 0usize;
    let mut total_opt = 0usize;
    let mut tmp_emit: Vec<Op> = Vec::with_capacity(256);

    for op in Drain::new(chunks, pool.clone()) {
        if ai < accepted.len() {
            let blk = &accepted[ai];
            let st = blk.start as usize;
            let en = blk.end as usize;
            if cur_idx == st {
                tmp_emit.clear();
                for &po in &blk.prefix_ops {
                    tmp_emit.push(po);
                }
                let m_use = blk.hmr_bits.first().copied().unwrap_or(NO_BIT);
                let emitted_ccx = emit_plan(
                    &blk.plan,
                    None,
                    &blk.tmps,
                    m_use,
                    blk.t_main,
                    &mut tmp_emit,
                );
                assert_eq!(
                    emitted_ccx, blk.opt_ccx,
                    "esop_fold emitted_ccx mismatch at [{st}..{en})"
                );
                for &xq in &blk.end_x {
                    tmp_emit.push(mk_x(xq));
                }
                for &eo in &tmp_emit {
                    out.push(eo);
                }
                total_orig += blk.orig_ccx;
                total_opt += blk.opt_ccx;
                cur_idx += 1;
                if cur_idx == en {
                    ai += 1;
                }
                continue;
            } else if cur_idx > st && cur_idx < en {
                cur_idx += 1;
                if cur_idx == en {
                    ai += 1;
                }
                continue;
            }
        }
        out.push(op);
        cur_idx += 1;
    }

    let saved = total_orig.saturating_sub(total_opt);
    let out_chunks = out.finish();
    let log = format!(
        "esop_fold: blocks={} orig_T={} opt_T={} saved_T=-{} ops={}->{} wall_s={:.1}",
        accepted.len(),
        total_orig,
        total_opt,
        saved,
        n_total,
        out_chunks.n,
        t0.elapsed().as_secs_f64()
    );
    (out_chunks, log)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::RegisterId;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
        fn range(&mut self, lo: usize, hi: usize) -> usize {
            lo + (self.next() as usize % (hi - lo))
        }
        fn pct(&mut self, p: u64) -> bool {
            (self.next() % 100) < p
        }
    }

    /// Exhaustive exact quantum basis + phase simulator for small `n_q <= 10` circuits with
    /// deterministic + measurement (`Hmr`) trajectories (checks ALL measurement outcomes!).
    /// Returns for every initial basis state `x in 0..(1<<n_q)` the exact `(final_state, phase_sign)`
    /// across ALL non-zero measurement outcome branches (verifying phase is IDENTICAL across all
    /// branches, i.e., zero measurement-dependent phase garbage!).
    fn eval_exact_all_branches(ops: &[Op], n_init: usize) -> Vec<(usize, i8)> {
        let states: Vec<usize> = (0..(1usize << n_init)).collect();
        eval_exact_states(ops, &states)
    }

    fn eval_exact_states(ops: &[Op], states: &[usize]) -> Vec<(usize, i8)> {
        let mut results = Vec::with_capacity(states.len());
        for &init in states {
            // DFS over measurement outcomes (for Hmr, branch on m=0 and m=1)
            let mut stack: Vec<(usize, usize, i8, u64, u32)> = vec![(0, init, 1i8, 0u64, 0u32)];
            let mut expected: Option<(usize, i8)> = None;
            while let Some((pc, mut state, mut phase, cbits, mut cond_mask)) = stack.pop() {
                if pc == ops.len() {
                    if let Some(exp) = expected {
                        assert_eq!(
                            (state, phase),
                            exp,
                            "measurement-dependent state/phase error for init={init:#b}: got ({state:#b}, {phase}) vs ({:#b}, {})",
                            exp.0,
                            exp.1
                        );
                    } else {
                        expected = Some((state, phase));
                    }
                    continue;
                }
                let op = ops[pc];
                let active = cond_mask == 0
                    && (op.c_condition == NO_BIT || ((cbits >> op.c_condition.0) & 1) == 1);
                match op.kind {
                    K::PushCondition => {
                        let b = (cbits >> op.c_target.0) & 1;
                        if b == 0 {
                            cond_mask += 1;
                        }
                        stack.push((pc + 1, state, phase, cbits, cond_mask));
                    }
                    K::PopCondition => {
                        // In tests we only push 1 level or track exact stack; handled below if needed
                        let _ = cond_mask;
                        panic!("use eval_exact_with_frames for PushCondition");
                    }
                    K::Register | K::AppendToRegister => {
                        stack.push((pc + 1, state, phase, cbits, cond_mask));
                    }
                    _ if !active => {
                        stack.push((pc + 1, state, phase, cbits, cond_mask));
                    }
                    K::X => {
                        state ^= 1usize << op.q_target.0;
                        stack.push((pc + 1, state, phase, cbits, cond_mask));
                    }
                    K::CX => {
                        if ((state >> op.q_control1.0) & 1) == 1 {
                            state ^= 1usize << op.q_target.0;
                        }
                        stack.push((pc + 1, state, phase, cbits, cond_mask));
                    }
                    K::CCX => {
                        if ((state >> op.q_control1.0) & 1) == 1
                            && ((state >> op.q_control2.0) & 1) == 1
                        {
                            state ^= 1usize << op.q_target.0;
                        }
                        stack.push((pc + 1, state, phase, cbits, cond_mask));
                    }
                    K::CZ => {
                        if ((state >> op.q_control1.0) & 1) == 1
                            && ((state >> op.q_target.0) & 1) == 1
                        {
                            phase = -phase;
                        }
                        stack.push((pc + 1, state, phase, cbits, cond_mask));
                    }
                    K::Swap => {
                        let a = op.q_control1.0 as usize;
                        let b = op.q_target.0 as usize;
                        let ba = (state >> a) & 1;
                        let bb = (state >> b) & 1;
                        if ba != bb {
                            state ^= (1usize << a) | (1usize << b);
                        }
                        stack.push((pc + 1, state, phase, cbits, cond_mask));
                    }
                    K::Z => {
                        if ((state >> op.q_target.0) & 1) == 1 {
                            phase = -phase;
                        }
                        stack.push((pc + 1, state, phase, cbits, cond_mask));
                    }
                    K::Hmr => {
                        let q = op.q_target.0 as usize;
                        let bit_val = (state >> q) & 1;
                        let new_state = state & !(1usize << q);
                        let m_bit = op.c_target.0 as usize;
                        // Branch m = 0: phase *= +1
                        let c0 = cbits & !(1u64 << m_bit);
                        stack.push((pc + 1, new_state, phase, c0, cond_mask));
                        // Branch m = 1: phase *= (-1)^{bit_val}
                        let c1 = cbits | (1u64 << m_bit);
                        let p1 = if bit_val == 1 { -phase } else { phase };
                        stack.push((pc + 1, new_state, p1, c1, cond_mask));
                    }
                    other => panic!("unexpected op in test sim: {other:?}"),
                }
            }
            results.push(expected.unwrap());
        }
        results
    }

    fn mk_reg(q: usize) -> Op {
        let mut o = Op::empty();
        o.kind = K::Register;
        o.q_target = QubitId(q as u64);
        o.r_target = RegisterId(0);
        o
    }

    fn run_esop_vec(ops: Vec<Op>) -> (Vec<Op>, String) {
        let pool = Pool::default();
        let (out, log) = run_chunks(Chunks::from_vec(ops), &pool);
        (out.into_vec(0), log)
    }

    #[test]
    fn esop_fold_mux3_and_deg4_exact() {
        // Test MUX3: t ^= P * (!a) * b ^ P * (!b) * c (4 T -> 2 T!)
        // Inputs: q0=P, q1=a, q2=b, q3=c, q4=t; clean scratch: q5=tmp
        let mut ops = vec![mk_reg(0), mk_reg(1), mk_reg(2), mk_reg(3), mk_reg(4)];
        ops.push(mk_x(1)); // !a
        ops.push(mk_ccx(0, 1, 5)); // tmp = P*(!a)
        ops.push(mk_ccx(5, 2, 4)); // t ^= P*(!a)*b
        ops.push(mk_hmr(5, BitId(0)));
        ops.push(mk_cz_cond(0, 1, BitId(0)));
        ops.push(mk_x(1)); // restore a
        ops.push(mk_x(2)); // !b
        ops.push(mk_ccx(0, 2, 5)); // tmp = P*(!b)
        ops.push(mk_ccx(5, 3, 4)); // t ^= P*(!b)*c
        ops.push(mk_hmr(5, BitId(0)));
        ops.push(mk_cz_cond(0, 2, BitId(0)));
        ops.push(mk_x(2)); // restore b

        let (opt, log) = run_esop_vec(ops.clone());
        let orig_t = ops.iter().filter(|o| o.kind == K::CCX).count();
        let opt_t = opt.iter().filter(|o| o.kind == K::CCX).count();
        assert_eq!(orig_t, 4);
        assert_eq!(opt_t, 2, "MUX3 should fold 4 -> 2 T: {log}");

        // Exhaustive check over all 2^5 = 32 input states (q5 starts at 0)
        let ref_all = eval_exact_all_branches(&ops, 5);
        let opt_all = eval_exact_all_branches(&opt, 5);
        for x in 0..32 {
            assert_eq!(opt_all[x], ref_all[x], "mismatch at input state {x:#b}");
        }
    }

    #[test]
    fn esop_fold_deg4_absorption_with_trailing_x_exact() {
        // Pattern A: t ^= P*a*b*c ^ P*a*b (with X(a) NOT undone at end!) -> P*a*b*(!c) (5 T -> 3 T!)
        // Inputs: q0=P, q1=a, q2=b, q3=c, q4=t; clean scratch: q5, q6
        let mut ops = vec![mk_reg(0), mk_reg(1), mk_reg(2), mk_reg(3), mk_reg(4)];
        ops.push(mk_ccx(0, 1, 5)); // tmp1 = P*a
        ops.push(mk_ccx(5, 2, 6)); // tmp2 = P*a*b
        ops.push(mk_ccx(6, 3, 4)); // t ^= P*a*b*c
        ops.push(mk_hmr(6, BitId(0)));
        ops.push(mk_cz_cond(5, 2, BitId(0)));
        ops.push(mk_hmr(5, BitId(0)));
        ops.push(mk_cz_cond(0, 1, BitId(0)));
        ops.push(mk_x(1)); // a -> !a (left flipped at end!)
        ops.push(mk_ccx(0, 2, 5)); // tmp1 = P*b
        ops.push(mk_cx(5, 4)); // t ^= P*b
        ops.push(mk_ccx(5, 1, 4)); // t ^= P*b*(!a) -> net P*a*b
        ops.push(mk_hmr(5, BitId(0)));
        ops.push(mk_cz_cond(0, 2, BitId(0)));

        let (opt, log) = run_esop_vec(ops.clone());
        let opt_t = opt.iter().filter(|o| o.kind == K::CCX).count();
        assert_eq!(opt_t, 3, "DEG4 absorption should fold 5 -> 3 T: {log}");

        let ref_all = eval_exact_all_branches(&ops, 5);
        let opt_all = eval_exact_all_branches(&opt, 5);
        for x in 0..32 {
            assert_eq!(opt_all[x], ref_all[x], "mismatch at input state {x:#b}");
        }
    }

    #[test]
    fn esop_fold_live_bit_rejected() {
        // Same MUX3 block, but BitId(0) is read AFTER the block -> MUST NOT rewrite!
        let mut ops = vec![mk_reg(0), mk_reg(1), mk_reg(2), mk_reg(3), mk_reg(4)];
        ops.push(mk_x(1));
        ops.push(mk_ccx(0, 1, 5));
        ops.push(mk_ccx(5, 2, 4));
        ops.push(mk_hmr(5, BitId(0)));
        ops.push(mk_cz_cond(0, 1, BitId(0)));
        ops.push(mk_x(1));
        ops.push(mk_x(2));
        ops.push(mk_ccx(0, 2, 5));
        ops.push(mk_ccx(5, 3, 4));
        ops.push(mk_hmr(5, BitId(0)));
        ops.push(mk_cz_cond(0, 2, BitId(0)));
        ops.push(mk_x(2));
        // Read BitId(0) after block!
        let mut z = Op::empty();
        z.kind = K::Z;
        z.q_target = QubitId(0);
        z.c_condition = BitId(0);
        ops.push(z);

        let (opt, _log) = run_esop_vec(ops.clone());
        assert_eq!(opt.len(), ops.len(), "live Hmr bit must reject rewrite");
    }

    #[test]
    fn esop_fold_randomized_exact_200_trials() {
        let mut rng = Rng(0xE50F_01D6);
        let mut total_orig = 0usize;
        let mut total_opt = 0usize;
        let mut wins = 0usize;

        for trial in 0..200 {
            let n_in = rng.range(4, 7); // q0..q_{n_in-1} inputs, q_{n_in} = t_main, q_{n_in+1..n_in+4} clean tmps
            let t_main = n_in;
            let n_tmps = 3usize;
            let _ = n_tmps;
            let mut ops: Vec<Op> = (0..=t_main).map(mk_reg).collect();

            let n_terms = rng.range(3, 8);
            for _ in 0..n_terms {
                // Randomly flip 0..2 input wires
                for _ in 0..rng.range(0, 3) {
                    let q = rng.range(0, n_in);
                    ops.push(mk_x(q));
                }
                let deg = rng.range(2, 5.min(n_in) + 1);
                let mut chosen: Vec<usize> = (0..n_in).collect();
                for j in 0..deg {
                    let sw = rng.range(j, n_in);
                    chosen.swap(j, sw);
                }
                chosen.truncate(deg);
                if deg == 2 {
                    ops.push(mk_ccx(chosen[0], chosen[1], t_main));
                } else {
                    // Build clean MBU prefix chain using tmps[0..deg-2]
                    ops.push(mk_ccx(chosen[0], chosen[1], t_main + 1));
                    for k in 1..(deg - 2) {
                        ops.push(mk_ccx(t_main + k, chosen[k + 1], t_main + 1 + k));
                    }
                    // Maybe also CX intermediate tmp to t_main!
                    if rng.pct(35) {
                        ops.push(mk_cx(t_main + deg - 2, t_main));
                    }
                    ops.push(mk_ccx(t_main + deg - 2, chosen[deg - 1], t_main));
                    for k in (1..(deg - 2)).rev() {
                        ops.push(mk_hmr(t_main + 1 + k, BitId(0)));
                        ops.push(mk_cz_cond(t_main + k, chosen[k + 1], BitId(0)));
                    }
                    ops.push(mk_hmr(t_main + 1, BitId(0)));
                    ops.push(mk_cz_cond(chosen[0], chosen[1], BitId(0)));
                }
            }
            // Also occasionally emit an X(t_main) or CX(input -> t_main)
            if rng.pct(30) {
                ops.push(mk_x(t_main));
            }
            if rng.pct(30) {
                ops.push(mk_cx(rng.range(0, n_in), t_main));
            }

            let orig_t = ops.iter().filter(|o| o.kind == K::CCX).count();
            let (opt, _log) = run_esop_vec(ops.clone());
            let opt_t = opt.iter().filter(|o| o.kind == K::CCX).count();
            assert!(opt_t <= orig_t);
            total_orig += orig_t;
            total_opt += opt_t;
            if opt_t < orig_t {
                wins += 1;
                // Exhaustive exact verification over all 2^(n_in+1) valid input states (tmps=0)!
                let ref_all = eval_exact_all_branches(&ops, n_in + 1);
                let opt_all = eval_exact_all_branches(&opt, n_in + 1);
                for x in 0..(1usize << (n_in + 1)) {
                    assert_eq!(
                        opt_all[x], ref_all[x],
                        "trial {trial}: mismatch at state {x:#b}"
                    );
                }
            }
        }
        assert!(wins >= 80, "expected >= 80 active wins out of 200 trials, got {wins}");
        eprintln!("esop_fold_randomized_exact_200_trials: wins={wins}/200 orig_T={total_orig} -> opt_T={total_opt} (-{} T)", total_orig - total_opt);
    }

    #[test]
    fn esop_fold_prefix_swap_hoisting_exact() {
        // Test hoisting an untouched clean-scratch relocation Swap(q6, q7) right inside a DEG4 block!
        // q0..q3 = inputs, q4 = t_main, q5 = clean tmp1, q6 = dirty input (reg!), q7 = clean scratch!
        // Swap(q6, q7) moves q6's dirty value into q7 and brings clean |0> into q6 so q6 can act as tmp2!
        let mut ops = vec![mk_reg(0), mk_reg(1), mk_reg(2), mk_reg(3), mk_reg(4), mk_reg(6)];
        ops.push(mk_ccx(0, 1, 5)); // tmp1 = q0*q1
        ops.push(mk_swap(6, 7)); // untouched clean-scratch relocation! q6 is now |0>, q7 holds old q6!
        ops.push(mk_ccx(5, 2, 6)); // tmp2 = q0*q1*q2
        ops.push(mk_ccx(6, 3, 4)); // t ^= q0*q1*q2*q3
        ops.push(mk_hmr(6, BitId(0)));
        ops.push(mk_cz_cond(5, 2, BitId(0)));
        ops.push(mk_hmr(5, BitId(0)));
        ops.push(mk_cz_cond(0, 1, BitId(0)));
        ops.push(mk_x(1)); // flip q1
        ops.push(mk_ccx(0, 2, 5)); // tmp1 = q0*q2
        ops.push(mk_cx(5, 4)); // t ^= q0*q2
        ops.push(mk_ccx(5, 1, 4)); // t ^= q0*q2*(!q1) -> net q0*q1*q2
        ops.push(mk_hmr(5, BitId(0)));
        ops.push(mk_cz_cond(0, 2, BitId(0)));

        let (opt, log) = run_esop_vec(ops.clone());
        let opt_t = opt.iter().filter(|o| o.kind == K::CCX).count();
        assert_eq!(opt_t, 3, "prefix-swap hoisted DEG4 should fold 5 -> 3 T: {log}");

        // Exhaustive check over all 2^6 = 64 valid states of {q0..q4, q6} (with q5=0, q7=0!)
        let states: Vec<usize> = (0..64usize)
            .map(|mask| (mask & 31) | (((mask >> 5) & 1) << 6))
            .collect();
        let ref_all = eval_exact_states(&ops, &states);
        let opt_all = eval_exact_states(&opt, &states);
        for (i, &x) in states.iter().enumerate() {
            assert_eq!(opt_all[i], ref_all[i], "swap-hoist mismatch at state {x:#b}");
        }
    }

    #[test]
    fn esop_fold_dag_shannon_mux_3bit_cmp_exact() {
        // Real Wave 12 3-bit comparator block [44257..44279]:
        //   t ^= P * (a*b*c ^ a*(!b)*v ^ (!a)*u*v)
        // Builder: 8 T; turbo_v6 (top-down prefix): 6 T; turbo_v7 (DAG_FOLD ShannonMux + idle clean wire): 4 T!!
        // q0=P, q1=a, q2=b, q3=c, q4=u, q5=v, q6=t_main (7 reg wires);
        // q7, q8 = block's own clean tmps; q9 = idle clean wire used later in circuit (+0 Q!)
        let mut ops = vec![
            mk_reg(0), mk_reg(1), mk_reg(2), mk_reg(3), mk_reg(4), mk_reg(5), mk_reg(6),
        ];
        // Term 1: P * b * a * c (3 T)
        ops.push(mk_ccx(0, 2, 7));
        ops.push(mk_ccx(7, 1, 8));
        ops.push(mk_ccx(8, 3, 6));
        ops.push(mk_hmr(8, BitId(0)));
        ops.push(mk_cz_cond(7, 1, BitId(0)));
        ops.push(mk_hmr(7, BitId(0)));
        ops.push(mk_cz_cond(0, 2, BitId(0)));
        // Term 2: P * v * a * (!b) (3 T)
        ops.push(mk_x(2));
        ops.push(mk_ccx(0, 5, 8));
        ops.push(mk_ccx(8, 1, 7));
        ops.push(mk_ccx(7, 2, 6));
        ops.push(mk_hmr(7, BitId(0)));
        ops.push(mk_cz_cond(8, 1, BitId(0)));
        // Term 3: P * v * u * (!a) (2 T)
        ops.push(mk_x(1));
        ops.push(mk_ccx(8, 4, 7));
        ops.push(mk_ccx(7, 1, 6));
        ops.push(mk_hmr(7, BitId(0)));
        ops.push(mk_cz_cond(8, 4, BitId(0)));
        ops.push(mk_hmr(8, BitId(0)));
        ops.push(mk_cz_cond(0, 5, BitId(0)));
        ops.push(mk_x(1));
        ops.push(mk_x(2));
        // Make q9 exist in the stream (already allocated elsewhere in circuit -> idle clean wire!)
        ops.push(mk_x(9));
        ops.push(mk_x(9));

        let orig_t = ops.iter().filter(|o| o.kind == K::CCX).count();
        assert_eq!(orig_t, 8);
        let (opt, log) = run_esop_vec(ops.clone());
        let opt_t = opt.iter().filter(|o| o.kind == K::CCX).count();
        assert_eq!(opt_t, 4, "DAG_FOLD ShannonMux 3-bit cmp should fold 8 -> 4 T: {log}");

        // Exhaustive check over ALL 2^7 = 128 valid input states (q7=q8=q9=0) across ALL measurement branches!
        let ref_all = eval_exact_all_branches(&ops, 7);
        let opt_all = eval_exact_all_branches(&opt, 7);
        for x in 0..128usize {
            assert_eq!(opt_all[x], ref_all[x], "DAG_FOLD 3-bit cmp mismatch at state {x:#b}");
        }
        // Determinism check (BTreeMap-only, zero HashMap/SipHash): two runs MUST be bit-identical!
        let (opt2, _) = run_esop_vec(ops);
        assert_eq!(opt, opt2, "esop_fold output must be 100% deterministic");
    }

    #[test]
    fn esop_fold_v8_nand_carry_and_prefix_ops_exact() {
        // Test 1: X(tmp) NAND node + CX(c->tmp) carry node + untouched HOLD_V3 loan-clear prefix_ops!
        // q0, q1, q2, q3 = inputs; q4 = t_main; q5, q6 = clean tmps; q7, q8 = unrelated wires for loan prefix_ops!
        // Computes:
        //   t1 = q0 & q1 (q5)
        //   [prefix_ops: CX(q7 -> q8); X(q8); Swap(q6, q8) -- untouched by ESOP before q6 is used!]
        //   Actually keep q7,q8 distinct from q6: q6=clean, q8=clean, q7=input; test CX(q7->q8); X(q8); Swap(q8, q9)
        //   plus X(q6); CCX(q2, q5 -> q6) => q6 = 1 ^ (q0 & q1 & q2), CCX(q3, q6 -> q4)
        //   followed by X(q6); Hmr(q6); CZ(q2, q5); Hmr(q5); CZ(q0, q1)
        //   plus cancelling term: q0 & q1 & q2 & q3 -> net function = q3 (0 T instead of 6 T!!).
        // Regs: q0, q1, q2, q3, q4 (5 input/target wires) + q7 (loan donor input). Clean: q5, q6, q8, q9.
        let mut ops = vec![
            mk_reg(0), mk_reg(1), mk_reg(2), mk_reg(3), mk_reg(4), mk_reg(7),
        ];
        // Term 1 (3 T): q3 & !(q0 & q1 & q2) = q3 ^ (q0 & q1 & q2 & q3), with untouched prefix_ops in middle!
        ops.push(mk_ccx(0, 1, 5));
        ops.push(mk_cx(7, 8));    // untouched HOLD_V3 loan setup -> prefix_ops!
        ops.push(mk_x(8));        // untouched HOLD_V3 loan setup -> prefix_ops!
        ops.push(mk_swap(8, 9));  // untouched HOLD_V3 loan swap -> prefix_ops!
        ops.push(mk_x(6));        // clean NAND tmp init!
        ops.push(mk_ccx(2, 5, 6));
        ops.push(mk_ccx(3, 6, 4));
        ops.push(mk_x(6));        // restore q6 back to q2 & q5 before Hmr+CZ!
        ops.push(mk_hmr(6, BitId(0)));
        ops.push(mk_cz_cond(2, 5, BitId(0)));
        ops.push(mk_hmr(5, BitId(0)));
        ops.push(mk_cz_cond(0, 1, BitId(0)));
        // Term 2 (3 T): q0 & q1 & q2 & q3 (cancels degree-4 term completely -> leaves linear q3 = 0 T!)
        ops.push(mk_ccx(0, 1, 5));
        ops.push(mk_ccx(2, 5, 6));
        ops.push(mk_ccx(3, 6, 4));
        ops.push(mk_hmr(6, BitId(0)));
        ops.push(mk_cz_cond(2, 5, BitId(0)));
        ops.push(mk_hmr(5, BitId(0)));
        ops.push(mk_cz_cond(0, 1, BitId(0)));

        let orig_t = ops.iter().filter(|o| o.kind == K::CCX).count();
        assert_eq!(orig_t, 6);
        let (opt, log) = run_esop_vec(ops.clone());
        let opt_t = opt.iter().filter(|o| o.kind == K::CCX).count();
        assert_eq!(opt_t, 0, "ESOP_FOLD v8 NAND+prefix_ops should fold 6 -> 0 T: {log}");

        // Exhaustive check over ALL 2^6 = 64 valid input states of {q0..q4, q7} (q5=q6=q8=q9=0)!
        let states: Vec<usize> = (0..64usize)
            .map(|mask| (mask & 31) | (((mask >> 5) & 1) << 7))
            .collect();
        let ref_all = eval_exact_states(&ops, &states);
        let opt_all = eval_exact_states(&opt, &states);
        for (i, &x) in states.iter().enumerate() {
            assert_eq!(opt_all[i], ref_all[i], "v8 NAND+prefix_ops mismatch at state {x:#b}");
        }
        let (opt2, _) = run_esop_vec(ops);
        assert_eq!(opt, opt2, "esop_fold v8 must be 100% deterministic");
    }
}
