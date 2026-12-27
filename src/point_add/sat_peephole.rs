//! Exact zero-Q, zero-lambda algebraic peephole & dirty-ancilla rescue optimizer.
//!
//! Discovered and Z3/SMT-LIB2 verified for the `Layr-Labs/ecdsafail-challenge`
//! public quantum-circuit resource-estimation benchmark. Preserves peak qubit
//! count (`ΔQ = 0`), classical/phase/ancilla semantics (`Δλ = 0.00`), ABI
//! registers, `PushCondition`/`PopCondition` scopes, and any trailing 96-op
//! unconditional `X` Fiat-Shamir tail nonce verbatim.
//!
//! Two compositional passes iterate to fixpoint (up to `MAX_ROUNDS = 8`):
//!
//! 1. `pass_dickson` — Collects zero-Z-read, same-target `CCX` bursts within a
//!    `Push/Pop` scope (`span <= 64`, no intervening `Hmr`/`R`/`Swap`/inline-`cc`
//!    write on touched wires). Computes the exact quadratic Boolean form added
//!    to the target over `GF(2)` and decomposes it into the minimum number
//!    `r = rank(B + B^T) / 2` of affine products via Dickson's symplectic
//!    elimination (catching `3 -> 0`, `2 -> 0`, `2 -> 1` majority `ab ^ (a^b)c
//!    = (a^c)(b^c) ^ c`, `3 -> 1` clean-inner collapses, and generalized
//!    shared-linear-control merges across arbitrary `CX`/`X` chains).
//!    Synthesizes disjoint-pivot `A^-1 CCX A` updates (0 extra qubits, 0 extra
//!    `Hmr`) and fails closed unless an exact local symbolic check matches.
//!
//! 2. `pass_sandwich_rescue` — Tracks branch-local `{|0>, |1>, unk}` qubit
//!    states and 128-bit `GF(2)` affine hashes to locate short dirty-ancilla
//!    same-product `CCX` sandwiches `[i1..i2]` (`span <= 40`, same depth,
//!    same target, identical control product up to Pauli-X flips). Secures a
//!    clean `|0>` ancilla `anc` without growing `Q` via either:
//!      (a) an already-strictly-`|0>` untouched qubit across `[i1..i2]` (`FREE0`), or
//!      (b) soundly deferring the nearest clean-target `CCX` (`<= 50,000` ops
//!          earlier, same `Push/Pop` scope) together with its exact forward-
//!          dependent commutation-DAG cone `Cone` past `i2` (`DEFER`, requiring
//!          `Cone` disjoint from `[i1..i2]`, no `Hmr`/`R`/`Push`/`Pop` in `Cone`,
//!          no `Before` write to `anc`, and no classical-bit clobber — `ΔQ <= 0`).
//!    Replaces `i1` with `CCX(a1, b1, anc); CX(anc, t)` and `i2` with
//!    `CX(anc, t); Hmr(anc, b_scratch); CZ(a2, b2) if b_scratch` (plus `Z`/`Neg`
//!    if the control polarities flipped), returning `anc` strictly to `|0>`.
//!    The following `pass_dickson` round then collapses newly linearized `CCX`s
//!    (e.g., Barenco+MAJ `5 -> 4 -> 3 -> 2` or post-`bona2` `4 -> 3 -> 2`).

use std::collections::{HashMap, HashSet};

use crate::circuit::{BitId, Op, OperationType as K, QubitId, NO_BIT, NO_QUBIT, NO_REG};

const TAIL_NONCE_OPS: usize = 96;
const MAX_ROUNDS: usize = 8;
const DICKSON_SPAN: usize = 64;
const DICKSON_MAX_ATOMS: usize = 128;
const SANDWICH_SPAN: usize = 40;
const DEFER_HORIZON: usize = 50_000;

#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub dickson_rewrites: usize,
    pub dickson_saved_t: usize,
    pub rescue_free0: usize,
    pub rescue_defer: usize,
    pub rounds: usize,
}

impl Stats {
    pub fn total_saved_t(&self) -> usize {
        self.dickson_saved_t + self.rescue_free0 + self.rescue_defer
    }
}

#[inline]
fn mk(kind: K, cc: BitId) -> Op {
    Op {
        kind,
        q_control2: NO_QUBIT,
        q_control1: NO_QUBIT,
        q_target: NO_QUBIT,
        c_target: NO_BIT,
        c_condition: cc,
        r_target: NO_REG,
    }
}

#[inline]
fn mk_x(t: usize) -> Op {
    let mut o = mk(K::X, NO_BIT);
    o.q_target = QubitId(t as u64);
    o
}

#[inline]
fn mk_z(t: usize, cc: BitId) -> Op {
    let mut o = mk(K::Z, cc);
    o.q_target = QubitId(t as u64);
    o
}

#[inline]
fn mk_cx(c: usize, t: usize) -> Op {
    let mut o = mk(K::CX, NO_BIT);
    o.q_control1 = QubitId(c as u64);
    o.q_target = QubitId(t as u64);
    o
}

#[inline]
fn mk_cz(a: usize, b: usize, cc: BitId) -> Op {
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    let mut o = mk(K::CZ, cc);
    o.q_control1 = QubitId(lo as u64);
    o.q_target = QubitId(hi as u64);
    o
}

#[inline]
fn mk_ccx(a: usize, b: usize, t: usize) -> Op {
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    let mut o = mk(K::CCX, NO_BIT);
    o.q_control1 = QubitId(lo as u64);
    o.q_control2 = QubitId(hi as u64);
    o.q_target = QubitId(t as u64);
    o
}

#[inline]
fn mk_hmr(t: usize, bt: BitId) -> Op {
    let mut o = mk(K::Hmr, NO_BIT);
    o.q_target = QubitId(t as u64);
    o.c_target = bt;
    o
}

fn bounds_qb(ops: &[Op]) -> (usize, usize) {
    let (mut nq, mut nb) = (0usize, 0usize);
    for o in ops {
        for q in [o.q_control2, o.q_control1, o.q_target] {
            if q != NO_QUBIT {
                nq = nq.max(q.0 as usize + 1);
            }
        }
        for b in [o.c_target, o.c_condition] {
            if b != NO_BIT {
                nb = nb.max(b.0 as usize + 1);
            }
        }
    }
    (nq, nb)
}

fn has_tail_nonce(ops: &[Op]) -> bool {
    let n = ops.len();
    n >= TAIL_NONCE_OPS
        && ops[n - TAIL_NONCE_OPS..]
            .iter()
            .all(|o| o.kind == K::X && o.c_condition == NO_BIT)
}

fn initial_input_qubits(ops: &[Op], nq: usize) -> Vec<bool> {
    let mut is_in = vec![false; nq];
    for o in ops {
        match o.kind {
            K::Register => {}
            K::AppendToRegister => {
                if o.q_target != NO_QUBIT {
                    is_in[o.q_target.0 as usize] = true;
                }
            }
            _ => break,
        }
    }
    is_in
}

// ---------- Pass 1: Exact Dickson Symplectic Collapser (u128 atoms) ----------

#[derive(Clone)]
struct QuadForm {
    /// Strict upper-triangular adjacency bitsets (`adj[i]` bit `j` == 1 iff `x_i x_j` present).
    adj: Vec<u128>,
    lin: u128,
    cst: bool,
}

impl QuadForm {
    fn new(n_atoms: usize) -> Self {
        Self {
            adj: vec![0; n_atoms],
            lin: 0,
            cst: false,
        }
    }

    fn add_prod(&mut self, a: u128, ca: bool, b: u128, cb: bool) {
        if ca && cb {
            self.cst = !self.cst;
        }
        if ca {
            self.lin ^= b;
        }
        if cb {
            self.lin ^= a;
        }
        self.lin ^= a & b;
        let mut xa = a;
        while xa != 0 {
            let i = xa.trailing_zeros() as usize;
            xa &= xa - 1;
            let mut xb = b;
            while xb != 0 {
                let j = xb.trailing_zeros() as usize;
                xb &= xb - 1;
                if i == j {
                    continue;
                }
                self.adj[i] ^= 1u128 << j;
                self.adj[j] ^= 1u128 << i;
            }
        }
    }

    fn is_zero(&self) -> bool {
        !self.cst && self.lin == 0 && self.adj.iter().all(|&r| r == 0)
    }

    fn decompose(mut self) -> (Vec<(u128, u128)>, u128, bool) {
        let mut pairs = Vec::new();
        loop {
            let mut pivot = None;
            for (i, &row) in self.adj.iter().enumerate() {
                if row != 0 {
                    let j = row.trailing_zeros() as usize;
                    pivot = Some((i, j));
                    break;
                }
            }
            let Some((i, j)) = pivot else { break };
            let u = self.adj[j];
            let v = self.adj[i];
            pairs.push((u, v));
            self.add_prod(u, false, v, false);
        }
        (pairs, self.lin, self.cst)
    }
}

fn solve_in_span(live: &[(usize, u128, bool)], target: u128, t_cst: bool) -> Option<(Vec<usize>, bool)> {
    // Basis entries: (msb, mask, selected_qubit_indices, parity_acc).
    let mut basis: Vec<(u32, u128, Vec<usize>, bool)> = Vec::new();
    for (idx, &(_, mk, cb)) in live.iter().enumerate() {
        if mk == 0 {
            continue;
        }
        let mut x = mk;
        let mut sel = vec![idx];
        let mut pa = cb;
        for (msb, bm, bs, bp) in &basis {
            if (x >> msb) & 1 != 0 {
                x ^= *bm;
                pa ^= *bp;
                sel = sym_diff(&sel, bs);
            }
        }
        if x != 0 {
            let msb = 127 - x.leading_zeros();
            basis.push((msb, x, sel, pa));
            basis.sort_by(|a, b| b.0.cmp(&a.0));
        }
    }
    let mut x = target;
    let mut sel: Vec<usize> = Vec::new();
    let mut pa = t_cst;
    for (msb, bm, bs, bp) in &basis {
        if (x >> msb) & 1 != 0 {
            x ^= *bm;
            pa ^= *bp;
            sel = sym_diff(&sel, bs);
        }
    }
    if x != 0 {
        return None;
    }
    let mut qs: Vec<usize> = sel.into_iter().map(|i| live[i].0).collect();
    qs.sort_unstable();
    Some((qs, pa))
}

fn sym_diff(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            out.push(a[i]);
            i += 1;
        } else if a[i] > b[j] {
            out.push(b[j]);
            j += 1;
        } else {
            i += 1;
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

fn synth_product_xor(
    target_q: usize,
    live: &[(usize, u128, bool)],
    pairs: &[(u128, u128)],
    rem: u128,
    crem: bool,
) -> Option<Vec<Op>> {
    let (mut rem_qs, mut rem_c) = solve_in_span(live, rem, crem)?;
    let mut uv = Vec::with_capacity(pairs.len());
    for &(u, v) in pairs {
        let (us, uc) = solve_in_span(live, u, false)?;
        let (vs, vc) = solve_in_span(live, v, false)?;
        uv.push((us, uc, vs, vc));
    }
    let mut ops = Vec::new();
    for (mut us, mut uc, mut vs, mut vc) in uv {
        if us.is_empty() {
            if uc {
                rem_qs = sym_diff(&rem_qs, &vs);
                rem_c ^= vc;
            }
            continue;
        }
        if vs.is_empty() {
            if vc {
                rem_qs = sym_diff(&rem_qs, &us);
                rem_c ^= uc;
            }
            continue;
        }
        let pu = us[0];
        if vs.binary_search(&pu).is_ok() {
            // A * B = A * (B ^ A) ^ A over GF(2)
            vs = sym_diff(&vs, &us);
            vc ^= uc;
            rem_qs = sym_diff(&rem_qs, &us);
            rem_c ^= uc;
        }
        if vs.is_empty() {
            if vc {
                rem_qs = sym_diff(&rem_qs, &us);
                rem_c ^= uc;
            }
            continue;
        }
        let pv = vs[0];
        if us.binary_search(&pv).is_ok() {
            us = sym_diff(&us, &vs);
            uc ^= vc;
            rem_qs = sym_diff(&rem_qs, &vs);
            rem_c ^= vc;
        }
        if us.is_empty() {
            if uc {
                rem_qs = sym_diff(&rem_qs, &vs);
                rem_c ^= vc;
            }
            continue;
        }
        if pu == pv || pu == target_q || pv == target_q {
            return None;
        }
        let mut setup = Vec::new();
        for &q in &us {
            if q != pu {
                setup.push(mk_cx(q, pu));
            }
        }
        if uc {
            setup.push(mk_x(pu));
        }
        for &q in &vs {
            if q != pv {
                setup.push(mk_cx(q, pv));
            }
        }
        if vc {
            setup.push(mk_x(pv));
        }
        ops.extend_from_slice(&setup);
        ops.push(mk_ccx(pu, pv, target_q));
        for &s in setup.iter().rev() {
            ops.push(s);
        }
    }
    for &q in &rem_qs {
        ops.push(mk_cx(q, target_q));
    }
    if rem_c {
        ops.push(mk_x(target_q));
    }
    Some(ops)
}

/// Fail-closed exact symbolic check that `synth` preserves every non-target wire
/// identically and adds the exact same quadratic form to `target_q`.
fn verify_synth_exact(
    target_q: usize,
    live: &[(usize, u128, bool)],
    n_atoms: usize,
    expected_pairs: &[(u128, bool, u128, bool)],
    synth: &[Op],
) -> bool {
    let mut expr: HashMap<usize, (u128, bool)> = live.iter().map(|&(q, m, c)| (q, (m, c))).collect();
    let mut qf = QuadForm::new(n_atoms);
    for &(a, ca, b, cb) in expected_pairs {
        qf.add_prod(a, ca, b, cb);
    }
    for o in synth {
        if o.c_condition != NO_BIT || o.try_validate().is_err() {
            return false;
        }
        match o.kind {
            K::X => {
                let t = o.q_target.0 as usize;
                if t == target_q {
                    qf.cst = !qf.cst;
                } else {
                    let Some(e) = expr.get_mut(&t) else { return false };
                    e.1 = !e.1;
                }
            }
            K::CX => {
                let (c, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                let Some(&(cm, cc)) = expr.get(&c) else { return false };
                if t == target_q {
                    qf.lin ^= cm;
                    qf.cst ^= cc;
                } else {
                    let Some(e) = expr.get_mut(&t) else { return false };
                    e.0 ^= cm;
                    e.1 ^= cc;
                }
            }
            K::CCX => {
                let (a, b, t) = (
                    o.q_control1.0 as usize,
                    o.q_control2.0 as usize,
                    o.q_target.0 as usize,
                );
                if t != target_q {
                    return false;
                }
                let (Some(&(am, ac)), Some(&(bm, bc))) = (expr.get(&a), expr.get(&b)) else {
                    return false;
                };
                qf.add_prod(am, ac, bm, bc);
            }
            _ => return false,
        }
    }
    if !qf.is_zero() {
        return false;
    }
    live.iter().all(|&(q, m, c)| expr.get(&q) == Some(&(m, c)))
}

fn try_dickson_burst(
    ops: &[Op],
    poses: &[usize],
    target_q: usize,
    entry_st: &[u8],
) -> Option<(usize, usize, Vec<Op>, usize)> {
    let k = poses.len();
    for len in (2..=k).rev() {
        for a in 0..=(k - len) {
            let b = a + len - 1;
            let (p0, p1) = (poses[a], poses[b]);
            let sub = &ops[p0..=p1];
            if sub.iter().any(|o| {
                o.c_condition != NO_BIT || matches!(o.kind, K::Swap | K::R | K::Hmr | K::PushCondition | K::PopCondition)
            }) {
                continue;
            }
            let sub_set: HashSet<usize> = poses[a..=b].iter().copied().collect();
            let mut qs: Vec<usize> = Vec::new();
            for o in sub {
                for q in [o.q_control2, o.q_control1, o.q_target] {
                    if q != NO_QUBIT {
                        let qi = q.0 as usize;
                        if qi != target_q {
                            qs.push(qi);
                        }
                    }
                }
            }
            qs.sort_unstable();
            qs.dedup();
            let inner_ccx = sub
                .iter()
                .enumerate()
                .filter(|&(off, o)| o.kind == K::CCX && !sub_set.contains(&(p0 + off)))
                .count();
            let n_atoms = qs.len() + inner_ccx;
            if n_atoms > DICKSON_MAX_ATOMS {
                continue;
            }
            let mut expr: HashMap<usize, (u128, bool)> = HashMap::with_capacity(qs.len());
            let mut next_atom = 0usize;
            for &q in &qs {
                match if a == 0 { entry_st[q] } else { 2 } {
                    0 => { expr.insert(q, (0, false)); }
                    1 => { expr.insert(q, (0, true)); }
                    _ => {
                        expr.insert(q, (1u128 << next_atom, false));
                        next_atom += 1;
                    }
                }
            }
            let mut exact_pairs = Vec::with_capacity(len);
            let mut snaps: Vec<(usize, Vec<(usize, u128, bool)>)> = Vec::with_capacity(len);
            let mut qf = QuadForm::new(n_atoms);
            for (off, o) in sub.iter().enumerate() {
                let gp = p0 + off;
                if sub_set.contains(&gp) {
                    let (ea, eb) = (expr[&(o.q_control1.0 as usize)], expr[&(o.q_control2.0 as usize)]);
                    exact_pairs.push((ea.0, ea.1, eb.0, eb.1));
                    qf.add_prod(ea.0, ea.1, eb.0, eb.1);
                    let snap: Vec<_> = qs.iter().map(|&q| (q, expr[&q].0, expr[&q].1)).collect();
                    snaps.push((gp, snap));
                } else {
                    match o.kind {
                        K::CX => {
                            let (u, w) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                            if w != target_q {
                                let eu = expr[&u];
                                let ew = expr.get_mut(&w).unwrap();
                                ew.0 ^= eu.0;
                                ew.1 ^= eu.1;
                            }
                        }
                        K::X => {
                            let w = o.q_target.0 as usize;
                            if w != target_q {
                                expr.get_mut(&w).unwrap().1 ^= true;
                            }
                        }
                        K::CCX => {
                            let w = o.q_target.0 as usize;
                            debug_assert_ne!(w, target_q);
                            expr.insert(w, (1u128 << next_atom, false));
                            next_atom += 1;
                        }
                        _ => {}
                    }
                }
            }
            let (pairs_uv, rem, crem) = qf.decompose();
            let new_r = pairs_uv.len();
            if new_r >= len {
                continue;
            }
            for (emit_gp, snap) in snaps.iter().rev() {
                let Some(synth) = synth_product_xor(target_q, snap, &pairs_uv, rem, crem) else {
                    continue;
                };
                if !verify_synth_exact(target_q, snap, n_atoms, &exact_pairs, &synth) {
                    continue;
                }
                let mut new_sub = Vec::with_capacity(sub.len() + synth.len());
                for (off, &o) in sub.iter().enumerate() {
                    let gp = p0 + off;
                    if gp == *emit_gp {
                        new_sub.extend_from_slice(&synth);
                    } else if !sub_set.contains(&gp) {
                        new_sub.push(o);
                    }
                }
                return Some((p0, p1, new_sub, len - new_r));
            }
        }
    }
    None
}

fn flush_burst(
    bursts: &mut [Vec<usize>],
    entry_sts: &mut [Option<Vec<u8>>],
    q: usize,
    out: &mut Vec<(usize, Vec<usize>, Vec<u8>)>,
) {
    if !bursts[q].is_empty() {
        let v = std::mem::take(&mut bursts[q]);
        let st = entry_sts[q].take();
        if v.len() >= 2 {
            if let Some(s) = st {
                out.push((q, v, s));
            }
        }
    }
}

fn pass_dickson(ops: Vec<Op>, nq: usize, stats: &mut Stats) -> (Vec<Op>, usize) {
    let is_in = initial_input_qubits(&ops, nq);
    let mut st: Vec<u8> = is_in.iter().map(|&b| if b { 2 } else { 0 }).collect();
    let mut st_stack: Vec<Vec<u8>> = Vec::new();
    let mut bursts = vec![Vec::<usize>::new(); nq];
    let mut entry_sts: Vec<Option<Vec<u8>>> = vec![None; nq];
    let mut b_stack: Vec<(Vec<Vec<usize>>, Vec<Option<Vec<u8>>>)> = Vec::new();
    let mut tz_stack: Vec<HashSet<usize>> = Vec::new();
    let mut collected: Vec<(usize, Vec<usize>, Vec<u8>)> = Vec::new();

    for (i, o) in ops.iter().enumerate() {
        match o.kind {
            K::PushCondition => {
                st_stack.push(st.clone());
                let old_b = std::mem::replace(&mut bursts, vec![Vec::new(); nq]);
                let old_e = std::mem::replace(&mut entry_sts, vec![None; nq]);
                b_stack.push((old_b, old_e));
                tz_stack.push(HashSet::new());
                continue;
            }
            K::PopCondition => {
                for q in 0..nq {
                    flush_burst(&mut bursts, &mut entry_sts, q, &mut collected);
                }
                let mut ps = st_stack.pop().unwrap_or_else(|| vec![2; nq]);
                for q in 0..nq {
                    if ps[q] != st[q] {
                        ps[q] = 2;
                    }
                }
                st = ps;
                let (ob, oe) = b_stack.pop().unwrap_or_else(|| (vec![Vec::new(); nq], vec![None; nq]));
                bursts = ob;
                entry_sts = oe;
                if let Some(tz) = tz_stack.pop() {
                    for q in tz {
                        flush_burst(&mut bursts, &mut entry_sts, q, &mut collected);
                        if let Some(parent) = tz_stack.last_mut() {
                            parent.insert(q);
                        }
                    }
                }
                continue;
            }
            _ => {}
        }
        if o.c_condition != NO_BIT {
            for q in [o.q_control2, o.q_control1, o.q_target] {
                if q != NO_QUBIT {
                    let qi = q.0 as usize;
                    flush_burst(&mut bursts, &mut entry_sts, qi, &mut collected);
                    if let Some(tz) = tz_stack.last_mut() {
                        tz.insert(qi);
                    }
                }
            }
            match o.kind {
                K::X | K::CX | K::R | K::Hmr | K::CCX => st[o.q_target.0 as usize] = 2,
                K::Swap => {
                    st[o.q_control1.0 as usize] = 2;
                    st[o.q_target.0 as usize] = 2;
                }
                _ => {}
            }
            continue;
        }
        match o.kind {
            K::CX => {
                let (a, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                flush_burst(&mut bursts, &mut entry_sts, a, &mut collected);
                if let Some(tz) = tz_stack.last_mut() {
                    tz.insert(a);
                }
                if st[a] == 2 {
                    st[t] = 2;
                } else if st[a] == 1 && st[t] < 2 {
                    st[t] ^= 1;
                }
            }
            K::X => {
                let t = o.q_target.0 as usize;
                if st[t] < 2 {
                    st[t] ^= 1;
                }
            }
            K::CCX => {
                let (a, b, t) = (
                    o.q_control1.0 as usize,
                    o.q_control2.0 as usize,
                    o.q_target.0 as usize,
                );
                flush_burst(&mut bursts, &mut entry_sts, a, &mut collected);
                flush_burst(&mut bursts, &mut entry_sts, b, &mut collected);
                if let Some(tz) = tz_stack.last_mut() {
                    tz.insert(a);
                    tz.insert(b);
                }
                if bursts[t].last().is_some_and(|&prev| i - prev > DICKSON_SPAN) {
                    flush_burst(&mut bursts, &mut entry_sts, t, &mut collected);
                }
                if bursts[t].is_empty() {
                    // Snapshot known-constant entry state only for the rare burst start;
                    // for sub-bursts starting at a > 0 we conservatively widen in `try_dickson_burst`
                    // if needed, so snapshot stays minimal by recording only when `len == 0`.
                    entry_sts[t] = Some(st.clone());
                }
                bursts[t].push(i);
                if st[a] == 1 && st[b] == 1 {
                    if st[t] < 2 {
                        st[t] ^= 1;
                    }
                } else if st[a] != 0 && st[b] != 0 {
                    st[t] = 2;
                }
            }
            K::Z | K::CZ | K::Swap | K::R | K::Hmr | K::CCZ => {
                for q in [o.q_control2, o.q_control1, o.q_target] {
                    if q != NO_QUBIT {
                        let qi = q.0 as usize;
                        flush_burst(&mut bursts, &mut entry_sts, qi, &mut collected);
                        if let Some(tz) = tz_stack.last_mut() {
                            tz.insert(qi);
                        }
                    }
                }
                match o.kind {
                    K::R | K::Hmr => st[o.q_target.0 as usize] = 0,
                    K::Swap => st.swap(o.q_control1.0 as usize, o.q_target.0 as usize),
                    _ => {}
                }
            }
            _ => {}
        }
    }
    for q in 0..nq {
        flush_burst(&mut bursts, &mut entry_sts, q, &mut collected);
    }

    collected.sort_by_key(|(_, v, _)| v[0]);
    let mut edits: Vec<(usize, usize, Vec<Op>)> = Vec::new();
    let mut used_end: Option<usize> = None;
    let mut saved = 0usize;
    for (t, poses, est) in collected {
        let Some((p0, p1, new_sub, s)) = try_dickson_burst(&ops, &poses, t, &est) else {
            continue;
        };
        if used_end.is_some_and(|e| p0 <= e) {
            continue;
        }
        saved += s;
        stats.dickson_rewrites += 1;
        stats.dickson_saved_t += s;
        used_end = Some(p1);
        edits.push((p0, p1, new_sub));
    }
    if edits.is_empty() {
        return (ops, 0);
    }
    let mut out = Vec::with_capacity(ops.len() + 256);
    let mut cur = 0usize;
    for (p0, p1, new_sub) in edits {
        out.extend_from_slice(&ops[cur..p0]);
        out.extend(new_sub);
        cur = p1 + 1;
    }
    out.extend_from_slice(&ops[cur..]);
    (out, saved)
}

// ---------- Pass 2: Dirty-Ancilla Sandwich Rescue (FREE0 + DEFER) ----------

#[derive(Clone)]
struct BitSet {
    w: Vec<u64>,
}

impl BitSet {
    fn new(n: usize) -> Self {
        Self { w: vec![0; (n + 63) / 64] }
    }
    #[inline]
    fn set(&mut self, i: usize) {
        self.w[i >> 6] |= 1u64 << (i & 63);
    }
    #[inline]
    fn clear(&mut self, i: usize) {
        self.w[i >> 6] &= !(1u64 << (i & 63));
    }
    #[inline]
    fn get(&self, i: usize) -> bool {
        (self.w[i >> 6] >> (i & 63)) & 1 != 0
    }
    #[inline]
    fn and_inplace(&mut self, other: &Self) {
        for (a, &b) in self.w.iter_mut().zip(&other.w) {
            *a &= b;
        }
    }
    fn first_in_a_and_b_not_c(a: &Self, b: &Self, c: &Self) -> Option<usize> {
        for (wi, ((&va, &vb), &vc)) in a.w.iter().zip(&b.w).zip(&c.w).enumerate() {
            let m = va & vb & !vc;
            if m != 0 {
                return Some((wi << 6) + m.trailing_zeros() as usize);
            }
        }
        None
    }
}

#[inline]
fn next_h128(state: &mut u128) -> u128 {
    *state = state
        .wrapping_mul(0x2360_ED05_1FC6_5DA4_4385_DF64_9FCC_F645)
        .wrapping_add(1);
    *state | 1
}

#[inline]
fn op_rw_list(o: &Op) -> ([usize; 3], usize, [usize; 2], usize) {
    let mut r = [0; 3];
    let mut rn = 0;
    let mut w = [0; 2];
    let mut wn = 0;
    match o.kind {
        K::CX => {
            r[0] = o.q_control1.0 as usize; rn = 1;
            w[0] = o.q_target.0 as usize; wn = 1;
        }
        K::CCX => {
            r[0] = o.q_control1.0 as usize; r[1] = o.q_control2.0 as usize; rn = 2;
            w[0] = o.q_target.0 as usize; wn = 1;
        }
        K::X => {
            w[0] = o.q_target.0 as usize; wn = 1;
        }
        K::Z => {
            r[0] = o.q_target.0 as usize; rn = 1;
        }
        K::CZ => {
            r[0] = o.q_control1.0 as usize; r[1] = o.q_target.0 as usize; rn = 2;
        }
        K::CCZ => {
            r[0] = o.q_control1.0 as usize; r[1] = o.q_control2.0 as usize; r[2] = o.q_target.0 as usize; rn = 3;
        }
        K::R | K::Hmr => {
            let t = o.q_target.0 as usize;
            r[0] = t; rn = 1; w[0] = t; wn = 1;
        }
        K::Swap => {
            let (a, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
            r[0] = a; r[1] = t; rn = 2; w[0] = a; w[1] = t; wn = 2;
        }
        _ => {}
    }
    (r, rn, w, wn)
}

/// Fail-closed exact local check that `ops[i1]` and `ops[i2]` carry the exact
/// same target `t`, no `Push/Pop`/`Swap`/`Hmr`/`R` or inline-`cc` writes on
/// controls, and identical `GF(2)` affine control product up to `(fa, fb)` flips
/// (`anc = a1&b1 == (a2^fa)&(b2^fb)`).
fn verify_sandwich_exact(ops: &[Op], i1: usize, i2: usize, fa: bool, fb: bool) -> bool {
    let (o1, o2) = (ops[i1], ops[i2]);
    if o1.kind != K::CCX || o2.kind != K::CCX || o1.q_target != o2.q_target {
        return false;
    }
    let mut qs = Vec::new();
    for o in &ops[i1..=i2] {
        if matches!(o.kind, K::PushCondition | K::PopCondition | K::Swap | K::R | K::Hmr) {
            return false;
        }
        if o.c_condition != NO_BIT && matches!(o.kind, K::X | K::CX | K::CCX) {
            return false;
        }
        for q in [o.q_control2, o.q_control1, o.q_target] {
            if q != NO_QUBIT {
                qs.push(q.0 as usize);
            }
        }
    }
    qs.sort_unstable();
    qs.dedup();
    let n_ccx = ops[i1 + 1..i2].iter().filter(|o| o.kind == K::CCX).count();
    if qs.len() + n_ccx > 128 {
        return false;
    }
    let mut expr: HashMap<usize, (u128, bool)> = qs.iter().enumerate().map(|(i, &q)| (q, (1u128 << i, false))).collect();
    let mut next_atom = qs.len();
    let (a1, b1) = (expr[&(o1.q_control1.0 as usize)], expr[&(o1.q_control2.0 as usize)]);
    for o in &ops[i1 + 1..i2] {
        match o.kind {
            K::CX => {
                let eu = expr[&(o.q_control1.0 as usize)];
                let ew = expr.get_mut(&(o.q_target.0 as usize)).unwrap();
                ew.0 ^= eu.0;
                ew.1 ^= eu.1;
            }
            K::X => expr.get_mut(&(o.q_target.0 as usize)).unwrap().1 ^= true,
            K::CCX => {
                expr.insert(o.q_target.0 as usize, (1u128 << next_atom, false));
                next_atom += 1;
            }
            _ => {}
        }
    }
    let mut a2 = expr[&(o2.q_control1.0 as usize)];
    let mut b2 = expr[&(o2.q_control2.0 as usize)];
    a2.1 ^= fa;
    b2.1 ^= fb;
    let mut qf = QuadForm::new(qs.len() + n_ccx);
    qf.add_prod(a1.0, a1.1, b1.0, b1.1);
    qf.add_prod(a2.0, a2.1, b2.0, b2.1);
    qf.is_zero()
}

enum RescueKind {
    Free0 { anc: usize },
    Defer { anc: usize, p_ccx: usize, cone: Vec<usize> },
}

fn pass_sandwich_rescue(ops: Vec<Op>, nq: usize, b_scratch: BitId, stats: &mut Stats) -> (Vec<Op>, usize) {
    let is_in = initial_input_qubits(&ops, nq);
    let mut st: Vec<u8> = is_in.iter().map(|&b| if b { 2 } else { 0 }).collect();
    let mut z0 = BitSet::new(nq);
    for (q, &s) in st.iter().enumerate() {
        if s == 0 {
            z0.set(q);
        }
    }
    let mut rng: u128 = 0x9E37_79B9_7F4A_7C15_D1B5_4A32_D192_ED03;
    let mut hl: Vec<u128> = st.iter().map(|&s| if s == 2 { next_h128(&mut rng) } else { 0 }).collect();
    let mut hp: Vec<bool> = vec![false; nq];
    let mut st_stack: Vec<Vec<u8>> = Vec::new();
    let mut z0_stack: Vec<BitSet> = Vec::new();
    let mut hl_stack: Vec<Vec<u128>> = Vec::new();
    let mut hp_stack: Vec<Vec<bool>> = Vec::new();

    struct PrevProd {
        idx: usize,
        t: usize,
        depth: usize,
        z0: BitSet,
        ha: u128,
        pa: bool,
        hb: u128,
        pb: bool,
    }
    let mut by_pair: HashMap<(u128, u128), PrevProd> = HashMap::new();
    let mut clean_ccx: HashSet<usize> = HashSet::new();
    let mut cands: Vec<(usize, usize, usize, BitSet, BitSet, bool, bool)> = Vec::new();
    let mut depth = 0usize;

    for (i, o) in ops.iter().enumerate() {
        match o.kind {
            K::PushCondition => {
                st_stack.push(st.clone());
                z0_stack.push(z0.clone());
                hl_stack.push(hl.clone());
                hp_stack.push(hp.clone());
                depth += 1;
                continue;
            }
            K::PopCondition => {
                let mut ps = st_stack.pop().unwrap();
                let pz = z0_stack.pop().unwrap();
                let mut ph = hl_stack.pop().unwrap();
                let mut pp = hp_stack.pop().unwrap();
                for q in 0..nq {
                    if ps[q] != st[q] {
                        ps[q] = 2;
                    }
                    if ph[q] != hl[q] || pp[q] != hp[q] {
                        ph[q] = next_h128(&mut rng);
                        pp[q] = false;
                    }
                }
                z0.and_inplace(&pz);
                st = ps;
                hl = ph;
                hp = pp;
                depth -= 1;
                continue;
            }
            _ => {}
        }
        if o.c_condition != NO_BIT {
            match o.kind {
                K::X | K::CX | K::R | K::Hmr | K::CCX => {
                    let t = o.q_target.0 as usize;
                    st[t] = 2;
                    z0.clear(t);
                    hl[t] = next_h128(&mut rng);
                    hp[t] = false;
                }
                K::Swap => {
                    for q in [o.q_control1.0 as usize, o.q_target.0 as usize] {
                        st[q] = 2;
                        z0.clear(q);
                        hl[q] = next_h128(&mut rng);
                        hp[q] = false;
                    }
                }
                _ => {}
            }
            continue;
        }
        match o.kind {
            K::CX => {
                let (a, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                hl[t] ^= hl[a];
                hp[t] ^= hp[a];
                if st[a] == 2 {
                    st[t] = 2;
                    z0.clear(t);
                } else if st[a] == 1 {
                    if st[t] == 0 {
                        st[t] = 1;
                        z0.clear(t);
                    } else if st[t] == 1 {
                        st[t] = 0;
                        z0.set(t);
                    }
                }
            }
            K::X => {
                let t = o.q_target.0 as usize;
                hp[t] = !hp[t];
                if st[t] == 0 {
                    st[t] = 1;
                    z0.clear(t);
                } else if st[t] == 1 {
                    st[t] = 0;
                    z0.set(t);
                }
            }
            K::Swap => {
                let (a, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                hl.swap(a, t);
                hp.swap(a, t);
                st.swap(a, t);
                let (ba, bt) = (z0.get(a), z0.get(t));
                if ba != bt {
                    if bt { z0.set(a); } else { z0.clear(a); }
                    if ba { z0.set(t); } else { z0.clear(t); }
                }
            }
            K::R | K::Hmr => {
                let t = o.q_target.0 as usize;
                st[t] = 0;
                z0.set(t);
                hl[t] = 0;
                hp[t] = false;
            }
            K::CCX => {
                let (a, b, t) = (
                    o.q_control1.0 as usize,
                    o.q_control2.0 as usize,
                    o.q_target.0 as usize,
                );
                let (ha, hb) = (hl[a], hl[b]);
                let pk = if ha <= hb { (ha, hb) } else { (hb, ha) };
                if let Some(prev) = by_pair.get(&pk) {
                    if prev.depth == depth && prev.t == t && i - prev.idx <= SANDWICH_SPAN {
                        let (fa, fb) = if ha == prev.ha && hb == prev.hb {
                            (hp[a] ^ prev.pa, hp[b] ^ prev.pb)
                        } else {
                            (hp[a] ^ prev.pb, hp[b] ^ prev.pa)
                        };
                        cands.push((prev.idx, i, t, prev.z0.clone(), z0.clone(), fa, fb));
                    }
                }
                by_pair.insert(
                    pk,
                    PrevProd { idx: i, t, depth, z0: z0.clone(), ha, pa: hp[a], hb, pb: hp[b] },
                );
                if st[t] == 0 {
                    clean_ccx.insert(i);
                }
                st[t] = 2;
                z0.clear(t);
                hl[t] = next_h128(&mut rng);
                hp[t] = false;
            }
            _ => {}
        }
    }

    let mut edits: Vec<(usize, usize, Vec<Op>)> = Vec::new();
    let mut used_end: Option<usize> = None;
    let mut saved = 0usize;

    for (i1, i2, t, z0_1, z0_2, fa, fb) in cands {
        if used_end.is_some_and(|e| i1 <= e) {
            continue;
        }
        if !verify_sandwich_exact(&ops, i1, i2, fa, fb) {
            continue;
        }
        let mut touched = BitSet::new(nq);
        for o in &ops[i1..=i2] {
            let (r, rn, w, wn) = op_rw_list(o);
            for &q in &r[..rn] { touched.set(q); }
            for &q in &w[..wn] { touched.set(q); }
        }
        let rescue = if let Some(anc) = BitSet::first_in_a_and_b_not_c(&z0_1, &z0_2, &touched) {
            Some(RescueKind::Free0 { anc })
        } else {
            let mut bt_zr = BitSet::new(nq);
            let mut bt_xw = BitSet::new(nq);
            for o in &ops[i1..=i2] {
                let (r, rn, w, wn) = op_rw_list(o);
                for &q in &r[..rn] { bt_zr.set(q); }
                for &q in &w[..wn] { bt_xw.set(q); }
            }
            let lo = i1.saturating_sub(DEFER_HORIZON);
            let mut found = None;
            for p in (lo..i1).rev() {
                let o = &ops[p];
                if matches!(o.kind, K::PushCondition | K::PopCondition) {
                    break;
                }
                let (r, rn, w, wn) = op_rw_list(o);
                let conf = w[..wn].iter().any(|&q| bt_zr.get(q)) || r[..rn].iter().any(|&q| bt_xw.get(q));
                if conf || matches!(o.kind, K::R | K::Hmr) {
                    for &q in &r[..rn] { bt_zr.set(q); }
                    for &q in &w[..wn] { bt_xw.set(q); }
                } else if o.kind == K::CCX && clean_ccx.contains(&p) {
                    let anc = o.q_target.0 as usize;
                    if touched.get(anc) {
                        continue;
                    }
                    let mut c_zr = BitSet::new(nq);
                    let mut c_xw = BitSet::new(nq);
                    for &q in &r[..rn] { c_zr.set(q); }
                    for &q in &w[..wn] { c_xw.set(q); }
                    let mut cone = vec![p];
                    let mut cone_bits: HashSet<u64> = HashSet::new();
                    let mut ok = true;
                    for qp in (p + 1)..=i2 {
                        let qo = &ops[qp];
                        if matches!(qo.kind, K::PushCondition | K::PopCondition) {
                            ok = false;
                            break;
                        }
                        let (qr, qrn, qw, qwn) = op_rw_list(qo);
                        let qconf = qr[..qrn].iter().any(|&q| c_xw.get(q)) || qw[..qwn].iter().any(|&q| c_zr.get(q));
                        if qconf {
                            if (i1..=i2).contains(&qp) || matches!(qo.kind, K::R | K::Hmr) {
                                ok = false;
                                break;
                            }
                            if qo.c_condition != NO_BIT {
                                cone_bits.insert(qo.c_condition.0);
                            }
                            for &q in &qr[..qrn] { c_zr.set(q); }
                            for &q in &qw[..qwn] { c_xw.set(q); }
                            cone.push(qp);
                        } else {
                            if qw[..qwn].iter().any(|&q| q == anc) {
                                ok = false;
                                break;
                            }
                            if !cone_bits.is_empty()
                                && matches!(qo.kind, K::BitInvert | K::BitStore0 | K::BitStore1 | K::Hmr)
                                && cone_bits.contains(&qo.c_target.0)
                            {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if cone_bits.contains(&b_scratch.0) {
                        ok = false;
                    }
                    if ok {
                        found = Some(RescueKind::Defer { anc, p_ccx: p, cone });
                        break;
                    }
                }
            }
            found
        };

        let Some(rk) = rescue else { continue };
        let anc = match rk {
            RescueKind::Free0 { anc } | RescueKind::Defer { anc, .. } => anc,
        };
        let (a1, b1) = (ops[i1].q_control1.0 as usize, ops[i1].q_control2.0 as usize);
        let (a2, b2) = (ops[i2].q_control1.0 as usize, ops[i2].q_control2.0 as usize);
        let mut rescued = Vec::with_capacity((i2 - i1) + 8);
        rescued.push(mk_ccx(a1, b1, anc));
        rescued.push(mk_cx(anc, t));
        rescued.extend_from_slice(&ops[i1 + 1..i2]);
        rescued.push(mk_cx(anc, t));
        if fa {
            rescued.push(mk_cx(b2, t));
        }
        if fb {
            rescued.push(mk_cx(a2, t));
        }
        if fa && fb {
            rescued.push(mk_x(t));
        }
        rescued.push(mk_hmr(anc, b_scratch));
        rescued.push(mk_cz(a2, b2, b_scratch));
        if fb {
            rescued.push(mk_z(a2, b_scratch));
        }
        if fa {
            rescued.push(mk_z(b2, b_scratch));
        }
        if fa && fb {
            rescued.push(mk(K::Neg, b_scratch));
        }

        match rk {
            RescueKind::Free0 { .. } => {
                stats.rescue_free0 += 1;
                saved += 1;
                used_end = Some(i2);
                edits.push((i1, i2, rescued));
            }
            RescueKind::Defer { p_ccx, cone, .. } => {
                if used_end.is_some_and(|e| p_ccx <= e) {
                    continue; // Picked up cleanly on the next fixpoint round.
                }
                let cone_set: HashSet<usize> = cone.iter().copied().collect();
                let mut new_reg = Vec::with_capacity((i2 - p_ccx) + 12);
                for p in p_ccx..i1 {
                    if !cone_set.contains(&p) {
                        new_reg.push(ops[p]);
                    }
                }
                new_reg.extend(rescued);
                for p in cone {
                    new_reg.push(ops[p]);
                }
                stats.rescue_defer += 1;
                saved += 1;
                used_end = Some(i2);
                edits.push((p_ccx, i2, new_reg));
            }
        }
    }

    if edits.is_empty() {
        return (ops, 0);
    }
    let mut out = Vec::with_capacity(ops.len() + 256);
    let mut cur = 0usize;
    for (lo, hi, nops) in edits {
        out.extend_from_slice(&ops[cur..lo]);
        out.extend(nops);
        cur = hi + 1;
    }
    out.extend_from_slice(&ops[cur..]);
    (out, saved)
}

/// Apply the exact zero-Q, zero-lambda Dickson + dirty-ancilla rescue pass to fixpoint.
pub fn apply(mut ops: Vec<Op>) -> (Vec<Op>, Stats) {
    let tail = if has_tail_nonce(&ops) {
        Some(ops.split_off(ops.len() - TAIL_NONCE_OPS))
    } else {
        None
    };
    let (nq, nb) = bounds_qb(&ops);
    let b_scratch = BitId(nb as u64);
    let mut stats = Stats::default();
    for _ in 0..MAX_ROUNDS {
        stats.rounds += 1;
        let (next, s1) = pass_dickson(ops, nq, &mut stats);
        let (next, s2) = pass_sandwich_rescue(next, nq, b_scratch, &mut stats);
        ops = next;
        if s1 == 0 && s2 == 0 {
            break;
        }
    }
    if let Some(t) = tail {
        ops.extend(t);
    }
    (ops, stats)
}

#[cfg(test)]
mod tests {
    //! Brute-force exactness tests: every input assignment (and both outcomes of every added
    //! measurement) must give identical final qubits, classical bits and phase before and after `apply`.
    use super::*;
    use crate::circuit::OperationType as K;

    fn gate(kind: K, c2: Option<usize>, c1: Option<usize>, t: usize) -> Op {
        let mut o = mk(kind, NO_BIT);
        o.q_control2 = c2.map_or(NO_QUBIT, |q| QubitId(q as u64));
        o.q_control1 = c1.map_or(NO_QUBIT, |q| QubitId(q as u64));
        o.q_target = QubitId(t as u64);
        o
    }

    fn stream(n_in: usize, body: Vec<Op>) -> Vec<Op> {
        let mut v = Vec::new();
        let mut r = mk(K::Register, NO_BIT);
        r.r_target = crate::circuit::RegisterId(0);
        v.push(r);
        for q in 0..n_in {
            let mut a = mk(K::AppendToRegister, NO_BIT);
            a.q_target = QubitId(q as u64);
            a.r_target = crate::circuit::RegisterId(0);
            v.push(a);
        }
        v.extend(body);
        v
    }

    /// Final (qubits, bits, phase) for one input assignment and one coin per measurement (in stream order).
    fn run(ops: &[Op], n_in: usize, input: u32, coins: u32) -> (Vec<bool>, Vec<bool>, bool) {
        let (nq, nb) = bounds_qb(ops);
        let (mut q, mut b, mut ph) = (vec![false; nq], vec![false; nb.max(1)], false);
        for i in 0..n_in {
            q[i] = input >> i & 1 == 1;
        }
        let mut stack: Vec<bool> = Vec::new();
        let mut base = true;
        let mut m = 0;
        for o in ops {
            let cond = base && (o.c_condition == NO_BIT || b[o.c_condition.0 as usize]);
            let (c1, c2, t) = (o.q_control1.0 as usize, o.q_control2.0 as usize, o.q_target.0 as usize);
            match o.kind {
                K::PushCondition => {
                    stack.push(base);
                    base = cond;
                }
                K::PopCondition => base = stack.pop().unwrap(),
                K::X => q[t] ^= cond,
                K::Z => ph ^= cond && q[t],
                K::CX => q[t] ^= cond && q[c1],
                K::CZ => ph ^= cond && q[t] && q[c1],
                K::CCX => q[t] ^= cond && q[c1] && q[c2],
                K::CCZ => ph ^= cond && q[t] && q[c1] && q[c2],
                K::Neg => ph ^= cond,
                K::Hmr => {
                    let r = coins >> m & 1 == 1;
                    m += 1;
                    if cond {
                        b[o.c_target.0 as usize] = r;
                        ph ^= q[t] && r;
                        q[t] = false;
                    }
                }
                _ => {}
            }
        }
        (q, b, ph)
    }

    fn t_count(ops: &[Op]) -> usize {
        ops.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count()
    }

    /// Exactness over all inputs. Added measurements use their own coin bits, original ones keep theirs;
    /// classical bits are compared only below the original bit count.
    fn assert_exact(before: &[Op], after: &[Op], n_in: usize) {
        let (_, nb0) = bounds_qb(before);
        let n_meas_before = before.iter().filter(|o| o.kind == K::Hmr).count();
        let n_meas_after = after.iter().filter(|o| o.kind == K::Hmr).count();
        assert!(n_meas_after >= n_meas_before);
        for input in 0..(1u32 << n_in) {
            for coins in 0..(1u32 << n_meas_after) {
                // Original measurements are the ones that write a pre-existing bit; give both streams the same coin for them.
                let mut ca = 0u32;
                let (mut i_new, mut i_old) = (0, 0);
                for o in after.iter().filter(|o| o.kind == K::Hmr) {
                    let bit = coins >> i_new & 1;
                    i_new += 1;
                    if (o.c_target.0 as usize) < nb0 {
                        ca |= bit << i_old;
                        i_old += 1;
                    }
                }
                let a = run(before, n_in, input, ca);
                let b = run(after, n_in, input, coins);
                let nq = a.0.len().max(b.0.len());
                for w in 0..nq {
                    assert_eq!(a.0.get(w).copied().unwrap_or(false), b.0.get(w).copied().unwrap_or(false), "qubit {w} input {input:b}");
                }
                assert_eq!(&a.1[..nb0.min(a.1.len())], &b.1[..nb0.min(a.1.len())], "bits input {input:b}");
                assert_eq!(a.2, b.2, "phase input {input:b}");
            }
        }
    }

    #[test]
    fn dickson_majority_collapses_two_to_one() {
        // t ^= ab ^ (a^b)c  ==  (a^c)(b^c) ^ c : two products become one.
        let body = vec![
            gate(K::CCX, Some(1), Some(0), 3),
            gate(K::CX, None, Some(0), 1),
            gate(K::CCX, Some(2), Some(1), 3),
            gate(K::CX, None, Some(0), 1),
        ];
        let before = stream(4, body);
        let (after, st) = apply(before.clone());
        assert_exact(&before, &after, 4);
        assert_eq!(t_count(&before), 2);
        assert_eq!(t_count(&after), 1, "stats {st:?}");
    }

    #[test]
    fn dickson_shared_control_pair_with_clifford_between() {
        // ab ^ ac across a CX on the shared-control partner: collapses to one product.
        let body = vec![
            gate(K::CCX, Some(1), Some(0), 3),
            gate(K::CX, None, Some(2), 1),
            gate(K::CCX, Some(1), Some(0), 3),
            gate(K::CX, None, Some(2), 1),
        ];
        let before = stream(4, body);
        let (after, _) = apply(before.clone());
        assert_exact(&before, &after, 4);
        assert!(t_count(&after) < t_count(&before));
    }

    #[test]
    fn independent_products_are_left_alone() {
        let body = vec![gate(K::CCX, Some(1), Some(0), 4), gate(K::CCX, Some(3), Some(2), 4)];
        let before = stream(5, body);
        let (after, st) = apply(before.clone());
        assert_exact(&before, &after, 5);
        assert_eq!(t_count(&after), 2, "rank-2 form needs both products: {st:?}");
    }

    #[test]
    fn dirty_ancilla_sandwich_is_rescued_with_a_free_zero_qubit() {
        // The 3-Toffoli dirty-ancilla gadget as it appears in the built stream (wires renumbered); qubit 6 is an untouched |0>.
        let body = vec![
            gate(K::CCX, Some(1), Some(0), 2),
            gate(K::CX, None, Some(2), 3),
            gate(K::CX, None, Some(2), 4),
            gate(K::X, None, None, 4),
            gate(K::CCX, Some(4), Some(3), 5),
            gate(K::CX, None, Some(2), 5),
            gate(K::CX, None, Some(3), 4),
            gate(K::CX, None, Some(2), 3),
            gate(K::CX, None, Some(2), 4),
            gate(K::CCX, Some(1), Some(0), 2),
            gate(K::CX, None, Some(5), 6),
            gate(K::CX, None, Some(5), 6),
        ];
        let before = stream(6, body);
        let (after, st) = apply(before.clone());
        assert_exact(&before, &after, 6);
        assert!(t_count(&after) < t_count(&before), "stats {st:?}");
    }

    #[test]
    fn tail_nonce_is_preserved_verbatim() {
        let mut body = vec![gate(K::CCX, Some(1), Some(0), 3)];
        for i in 0..96 {
            body.push(gate(K::X, None, None, 4 + (i % 2)));
        }
        let before = stream(6, body);
        let (after, _) = apply(before.clone());
        assert_eq!(&after[after.len() - 96..], &before[before.len() - 96..]);
        assert_exact(&before, &after, 6);
    }

    #[test]
    fn sandwich_rescue_polarity_flip_target_correction() {
        // Regression for BUG-1: control 0 flips via X inside the sandwich (fa = true).
        let body = vec![
            gate(K::CCX, Some(1), Some(0), 2),
            gate(K::CX, None, Some(2), 3),
            gate(K::X, None, None, 0),
            gate(K::CCX, Some(1), Some(0), 2),
            gate(K::CX, None, Some(3), 4),
            gate(K::CX, None, Some(3), 4),
        ];
        let before = stream(4, body);
        let (after, _) = apply(before.clone());
        assert_exact(&before, &after, 4);
    }

    #[test]
    fn sandwich_rescue_defer_does_not_clobber_b_scratch() {
        // Regression for BUG-2: two sequential sandwiches where a round-2 Defer could pull
        // round-1's b_scratch-conditioned CZ past round-2's Hmr(_, b_scratch).
        let body = vec![
            gate(K::CCX, Some(1), Some(0), 2),
            gate(K::CX, None, Some(2), 3),
            gate(K::CCX, Some(1), Some(0), 2),
            gate(K::CCX, Some(4), Some(3), 5),
            gate(K::CX, None, Some(5), 6),
            gate(K::CCX, Some(4), Some(3), 5),
            gate(K::CX, None, Some(6), 7),
            gate(K::CX, None, Some(6), 7),
        ];
        let before = stream(7, body);
        let (after, _) = apply(before.clone());
        assert_exact(&before, &after, 7);
    }
}
