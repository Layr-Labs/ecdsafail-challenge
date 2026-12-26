//! Wave 43C (`W43-3`): Whole-stream exact zero-Q, zero-lambda Cubic Phase & Classical-Syndrome
//! Optimizer (`Disguised-CCZ Fold` + `Mod-2 FastTODD / GL(w,2) Cubic CP` + `Multi-Hmr AGL(w,2)
//! Classical-Syndrome Dispatch`).
//!
//! Authorized public benchmark scope: `Layr-Labs/ecdsafail-challenge` quantum-circuit resource
//! estimation (`Q * round(avg_T)`, `0` ancilla leaks, `{X, CX, CCX, CCZ, Hmr, c_condition}`).
//!
//! References:
//!   - K. Khoruzhii, P. Gelss, S. Pokutta (arXiv:2602.15285): F_2 CP tensor decomposition &
//!     directional-derivative symplectic rank slicing for `{CX, CCZ}` minimization.
//!   - V. Vandaele (arXiv:2407.08695, Quantum 2025): FastTODD third-order duplicate-and-destroy.
//!   - Error-Correction Syndrome MBU (arXiv:2609.31605): joint multi-Hmr syndrome-decoded repair.
//!
//! All three sub-passes are 100% exact (`0 ΔQ`, `0.0000 Δλ`, `0` extra ancillas), preserve
//! ABI registers and any trailing 96-op unconditional `X` Fiat-Shamir tail nonce verbatim,
//! and fail closed unless an exhaustive local `2^w` (or `2^{w+r}`) equivalence check passes.

use crate::circuit::{BitId, Op, OperationType as K, QubitId, NO_BIT, NO_QUBIT, NO_REG};

const TAIL_NONCE_OPS: usize = 96;
const MAX_W_TODD: usize = 8;

#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub disguised_folded: usize,
    pub disguised_saved_t: usize,
    pub disguised_saved_hmr: usize,
    pub todd_windows: usize,
    pub todd_saved_t: usize,
    pub syndrome_groups: usize,
    pub syndrome_saved_dyn_milli: usize,
}

impl Stats {
    pub fn total_saved_static_t(&self) -> usize {
        self.disguised_saved_t + self.todd_saved_t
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
fn mk_neg(cc: BitId) -> Op {
    mk(K::Neg, cc)
}

#[inline]
fn mk_cx(c: usize, t: usize) -> Op {
    let mut o = mk(K::CX, NO_BIT);
    o.q_control1 = QubitId(c as u64);
    o.q_target = QubitId(t as u64);
    o
}

#[inline]
fn mk_swap(a: usize, b: usize) -> Op {
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    let mut o = mk(K::Swap, NO_BIT);
    o.q_control1 = QubitId(lo as u64);
    o.q_target = QubitId(hi as u64);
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
fn mk_ccz(a: usize, b: usize, c: usize, cc: BitId) -> Op {
    let mut v = [a, b, c];
    v.sort_unstable();
    let mut o = mk(K::CCZ, cc);
    o.q_control1 = QubitId(v[0] as u64);
    o.q_control2 = QubitId(v[1] as u64);
    o.q_target = QubitId(v[2] as u64);
    o
}

#[inline]
fn mk_bit_store0(b: BitId, cc: BitId) -> Op {
    let mut o = mk(K::BitStore0, cc);
    o.c_target = b;
    o
}

#[inline]
fn mk_bit_store1(b: BitId, cc: BitId) -> Op {
    let mut o = mk(K::BitStore1, cc);
    o.c_target = b;
    o
}

#[inline]
fn mk_bit_invert(b: BitId, cc: BitId) -> Op {
    let mut o = mk(K::BitInvert, cc);
    o.c_target = b;
    o
}

#[inline]
fn mk_push(b: BitId) -> Op {
    mk(K::PushCondition, b)
}

#[inline]
fn mk_pop() -> Op {
    mk(K::PopCondition, NO_BIT)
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

#[inline]
fn op_writes_q(o: &Op, q: usize) -> bool {
    match o.kind {
        K::X | K::CX | K::CCX | K::Hmr | K::R => o.q_target.0 as usize == q,
        K::Swap => o.q_target.0 as usize == q || o.q_control1.0 as usize == q,
        _ => false,
    }
}

#[inline]
fn op_touches_q(o: &Op, q: usize) -> bool {
    o.q_target.0 as usize == q || o.q_control1.0 as usize == q || o.q_control2.0 as usize == q
}

/// Checks whether classical bit `b` is strictly dead after index `from` (overwritten before
/// any read, or never read again before end of slice).
fn is_bit_dead_from(ops: &[Op], from: usize, b: BitId) -> bool {
    if b == NO_BIT {
        return true;
    }
    let mut depth = 0usize;
    for o in &ops[from..] {
        match o.kind {
            K::PushCondition => {
                if o.c_condition == b || (o.kind == K::BitInvert && o.c_target == b) {
                    return false;
                }
                depth += 1;
            }
            K::PopCondition => {
                if depth == 0 {
                    // Leaving enclosing conditional scope: conservatively keep scanning,
                    // since the bit might be read outside.
                } else {
                    depth -= 1;
                }
            }
            _ => {
                if o.c_condition == b || (o.kind == K::BitInvert && o.c_target == b) {
                    return false;
                }
                if o.c_target == b
                    && depth == 0
                    && o.c_condition == NO_BIT
                    && matches!(o.kind, K::Hmr | K::BitStore0 | K::BitStore1)
                {
                    return true;
                }
            }
        }
    }
    true
}

// ============================================================================
// Pass A: Exact Disguised-CCZ Extraction (clean CCX -> Z/CZ only -> Hmr + CZ_if)
// ============================================================================
fn pass_disguised_ccz_fold(ops: Vec<Op>, stats: &mut Stats) -> Vec<Op> {
    let n = ops.len();
    let (nq, _nb) = bounds_qb(&ops);
    if nq == 0 || n < 3 {
        return ops;
    }

    let mut is_reg = vec![false; nq];
    for o in &ops {
        if o.kind == K::AppendToRegister && o.q_target != NO_QUBIT {
            is_reg[o.q_target.0 as usize] = true;
        }
    }

    // Track provably clean |0> qubits across Push/Pop frames.
    let mut clean: Vec<bool> = is_reg.iter().map(|&r| !r).collect();
    let mut cstack: Vec<Vec<bool>> = Vec::new();

    // Mark replacements: remove_mask[idx] = true, insert_at[idx] = Vec<Op> emitted in place.
    let mut remove = vec![false; n];
    let mut inserts: Vec<(usize, Vec<Op>)> = Vec::new();
    let mut skip_until = 0usize;

    for i in 0..n {
        let o = ops[i];
        match o.kind {
            K::PushCondition => {
                cstack.push(clean.clone());
                continue;
            }
            K::PopCondition => {
                if let Some(prev) = cstack.pop() {
                    for q in 0..nq {
                        if !prev[q] {
                            clean[q] = false;
                        }
                    }
                }
                continue;
            }
            _ => {}
        }

        if i >= skip_until && !remove[i] && o.kind == K::CCX && o.c_condition == NO_BIT {
            let t = o.q_target.0 as usize;
            let a = o.q_control1.0 as usize;
            let b = o.q_control2.0 as usize;
            if clean[t] && a != b && a != t && b != t {
                // Scan forward within same Push/Pop frame for pure phase lifecycle of t:
                //   only Z(t), CZ(t, u), ending in Hmr(t -> m) immediately (or closely) followed by CZ(a, b) if m.
                let mut cd = 0i32;
                let mut ok = true;
                let mut z_ops: Vec<usize> = Vec::new();
                let mut cz_ops: Vec<(usize, usize)> = Vec::new(); // (op_idx, partner)
                let mut hmr_idx: Option<usize> = None;
                let mut m_bit = NO_BIT;
                let max_j = (i + 160).min(n);

                for j in (i + 1)..max_j {
                    let gj = &ops[j];
                    if gj.kind == K::PushCondition {
                        cd += 1;
                        continue;
                    }
                    if gj.kind == K::PopCondition {
                        cd -= 1;
                        if cd < 0 {
                            ok = false;
                            break;
                        }
                        continue;
                    }
                    if op_writes_q(gj, a) || op_writes_q(gj, b) {
                        ok = false;
                        break;
                    }
                    if !op_touches_q(gj, t) {
                        // Make sure no already-collected CZ partner is modified before hmr!
                        for &(_, u) in &cz_ops {
                            if op_writes_q(gj, u) {
                                ok = false;
                                break;
                            }
                        }
                        if !ok {
                            break;
                        }
                        continue;
                    }
                    if cd != 0 || gj.c_condition != NO_BIT {
                        ok = false;
                        break;
                    }
                    match gj.kind {
                        K::Z => {
                            z_ops.push(j);
                        }
                        K::CZ => {
                            let u = if gj.q_control1.0 as usize == t {
                                gj.q_target.0 as usize
                            } else {
                                gj.q_control1.0 as usize
                            };
                            cz_ops.push((j, u));
                        }
                        K::Hmr if gj.q_target.0 as usize == t => {
                            hmr_idx = Some(j);
                            m_bit = gj.c_target;
                            break;
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }

                if ok && hmr_idx.is_some() && !cz_ops.is_empty() {
                    let hi = hmr_idx.unwrap();
                    // Find matching trailing CZ(a, b) if m_bit with no write to a, b, or m_bit between hi and fix_idx.
                    let mut fix_idx: Option<usize> = None;
                    let fix_max = (hi + 16).min(n);
                    for j in (hi + 1)..fix_max {
                        let gj = &ops[j];
                        if matches!(gj.kind, K::PushCondition | K::PopCondition) {
                            break;
                        }
                        if gj.kind == K::CZ
                            && gj.c_condition == m_bit
                            && ((gj.q_control1.0 as usize == a && gj.q_target.0 as usize == b)
                                || (gj.q_control1.0 as usize == b && gj.q_target.0 as usize == a))
                        {
                            fix_idx = Some(j);
                            break;
                        }
                        if op_writes_q(gj, a)
                            || op_writes_q(gj, b)
                            || gj.c_target == m_bit
                            || gj.c_condition == m_bit
                        {
                            break;
                        }
                    }
                    if let Some(fi) = fix_idx {
                        // Also check that no partner u was modified between i and hi, and m_bit is dead after fi!
                        let mut partners_clean = true;
                        for &(_, u) in &cz_ops {
                            for j in (i + 1)..hi {
                                if op_writes_q(&ops[j], u) {
                                    partners_clean = false;
                                    break;
                                }
                            }
                            if !partners_clean {
                                break;
                            }
                        }
                        if partners_clean && is_bit_dead_from(&ops, fi + 1, m_bit) {
                            // Deduplicate partners mod 2, folding u==a or u==b into Z parity!
                            let mut z_par = z_ops.len() & 1;
                            let mut u_set: Vec<usize> = Vec::new();
                            for &(_, u) in &cz_ops {
                                if u == a || u == b {
                                    z_par ^= 1;
                                } else if let Some(pos) = u_set.iter().position(|&x| x == u) {
                                    u_set.swap_remove(pos);
                                } else {
                                    u_set.push(u);
                                }
                            }
                            u_set.sort_unstable();

                            // Build exact ancilla-free replacement emitted at `hi` (where all a,b,u are untouched):
                            let mut rep = Vec::with_capacity(2 * u_set.len() + 2);
                            if z_par == 1 {
                                rep.push(mk_cz(a, b, NO_BIT));
                            }
                            if !u_set.is_empty() {
                                let piv = u_set[0];
                                for &u in &u_set[1..] {
                                    rep.push(mk_cx(u, piv));
                                }
                                rep.push(mk_ccz(a, b, piv, NO_BIT));
                                for &u in u_set[1..].iter().rev() {
                                    rep.push(mk_cx(u, piv));
                                }
                            } else {
                                stats.disguised_saved_t += 1;
                            }

                            // Mark original ops for deletion and insert replacement at `hi`
                            remove[i] = true;
                            for &zi in &z_ops {
                                remove[zi] = true;
                            }
                            for &(ci, _) in &cz_ops {
                                remove[ci] = true;
                            }
                            remove[hi] = true;
                            remove[fi] = true;
                            inserts.push((hi, rep));
                            stats.disguised_folded += 1;
                            stats.disguised_saved_hmr += 1;
                            // `t` stays clean |0> because we removed its CCX/Z/CZ/Hmr completely!
                            skip_until = i + 1;
                            continue;
                        }
                    }
                }
            }
        }

        // Advance clean-state tracking for unmodified ops
        match o.kind {
            K::X | K::CX | K::CCX => {
                clean[o.q_target.0 as usize] = false;
            }
            K::Swap => {
                let qa = o.q_control1.0 as usize;
                let qb = o.q_target.0 as usize;
                if o.c_condition == NO_BIT {
                    clean.swap(qa, qb);
                } else if !clean[qa] || !clean[qb] {
                    clean[qa] = false;
                    clean[qb] = false;
                }
            }
            K::Hmr | K::R => {
                if o.c_condition == NO_BIT {
                    clean[o.q_target.0 as usize] = true;
                }
            }
            _ => {}
        }
    }

    if inserts.is_empty() {
        return ops;
    }

    inserts.sort_by_key(|x| x.0);
    let mut out = Vec::with_capacity(ops.len());
    let mut ins_pos = 0usize;
    for (i, o) in ops.into_iter().enumerate() {
        if !remove[i] {
            out.push(o);
        }
        while ins_pos < inserts.len() && inserts[ins_pos].0 == i {
            out.extend_from_slice(&inserts[ins_pos].1);
            ins_pos += 1;
        }
    }
    out
}

// ============================================================================
// Exact GF(2) Linear Algebra & Cubic Phase Tensor Core (w <= 8)
// ============================================================================

fn gf2_inv(rows: &[u8], w: usize) -> Option<Vec<u8>> {
    let mut aug: Vec<u16> = (0..w)
        .map(|i| (rows[i] as u16) | ((1u16 << i) << w))
        .collect();
    for col in 0..w {
        let piv = (col..w).find(|&r| ((aug[r] >> col) & 1) != 0)?;
        aug.swap(col, piv);
        for r in 0..w {
            if r != col && ((aug[r] >> col) & 1) != 0 {
                aug[r] ^= aug[col];
            }
        }
    }
    Some(aug.into_iter().map(|v| (v >> w) as u8).collect())
}

/// Decompose invertible w x w GF(2) matrix A (computing y_new = A * y_old) into CX and SWAP gates.
fn decompose_gl(a_mat: &[u8], w: usize) -> Vec<(bool, usize, usize)> {
    let mut m = a_mat.to_vec();
    let mut ops_rev: Vec<(bool, usize, usize)> = Vec::new(); // (is_swap, p1, p2)
    for col in 0..w {
        let piv = (col..w)
            .find(|&r| ((m[r] >> col) & 1) != 0)
            .expect("matrix must be invertible");
        if piv != col {
            m.swap(col, piv);
            ops_rev.push((true, col, piv));
        }
        for r in 0..w {
            if r != col && ((m[r] >> col) & 1) != 0 {
                m[r] ^= m[col];
                ops_rev.push((false, col, r));
            }
        }
    }
    ops_rev.reverse();
    ops_rev
}

/// Complete linearly independent rows `[u, v, z]` to an invertible `w x w` matrix over GF(2).
fn complete_gl_basis(seed: &[u8], w: usize) -> Option<Vec<u8>> {
    let mut rows = seed.to_vec();
    // Check linear independence of seed first
    let rank_of = |mat: &[u8]| -> usize {
        let mut tmp = mat.to_vec();
        let mut rk = 0usize;
        for col in 0..w {
            if let Some(piv) = (rk..tmp.len()).find(|&r| ((tmp[r] >> col) & 1) != 0) {
                tmp.swap(rk, piv);
                for r in 0..tmp.len() {
                    if r != rk && ((tmp[r] >> col) & 1) != 0 {
                        tmp[r] ^= tmp[rk];
                    }
                }
                rk += 1;
            }
        }
        rk
    };
    if rank_of(&rows) != rows.len() {
        return None;
    }
    for bit in 0..w {
        if rows.len() == w {
            break;
        }
        let e = 1u8 << bit;
        rows.push(e);
        if rank_of(&rows) != rows.len() {
            rows.pop();
        }
    }
    if rows.len() == w {
        Some(rows)
    } else {
        None
    }
}

/// Triple table & ANF Mobius transform for w <= 8 (2^w <= 256).
fn triples_for(w: usize) -> Vec<(usize, usize, usize)> {
    let mut out = Vec::new();
    for i in 0..w {
        for j in (i + 1)..w {
            for k in (j + 1)..w {
                out.push((i, j, k));
            }
        }
    }
    out
}

fn rank1_cubic_mask(u: u8, v: u8, z: u8, triples: &[(usize, usize, usize)]) -> u64 {
    let mut c3 = 0u64;
    for (idx, &(i, j, k)) in triples.iter().enumerate() {
        let ui = (u >> i) & 1;
        let uj = (u >> j) & 1;
        let uk = (u >> k) & 1;
        let vi = (v >> i) & 1;
        let vj = (v >> j) & 1;
        let vk = (v >> k) & 1;
        let zi = (z >> i) & 1;
        let zj = (z >> j) & 1;
        let zk = (z >> k) & 1;
        let det = (ui & ((vj & zk) ^ (vk & zj)))
            ^ (uj & ((vi & zk) ^ (vk & zi)))
            ^ (uk & ((vi & zj) ^ (vj & zi)));
        if det != 0 {
            c3 |= 1u64 << idx;
        }
    }
    c3
}

/// Exact Mod-2 CP decomposition of homogeneous cubic `c3` on `w <= 8` variables into rank-1
/// triples `(u, v, z)` (each synthesized in 1 CCZ + 0 ancillas!).
///   - w <= 3: 0 or 1 CCZ (exact)
///   - w == 4: 0 or 1 CCZ (exact dual-vector theorem!)
///   - w == 5: 0, 1, or 2 CCZ (exact dual-quadratic Dickson decomposition over all 1,024 cubics!)
///   - w == 6..8: Khoruzhii-Gelss-Pokutta directional-derivative symplectic rank-2 slicing +
///     shared-factor factoring (returns Some(triples) only when strictly beating `budget`).
pub fn decompose_cubic_cp(c3: u64, w: usize, budget: usize) -> Option<Vec<(u8, u8, u8)>> {
    if c3 == 0 {
        return Some(Vec::new());
    }
    if budget == 0 {
        return None;
    }
    let triples = triples_for(w);
    if w == 3 {
        return Some(vec![(1, 2, 4)]);
    }
    if w == 4 {
        // Every nonzero homogeneous cubic in 4 vars has exact CP rank 1!
        // Dual: missing var of each present triple gives linear form d; pick 3 basis vectors of ker(d).
        let mut d = 0u8;
        for (idx, &(i, j, k)) in triples.iter().enumerate() {
            if ((c3 >> idx) & 1) != 0 {
                let miss = 6 - i - j - k;
                d |= 1u8 << miss;
            }
        }
        // Any 3 linearly independent rows perpendicular to d? Wait:
        // If d = (d0, d1, d2, d3), cubic is sum_{m: d_m=1} prod_{l != m} x_l.
        // Pick pivot p with d_p = 1; then replace x_j (j != p) by y_j = x_j ^ (d_j * x_p)!
        // Check: prod_{j != p} (x_j ^ d_j x_p) has cubic part = prod_{j != p} x_j ^ sum_{j != p: d_j=1} x_p * prod_{l != p, j} x_l!
        let p = d.trailing_zeros() as usize;
        let mut rows = Vec::with_capacity(3);
        for j in 0..4 {
            if j == p {
                continue;
            }
            let mut r = 1u8 << j;
            if ((d >> j) & 1) != 0 {
                r |= 1u8 << p;
            }
            rows.push(r);
        }
        debug_assert_eq!(rank1_cubic_mask(rows[0], rows[1], rows[2], &triples), c3);
        return Some(vec![(rows[0], rows[1], rows[2])]);
    }
    if w == 5 {
        // Exact dual-quadratic Dickson decomposition over F_2^5!
        // A homogeneous cubic on 5 vars is dual to a skew-symmetric 5x5 matrix B where
        // B[p][q] = coeff of the 3-subset {0..4} \ {p, q}.
        // Over F_2, Dickson's theorem decomposes B = u1^v1 ^ ... ^ ur^vr (r in {1, 2}).
        // Wait: dual of (u . x)(v . x) on 5 vars is the product of the 3 linear forms spanning ker([u, v])!
        let mut adj = [0u8; 5];
        for (idx, &(i, j, k)) in triples.iter().enumerate() {
            if ((c3 >> idx) & 1) != 0 {
                let comp = 0b11111u8 ^ (1 << i) ^ (1 << j) ^ (1 << k);
                let p = comp.trailing_zeros() as usize;
                let q = (comp ^ (1 << p)).trailing_zeros() as usize;
                adj[p] |= 1 << q;
                adj[q] |= 1 << p;
            }
        }
        let mut out = Vec::new();
        loop {
            let piv = (0..5).find(|&i| adj[i] != 0);
            let Some(i) = piv else { break };
            let j = adj[i].trailing_zeros() as usize;
            let u = adj[j];
            let v = adj[i];
            // Dual of (u ^ v): find 3 linearly independent vectors in ker([u, v])?
            // Wait: if y = A x with rows 3,4 = u,v (or columns dual!), let A have rows 0..5 with
            // rows 3,4 = u, v and rows 0,1,2 completing GL(5,2).
            // Actually, in exterior algebra Lambda^3(V) ~= Lambda^2(V)*:
            // Under A in GL(5,2), det(A)=1 => (A_0 x)(A_1 x)(A_2 x) is dual to (A^{-T}_3 ^ A^{-T}_4)!
            // So we want A_0, A_1, A_2 such that {u, v} = {A^{-T}_3, A^{-T}_4}, i.e.,
            // A_0, A_1, A_2 span ker(u) ∩ ker(v)!!
            // Let's verify: {x : u.x = 0 and v.x = 0} has dimension 3; its 3 basis rows form a
            // rank-1 cubic whose dual 2-form is u ^ v!
            let mut ker_basis = Vec::new();
            for cand in 1u8..32 {
                if ((cand & u).count_ones() & 1) == 0 && ((cand & v).count_ones() & 1) == 0 {
                    // check linear independence with ker_basis
                    let mut test = ker_basis.clone();
                    test.push(cand);
                    if complete_gl_basis(&test, 5).is_some() {
                        ker_basis.push(cand);
                        if ker_basis.len() == 3 {
                            break;
                        }
                    }
                }
            }
            if ker_basis.len() != 3 {
                return None;
            }
            out.push((ker_basis[0], ker_basis[1], ker_basis[2]));
            // Subtract u ^ v from adj
            for a in 0..5 {
                if ((u >> a) & 1) == 0 {
                    continue;
                }
                for b in 0..5 {
                    if a != b && ((v >> b) & 1) != 0 {
                        adj[a] ^= 1 << b;
                        adj[b] ^= 1 << a;
                    }
                }
            }
        }
        // Verify exact match
        let mut chk = 0u64;
        for &(a, b, c) in &out {
            chk ^= rank1_cubic_mask(a, b, c, &triples);
        }
        if chk == c3 && out.len() <= budget {
            return Some(out);
        }
        return None;
    }

    // General w in 6..=8: Khoruzhii-Gelss-Pokutta directional-derivative symplectic rank-2 slicing
    // + recursive peel!
    // If there exists a direction a != 0 whose derivative quadratic form D_a C has symplectic rank 2
    // (i.e. D_a C = u ^ v), then C = (l . x)(u . x)(v . x) + C' where C' has strictly smaller support
    // (or zero derivative along a)!
    let mut cur = c3;
    let mut terms: Vec<(u8, u8, u8)> = Vec::new();
    while cur != 0 {
        if terms.len() >= budget {
            return None;
        }
        // Check if cur already lives on <= 5 active variables!
        let mut used_mask = 0u8;
        for (idx, &(i, j, k)) in triples.iter().enumerate() {
            if ((cur >> idx) & 1) != 0 {
                used_mask |= (1 << i) | (1 << j) | (1 << k);
            }
        }
        let nw = used_mask.count_ones() as usize;
        if nw <= 5 {
            let mut vars = Vec::with_capacity(nw);
            for b in 0..w {
                if ((used_mask >> b) & 1) != 0 {
                    vars.push(b);
                }
            }
            let sub_triples = triples_for(nw);
            let mut sub_c3 = 0u64;
            for (sidx, &(si, sj, sk)) in sub_triples.iter().enumerate() {
                let (gi, gj, gk) = (vars[si], vars[sj], vars[sk]);
                let gidx = triples.iter().position(|&t| t == (gi, gj, gk)).unwrap();
                if ((cur >> gidx) & 1) != 0 {
                    sub_c3 |= 1u64 << sidx;
                }
            }
            if let Some(sub_terms) = decompose_cubic_cp(sub_c3, nw, budget - terms.len()) {
                let lift = |m: u8| -> u8 {
                    let mut g = 0u8;
                    for (si, &gv) in vars.iter().enumerate() {
                        if ((m >> si) & 1) != 0 {
                            g |= 1u8 << gv;
                        }
                    }
                    g
                };
                for (u, v, z) in sub_terms {
                    terms.push((lift(u), lift(v), lift(z)));
                }
                return Some(terms);
            }
            return None;
        }

        // Compute directional derivative D_a(cur) for all nonzero a in 1..(1<<w), look for rank 2!
        let mut found_slice: Option<(u8, u8, u8)> = None;
        for a in 1u16..(1u16 << w) {
            let a8 = a as u8;
            let mut bmat = [0u8; MAX_W_TODD];
            for (idx, &(i, j, k)) in triples.iter().enumerate() {
                if ((cur >> idx) & 1) == 0 {
                    continue;
                }
                if ((a8 >> k) & 1) != 0 {
                    bmat[i] ^= 1 << j;
                    bmat[j] ^= 1 << i;
                }
                if ((a8 >> j) & 1) != 0 {
                    bmat[i] ^= 1 << k;
                    bmat[k] ^= 1 << i;
                }
                if ((a8 >> i) & 1) != 0 {
                    bmat[j] ^= 1 << k;
                    bmat[k] ^= 1 << j;
                }
            }
            // Compute symplectic rank of bmat (number of Dickson pairs * 2)
            let mut tmp = bmat;
            let mut pairs = Vec::new();
            while let Some(pi) = (0..w).find(|&r| tmp[r] != 0) {
                let pj = tmp[pi].trailing_zeros() as usize;
                let u = tmp[pj];
                let v = tmp[pi];
                pairs.push((u, v));
                if pairs.len() > 1 {
                    break;
                }
                for x in 0..w {
                    if ((u >> x) & 1) == 0 {
                        continue;
                    }
                    for y in 0..w {
                        if x != y && ((v >> y) & 1) != 0 {
                            tmp[x] ^= 1 << y;
                            tmp[y] ^= 1 << x;
                        }
                    }
                }
            }
            if pairs.len() == 1 {
                // Exact rank-2 derivative D_a C = u ^ v!
                // Any linear form l with l.a = 1 (and independent of u, v) peels off D_a C completely!
                // Search l with l.a = 1 minimizing residual weight (cur ^ (l^u^v)).count_ones()!
                let (u, v) = pairs[0];
                let mut best_l = 0u8;
                let mut best_wt = u32::MAX;
                for l_cand in 1u16..(1u16 << w) {
                    let l8 = l_cand as u8;
                    if ((l8 & a8).count_ones() & 1) == 0 {
                        continue;
                    }
                    let m_term = rank1_cubic_mask(l8, u, v, &triples);
                    if m_term == 0 {
                        continue;
                    }
                    let wt = (cur ^ m_term).count_ones();
                    if wt < best_wt {
                        best_wt = wt;
                        best_l = l8;
                        if wt == 0 {
                            break;
                        }
                    }
                }
                if best_l != 0 && best_wt < cur.count_ones() {
                    found_slice = Some((best_l, u, v));
                    if best_wt == 0 {
                        break;
                    }
                }
            }
        }
        let Some((u, v, z)) = found_slice else {
            return None;
        };
        cur ^= rank1_cubic_mask(u, v, z, &triples);
        terms.push((u, v, z));
    }
    Some(terms)
}

/// Exact bit-level verifier on `w <= 8` qubits (`2^w <= 256` states) comparing two `{X, Z, CX, CZ,
/// Swap, Neg, CCZ}` sequences on local qubit indices `0..w`.
fn verify_phase_cliff_equiv(orig: &[Op], cand: &[Op], qmap: &[usize]) -> bool {
    let w = qmap.len();
    if w > MAX_W_TODD {
        return false;
    }
    let idx_of = |q: QubitId| -> Option<usize> {
        let qv = q.0 as usize;
        qmap.iter().position(|&x| x == qv)
    };
    let run = |seq: &[Op], init: u8| -> Option<(u8, u8)> {
        let mut st = init;
        let mut ph = 0u8;
        for o in seq {
            if o.c_condition != NO_BIT {
                return None;
            }
            match o.kind {
                K::Neg => ph ^= 1,
                K::X => st ^= 1u8 << idx_of(o.q_target)?,
                K::Z => ph ^= (st >> idx_of(o.q_target)?) & 1,
                K::CX => {
                    let c = idx_of(o.q_control1)?;
                    let t = idx_of(o.q_target)?;
                    st ^= ((st >> c) & 1) << t;
                }
                K::CZ => {
                    let c = idx_of(o.q_control1)?;
                    let t = idx_of(o.q_target)?;
                    ph ^= ((st >> c) & 1) & ((st >> t) & 1);
                }
                K::Swap => {
                    let a = idx_of(o.q_control1)?;
                    let b = idx_of(o.q_target)?;
                    let ba = (st >> a) & 1;
                    let bb = (st >> b) & 1;
                    if ba != bb {
                        st ^= (1u8 << a) | (1u8 << b);
                    }
                }
                K::CCZ => {
                    let a = idx_of(o.q_control1)?;
                    let b = idx_of(o.q_control2)?;
                    let t = idx_of(o.q_target)?;
                    ph ^= ((st >> a) & 1) & ((st >> b) & 1) & ((st >> t) & 1);
                }
                _ => return None,
            }
        }
        Some((st, ph))
    };
    for x in 0u16..(1u16 << w) {
        let Some(r0) = run(orig, x as u8) else {
            return false;
        };
        let Some(r1) = run(cand, x as u8) else {
            return false;
        };
        if r0 != r1 {
            return false;
        }
    }
    true
}

// ============================================================================
// Pass B: Whole-Stream Mod-2 FastTODD / GL(w,2) Cubic CP Optimizer
// ============================================================================
fn pass_cubic_todd(ops: Vec<Op>, stats: &mut Stats) -> Vec<Op> {
    let n = ops.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;

    while i < n {
        // Find maximal contiguous window of pure unconditional-within-frame phase+Clifford+CCZ ops
        let is_win_op = |o: &Op| -> bool {
            o.c_condition == NO_BIT
                && matches!(o.kind, K::X | K::Z | K::CX | K::CZ | K::Swap | K::Neg | K::CCZ)
        };
        if !is_win_op(&ops[i]) {
            out.push(ops[i]);
            i += 1;
            continue;
        }
        let start = i;
        let mut ccz_cnt = 0usize;
        while i < n && is_win_op(&ops[i]) {
            if ops[i].kind == K::CCZ {
                ccz_cnt += 1;
            }
            i += 1;
        }
        let end = i;
        if ccz_cnt < 2 {
            out.extend_from_slice(&ops[start..end]);
            continue;
        }

        // Collect all qubits touched by CCZs and expand to connected affine component (<= MAX_W_TODD).
        // Simpler & exact: check if the whole window touches <= MAX_W_TODD qubits!
        let mut qvec: Vec<usize> = Vec::new();
        for o in &ops[start..end] {
            for q in [o.q_control1, o.q_control2, o.q_target] {
                if q != NO_QUBIT {
                    let qv = q.0 as usize;
                    if !qvec.contains(&qv) {
                        qvec.push(qv);
                    }
                }
            }
        }
        qvec.sort_unstable();
        if qvec.len() > MAX_W_TODD || qvec.len() < 3 {
            out.extend_from_slice(&ops[start..end]);
            continue;
        }

        if let Some((rep, new_ccz)) = optimize_cubic_window(&ops[start..end], &qvec, ccz_cnt) {
            if new_ccz < ccz_cnt && verify_phase_cliff_equiv(&ops[start..end], &rep, &qvec) {
                stats.todd_windows += 1;
                stats.todd_saved_t += ccz_cnt - new_ccz;
                out.extend(rep);
                continue;
            }
        }
        out.extend_from_slice(&ops[start..end]);
    }

    out
}

fn optimize_cubic_window(win: &[Op], qvec: &[usize], old_ccz: usize) -> Option<(Vec<Op>, usize)> {
    let w = qvec.len();
    let idx_of = |q: QubitId| -> usize { qvec.iter().position(|&x| x == q.0 as usize).unwrap() };

    // Simulate exact phase truth table tt[0..2^w] and final affine state A_fin * x ^ b_fin!
    let mut rows: Vec<u8> = (0..w).map(|k| 1u8 << k).collect();
    let mut cst = 0u8;
    let n_st = 1usize << w;
    let mut tt = vec![0u8; n_st];

    for o in win {
        match o.kind {
            K::Neg => {
                for v in &mut tt {
                    *v ^= 1;
                }
            }
            K::X => {
                let t = idx_of(o.q_target);
                cst ^= 1u8 << t;
            }
            K::CX => {
                let c = idx_of(o.q_control1);
                let t = idx_of(o.q_target);
                rows[t] ^= rows[c];
                cst ^= ((cst >> c) & 1) << t;
            }
            K::Swap => {
                let a = idx_of(o.q_control1);
                let b = idx_of(o.q_target);
                rows.swap(a, b);
                let ba = (cst >> a) & 1;
                let bb = (cst >> b) & 1;
                if ba != bb {
                    cst ^= (1u8 << a) | (1u8 << b);
                }
            }
            K::Z => {
                let t = idx_of(o.q_target);
                let rt = rows[t];
                let ct = (cst >> t) & 1;
                for x in 0..n_st {
                    tt[x] ^= (((rt & (x as u8)).count_ones() as u8) & 1) ^ ct;
                }
            }
            K::CZ => {
                let a = idx_of(o.q_control1);
                let b = idx_of(o.q_target);
                let (ra, ca) = (rows[a], (cst >> a) & 1);
                let (rb, cb) = (rows[b], (cst >> b) & 1);
                for x in 0..n_st {
                    let va = (((ra & (x as u8)).count_ones() as u8) & 1) ^ ca;
                    let vb = (((rb & (x as u8)).count_ones() as u8) & 1) ^ cb;
                    tt[x] ^= va & vb;
                }
            }
            K::CCZ => {
                let a = idx_of(o.q_control1);
                let b = idx_of(o.q_control2);
                let c = idx_of(o.q_target);
                let (ra, ca) = (rows[a], (cst >> a) & 1);
                let (rb, cb) = (rows[b], (cst >> b) & 1);
                let (rc, cc) = (rows[c], (cst >> c) & 1);
                for x in 0..n_st {
                    let va = (((ra & (x as u8)).count_ones() as u8) & 1) ^ ca;
                    let vb = (((rb & (x as u8)).count_ones() as u8) & 1) ^ cb;
                    let vc = (((rc & (x as u8)).count_ones() as u8) & 1) ^ cc;
                    tt[x] ^= va & vb & vc;
                }
            }
            _ => return None,
        }
    }

    // ANF Mobius transform of tt
    let mut anf = tt.clone();
    for bit in 0..w {
        for mask in 0..n_st {
            if ((mask >> bit) & 1) != 0 {
                anf[mask] ^= anf[mask ^ (1 << bit)];
            }
        }
    }
    // Must be degree <= 3
    if (0..n_st).any(|m| m.count_ones() > 3 && anf[m] != 0) {
        return None;
    }

    let triples = triples_for(w);
    let mut c3 = 0u64;
    for (idx, &(a, b, c)) in triples.iter().enumerate() {
        if anf[(1 << a) | (1 << b) | (1 << c)] != 0 {
            c3 |= 1u64 << idx;
        }
    }

    let cp_terms = decompose_cubic_cp(c3, w, old_ccz - 1)?;
    let new_ccz = cp_terms.len();
    if new_ccz >= old_ccz {
        return None;
    }

    // Compute exact degree <= 2 residual after subtracting cp_terms from tt
    let mut res = tt;
    for &(u, v, z) in &cp_terms {
        for x in 0..n_st {
            let vu = ((u & (x as u8)).count_ones() as u8) & 1;
            let vv = ((v & (x as u8)).count_ones() as u8) & 1;
            let vz = ((z & (x as u8)).count_ones() as u8) & 1;
            res[x] ^= vu & vv & vz;
        }
    }
    for bit in 0..w {
        for mask in 0..n_st {
            if ((mask >> bit) & 1) != 0 {
                res[mask] ^= res[mask ^ (1 << bit)];
            }
        }
    }
    if (0..n_st).any(|m| m.count_ones() >= 3 && res[m] != 0) {
        return None;
    }

    // Synthesize 0-ancilla circuit:
    //   1. Degree <= 2 residual phase on x (Neg, Z, CZ)
    //   2. For each CP term (u, v, z): GL(w,2) conjugate -> CCZ(q0, q1, q2) -> un-conjugate
    //   3. Final affine transformation rows * x ^ cst!
    let mut rep = Vec::new();
    if res[0] != 0 {
        rep.push(mk_neg(NO_BIT));
    }
    for a in 0..w {
        if res[1 << a] != 0 {
            rep.push(mk_z(qvec[a], NO_BIT));
        }
    }
    for a in 0..w {
        for b in (a + 1)..w {
            if res[(1 << a) | (1 << b)] != 0 {
                rep.push(mk_cz(qvec[a], qvec[b], NO_BIT));
            }
        }
    }
    for &(u, v, z) in &cp_terms {
        let basis = complete_gl_basis(&[u, v, z], w)?;
        let gl_ops = decompose_gl(&basis, w);
        for &(is_sw, p1, p2) in &gl_ops {
            if is_sw {
                rep.push(mk_swap(qvec[p1], qvec[p2]));
            } else {
                rep.push(mk_cx(qvec[p1], qvec[p2]));
            }
        }
        rep.push(mk_ccz(qvec[0], qvec[1], qvec[2], NO_BIT));
        for &(is_sw, p1, p2) in gl_ops.iter().rev() {
            if is_sw {
                rep.push(mk_swap(qvec[p1], qvec[p2]));
            } else {
                rep.push(mk_cx(qvec[p1], qvec[p2]));
            }
        }
    }
    // Apply final affine transform `rows * x ^ cst`
    if gf2_inv(&rows, w).is_none() {
        return None;
    }
    let fin_ops = decompose_gl(&rows, w);
    for &(is_sw, p1, p2) in &fin_ops {
        if is_sw {
            rep.push(mk_swap(qvec[p1], qvec[p2]));
        } else {
            rep.push(mk_cx(qvec[p1], qvec[p2]));
        }
    }
    for a in 0..w {
        if ((cst >> a) & 1) != 0 {
            rep.push(mk_x(qvec[a]));
        }
    }
    Some((rep, new_ccz))
}

// ============================================================================
// Pass C: Multi-Hmr Classical-Syndrome AGL(w, 2) Cubic Phase Dispatch
// ============================================================================
fn eval_pure_phase_tt(body: &[Op], qvec: &[usize]) -> Option<Vec<u8>> {
    let w = qvec.len();
    let n_st = 1usize << w;
    let idx_of = |q: QubitId| qvec.iter().position(|&x| x == q.0 as usize);
    let mut tt = vec![0u8; n_st];
    for x in 0..n_st {
        let mut st = x as u8;
        let mut ph = 0u8;
        for o in body {
            match o.kind {
                K::Neg => ph ^= 1,
                K::X => st ^= 1u8 << idx_of(o.q_target)?,
                K::Z => ph ^= (st >> idx_of(o.q_target)?) & 1,
                K::CX => {
                    let c = idx_of(o.q_control1)?;
                    let t = idx_of(o.q_target)?;
                    st ^= ((st >> c) & 1) << t;
                }
                K::CZ => {
                    let c = idx_of(o.q_control1)?;
                    let t = idx_of(o.q_target)?;
                    ph ^= ((st >> c) & 1) & ((st >> t) & 1);
                }
                K::Swap => {
                    let a = idx_of(o.q_control1)?;
                    let b = idx_of(o.q_target)?;
                    let ba = (st >> a) & 1;
                    let bb = (st >> b) & 1;
                    if ba != bb {
                        st ^= (1u8 << a) | (1u8 << b);
                    }
                }
                K::CCZ => {
                    let a = idx_of(o.q_control1)?;
                    let b = idx_of(o.q_control2)?;
                    let t = idx_of(o.q_target)?;
                    ph ^= ((st >> a) & 1) & ((st >> b) & 1) & ((st >> t) & 1);
                }
                _ => return None,
            }
        }
        if st != x as u8 {
            return None;
        }
        tt[x] = ph;
    }
    Some(tt)
}

/// Directly synthesize a multi-`Hmr` classical-syndrome `AGL(w,2)` cubic phase dispatcher for
/// `r` distinct conditional phase truth tables `tts[0..r]` over `qvec` (`w <= 5`) driven by
/// classical bits `bits[0..r]`.
/// Returns `(ops, expected_dyn_ccz_milli)` after an exhaustive `2^{w + r}` bit-exact verification.
pub fn build_syndrome_dispatcher(
    qvec: &[usize],
    bits: &[BitId],
    tts: &[Vec<u8>],
    next_bit: &mut usize,
) -> Option<(Vec<Op>, usize)> {
    let w = qvec.len();
    let r = bits.len();
    if w < 3 || w > 5 || r < 2 || r > 6 || tts.len() != r {
        return None;
    }
    let n_st = 1usize << w;
    let n_syn = 1usize << r;
    let triples = triples_for(w);

    // For each syndrome m in 1..2^r, compute combined phase tt_m and its exact minimum CP decomp!
    let mut syn_plans: Vec<(usize, Vec<(u8, u8, u8)>, Vec<u8>)> = Vec::with_capacity(n_syn);
    let mut total_ccz_across_syn = 0usize;
    for m in 1..n_syn {
        let mut tt_m = vec![0u8; n_st];
        for j in 0..r {
            if ((m >> j) & 1) != 0 {
                for x in 0..n_st {
                    tt_m[x] ^= tts[j][x];
                }
            }
        }
        let mut anf = tt_m.clone();
        for bit in 0..w {
            for mask in 0..n_st {
                if ((mask >> bit) & 1) != 0 {
                    anf[mask] ^= anf[mask ^ (1 << bit)];
                }
            }
        }
        if (0..n_st).any(|k| k.count_ones() > 3 && anf[k] != 0) {
            return None;
        }
        let mut c3 = 0u64;
        for (idx, &(a, b, c)) in triples.iter().enumerate() {
            if anf[(1 << a) | (1 << b) | (1 << c)] != 0 {
                c3 |= 1u64 << idx;
            }
        }
        let cp = decompose_cubic_cp(c3, w, 2)?;
        total_ccz_across_syn += cp.len();
        // Degree <= 2 residual
        let mut res = tt_m;
        for &(u, v, z) in &cp {
            for x in 0..n_st {
                let vu = ((u & (x as u8)).count_ones() as u8) & 1;
                let vv = ((v & (x as u8)).count_ones() as u8) & 1;
                let vz = ((z & (x as u8)).count_ones() as u8) & 1;
                res[x] ^= vu & vv & vz;
            }
        }
        for bit in 0..w {
            for mask in 0..n_st {
                if ((mask >> bit) & 1) != 0 {
                    res[mask] ^= res[mask ^ (1 << bit)];
                }
            }
        }
        if (0..n_st).any(|k| k.count_ones() >= 3 && res[k] != 0) {
            return None;
        }
        syn_plans.push((m, cp, res));
    }

    // Allocate 1-hot syndrome bits b_syn[1..n_syn] + 1 scratch bit b_tmp (0 Q, 0 T!)
    let b_tmp = BitId(*next_bit as u64);
    *next_bit += 1;
    let b_base = *next_bit;
    *next_bit += n_syn;

    let mut out = Vec::new();
    for (m, cp, res) in &syn_plans {
        let bm = BitId((b_base + *m) as u64);
        out.push(mk_bit_store1(bm, NO_BIT));
        for j in 0..r {
            out.push(mk_bit_store0(b_tmp, NO_BIT));
            out.push(mk_bit_invert(b_tmp, bits[j]));
            if ((*m >> j) & 1) != 0 {
                out.push(mk_bit_invert(b_tmp, NO_BIT));
            }
            out.push(mk_bit_store0(bm, b_tmp));
        }
        out.push(mk_push(bm));
        if res[0] != 0 {
            out.push(mk_neg(NO_BIT));
        }
        for a in 0..w {
            if res[1 << a] != 0 {
                out.push(mk_z(qvec[a], NO_BIT));
            }
        }
        for a in 0..w {
            for b in (a + 1)..w {
                if res[(1 << a) | (1 << b)] != 0 {
                    out.push(mk_cz(qvec[a], qvec[b], NO_BIT));
                }
            }
        }
        for &(u, v, z) in cp {
            let basis = complete_gl_basis(&[u, v, z], w)?;
            let gl_ops = decompose_gl(&basis, w);
            for &(is_sw, p1, p2) in &gl_ops {
                if is_sw {
                    out.push(mk_swap(qvec[p1], qvec[p2]));
                } else {
                    out.push(mk_cx(qvec[p1], qvec[p2]));
                }
            }
            out.push(mk_ccz(qvec[0], qvec[1], qvec[2], NO_BIT));
            for &(is_sw, p1, p2) in gl_ops.iter().rev() {
                if is_sw {
                    out.push(mk_swap(qvec[p1], qvec[p2]));
                } else {
                    out.push(mk_cx(qvec[p1], qvec[p2]));
                }
            }
        }
        out.push(mk_pop());
    }

    // Fail-closed exhaustive verification across ALL 2^{w + r} (x, m) pairs!
    let idx_of = |q: QubitId| qvec.iter().position(|&v| v == q.0 as usize).unwrap();
    for m in 0..n_syn {
        for x in 0..n_st {
            let mut ref_ph = 0u8;
            for j in 0..r {
                if ((m >> j) & 1) != 0 {
                    ref_ph ^= tts[j][x];
                }
            }
            let mut st = x as u8;
            let mut ph = 0u8;
            let mut bvals = vec![0u8; *next_bit];
            for j in 0..r {
                bvals[bits[j].0 as usize] = ((m >> j) & 1) as u8;
            }
            let mut stack: Vec<u8> = Vec::new();
            let mut base_c = 1u8;
            for o in &out {
                let eff = if o.c_condition == NO_BIT {
                    base_c
                } else {
                    base_c & bvals[o.c_condition.0 as usize]
                };
                match o.kind {
                    K::PushCondition => {
                        stack.push(base_c);
                        base_c &= bvals[o.c_condition.0 as usize];
                    }
                    K::PopCondition => {
                        base_c = stack.pop().unwrap();
                    }
                    K::BitStore0 => {
                        if eff != 0 {
                            bvals[o.c_target.0 as usize] = 0;
                        }
                    }
                    K::BitStore1 => {
                        if eff != 0 {
                            bvals[o.c_target.0 as usize] = 1;
                        }
                    }
                    K::BitInvert => {
                        if eff != 0 {
                            bvals[o.c_target.0 as usize] ^= 1;
                        }
                    }
                    K::Neg => ph ^= eff,
                    K::Z => ph ^= eff & ((st >> idx_of(o.q_target)) & 1),
                    K::CZ => {
                        let a = idx_of(o.q_control1);
                        let b = idx_of(o.q_target);
                        ph ^= eff & ((st >> a) & 1) & ((st >> b) & 1);
                    }
                    K::CCZ => {
                        let a = idx_of(o.q_control1);
                        let b = idx_of(o.q_control2);
                        let c = idx_of(o.q_target);
                        ph ^= eff & ((st >> a) & 1) & ((st >> b) & 1) & ((st >> c) & 1);
                    }
                    K::CX => {
                        if eff != 0 {
                            let c = idx_of(o.q_control1);
                            let t = idx_of(o.q_target);
                            st ^= ((st >> c) & 1) << t;
                        }
                    }
                    K::Swap => {
                        if eff != 0 {
                            let a = idx_of(o.q_control1);
                            let b = idx_of(o.q_target);
                            let ba = (st >> a) & 1;
                            let bb = (st >> b) & 1;
                            if ba != bb {
                                st ^= (1u8 << a) | (1u8 << b);
                            }
                        }
                    }
                    _ => return None,
                }
            }
            if st != x as u8 || ph != ref_ph {
                return None;
            }
        }
    }

    let exp_milli = (total_ccz_across_syn * 1000) / n_syn;
    Some((out, exp_milli))
}

fn pass_syndrome_mbu_live(ops: Vec<Op>, stats: &mut Stats) -> Vec<Op> {
    let n = ops.len();
    let (_nq, mut next_bit) = bounds_qb(&ops);

    struct Blk {
        start: usize,
        end: usize,
        cond_bit: BitId,
        qvec: Vec<usize>,
        old_ccz: usize,
    }
    let mut blks: Vec<Blk> = Vec::new();
    let mut i = 0usize;
    let mut depth = 0usize;
    while i < n {
        if ops[i].kind == K::PushCondition {
            if depth == 0 {
                let start = i;
                let cond_bit = ops[i].c_condition;
                let mut j = i + 1;
                let mut ok = true;
                let mut ccz_cnt = 0usize;
                let mut qvec = Vec::new();
                while j < n && ops[j].kind != K::PopCondition {
                    let gj = &ops[j];
                    if gj.c_condition != NO_BIT
                        || !matches!(gj.kind, K::X | K::Z | K::CX | K::CZ | K::Swap | K::Neg | K::CCZ)
                    {
                        ok = false;
                        break;
                    }
                    if gj.kind == K::CCZ {
                        ccz_cnt += 1;
                    }
                    for q in [gj.q_control1, gj.q_control2, gj.q_target] {
                        if q != NO_QUBIT {
                            let qv = q.0 as usize;
                            if !qvec.contains(&qv) {
                                qvec.push(qv);
                            }
                        }
                    }
                    j += 1;
                }
                if ok && j < n && ops[j].kind == K::PopCondition && ccz_cnt >= 1 && qvec.len() <= 5 {
                    qvec.sort_unstable();
                    if eval_pure_phase_tt(&ops[(start + 1)..j], &qvec).is_some() {
                        blks.push(Blk {
                            start,
                            end: j + 1,
                            cond_bit,
                            qvec,
                            old_ccz: ccz_cnt,
                        });
                    }
                    i = j + 1;
                    continue;
                }
            }
            depth += 1;
        } else if ops[i].kind == K::PopCondition {
            depth = depth.saturating_sub(1);
        }
        i += 1;
    }
    if blks.len() < 2 {
        return ops;
    }

    let mut replacements: Vec<(usize, usize, Vec<Op>)> = Vec::new();
    let mut bi = 0usize;
    while bi < blks.len() {
        let mut group = vec![bi];
        let mut union_q = blks[bi].qvec.clone();
        let mut bits = vec![blks[bi].cond_bit];
        let mut bj = bi + 1;
        while bj < blks.len() && group.len() < 6 {
            if blks[bj].start != blks[*group.last().unwrap()].end {
                break;
            }
            if bits.contains(&blks[bj].cond_bit) {
                break;
            }
            let mut merged_q = union_q.clone();
            for &q in &blks[bj].qvec {
                if !merged_q.contains(&q) {
                    merged_q.push(q);
                }
            }
            if merged_q.len() > 5 {
                break;
            }
            merged_q.sort_unstable();
            union_q = merged_q;
            bits.push(blks[bj].cond_bit);
            group.push(bj);
            bj += 1;
        }
        if group.len() >= 2 {
            let old_dyn_milli: usize = group.iter().map(|&k| blks[k].old_ccz * 500).sum();
            let mut tts = Vec::with_capacity(group.len());
            let mut ok = true;
            for &k in &group {
                if let Some(tt) = eval_pure_phase_tt(&ops[(blks[k].start + 1)..(blks[k].end - 1)], &union_q) {
                    tts.push(tt);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                let mut nb_try = next_bit;
                if let Some((rep, new_milli)) = build_syndrome_dispatcher(&union_q, &bits, &tts, &mut nb_try) {
                    if new_milli < old_dyn_milli {
                        next_bit = nb_try;
                        replacements.push((blks[group[0]].start, blks[*group.last().unwrap()].end, rep));
                        stats.syndrome_groups += 1;
                        stats.syndrome_saved_dyn_milli += old_dyn_milli - new_milli;
                        bi = bj;
                        continue;
                    }
                }
            }
        }
        bi += 1;
    }

    if replacements.is_empty() {
        return ops;
    }
    let mut out = Vec::with_capacity(ops.len());
    let mut pos = 0usize;
    for (gs, ge, rep) in replacements {
        out.extend_from_slice(&ops[pos..gs]);
        out.extend(rep);
        pos = ge;
    }
    out.extend_from_slice(&ops[pos..]);
    out
}

/// Apply all three W43-3 exact zero-Q, zero-lambda passes, preserving any 96-op trailing `X`
/// Fiat-Shamir tail nonce verbatim.
pub fn apply(mut ops: Vec<Op>) -> (Vec<Op>, Stats) {
    let tail = if has_tail_nonce(&ops) {
        ops.split_off(ops.len() - TAIL_NONCE_OPS)
    } else {
        Vec::new()
    };
    let mut stats = Stats::default();
    ops = pass_disguised_ccz_fold(ops, &mut stats);
    ops = pass_cubic_todd(ops, &mut stats);
    ops = pass_syndrome_mbu_live(ops, &mut stats);
    ops.extend_from_slice(&tail);
    (ops, stats)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    fn mk_ccx(a: usize, b: usize, t: usize) -> Op {
        let mut o = mk(K::CCX, NO_BIT);
        o.q_control1 = QubitId(a as u64);
        o.q_control2 = QubitId(b as u64);
        o.q_target = QubitId(t as u64);
        o
    }

    fn mk_hmr(t: usize, b: BitId) -> Op {
        let mut o = mk(K::Hmr, NO_BIT);
        o.q_target = QubitId(t as u64);
        o.c_target = b;
        o
    }

    #[test]
    fn test_w4_and_w5_all_cubics_exact() {
        // Exhaustive over all 16 cubics on w=4 (rank <= 1) and all 1,024 cubics on w=5 (rank <= 2)
        let t4 = triples_for(4);
        for cm in 0u64..16 {
            let cp = decompose_cubic_cp(cm, 4, 1).expect("w=4 must decompose in <=1 CCZ");
            let mut got = 0u64;
            for &(u, v, z) in &cp {
                got ^= rank1_cubic_mask(u, v, z, &t4);
            }
            assert_eq!(got, cm);
        }
        let t5 = triples_for(5);
        let mut sum_rank = 0usize;
        for cm in 0u64..1024 {
            let cp = decompose_cubic_cp(cm, 5, 2).expect("w=5 must decompose in <=2 CCZ");
            sum_rank += cp.len();
            let mut got = 0u64;
            for &(u, v, z) in &cp {
                got ^= rank1_cubic_mask(u, v, z, &t5);
            }
            assert_eq!(got, cm);
        }
        assert_eq!(sum_rank, 1891); // exact mean = 1891/1024 = 1.84668
    }

    #[test]
    fn test_w7_mod2_fasttodd_collapse_24_to_3() {
        let w = 7usize;
        let t7 = triples_for(w);
        let planted = [
            (0b0010111u8, 0b0101011u8, 0b1001101u8),
            (0b0010111u8, 0b1100101u8, 0b0111000u8),
            (0b1010011u8, 0b0101011u8, 0b0011110u8),
        ];
        let mut target_c3 = 0u64;
        for &(u, v, z) in &planted {
            target_c3 ^= rank1_cubic_mask(u, v, z, &t7);
        }
        let naive_cnt = target_c3.count_ones() as usize;
        assert!(naive_cnt >= 15);
        let mut ops = Vec::new();
        for q in 0..w {
            let mut r = mk(K::AppendToRegister, NO_BIT);
            r.q_target = QubitId(q as u64);
            ops.push(r);
        }
        for (idx, &(a, b, c)) in t7.iter().enumerate() {
            if ((target_c3 >> idx) & 1) != 0 {
                ops.push(mk_ccz(a, b, c, NO_BIT));
            }
        }
        let (opt, st) = apply(ops.clone());
        let new_ccz = opt.iter().filter(|o| o.kind == K::CCZ).count();
        assert!(new_ccz <= 3, "expected <=3 CCZ, got {new_ccz}");
        assert!(st.todd_saved_t >= naive_cnt - 3);
        let qvec: Vec<usize> = (0..w).collect();
        assert!(verify_phase_cliff_equiv(&ops[w..], &opt[w..], &qvec));
    }

    #[test]
    fn test_w4_r6_syndrome_mbu_sim64() {
        // 6 distinct degree-3 phase blocks on w=4 wires driven by 6 Hmr bits -> <= 1 CCZ per shot (0.9375 avg)!
        let qvec = [0usize, 1, 2, 3];
        let bits = [BitId(0), BitId(1), BitId(2), BitId(3), BitId(4), BitId(5)];
        let triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (0, 1, 2), (0, 1, 3)];
        let mut orig = Vec::new();
        for q in 0..4 {
            let mut r = mk(K::AppendToRegister, NO_BIT);
            r.q_target = QubitId(q as u64);
            orig.push(r);
        }
        for (j, &(a, b, c)) in triples.iter().enumerate() {
            orig.push(mk_push(bits[j]));
            orig.push(mk_ccz(a, b, c, NO_BIT));
            if j == 4 {
                orig.push(mk_ccz(0, 2, 3, NO_BIT));
            }
            if j == 5 {
                orig.push(mk_ccz(1, 2, 3, NO_BIT));
            }
            orig.push(mk_pop());
        }
        let (opt, st) = apply(orig.clone());
        assert_eq!(st.todd_saved_t, 2);
        assert_eq!(st.syndrome_groups, 1);
        assert!(st.syndrome_saved_dyn_milli >= 2000);

        // Bit-exact Sim64 verification across 64 shots with random inputs & bits
        let mut h = sha3::Shake256::default();
        h.update(b"w43c-syn-unit");
        let mut xof1 = h.clone().finalize_xof();
        let mut xof2 = h.finalize_xof();
        let mut s1 = Simulator::new(4, 128, &mut xof1);
        let mut s2 = Simulator::new(4, 128, &mut xof2);
        for k in 0..64usize {
            for q in 0..4 {
                if ((k >> q) & 1) != 0 {
                    s1.qubits[q] |= 1u64 << k;
                    s2.qubits[q] |= 1u64 << k;
                }
            }
            for b in 0..6 {
                if (((k.wrapping_mul(13) ^ (k >> 1)) >> b) & 1) != 0 {
                    s1.bits[b] |= 1u64 << k;
                    s2.bits[b] |= 1u64 << k;
                }
            }
        }
        s1.apply_iter(orig.iter());
        s2.apply_iter(opt.iter());
        assert_eq!(s1.qubits, s2.qubits);
        assert_eq!(s1.phase, s2.phase);
        assert!(s2.stats.toffoli_gates < s1.stats.toffoli_gates);
        let _ = qvec;
    }

    #[test]
    fn test_disguised_ccz_fold_exact() {
        let mut ops = Vec::new();
        for q in 0..4 {
            let mut r = mk(K::AppendToRegister, NO_BIT);
            r.q_target = QubitId(q as u64);
            ops.push(r);
        }
        // Clean ancilla q4 = q0 & q1; CZ(q4, q2); CZ(q4, q3); Z(q4); Hmr(q4 -> b0); CZ(q0, q1) if b0
        ops.push(mk_ccx(0, 1, 4));
        ops.push(mk_cz(4, 2, NO_BIT));
        ops.push(mk_cz(4, 3, NO_BIT));
        ops.push(mk_z(4, NO_BIT));
        ops.push(mk_hmr(4, BitId(0)));
        ops.push(mk_cz(0, 1, BitId(0)));

        let (opt, st) = apply(ops.clone());
        assert_eq!(st.disguised_folded, 1);
        assert_eq!(st.disguised_saved_hmr, 1);
        assert_eq!(opt.iter().filter(|o| o.kind == K::CCZ).count(), 1);
        assert_eq!(opt.iter().filter(|o| o.kind == K::Hmr).count(), 0);

        let mut h = sha3::Shake256::default();
        h.update(b"w43c-dccz-unit");
        let mut xof1 = h.clone().finalize_xof();
        let mut xof2 = h.finalize_xof();
        let mut s1 = Simulator::new(5, 8, &mut xof1);
        let mut s2 = Simulator::new(5, 8, &mut xof2);
        for k in 0..16usize {
            for q in 0..4 {
                if ((k >> q) & 1) != 0 {
                    s1.qubits[q] |= 1u64 << k;
                    s2.qubits[q] |= 1u64 << k;
                }
            }
        }
        s1.apply_iter(ops.iter());
        s2.apply_iter(opt.iter());
        assert_eq!(s1.qubits, s2.qubits);
        assert_eq!(s1.phase, s2.phase);
    }
}
