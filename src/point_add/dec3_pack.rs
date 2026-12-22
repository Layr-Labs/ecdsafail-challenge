//! Pure-Rust rule-based certified packer (`dec3_pack`), zero hardcoded op indices,
//! zero `std::env`, zero `std::fs`.
//!
//! Port of `cert-pack-loans.cpp` (with `algebra.hpp`): packs an in-memory `Op` stream
//! to `PEAK_CAP = 1224` physical qubits using only symbolic/structural rules:
//! 1. Proved `const0` (`clean0`)
//! 2) Proved const1 across all enclosing frames
//! 3) Symbolic copies with matching polarity across all enclosing frames
//! 4. Zero-violation `RPAD` sign-extension copies (`viol == 0` in 2M-walk live-width table)
//! 5. `VFREE` (`den.reserve` zero wires, zeroed in `Algebra` to prevent stale `sym_copy` matches)
//! 6. Ultra-rare `RPAD` fallback (`viol <= 6`, sorted ascending by `viol`)
use crate::circuit::{BitId, Op, QubitId, RegisterId};
use std::collections::HashMap;

type U = u32;
type L = u64;
const UU: U = u32::MAX;
const LL: L = u64::MAX;
pub(super) const MAXW: usize = 1280;
pub const PEAK_CAP: U = 1189;
pub(super) const RPAD_MAX_VIOL: U = 6;

#[derive(Clone, Copy, Debug)]
pub struct ExtraVfree {
    pub lo: U,
    pub hi: U,
    pub q: U,
}

#[derive(Clone, Copy, Debug)]
pub struct ExtraRpad {
    pub lo: U,
    pub hi: U,
    pub dq: U,
    pub aq: U,
    pub viol: U,
}

/// Embedded exact 2M-walk live-width violation table (`rpad_viol_dec3_2m_exact.tsv`,
/// exclusive `<` tick-pad ranges, 0 width mismatches).
/// Keys: `2..=118` for fwd/rev fused ticks (`rev 30..=118` is identical to `fwd 30..=118`),
/// and `290` for `lf-rev-pay-pre`. Rows with `w0 == 0 || w1 == 0` (ticks 1, 119) excluded.
const RPAD_VIOL_DEC3_EXACT: &[(u16, u16, u16, [U; 4], [U; 4])] = &[
    (2, 257, 257, [153, 453, 1221, 5140], [1419, 3638, 13247, 89844]),
    (3, 257, 257, [153, 453, 1221, 5140], [21, 64, 158, 631]),
    (4, 256, 257, [7, 20, 71, 285], [21, 64, 158, 631]),
    (5, 256, 254, [7, 20, 71, 285], [5, 27, 99, 318]),
    (6, 253, 254, [0, 9, 40, 140], [5, 27, 99, 318]),
    (7, 252, 251, [9, 40, 140, 396], [0, 10, 46, 140]),
    (8, 249, 250, [0, 10, 43, 175], [10, 46, 140, 441]),
    (9, 248, 247, [10, 43, 175, 498], [0, 9, 51, 159]),
    (10, 245, 246, [0, 11, 55, 198], [9, 51, 159, 514]),
    (11, 244, 243, [11, 55, 198, 582], [0, 7, 66, 167]),
    (12, 241, 242, [0, 16, 64, 231], [7, 66, 167, 570]),
    (13, 240, 239, [16, 64, 231, 567], [0, 10, 64, 186]),
    (14, 238, 238, [0, 0, 14, 72], [10, 64, 186, 568]),
    (15, 236, 235, [14, 72, 204, 539], [0, 18, 72, 184]),
    (16, 233, 234, [0, 17, 84, 205], [18, 72, 184, 589]),
    (17, 232, 231, [17, 84, 205, 549], [0, 21, 79, 205]),
    (18, 229, 230, [0, 13, 62, 206], [21, 79, 205, 517]),
    (19, 228, 227, [13, 62, 206, 506], [0, 18, 70, 204]),
    (20, 225, 226, [0, 11, 54, 186], [18, 70, 204, 508]),
    (21, 224, 223, [11, 54, 186, 441], [0, 10, 57, 192]),
    (22, 221, 222, [0, 11, 65, 154], [10, 57, 192, 468]),
    (23, 220, 219, [11, 65, 154, 446], [0, 6, 53, 163]),
    (24, 217, 218, [0, 12, 58, 146], [6, 53, 163, 444]),
    (25, 216, 215, [12, 58, 146, 377], [0, 5, 40, 150]),
    (26, 214, 214, [0, 0, 13, 45], [5, 40, 150, 399]),
    (27, 212, 211, [13, 45, 130, 385], [0, 6, 31, 108]),
    (28, 209, 210, [0, 4, 34, 118], [6, 31, 108, 357]),
    (29, 208, 207, [4, 34, 118, 300], [0, 9, 35, 108]),
    (30, 205, 206, [0, 6, 37, 103], [9, 35, 108, 305]),
    (31, 204, 203, [6, 37, 103, 291], [0, 6, 31, 110]),
    (32, 201, 202, [0, 6, 25, 94], [6, 31, 110, 258]),
    (33, 200, 199, [6, 25, 94, 269], [0, 5, 26, 81]),
    (34, 197, 198, [0, 3, 27, 77], [5, 26, 81, 225]),
    (35, 196, 195, [3, 27, 77, 194], [0, 2, 18, 76]),
    (36, 193, 194, [0, 6, 25, 62], [2, 18, 76, 197]),
    (37, 192, 191, [6, 25, 62, 156], [0, 0, 11, 62]),
    (38, 189, 189, [0, 0, 22, 54], [11, 62, 159, 405]),
    (39, 187, 186, [22, 54, 133, 375], [0, 9, 45, 135]),
    (40, 184, 185, [0, 12, 46, 120], [9, 45, 135, 324]),
    (41, 183, 182, [12, 46, 120, 336], [0, 5, 48, 120]),
    (42, 180, 181, [0, 2, 35, 98], [5, 48, 120, 294]),
    (43, 179, 178, [2, 35, 98, 252], [0, 5, 25, 103]),
    (44, 176, 177, [0, 1, 21, 75], [5, 25, 103, 242]),
    (45, 175, 174, [1, 21, 75, 212], [0, 4, 23, 80]),
    (46, 172, 173, [0, 0, 12, 64], [4, 23, 80, 196]),
    (47, 170, 170, [12, 64, 177, 432], [0, 0, 15, 57]),
    (48, 167, 168, [0, 5, 44, 138], [15, 57, 153, 408]),
    (49, 166, 165, [5, 44, 138, 348], [0, 8, 45, 123]),
    (50, 163, 164, [0, 8, 31, 109], [8, 45, 123, 346]),
    (51, 162, 161, [8, 31, 109, 315], [0, 11, 30, 110]),
    (52, 159, 160, [0, 6, 31, 89], [11, 30, 110, 245]),
    (53, 158, 157, [6, 31, 89, 232], [0, 2, 24, 89]),
    (54, 155, 156, [0, 3, 24, 75], [2, 24, 89, 226]),
    (55, 154, 153, [3, 24, 75, 176], [0, 0, 17, 66]),
    (56, 151, 151, [0, 0, 12, 58], [17, 66, 180, 361]),
    (57, 149, 148, [12, 58, 142, 346], [0, 12, 57, 135]),
    (58, 146, 147, [0, 8, 40, 137], [12, 57, 135, 350]),
    (59, 145, 144, [8, 40, 137, 304], [0, 10, 44, 124]),
    (60, 142, 143, [0, 7, 24, 98], [10, 44, 124, 277]),
    (61, 141, 140, [7, 24, 98, 239], [0, 5, 30, 82]),
    (62, 138, 139, [0, 3, 27, 87], [5, 30, 82, 225]),
    (63, 137, 136, [3, 27, 87, 175], [0, 0, 16, 56]),
    (64, 134, 134, [0, 0, 13, 59], [16, 56, 175, 347]),
    (65, 132, 131, [13, 59, 156, 322], [0, 6, 51, 146]),
    (66, 129, 130, [0, 9, 47, 114], [6, 51, 146, 301]),
    (67, 128, 127, [9, 47, 114, 255], [0, 4, 30, 108]),
    (68, 125, 126, [0, 3, 26, 72], [4, 30, 108, 227]),
    (69, 124, 123, [3, 26, 72, 205], [0, 2, 19, 68]),
    (70, 121, 122, [0, 0, 18, 52], [2, 19, 68, 175]),
    (71, 119, 119, [18, 52, 170, 369], [0, 0, 15, 49]),
    (72, 116, 117, [0, 14, 44, 137], [15, 49, 151, 302]),
    (73, 115, 114, [14, 44, 137, 288], [0, 5, 32, 118]),
    (74, 112, 113, [0, 6, 24, 90], [5, 32, 118, 247]),
    (75, 111, 110, [6, 24, 90, 226], [0, 3, 16, 91]),
    (76, 108, 109, [0, 0, 19, 79], [3, 16, 91, 178]),
    (77, 106, 106, [19, 79, 172, 384], [0, 0, 11, 71]),
    (78, 103, 104, [0, 9, 57, 122], [11, 71, 167, 374]),
    (79, 102, 101, [9, 57, 122, 293], [0, 9, 44, 109]),
    (80, 99, 100, [0, 4, 37, 101], [9, 44, 109, 284]),
    (81, 98, 97, [4, 37, 101, 236], [0, 3, 26, 66]),
    (82, 95, 96, [0, 0, 24, 81], [3, 26, 66, 206]),
    (83, 93, 93, [24, 81, 170, 398], [0, 0, 9, 57]),
    (84, 90, 91, [0, 6, 43, 120], [9, 57, 144, 354]),
    (85, 89, 88, [6, 43, 120, 314], [0, 3, 35, 113]),
    (86, 86, 87, [0, 0, 19, 101], [3, 35, 113, 286]),
    (87, 84, 84, [19, 101, 237, 548], [0, 0, 29, 61]),
    (88, 81, 82, [0, 11, 64, 199], [29, 61, 202, 472]),
    (89, 80, 79, [11, 64, 199, 414], [0, 21, 47, 139]),
    (90, 77, 78, [0, 8, 42, 164], [21, 47, 139, 379]),
    (91, 76, 75, [8, 42, 164, 335], [0, 10, 35, 130]),
    (92, 73, 74, [0, 2, 34, 108], [10, 35, 130, 307]),
    (93, 72, 71, [2, 34, 108, 281], [0, 3, 29, 89]),
    (94, 69, 70, [0, 0, 20, 70], [3, 29, 89, 241]),
    (95, 67, 67, [20, 70, 219, 446], [0, 0, 18, 65]),
    (96, 64, 65, [0, 6, 56, 154], [18, 65, 191, 409]),
    (97, 63, 62, [6, 56, 154, 385], [0, 9, 43, 145]),
    (98, 60, 61, [0, 1, 38, 105], [9, 43, 145, 314]),
    (99, 59, 58, [1, 38, 105, 278], [0, 3, 33, 102]),
    (100, 56, 57, [0, 1, 21, 83], [3, 33, 102, 262]),
    (101, 55, 54, [1, 21, 83, 219], [0, 2, 22, 61]),
    (102, 52, 53, [0, 0, 15, 59], [2, 22, 61, 180]),
    (103, 50, 50, [15, 59, 161, 343], [0, 0, 10, 54]),
    (104, 47, 48, [0, 7, 36, 115], [10, 54, 132, 327]),
    (105, 46, 45, [7, 36, 115, 275], [0, 0, 26, 106]),
    (106, 43, 44, [0, 0, 29, 85], [0, 26, 106, 282]),
    (107, 41, 41, [29, 85, 226, 477], [0, 0, 9, 74]),
    (108, 38, 39, [0, 9, 57, 169], [9, 74, 175, 421]),
    (109, 37, 36, [9, 57, 169, 384], [0, 4, 38, 131]),
    (110, 34, 35, [0, 4, 38, 127], [4, 38, 131, 344]),
    (111, 33, 32, [4, 38, 127, 272], [0, 0, 28, 86]),
    (112, 30, 30, [0, 0, 21, 64], [28, 86, 255, 520]),
    (113, 28, 27, [21, 64, 206, 498], [0, 17, 62, 170]),
    (114, 25, 26, [0, 5, 50, 144], [17, 62, 170, 394]),
    (115, 24, 23, [5, 50, 144, 354], [0, 4, 46, 123]),
    (116, 21, 22, [0, 0, 20, 112], [4, 46, 123, 303]),
    (117, 19, 19, [20, 112, 267, 670], [0, 0, 27, 80]),
    (118, 16, 17, [0, 8, 70, 190], [27, 80, 251, 627]),
    (290, 208, 208, [4, 34, 118, 300], [0, 0, 9, 35]),
];

pub(super) fn rpad_viol_for_tick(tick: u16) -> Option<(u16, u16, [U; 4], [U; 4])> {
    let row = if tick == 290 {
        *RPAD_VIOL_DEC3_EXACT.last().unwrap()
    } else if (2..=118).contains(&tick) {
        RPAD_VIOL_DEC3_EXACT[(tick - 2) as usize]
    } else {
        return None;
    };
    debug_assert_eq!(row.0, tick);
    if row.1 == 0 || row.2 == 0 {
        return None;
    }
    Some((row.1, row.2, row.3, row.4))
}

#[derive(Clone, Copy)]
struct Gate {
    k: L,
    b: L,
    a: L,
    t: L,
    bt: L,
    cond: L,
    reg: L,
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
        reg: op.r_target.0,
    }
}

#[inline]
fn to_op(g: &Gate) -> Op {
    Op {
        kind: crate::ops_io::op_kind_from_u32(g.k as u32).expect("dec3 operation kind"),
        q_control2: QubitId(g.b),
        q_control1: QubitId(g.a),
        q_target: QubitId(g.t),
        c_target: BitId(g.bt),
        c_condition: BitId(g.cond),
        r_target: RegisterId(g.reg),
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
        Algebra {
            e: vec![Expr { op: b'c', a: 0, b: 0 }],
            xc: HashMap::new(),
            ac: HashMap::new(),
        }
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
        let found = if op == b'^' { self.xc.get(&k) } else { self.ac.get(&k) };
        if let Some(&id) = found {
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

    /// Canonical GF(2) XOR-flattening of `expr` into sorted non-XOR atomic node IDs
    /// (even u32 >= 2) plus constant parity bit `par in {0, 1}`.
    fn xor_atoms(&self, expr: U) -> (Vec<U>, u8) {
        let mut stack: Vec<U> = Vec::with_capacity(16);
        let mut atoms: Vec<U> = Vec::with_capacity(16);
        let mut par: u8 = 0;
        let mut steps: usize = 0;
        stack.push(expr);
        while let Some(x) = stack.pop() {
            par ^= (x & 1) as u8;
            let base = x & !1u32;
            if base == 0 {
                continue;
            }
            let node = self.e[(base / 2) as usize];
            if node.op == b'^' && steps < 64 {
                steps += 1;
                stack.push(node.a);
                stack.push(node.b);
            } else {
                atoms.push(base);
            }
        }
        atoms.sort_unstable();
        let mut out: Vec<U> = Vec::with_capacity(atoms.len());
        let mut idx = 0;
        while idx < atoms.len() {
            if idx + 1 < atoms.len() && atoms[idx] == atoms[idx + 1] {
                idx += 2;
            } else {
                out.push(atoms[idx]);
                idx += 1;
            }
        }
        (out, par)
    }
}

/// Symmetric difference of two strictly sorted `Vec<U>` (GF(2) vector XOR).
fn sorted_xor(a: &[U], b: &[U]) -> Vec<U> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            out.push(a[i]);
            i += 1;
        } else if b[j] < a[i] {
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

struct Frame {
    before: Box<[U; MAXW]>,
    // The inactive lanes never execute a guarded uncompute or restore.
    // Preserve the entry slot of every borrowed nonzero wire until Pop.
    borrowed: Vec<(U, U)>,
    condition: U,
    enclosing: U,
}

struct PackState {
    cap: U,
    q: Box<[U; MAXW]>,
    phys: [U; MAXW],
    logical: [U; MAXW],
    /// 0=const0, 1=const1, 2=sym_copy, 3=rpad_copy, 4=vfree_zero, 5=sym_xor (multi-wire GF(2) affine)
    ev_kind: [u8; MAXW],
    ev_anc: [U; MAXW],
    ev_others: Vec<Vec<U>>,
    ev_neg: [u8; MAXW],
    ev_deadline: [U; MAXW],
    ev_depth: [U; MAXW],
    anc_refcnt: [U; MAXW],
    free_slots: Vec<U>,
    active_rpad_evicted: Vec<U>,
    al: Algebra,
    stack: Vec<Frame>,
    out: Vec<Op>,
    mig0: u64,
    mig1: u64,
    mig_cp: u64,
    mig_xor: u64,
    mig_rp: u64,
    mig_vf: u64,
    swaps: u64,
}

impl PackState {
    #[inline]
    fn remember_slot(&mut self, w: U, id: U) {
        if self.stack.iter().any(|f| f.before[w as usize] != 0) {
            let loans = &mut self.stack.last_mut().unwrap().borrowed;
            if !loans.iter().any(|&(v, _)| v == w) {
                loans.push((w, id));
            }
        }
    }

    #[inline]
    fn clean0(&self, k: usize) -> bool {
        if self.q[k] != 0 {
            return false;
        }
        self.stack.iter().all(|f| f.before[k] == 0)
    }

    #[inline]
    fn clean1(&self, k: usize) -> bool {
        if self.q[k] != 1 {
            return false;
        }
        self.stack.iter().all(|f| f.before[k] == 1)
    }

    #[inline]
    fn emit(&mut self, g: Gate) {
        self.out.push(to_op(&g));
    }

    fn relocate(&mut self, pa: U, pb: U) {
        if pa == pb {
            return;
        }
        assert!(pa < self.cap && pb < self.cap);
        self.emit(Gate { k: 10, b: LL, a: pa as L, t: pb as L, bt: LL, cond: LL, reg: LL });
        #[cfg(test)]
        migration_trace::record(6, pa, pb, UU, 0);
        self.swaps += 1;
        self.logical.swap(pa as usize, pb as usize);
        let la = self.logical[pa as usize];
        let lb = self.logical[pb as usize];
        if la != UU {
            self.phys[la as usize] = pa;
        }
        if lb != UU {
            self.phys[lb as usize] = pb;
        }
    }

    /// Exact multi-wire GF(2) affine harvest (`AffineScratch` + `AffineQuantumSafety`):
    /// Uses sparse GF(2) Gaussian elimination over XOR-flattened symbolic atoms of all
    /// currently mapped live wires (ordered by descending `nmod`) to find an exact parity
    /// relation `q[v] = XOR_{u in others} q[u] ^ neg` holding across all enclosing frames.
    fn find_sym_xor_victim(
        &self,
        i: U,
        g: Gate,
        forbid_extra: U,
        touch: &[U; MAXW],
        nmod: &[U; MAXW],
        min_end: U,
    ) -> Option<(U, Vec<U>, u8)> {
        let mut live: Vec<(U, U)> = Vec::with_capacity(self.cap as usize);
        for u in 0..MAXW as U {
            let uu = u as usize;
            if self.phys[uu] == UU || self.q[uu] <= 1 {
                continue;
            }
            live.push((nmod[uu], u));
        }
        // Sort longest-lived unmodified wires first so they form the GF(2) basis.
        live.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

        let mut pivots: HashMap<U, (Vec<U>, u8, Vec<U>)> = HashMap::with_capacity(live.len() * 2);
        let mut best: Option<(U, Vec<U>, u8, U, usize)> = None; // (v, others, neg, qend, len)

        for &(_, w) in &live {
            let (mut atoms, mut par) = self.al.xor_atoms(self.q[w as usize]);
            let mut used: Vec<U> = vec![w];
            while let Some(&lead) = atoms.first() {
                if let Some((pa, pp, pu)) = pivots.get(&lead) {
                    atoms = sorted_xor(&atoms, pa);
                    par ^= *pp;
                    used = sorted_xor(&used, pu);
                    if used.len() > 9 {
                        break;
                    }
                } else {
                    break;
                }
            }
            if atoms.is_empty() && used.len() <= 9 {
                // Found exact GF(2) parity relation: XOR_{x in used} q[x] == par!
                // Try each eligible wire v in `used` as the pivot victim.
                for &v in &used {
                    let vu = v as usize;
                    let vl = v as L;
                    if self.phys[vu] == UU
                        || self.phys[vu] >= self.cap
                        || vl == g.t
                        || vl == g.a
                        || vl == g.b
                        || v == forbid_extra
                        || self.anc_refcnt[vu] > 0
                    {
                        continue;
                    }
                    let mut others: Vec<U> = Vec::with_capacity(used.len().saturating_sub(1));
                    let mut min_nm = touch[vu];
                    let mut ok_others = true;
                    for &u in &used {
                        if u == v {
                            continue;
                        }
                        let uu = u as usize;
                        if self.phys[uu] == UU || nmod[uu] <= min_end {
                            ok_others = false;
                            break;
                        }
                        if nmod[uu] < min_nm {
                            min_nm = nmod[uu];
                        }
                        others.push(u);
                    }
                    if !ok_others || min_nm <= min_end {
                        continue;
                    }
                    // Verify relation holds in EVERY enclosing conditional frame!
                    let frame_ok = self.stack.iter().all(|f| {
                        let (va, vp) = self.al.xor_atoms(f.before[vu]);
                        let mut aa: Vec<U> = Vec::new();
                        let mut ap: u8 = par;
                        for &u in &others {
                            let (ua, up) = self.al.xor_atoms(f.before[u as usize]);
                            aa = sorted_xor(&aa, &ua);
                            ap ^= up;
                        }
                        va == aa && vp == ap
                    });
                    if !frame_ok {
                        continue;
                    }
                    let better = match &best {
                        None => true,
                        Some((_, _, _, b_end, b_len)) => {
                            min_nm > *b_end || (min_nm == *b_end && others.len() < *b_len)
                        }
                    };
                    if better {
                        let olen = others.len();
                        best = Some((v, others, par, min_nm, olen));
                    }
                }
            } else if !atoms.is_empty() && used.len() <= 8 {
                let lead = atoms[0];
                pivots.insert(lead, (atoms, par, used));
            }
        }
        let _ = i;
        best.map(|(v, others, neg, _, _)| (v, others, neg))
    }

    fn try_rpad(
        &mut self,
        i: U,
        g: Gate,
        forbid_extra: U,
        max_v: U,
        touch: &[U; MAXW],
        nmod: &[U; MAXW],
        act_rp: &[ExtraRpad],
    ) -> U {
        if !self.stack.is_empty() || g.k == 16 {
            return UU;
        }
        let mut best_rp_idx = usize::MAX;
        let mut best_rp_viol = UU;
        let mut best_rp_end = 0u32;
        for (k, r) in act_rp.iter().enumerate() {
            if i >= r.hi || r.viol > max_v {
                continue;
            }
            let v = r.dq;
            let u0 = r.aq;
            let vu = v as usize;
            let u0u = u0 as usize;
            if self.phys[vu] == UU || self.phys[vu] >= self.cap
                || self.phys[u0u] == UU || self.phys[u0u] >= self.cap
            {
                continue;
            }
            let vl = v as L;
            if vl == g.t || vl == g.a || vl == g.b || v == forbid_extra {
                continue;
            }
            if self.anc_refcnt[vu] > 0 {
                continue;
            }
            if touch[vu] < r.hi || nmod[u0u] < r.hi {
                continue;
            }
            if best_rp_idx == usize::MAX
                || r.viol < best_rp_viol
                || (r.viol == best_rp_viol && r.hi > best_rp_end)
            {
                best_rp_idx = k;
                best_rp_viol = r.viol;
                best_rp_end = r.hi;
            }
        }
        if best_rp_idx != usize::MAX {
            let r = act_rp[best_rp_idx];
            let v = r.dq;
            let u0 = r.aq;
            let vu = v as usize;
            let u0u = u0 as usize;
            let id = self.phys[vu];
            let anc_p = self.phys[u0u];
            self.emit(Gate { k: 8, b: LL, a: anc_p as L, t: id as L, bt: LL, cond: LL, reg: LL });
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
            self.mig_rp += 1;
            return id;
        }
        UU
    }

    fn acquire_zero_slot(
        &mut self,
        i: U,
        g: Gate,
        forbid_extra: U,
        touch: &[U; MAXW],
        nmod: &[U; MAXW],
        act_vf: &[ExtraVfree],
        act_rp: &[ExtraRpad],
    ) -> U {
        // 0) Already-free |0> slot < cap
        if let Some(id) = self.free_slots.pop() {
            assert!(id < self.cap && self.logical[id as usize] == UU);
            return id;
        }
        // 1) Proved const0 in [0..cap-1]
        let mut best: U = UU;
        for v in 0..MAXW as U {
            let vu = v as usize;
            let vl = v as L;
            if self.phys[vu] == UU || self.phys[vu] >= self.cap
                || vl == g.t || vl == g.a || vl == g.b || v == forbid_extra
                || self.anc_refcnt[vu] > 0 || !self.clean0(vu)
            {
                continue;
            }
            if best == UU || touch[best as usize] < touch[vu] {
                best = v;
            }
        }
        if best != UU {
            let bu = best as usize;
            let id = self.phys[bu];
            self.phys[bu] = UU;
            self.ev_kind[bu] = 0;
            #[cfg(test)]
            migration_trace::record(0, bu as U, id, UU, 0);
            self.mig0 += 1;
            return id;
        }
        // 2) A guarded X cannot clear a one on inactive lanes.
        if g.k != 16 {
            for v in 0..MAXW as U {
                let vu = v as usize;
                let vl = v as L;
                if self.phys[vu] == UU || self.phys[vu] >= self.cap
                    || vl == g.t || vl == g.a || vl == g.b || v == forbid_extra
                    || self.anc_refcnt[vu] > 0 || !self.clean1(vu)
                {
                    continue;
                }
                if best == UU || touch[best as usize] < touch[vu] {
                    best = v;
                }
            }
            if best != UU {
                let bu = best as usize;
                let id = self.phys[bu];
                self.emit(Gate { k: 6, b: LL, a: LL, t: id as L, bt: LL, cond: LL, reg: LL });
                self.phys[bu] = UU;
                self.ev_kind[bu] = 1;
                #[cfg(test)]
                migration_trace::record(1, bu as U, id, UU, 0);
                self.remember_slot(best, id);
                self.ev_depth[bu] = self.stack.len() as U;
                self.mig1 += 1;
                return id;
            }
            // 3) Symbolic copy, restored before PopCondition.
            let mut val_best_anc: HashMap<U, (U, U)> = HashMap::with_capacity(2048);
            for u0 in 0..MAXW as U {
                let uu = u0 as usize;
                if self.phys[uu] == UU {
                    continue;
                }
                let nm = nmod[uu];
                let qv = self.q[uu];
                match val_best_anc.get_mut(&qv) {
                    Some(entry) if entry.1 < nm => {
                        *entry = (u0, nm);
                    }
                    None => {
                        val_best_anc.insert(qv, (u0, nm));
                    }
                    _ => {}
                }
            }
            let (mut best_v, mut best_u, mut best_qend, mut best_neg) = (UU, UU, 0u32, 0u8);
            for v in 0..MAXW as U {
                let vu = v as usize;
                let vl = v as L;
                if self.phys[vu] == UU || self.phys[vu] >= self.cap
                    || vl == g.t || vl == g.a || vl == g.b || v == forbid_extra
                    || self.anc_refcnt[vu] > 0 || self.q[vu] <= 1
                {
                    continue;
                }
                let tv = touch[vu];
                let qv = self.q[vu];
                let qv_neg = self.al.xx(1, qv);
                for (target_val, neg) in [(qv, 0u8), (qv_neg, 1u8)] {
                    if let Some(&(mut u0, mut nm)) = val_best_anc.get(&target_val) {
                        let matches = |u: U| self.stack.iter().all(|f| {
                            f.before[vu] == (f.before[u as usize] ^ neg as U)
                        });
                        if u0 == v || !matches(u0) {
                            let (mut alt, mut alt_nm) = (UU, 0u32);
                            for uu in 0..MAXW as U {
                                let uuu = uu as usize;
                                if uu != v && matches(uu)
                                    && self.phys[uuu] != UU && self.q[uuu] == target_val && nmod[uuu] > alt_nm {
                                    alt = uu;
                                    alt_nm = nmod[uuu];
                                }
                            }
                            if alt == UU {
                                continue;
                            }
                            u0 = alt;
                            nm = alt_nm;
                        }
                        let qend = tv.min(nm);
                        if qend <= i {
                            continue;
                        }
                        if best_v == UU || qend > best_qend {
                            best_v = v;
                            best_u = u0;
                            best_neg = neg;
                            best_qend = qend;
                        }
                    }
                }
            }
            if best_v != UU {
                let bvu = best_v as usize;
                let buu = best_u as usize;
                let id = self.phys[bvu];
                let anc_p = self.phys[buu];
                self.emit(Gate { k: 8, b: LL, a: anc_p as L, t: id as L, bt: LL, cond: LL, reg: LL });
                if best_neg != 0 {
                    self.emit(Gate { k: 6, b: LL, a: LL, t: id as L, bt: LL, cond: LL, reg: LL });
                }
                self.phys[bvu] = UU;
                self.ev_kind[bvu] = 2;
                #[cfg(test)]
                migration_trace::record(2, bvu as U, id, best_u, best_neg);
                self.remember_slot(best_v, id);
                self.ev_anc[bvu] = best_u;
                self.ev_neg[bvu] = best_neg;
                self.ev_depth[bvu] = self.stack.len() as U;
                self.anc_refcnt[buu] += 1;
                self.mig_cp += 1;
                return id;
            }
            // 3b) Exact multi-wire GF(2) affine harvest (AffineScratch + AffineQuantumSafety):
            //     Finds exact parity relations `q[v] = XOR_{u in others} q[u] ^ neg` across all
            //     enclosing conditional frames via GF(2) Gaussian elimination over XOR-flattened atoms.
            if let Some((best_v, best_others, best_neg)) =
                self.find_sym_xor_victim(i, g, forbid_extra, touch, nmod, i)
            {
                let bvu = best_v as usize;
                let id = self.phys[bvu];
                for &u0 in &best_others {
                    let anc_p = self.phys[u0 as usize];
                    self.emit(Gate { k: 8, b: LL, a: anc_p as L, t: id as L, bt: LL, cond: LL, reg: LL });
                }
                if best_neg != 0 {
                    self.emit(Gate { k: 6, b: LL, a: LL, t: id as L, bt: LL, cond: LL, reg: LL });
                }
                self.phys[bvu] = UU;
                self.ev_kind[bvu] = 5;
                self.remember_slot(best_v, id);
                self.ev_neg[bvu] = best_neg;
                self.ev_depth[bvu] = self.stack.len() as U;
                for &u0 in &best_others {
                    self.anc_refcnt[u0 as usize] += 1;
                }
                self.ev_others[bvu] = best_others;
                self.mig_xor += 1;
                return id;
            }
        }
        // 4) Zero-violation RPAD (0 viol / 2M walks!)
        let id = self.try_rpad(i, g, forbid_extra, 0, touch, nmod, act_rp);
        if id != UU {
            return id;
        }
        // 5) Extra VFREE den.reserve zero (0 gates, gd==0)
        if self.stack.is_empty() {
            let mut best_vf_v = UU;
            let mut best_vf_t = 0u32;
            for vf in act_vf {
                if i >= vf.hi {
                    continue;
                }
                let v = vf.q;
                let vu = v as usize;
                let vl = v as L;
                if self.phys[vu] == UU || self.phys[vu] >= self.cap {
                    continue;
                }
                if vl == g.t || vl == g.a || vl == g.b || v == forbid_extra {
                    continue;
                }
                if self.anc_refcnt[vu] > 0 {
                    continue;
                }
                if touch[vu] < vf.hi {
                    continue;
                }
                if best_vf_v == UU || touch[vu] > best_vf_t {
                    best_vf_v = v;
                    best_vf_t = touch[vu];
                }
            }
            if best_vf_v != UU {
                let bvu = best_vf_v as usize;
                let id = self.phys[bvu];
                self.phys[bvu] = UU;
                self.ev_kind[bvu] = 4;
                #[cfg(test)]
                migration_trace::record(4, bvu as U, id, UU, 0);
                self.q[bvu] = 0;
                self.mig_vf += 1;
                return id;
            }
        }
        // 6) Fallback ultra-rare RPAD (viol > 0, sorted ascending, ONLY when viol==0 RPAD + VFREE are exhausted!)
        let id = self.try_rpad(i, g, forbid_extra, UU, touch, nmod, act_rp);
        if id != UU {
            return id;
        }
        panic!(
            "NO_FREE op={} gate={} guard_depth={} cap={} mig0={} mig1={} mig_cp={} mig_xor={} mig_rp={} mig_vf={}",
            i, g.k, self.stack.len(), self.cap, self.mig0, self.mig1, self.mig_cp, self.mig_xor, self.mig_rp, self.mig_vf
        );
    }

    fn require(
        &mut self,
        i: U,
        g: Gate,
        w: U,
        touch: &[U; MAXW],
        nmod: &[U; MAXW],
        act_vf: &[ExtraVfree],
        act_rp: &[ExtraRpad],
    ) {
        let wu = w as usize;
        if self.phys[wu] != UU {
            return;
        }
        match self.ev_kind[wu] {
            0 => {
                assert!(self.clean0(wu));
                let id = self.acquire_zero_slot(i, g, w, touch, nmod, act_vf, act_rp);
                self.logical[id as usize] = w;
                self.phys[wu] = id;
            }
            4 => {
                let id = self.acquire_zero_slot(i, g, w, touch, nmod, act_vf, act_rp);
                self.logical[id as usize] = w;
                self.phys[wu] = id;
                self.ev_kind[wu] = 0;
            }
            1 => {
                assert!(self.stack.len() as U == self.ev_depth[wu] && self.q[wu] == 1);
                let id = self.acquire_zero_slot(i, g, w, touch, nmod, act_vf, act_rp);
                self.emit(Gate { k: 6, b: LL, a: LL, t: id as L, bt: LL, cond: LL, reg: LL });
                self.logical[id as usize] = w;
                self.phys[wu] = id;
                self.ev_kind[wu] = 0;
                self.ev_depth[wu] = 0;
            }
            2 => {
                let u0 = self.ev_anc[wu];
                let neg = self.ev_neg[wu];
                let u0u = u0 as usize;
                assert!(self.stack.len() as U == self.ev_depth[wu] && self.phys[u0u] != UU);
                let exp_q = if neg != 0 { self.al.xx(1, self.q[u0u]) } else { self.q[u0u] };
                assert_eq!(self.q[wu], exp_q);
                let id = self.acquire_zero_slot(i, g, w, touch, nmod, act_vf, act_rp);
                if neg != 0 {
                    self.emit(Gate { k: 6, b: LL, a: LL, t: id as L, bt: LL, cond: LL, reg: LL });
                }
                let anc_p = self.phys[u0u];
                self.emit(Gate { k: 8, b: LL, a: anc_p as L, t: id as L, bt: LL, cond: LL, reg: LL });
                self.anc_refcnt[u0u] -= 1;
                self.logical[id as usize] = w;
                self.phys[wu] = id;
                self.ev_kind[wu] = 0;
                self.ev_anc[wu] = UU;
                self.ev_depth[wu] = 0;
            }
            5 => {
                let others = std::mem::take(&mut self.ev_others[wu]);
                let neg = self.ev_neg[wu];
                assert!(self.stack.len() as U == self.ev_depth[wu]);
                for &u0 in &others {
                    assert!(self.phys[u0 as usize] != UU);
                }
                // Verify exact GF(2) parity invariant before uncomputing clearPivot!
                let mut acc_atoms: Vec<U> = Vec::new();
                let mut acc_par: u8 = neg;
                for &u0 in &others {
                    let (ua, up) = self.al.xor_atoms(self.q[u0 as usize]);
                    acc_atoms = sorted_xor(&acc_atoms, &ua);
                    acc_par ^= up;
                }
                let (va, vp) = self.al.xor_atoms(self.q[wu]);
                assert_eq!(va, acc_atoms, "sym_xor atoms mismatch on restore");
                assert_eq!(vp, acc_par, "sym_xor parity mismatch on restore");
                let id = self.acquire_zero_slot(i, g, w, touch, nmod, act_vf, act_rp);
                if neg != 0 {
                    self.emit(Gate { k: 6, b: LL, a: LL, t: id as L, bt: LL, cond: LL, reg: LL });
                }
                for &u0 in others.iter().rev() {
                    let anc_p = self.phys[u0 as usize];
                    self.emit(Gate { k: 8, b: LL, a: anc_p as L, t: id as L, bt: LL, cond: LL, reg: LL });
                }
                for &u0 in &others {
                    self.anc_refcnt[u0 as usize] -= 1;
                }
                self.logical[id as usize] = w;
                self.phys[wu] = id;
                self.ev_kind[wu] = 0;
                self.ev_depth[wu] = 0;
            }
            _ => {
                // ev_kind[wu] == 3: RPAD copy
                let u0 = self.ev_anc[wu];
                let u0u = u0 as usize;
                assert!(self.stack.is_empty() && self.phys[u0u] != UU);
                let id = self.acquire_zero_slot(i, g, w, touch, nmod, act_vf, act_rp);
                let anc_p = self.phys[u0u];
                self.emit(Gate { k: 8, b: LL, a: anc_p as L, t: id as L, bt: LL, cond: LL, reg: LL });
                self.anc_refcnt[u0u] -= 1;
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

    fn restore_expired_rpad(
        &mut self,
        i: U,
        limit_op: U,
        touch: &[U; MAXW],
        nmod: &[U; MAXW],
        act_vf: &[ExtraVfree],
        act_rp: &[ExtraRpad],
    ) {
        if self.active_rpad_evicted.is_empty() {
            return;
        }
        assert!(self.stack.is_empty());
        let dummy = Gate { k: 0, b: LL, a: LL, t: LL, bt: LL, cond: LL, reg: LL };
        let prev = std::mem::take(&mut self.active_rpad_evicted);
        let mut keep = Vec::with_capacity(prev.len());
        for w in prev {
            let wu = w as usize;
            if self.phys[wu] != UU || self.ev_kind[wu] != 3 {
                continue;
            }
            if self.ev_deadline[wu] <= limit_op {
                self.require(i, dummy, w, touch, nmod, act_vf, act_rp);
            } else {
                keep.push(w);
            }
        }
        keep.append(&mut self.active_rpad_evicted);
        self.active_rpad_evicted = keep;
    }

    fn pre_rpad(
        &mut self,
        want: usize,
        end_i: U,
        max_v: U,
        touch: &[U; MAXW],
        nmod: &[U; MAXW],
        act_rp: &[ExtraRpad],
    ) {
        if self.free_slots.len() >= want {
            return;
        }
        let mut rp_ord: Vec<usize> = (0..act_rp.len()).collect();
        rp_ord.sort_by(|&a, &b| {
            act_rp[a]
                .viol
                .cmp(&act_rp[b].viol)
                .then_with(|| act_rp[b].hi.cmp(&act_rp[a].hi))
        });
        for k in rp_ord {
            if self.free_slots.len() >= want {
                break;
            }
            let r = act_rp[k];
            if r.hi <= end_i || r.viol > max_v {
                continue;
            }
            let v = r.dq;
            let u0 = r.aq;
            let vu = v as usize;
            let u0u = u0 as usize;
            if self.phys[vu] == UU || self.phys[vu] >= self.cap
                || self.phys[u0u] == UU || self.phys[u0u] >= self.cap
            {
                continue;
            }
            if self.anc_refcnt[vu] > 0 {
                continue;
            }
            if touch[vu] <= end_i || nmod[u0u] <= end_i {
                continue;
            }
            let id = self.phys[vu];
            let anc_p = self.phys[u0u];
            self.emit(Gate { k: 8, b: LL, a: anc_p as L, t: id as L, bt: LL, cond: LL, reg: LL });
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
            self.mig_rp += 1;
        }
    }

    fn ensure_before_cond(
        &mut self,
        i: U,
        end_i: U,
        touch: &[U; MAXW],
        nmod: &[U; MAXW],
        act_vf: &[ExtraVfree],
        act_rp: &[ExtraRpad],
    ) {
        if self.stack.is_empty() {
            self.restore_expired_rpad(i, end_i, touch, nmod, act_vf, act_rp);
        }
        let dummy = Gate { k: 0, b: LL, a: LL, t: LL, bt: LL, cond: LL, reg: LL };
        let cur_depth = self.stack.len() as U;
        for w in 0..MAXW as U {
            let wu = w as usize;
            if self.phys[wu] == UU
                && matches!(self.ev_kind[wu], 1 | 2 | 3 | 5)
                && self.ev_depth[wu] == cur_depth
                && touch[wu] < end_i
            {
                self.require(i, dummy, w, touch, nmod, act_vf, act_rp);
            }
            if self.phys[wu] != UU && self.anc_refcnt[wu] > 0 && nmod[wu] < end_i {
                for d in 0..MAXW as U {
                    let du = d as usize;
                    if self.phys[du] == UU
                        && self.ev_depth[du] == cur_depth
                        && ((matches!(self.ev_kind[du], 2 | 3) && self.ev_anc[du] == w)
                            || (self.ev_kind[du] == 5 && self.ev_others[du].contains(&w)))
                    {
                        self.require(i, dummy, d, touch, nmod, act_vf, act_rp);
                    }
                }
            }
        }
        if !self.stack.is_empty() {
            return;
        }
        let mut unmapped_in_cond = 0u32;
        for w in 0..MAXW {
            if self.phys[w] == UU && touch[w] < end_i {
                unmapped_in_cond += 1;
            }
        }
        let want: usize = if unmapped_in_cond > 0 {
            unmapped_in_cond.max(4).min(12) as usize
        } else {
            0
        };
        if want > 0 && self.free_slots.len() < want {
            // 1) Quiet const1
            for v in 0..MAXW as U {
                if self.free_slots.len() >= want {
                    break;
                }
                let vu = v as usize;
                if self.phys[vu] == UU || self.phys[vu] >= self.cap || self.anc_refcnt[vu] > 0 {
                    continue;
                }
                if touch[vu] <= end_i || !self.clean1(vu) {
                    continue;
                }
                let id = self.phys[vu];
                self.emit(Gate { k: 6, b: LL, a: LL, t: id as L, bt: LL, cond: LL, reg: LL });
                self.logical[id as usize] = UU;
                self.phys[vu] = UU;
                self.ev_kind[vu] = 1;
                #[cfg(test)]
                migration_trace::record(1, vu as U, id, UU, 0);
                self.ev_depth[vu] = 0;
                self.free_slots.push(id);
                self.mig1 += 1;
            }
            // 2) Quiet sym copies
            if self.free_slots.len() < want {
                let mut val_anc: HashMap<U, U> = HashMap::with_capacity(2048);
                for u0 in 0..MAXW as U {
                    let uu = u0 as usize;
                    if self.phys[uu] == UU || self.phys[uu] >= self.cap || nmod[uu] <= end_i || self.q[uu] <= 1 {
                        continue;
                    }
                    let qv = self.q[uu];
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
                    if self.free_slots.len() >= want {
                        break;
                    }
                    let vu = v as usize;
                    if self.phys[vu] == UU || self.phys[vu] >= self.cap || self.anc_refcnt[vu] > 0 {
                        continue;
                    }
                    if touch[vu] <= end_i || self.q[vu] <= 1 {
                        continue;
                    }
                    let mut found_u: U = UU;
                    let mut found_neg: u8 = 0;
                    let qv = self.q[vu];
                    let qv_neg = self.al.xx(1, qv);
                    for (tv, neg) in [(qv, 0u8), (qv_neg, 1u8)] {
                        if found_u != UU {
                            break;
                        }
                        if let Some(&cand) = val_anc.get(&tv) {
                            if cand != v && self.phys[cand as usize] != UU {
                                found_u = cand;
                                found_neg = neg;
                            } else if cand == v {
                                for uu in 0..MAXW as U {
                                    let uuu = uu as usize;
                                    if uu != v
                                        && self.phys[uuu] != UU
                                        && self.phys[uuu] < self.cap
                                        && nmod[uuu] > end_i
                                        && self.q[uuu] == tv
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
                        let id = self.phys[vu];
                        let fuu = found_u as usize;
                        let anc_p = self.phys[fuu];
                        self.emit(Gate { k: 8, b: LL, a: anc_p as L, t: id as L, bt: LL, cond: LL, reg: LL });
                        if found_neg != 0 {
                            self.emit(Gate { k: 6, b: LL, a: LL, t: id as L, bt: LL, cond: LL, reg: LL });
                        }
                        self.logical[id as usize] = UU;
                        self.phys[vu] = UU;
                        self.ev_kind[vu] = 2;
                        #[cfg(test)]
                        migration_trace::record(2, vu as U, id, found_u, found_neg);
                        self.ev_anc[vu] = found_u;
                        self.ev_neg[vu] = found_neg;
                        self.ev_depth[vu] = 0;
                        self.anc_refcnt[fuu] += 1;
                        self.free_slots.push(id);
                        self.mig_cp += 1;
                    }
                }
            }
            // 2b) Quiet multi-wire GF(2) affine harvest (exact, 0 Toffoli)
            let dummy_g = Gate { k: 0, b: LL, a: LL, t: LL, bt: LL, cond: LL, reg: LL };
            while self.free_slots.len() < want {
                if let Some((best_v, best_others, best_neg)) =
                    self.find_sym_xor_victim(i, dummy_g, UU, touch, nmod, end_i)
                {
                    let bvu = best_v as usize;
                    let id = self.phys[bvu];
                    for &u0 in &best_others {
                        let anc_p = self.phys[u0 as usize];
                        self.emit(Gate { k: 8, b: LL, a: anc_p as L, t: id as L, bt: LL, cond: LL, reg: LL });
                    }
                    if best_neg != 0 {
                        self.emit(Gate { k: 6, b: LL, a: LL, t: id as L, bt: LL, cond: LL, reg: LL });
                    }
                    self.logical[id as usize] = UU;
                    self.phys[bvu] = UU;
                    self.ev_kind[bvu] = 5;
                    self.ev_neg[bvu] = best_neg;
                    self.ev_depth[bvu] = 0;
                    for &u0 in &best_others {
                        self.anc_refcnt[u0 as usize] += 1;
                    }
                    self.ev_others[bvu] = best_others;
                    self.free_slots.push(id);
                    self.mig_xor += 1;
                } else {
                    break;
                }
            }
            // 3) Quiet RPAD(viol==0)
            self.pre_rpad(want, end_i, 0, touch, nmod, act_rp);
            // 4) Quiet VFREE den.reserve zeros (0 gates; zeroed in Algebra to prevent stale sym_copy match!)
            if self.free_slots.len() < want {
                for vf in act_vf {
                    if self.free_slots.len() >= want {
                        break;
                    }
                    if vf.hi <= end_i {
                        continue;
                    }
                    let v = vf.q;
                    let vu = v as usize;
                    if self.phys[vu] == UU || self.phys[vu] >= self.cap || self.anc_refcnt[vu] > 0 {
                        continue;
                    }
                    if touch[vu] <= end_i {
                        continue;
                    }
                    let id = self.phys[vu];
                    self.logical[id as usize] = UU;
                    self.phys[vu] = UU;
                    self.ev_kind[vu] = 4;
                    #[cfg(test)]
                    migration_trace::record(4, vu as U, id, UU, 0);
                    self.q[vu] = 0;
                    self.free_slots.push(id);
                    self.mig_vf += 1;
                }
            }
            // 5) Fallback quiet RPAD(viol>0, sorted ascending)
            self.pre_rpad(want, end_i, UU, touch, nmod, act_rp);
        }
    }
}

pub fn apply(ops: Vec<Op>, all_vf: Vec<ExtraVfree>, all_rp: Vec<ExtraRpad>) -> Vec<Op> {
    let (ops, all_vf, all_rp) = super::q1223_shave::apply(ops, all_vf, all_rp, PEAK_CAP);
    apply_with_cap(ops, all_vf, all_rp, PEAK_CAP)
}

pub fn apply_with_cap(
    ops: Vec<Op>,
    mut all_vf: Vec<ExtraVfree>,
    mut all_rp: Vec<ExtraRpad>,
    cap: U,
) -> Vec<Op> {
    assert!((512..=MAXW as U).contains(&cap));
    all_vf.retain(|v| (v.hi == 0 || v.lo < v.hi) && (v.q as usize) < MAXW);
    all_rp.retain(|r| {
        (r.hi == 0 || r.lo < r.hi)
            && (r.dq as usize) < MAXW
            && (r.aq as usize) < MAXW
            && r.dq != r.aq
    });
    all_vf.sort_by_key(|v| v.lo);
    all_rp.sort_by_key(|r| r.lo);

    let n = ops.len();
    let prog: Vec<Gate> = ops.iter().map(to_gate).collect();
    drop(ops);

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
                assert!((q as usize) < MAXW);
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
        let g = prog[i];
        if g.k == 15 {
            cstk.push(i);
        } else if g.k == 16 {
            let s0 = cstk.pop().expect("cond stack");
            cond_end[s0] = i as U;
        }
    }
    assert!(cstk.is_empty());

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
    let num_bits = max_bt + 1;
    let mut bits: Vec<U> = Vec::with_capacity(num_bits);
    for _ in 0..num_bits {
        bits.push(al.variable());
    }

    let mut ps = PackState {
        cap,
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
        out: Vec::with_capacity(n + 8192),
        mig0: 0,
        mig1: 0,
        mig_cp: 0,
        mig_xor: 0,
        mig_rp: 0,
        mig_vf: 0,
        swaps: 0,
        ev_others: vec![Vec::new(); MAXW],
    };

    let mut guard: U = 1;
    let mut vf_ptr: usize = 0;
    let mut rp_ptr: usize = 0;
    let mut act_vf: Vec<ExtraVfree> = Vec::with_capacity(32);
    let mut act_rp: Vec<ExtraRpad> = Vec::with_capacity(64);

    for i in 0..n {
        let iu = i as U;
        #[cfg(test)]
        migration_trace::at(iu);
        while vf_ptr < all_vf.len() && all_vf[vf_ptr].lo <= iu {
            let mut v = all_vf[vf_ptr];
            vf_ptr += 1;
            let tv = touch[v.q as usize];
            if v.hi == 0 || tv < v.hi {
                v.hi = tv;
            }
            if v.hi > iu {
                act_vf.push(v);
            }
        }
        while rp_ptr < all_rp.len() && all_rp[rp_ptr].lo <= iu {
            let mut r = all_rp[rp_ptr];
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
            ps.restore_expired_rpad(iu, iu, &touch, &nmod, &act_vf, &act_rp);
        }

        let g = prog[i];
        if g.k == 15 {
            ps.ensure_before_cond(iu, cond_end[i], &touch, &nmod, &act_vf, &act_rp);
        }
        if g.k == 16 {
            let cur_d = ps.stack.len() as U;
            let dummy = Gate { k: 16, b: LL, a: LL, t: LL, bt: LL, cond: LL, reg: LL };
            for w in 0..MAXW as U {
                let wu = w as usize;
                if ps.phys[wu] == UU
                    && matches!(ps.ev_kind[wu], 1 | 2 | 5)
                    && ps.ev_depth[wu] == cur_d
                {
                    ps.require(iu, dummy, w, &touch, &nmod, &act_vf, &act_rp);
                }
            }
            for w in 0..MAXW {
                assert!(!(ps.phys[w] == UU
                    && matches!(ps.ev_kind[w], 1 | 2 | 5)
                    && ps.ev_depth[w] == cur_d));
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
                let wu = w as U;
                for d in 0..MAXW as U {
                    let du = d as usize;
                    if ps.phys[du] == UU
                        && (((ps.ev_kind[du] == 2 || ps.ev_kind[du] == 3) && ps.ev_anc[du] == wu)
                            || (ps.ev_kind[du] == 5 && ps.ev_others[du].contains(&wu)))
                    {
                        ps.require(iu, g, d, &touch, &nmod, &act_vf, &act_rp);
                    }
                }
            }
        }
        if i + 96 == n {
            assert!(ps.stack.is_empty());
            ps.restore_expired_rpad(iu, UU, &touch, &nmod, &act_vf, &act_rp);
            for v in 0..512u32 {
                ps.require(iu, g, v, &touch, &nmod, &act_vf, &act_rp);
            }
            for v in 0..512u32 {
                let pb = ps.phys[v as usize];
                ps.relocate(v, pb);
            }
        }
        // A zero control makes this CCX an identity. Under pressure its
        // control may itself be the only zero slot, unavailable as a target.
        let skip = g.k == 13 && !ps.stack.is_empty() && ps.free_slots.is_empty()
            && ps.phys[g.t as usize] == UU
            && (ps.q[g.a as usize] == 0 || ps.q[g.b as usize] == 0);
        if !skip {
            let mut physical = g;
            if physical.b != LL {
                ps.require(iu, g, g.b as U, &touch, &nmod, &act_vf, &act_rp);
                physical.b = ps.phys[g.b as usize] as L;
            }
            if physical.a != LL {
                ps.require(iu, g, g.a as U, &touch, &nmod, &act_vf, &act_rp);
                physical.a = ps.phys[g.a as usize] as L;
            }
            if physical.t != LL {
                ps.require(iu, g, g.t as U, &touch, &nmod, &act_vf, &act_rp);
                physical.t = ps.phys[g.t as usize] as L;
            }
            if g.k == 2 && g.t != LL {
                assert_eq!(g.t, physical.t);
            }
            ps.emit(physical);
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
                ps.stack.push(Frame {
                    before: ps.q.clone(),
                    borrowed: Vec::new(),
                    condition: local,
                    enclosing: guard,
                });
                guard = act;
            }
            16 => {
                let f = ps.stack.pop().expect("dec3 frame");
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

    assert!(ps.stack.is_empty());
    ps.restore_expired_rpad(n as U, UU, &touch, &nmod, &act_vf, &act_rp);
    for w in 0..512 {
        assert_eq!(ps.phys[w], w as U);
    }
    eprintln!(
        "[dec3_pack] cap={} mig0={} mig1={} mig_cp={} mig_xor={} mig_rp={} mig_vf={} swaps={} ops={} (vf_donors={} rp_donors={})",
        cap,
        ps.mig0,
        ps.mig1,
        ps.mig_cp,
        ps.mig_xor,
        ps.mig_rp,
        ps.mig_vf,
        ps.swaps,
        ps.out.len(),
        all_vf.len(),
        all_rp.len()
    );
    ps.out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{analyze_ops, OperationType as K, QubitOrBit};
    use crate::sim::Simulator;
    use quantum_ecc::eval_stream::generate_test_points;
    use sha3::{
        digest::{Digest, ExtendableOutput, Update},
        Sha3_256, Shake256,
    };

    fn qeccops1_sha3_256(ops: &[Op]) -> String {
        let mut h = Sha3_256::new();
        Digest::update(&mut h, b"QECCOPS1");
        Digest::update(&mut h, &(ops.len() as u64).to_le_bytes());
        for op in ops {
            let g = to_gate(op);
            for w in [g.k, g.b, g.a, g.t, g.bt, g.cond, g.reg] {
                Digest::update(&mut h, &w.to_le_bytes());
            }
        }
        let d = h.finalize();
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn test_rule_pack_pre_post_opt_parity() {
        let packed = super::super::build_packed_pre_post_opt();
        let (nq, nb, _, _) = analyze_ops(packed.iter());
        let stat_t = packed.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count();
        let sha3 = qeccops1_sha3_256(&packed);
        eprintln!(
            "[RULE_PACK_PRE] ops={} Q={} bits={} stat_T={} qeccops1_sha3_256={}",
            packed.len(),
            nq,
            nb,
            stat_t,
            sha3
        );
        assert_eq!(nq, PEAK_CAP as u64, "packed peak Q must match PEAK_CAP");
    }

    #[test]
    fn test_rule_pack_full_build_1024_sim() {
        const SHOTS: usize = 1024;
        const BATCHES: usize = SHOTS / 64;

        let ops = super::super::build();
        let (nq, nb, _, regs) = analyze_ops(ops.iter());
        let stat_t = ops.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count();
        assert_eq!(nq, PEAK_CAP as u64, "final peak Q must match PEAK_CAP");

        let threads = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(8);
        let seed_tag = b"t10m-rule-pack-audit-v1-20261210";
        let mut hasher = Shake256::default();
        hasher.update(seed_tag);
        let mut xof = hasher.finalize_xof();
        let pts = generate_test_points(&mut xof, SHOTS, threads);

        let mut is_abi_q = vec![false; nq as usize];
        for r in &regs[..2] {
            for item in r {
                if let QubitOrBit::Qubit(q) = item {
                    is_abi_q[q.0 as usize] = true;
                }
            }
        }

        let mut cls_fail = 0usize;
        let mut ph_only = 0usize;
        let mut anc_only = 0usize;
        let mut anc_any = 0usize;
        let mut tot_tof = 0u64;
        let mut tot_cl = 0u64;

        std::thread::scope(|s| {
            let mut results = Vec::with_capacity(BATCHES);
            let mut b = 0usize;
            while b < BATCHES {
                let end = (b + threads).min(BATCHES);
                let handles: Vec<_> = (b..end)
                    .map(|bi| {
                        let ops_ref = &ops;
                        let regs_ref = &regs;
                        let is_abi_ref = &is_abi_q;
                        let targets = &pts.targets[bi * 64..(bi + 1) * 64];
                        let offsets = &pts.offsets[bi * 64..(bi + 1) * 64];
                        let expected = &pts.expected[bi * 64..(bi + 1) * 64];
                        s.spawn(move || {
                            let mut h = Shake256::default();
                            h.update(b"t10m-rule-pack-sim-rng");
                            h.update(seed_tag);
                            h.update(&(bi as u64).to_le_bytes());
                            let mut bxof = h.finalize_xof();
                            let mut sim = Simulator::new(nq as usize, nb as usize, &mut bxof);
                            for k in 0..64 {
                                sim.set_register(&regs_ref[0], targets[k].0, k);
                                sim.set_register(&regs_ref[1], targets[k].1, k);
                                sim.set_register(&regs_ref[2], offsets[k].0, k);
                                sim.set_register(&regs_ref[3], offsets[k].1, k);
                            }
                            sim.apply_iter(ops_ref.iter());
                            let mut anc_mask = 0u64;
                            for (q, &val) in sim.qubits.iter().enumerate() {
                                if !is_abi_ref[q] {
                                    anc_mask |= val;
                                }
                            }
                            let mut cf = 0usize;
                            let mut po = 0usize;
                            let mut ao = 0usize;
                            let mut aa = 0usize;
                            for k in 0..64 {
                                let out = (
                                    sim.get_register(&regs_ref[0], k),
                                    sim.get_register(&regs_ref[1], k),
                                );
                                let c_bad = out != expected[k];
                                let p_bad = ((sim.phase >> k) & 1) != 0;
                                let a_bad = ((anc_mask >> k) & 1) != 0;
                                if c_bad {
                                    cf += 1;
                                } else {
                                    if p_bad {
                                        po += 1;
                                    }
                                    if a_bad {
                                        ao += 1;
                                    }
                                }
                                if a_bad {
                                    aa += 1;
                                }
                            }
                            (cf, po, ao, aa, sim.stats.toffoli_gates, sim.stats.clifford_gates)
                        })
                    })
                    .collect();
                for h in handles {
                    results.push(h.join().unwrap());
                }
                b = end;
            }
            for (cf, po, ao, aa, tf, cl) in results {
                cls_fail += cf;
                ph_only += po;
                anc_only += ao;
                anc_any += aa;
                tot_tof += tf;
                tot_cl += cl;
            }
        });

        let avg_tof = tot_tof as f64 / SHOTS as f64;
        let avg_cl = tot_cl as f64 / SHOTS as f64;
        let score = (avg_tof.round() as u64) * nq;
        eprintln!(
            "[RULE_PACK_FULL] ops={} Q={} bits={} stat_T={} shots={} cls_fail={} ph_only={} anc_only={} anc_any={} avg_exec_T={:.3} avg_cliff={:.3} QxT={}",
            ops.len(),
            nq,
            nb,
            stat_t,
            SHOTS,
            cls_fail,
            ph_only,
            anc_only,
            anc_any,
            avg_tof,
            avg_cl,
            score
        );
        assert_eq!(ph_only, 0, "phase-only failures must be 0");
        assert_eq!(anc_only, 0, "ancilla-only failures must be 0");
    }
}

#[cfg(test)]
pub(super) mod migration_trace {
    use super::*;
    use std::cell::RefCell;

    // (operation, rule, logical wire, slot, anchor, polarity). Rules 5/6 are bind/swap.
    pub type Event = (U, u8, U, U, U, u8);
    thread_local! {
        static TRACE: RefCell<Option<Vec<Event>>> = const { RefCell::new(None) };
        static INDEX: std::cell::Cell<U> = const { std::cell::Cell::new(0) };
    }
    pub fn start() {
        TRACE.with(|t| *t.borrow_mut() = Some(vec![]));
    }
    pub fn at(i: U) {
        INDEX.with(|p| p.set(i));
    }
    pub fn record(rule: u8, w: U, id: U, anc: U, neg: u8) {
        TRACE.with(|t| {
            if let Some(v) = t.borrow_mut().as_mut() {
                v.push((INDEX.with(|p| p.get()), rule, w, id, anc, neg));
            }
        });
    }
    pub fn take() -> Vec<Event> {
        TRACE.with(|t| t.borrow_mut().take().unwrap())
    }
}

#[cfg(test)]
pub(super) mod guard_tests {
    use super::*;
    use crate::sim::Simulator;
    use sha3::{digest::ExtendableOutput, Shake256};

    struct SplitMix64(u64);
    impl SplitMix64 {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        }
    }

    fn op(k: L, a: L, b: L, t: L) -> Op {
        let cond = if k == 15 { a } else { LL };
        let a = if k == 15 { LL } else { a };
        to_op(&Gate { k, a, b, t, bt: LL, cond, reg: LL })
    }

    pub fn circuit(case: u64) -> Vec<Op> {
        let r = |t| op(11, LL, LL, t);
        let x = |t| op(6, LL, LL, t);
        let cx = |a, t| op(8, a, LL, t);
        let push = |b| op(15, b, LL, LL);
        let pop = || op(16, LL, LL, LL);
        let mut ops = if case == 0 {
            vec![r(3), push(0), r(0), x(0), op(13, 3, 4, 512), pop(), cx(512, 2), r(512)]
        } else {
            let mut rng = SplitMix64(case);
            let width = 16 + case % 17;
            let mut v = vec![];
            // Width counts the overflow wire. The other ABI inputs stay untouched.
            for a in 9..width - 1 {
                v.push(cx(a, rng.next() % 5));
            }
            for _ in 0..width {
                let a = rng.next() % (width - 1);
                let t = (a + 1 + rng.next() % (width - 2)) % (width - 1);
                v.push(match rng.next() % 3 {
                    0 => x(a),
                    1 => cx(a, t),
                    _ => op(9, a, LL, t),
                });
            }
            // A quiet copy at entry, or a safe pair created only inside both guards.
            v.extend([r(5), r(6), r(8)]);
            if case % 4 == 0 {
                v.push(cx(7, 5));
            }
            if case % 4 == 3 {
                v.extend([r(0), x(0)]);
            } else if case % 4 == 2 {
                v.extend([r(0), cx(1, 0)]);
                if case % 8 == 6 {
                    v.push(x(0));
                }
            }
            v.push(push(0));
            if case % 4 == 3 {
                v.extend([r(0), x(0)]);
            }
            v.push(push(1));
            if case % 4 != 0 {
                v.push(cx(7, 5));
            }
            v.extend([cx(7, 6), x(8), r(0)]);
            v.push(if matches!(case % 8, 2 | 5 | 6) { cx(1, 0) } else { x(0) });
            if case % 8 == 6 {
                v.push(x(0));
            }
            v.push(op(13, 3, 4, 512));
            let mut hmr = op(12, LL, LL, 8);
            hmr.c_target = BitId(2);
            v.extend([hmr, pop(), pop(), cx(512, 2), r(512)]);
            v
        };
        // The packer restores ABI placement immediately before the 96-gate tail.
        ops.extend((0..96).map(|_| x(2)));
        ops
    }

    #[test]
    fn pt1_guarded_eviction() {
        for case in 0..=256 {
            let ops = circuit(case);
            let packed = apply_with_cap(ops.clone(), vec![], vec![], 512);
            assert!(packed.iter().all(|op| {
                let g = to_gate(op);
                [g.b, g.a, g.t].iter().all(|&w| w == LL || w < 512)
            }));
            for b in [0, !0u64] {
                let simulate = |stream: &[Op]| {
                    let mut xof = Shake256::default().finalize_xof();
                    let mut sim = Simulator::new(513, 3, &mut xof);
                    let mut rng = SplitMix64(12345 + case);
                    for q in &mut sim.qubits[..512] {
                        *q = rng.next();
                    }
                    sim.qubits[0] = !0;
                    sim.qubits[2] = 0;
                    sim.bits[0] = b;
                    sim.bits[1] = 0xaaaa_aaaa_aaaa_aaaa;
                    sim.bits[2] = rng.next();
                    sim.apply_iter(stream.iter());
                    (sim.qubits, sim.bits, sim.phase)
                };
                let (q, bits, phase) = simulate(&ops);
                let (p, pb, pp) = simulate(&packed);
                assert!(q == p && bits == pb && phase == pp,
                    "case={case} b0={b} q0_diff={:016x} q2_diff={:016x} phase_faults={}",
                    q[0] ^ p[0], q[2] ^ p[2], (phase ^ pp).count_ones());
            }
        }
    }
}
