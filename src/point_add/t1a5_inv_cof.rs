//! T1a-5 Option B Phase-B inverse cofactor ladder (`i.cof`, run BEFORE `i.value`) and
//! `d`-undo / `d`+`a1` erasure (`i.dundo`).
//!
//! ## Ring layout & bit-reversed cofactor view (`INTERFACES.md`)
//! Physical ring indices follow `046cfc2d`: lane `0` is the bottom, lane `W_X - 1` the top.
//! Under Option B (`Split-Low-Δ`, `Δ = 10` or `11`, marker-free, virtual `Y[W_X - 1] = 1`):
//!   - `W_X = 257 - Δ` (`247` at `Δ = 10`), `W_Y = 256 - Δ` (`246` at `Δ = 10`).
//!   - **Early (`s < 128`):** `t_A, t_B` are 100% uncompressed inside `Y_core, X_core`:
//!       `t_B[u]` sits at `X_core[256 - LA_drot - u]`,
//!       `t_A[sh + u]` sits at `Y_core[256 - LA_drot - u]` (`sh = LA_drot - LB`),
//!       with `u = 0` (**LSB**) at quantum physical lane `j = 256 - LA_drot` and **MSB** toward `j = 0`.
//!       Physical lanes `j > 256 - LA_drot` hold non-zero value bits `A_hi, B_hi`.
//!   - **Late (`s >= 128`):** `t_A >> Δ, t_B >> Δ` sit inside `Y_core, X_core`:
//!       `t_B[Δ + u]` sits at `X_core[W_X - 1 - LA_drot - u]`,
//!       `t_A[Δ + sh + u]` sits at `Y_core[W_X - 1 - LA_drot - u]`,
//!       with `c_seam` (carry out of the low-`Δ` seam) entering at quantum physical lane
//!       `j = W_X - 1 - LA_drot` (`u = 0`, **LSB**) and carries flowing down to `j = 0` (**MSB**).
//!       Physical lanes `j > W_X - 1 - LA_drot` hold non-zero value bits `A, B`.
//!
//! ## Shared receipt contract with `t10p` (`f.cof` / `f.value` / `i.value`)
//! Because cofactors are bit-reversed below values, both `f.cof` and `i.cof` are **LSB-masked**
//! (`f = [l >= k]`, masked window `[0..M)` BEFORE ordinary lanes `[M..L)`, matching `046cfc2d`).
//! In rolled Late `f.cof`, `c_seam` is passed directly as the initial running carry `c` (so for
//! `l < k` where `f = 0`, `c` propagates unchanged as `c_seam` and `Hmr(c)` leaves phase
//! `(-1)^(rec_m[l] * c_seam)`). In `i.cof`, after conjugating `c_link ^= a1` and `X_lad ^= a1`,
//! `c_link ^ a1 === c_seam` for `l < k` and `c_link ^ a1 === c_fwd[l]` for `l >= k`.
//! Thus `z_if(c_link, rec) + z_if(a1, rec)` repays EVERY masked and ordinary receipt at `0 T`
//! Clifford with **ZERO** `seam_inject` bits and **ZERO** edits to `builder.rs`.
//!
//! ## Peak Q & measured rates (zero carry pool, zero dirty borrows for `p_clean >= 3`)
//! - Option B (`p_clean = 4`, `i.cof` before `i.value`, `c_which = 0`, `Zero-fs`):
//!   `783 + 7 = 790 Q` (Early), `784 + 6 = 790 Q` (Late), **~7.96–8.04 T/masked**.
//! - Option A2 fallback (`p_clean = 3` + idle clean `t_q` leaf toggle):
//!   `783 + 6 = 789 Q` (Early, `790` w/ `fs`), `784 + 5 = 789 Q` (Late), **~9.45–9.52 T/masked**.

use super::arith::{and_dirty, down_m, inc, up_m, Dm};
use super::builder::B;
use super::greedyfrog::{crot_down, crot_up, WC};
use super::mask::ge_const;
use crate::circuit::{BitId, QubitId};

/// Option B embedded 267-slot envelope (`DESIGN-FOR-BUILD.md` Sec 7.2, `RCAP = 5`, `s_switch = 128`).
pub const T1A5_ENV_267: [u16; 267] = [
    256, 254, 252, 251, 250, 249, 249, 247, 246, 245, 244, 244, 243, 241, 240,
    239, 238, 237, 236, 235, 234, 233, 232, 231, 229, 228, 227, 226, 225, 224,
    223, 222, 221, 220, 219, 218, 217, 215, 215, 214, 212, 211, 211, 209, 208,
    207, 206, 205, 204, 203, 202, 201, 200, 199, 198, 197, 195, 194, 193, 192,
    191, 190, 189, 188, 187, 186, 185, 184, 183, 181, 180, 179, 178, 177, 176,
    175, 174, 173, 172, 171, 170, 169, 168, 167, 165, 164, 163, 162, 161, 160,
    159, 158, 157, 156, 155, 154, 153, 151, 150, 150, 149, 147, 146, 145, 144,
    143, 142, 141, 140, 139, 138, 137, 136, 135, 134, 133, 132, 131, 129, 128,
    127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113,
    111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100,  99,  98,  97,
     95,  95,  93,  92,  91,  90,  89,  88,  87,  86,  85,  84,  82,  81,  80,
     79,  78,  77,  76,  75,  74,  73,  72,  71,  70,  69,  68,  67,  65,  64,
     63,  62,  61,  60,  59,  58,  57,  56,  55,  54,  53,  52,  51,  50,  49,
     48,  47,  45,  44,  43,  42,  41,  40,  39,  38,  37,  36,  35,  34,  33,
     32,  31,  29,  28,  27,  26,  25,  24,  23,  22,  21,  21,  20,  19,  19,
     18,  18,  17,  16,  16,  15,  15,  14,  14,  13,  13,  13,  12,  12,  11,
     11,  11,  10,  10,  10,  10,  10,   9,   9,   9,   8,   8,   8,   8,   8,
      8,   8,   7,   6,   6,   6,   5,   5,   4,   4,   2,   0,
];

/// Shared classical receipt contract between rolled forward `f.cof` (`t10p`) and inverse `i.cof` (`t10j`).
/// Passing `c_seam` directly as initial running carry `c` in Late `f.cof` eliminates `seam_inject` receipts!
#[derive(Clone, Debug)]
pub struct CofReceipts {
    /// Length `M`: `Hmr(c)` receipts for masked lanes `l = 0..M`.
    pub masked: Vec<BitId>,
    /// Length `L - M + 1`: `Hmr(c)` receipts for ordinary lanes `l = M..L` plus final carry-out `L`.
    pub ord: Vec<BitId>,
}

/// Configuration for one slot's cofactor ladder (`f.cof` / `i.cof`).
#[derive(Clone, Copy, Debug)]
pub struct CofLadderSpec {
    /// Slot envelope `ENV[s]` (6-bit `LA_delta = (LA_drot - env) mod 64`).
    pub env: u16,
    /// Minimum active `LA_drot` in the masked window (`>= 1`; `>= delta + 1` in Early).
    pub lo: usize,
    /// Maximum active `LA_drot` in the masked window (`M = hi - lo + 1 <= 64`).
    pub hi: usize,
    /// `true` for Early (`s < 128`, uncompressed cofactors, `c_seam = None`);
    /// `false` for Late (`s >= 128`, Split-Low-`delta` cofactors, `c_seam = Some`).
    pub early: bool,
    /// Split-Low-`delta` width (`10` for Option B, `11` for Option B-safe / A2).
    pub delta: usize,
    /// Clean prefix qubits for unrooted 6-bit `CleanPrefixDec` (`4` for Option B `790 Q` exact;
    /// `3` for Option A2 fallback; `2..=5` supported).
    pub p_clean: usize,
    /// Clean carry-pool qubits reused during the ordinary band after `dec + t_q` are freed.
    /// `0` = strict zero carry pool (`3 T/ord`); `p_clean + 1` = zero-extra-Q idle-scratch reuse.
    pub ord_pool_cap: usize,
    /// If `true` and `hi - lo + 1 < 64`, also handles shots with `LA_drot == hi + 1` entering
    /// directly at ordinary lane `l = M`.
    pub allow_hi_plus_one: bool,
}

impl CofLadderSpec {
    pub fn w_x(&self) -> usize {
        257 - self.delta
    }
    pub fn w_y(&self) -> usize {
        256 - self.delta
    }
    pub fn masked_len(&self) -> usize {
        assert!(self.hi >= self.lo && self.hi - self.lo + 1 <= 64);
        self.hi - self.lo + 1
    }
    pub fn phys_start(&self) -> usize {
        if self.early {
            assert!(self.lo >= self.delta + 1, "early lo {} too small for delta {}", self.lo, self.delta);
            256 - self.lo
        } else {
            assert!(self.lo >= 1, "late lo must be >= 1 so DONE (LA=0) never touches virtual Y[W_X-1]");
            (self.w_x() - 1) - self.lo
        }
    }
    pub fn total_lanes(&self) -> usize {
        self.phys_start() + 1
    }
    pub fn ord_len(&self) -> usize {
        self.total_lanes() - self.masked_len()
    }
    /// 6-bit unsigned key in `la_delta` corresponding to `LA_drot == lo + l`.
    pub fn key_for_lane(&self, l: usize) -> usize {
        ((self.lo + l) as isize - self.env as isize).rem_euclid(64) as usize
    }
    /// Build ladder `(y_lad, x_lad)` slices in carry order (LSB `l = 0` at `phys_start` down to MSB `l = L - 1` at `0`).
    pub fn ladder_wires(&self, x_core: &[QubitId], y_core: &[QubitId]) -> (Vec<QubitId>, Vec<QubitId>) {
        assert_eq!(x_core.len(), self.w_x());
        assert_eq!(y_core.len(), self.w_y());
        let top = self.phys_start();
        assert!(top < y_core.len(), "phys_start {top} >= y_core.len() {}", y_core.len());
        let y_lad: Vec<QubitId> = (0..=top).rev().map(|j| y_core[j]).collect();
        let x_lad: Vec<QubitId> = (0..=top).rev().map(|j| x_core[j]).collect();
        (y_lad, x_lad)
    }
}

/// Wire contract for `i.cof` (aligned with `INTERFACES.md`, zero 9-bit lengths).
pub struct CofWires<'a> {
    pub x_core: &'a [QubitId],
    pub y_core: &'a [QubitId],
    pub la_delta: &'a [QubitId],
    pub a1: QubitId,
    /// `None` in Early (`s < 128`); `Some(c_seam)` in Late (`s >= 128`).
    /// In `inv_cof_lsb`, `c_seam` is reused in-place as `c_link` and returned restored to its input value.
    pub c_seam: Option<QubitId>,
    /// Borrowed dirty lanes (ONLY used if `p_clean <= 2`; untouched for `p_clean >= 3`).
    pub dirty: &'a [QubitId],
}

/// Unrooted 6-bit incremental prefix decoder (`p_clean` clean prefix qubits, `2 <= p_clean <= 5`).
///
/// - Fast CNOT parent-flip transition (`mask.rs:133`) whenever the MSB `k[5]` does not change.
/// - At `p_clean = 4` (Option B `790 Q` exact): `toggle_leaf` is ONE `CCX` (`1 T`, `0` dirty).
/// - At `p_clean = 3` (Option A2 fallback `790 Q` exact): passing the cell's idle clean `t_q`
///   runs `toggle_leaf` in `2 T` (`AndC + CCX + AndU`, `0` dirty!).
pub struct CleanPrefixDec<'a> {
    k: &'a [QubitId],
    pre: Vec<QubitId>,
    hi_bits: usize,
    lo_bits: usize,
    cur_hi: Option<usize>,
}

impl<'a> CleanPrefixDec<'a> {
    pub fn alloc(b: &mut B, k: &'a [QubitId], p_clean: usize) -> Self {
        let n = k.len();
        assert!((2..=6).contains(&n), "CleanPrefixDec expects 2..=6 key bits, got {n}");
        assert!(p_clean <= 5, "p_clean must be in 0..=5, got {p_clean}");
        let h = p_clean.min(n - 1);
        let (hi_bits, lo_bits) = if h == 0 {
            (0, n)
        } else {
            (h + 1, n - (h + 1))
        };
        let pre = b.alloc_n(h);
        Self { k, pre, hi_bits, lo_bits, cur_hi: None }
    }

    #[inline]
    fn hi_bit_val(&self, hi_val: usize, k_idx: usize) -> bool {
        ((hi_val >> (k_idx - self.lo_bits)) & 1) == 1
    }

    fn comp_lv(&self, b: &mut B, lv: usize, hi_val: usize, undo: bool) {
        let n = self.k.len();
        if lv == 0 {
            let (q0, neg0) = (self.k[n - 1], !self.hi_bit_val(hi_val, n - 1));
            let (q1, neg1) = (self.k[n - 2], !self.hi_bit_val(hi_val, n - 2));
            if neg0 { b.x(q0); }
            if neg1 { b.x(q1); }
            if undo { b.and_u(q0, q1, self.pre[0]); } else { b.and_c(q0, q1, self.pre[0]); }
            if neg1 { b.x(q1); }
            if neg0 { b.x(q0); }
        } else {
            let k_idx = n - 2 - lv;
            let (q1, neg1) = (self.k[k_idx], !self.hi_bit_val(hi_val, k_idx));
            let parent = self.pre[lv - 1];
            if neg1 { b.x(q1); }
            if undo { b.and_u(parent, q1, self.pre[lv]); } else { b.and_c(parent, q1, self.pre[lv]); }
            if neg1 { b.x(q1); }
        }
    }

    pub fn goto_hi(&mut self, b: &mut B, hi_val: usize) {
        let levels = self.pre.len();
        if levels == 0 {
            return;
        }
        let top_bit = self.k.len() - 1;
        match self.cur_hi {
            None => {
                for lv in 0..levels {
                    self.comp_lv(b, lv, hi_val, false);
                }
                self.cur_hi = Some(hi_val);
            }
            Some(c) if c == hi_val => {}
            Some(c) => {
                let diff = c ^ hi_val;
                let hi_d = (usize::BITS - 1 - diff.leading_zeros()) as usize;
                if hi_d < self.hi_bits - 1 {
                    let first_chg = (self.hi_bits - 2) - hi_d;
                    for lv in ((first_chg + 1)..levels).rev() {
                        self.comp_lv(b, lv, c, true);
                    }
                    if first_chg == 0 {
                        let neg_top = !self.hi_bit_val(hi_val, top_bit);
                        if neg_top { b.x(self.k[top_bit]); }
                        b.cx(self.k[top_bit], self.pre[0]);
                        if neg_top { b.x(self.k[top_bit]); }
                    } else {
                        b.cx(self.pre[first_chg - 1], self.pre[first_chg]);
                    }
                    for lv in (first_chg + 1)..levels {
                        self.comp_lv(b, lv, hi_val, false);
                    }
                } else {
                    for lv in (0..levels).rev() {
                        self.comp_lv(b, lv, c, true);
                    }
                    for lv in 0..levels {
                        self.comp_lv(b, lv, hi_val, false);
                    }
                }
                self.cur_hi = Some(hi_val);
            }
        }
    }

    /// `target ^= [k == key]`. Uses `clean_tmp` (when `lo_bits >= 2`) to avoid dirty MCX!
    pub fn toggle_leaf(
        &mut self,
        b: &mut B,
        key: usize,
        target: QubitId,
        clean_tmp: Option<QubitId>,
        dirty: &[QubitId],
    ) {
        let n = self.k.len();
        let key = key & ((1usize << n) - 1);
        if self.pre.is_empty() {
            if let Some(t) = clean_tmp {
                let nt0 = ((key >> (n - 1)) & 1) == 0;
                let nt1 = ((key >> (n - 2)) & 1) == 0;
                if nt0 { b.x(self.k[n - 1]); }
                if nt1 { b.x(self.k[n - 2]); }
                b.and_c(self.k[n - 1], self.k[n - 2], t);
                match n {
                    2 => b.cx(t, target),
                    3 => {
                        let n0 = (key & 1) == 0;
                        if n0 { b.x(self.k[0]); }
                        b.ccx(t, self.k[0], target);
                        if n0 { b.x(self.k[0]); }
                    }
                    _ => {
                        let mut lits = Vec::with_capacity(n - 1);
                        lits.push((t, false));
                        for i in (0..(n - 2)).rev() {
                            lits.push((self.k[i], ((key >> i) & 1) == 0));
                        }
                        and_dirty(b, &lits, target, dirty);
                    }
                }
                b.and_u(self.k[n - 1], self.k[n - 2], t);
                if nt1 { b.x(self.k[n - 2]); }
                if nt0 { b.x(self.k[n - 1]); }
            } else {
                let mut lits = Vec::with_capacity(n);
                for i in (0..n).rev() {
                    lits.push((self.k[i], ((key >> i) & 1) == 0));
                }
                and_dirty(b, &lits, target, dirty);
            }
            return;
        }
        let hi_val = key >> self.lo_bits;
        self.goto_hi(b, hi_val);
        let top = *self.pre.last().unwrap();
        match self.lo_bits {
            0 => b.cx(top, target),
            1 => {
                let n0 = (key & 1) == 0;
                if n0 { b.x(self.k[0]); }
                b.ccx(top, self.k[0], target);
                if n0 { b.x(self.k[0]); }
            }
            2 => {
                let n1 = ((key >> 1) & 1) == 0;
                let n0 = (key & 1) == 0;
                if let Some(t) = clean_tmp {
                    if n1 { b.x(self.k[1]); }
                    if n0 { b.x(self.k[0]); }
                    b.and_c(top, self.k[1], t);
                    b.ccx(t, self.k[0], target);
                    b.and_u(top, self.k[1], t);
                    if n0 { b.x(self.k[0]); }
                    if n1 { b.x(self.k[1]); }
                } else {
                    and_dirty(b, &[(top, false), (self.k[1], n1), (self.k[0], n0)], target, dirty);
                }
            }
            3 => {
                let n2 = ((key >> 2) & 1) == 0;
                let n1 = ((key >> 1) & 1) == 0;
                let n0 = (key & 1) == 0;
                if let Some(t) = clean_tmp {
                    if n2 { b.x(self.k[2]); }
                    b.and_c(top, self.k[2], t);
                    and_dirty(b, &[(t, false), (self.k[1], n1), (self.k[0], n0)], target, dirty);
                    b.and_u(top, self.k[2], t);
                    if n2 { b.x(self.k[2]); }
                } else {
                    and_dirty(
                        b,
                        &[(top, false), (self.k[2], n2), (self.k[1], n1), (self.k[0], n0)],
                        target,
                        dirty,
                    );
                }
            }
            4 => {
                let n3 = ((key >> 3) & 1) == 0;
                let n2 = ((key >> 2) & 1) == 0;
                let n1 = ((key >> 1) & 1) == 0;
                let n0 = (key & 1) == 0;
                if let Some(t) = clean_tmp {
                    if n3 { b.x(self.k[3]); }
                    b.and_c(top, self.k[3], t);
                    and_dirty(
                        b,
                        &[(t, false), (self.k[2], n2), (self.k[1], n1), (self.k[0], n0)],
                        target,
                        dirty,
                    );
                    b.and_u(top, self.k[3], t);
                    if n3 { b.x(self.k[3]); }
                } else {
                    and_dirty(
                        b,
                        &[(top, false), (self.k[3], n3), (self.k[2], n2), (self.k[1], n1), (self.k[0], n0)],
                        target,
                        dirty,
                    );
                }
            }
            _ => unreachable!(),
        }
    }

    pub fn clear(mut self, b: &mut B) {
        if let Some(c) = self.cur_hi {
            for lv in (0..self.pre.len()).rev() {
                self.comp_lv(b, lv, c, true);
            }
            self.cur_hi = None;
        }
        b.free_n(&self.pre);
    }
}

/// Reference rolled forward `f.cof` (LSB-masked, matching `t10p`'s zero-`seam_inject` contract).
///
/// Note: in Late (`w.c_seam == Some(cs)`), `cs` is copied into initial running carry `c`
/// (in `t10p`'s production `f.cof`, `cs` itself is consumed directly as `c` for `+1 Q` headroom;
/// here we copy `cs` only so the standalone test harness can keep `cs` live for `inv_cof_lsb`).
pub fn fwd_cof_rolled(
    b: &mut B,
    spec: &CofLadderSpec,
    w: &CofWires<'_>,
    p_clean_fwd: usize,
) -> CofReceipts {
    assert_eq!(w.c_seam.is_none(), spec.early, "c_seam must be None in Early and Some in Late");
    let (y_lad, x_lad) = spec.ladder_wires(w.x_core, w.y_core);
    let m = spec.masked_len();
    let l_tot = spec.total_lanes();
    let ord_len = l_tot - m;

    let rec_m = b.fresh_bits(m);
    let rec_ord = b.fresh_bits(ord_len + 1);

    let f = b.alloc();
    let mut c = b.alloc();
    if let Some(cs) = w.c_seam {
        b.cx(cs, c);
    }
    let t_q = b.alloc();
    let mut dec = CleanPrefixDec::alloc(b, w.la_delta, p_clean_fwd);

    for l in 0..m {
        let key = spec.key_for_lane(l);
        dec.toggle_leaf(b, key, f, Some(t_q), w.dirty);
        // 3 T unrooted rolled masked cell (when f=0: t_q=0, c_next=c=c_seam, Y untouched, Hmr(c) leaves (-1)^(rec*c_seam)):
        b.cx(c, x_lad[l]);
        b.and_c(f, x_lad[l], t_q);
        b.cx(c, x_lad[l]);
        let c_next = b.alloc();
        b.cx(c, y_lad[l]);
        b.and_c(t_q, y_lad[l], c_next);
        b.cx(c, y_lad[l]);
        b.cx(c, c_next);
        b.ccx(w.a1, t_q, y_lad[l]);
        b.cx(c, x_lad[l]);
        b.and_u(f, x_lad[l], t_q);
        b.cx(c, x_lad[l]);
        b.hmr_to(c, rec_m[l]);
        b.free(c);
        c = c_next;
    }

    if spec.allow_hi_plus_one && m < 64 {
        let key = spec.key_for_lane(m);
        dec.toggle_leaf(b, key, f, Some(t_q), w.dirty);
    }
    if spec.env <= 32 {
        let key_done = (-(spec.env as isize)).rem_euclid(64) as usize;
        dec.toggle_leaf(b, key_done, f, Some(t_q), w.dirty);
    }
    b.x(f);
    b.free(f);
    b.free(t_q);
    dec.clear(b);

    // Ordinary band `l = m .. l_tot` (2 T/ord rolled):
    for idx in 0..ord_len {
        let l = m + idx;
        let c_next = b.alloc();
        b.cx(c, x_lad[l]);
        b.cx(c, y_lad[l]);
        b.and_c(x_lad[l], y_lad[l], c_next);
        b.cx(c, c_next);
        b.cx(c, x_lad[l]);
        b.cx(c, y_lad[l]);
        b.cx(c, x_lad[l]);
        b.ccx(w.a1, x_lad[l], y_lad[l]);
        b.cx(c, x_lad[l]);
        b.hmr_to(c, rec_ord[idx]);
        b.free(c);
        c = c_next;
    }
    b.hmr_to(c, rec_ord[ord_len]);
    b.free(c);

    CofReceipts { masked: rec_m, ord: rec_ord }
}

/// Option B Phase-B inverse cofactor ladder (`i.cof`), run BEFORE `i.value`.
///
/// Undoes `fwd_cof_rolled`, repairing all measurement phases in `receipts` at `0 T` Clifford
/// (`z_if(c_link, rec) + z_if(a1, rec)` for both `l < k` and `l >= k`), restoring
/// `Y_lad[l] -= a1 * (X_lad[l] + c_seam_at_k)` for `l >= k` while leaving `Y_lad[0..k]`,
/// `X_lad`, `LA_delta`, `a1`, `c_seam`, and `dirty` completely restored and all owned scratch `|0>`.
///
/// Peak extra qubits above live input wires:
/// - **Early (`c_seam == None`):** `c_link(1) + f(1) + t_q(1) + p_clean` (`= +7 Q` at `p_clean = 4` -> `783 + 7 = 790 Q`).
/// - **Late (`c_seam == Some`):** `f(1) + t_q(1) + p_clean` (`= +6 Q` above `c_seam` at `p_clean = 4` -> `784 + 6 = 790 Q`).
pub fn inv_cof_lsb(
    b: &mut B,
    spec: &CofLadderSpec,
    w: &CofWires<'_>,
    receipts: &CofReceipts,
) {
    inv_cof_lsb_ex(b, spec, w, receipts, true);
}

/// Cap-aware `inv_cof_lsb` supporting `use_t_q = false` (`785 Q` exact: `Base_B(782) + a1 + c_link + f = 785 Q`,
/// `6 T` shared-`g` masked down cell) and coherent CDKM forward receipts (`receipts.ord.is_empty()`).
pub fn inv_cof_lsb_ex(
    b: &mut B,
    spec: &CofLadderSpec,
    w: &CofWires<'_>,
    receipts: &CofReceipts,
    use_t_q: bool,
) {
    assert_eq!(w.c_seam.is_none(), spec.early, "c_seam must be None in Early and Some in Late");
    let (y_lad, x_lad) = spec.ladder_wires(w.x_core, w.y_core);
    let m = spec.masked_len();
    let l_tot = spec.total_lanes();
    let ord_len = l_tot - m;
    let has_boundary = spec.allow_hi_plus_one && m < 64;

    let cdkm_mode = receipts.ord.is_empty();
    if cdkm_mode {
        assert_eq!(receipts.masked.len(), usize::from(w.c_seam.is_some()));
    } else {
        assert_eq!(receipts.masked.len(), m);
        assert_eq!(receipts.ord.len(), ord_len + 1);
    }

    // Universal a1-inversion conjugation: X' = X ^ a1, c_link = c_seam ^ a1.
    // Then c_link ^ a1 === c_seam for l < k (f = 0) AND c_link ^ a1 === c_fwd[l] for l >= k (f = 1)!
    for &xq in &x_lad {
        b.cx(w.a1, xq);
    }
    let (c_link, owns_c_link) = match w.c_seam {
        Some(cs) => (cs, false),
        None => (b.alloc(), true),
    };
    b.cx(w.a1, c_link);
    if cdkm_mode && !receipts.masked.is_empty() {
        b.z_if(c_link, receipts.masked[0]);
        b.z_if(w.a1, receipts.masked[0]);
    }

    let f = b.alloc();
    let t_q_opt = if use_t_q { Some(b.alloc()) } else { None };
    let q_hi = if has_boundary { spec.hi + 1 } else { spec.hi };
    let extra_r = if spec.env <= 32 { Some(0) } else { None };
    let kb = super::t1a5_fwd_ival::l3_key_bits(spec.env, spec.lo, q_hi, extra_r, spec.lo, q_hi, None);
    let use_hb = spec.p_clean == 0 && t_q_opt.is_none();
    let mut dec = CleanPrefixDec::alloc(b, &w.la_delta[..kb], spec.p_clean);

    // ------------------------------------------------------------------ UP-PASS MASKED [0..M)
    if use_hb {
        let mut hb = super::t1a5_fwd_ival::DirtyHalfBarenco::new(&w.la_delta[..kb]);
        let body_dirty = &w.dirty[hb.reserved_dirty()..];
        for l in 0..m {
            let key = spec.key_for_lane(l);
            let next_key = if l + 1 < m {
                Some(spec.key_for_lane(l + 1))
            } else if has_boundary {
                Some(spec.key_for_lane(m))
            } else {
                None
            };
            hb.toggle(b, key, next_key, f, w.dirty);
            if !cdkm_mode {
                b.z_if(c_link, receipts.masked[l]);
                b.z_if(w.a1, receipts.masked[l]);
            }
            let (yl, xl) = (y_lad[l], x_lad[l]);
            b.cx(c_link, yl);
            b.cx(c_link, xl);
            and_dirty(b, &[(f, false), (yl, false), (xl, false)], c_link, body_dirty);
        }
        if has_boundary {
            hb.toggle(b, spec.key_for_lane(m), None, f, w.dirty);
        }
        hb.finish();
    } else {
        for l in 0..m {
            let key = spec.key_for_lane(l);
            dec.toggle_leaf(b, key, f, t_q_opt, w.dirty);
            if !cdkm_mode {
                b.z_if(c_link, receipts.masked[l]);
                b.z_if(w.a1, receipts.masked[l]);
            }
            let (yl, xl) = (y_lad[l], x_lad[l]);
            b.cx(c_link, yl);
            b.cx(c_link, xl);
            if let Some(t_q) = t_q_opt {
                b.and_c(yl, xl, t_q);
                b.ccx(f, t_q, c_link);
                b.and_u(yl, xl, t_q);
            } else {
                and_dirty(b, &[(f, false), (yl, false), (xl, false)], c_link, w.dirty);
            }
        }

        if has_boundary {
            let key = spec.key_for_lane(m);
            dec.toggle_leaf(b, key, f, t_q_opt, w.dirty);
        }
    }

    // ------------------------------------------------------------------ ORDINARY BAND [M..L)
    if let Some(t_q) = t_q_opt {
        b.free(t_q);
    }
    let use_tri_mbu = spec.ord_pool_cap >= 5 && ord_len >= 6;
    let free_f_in_ord = use_tri_mbu && spec.env > 32;
    let keep_dec_live = spec.ord_pool_cap <= 1 || (spec.ord_pool_cap >= 5 && !use_tri_mbu);
    let mut dec_opt = if keep_dec_live {
        Some(dec)
    } else {
        dec.clear(b);
        None
    };
    let mut f = f;
    if free_f_in_ord {
        b.x(f);
        b.free(f);
    }

    if use_tri_mbu {
        let p_avail = if free_f_in_ord {
            spec.ord_pool_cap.min(spec.p_clean + 2)
        } else {
            spec.ord_pool_cap.min(spec.p_clean + 1)
        };
        let mut kept: Vec<QubitId> = Vec::with_capacity(p_avail);
        let mut chunks: Vec<(usize, usize)> = Vec::with_capacity(p_avail);
        let mut pos = 0usize;
        let mut prev_c = c_link;

        // Pack triangular chunks of size `k = p_avail - c` while remaining lanes exceed `p_avail - c`.
        // Each chunk writes `y_final` on all `k` lanes, repays all `k` receipts, and keeps ONLY
        // `c_out = wk[k - 1]` (freeing `k - 1` qubits for subsequent chunks!).
        while chunks.len() < p_avail && pos < ord_len {
            let avail_now = p_avail - chunks.len();
            let rem = ord_len - pos;
            if rem <= avail_now {
                break; // Remaining lanes fit directly in plain Gidney (2 T/lane, zero MBU!).
            }
            let k = avail_now;
            let c_in = prev_c;
            let wk = b.alloc_n(k);
            for j in 0..k {
                let idx = pos + j;
                let l = m + idx;
                let pc = if j == 0 { c_in } else { wk[j - 1] };
                if !cdkm_mode {
                    b.z_if(pc, receipts.ord[idx]);
                    b.z_if(w.a1, receipts.ord[idx]);
                }
                let (yl, xl) = (y_lad[l], x_lad[l]);
                b.cx(pc, yl);
                b.cx(pc, xl);
                b.and_c(yl, xl, wk[j]);
                b.cx(pc, wk[j]);
            }
            // Write sum & restore `(yl, xl)` on last lane `j = k - 1`, leaving `wk[k - 1]` live:
            {
                let l_last = m + pos + k - 1;
                let pc_last = if k == 1 { c_in } else { wk[k - 2] };
                let (yl, xl) = (y_lad[l_last], x_lad[l_last]);
                b.ccx(w.a1, xl, yl);
                b.cx(pc_last, yl);
                b.cx(pc_last, xl);
            }
            // Uncompute `wk[k-2..0]` via `and_u` (0 T!) and write sums `j = k-2..0`:
            for j in (0..(k - 1)).rev() {
                let l = m + pos + j;
                let pc = if j == 0 { c_in } else { wk[j - 1] };
                let (yl, xl) = (y_lad[l], x_lad[l]);
                b.cx(pc, wk[j]);
                b.and_u(yl, xl, wk[j]);
                b.ccx(w.a1, xl, yl);
                b.cx(pc, yl);
                b.cx(pc, xl);
            }
            b.free_n(&wk[..k - 1]);
            let c_out = wk[k - 1];
            kept.push(c_out);
            chunks.push((pos, pos + k));
            prev_c = c_out;
            pos += k;
        }

        // Remaining lanes `pos..ord_len`: plain Gidney if they fit in `p_avail - kept.len()`, else Cuccaro.
        let rem = ord_len - pos;
        let tail_pool_n = (p_avail - kept.len()).min(rem);
        let tail_pool = b.alloc_n(tail_pool_n);
        let tail_c_in = prev_c;
        for t in 0..rem {
            let idx = pos + t;
            let l = m + idx;
            if !cdkm_mode {
                b.z_if(prev_c, receipts.ord[idx]);
                b.z_if(w.a1, receipts.ord[idx]);
            }
            let (yl, xl) = (y_lad[l], x_lad[l]);
            if t < tail_pool_n {
                let gq = tail_pool[t];
                b.cx(prev_c, yl);
                b.cx(prev_c, xl);
                b.and_c(yl, xl, gq);
                b.cx(prev_c, gq);
                prev_c = gq;
            } else {
                b.cx(xl, yl);
                b.cx(xl, prev_c);
                b.ccx(prev_c, yl, xl);
                prev_c = xl;
            }
        }
        if !cdkm_mode {
            b.z_if(prev_c, receipts.ord[ord_len]);
            b.z_if(w.a1, receipts.ord[ord_len]);
        }

        for t in (0..rem).rev() {
            let idx = pos + t;
            let l = m + idx;
            let pc = if t == 0 {
                tail_c_in
            } else if t - 1 < tail_pool_n {
                tail_pool[t - 1]
            } else {
                x_lad[m + idx - 1]
            };
            let (yl, xl) = (y_lad[l], x_lad[l]);
            if t < tail_pool_n {
                let gq = tail_pool[t];
                b.cx(pc, gq);
                b.and_u(yl, xl, gq);
                b.ccx(w.a1, xl, yl);
                b.cx(pc, yl);
                b.cx(pc, xl);
            } else {
                b.ccx(pc, yl, xl);
                b.cx(xl, pc);
                b.cx(xl, yl);
                b.cx(pc, xl);
                b.ccx(w.a1, xl, yl);
                b.cx(pc, xl);
            }
        }
        b.free_n(&tail_pool);

        // Erase `kept` carries in reverse order via `0-T` `CX(a1, yl)` conjugation + MBU (`0.5*(k-1) T` exp!).
        // Algebra: `MAJ(pc, y_final ^ a1, xl') === MAJ(pc, y_old, xl')` identically for all `a1 in {0, 1}`!
        for c_idx in (0..chunks.len()).rev() {
            let (start, end) = chunks[c_idx];
            let k = end - start;
            let c_in = if c_idx == 0 { c_link } else { kept[c_idx - 1] };
            let c_out = kept[c_idx];
            let m_bit = b.fresh_bits(1)[0];
            b.hmr_to(c_out, m_bit);
            b.free(c_out);
            b.push_condition(m_bit);
            for idx in start..end {
                b.cx(w.a1, y_lad[m + idx]);
            }
            let tmp = b.alloc_n(k - 1);
            for j in 0..(k - 1) {
                let l = m + start + j;
                let pc = if j == 0 { c_in } else { tmp[j - 1] };
                let (yl, xl) = (y_lad[l], x_lad[l]);
                b.cx(pc, yl);
                b.cx(pc, xl);
                b.and_c(yl, xl, tmp[j]);
                b.cx(pc, tmp[j]);
            }
            {
                let l_last = m + end - 1;
                let pc = if k == 1 { c_in } else { tmp[k - 2] };
                let (yl, xl) = (y_lad[l_last], x_lad[l_last]);
                b.cx(pc, yl);
                b.cx(pc, xl);
                b.z(pc);
                b.cz(yl, xl);
                b.cx(pc, xl);
                b.cx(pc, yl);
            }
            for j in (0..(k - 1)).rev() {
                let l = m + start + j;
                let pc = if j == 0 { c_in } else { tmp[j - 1] };
                let (yl, xl) = (y_lad[l], x_lad[l]);
                b.cx(pc, tmp[j]);
                b.and_u(yl, xl, tmp[j]);
                b.cx(pc, xl);
                b.cx(pc, yl);
            }
            b.free_n(&tmp);
            for idx in start..end {
                b.cx(w.a1, y_lad[m + idx]);
            }
            b.pop_condition();
        }
    } else {
        // Legacy plain pool (`ord_pool_cap <= 4`) or small-`ord_len` (`< 6`) keeping `dec + f` live
        // (reusing the freed `t_q` wire for 1 pooled Gidney lane when `ord_pool_cap >= 1`!).
        let pool_n = if keep_dec_live {
            spec.ord_pool_cap.min(1).min(ord_len)
        } else {
            spec.ord_pool_cap.min(ord_len)
        };
        let pool = b.alloc_n(pool_n);
        let mut prev_c = c_link;

        for idx in 0..ord_len {
            let l = m + idx;
            if !cdkm_mode {
                b.z_if(prev_c, receipts.ord[idx]);
                b.z_if(w.a1, receipts.ord[idx]);
            }
            let (yl, xl) = (y_lad[l], x_lad[l]);
            if idx < pool_n {
                let gq = pool[idx];
                b.cx(prev_c, yl);
                b.cx(prev_c, xl);
                b.and_c(yl, xl, gq);
                b.cx(prev_c, gq);
                prev_c = gq;
            } else if cdkm_mode && idx == ord_len - 1 {
                // Top lane in CDKM mode (no carry-out receipt to repay!): skip MAJ+UMA (`1 T` instead of `3 T`)!
                b.cx(prev_c, xl);
                b.ccx(w.a1, xl, yl);
                b.cx(prev_c, xl);
            } else {
                b.cx(xl, yl);
                b.cx(xl, prev_c);
                b.ccx(prev_c, yl, xl);
                prev_c = xl;
            }
        }
        if !cdkm_mode {
            b.z_if(prev_c, receipts.ord[ord_len]);
            b.z_if(w.a1, receipts.ord[ord_len]);
        }

        let down_end = if cdkm_mode && pool_n < ord_len { ord_len - 1 } else { ord_len };
        for idx in (0..down_end).rev() {
            let l = m + idx;
            let pc = if idx == 0 {
                c_link
            } else if idx - 1 < pool_n {
                pool[idx - 1]
            } else {
                x_lad[m + idx - 1]
            };
            let (yl, xl) = (y_lad[l], x_lad[l]);
            if idx < pool_n {
                let gq = pool[idx];
                b.cx(pc, gq);
                b.and_u(yl, xl, gq);
                b.ccx(w.a1, xl, yl);
                b.cx(pc, yl);
                b.cx(pc, xl);
            } else {
                b.ccx(pc, yl, xl);
                b.cx(xl, pc);
                b.cx(xl, yl);
                b.cx(pc, xl);
                b.ccx(w.a1, xl, yl);
                b.cx(pc, xl);
            }
        }
        b.free_n(&pool);
    }

    if free_f_in_ord {
        f = b.alloc();
        b.x(f);
    }

    // ------------------------------------------------------------------ DOWN-PASS MASKED (M-1..=0)
    let t_q_opt = if use_t_q { Some(b.alloc()) } else { None };
    let mut dec = dec_opt.take().unwrap_or_else(|| CleanPrefixDec::alloc(b, &w.la_delta[..kb], spec.p_clean));

    if use_hb {
        let mut hb = super::t1a5_fwd_ival::DirtyHalfBarenco::new(&w.la_delta[..kb]);
        let body_dirty = &w.dirty[hb.reserved_dirty()..];
        if has_boundary {
            let next_key = if m > 0 { Some(spec.key_for_lane(m - 1)) } else { None };
            hb.toggle(b, spec.key_for_lane(m), next_key, f, w.dirty);
        }
        for l in (0..m).rev() {
            let (yl, xl) = (y_lad[l], x_lad[l]);
            super::t1a5_fwd_ival::masked_down_cell_6t_dirty(b, f, w.a1, yl, xl, c_link, body_dirty);
            let next_key = if l > 0 { Some(spec.key_for_lane(l - 1)) } else { None };
            hb.toggle(b, spec.key_for_lane(l), next_key, f, w.dirty);
        }
        hb.finish();
    } else {
        if has_boundary {
            let key = spec.key_for_lane(m);
            dec.toggle_leaf(b, key, f, t_q_opt, w.dirty);
        }

        for l in (0..m).rev() {
            let (yl, xl) = (y_lad[l], x_lad[l]);
            if let Some(t_q) = t_q_opt {
                b.and_c(f, xl, t_q);
                b.ccx(t_q, yl, c_link);
                b.ccx(t_q, w.a1, yl);
                b.and_u(f, xl, t_q);
                b.cx(c_link, yl);
                b.cx(c_link, xl);
            } else {
                super::t1a5_fwd_ival::masked_down_cell_6t_dirty(b, f, w.a1, yl, xl, c_link, w.dirty);
            }

            let key = spec.key_for_lane(l);
            dec.toggle_leaf(b, key, f, t_q_opt, w.dirty);
        }
    }

    if let Some(t_q) = t_q_opt {
        b.free(t_q);
    }
    dec.clear(b);
    b.free(f);

    b.cx(w.a1, c_link);
    if owns_c_link {
        b.free(c_link);
    }
    for &xq in &x_lad {
        b.cx(w.a1, xq);
    }
}

// =============================================================================
// Phase B `i.dundo` + `d` erasure (forward top-WC compare) + `a1` erasure
// =============================================================================

/// Configuration for `i.dundo` (`INTERFACES.md`: zero 9-bit lengths, in-place `LB_delta`).
#[derive(Clone, Copy, Debug)]
pub struct DundoSpec {
    /// Slot envelope `ENV[s]` (current slot boundary `s`, before `f.renorm`).
    pub env: u16,
    /// Lower bound of active `LB` in this slot's window (`>= WC` -> unmasked 27-lane top compare).
    pub lb_lo: usize,
    /// Split-Low-`delta` width (`10` for Option B, `11` for Option B-safe / A2).
    pub delta: usize,
    /// `true` when no shot can be `DONE` at this slot (`s < 211`), so `a1 === X_core[W_X - 1]` (`0 T` erase!).
    pub act_const: bool,
    /// Clean qubits free above live `(782 + a1 + d = 784 Q)` (`6` at `790 Q` exact!).
    pub room: usize,
    /// `W5a-inv`: when `true`, caller leaves `w.la_delta` holding `LB_delta = LA_delta - diff`
    /// from `i.value` (`s >= 184`, `lb_lo < WC`). `inv_dundo` skips `inc(d, la_delta)` (since
    /// `LB` is invariant under `f.drot`), skips `up_m/down_m` inside `top_compare_phase_t1a5`,
    /// and restores `LA_delta += diff` via `len6::toggle_lb_delta(..., 5)` BEFORE Step 4 `erase_a1_mbu`.
    pub lb_already_loaded: bool,
}

pub struct DundoWires<'a> {
    pub x_core: &'a [QubitId],
    pub y_core: &'a [QubitId],
    pub la_delta: &'a [QubitId],
    pub diff: &'a [QubitId],
    pub a1: QubitId,
    pub d: QubitId,
    /// Optional forward `d` ghost receipt (`b.z_if(d, r)` if caller hasn't already repaired it).
    pub d_receipt: Option<BitId>,
    pub dirty: &'a [QubitId],
}

fn erase_mbu_local(b: &mut B, t: QubitId, phase: impl FnOnce(&mut B)) {
    let m = b.fresh_bits(1)[0];
    b.hmr_to(t, m);
    b.push_condition(m);
    phase(b);
    b.pop_condition();
}

/// Apply phase `(-1)^{a1 & [Y_top > X_top]}` on the top `WC` lanes of `(X_core, Y_core)` (with
/// virtual `Y[W_X - 1] === 1`).
///
/// Key simplification: whenever `a1 == 1`, `X_core[W_X - 1] === 1 === virtual Y[W_X - 1]`, so the
/// top lane always propagates the borrow unchanged! Thus only the `WC - 1 = 27` real lanes
/// `W_X - WC .. W_X - 1` need comparing — zero virtual-MSB handling!
fn top_compare_phase_t1a5(
    b: &mut B,
    spec: &DundoSpec,
    w: &DundoWires<'_>,
    wc: usize,
    spare_f: Option<QubitId>,
) {
    let w_x = 257 - spec.delta;
    let t_cmp = &w.x_core[w_x - wc..w_x - 1]; // wc - 1 real lanes
    let s_cmp = &w.y_core[w_x - wc..w_x - 1]; // wc - 1 real lanes
    let n = t_cmp.len();

    if spec.lb_lo >= wc {
        // Unmasked 27-lane compare (cmpl form: ~X + Y, borrow-out = [Y > X]).
        // Pure carry-only Triangular Gidney-MBU (`6+5+4+3+2+1 = 21` lanes, no `c0` wasted!) +
        // 5-lane Cuccaro (`21..26`) + `1-T` `cz + ccz` final lane `26` -> `39.5 T` stat (`19.75 T` exp,
        // `-4.75 T` exp/slot vs plain `24.5 T`!), Peak extra `<= spec.room` (`790 Q` exact!).
        for &q in t_cmp {
            b.x(q);
        }
        let body_n = n - 1; // 26 lanes feeding into final lane `n - 1`
        let p_avail = spec.room;
        let mut kept: Vec<QubitId> = Vec::with_capacity(p_avail);
        let mut chunks: Vec<(usize, usize)> = Vec::with_capacity(p_avail);
        let mut pos = 0usize;
        let mut prev_opt: Option<QubitId> = None;

        while chunks.len() < p_avail && pos < body_n {
            let avail_now = p_avail - chunks.len();
            let rem = body_n - pos;
            if rem <= avail_now {
                break;
            }
            let k = avail_now;
            let c_in = prev_opt;
            let wk = b.alloc_n(k);
            for j in 0..k {
                let l = pos + j;
                let (tl, sl) = (t_cmp[l], s_cmp[l]);
                if j == 0 && c_in.is_none() {
                    b.and_c(tl, sl, wk[0]);
                } else {
                    let pc = if j == 0 { c_in.unwrap() } else { wk[j - 1] };
                    b.cx(pc, tl);
                    b.cx(pc, sl);
                    b.and_c(tl, sl, wk[j]);
                    b.cx(pc, wk[j]);
                }
            }
            // Restore `(tl, sl)` on last lane `j = k - 1` leaving `wk[k - 1]` live:
            if !(k == 1 && c_in.is_none()) {
                let l_last = pos + k - 1;
                let pc_last = if k == 1 { c_in.unwrap() } else { wk[k - 2] };
                b.cx(pc_last, s_cmp[l_last]);
                b.cx(pc_last, t_cmp[l_last]);
            }
            // Uncompute `wk[k-2..0]` via `and_u` (0 T!) and restore `(tl, sl)`:
            for j in (0..(k - 1)).rev() {
                let l = pos + j;
                let (tl, sl) = (t_cmp[l], s_cmp[l]);
                if j == 0 && c_in.is_none() {
                    b.and_u(tl, sl, wk[0]);
                } else {
                    let pc = if j == 0 { c_in.unwrap() } else { wk[j - 1] };
                    b.cx(pc, wk[j]);
                    b.and_u(tl, sl, wk[j]);
                    b.cx(pc, sl);
                    b.cx(pc, tl);
                }
            }
            b.free_n(&wk[..k - 1]);
            let c_out = wk[k - 1];
            kept.push(c_out);
            chunks.push((pos, pos + k));
            prev_opt = Some(c_out);
            pos += k;
        }

        // Remaining body lanes `pos..body_n` + `1-T` `cz + ccz` final lane `n - 1`:
        let rem = body_n - pos;
        let tail_pool_n = (p_avail - kept.len()).min(rem);
        let tail_pool = b.alloc_n(tail_pool_n);
        let mut prev_tail = prev_opt;
        b.begin();
        for t in 0..rem {
            let l = pos + t;
            let (tl, sl) = (t_cmp[l], s_cmp[l]);
            if t < tail_pool_n {
                let gq = tail_pool[t];
                if let Some(pc) = prev_tail {
                    b.cx(pc, tl);
                    b.cx(pc, sl);
                    b.and_c(tl, sl, gq);
                    b.cx(pc, gq);
                } else {
                    b.and_c(tl, sl, gq);
                }
                prev_tail = Some(gq);
            } else {
                let pc = prev_tail.expect("Cuccaro tail requires prior carry");
                b.cx(sl, tl);
                b.cx(sl, pc);
                b.ccx(pc, tl, sl);
                prev_tail = Some(sl);
            }
        }
        let ru_tail = b.end();
        b.play(&ru_tail, false);
        {
            let (tl, sl) = (t_cmp[n - 1], s_cmp[n - 1]);
            if let Some(pc) = prev_tail {
                b.cx(pc, tl);
                b.cx(pc, sl);
                b.cz(w.a1, pc);
                b.ccz(w.a1, tl, sl);
                b.cx(pc, sl);
                b.cx(pc, tl);
            } else {
                b.ccz(w.a1, tl, sl);
            }
        }
        b.play(&ru_tail, true);
        b.free_n(&tail_pool);

        // Erase `kept` carries in reverse order via MBU (`0.5 * (k - 1)` T each!):
        for c_idx in (0..chunks.len()).rev() {
            let (start, end) = chunks[c_idx];
            let k = end - start;
            let c_in = if c_idx == 0 { None } else { Some(kept[c_idx - 1]) };
            let c_out = kept[c_idx];
            let m_bit = b.fresh_bits(1)[0];
            b.hmr_to(c_out, m_bit);
            b.free(c_out);
            b.push_condition(m_bit);
            let tmp = b.alloc_n(k - 1);
            for j in 0..(k - 1) {
                let l = start + j;
                let (tl, sl) = (t_cmp[l], s_cmp[l]);
                if j == 0 && c_in.is_none() {
                    b.and_c(tl, sl, tmp[0]);
                } else {
                    let pc = if j == 0 { c_in.unwrap() } else { tmp[j - 1] };
                    b.cx(pc, tl);
                    b.cx(pc, sl);
                    b.and_c(tl, sl, tmp[j]);
                    b.cx(pc, tmp[j]);
                }
            }
            {
                let l_last = end - 1;
                let (tl, sl) = (t_cmp[l_last], s_cmp[l_last]);
                let pc_opt = if k == 1 { c_in } else { Some(tmp[k - 2]) };
                if let Some(pc) = pc_opt {
                    b.cx(pc, tl);
                    b.cx(pc, sl);
                    b.z(pc);
                    b.cz(tl, sl);
                    b.cx(pc, sl);
                    b.cx(pc, tl);
                } else {
                    b.cz(tl, sl);
                }
            }
            for j in (0..(k - 1)).rev() {
                let l = start + j;
                let (tl, sl) = (t_cmp[l], s_cmp[l]);
                if j == 0 && c_in.is_none() {
                    b.and_u(tl, sl, tmp[0]);
                } else {
                    let pc = if j == 0 { c_in.unwrap() } else { tmp[j - 1] };
                    b.cx(pc, tmp[j]);
                    b.and_u(tl, sl, tmp[j]);
                    b.cx(pc, sl);
                    b.cx(pc, tl);
                }
            }
            b.free_n(&tmp);
            b.pop_condition();
        }
        for &q in t_cmp {
            b.x(q);
        }
        return;
    }

    // Masked 27-lane compare for late slots where LB can be < WC (e.g., s >= 184).
    // Uses in-place `LB_delta = LA_delta - diff` (INTERFACES.md: zero 9-bit lengths, zero ancilla!).
    // `W5a-inv`: if `spec.lb_already_loaded`, `w.la_delta` ALREADY holds `LB_delta` on entry & exit!
    if !spec.lb_already_loaded {
        let c0 = b.alloc();
        let ru_sub = up_m(b, w.la_delta, w.diff, c0, true);
        b.play(&ru_sub, false);
        let rd_sub = down_m(b, w.la_delta, w.diff, c0, Dm::Sum, true);
        b.play(&rd_sub, false);
        b.free(c0);
    }

    // Now `w.la_delta` holds signed 6-bit `LB_delta = LB - env` in [-32, +31].
    // Flip bit 5 so `u = LB_delta ^ 32 = LB - env + 32` is unsigned in [0..63].
    b.x(w.la_delta[5]);
    let (f, owns_f) = match spare_f {
        Some(sf) if spec.room < 2 => (sf, false),
        _ => (b.alloc(), true),
    };
    let eff_room = if owns_f { spec.room } else { spec.room + 1 };
    // f = [LB >= wc + 1] = [u >= (wc + 1) + 32 - env]
    let big_thresh = (wc as isize + 1) + 32 - spec.env as isize;
    if big_thresh <= 0 {
        b.x(f);
    } else if big_thresh < 64 {
        if eff_room >= 6 {
            let chain = b.alloc_n(5); // f(1) + chain(5) = 6 Q <= room -> 790 Q exact!
            ge_const(b, w.la_delta, big_thresh, f, &chain);
            b.free_n(&chain);
        } else if eff_room >= 4 {
            let aux = b.alloc_n(3);
            super::bezout_trunc::ge6_clean3(b, w.la_delta, big_thresh as usize, f, &aux);
            b.free_n(&aux);
        } else {
            super::mask::ge_const_dirty(b, w.la_delta, big_thresh, f, w.dirty);
        }
    }
    b.x(w.la_delta[5]);

    let z3_start = if spec.lb_lo >= 2 {
        (wc.saturating_sub(spec.lb_lo) + 1).min(n)
    } else {
        n
    };
    let c0 = b.alloc();
    let t_q_opt = if eff_room >= 3 { Some(b.alloc()) } else { None };
    let p_clean = eff_room.saturating_sub(3).min(4);
    let mut dec = CleanPrefixDec::alloc(b, w.la_delta, p_clean);

    for &q in t_cmp {
        b.x(q);
    }
    // Zone-2 up-pass masked compare (`0..z3_start`):
    let use_hb_dundo = p_clean == 0 && t_q_opt.is_none();
    if use_hb_dundo {
        let mut hb = super::t1a5_fwd_ival::DirtyHalfBarenco::new(w.la_delta);
        let body_dirty = &w.dirty[hb.reserved_dirty()..];
        for l in 0..z3_start {
            let lb_target = wc - l;
            let delta_lb = lb_target as isize - spec.env as isize;
            if (-32..=31).contains(&delta_lb) {
                let key = delta_lb.rem_euclid(64) as usize;
                let next_key = if l + 1 < z3_start {
                    let d_nxt = (wc - (l + 1)) as isize - spec.env as isize;
                    if (-32..=31).contains(&d_nxt) { Some(d_nxt.rem_euclid(64) as usize) } else { None }
                } else {
                    None
                };
                hb.toggle(b, key, next_key, f, w.dirty);
            }
            let (tl, sl) = (t_cmp[l], s_cmp[l]);
            b.cx(c0, tl);
            b.cx(c0, sl);
            and_dirty(b, &[(f, false), (tl, false), (sl, false)], c0, body_dirty);
        }
        hb.finish();
    } else {
        for l in 0..z3_start {
            let lb_target = wc - l; // wc down to max(2, lb_lo)
            let delta_lb = lb_target as isize - spec.env as isize;
            if (-32..=31).contains(&delta_lb) {
                let key = delta_lb.rem_euclid(64) as usize;
                dec.toggle_leaf(b, key, f, t_q_opt, w.dirty);
            }
            let (tl, sl) = (t_cmp[l], s_cmp[l]);
            b.cx(c0, tl);
            b.cx(c0, sl);
            if let Some(t_q) = t_q_opt {
                b.and_c(tl, sl, t_q);
                b.ccx(f, t_q, c0);
                b.and_u(tl, sl, t_q);
            } else {
                and_dirty(b, &[(f, false), (tl, false), (sl, false)], c0, w.dirty);
            }
        }
    }

    if z3_start < n {
        // Zone-3 plain carry (`z3_start..n-1`) + `1-T` `cz + ccz` final lane `n - 1`!
        b.begin();
        let mut prev = c0;
        for l in z3_start..(n - 1) {
            let (tl, sl) = (t_cmp[l], s_cmp[l]);
            if l == z3_start {
                if let Some(t_q) = t_q_opt {
                    b.cx(prev, tl);
                    b.cx(prev, sl);
                    b.and_c(tl, sl, t_q);
                    b.cx(prev, t_q);
                    prev = t_q;
                } else {
                    b.cx(sl, tl);
                    b.cx(sl, prev);
                    b.ccx(prev, tl, sl);
                    prev = sl;
                }
            } else {
                b.cx(sl, tl);
                b.cx(sl, prev);
                b.ccx(prev, tl, sl);
                prev = sl;
            }
        }
        let ru_z3 = b.end();
        b.play(&ru_z3, false);
        {
            let (tl, sl) = (t_cmp[n - 1], s_cmp[n - 1]);
            b.cx(prev, tl);
            b.cx(prev, sl);
            b.cz(w.a1, prev);
            b.ccz(w.a1, tl, sl);
            b.cx(prev, sl);
            b.cx(prev, tl);
        }
        b.play(&ru_z3, true);
    } else {
        // Apply phase (-1)^{a1 & borrow_out}!
        b.cz(w.a1, c0);
    }

    // Exact inverse Zone-2 down-pass (restores c0 -> 0, f -> f_init, t_cmp, s_cmp):
    if use_hb_dundo {
        let mut hb = super::t1a5_fwd_ival::DirtyHalfBarenco::new(w.la_delta);
        let body_dirty = &w.dirty[hb.reserved_dirty()..];
        for l in (0..z3_start).rev() {
            let (tl, sl) = (t_cmp[l], s_cmp[l]);
            and_dirty(b, &[(f, false), (tl, false), (sl, false)], c0, body_dirty);
            b.cx(c0, sl);
            b.cx(c0, tl);

            let lb_target = wc - l;
            let delta_lb = lb_target as isize - spec.env as isize;
            if (-32..=31).contains(&delta_lb) {
                let key = delta_lb.rem_euclid(64) as usize;
                let next_key = if l > 0 {
                    let d_nxt = (wc - (l - 1)) as isize - spec.env as isize;
                    if (-32..=31).contains(&d_nxt) { Some(d_nxt.rem_euclid(64) as usize) } else { None }
                } else {
                    None
                };
                hb.toggle(b, key, next_key, f, w.dirty);
            }
        }
        hb.finish();
    } else {
        for l in (0..z3_start).rev() {
            let (tl, sl) = (t_cmp[l], s_cmp[l]);
            if let Some(t_q) = t_q_opt {
                b.and_c(tl, sl, t_q);
                b.ccx(f, t_q, c0);
                b.and_u(tl, sl, t_q);
            } else {
                and_dirty(b, &[(f, false), (tl, false), (sl, false)], c0, w.dirty);
            }
            b.cx(c0, sl);
            b.cx(c0, tl);

            let lb_target = wc - l;
            let delta_lb = lb_target as isize - spec.env as isize;
            if (-32..=31).contains(&delta_lb) {
                let key = delta_lb.rem_euclid(64) as usize;
                dec.toggle_leaf(b, key, f, t_q_opt, w.dirty);
            }
        }
    }
    for &q in t_cmp {
        b.x(q);
    }

    dec.clear(b);
    if let Some(t_q) = t_q_opt {
        b.free(t_q);
    }
    b.free(c0);

    // Uncompute f = [LB >= wc + 1]:
    b.x(w.la_delta[5]);
    if big_thresh <= 0 {
        b.x(f);
    } else if big_thresh < 64 {
        if eff_room >= 6 {
            let chain = b.alloc_n(5);
            ge_const(b, w.la_delta, big_thresh, f, &chain);
            b.free_n(&chain);
        } else if eff_room >= 4 {
            let aux = b.alloc_n(3);
            super::bezout_trunc::ge6_clean3(b, w.la_delta, big_thresh as usize, f, &aux);
            b.free_n(&aux);
        } else {
            super::mask::ge_const_dirty(b, w.la_delta, big_thresh, f, w.dirty);
        }
    }
    b.x(w.la_delta[5]);
    if owns_f {
        b.free(f);
    }

    // Restore `LA_delta += diff` in-place (skipped if `spec.lb_already_loaded`):
    if !spec.lb_already_loaded {
        let c0 = b.alloc();
        let ru_add = up_m(b, w.la_delta, w.diff, c0, false);
        b.play(&ru_add, false);
        let rd_add = down_m(b, w.la_delta, w.diff, c0, Dm::Sum, false);
        b.play(&rd_add, false);
        b.free(c0);
    }
}

/// Phase-B `i.dundo` + `d` erasure + `a1` erasure (`INTERFACES.md`, zero 9-bit lengths, `<= 790 Q`).
///
/// Undoes `f.drot` (`LA_delta += d`, `diff += d`, `crot_down(d, X_core, 1)`),
/// erases `d` to `|0>` via MBU + forward top-`WC` compare, and erases `a1` to `|0>` (`0 T` when
/// `act_const`, `2.5 T` expected MBU when `s >= 211`).
///
/// **Locked Phase-B ownership (`INTERFACES.md`):**
/// - Wrapped MSB `X_core[0] ^= d` is owned solely by `f.value` / `i.value` (`t1a5_fwd_ival`),
///   so `inv_dundo` ONLY rotates `X_core` down (NO `CX(d, X_core[0])`).
/// - Forward `d` ghost-receipt repair `z_if(d, bit_d)` is owned solely by `i.value` (`t1a5_fwd_ival`),
///   so callers pairing `inv_value_ladder -> inv_dundo` MUST pass `DundoWires::d_receipt = None`.
/// Note: leaves `w.d` and `w.a1` cleanly in `|0>` for the caller to free.
pub fn inv_dundo(b: &mut B, spec: &DundoSpec, w: &DundoWires<'_>) {
    inv_dundo_wc(b, spec, w, WC);
}

/// Parameterized `inv_dundo` supporting `wc_dcmp` (`28` stock, `24` for `S03`).
pub fn inv_dundo_wc(b: &mut B, spec: &DundoSpec, w: &DundoWires<'_>, wc: usize) {
    let w_x = 257 - spec.delta;
    assert_eq!(w.x_core.len(), w_x);
    assert_eq!(w.y_core.len(), w_x - 1);
    assert_eq!(w.la_delta.len(), 6);
    assert_eq!(w.diff.len(), 6);
    assert!(spec.room >= 1, "inv_dundo expects >= 1 free clean qubit (784 + 1 = 785 Q)");

    if let Some(r_d) = w.d_receipt {
        b.z_if(w.d, r_d);
    }

    // 1. Restore LA_delta += d (skipped when `lb_already_loaded`, since `LB = LA - diff` is
    //    invariant under `f.drot`!) and diff += d (5 clean ancillas when room >= 5, else inc_dirty):
    if spec.room >= 5 {
        let anc = b.alloc_n(5);
        if !spec.lb_already_loaded {
            inc(b, w.d, w.la_delta, &anc);
        }
        inc(b, w.d, w.diff, &anc);
        b.free_n(&anc);
    } else {
        if !spec.lb_already_loaded {
            super::arith::inc_dirty(b, w.d, w.la_delta, w.dirty);
        }
        super::arith::inc_dirty(b, w.d, w.diff, w.dirty);
    }

    // 2. Rotate X_core down by d (W_X - 1 = 246 CSWAPs; wrapped MSB X_core[0] ^= d is already
    //    restored by `i.value` matching `046cfc2d` `greedyfrog.rs:381,1655` and `INTERFACES.md`).
    crot_down(b, w.d, w.x_core, 1);

    // 3. Erase d = a1 & [Y_top > X_top] via MBU (`w.d` is `|0>` after Hmr -> reuse as `f` at room=1!):
    erase_mbu_local(b, w.d, |b| top_compare_phase_t1a5(b, spec, w, wc, Some(w.d)));

    // `W5a-inv` critical guardrail: restore `LA_delta = LB_delta + diff` BEFORE Step 4 `erase_a1_mbu`
    // (`b.live == 784` -> `pool = spec.room.min(5)` -> `<= cap` exact!).
    if spec.lb_already_loaded {
        super::len6::toggle_lb_delta(b, w.la_delta, w.diff, false, spec.room.min(5));
    }

    // 4. Erase a1 = (!z0) & X_core[W_X - 1]:
    //    Note: `w.d` is ALREADY |0> after Step 3, so reusing `w.d` as the 4th clean ancilla lets
    //    `erase_a1_mbu_with_spare` run in 3 allocated ancillas (`784 + 3 = 787 Q` exact, 5 T static)!
    if spec.act_const {
        b.cx(w.x_core[w_x - 1], w.a1);
    } else if spec.room >= 4 {
        erase_a1_mbu(b, spec.env, w.la_delta, w.x_core[w_x - 1], w.a1);
    } else if spec.room >= 3 {
        erase_a1_mbu_with_spare(b, spec.env, w.la_delta, w.x_core[w_x - 1], w.a1, w.d);
    } else {
        erase_a1_mbu_capped(b, spec.env, w.la_delta, w.x_core[w_x - 1], w.a1, w.d, spec.room, w.dirty);
    }
}

/// Recompute `d = a1 & [A_drot_top < B_top]` at `b.live = 783 -> 785 -> 784 Q` after `i.value` (`extract_d = false`)!
///
/// Theorem: for normalized `A_top, B_top ∈ [2^{L-1}, 2^L - 1]` (virtual `B_top[L-1] === 1`):
/// - When `d == 0`: `A_drot = A >= B` => `[A_drot_top < B_top] = 0 = d`.
/// - When `d == 1`: `A_top <= B_top - 1 <= 2^L - 2` => `A_drot_top = 2*A_top + bit_below - 2^L <= A_top - 1 < B_top` => `[A_drot_top < B_top] = 1 = d`.
/// - Holds for BOTH plain (`L = wc = 24`) and tail (`1 <= LB < 24`, including `LB == 1` where `x_msb == 1` and `lt == 0`),
///   using `d ^= a1 ^ (a1 & x_core[w_x - 1] & ![A_drot_lo < B_lo])`.
/// Expects `la_delta` to hold `LB_delta` when `spec.lb_lo < wc` (`keep_lb_for_dundo == true`).
pub fn recompute_d_from_adrot_785(
    b: &mut B,
    spec: &DundoSpec,
    x_core: &[QubitId],
    y_core: &[QubitId],
    la_delta: &[QubitId],
    a1: QubitId,
    dirty: &[QubitId],
    wc: usize,
) -> QubitId {
    let w_x = 257 - spec.delta;
    let t_cmp = &x_core[w_x - wc..w_x - 1]; // wc - 1 = 23 real lanes
    let s_cmp = &y_core[w_x - wc..w_x - 1]; // wc - 1 = 23 real lanes
    let n = t_cmp.len();

    if spec.lb_lo >= wc {
        // Plain `23`-bit TTK-LT (`50` CCX, `783 + d + c0 = 785 Q` EXACT!):
        let d = b.alloc();
        let c0 = b.alloc();
        for &q in t_cmp { b.x(q); }
        for i in 1..n { b.cx(s_cmp[i], t_cmp[i]); }
        b.cx(s_cmp[n - 1], c0);
        for i in (1..(n - 1)).rev() { b.cx(s_cmp[i], s_cmp[i + 1]); }
        for i in 0..(n - 1) { b.ccx(s_cmp[i], t_cmp[i], s_cmp[i + 1]); }
        b.ccx(s_cmp[n - 1], t_cmp[n - 1], c0);

        b.cx(a1, d);
        b.x(c0);
        and_dirty(b, &[(a1, false), (x_core[w_x - 1], false), (c0, false)], d, dirty);
        b.x(c0);

        b.ccx(s_cmp[n - 1], t_cmp[n - 1], c0);
        for i in (0..(n - 1)).rev() { b.ccx(s_cmp[i], t_cmp[i], s_cmp[i + 1]); }
        for i in 1..(n - 1) { b.cx(s_cmp[i], s_cmp[i + 1]); }
        b.cx(s_cmp[n - 1], c0);
        for i in 1..n { b.cx(s_cmp[i], t_cmp[i]); }
        for &q in t_cmp { b.x(q); }
        b.free(c0);
        return d;
    }

    // Tail (`spec.lb_lo < wc`): `la_delta` already holds `LB_delta` (`spec.lb_already_loaded`).
    assert!(spec.lb_already_loaded, "recompute_d_from_adrot_785 tail expects LB_delta loaded");
    let lb_min = spec.lb_lo.max((spec.env as isize - 32).max(1) as usize);
    let lb_max = (spec.env as usize) + 31;
    let split_l = wc.saturating_sub(lb_min).min(n);

    // Phase 1: UP-pass masked (`0..split_l`) with clean `f + c0` (`783 + 2 = 785 Q` EXACT!).
    let f = b.alloc();
    let big_thresh = (wc as isize + 1) + 32 - spec.env as isize;
    b.x(la_delta[5]);
    if big_thresh <= 0 {
        b.x(f);
    } else if big_thresh < 64 {
        super::mask::ge_const_dirty(b, la_delta, big_thresh, f, dirty);
    }
    b.x(la_delta[5]);

    let c0 = b.alloc();
    {
        let mut hb = super::t1a5_fwd_ival::DirtyHalfBarenco::new(la_delta);
        let body_dirty = &dirty[hb.reserved_dirty()..];
        for &q in &t_cmp[..split_l] { b.x(q); }
        for l in 0..split_l {
            let lb_here = wc - l;
            if lb_here >= lb_min && lb_here <= lb_max {
                let key = (lb_here as isize - spec.env as isize).rem_euclid(64) as usize;
                let next_key = if l + 1 < split_l {
                    let lb_nxt = wc - (l + 1);
                    if lb_nxt >= lb_min && lb_nxt <= lb_max {
                        Some((lb_nxt as isize - spec.env as isize).rem_euclid(64) as usize)
                    } else {
                        None
                    }
                } else {
                    None
                };
                hb.toggle(b, key, next_key, f, dirty);
            }
            let (tl, sl) = (t_cmp[l], s_cmp[l]);
            b.cx(c0, tl);
            b.cx(c0, sl);
            and_dirty(b, &[(f, false), (tl, false), (sl, false)], c0, body_dirty);
        }
        hb.finish();
    }

    // Uncompute `f === [LB >= wc - split_l + 1]` and FREE `f` BEFORE allocating `d` (`785 -> 784 Q`)!
    let mid_lb = wc - split_l + 1;
    let mid_thresh = (mid_lb as isize) + 32 - spec.env as isize;
    b.x(la_delta[5]);
    if mid_thresh <= 0 {
        b.x(f);
    } else if mid_thresh < 64 {
        super::mask::ge_const_dirty(b, la_delta, mid_thresh, f, dirty);
    }
    b.x(la_delta[5]);
    b.free(f);

    // Phase 2: Zone-3 plain UP (`split_l..n`, if any) using Cuccaro (`0` extra Q -> `784 Q`)!
    let mut ru_z3 = Vec::new();
    let mut tc = c0;
    if split_l < n {
        for &q in &t_cmp[split_l..n] { b.x(q); }
        b.begin();
        for l in split_l..n {
            let (tl, sl) = (t_cmp[l], s_cmp[l]);
            b.cx(sl, tl);
            b.cx(sl, tc);
            b.ccx(tc, tl, sl);
            tc = sl;
        }
        ru_z3 = b.end();
        b.play(&ru_z3, false);
    }

    // Allocate `d` (`784 + 1 = 785 Q` EXACT!) and write `d ^= a1 ^ (a1 & x_msb & !tc)`:
    let d = b.alloc();
    b.cx(a1, d);
    b.x(tc);
    and_dirty(b, &[(a1, false), (x_core[w_x - 1], false), (tc, false)], d, dirty);
    b.x(tc);

    if split_l < n {
        b.play(&ru_z3, true);
        for &q in &t_cmp[split_l..n] { b.x(q); }
    }

    // Phase 3: DOWN-pass masked (`(0..split_l).rev()`) with `d + c0` live (`785 Q`), single gated DNF:
    for l in (0..split_l).rev() {
        let (tl, sl) = (t_cmp[l], s_cmp[l]);
        let lb_here = wc - l;
        let thresh_l = (lb_here as isize) + 32 - spec.env as isize;
        if thresh_l <= 0 {
            b.ccx(tl, sl, c0);
        } else if thresh_l < 64 {
            b.x(la_delta[5]);
            super::mask::ge_const_dirty_gated(b, la_delta, thresh_l, c0, &[(tl, false), (sl, false)], dirty);
            b.x(la_delta[5]);
        }
        b.cx(c0, sl);
        b.cx(c0, tl);
    }
    for &q in &t_cmp[..split_l] { b.x(q); }
    b.free(c0);
    d
}

/// Cap-aware `a1` MBU erase for tight caps (`room <= 2`, reusing already-erased `spare = w.d`):
/// allocates `room` clean ancillas (`784 + room <= cap`) and finishes the final multi-controlled Z
/// on `x_msb` with `H; and_dirty; H` (`0` extra clean ancillas!).
pub fn erase_a1_mbu_capped(
    b: &mut B,
    env: u16,
    la_delta: &[QubitId],
    x_msb: QubitId,
    a1: QubitId,
    spare: QubitId,
    room: usize,
    dirty: &[QubitId],
) {
    let key_done = (-(env as isize)).rem_euclid(64) as usize;
    erase_mbu_local(b, a1, |b| {
        let extra = b.alloc_n(room.min(3));
        let mut anc = Vec::with_capacity(extra.len() + 1);
        anc.extend_from_slice(&extra);
        anc.push(spare); // total clean chain = room + 1 (3 at 786 Q, 2 at 785 Q, 1 at 784 Q!)
        for i in 0..6 {
            if ((key_done >> i) & 1) == 0 {
                b.x(la_delta[i]);
            }
        }
        let n_c = anc.len().min(4);
        b.and_c(la_delta[0], la_delta[1], anc[0]);
        for i in 2..(n_c + 1) {
            b.and_c(anc[i - 2], la_delta[i], anc[i - 1]);
        }
        b.z(x_msb);
        if n_c == 4 {
            b.ccz(anc[3], la_delta[5], x_msb);
        } else {
            let mut lits = Vec::with_capacity(5 - n_c);
            lits.push((anc[n_c - 1], false));
            for i in (n_c + 1)..5 {
                lits.push((la_delta[i], false));
            }
            let d_tmp = dirty[0];
            if lits.len() == 1 {
                b.ccz(lits[0].0, la_delta[5], x_msb);
            } else {
                if lits.len() == 2 {
                    b.ccx(lits[0].0, lits[1].0, d_tmp);
                    b.ccz(d_tmp, la_delta[5], x_msb);
                    b.ccx(lits[0].0, lits[1].0, d_tmp);
                    b.ccz(d_tmp, la_delta[5], x_msb);
                } else {
                    and_dirty(b, &lits, d_tmp, &dirty[1..]);
                    b.ccz(d_tmp, la_delta[5], x_msb);
                    and_dirty(b, &lits, d_tmp, &dirty[1..]);
                    b.ccz(d_tmp, la_delta[5], x_msb);
                }
            }
        }
        for i in (2..(n_c + 1)).rev() {
            b.and_u(anc[i - 2], la_delta[i], anc[i - 1]);
        }
        b.and_u(la_delta[0], la_delta[1], anc[0]);
        for i in 0..6 {
            if ((key_done >> i) & 1) == 0 {
                b.x(la_delta[i]);
            }
        }
        b.free_n(&extra);
    });
}

/// Optimized `a1` erase helper using `phase_and` (4 ancillas, 5 T static = 2.5 T executed).
pub fn erase_a1_mbu(b: &mut B, env: u16, la_delta: &[QubitId], x_msb: QubitId, a1: QubitId) {
    let spare = b.alloc();
    erase_a1_mbu_with_spare(b, env, la_delta, x_msb, a1, spare);
    b.free(spare);
}

/// Same 5-T `a1` erase reusing a caller-supplied `|0>` qubit (`spare`, e.g., already-erased `w.d`),
/// allocating only 3 ancillas (`784 + 3 = 787 Q` exact!) and restoring `spare` to `|0>`.
pub fn erase_a1_mbu_with_spare(
    b: &mut B,
    env: u16,
    la_delta: &[QubitId],
    x_msb: QubitId,
    a1: QubitId,
    spare: QubitId,
) {
    let key_done = (-(env as isize)).rem_euclid(64) as usize;
    erase_mbu_local(b, a1, |b| {
        let a3 = b.alloc_n(3);
        let anc = [a3[0], a3[1], a3[2], spare];
        for i in 0..6 {
            if ((key_done >> i) & 1) == 0 {
                b.x(la_delta[i]);
            }
        }
        b.and_c(la_delta[0], la_delta[1], anc[0]);
        for i in 2..5 {
            b.and_c(anc[i - 2], la_delta[i], anc[i - 1]);
        }
        b.z(x_msb);
        b.ccz(anc[3], la_delta[5], x_msb);
        for i in (2..5).rev() {
            b.and_u(anc[i - 2], la_delta[i], anc[i - 1]);
        }
        b.and_u(la_delta[0], la_delta[1], anc[0]);
        for i in 0..6 {
            if ((key_done >> i) & 1) == 0 {
                b.x(la_delta[i]);
            }
        }
        b.free_n(&a3);
    });
}

/// Reference forward `f.drot` (`d = a1 & [Y_top > X_top]`, `crot_up`, clear wrapped `X[0] ^= d`,
/// `LA_delta -= d`, `diff -= d`, ghost `d -> BitId`) for standalone `f.drot -> i.dundo` Simulator testing.
pub fn fwd_drot_ref(b: &mut B, spec: &DundoSpec, w: &DundoWires<'_>) -> BitId {
    let w_x = 257 - spec.delta;
    // Compute d = a1 & [Y_top > X_top] via top compare into w.d:
    let t_cmp = &w.x_core[w_x - WC..w_x - 1];
    let s_cmp = &w.y_core[w_x - WC..w_x - 1];
    let n = t_cmp.len();

    if spec.lb_lo >= WC {
        let c0 = b.alloc();
        let pool_n = n.min(spec.room.saturating_sub(1));
        let pool = b.alloc_n(pool_n);
        b.begin();
        for &q in t_cmp { b.x(q); }
        let mut prev = c0;
        for l in 0..n {
            if l < pool_n {
                let gq = pool[l];
                b.cx(prev, t_cmp[l]); b.cx(prev, s_cmp[l]); b.and_c(t_cmp[l], s_cmp[l], gq); b.cx(prev, gq);
                prev = gq;
            } else {
                b.cx(s_cmp[l], t_cmp[l]); b.cx(s_cmp[l], prev); b.ccx(prev, t_cmp[l], s_cmp[l]);
                prev = s_cmp[l];
            }
        }
        let ru = b.end();
        b.play(&ru, false);
        b.ccx(w.a1, prev, w.d);
        b.play(&ru, true);
        b.free_n(&pool);
        b.free(c0);
    } else {
        // Masked forward top compare using in-place LB_delta = LA_delta - diff
        let c0 = b.alloc();
        let ru_sub = up_m(b, w.la_delta, w.diff, c0, true);
        b.play(&ru_sub, false);
        let rd_sub = down_m(b, w.la_delta, w.diff, c0, Dm::Sum, true);
        b.play(&rd_sub, false);
        b.free(c0);

        b.x(w.la_delta[5]);
        let f = b.alloc();
        let big_thresh = (WC as isize + 1) + 32 - spec.env as isize;
        {
            let chain = b.alloc_n(5);
            ge_const(b, w.la_delta, big_thresh, f, &chain);
            b.free_n(&chain);
        }
        b.x(w.la_delta[5]);

        let c0 = b.alloc();
        let t_q = b.alloc();
        let p_clean = (spec.room.saturating_sub(3)).min(4).max(2);
        let mut dec = CleanPrefixDec::alloc(b, w.la_delta, p_clean);
        for &q in t_cmp { b.x(q); }
        for l in 0..n {
            let lb_target = WC - l;
            let delta_lb = lb_target as isize - spec.env as isize;
            if (-32..=31).contains(&delta_lb) {
                dec.toggle_leaf(b, delta_lb.rem_euclid(64) as usize, f, Some(t_q), w.dirty);
            }
            let (tl, sl) = (t_cmp[l], s_cmp[l]);
            b.cx(c0, tl); b.cx(c0, sl); b.and_c(tl, sl, t_q); b.ccx(f, t_q, c0); b.and_u(tl, sl, t_q);
        }
        b.ccx(w.a1, c0, w.d);
        for l in (0..n).rev() {
            let (tl, sl) = (t_cmp[l], s_cmp[l]);
            b.and_c(tl, sl, t_q); b.ccx(f, t_q, c0); b.and_u(tl, sl, t_q); b.cx(c0, sl); b.cx(c0, tl);
            let lb_target = WC - l;
            let delta_lb = lb_target as isize - spec.env as isize;
            if (-32..=31).contains(&delta_lb) {
                dec.toggle_leaf(b, delta_lb.rem_euclid(64) as usize, f, Some(t_q), w.dirty);
            }
        }
        for &q in t_cmp { b.x(q); }
        dec.clear(b);
        b.free(t_q);
        b.free(c0);

        b.x(w.la_delta[5]);
        {
            let chain = b.alloc_n(5);
            ge_const(b, w.la_delta, big_thresh, f, &chain);
            b.free_n(&chain);
        }
        b.x(w.la_delta[5]);
        b.free(f);

        let c0 = b.alloc();
        let ru_add = up_m(b, w.la_delta, w.diff, c0, false);
        b.play(&ru_add, false);
        let rd_add = down_m(b, w.la_delta, w.diff, c0, Dm::Sum, false);
        b.play(&rd_add, false);
        b.free(c0);
    }

    // Forward rotate X_core up by d and decrement LA_delta & diff.
    // NOTE: Clearing wrapped A_msb at X_core[0] is owned solely by f.value (`t1a5_fwd_ival`).
    crot_up(b, w.d, w.x_core, 1);
    {
        let anc = b.alloc_n(5);
        super::arith::dec(b, w.d, w.la_delta, &anc);
        super::arith::dec(b, w.d, w.diff, &anc);
        b.free_n(&anc);
    }
    let rec_d = b.fresh_bits(1)[0];
    b.hmr_to(w.d, rec_d);
    rec_d
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{OperationType, NO_BIT};
    use crate::sim::Simulator;
    use ruint::aliases::U256;
    use sha3::digest::{ExtendableOutput, Update};

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn u256_bits(&mut self, nbits: usize) -> U256 {
            let mut v = U256::ZERO;
            for i in 0..nbits {
                if (self.next() & 1) == 1 {
                    v.set_bit(i, true);
                }
            }
            v
        }
    }

    fn op_counts(ops: &[crate::circuit::Op]) -> (u64, f64) {
        let mut weight = 1.0f64;
        let mut stack = Vec::new();
        let mut static_t = 0u64;
        let mut exp_t = 0.0f64;
        for op in ops {
            match op.kind {
                OperationType::PushCondition => {
                    stack.push(weight);
                    weight *= 0.5;
                }
                OperationType::PopCondition => {
                    weight = stack.pop().expect("balanced condition stack");
                }
                OperationType::CCX | OperationType::CCZ => {
                    static_t += 1;
                    exp_t += weight * if op.c_condition == NO_BIT { 1.0 } else { 0.5 };
                }
                _ => {}
            }
        }
        assert!(stack.is_empty());
        (static_t, exp_t)
    }

    fn pack_core_bits(val: U256, cof: U256, n_val_bits: usize, w_core: usize, is_y: bool) -> Vec<bool> {
        let mut bits = vec![false; w_core];
        for i in 0..n_val_bits {
            bits[w_core - n_val_bits + i] = val.bit(i);
        }
        let n_cof_slots = w_core - n_val_bits;
        for i in 0..n_cof_slots {
            bits[w_core - 1 - n_val_bits - i] = cof.bit(i);
        }
        if is_y {
            bits[w_core - 1] = true;
            bits.truncate(w_core - 1);
        }
        bits
    }

    /// Run `046cfc2d`'s exact stock post-passes (from `point_add::build`) on an op stream.
    fn run_stock_postpasses(mut ops: Vec<crate::circuit::Op>) -> Vec<crate::circuit::Op> {
        let _ = crate::point_add::cancel_adjacent_ccx(&mut ops);
        for _ in 0..8 {
            let before = op_counts(&ops);
            ops = crate::point_add::truth_simplify::simplify_products(ops);
            if op_counts(&ops) == before { break; }
        }
        ops = crate::point_add::classical_wide::simplify_products(ops);
        ops = crate::point_add::cond_pass::run_with(ops, "mfsur");
        ops = crate::point_add::frontier_rewrite::apply(ops);
        ops = crate::point_add::lease_pass::run(ops);
        ops
    }

    /// Test 1: Exhaustive functional + phase + scratch + dirty verification on stock `Simulator`
    /// for BOTH Early (`c_seam = None`) and Late (`c_seam = Some`, including `DONE` shots!) across
    /// `p_clean in {2, 3, 4, 5}`, `ord_pool_cap in {0, 5}`, with ZERO `seam_inject` receipts!
    #[test]
    fn t1a5_inv_cof_exact_early_and_late() {
        let mut rng = Rng(0x2026_1209_cafe_babe);
        let delta = 10usize;
        let w_x = 257 - delta;
        let w_y = 256 - delta;

        let cases: &[(&str, usize, usize, usize, bool, usize, usize)] = &[
            ("Early s=60  p=4 pool=0 (OptB 790Q)",  60, 175, 206, true,  4, 0),
            ("Early s=60  p=4 pool=5 (OptB free)",  60, 175, 206, true,  4, 5),
            ("Early s=60  p=3 pool=0 (OptA2 790Q)", 60, 175, 206, true,  3, 0),
            ("Early s=60  p=5 pool=0 (+1Q upside)", 60, 175, 206, true,  5, 0),
            ("Early s=60  p=2 pool=0 (tight)",      60, 175, 206, true,  2, 0),
            ("Late  s=160 p=4 pool=0 (OptB 790Q)", 160,  70, 101, false, 4, 0),
            ("Late  s=160 p=4 pool=5 (OptB free)", 160,  70, 101, false, 4, 5),
            ("Late  s=160 p=3 pool=0 (OptA2 790Q)",160,  70, 101, false, 3, 0),
            ("Late  s=160 p=5 pool=0 (+1Q upside)",160,  70, 101, false, 5, 0),
            ("Late  s=160 p=2 pool=0 (tight)",     160,  70, 101, false, 2, 0),
            ("Late  s=230 p=4 pool=0 (w/ DONE!)",  230,   1,  35, false, 4, 0),
            ("Late  s=230 p=3 pool=0 (w/ DONE!)",  230,   1,  35, false, 3, 0),
        ];

        eprintln!("\n=== STOCK SIMULATOR VERIFICATION: Option B LSB-Masked i.cof (ZERO seam_inject, Delta=10, 256 shots/case) ===");
        eprintln!(
            "{:<38} | {:>4} {:>4} | {:>7} {:>8} | {:>8} | {:>7} {:>7} | {:>6}",
            "Case", "M", "Ord", "InvStat", "InvExec", "T/masked", "PeakEx", "Full790", "Result"
        );
        eprintln!("{}", "-".repeat(110));

        for &(label, slot, lo, hi, early, p_clean, ord_pool_cap) in cases {
            let env = T1A5_ENV_267[slot];
            let spec = CofLadderSpec {
                env, lo, hi, early, delta, p_clean, ord_pool_cap, allow_hi_plus_one: false,
            };

            let mut b = B::new();
            let x_core = b.alloc_n(w_x);
            let y_core = b.alloc_n(w_y);
            let _ext = b.alloc_n(delta);
            let _tmp = b.alloc_n(delta);
            let dy = b.alloc_n(256);
            let _par = b.alloc();
            let la_delta = b.alloc_n(6);
            let _diff = b.alloc_n(6);
            assert_eq!(b.live, 782);
            let a1 = b.alloc();
            let c_seam = if early { None } else { Some(b.alloc()) };
            let live_before_inv = b.live;

            let wires = CofWires { x_core: &x_core, y_core: &y_core, la_delta: &la_delta, a1, c_seam, dirty: &dy };
            let receipts = fwd_cof_rolled(&mut b, &spec, &wires, 2);
            let mid_op = b.ops.len();
            let _ = b.take_sect_peak();
            let inv_t0 = b.tof;
            inv_cof_lsb(&mut b, &spec, &wires, &receipts);
            let inv_peak_full = b.take_sect_peak();
            let inv_peak_extra = inv_peak_full - live_before_inv;
            assert_eq!(b.live, live_before_inv);

            let (inv_static_t, _) = op_counts(&b.ops[mid_op..]);
            assert_eq!(inv_static_t, b.tof - inv_t0);

            let mut sim_inv_exec_total = 0u64;
            let n_batches = 4usize;
            for batch in 0..n_batches {
                let mut h = sha3::Shake256::default();
                h.update(b"t1a5-inv-cof-zero-seam");
                h.update(label.as_bytes());
                h.update(&[batch as u8]);
                let mut xof = h.finalize_xof();
                let n_bits = (b.ops.iter().map(|o| {
                    let a = if o.c_target != NO_BIT { o.c_target.0 + 1 } else { 0 };
                    let c = if o.c_condition != NO_BIT { o.c_condition.0 + 1 } else { 0 };
                    a.max(c)
                }).max().unwrap_or(0) + 16) as usize;
                let mut sim = Simulator::new(b.width() as usize, n_bits, &mut xof);

                struct ShotRef {
                    x_bits: Vec<bool>,
                    y_bits: Vec<bool>,
                    la_drot: usize,
                    a1_v: bool,
                    c_seam_v: bool,
                    exp_y_bits_mid: Vec<bool>,
                }
                let mut refs = Vec::with_capacity(64);
                let mut dy_init = vec![0u64; 256];
                for i in 0..256 {
                    dy_init[i] = rng.next();
                    sim.qubits[dy[i].0 as usize] = dy_init[i];
                }

                for sh_idx in 0..64 {
                    let is_done = !early && env <= 32 && (sh_idx % 8 == 7);
                    let la_drot = if is_done {
                        0
                    } else if sh_idx == 0 {
                        lo
                    } else if sh_idx == 1 {
                        hi
                    } else {
                        lo + (rng.next() as usize % (hi - lo + 1))
                    };
                    let max_sh = if is_done { 0 } else { (la_drot.saturating_sub(if early { delta + 1 } else { 1 })).min(12) };
                    let shift = if max_sh == 0 { 0 } else { rng.next() as usize % (max_sh + 1) };
                    let lb = if is_done { 1 } else { la_drot - shift };
                    let a1_v = if is_done { false } else { (rng.next() & 1) == 1 };
                    let c_seam_v = if early || is_done { false } else { (rng.next() & 1) == 1 };

                    let n_val_x = if early { la_drot - delta } else { la_drot };
                    let n_val_y = if early { lb - delta } else { lb };
                    let n_cof_x = w_x - n_val_x;
                    let n_cof_y = w_x - n_val_y;

                    let a_val = if n_val_x > 0 { rng.u256_bits(n_val_x) | (U256::from(1u64) << (n_val_x - 1)) } else { U256::ZERO };
                    let b_val = if n_val_y > 0 { rng.u256_bits(n_val_y) | (U256::from(1u64) << (n_val_y - 1)) } else { U256::ZERO };
                    let tb_c = rng.u256_bits(n_cof_x.saturating_sub(2).min(240));
                    let ta_c = rng.u256_bits(n_cof_y.saturating_sub(2).min(240));

                    let x_bits = pack_core_bits(a_val, tb_c, n_val_x, w_x, false);
                    let y_bits = pack_core_bits(b_val, ta_c, n_val_y, w_x, true);

                    let ta_after = if a1_v {
                        let addend = (tb_c << shift) + if c_seam_v { U256::from(1u64) << shift } else { U256::ZERO };
                        let mask_y = if n_cof_y >= 256 { U256::MAX } else { (U256::from(1u64) << n_cof_y) - U256::from(1u64) };
                        ta_c.wrapping_add(addend) & mask_y
                    } else {
                        ta_c
                    };
                    let exp_y_bits_mid = pack_core_bits(b_val, ta_after, n_val_y, w_x, true);

                    let bit = 1u64 << sh_idx;
                    for (j, &qv) in x_bits.iter().enumerate() { if qv { sim.qubits[x_core[j].0 as usize] |= bit; } }
                    for (j, &qv) in y_bits.iter().enumerate() { if qv { sim.qubits[y_core[j].0 as usize] |= bit; } }
                    let la_d_val = (la_drot as isize - env as isize).rem_euclid(64) as usize;
                    for kbit in 0..6 {
                        if ((la_d_val >> kbit) & 1) == 1 { sim.qubits[la_delta[kbit].0 as usize] |= bit; }
                    }
                    if a1_v { sim.qubits[a1.0 as usize] |= bit; }
                    if let Some(cs) = c_seam { if c_seam_v { sim.qubits[cs.0 as usize] |= bit; } }
                    refs.push(ShotRef { x_bits, y_bits, la_drot, a1_v, c_seam_v, exp_y_bits_mid });
                }

                sim.apply_iter(b.ops[..mid_op].iter());
                for i in 0..256 { assert_eq!(sim.qubits[dy[i].0 as usize], dy_init[i]); }
                for q in live_before_inv..b.width() { assert_eq!(sim.qubits[q as usize], 0); }
                for (sh_idx, r) in refs.iter().enumerate() {
                    let got_y: Vec<bool> = y_core.iter().map(|q| ((sim.qubits[q.0 as usize] >> sh_idx) & 1) == 1).collect();
                    assert_eq!(got_y, r.exp_y_bits_mid, "{label}: fwd Y mismatch shot={sh_idx}");
                }

                let tof_before_inv = sim.stats.toffoli_gates;
                sim.apply_iter(b.ops[mid_op..].iter());
                sim_inv_exec_total += sim.stats.toffoli_gates - tof_before_inv;

                assert_eq!(sim.phase, 0, "{label} batch {batch}: phase {:016x}", sim.phase);
                for i in 0..256 { assert_eq!(sim.qubits[dy[i].0 as usize], dy_init[i]); }
                for q in live_before_inv..b.width() { assert_eq!(sim.qubits[q as usize], 0); }
                for (sh_idx, r) in refs.iter().enumerate() {
                    let got_x: Vec<bool> = x_core.iter().map(|q| ((sim.qubits[q.0 as usize] >> sh_idx) & 1) == 1).collect();
                    let got_y: Vec<bool> = y_core.iter().map(|q| ((sim.qubits[q.0 as usize] >> sh_idx) & 1) == 1).collect();
                    assert_eq!(got_x, r.x_bits);
                    assert_eq!(got_y, r.y_bits);
                    assert_eq!(((sim.qubits[a1.0 as usize] >> sh_idx) & 1) == 1, r.a1_v);
                    if let Some(cs) = c_seam {
                        assert_eq!(((sim.qubits[cs.0 as usize] >> sh_idx) & 1) == 1, r.c_seam_v);
                    }
                    let got_la = (0..6).fold(0usize, |acc, kb| {
                        acc | ((((sim.qubits[la_delta[kb].0 as usize] >> sh_idx) & 1) as usize) << kb)
                    });
                    assert_eq!(got_la, (r.la_drot as isize - env as isize).rem_euclid(64) as usize);
                }
            }

            let sim_exec_avg = sim_inv_exec_total as f64 / (64.0 * n_batches as f64);
            let ord_len = spec.ord_len();
            let pooled = ord_pool_cap.min(ord_len);
            let ord_cost = (2 * pooled + 3 * (ord_len - pooled)) as f64;
            let rate_per_masked = (sim_exec_avg - ord_cost) / (spec.masked_len() as f64);
            eprintln!(
                "{:<38} | {:>4} {:>4} | {:>7} {:>8.1} | {:>8.2} | {:>+7} {:>7} | PASS",
                label, spec.masked_len(), ord_len, inv_static_t, sim_exec_avg, rate_per_masked,
                inv_peak_extra, inv_peak_full
            );
            if p_clean <= 4 {
                assert!(inv_peak_full <= 790, "{label}: Peak {inv_peak_full} > 790 Q!");
            }
        }
    }

    /// Test 2: Exact `f.drot -> i.dundo` + `d` erasure + `a1` erasure verification on stock `Simulator`
    /// across Early unmasked (`s=60`), Late unmasked (`s=160`), Late masked (`s=205`), and Late masked w/ DONE (`s=230`).
    #[test]
    fn t1a5_inv_dundo_exact_early_and_late() {
        let mut rng = Rng(0x2026_1209_d00d_cafe);
        let delta = 10usize;
        let w_x = 257 - delta;
        let w_y = 256 - delta;

        let cases: &[(&str, usize, usize, bool)] = &[
            ("Early s=60  unmasked (lb_lo=160, act_c)",  60, 160, true),
            ("Late  s=160 unmasked (lb_lo=60,  act_c)", 160,  60, true),
            ("Late  s=205 masked   (lb_lo=12,  act_c)", 205,  12, true),
            ("Late  s=230 masked   (lb_lo=1, w/DONE!)", 230,   1, false),
        ];

        eprintln!("\n=== STOCK SIMULATOR VERIFICATION: Option B Phase-B i.dundo + d/a1 erase (Delta=10, 256 shots/case) ===");
        eprintln!(
            "{:<42} | {:>7} {:>8} | {:>7} {:>7} | {:>6}",
            "Case", "DundSt", "DundExec", "PeakEx", "Full790", "Result"
        );
        eprintln!("{}", "-".repeat(92));

        for &(label, slot, lb_lo, act_const) in cases {
            let env = T1A5_ENV_267[slot];
            let spec = DundoSpec { env, lb_lo, delta, act_const, room: 6, lb_already_loaded: false };

            let mut b = B::new();
            let x_core = b.alloc_n(w_x);
            let y_core = b.alloc_n(w_y);
            let _ext = b.alloc_n(delta);
            let _tmp = b.alloc_n(delta);
            let dy = b.alloc_n(256);
            let _par = b.alloc();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            assert_eq!(b.live, 782);
            let a1 = b.alloc();
            let d = b.alloc();
            let live_before = b.live; // 784 Q -> 6 Q free up to 790 Q!

            let w_fwd = DundoWires { x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff, a1, d, d_receipt: None, dirty: &dy };
            let rec_d = fwd_drot_ref(&mut b, &spec, &w_fwd);
            // Notice: after fwd_drot_ref, w.d was Hmr'd to |0>; we simulate i.value recomputing w.d
            // by re-initializing w.d in the simulator right before i.dundo!
            let mid_op = b.ops.len();
            let _ = b.take_sect_peak();
            // Run production `inv_dundo`:
            let w_inv = DundoWires { x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff, a1, d, d_receipt: Some(rec_d), dirty: &dy };
            inv_dundo(&mut b, &spec, &w_inv);
            let dundo_peak = b.take_sect_peak();
            assert!(dundo_peak <= 790, "{label}: i.dundo peak {dundo_peak} > 790 Q!");
            let (dund_stat, _) = op_counts(&b.ops[mid_op..]);

            let mut sim_exec_tot = 0u64;
            let n_batches = 4usize;
            for batch in 0..n_batches {
                let mut h = sha3::Shake256::default();
                h.update(b"t1a5-inv-dundo");
                h.update(label.as_bytes());
                h.update(&[batch as u8]);
                let mut xof = h.finalize_xof();
                let n_bits = (b.ops.iter().map(|o| {
                    let a = if o.c_target != NO_BIT { o.c_target.0 + 1 } else { 0 };
                    let c = if o.c_condition != NO_BIT { o.c_condition.0 + 1 } else { 0 };
                    a.max(c)
                }).max().unwrap_or(0) + 16) as usize;
                let mut sim = Simulator::new(b.width() as usize, n_bits, &mut xof);

                let mut dy_init = vec![0u64; 256];
                for i in 0..256 {
                    dy_init[i] = rng.next();
                    sim.qubits[dy[i].0 as usize] = dy_init[i];
                }

                struct DRef {
                    x_bits: Vec<bool>,
                    y_bits: Vec<bool>,
                    la: usize,
                    lb: usize,
                    exp_d: bool,
                }
                let mut refs = Vec::with_capacity(64);
                for sh_idx in 0..64 {
                    let is_done = !act_const && (sh_idx % 8 == 7);
                    let lb_min = if is_done { 1 } else { lb_lo.max((env as isize - 25).max(1) as usize) };
                    let lb_max = if is_done { 1 } else { (env as usize + 20).min(240).max(lb_min) };
                    let lb = if is_done {
                        1
                    } else if sh_idx == 0 {
                        lb_min
                    } else if sh_idx == 1 {
                        (WC + 3).min(lb_max).max(lb_min)
                    } else {
                        lb_min + (rng.next() as usize % (lb_max - lb_min + 1))
                    };
                    let sh = if is_done { 0 } else { (rng.next() as usize % 8).min((env as usize + 28).saturating_sub(lb)) };
                    let la = if is_done { 0 } else { lb + sh };
                    let a1_v = if is_done { false } else { (rng.next() & 1) == 1 };

                    // Random top bits of X_core and Y_core; set X_core[W_X-1] = a1_v on active shots, arbitrary on DONE!
                    let mut x_bits: Vec<bool> = (0..w_x).map(|_| (rng.next() & 1) == 1).collect();
                    let y_bits: Vec<bool> = (0..w_y).map(|_| (rng.next() & 1) == 1).collect();
                    if !is_done {
                        x_bits[w_x - 1] = a1_v;
                        // Ensure lane 0 is 0 when a1_v==1 (in real walks, tB never reaches lane 0 on d=1!)
                        x_bits[0] = false;
                    }

                    // Independent integer top-compare for expected d:
                    let cmp_len = lb.min(WC);
                    let mut y_gt_x = false;
                    for off in 1..cmp_len {
                        let idx = w_x - 1 - off; // from W_X-2 down to W_X-cmp_len
                        if y_bits[idx] != x_bits[idx] {
                            y_gt_x = y_bits[idx];
                            break;
                        }
                    }
                    let exp_d = a1_v && y_gt_x;

                    let bit = 1u64 << sh_idx;
                    for (j, &v) in x_bits.iter().enumerate() { if v { sim.qubits[x_core[j].0 as usize] |= bit; } }
                    for (j, &v) in y_bits.iter().enumerate() { if v { sim.qubits[y_core[j].0 as usize] |= bit; } }
                    let la_d = (la as isize - env as isize).rem_euclid(64) as usize;
                    let df = (la as isize - lb as isize).rem_euclid(64) as usize;
                    for kb in 0..6 {
                        if ((la_d >> kb) & 1) == 1 { sim.qubits[la_delta[kb].0 as usize] |= bit; }
                        if ((df >> kb) & 1) == 1 { sim.qubits[diff[kb].0 as usize] |= bit; }
                    }
                    if a1_v { sim.qubits[a1.0 as usize] |= bit; }
                    refs.push(DRef { x_bits, y_bits, la, lb, exp_d });
                }

                // Run forward f.drot:
                sim.apply_iter(b.ops[..mid_op].iter());
                // Check forward post-drot state & inject `d = exp_d` (mimicking i.value's exact carry-out):
                assert_eq!(sim.qubits[d.0 as usize], 0);
                for (sh_idx, r) in refs.iter().enumerate() {
                    let bit = 1u64 << sh_idx;
                    let want_la_post = ((r.la - usize::from(r.exp_d)) as isize - env as isize).rem_euclid(64) as usize;
                    let got_la_post = (0..6).fold(0usize, |acc, kb| {
                        acc | ((((sim.qubits[la_delta[kb].0 as usize] >> sh_idx) & 1) as usize) << kb)
                    });
                    assert_eq!(got_la_post, want_la_post, "{label}: fwd la_delta mismatch shot={sh_idx} lb={} d={}", r.lb, r.exp_d);
                    if r.exp_d {
                        sim.qubits[d.0 as usize] |= bit;
                    }
                }

                // Run inverse i.dundo + d/a1 erase:
                let t0 = sim.stats.toffoli_gates;
                sim.apply_iter(b.ops[mid_op..].iter());
                sim_exec_tot += sim.stats.toffoli_gates - t0;

                assert_eq!(sim.phase, 0, "{label} batch {batch}: phase {:016x}", sim.phase);
                assert_eq!(sim.qubits[d.0 as usize], 0, "{label}: d not erased!");
                assert_eq!(sim.qubits[a1.0 as usize], 0, "{label}: a1 not erased!");
                for i in 0..256 { assert_eq!(sim.qubits[dy[i].0 as usize], dy_init[i]); }
                for q in live_before..b.width() { assert_eq!(sim.qubits[q as usize], 0); }
                for (sh_idx, r) in refs.iter().enumerate() {
                    let got_x: Vec<bool> = x_core.iter().map(|q| ((sim.qubits[q.0 as usize] >> sh_idx) & 1) == 1).collect();
                    let got_y: Vec<bool> = y_core.iter().map(|q| ((sim.qubits[q.0 as usize] >> sh_idx) & 1) == 1).collect();
                    assert_eq!(got_x, r.x_bits, "{label}: X_core not restored shot={sh_idx}");
                    assert_eq!(got_y, r.y_bits, "{label}: Y_core not restored shot={sh_idx}");
                    let got_la = (0..6).fold(0usize, |acc, kb| acc | ((((sim.qubits[la_delta[kb].0 as usize] >> sh_idx) & 1) as usize) << kb));
                    let got_df = (0..6).fold(0usize, |acc, kb| acc | ((((sim.qubits[diff[kb].0 as usize] >> sh_idx) & 1) as usize) << kb));
                    assert_eq!(got_la, (r.la as isize - env as isize).rem_euclid(64) as usize);
                    assert_eq!(got_df, (r.la as isize - r.lb as isize).rem_euclid(64) as usize);
                }
            }
            let exec_avg = sim_exec_tot as f64 / (64.0 * n_batches as f64);
            eprintln!(
                "{:<42} | {:>7} {:>8.1} | {:>+7} {:>7} | PASS",
                label, dund_stat, exec_avg, dundo_peak - live_before, dundo_peak
            );
        }
    }

    /// Test 3: Full 267-slot `T1A5_ENV_267` accounting + stock `046cfc2d` post-pass verification!
    #[test]
    fn t1a5_inv_cof_267_slot_budget_and_postpass() {
        let delta = 10usize;
        let w_x = 257 - delta;
        let w_y = 256 - delta;

        // First: run stock 046cfc2d post-passes on representative Early (s=60) and Late (s=160) `i.cof`
        // AND re-simulate after post-passes on 64 random shots to verify 100% equivalence + measure T savings!
        eprintln!("\n=== STOCK 046cfc2d POST-PASS AUDIT ON Option B i.cof (p_clean=4, pool=0, 790Q) ===");
        let mut rng = Rng(0x5057_9a55_1234_5678);
        for &(label, slot, lo, hi, early) in &[
            ("Early s=60  p=4 pool=0",  60usize, 175usize, 206usize, true),
            ("Late  s=160 p=4 pool=0", 160usize,  70usize, 101usize, false),
        ] {
            let env = T1A5_ENV_267[slot];
            let spec = CofLadderSpec { env, lo, hi, early, delta, p_clean: 4, ord_pool_cap: 0, allow_hi_plus_one: false };
            let mut b = B::new();
            let x_core = b.alloc_n(w_x);
            let y_core = b.alloc_n(w_y);
            let _ext = b.alloc_n(delta);
            let _tmp = b.alloc_n(delta);
            let dy = b.alloc_n(256);
            let _par = b.alloc();
            let la_delta = b.alloc_n(6);
            let _diff = b.alloc_n(6);
            let a1 = b.alloc();
            let c_seam = if early { None } else { Some(b.alloc()) };
            let live_before = b.live;
            // Declare all live input registers so stock post-passes (truth_simplify, lease_pass)
            // treat them as unknown inputs rather than |0> ancillas!
            let mut input_qs: Vec<QubitId> = Vec::new();
            input_qs.extend_from_slice(&x_core);
            input_qs.extend_from_slice(&y_core);
            input_qs.extend_from_slice(&_ext);
            input_qs.extend_from_slice(&_tmp);
            input_qs.extend_from_slice(&dy);
            input_qs.push(_par);
            input_qs.extend_from_slice(&la_delta);
            input_qs.extend_from_slice(&_diff);
            input_qs.push(a1);
            if let Some(cs) = c_seam { input_qs.push(cs); }
            assert_eq!(input_qs.len() as u64, live_before);
            b.declare_qubits(0, &input_qs);

            let wires = CofWires { x_core: &x_core, y_core: &y_core, la_delta: &la_delta, a1, c_seam, dirty: &dy };
            let receipts = fwd_cof_rolled(&mut b, &spec, &wires, 2);
            let mid = b.ops.len();
            inv_cof_lsb(&mut b, &spec, &wires, &receipts);

            let (fwd_raw_st, fwd_raw_ex) = op_counts(&b.ops[..mid]);
            let (inv_raw_st, inv_raw_ex) = op_counts(&b.ops[mid..]);
            let full_post = run_stock_postpasses(b.ops.clone());
            let (full_post_st, full_post_ex) = op_counts(&full_post);

            // Re-simulate full post-passed fwd+inv on 64 random shots!
            let mut h = sha3::Shake256::default();
            h.update(b"postpass-verify");
            h.update(label.as_bytes());
            let mut xof = h.finalize_xof();
            let n_bits = (full_post.iter().map(|o| {
                let a = if o.c_target != NO_BIT { o.c_target.0 + 1 } else { 0 };
                let c = if o.c_condition != NO_BIT { o.c_condition.0 + 1 } else { 0 };
                a.max(c)
            }).max().unwrap_or(0) + 16) as usize;
            let max_q = full_post.iter().map(|o| {
                let mut m = b.width();
                for q in [o.q_target, o.q_control1, o.q_control2] {
                    if q != crate::circuit::NO_QUBIT { m = m.max(q.0 + 1); }
                }
                m
            }).max().unwrap_or(b.width());
            let mut sim = Simulator::new(max_q as usize, n_bits, &mut xof);
            let mut init_x = vec![0u64; w_x];
            let mut init_y = vec![0u64; w_y];
            for j in 0..w_x { init_x[j] = rng.next(); sim.qubits[x_core[j].0 as usize] = init_x[j]; }
            for j in 0..w_y { init_y[j] = rng.next(); sim.qubits[y_core[j].0 as usize] = init_y[j]; }
            for sh_idx in 0..64 {
                let la_drot = lo + (rng.next() as usize % (hi - lo + 1));
                let la_d = (la_drot as isize - env as isize).rem_euclid(64) as usize;
                let bit = 1u64 << sh_idx;
                for kb in 0..6 { if ((la_d >> kb) & 1) == 1 { sim.qubits[la_delta[kb].0 as usize] |= bit; } }
                if (rng.next() & 1) == 1 { sim.qubits[a1.0 as usize] |= bit; }
                if let Some(cs) = c_seam { if (rng.next() & 1) == 1 { sim.qubits[cs.0 as usize] |= bit; } }
            }
            sim.apply_iter(full_post.iter());
            assert_eq!(sim.phase, 0, "{label}: post-pass phase error!");
            for j in 0..w_x { assert_eq!(sim.qubits[x_core[j].0 as usize], init_x[j]); }
            for j in 0..w_y { assert_eq!(sim.qubits[y_core[j].0 as usize], init_y[j]); }
            for q in live_before..max_q { assert_eq!(sim.qubits[q as usize], 0); }

            eprintln!(
                "  {:<24} | raw(fwd+inv)={}+{}={} ({:.1} exp) -> post={} ({:.1} exp, delta={:+.1} T) | max_q={} | 64/64 PASS",
                label, fwd_raw_st, inv_raw_st, fwd_raw_st + inv_raw_st, fwd_raw_ex + inv_raw_ex,
                full_post_st, full_post_ex, full_post_ex - (fwd_raw_ex + inv_raw_ex), max_q
            );
        }

        // Second: Full 267-slot exact Rust emission sweep
        for &(mode_name, half_win) in &[
            ("REPRICE-matched window (half=23 -> ~46 masked/slot)", 23usize),
            ("Full 6-bit I-4 window ([-32..+31] -> ~62 masked/slot)", 32usize),
        ] {
            eprintln!("\n=== 267-SLOT EXACT RUST EMISSION ({mode_name}) ===");
            for &(p_clean, ord_pool_cap, tag) in &[
                (4, 0, "OptB p=4 pool=0 (790Q strict)"),
                (4, 5, "OptB p=4 pool=5 (790Q free-ord)"),
                (3, 0, "OptA2 p=3 pool=0 (789Q/790w/fs)"),
                (5, 0, "Upside p=5 pool=0 (791Q)"),
            ] {
                let (mut early_t, mut late_t) = (0.0f64, 0.0f64);
                let (mut early_m, mut late_m) = (0usize, 0usize);
                let (mut early_o, mut late_o) = (0usize, 0usize);
                let (mut pool_e, mut pool_l) = (0usize, 0usize);
                let mut max_peak = 0u64;

                for slot in 0..267usize {
                    let env = T1A5_ENV_267[slot] as usize;
                    let early = slot < 128;
                    let min_lo = if early { delta + 1 } else { 1 };
                    let lo = env.saturating_sub(half_win).max(min_lo);
                    let hi = (env + half_win.min(31)).min(256).min(lo + 63);
                    if lo > hi { continue; }
                    let spec = CofLadderSpec {
                        env: env as u16, lo, hi, early, delta, p_clean, ord_pool_cap, allow_hi_plus_one: false,
                    };
                    let mut b = B::new();
                    let x_core = b.alloc_n(w_x);
                    let y_core = b.alloc_n(w_y);
                    let _ext = b.alloc_n(delta);
                    let _tmp = b.alloc_n(delta);
                    let dy = b.alloc_n(256);
                    let _par = b.alloc();
                    let la_delta = b.alloc_n(6);
                    let _diff = b.alloc_n(6);
                    let a1 = b.alloc();
                    let c_seam = if early { None } else { Some(b.alloc()) };
                    let wires = CofWires { x_core: &x_core, y_core: &y_core, la_delta: &la_delta, a1, c_seam, dirty: &dy };
                    let receipts = fwd_cof_rolled(&mut b, &spec, &wires, 2);
                    let mid = b.ops.len();
                    let _ = b.take_sect_peak();
                    inv_cof_lsb(&mut b, &spec, &wires, &receipts);
                    max_peak = max_peak.max(b.take_sect_peak());
                    let (_, ex) = op_counts(&b.ops[mid..]);
                    let ol = spec.ord_len();
                    if early {
                        early_t += ex; early_m += spec.masked_len(); early_o += ol; pool_e += ord_pool_cap.min(ol);
                    } else {
                        late_t += ex; late_m += spec.masked_len(); late_o += ol; pool_l += ord_pool_cap.min(ol);
                    }
                }
                let e_ord_t = (3 * early_o - pool_e) as f64;
                let l_ord_t = (3 * late_o - pool_l) as f64;
                let e_rate = (early_t - e_ord_t) / early_m as f64;
                let l_rate = (late_t - l_ord_t) / late_m as f64;
                let avg_rate = (early_t + late_t - e_ord_t - l_ord_t) / (early_m + late_m) as f64;
                let reprice_row4b = 189_311.0 + 24_499.3 * avg_rate;
                eprintln!(
                    "  {:<34} | peak={:>3}Q | Early={:>5.2}/m Late={:>5.2}/m Avg={:>5.2}/m | 2-div={:>8.0} T | REPRICE Row4b={:>7.0} T (vs 543,082 spec)",
                    tag, max_peak, e_rate, l_rate, avg_rate, 2.0 * (early_t + late_t), reprice_row4b
                );
            }
        }
    }

    /// Test 4: Structural counterexample proving MSB-masked W3 C1 cannot run on `046cfc2d`/Option B's
    /// bit-reversed cofactor layout (non-zero `A/B` value bits at `l < k` leak garbage carry into `t_B[0]`).
    #[test]
    fn t1a5_prove_lsb_vs_msb_counterexample() {
        let x_val = [1u8, 1, 0, 0]; // l=0: A_bit=1; l=1..3: tB=1
        let y_val = [1u8, 0, 1, 0]; // l=0: B_bit=1; l=1..3: tA=2
        let mut c = 0u8;
        let mut carries = Vec::new();
        for l in 0..4 {
            carries.push(c);
            c = (x_val[l] & y_val[l]) | (c & (x_val[l] ^ y_val[l]));
        }
        assert_eq!(carries[1], 1);
        let corrupted = (0..3).fold(0u8, |acc, u| acc | (((y_val[1 + u] ^ x_val[1 + u] ^ carries[1 + u]) & 1) << u));
        assert_eq!(corrupted, 4);
        assert_ne!(corrupted, 3);
    }

    /// Test 5 (Regression test for `REVIEW_t10j.md` / `INTERFACES.md` locked Phase-B ownership):
    /// Verifies chained `f.drot -> f.value(clear X_core[0]^=d) -> i.cof(X_core[0]==0) ->
    /// i.value(restore X_core[0]^=d + extract d + z_if(d, bit_d)) -> inv_dundo(d_receipt=None)`
    /// across Early (`s = 60`) and Late (`s = 230`, incl. `LB = 1` & `DONE`) with explicit `d == 1`
    /// shots so double-XOR on `X_core[0]` and double `z_if(d, bit_d)` can never regress.
    #[test]
    fn t1a5_chained_value_dundo_d1_no_double_xor() {
        let delta = 10usize;
        let w_x = 257 - delta;
        let w_y = 256 - delta;
        let mut rng = Rng(0x10d0_7740_cafe_babe);

        for &(label, slot, lb_lo, act_const) in &[
            ("Early s=60  chained (d==1 + d==0)", 60usize, 165usize, true),
            ("Late  s=230 chained (d==1 + LB=1 + DONE)", 230usize, 1usize, false),
        ] {
            let env = T1A5_ENV_267[slot];
            let dspec = DundoSpec { env, lb_lo, delta, act_const, room: 6, lb_already_loaded: false };

            let mut b = B::new();
            let x_core = b.alloc_n(w_x);
            let y_core = b.alloc_n(w_y);
            let _ext = b.alloc_n(delta);
            let _tmp = b.alloc_n(delta);
            let dy = b.alloc_n(256);
            let _par = b.alloc();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let a1 = b.alloc();
            let d = b.alloc();
            let live_base = b.live; // 784 Q
            assert_eq!(live_base, 784);

            // 1. Forward f.drot (crot_up, LA_delta-=d, diff-=d, ghost d -> bit_d; NO CX(d, X_core[0])!)
            let dw_fwd = DundoWires {
                x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff,
                a1, d, d_receipt: None, dirty: &dy,
            };
            let bit_d = fwd_drot_ref(&mut b, &dspec, &dw_fwd);
            let op_after_fdrot = b.ops.len();

            // 2. Inverse i.value restore of wrapped MSB X_core[0] ^= d + bit_d repair (mirrors t10p::inv_value_ladder_on_lb:907-911)
            b.cx(d, x_core[0]);
            b.z_if(d, bit_d);
            let _ = b.take_sect_peak();

            // 3. Inverse inv_dundo with d_receipt = None (NO X_core[0]^=d, NO duplicate z_if!)
            let dw_inv = DundoWires {
                x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff,
                a1, d, d_receipt: None, dirty: &dy,
            };
            inv_dundo(&mut b, &dspec, &dw_inv);
            let peak = b.take_sect_peak();
            assert!(peak <= 790, "{label}: peak {peak} > 790");
            assert!(b.width() <= 790, "{label}: width {} > 790", b.width());

            // Build 64 shots with at least 24 explicit `d == 1` shots (plus `d == 0`, stall, and DONE in Late):
            let mut h = sha3::Shake256::default();
            h.update(b"chained-value-dundo-d1-regression");
            h.update(label.as_bytes());
            let mut xof = h.finalize_xof();
            let n_bits = b.fresh_bits(1)[0].0 as usize + 16;
            let mut sim = Simulator::new(b.width() as usize, n_bits, &mut xof);

            let mut init_x = vec![0u64; w_x];
            let mut init_y = vec![0u64; w_y];
            let mut exp_d_mask = 0u64;
            let mut d1_cnt = 0usize;

            for sh_idx in 0..64usize {
                let bit = 1u64 << sh_idx;
                let is_done = !act_const && sh_idx < 8;
                let is_stall = !is_done && sh_idx < 16;
                let force_d1 = !is_done && !is_stall && (sh_idx % 2 == 0);
                let lb = if is_done {
                    1
                } else if !act_const && sh_idx < 20 {
                    1
                } else {
                    let lo_v = (env as isize - 20).max(lb_lo as isize).max(2) as usize;
                    let hi_v = (env as usize + 20).min(if act_const { 240 } else { 40 }).max(lo_v);
                    lo_v + (rng.next() as usize % (hi_v - lo_v + 1))
                };
                let la = if is_done {
                    0
                } else {
                    let add = (rng.next() as usize % 8).min((env as usize + 31).saturating_sub(lb));
                    (lb + add).max(if force_d1 { 2 } else { 1 })
                };
                // Set X_core[0] = 0 on active d==1 shots (representing clean slot below t_B before crot_up):
                for j in 1..w_x - 1 {
                    if (rng.next() & 1) == 1 { init_x[j] |= bit; }
                }
                for j in 0..w_y {
                    if (rng.next() & 1) == 1 { init_y[j] |= bit; }
                }
                if !is_done && !is_stall {
                    init_x[w_x - 1] |= bit; // A_msb = 1
                    sim.qubits[a1.0 as usize] |= bit;
                    // Force Y_top > X_top when force_d1 and lb >= 2, else Y_top <= X_top:
                    let cmp_k = lb.min(WC) - 1;
                    if cmp_k > 0 {
                        let lane = w_x - 2; // top-1 lane
                        if force_d1 {
                            init_y[lane] |= bit;
                            init_x[lane] &= !bit;
                        } else {
                            init_x[lane] |= bit;
                            init_y[lane] &= !bit;
                        }
                    }
                    // Compute exact expected d from top min(lb, WC)-1 real lanes:
                    let mut gt = false;
                    for j in (w_x - lb.min(WC)..w_x - 1).rev() {
                        let xb = (init_x[j] & bit) != 0;
                        let yb = (init_y[j] & bit) != 0;
                        if xb != yb {
                            gt = yb;
                            break;
                        }
                    }
                    if gt {
                        exp_d_mask |= bit;
                        d1_cnt += 1;
                    }
                }
                let lad = (la as isize - env as isize).rem_euclid(64) as usize;
                let df = (la as isize - lb as isize).rem_euclid(64) as usize;
                for kb in 0..6 {
                    if ((lad >> kb) & 1) == 1 { sim.qubits[la_delta[kb].0 as usize] |= bit; }
                    if ((df >> kb) & 1) == 1 { sim.qubits[diff[kb].0 as usize] |= bit; }
                }
            }
            assert!(d1_cnt >= 20, "{label}: expected >= 20 d==1 shots, got {d1_cnt}");
            for j in 0..w_x { sim.qubits[x_core[j].0 as usize] = init_x[j]; }
            for j in 0..w_y { sim.qubits[y_core[j].0 as usize] = init_y[j]; }
            let mut dy_init = [0u64; 256];
            for j in 0..256 { dy_init[j] = rng.next(); sim.qubits[dy[j].0 as usize] = dy_init[j]; }
            let la_init: Vec<u64> = la_delta.iter().map(|q| sim.qubits[q.0 as usize]).collect();
            let df_init: Vec<u64> = diff.iter().map(|q| sim.qubits[q.0 as usize]).collect();

            // Run f.drot: verify wrapped A_msb == 1 sits at X_core[0] on every d==1 shot!
            sim.apply_iter(b.ops[..op_after_fdrot].iter());
            assert_eq!(sim.qubits[d.0 as usize], 0, "{label}: d not ghosted by f.drot");
            assert_eq!(sim.qubits[x_core[0].0 as usize] & exp_d_mask, exp_d_mask, "{label}: f.drot must leave wrapped A_msb at X_core[0]!");

            // Simulate f.value clearing X_core[0] ^= d (mirrors t10p::fwd_value_ladder_on_lb:736):
            sim.qubits[x_core[0].0 as usize] ^= exp_d_mask;
            assert_eq!(sim.qubits[x_core[0].0 as usize] & exp_d_mask, 0, "{label}: X_core[0] must be 0 during i.cof on d==1!");

            // Simulate i.value extracting d before restoring X_core[0] ^= d + repairing bit_d -> inv_dundo:
            sim.qubits[d.0 as usize] = exp_d_mask;
            sim.apply_iter(b.ops[op_after_fdrot..].iter());

            assert_eq!(sim.phase, 0, "{label}: phase mismatch {:016x}", sim.phase);
            assert_eq!(sim.qubits[d.0 as usize], 0, "{label}: d not erased!");
            assert_eq!(sim.qubits[a1.0 as usize], 0, "{label}: a1 not erased!");
            for j in 0..w_x { assert_eq!(sim.qubits[x_core[j].0 as usize], init_x[j], "{label}: x_core[{j}] mismatch!"); }
            for j in 0..w_y { assert_eq!(sim.qubits[y_core[j].0 as usize], init_y[j], "{label}: y_core[{j}] mismatch!"); }
            for j in 0..256 { assert_eq!(sim.qubits[dy[j].0 as usize], dy_init[j], "{label}: dirty[{j}] corrupted!"); }
            for kb in 0..6 {
                assert_eq!(sim.qubits[la_delta[kb].0 as usize], la_init[kb]);
                assert_eq!(sim.qubits[diff[kb].0 as usize], df_init[kb]);
            }
            for q in live_base..b.width() {
                assert_eq!(sim.qubits[q as usize], 0, "{label}: ancilla q{q} leak!");
            }
            eprintln!("  CHAINED REGRESSION PASS {label} | 64/64 ({d1_cnt} d==1) | peak={peak} Q | phase=0");
        }
    }

    /// Test 6 (Builder B `0-λ` bundle stress test):
    /// Verifies (a) `inv_cof_lsb` Triangular Gidney-MBU (`ord_pool_cap = 6`) on `delta = 0` across
    /// `s = 60` (`env > 32`, `P = 6`) AND `DONE`-capable tail slots `s = 210, 230, 266` (`env <= 32`,
    /// `P = 5` keeping `f` live) with explicit `LA_drot == 0` (`DONE`) + active shots; and
    /// (b) `inv_dundo` with `lb_already_loaded = true` + Zone-3 plain carry (`W5a-inv` + `W5c-inv`)
    /// across `s = 184, 205, 230` (including `DONE`, `LB = 1`, `d = 1`, `d = 0`).
    #[test]
    fn t1a5_bundle_b_done_and_lb_loaded_stress() {
        let mut rng = Rng(0xb0b0_6618_dead_beef);
        let w_x = 257usize;
        let w_y = 256usize;

        // (a) i.cof Triangular Gidney-MBU (`ord_pool_cap = 6`, `delta = 0`) incl. DONE slots:
        for &(label, slot, with_done) in &[
            ("d0 s=60  pool=6 (env>32, P=6)", 60usize, false),
            ("d0 s=210 pool=6 (env=32, P=5 + DONE)", 210usize, true),
            ("d0 s=230 pool=6 (env=16, P=5 + DONE)", 230usize, true),
            ("d0 s=266 pool=6 (env=0,  P=5 + DONE)", 266usize, true),
        ] {
            let env = T1A5_ENV_267[slot];
            let lo = (env as usize).saturating_sub(32).max(1);
            let hi = (env as usize + 31).min(256);
            let spec = CofLadderSpec {
                env, lo, hi, early: true, delta: 0, p_clean: 4, ord_pool_cap: 6, allow_hi_plus_one: false,
            };
            let mut b = B::new();
            let x_core = b.alloc_n(w_x);
            let y_core = b.alloc_n(w_y);
            let dy = b.alloc_n(256);
            let _par = b.alloc();
            let la_delta = b.alloc_n(6);
            let _diff = b.alloc_n(6);
            let a1 = b.alloc();
            assert_eq!(b.live, 783);
            let wires = CofWires { x_core: &x_core, y_core: &y_core, la_delta: &la_delta, a1, c_seam: None, dirty: &dy };
            let receipts = fwd_cof_rolled(&mut b, &spec, &wires, 3);
            let _ = b.take_sect_peak();
            inv_cof_lsb(&mut b, &spec, &wires, &receipts);
            let peak = b.take_sect_peak();
            assert!(peak <= 790, "{label}: peak {peak} > 790");
            assert!(b.width() <= 790, "{label}: width {} > 790", b.width());

            let mut h = sha3::Shake256::default();
            h.update(b"bundle-b-icof-done-stress");
            h.update(label.as_bytes());
            let mut xof = h.finalize_xof();
            let n_bits = b.fresh_bits(1)[0].0 as usize + 16;
            let mut sim = Simulator::new(b.width() as usize, n_bits, &mut xof);
            let mut init_x = vec![0u64; w_x];
            let mut init_y = vec![0u64; w_y];
            for j in 0..w_x { init_x[j] = rng.next(); sim.qubits[x_core[j].0 as usize] = init_x[j]; }
            for j in 0..w_y { init_y[j] = rng.next(); sim.qubits[y_core[j].0 as usize] = init_y[j]; }
            for sh in 0..64usize {
                let bit = 1u64 << sh;
                let is_done = with_done && sh < 24;
                let la_drot = if is_done { 0 } else { lo + (rng.next() as usize % (hi - lo + 1)) };
                let lad = (la_drot as isize - env as isize).rem_euclid(64) as usize;
                for kb in 0..6 { if ((lad >> kb) & 1) == 1 { sim.qubits[la_delta[kb].0 as usize] |= bit; } }
                if !is_done && (rng.next() & 1) == 1 { sim.qubits[a1.0 as usize] |= bit; }
            }
            let la_init: Vec<u64> = la_delta.iter().map(|q| sim.qubits[q.0 as usize]).collect();
            sim.apply_iter(b.ops.iter());
            assert_eq!(sim.phase, 0, "{label}: phase error {:016x}", sim.phase);
            for j in 0..w_x { assert_eq!(sim.qubits[x_core[j].0 as usize], init_x[j]); }
            for j in 0..w_y { assert_eq!(sim.qubits[y_core[j].0 as usize], init_y[j]); }
            for kb in 0..6 { assert_eq!(sim.qubits[la_delta[kb].0 as usize], la_init[kb]); }
            for q in 783..b.width() { assert_eq!(sim.qubits[q as usize], 0, "{label}: anc q{q} leak"); }
            eprintln!("  BUNDLE-B ICOF STRESS PASS {label} | 64/64 | peak={peak} Q | phase=0");
        }

        // (b) i.dundo with `lb_already_loaded = true` + Zone-3 plain carry across s=184, 205, 230:
        for &(label, slot, act_const) in &[
            ("d0 s=184 lb_loaded (25 Z3 lanes)", 184usize, true),
            ("d0 s=205 lb_loaded (Z2+Z3)", 205usize, true),
            ("d0 s=230 lb_loaded (LB=1 + DONE)", 230usize, false),
        ] {
            let env = T1A5_ENV_267[slot];
            let lb_lo = (env as usize).saturating_sub(32).max(1);
            let dspec_fwd = DundoSpec { env, lb_lo, delta: 0, act_const, room: 6, lb_already_loaded: false };
            let dspec_inv = DundoSpec { env, lb_lo, delta: 0, act_const, room: 6, lb_already_loaded: true };
            let mut b = B::new();
            let x_core = b.alloc_n(w_x);
            let y_core = b.alloc_n(w_y);
            let dy = b.alloc_n(256);
            let _par = b.alloc();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let a1 = b.alloc();
            let d = b.alloc();
            assert_eq!(b.live, 784);
            let dw = DundoWires {
                x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff,
                a1, d, d_receipt: None, dirty: &dy,
            };
            let bit_d = fwd_drot_ref(&mut b, &dspec_fwd, &dw);
            let op_mid = b.ops.len();
            b.cx(d, x_core[0]);
            b.z_if(d, bit_d);
            // Simulate i.value leaving `la_delta` holding `LB_delta_drot = LA_delta_drot - diff_drot`:
            super::super::len6::toggle_lb_delta(&mut b, &la_delta, &diff, true, 5);
            let _ = b.take_sect_peak();
            inv_dundo(&mut b, &dspec_inv, &dw);
            let peak = b.take_sect_peak();
            assert!(peak <= 790, "{label}: peak {peak} > 790");
            assert!(b.width() <= 790, "{label}: width {} > 790", b.width());

            let mut h = sha3::Shake256::default();
            h.update(b"bundle-b-dundo-lb-loaded-stress");
            h.update(label.as_bytes());
            let mut xof = h.finalize_xof();
            let n_bits = b.fresh_bits(1)[0].0 as usize + 16;
            let mut sim = Simulator::new(b.width() as usize, n_bits, &mut xof);
            let mut init_x = vec![0u64; w_x];
            let mut init_y = vec![0u64; w_y];
            let mut exp_d_mask = 0u64;
            for sh in 0..64usize {
                let bit = 1u64 << sh;
                let is_done = !act_const && sh < 12;
                let is_stall = !is_done && sh < 20;
                let lb = if is_done {
                    1
                } else if !act_const && sh < 28 {
                    1
                } else {
                    let lo_v = lb_lo.max(2);
                    let hi_v = (env as usize + 25).min(60).max(lo_v);
                    lo_v + (rng.next() as usize % (hi_v - lo_v + 1))
                };
                let la = if is_done {
                    0
                } else {
                    (lb + (rng.next() as usize % 6)).min(env as usize + 31)
                };
                for j in 1..w_x - 1 { if (rng.next() & 1) == 1 { init_x[j] |= bit; } }
                for j in 0..w_y { if (rng.next() & 1) == 1 { init_y[j] |= bit; } }
                if !is_done && !is_stall {
                    init_x[w_x - 1] |= bit;
                    sim.qubits[a1.0 as usize] |= bit;
                    let mut gt = false;
                    for j in (w_x - lb.min(WC)..w_x - 1).rev() {
                        let xb = (init_x[j] & bit) != 0;
                        let yb = (init_y[j] & bit) != 0;
                        if xb != yb { gt = yb; break; }
                    }
                    if gt { exp_d_mask |= bit; }
                }
                let lad = (la as isize - env as isize).rem_euclid(64) as usize;
                let df = (la as isize - lb as isize).rem_euclid(64) as usize;
                for kb in 0..6 {
                    if ((lad >> kb) & 1) == 1 { sim.qubits[la_delta[kb].0 as usize] |= bit; }
                    if ((df >> kb) & 1) == 1 { sim.qubits[diff[kb].0 as usize] |= bit; }
                }
            }
            for j in 0..w_x { sim.qubits[x_core[j].0 as usize] = init_x[j]; }
            for j in 0..w_y { sim.qubits[y_core[j].0 as usize] = init_y[j]; }
            let la_init: Vec<u64> = la_delta.iter().map(|q| sim.qubits[q.0 as usize]).collect();
            let df_init: Vec<u64> = diff.iter().map(|q| sim.qubits[q.0 as usize]).collect();
            sim.apply_iter(b.ops[..op_mid].iter());
            sim.qubits[x_core[0].0 as usize] ^= exp_d_mask;
            sim.qubits[d.0 as usize] = exp_d_mask;
            sim.apply_iter(b.ops[op_mid..].iter());
            assert_eq!(sim.phase, 0, "{label}: phase error {:016x}", sim.phase);
            assert_eq!(sim.qubits[d.0 as usize], 0);
            assert_eq!(sim.qubits[a1.0 as usize], 0);
            for j in 0..w_x { assert_eq!(sim.qubits[x_core[j].0 as usize], init_x[j]); }
            for j in 0..w_y { assert_eq!(sim.qubits[y_core[j].0 as usize], init_y[j]); }
            for kb in 0..6 {
                assert_eq!(sim.qubits[la_delta[kb].0 as usize], la_init[kb]);
                assert_eq!(sim.qubits[diff[kb].0 as usize], df_init[kb]);
            }
            for q in 784..b.width() { assert_eq!(sim.qubits[q as usize], 0, "{label}: anc q{q} leak"); }
            eprintln!("  BUNDLE-B DUNDO STRESS PASS {label} | 64/64 | peak={peak} Q | phase=0");
        }
    }
}
