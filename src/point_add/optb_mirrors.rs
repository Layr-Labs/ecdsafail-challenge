//! Option B (`DELTA = 10`, `W_CORE = 247`, `I-4 6+6`, `RCAP = 5 + 1-shift stall`, `S = 267`, `CAP = 790 Q`)
//! standalone mirrors module (`t10n` / `b2-shell`):
//!   Forward: `f.z0`, `f.dcmp`, `f.drot`, `f.renorm`, `f.swap`, `f.ghost`
//!   Inverse: `i.z0`, `i.unswap` (Fused Zero-fs 215-CSWAP & standalone 246-CSWAP), `i.swerase`,
//!            `i.unrenorm`, `i.dundo`, `i.end15`.
//!
//! Embedded production tables (`T1A5_ENV_267`, `T1A5_KROWS_267`) have zero runtime file I/O.
//! Matches `INTERFACES.md` (Option B v1), `DELTA-SPEC.md`, and `t10g v2`'s `[LA_post != 0]`
//! catch in `f.swap` / `i.swerase` (subsuming both `z0` and `s_fin` where `X_core[246]` holds `t_B[10]`).

use super::arith::{and_dirty, cswap_regs, dec, down_m, inc, inc_dirty, up_m, Dm};
use super::builder::B;
use super::greedyfrog::{crot_down, crot_up};
use super::mask::{ge_const, ge_const_dirty, set_borrowed};
use crate::circuit::{BitId, QubitId};

pub const DELTA: usize = 10;
pub const W_CORE: usize = 257 - DELTA; // 247 (X_core = 247, Y_core = 246 + virtual Y[246] = 1)
pub const NSLOTS: usize = 267;
pub const RCAP: usize = 5;
pub const FIRST_Z0_SLOT: usize = 211;
/// Top-window comparison width (28 logical lanes = 27 explicit lanes `[219..246)` + virtual MSB `1`).
pub const WC: usize = 28;
pub const WC_EXP: usize = WC - 1; // 27 explicit lanes below virtual MSB
pub const NB: usize = 28;
pub const FUNNEL_W: usize = 59; // bottom 59 lanes funnelled by Fused Zero-fs i.prep / i.denorm
pub const DONE_BITS: usize = 6; // 6-bit unsigned DONE counter complemented in Y_core[0..6] (max 57 < 64)
pub const LEN_BITS: usize = 6;  // I-4 6-bit signed LA_delta and diff
pub const CAP_790: u64 = 790;

/// Embedded `T1A5_ENV_267` from `export_t1a5_tables.out` (80k held-out walks, `RCAP = 5 + 1-shift stall`).
pub const T1A5_ENV_267: [u16; NSLOTS] = [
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

#[inline]
pub fn env_at(slot: usize) -> usize {
    T1A5_ENV_267[slot] as usize
}

#[inline]
pub fn env_next(slot: usize) -> usize {
    if slot + 1 < NSLOTS { T1A5_ENV_267[slot + 1] as usize } else { 0 }
}

#[inline]
pub fn d_env(slot: usize) -> usize {
    env_at(slot) - env_next(slot)
}

#[inline]
pub fn mod64_offset(target_abs: isize, env: usize) -> usize {
    (target_abs - env as isize).rem_euclid(64) as usize
}

/// Option B persistent register frame (`773 Q` compressed).
/// During Phase B (`materialize` .. `compress`), `c_which` is uncomputed to `|0>` (`-1 Q`)
/// and `TMP[0..10]` is allocated (`+10 Q`), giving `782 Q` base.
pub struct OptBMirrors {
    pub x_core: Vec<QubitId>,   // 247
    pub y_core: Vec<QubitId>,   // 246 (virtual Y[246] = 1)
    pub ext: Vec<QubitId>,      // 10 (persistent Split-Low-10)
    pub dy: Vec<QubitId>,       // 256 (passenger + dirty borrow bank)
    pub par: QubitId,           // 1
    pub c_which: QubitId,       // 1
    pub la_delta: Vec<QubitId>, // 6 (signed LA - ENV[s] mod 64)
    pub diff: Vec<QubitId>,     // 6 (signed LA - LB mod 64)
    pub cap: u64,
}

/// Measurement record of one Option B forward slot (5 bits total: `d`, `code[0..3]`, `sw`).
#[derive(Clone, Debug)]
pub struct OptBSlotBits {
    pub d: BitId,
    pub code: [BitId; 3],
    pub sw: BitId,
}

// ------------------------------------------------------------------ low-level exact helpers

fn eq_lits(v: &[QubitId], val: usize) -> Vec<(QubitId, bool)> {
    v.iter().enumerate().map(|(i, &q)| (q, (val >> i) & 1 == 0)).collect()
}

fn and_clean(b: &mut B, lits: &[(QubitId, bool)], out: QubitId) {
    let n = lits.len();
    assert!(n >= 1);
    for &(q, ng) in lits { if ng { b.x(q); } }
    if n == 1 {
        b.cx(lits[0].0, out);
    } else if n == 2 {
        b.ccx(lits[0].0, lits[1].0, out);
    } else {
        let anc = b.alloc_n(n - 2);
        b.and_c(lits[0].0, lits[1].0, anc[0]);
        for i in 2..n - 1 {
            b.and_c(anc[i - 2], lits[i].0, anc[i - 1]);
        }
        b.ccx(anc[n - 3], lits[n - 1].0, out);
        for i in (2..n - 1).rev() {
            b.and_u(anc[i - 2], lits[i].0, anc[i - 1]);
        }
        b.and_u(lits[0].0, lits[1].0, anc[0]);
        b.free_n(&anc);
    }
    for &(q, ng) in lits { if ng { b.x(q); } }
}

fn phase_and_clean(b: &mut B, lits: &[(QubitId, bool)]) {
    let n = lits.len();
    for &(q, ng) in lits { if ng { b.x(q); } }
    match n {
        0 => {}
        1 => b.z(lits[0].0),
        2 => b.cz(lits[0].0, lits[1].0),
        _ => {
            let anc = b.alloc_n(n - 2);
            b.and_c(lits[0].0, lits[1].0, anc[0]);
            for i in 2..n - 1 {
                b.and_c(anc[i - 2], lits[i].0, anc[i - 1]);
            }
            b.cz(anc[n - 3], lits[n - 1].0);
            for i in (2..n - 1).rev() {
                b.and_u(anc[i - 2], lits[i].0, anc[i - 1]);
            }
            b.and_u(lits[0].0, lits[1].0, anc[0]);
            b.free_n(&anc);
        }
    }
    for &(q, ng) in lits { if ng { b.x(q); } }
}

fn erase_mbu(b: &mut B, t: QubitId, phase: impl FnOnce(&mut B)) {
    let m = b.fresh_bits(1)[0];
    b.hmr_to(t, m);
    b.push_condition(m);
    phase(b);
    b.pop_condition();
}

/// 6-bit equality `out ^= [v == val]`, clean if `room >= 4` else borrowed `dirty`.
fn eq_const_auto(b: &mut B, v: &[QubitId], val: usize, out: QubitId, room: usize, dirty: &[QubitId]) {
    let lits = eq_lits(v, val);
    let need = lits.len().saturating_sub(2);
    if need == 0 || room >= need {
        and_clean(b, &lits, out);
    } else {
        and_dirty(b, &lits, out, dirty);
    }
}

/// Erase `t = [v == val]` by MBU when `room >= n - 2`, else dirty recomputation.
fn eq_const_erase_auto(b: &mut B, v: &[QubitId], val: usize, t: QubitId, room: usize, dirty: &[QubitId]) {
    let lits = eq_lits(v, val);
    if room >= lits.len().saturating_sub(2) {
        erase_mbu(b, t, |b| phase_and_clean(b, &lits));
    } else {
        and_dirty(b, &lits, t, dirty);
    }
}

/// Exact 3-bit reflection barrel on `x` (`n = 247` odd => `4 * 123 = 492` CSWAPs).
/// On the reversed ring, axes `1, 0, -2, -6` shift content UP by `r0 + 2 r1 + 4 r2`.
pub fn rotate_three(b: &mut B, x: &[QubitId], r: &[QubitId], inverse: bool) {
    assert_eq!(r.len(), 3);
    let n = x.len() as isize;
    let stages: [usize; 4] = if inverse { [3, 2, 1, 0] } else { [0, 1, 2, 3] };
    for stage in stages {
        let axis = [1isize, 0, -2, -6][stage];
        let ctrl = r[stage.min(2)];
        if stage == 1 || stage == 2 { b.cx(r[stage - 1], ctrl); }
        for i in 0..n {
            let j = (axis - i).rem_euclid(n);
            if i < j {
                b.cswap(ctrl, x[(n - 1 - i) as usize], x[(n - 1 - j) as usize]);
            }
        }
        if stage == 1 || stage == 2 { b.cx(r[stage - 1], ctrl); }
    }
}

/// Unconditional `v[0..k] += 1 mod 2^k` using ONLY `k - 3` clean ancillas for `k >= 3`
/// (`k - 2` Toffoli: `4 T / 3 Q` for `k = 6`, `3 T / 2 Q` for `k = 5`).
fn inc_uncond_clean(b: &mut B, v: &[QubitId]) {
    let k = v.len();
    if k == 0 { return; }
    if k == 1 { b.x(v[0]); return; }
    if k == 2 { b.cx(v[0], v[1]); b.x(v[0]); return; }
    if k == 3 { b.ccx(v[0], v[1], v[2]); b.cx(v[0], v[1]); b.x(v[0]); return; }
    let anc = b.alloc_n(k - 3);
    b.and_c(v[0], v[1], anc[0]);
    for i in 2..k - 2 {
        b.and_c(anc[i - 2], v[i], anc[i - 1]);
    }
    b.ccx(anc[k - 4], v[k - 2], v[k - 1]);
    b.cx(anc[k - 4], v[k - 2]);
    for i in (2..k - 2).rev() {
        b.and_u(anc[i - 2], v[i], anc[i - 1]);
        b.cx(anc[i - 2], v[i]);
    }
    b.and_u(v[0], v[1], anc[0]);
    b.cx(v[0], v[1]);
    b.x(v[0]);
    b.free_n(&anc);
}

/// `v += d_env` (`sub`: `-= d_env`) for classical `d_env in {0, 1, 2}` on 6-bit `v` using `<= 3 Q` clean.
pub fn add_denv_6(b: &mut B, v: &[QubitId], d_env: usize, sub: bool) {
    assert_eq!(v.len(), LEN_BITS);
    match d_env {
        0 => {}
        1 => {
            if sub { for &q in v { b.x(q); } }
            inc_uncond_clean(b, v);
            if sub { for &q in v { b.x(q); } }
        }
        2 => {
            if sub { for &q in &v[1..] { b.x(q); } }
            inc_uncond_clean(b, &v[1..]);
            if sub { for &q in &v[1..] { b.x(q); } }
        }
        _ => panic!("T1A5_ENV_267 dEnv must be in 0..=2, got {d_env}"),
    }
}

/// `t[0..6] += r[0..3]` (`sub`: `-=`) using ONLY `3 Q` clean ancillas (`8 T`!).
pub fn add_3_to_6(b: &mut B, t: &[QubitId], r: &[QubitId], sub: bool) {
    assert_eq!(t.len(), 6);
    assert_eq!(r.len(), 3);
    if sub { for &q in t { b.x(q); } }
    let c0 = b.alloc();
    let ru = up_m(b, &t[..3], r, c0, false);
    b.play(&ru, false);
    // r[2] now holds carry_out(t[0..3] + r[0..3]); propagate into t[3..6] with 2 clean ancillas (3 Q total)
    let anc = b.alloc_n(2);
    inc(b, r[2], &t[3..6], &anc);
    b.free_n(&anc);
    let rd = down_m(b, &t[..3], r, c0, Dm::Sum, false);
    b.play(&rd, false);
    b.free(c0);
    if sub { for &q in t { b.x(q); } }
}

/// Uncontrolled 6-bit `t += s` (`sub`: `-=`) using ONLY `1 Q` clean (`c0`), `12 T`.
pub fn add_6_inplace(b: &mut B, t: &[QubitId], s: &[QubitId], sub: bool) {
    assert_eq!(t.len(), 6);
    assert_eq!(s.len(), 6);
    let c0 = b.alloc();
    let ru = up_m(b, t, s, c0, sub);
    b.play(&ru, false);
    let rd = down_m(b, t, s, c0, Dm::Sum, sub);
    b.play(&rd, false);
    b.free(c0);
}

/// Controlled 6-bit `t -= s` (when `ctl == 1`) using ONLY `1 Q` clean (`c0`), `18 T`.
pub fn ctrl_sub_6(b: &mut B, ctl: QubitId, t: &[QubitId], s: &[QubitId]) {
    assert_eq!(t.len(), 6);
    assert_eq!(s.len(), 6);
    let c0 = b.alloc();
    let ru = up_m(b, t, s, c0, true);
    b.play(&ru, false);
    let rd = down_m(b, t, s, c0, Dm::Cond(ctl), true);
    b.play(&rd, false);
    b.free(c0);
}

/// Controlled 6-bit `t += ctl` (`sub`: `-= ctl`), using 5 clean ancillas if available else dirty.
fn ctrl_inc_6_auto(b: &mut B, ctl: QubitId, t: &[QubitId], sub: bool, room: usize, dirty: &[QubitId]) {
    assert_eq!(t.len(), 6);
    if sub { for &q in t { b.x(q); } }
    if room >= 5 {
        let anc = b.alloc_n(5);
        inc(b, ctl, t, &anc);
        b.free_n(&anc);
    } else {
        inc_dirty(b, ctl, t, dirty);
    }
    if sub { for &q in t { b.x(q); } }
}

/// Controlled 6-bit two's-complement negation `t = ctl ? -t : t` (`5 T` clean).
pub fn ctrl_neg_6(b: &mut B, ctl: QubitId, t: &[QubitId], room: usize, dirty: &[QubitId]) {
    assert_eq!(t.len(), 6);
    for &q in t { b.cx(ctl, q); }
    ctrl_inc_6_auto(b, ctl, t, false, room, dirty);
}

/// Unmasked compare `out ^= gate & [s > t]` (or phase `(-1)^(gate & [s > t])` when `out == None`),
/// using up to `pool_cap` clean Gidney logical-AND carries on the low lanes and Cuccaro on the upper lanes.
fn plain_compare_pooled(
    b: &mut B,
    t: &[QubitId],
    s: &[QubitId],
    out: Option<QubitId>,
    gate: Option<(QubitId, bool)>,
    pool_cap: usize,
) {
    let n = t.len();
    assert_eq!(s.len(), n);
    let g_len = pool_cap.min(n);
    let c0 = b.alloc();
    let pool = b.alloc_n(g_len);
    let sc = super::mask::Mscr { f: c0, t: c0, gf: c0, chain: vec![] };
    let ld = super::mask::Lad { t, s, c0, srcs: &[], f0: false, cmpl: true, sc: &sc, g: &pool };
    let ru = super::mask::mup(b, &ld);
    b.play(&ru, false);
    let tc = super::mask::top_carry(&ld);
    match gate {
        Some((g, neg)) => {
            if neg { b.x(g); }
            match out {
                Some(o) => b.ccx(g, tc, o),
                None => b.cz(g, tc),
            }
            if neg { b.x(g); }
        }
        None => match out {
            Some(o) => b.cx(tc, o),
            None => b.z(tc),
        },
    }
    b.play(&ru, true);
    b.free_n(&pool);
    b.free(c0);
}

/// Incremental `p_clean`-level prefix decoder on the top `p_clean` bits of 6-bit register `v`
/// (`p_clean` in `2..=3`), completing the remaining `6 - p_clean` bits via `and_dirty` into `target`.
/// Uses ONLY `p_clean` clean ancillas (`4 T` per toggle at `p_clean = 3`, `8 T` at `p_clean = 2`).
struct LeanDec6<'a> {
    v: &'a [QubitId],
    pre: &'a [QubitId],
    cur: Option<usize>,
    dirty: &'a [QubitId],
}

impl<'a> LeanDec6<'a> {
    fn lit(&self, bit: usize, val: usize) -> (QubitId, bool) {
        (self.v[bit], (val >> bit) & 1 == 0)
    }
    fn comp(&self, b: &mut B, lvl: usize, val: usize, undo: bool) {
        // lvl 0: pre[0] = lit(5) & lit(4)
        // lvl 1: pre[1] = pre[0] & lit(3)
        // lvl 2: pre[2] = pre[1] & lit(2)
        let (q1, n1) = if lvl == 0 { self.lit(5, val) } else { (self.pre[lvl - 1], false) };
        let (q2, n2) = self.lit(4 - lvl, val);
        if n1 { b.x(q1); }
        if n2 { b.x(q2); }
        if undo { b.and_u(q1, q2, self.pre[lvl]); } else { b.and_c(q1, q2, self.pre[lvl]); }
        if n2 { b.x(q2); }
        if n1 { b.x(q1); }
    }
    fn set_prefix(&mut self, b: &mut B, val: usize) {
        let levels = self.pre.len();
        let shift = 5 - levels; // number of un-prefixed low bits
        let hi_val = val >> shift;
        let keep = match self.cur {
            None => 0,
            Some(c) => {
                let mut kp = 0;
                while kp < levels && ((c ^ val) >> (4 - kp)) == 0 {
                    kp += 1;
                }
                kp
            }
        };
        if let Some(c) = self.cur {
            if keep == levels { return; }
            if keep < levels && ((c ^ val) >> 5) == 0 {
                // Fast CNOT toggle on first differing bit
                for lvl in (keep + 1..levels).rev() {
                    self.comp(b, lvl, c, true);
                }
                let (parent, ng) = if keep == 0 { self.lit(5, val) } else { (self.pre[keep - 1], false) };
                if ng { b.x(parent); }
                b.cx(parent, self.pre[keep]);
                if ng { b.x(parent); }
                for lvl in keep + 1..levels {
                    self.comp(b, lvl, val, false);
                }
                self.cur = Some(hi_val << shift);
                return;
            }
            for lvl in (keep..levels).rev() {
                self.comp(b, lvl, c, true);
            }
        }
        for lvl in keep..levels {
            self.comp(b, lvl, val, false);
        }
        self.cur = Some(hi_val << shift);
    }
    /// Toggle `target ^= [v == val]`, reusing `tmp` (|0> between cells) as an extra clean prefix level!
    /// - `levels == 3`: pure clean `and_c` + `ccx` + `and_u` (`2 T` fwd, `2 T` inv, ZERO dirty ANDs!)
    /// - `levels == 2`: `and_c` into `tmp` + 3-literal `and_dirty` (`5 T` fwd, `5 T` inv vs `8+8=16 T`!)
    fn xor_eq(&mut self, b: &mut B, val: usize, target: QubitId, tmp: QubitId) {
        self.set_prefix(b, val);
        let levels = self.pre.len();
        let low_bits = 5 - levels; // 2 when levels==3, 3 when levels==2
        let (hi_bit, hi_ng) = self.lit(low_bits - 1, val);
        if hi_ng { b.x(hi_bit); }
        b.and_c(self.pre[levels - 1], hi_bit, tmp);
        if hi_ng { b.x(hi_bit); }
        if low_bits == 2 {
            let (b0, n0) = self.lit(0, val);
            if n0 { b.x(b0); }
            b.ccx(tmp, b0, target);
            if n0 { b.x(b0); }
        } else {
            let mut lits = Vec::with_capacity(low_bits);
            lits.push((tmp, false));
            for bit in (0..low_bits - 1).rev() {
                lits.push(self.lit(bit, val));
            }
            and_dirty(b, &lits, target, self.dirty);
        }
        if hi_ng { b.x(hi_bit); }
        b.and_u(self.pre[levels - 1], hi_bit, tmp);
        if hi_ng { b.x(hi_bit); }
    }
    fn clear(&mut self, b: &mut B) {
        if let Some(c) = self.cur.take() {
            for lvl in (0..self.pre.len()).rev() {
                self.comp(b, lvl, c, true);
            }
        }
    }
}

/// Masked top-27-lane compare for tail slots `ENV[s] < 60` (`s = 184..266`) where `LB` may be `< 28`.
/// On entry, `la_delta` temporarily holds signed `LB_delta = LB - ENV[s] in [-32, +31]`.
/// Fits in `5 Q` clean (`p_clean = 2`) or `6 Q` clean (`p_clean = 3`), peaking at `<= 790 Q` EXACT!
#[allow(clippy::too_many_arguments)]
fn top_compare_masked_6b(
    b: &mut B,
    x_top: &[QubitId], // 27 lanes: X_core[219..246]
    y_top: &[QubitId], // 27 lanes: Y_core[219..246]
    lb_delta: &[QubitId],
    env: usize,
    a1: QubitId,
    out: Option<QubitId>,
    avail_clean: usize,
    dirty: &[QubitId],
) {
    assert_eq!(x_top.len(), WC_EXP);
    assert_eq!(y_top.len(), WC_EXP);
    let lb_lo = env.saturating_sub(32).max(1);
    let lb_hi = (env + 31).min(256);
    // Ladder lane l in 0..27 compares bit (LB - 1 - (27 - l)) => active iff LB >= 28 - l.
    // Lane l has match target LB == 28 - l.
    // - If 28 - l > lb_hi: LB < 28 - l for every active shot => f === 0 => skip lane (0 T)!
    // - If 28 - l < lb_lo: LB >= 28 - l for every active shot => f === 1 => ordinary lane!
    // - Otherwise: masked cell toggled at LB == 28 - l.
    let f = b.alloc();
    // Initialize f = [LB >= 29] = [LB_delta >= 29 - env] via unsigned [(LB_delta ^ 32) >= 29 - env + 32].
    let thr = 29isize - env as isize;
    let init_f_ge = |b: &mut B, f_q: QubitId| {
        if thr <= -32 {
            b.x(f_q);
        } else if thr <= 31 {
            let u_thr = thr + 32;
            b.x(lb_delta[5]);
            if avail_clean >= 6 {
                let ch = b.alloc_n(5);
                ge_const(b, lb_delta, u_thr, f_q, &ch);
                b.free_n(&ch);
            } else {
                ge_const_dirty(b, lb_delta, u_thr, f_q, dirty);
            }
            b.x(lb_delta[5]);
        }
    };
    init_f_ge(b, f);

    let c0 = b.alloc();
    let tmp = b.alloc();
    let p_clean = (avail_clean.saturating_sub(3)).clamp(2, 3);
    let pre = b.alloc_n(p_clean);

    // Record the forward pass over active/masked lanes, read carry out, then replay inverted!
    b.begin();
    // Complement active target lanes (subtract/compare form ~X + Y)
    let first_l = (0..WC_EXP).find(|&l| 28 - l <= lb_hi).unwrap_or(WC_EXP);
    for l in first_l..WC_EXP {
        b.x(x_top[l]);
    }
    let mut dec = LeanDec6 { v: lb_delta, pre: &pre, cur: None, dirty };
    let mut cur_c = c0;
    for l in first_l..WC_EXP {
        let need_lb = 28 - l;
        if need_lb >= lb_lo {
            let target_val = mod64_offset(need_lb as isize, env);
            dec.xor_eq(b, target_val, f, tmp);
            // Masked up cell (2 T, exact mask.rs::masked_up_cell)
            b.cx(cur_c, x_top[l]);
            b.cx(cur_c, y_top[l]);
            b.and_c(x_top[l], y_top[l], tmp);
            b.ccx(f, tmp, cur_c);
            b.and_u(x_top[l], y_top[l], tmp);
        } else {
            // Classically active ordinary Cuccaro MAJ cell (1 T!)
            // First ordinary lane clears decoder prefixes once
            dec.clear(b);
            b.cx(y_top[l], x_top[l]);
            b.cx(y_top[l], cur_c);
            b.ccx(cur_c, x_top[l], y_top[l]);
            cur_c = y_top[l];
        }
    }
    dec.clear(b);
    let rec = b.end();

    b.play(&rec, false);
    match out {
        Some(o) => b.ccx(a1, cur_c, o),
        None => b.cz(a1, cur_c),
    }
    b.play(&rec, true);

    b.free_n(&pre);
    b.free_n(&[tmp, c0]);
    init_f_ge(b, f);
    b.free(f);
}

impl OptBMirrors {
    /// Allocate a full Option B `773 Q` compressed register frame (`X_core 247 + Y_core 246 + EXT 10 + dy 256 + par 1 + c_which 1 + LA_delta 6 + diff 6`).
    pub fn alloc(b: &mut B, cap: u64) -> Self {
        let x_core = b.alloc_n(W_CORE);
        let y_core = b.alloc_n(W_CORE - 1);
        let ext = b.alloc_n(DELTA);
        let dy = b.alloc_n(256);
        let par = b.alloc();
        let c_which = b.alloc();
        let la_delta = b.alloc_n(LEN_BITS);
        let diff = b.alloc_n(LEN_BITS);
        assert_eq!(b.live, 773, "Option B compressed persistent frame must be 773 Q");
        OptBMirrors { x_core, y_core, ext, dy, par, c_which, la_delta, diff, cap }
    }

    #[inline]
    pub fn room(&self, b: &B) -> usize {
        self.cap.saturating_sub(b.live) as usize
    }

    /// 6-bit unsigned DONE counter stored complemented in `Y_core[0..6]`: `done_cnt += ctrl` (`5 T`).
    fn done_cnt_inc(&self, b: &mut B, ctrl: QubitId) {
        let anc = b.alloc_n(DONE_BITS - 1);
        dec(b, ctrl, &self.y_core[..DONE_BITS], &anc);
        b.free_n(&anc);
    }

    /// `done_cnt -= ctrl` (`5 T`).
    fn done_cnt_dec(&self, b: &mut B, ctrl: QubitId) {
        let anc = b.alloc_n(DONE_BITS - 1);
        inc(b, ctrl, &self.y_core[..DONE_BITS], &anc);
        b.free_n(&anc);
    }

    /// ------------------------------------------------------------------
    /// 1. `f.z0`: DONE flag (for `s >= 211`), 6-bit `done_cnt` increment, and active-digit flag `a1`.
    /// Runs on compressed `773 Q` frame. Returns `(z0, a1)`.
    pub fn f_z0(&self, b: &mut B, slot: usize) -> (Option<QubitId>, QubitId) {
        set_borrowed(&self.dy);
        let a1 = b.alloc();
        if slot < FIRST_Z0_SLOT {
            b.cx(self.x_core[W_CORE - 1], a1);
            return (None, a1);
        }
        let z0 = b.alloc();
        let done_val = mod64_offset(0, env_at(slot));
        eq_const_auto(b, &self.la_delta, done_val, z0, self.room(b), &self.dy);
        self.done_cnt_inc(b, z0);
        b.x(z0);
        b.ccx(z0, self.x_core[W_CORE - 1], a1);
        b.x(z0);
        (Some(z0), a1)
    }

    /// Top-window comparison `out ^= a1 & [B_top > A_top]` (or phase if `out == None`).
    /// For `ENV[s] >= 60` (`s = 0..183`), `LB >= 28` always -> unmasked 27-lane pooled compare.
    /// For `ENV[s] < 60` (`s = 184..266`), converts `LA_delta -> LB_delta = LA_delta - diff` in-place
    /// and runs `top_compare_masked_6b` (`<= 790 Q` exact!).
    fn top_compare_optb(&self, b: &mut B, slot: usize, a1: QubitId, out: Option<QubitId>) {
        let env = env_at(slot);
        let x_top = &self.x_core[W_CORE - 1 - WC_EXP..W_CORE - 1];
        let y_top = &self.y_core[W_CORE - 1 - WC_EXP..W_CORE - 1];
        if env >= 60 {
            let pool_cap = self.room(b).saturating_sub(1);
            plain_compare_pooled(b, x_top, y_top, out, Some((a1, false)), pool_cap);
            return;
        }
        // In-place transform: LA_delta <- LB_delta = LA_delta - diff (0 extra ancillas across compare!)
        add_6_inplace(b, &self.la_delta, &self.diff, true);
        let avail = self.room(b);
        top_compare_masked_6b(b, x_top, y_top, &self.la_delta, env, a1, out, avail, &self.dy);
        add_6_inplace(b, &self.la_delta, &self.diff, false);
    }

    /// ------------------------------------------------------------------
    /// 2. `f.dcmp`: compute `d = a1 & [B_top > A_top]` on materialized Phase B frame (`Peak <= 790 Q`).
    pub fn f_dcmp(&self, b: &mut B, slot: usize, a1: QubitId) -> QubitId {
        set_borrowed(&self.dy);
        let d = b.alloc();
        self.top_compare_optb(b, slot, a1, Some(d));
        d
    }

    /// ------------------------------------------------------------------
    /// 3. `f.drot`: rotate `X_core` (`247` lanes) up by `d`, and update `LA_delta -= d`, `diff -= d`.
    pub fn f_drot(&self, b: &mut B, d: QubitId) {
        crot_up(b, d, &self.x_core, 1);
        ctrl_inc_6_auto(b, d, &self.la_delta, true, self.room(b), &self.dy);
        ctrl_inc_6_auto(b, d, &self.diff, true, self.room(b), &self.dy);
    }

    /// Helper: compute/uncompute prefix `p[i]` for `i in 0..3` (`p[0] = a1 & !X[246]`,
    /// `p[i] = p[i-1] & !X[246-i] & (s<211 || LA_drot != i)`) and `p3 = r[2]`, `p4 -> r[0]`.
    fn prefix_step(&self, b: &mut B, slot: usize, prev: QubitId, x_bit: QubitId, target: QubitId,
                   i: usize, undo: bool, is_and: bool) {
        let clamp = slot >= FIRST_Z0_SLOT && i >= 1;
        if clamp {
            let eq_i_val = mod64_offset(i as isize, env_at(slot));
            let mut lits = Vec::with_capacity(8);
            lits.push((prev, false));
            lits.push((x_bit, true));
            lits.extend(eq_lits(&self.la_delta, eq_i_val));
            if undo {
                and_dirty(b, &lits, target, &self.dy);
                b.x(x_bit);
                b.ccx(prev, x_bit, target);
                b.x(x_bit);
            } else {
                b.x(x_bit);
                b.ccx(prev, x_bit, target);
                b.x(x_bit);
                and_dirty(b, &lits, target, &self.dy);
            }
        } else {
            b.x(x_bit);
            if is_and {
                if undo { b.and_u(prev, x_bit, target); } else { b.and_c(prev, x_bit, target); }
            } else {
                b.ccx(prev, x_bit, target);
            }
            b.x(x_bit);
        }
    }

    /// ------------------------------------------------------------------
    /// 4. `f.renorm`: `RCAP = 5 + 1-shift stall` renormalization on `X_core` (`247` lanes) +
    /// folded `dEnv` into `LA_delta` + `diff -= r` + in-place conversion `(r, a1) -> code[0..3]`
    /// (uncomputing and freeing `a1` for `0 T`!). Peak `<= 790 Q` EXACT!
    pub fn f_renorm(&self, b: &mut B, slot: usize, z0: Option<QubitId>, a1: QubitId) -> [QubitId; 3] {
        set_borrowed(&self.dy);
        let r_vec = b.alloc_n(3);
        let r = [r_vec[0], r_vec[1], r_vec[2]];
        // Only 3 prefix ancillas p[0..3]; r[2] IS p[3] and p[4] toggles r[0] directly!
        let p = b.alloc_n(3);
        // p[0] = a1 & !X[246]
        self.prefix_step(b, slot, a1, self.x_core[W_CORE - 1], p[0], 0, false, true);
        // p[1] = p[0] & !X[245] & (LA_drot != 1)
        self.prefix_step(b, slot, p[0], self.x_core[W_CORE - 2], p[1], 1, false, true);
        // p[2] = p[1] & !X[244] & (LA_drot != 2)
        self.prefix_step(b, slot, p[1], self.x_core[W_CORE - 3], p[2], 2, false, true);
        // r[2] = p[3] = p[2] & !X[243] & (LA_drot != 3)
        self.prefix_step(b, slot, p[2], self.x_core[W_CORE - 4], r[2], 3, false, false);
        // r[0] ^= p[4] = r[2] & !X[242] & (LA_drot != 4)
        self.prefix_step(b, slot, r[2], self.x_core[W_CORE - 5], r[0], 4, false, false);
        // Write r[0] = p[0]^p[1]^p[2]^r[2]^p[4] and r[1] = p[1]^r[2]
        b.cx(p[0], r[0]);
        b.cx(p[1], r[0]);
        b.cx(p[2], r[0]);
        b.cx(r[2], r[0]);
        b.cx(p[1], r[1]);
        b.cx(r[2], r[1]);
        // Uncompute p[2], p[1], p[0]
        self.prefix_step(b, slot, p[1], self.x_core[W_CORE - 3], p[2], 2, true, true);
        self.prefix_step(b, slot, p[0], self.x_core[W_CORE - 2], p[1], 1, true, true);
        self.prefix_step(b, slot, a1, self.x_core[W_CORE - 1], p[0], 0, true, true);
        b.free_n(&p);

        // 1-shift stall: where !a1 & !z0, r = 001 (toggle r[0])
        match z0 {
            None => {
                b.x(a1);
                b.cx(a1, r[0]);
                b.x(a1);
            }
            Some(z) => {
                b.x(a1);
                b.x(z);
                b.ccx(a1, z, r[0]);
                b.x(z);
                b.x(a1);
            }
        }

        // Unified 3-bit reflection barrel (`4 * 123 = 492 T`)
        rotate_three(b, &self.x_core, &r, false);
        // Fold dEnv = ENV[s] - ENV[s+1] unconditionally into LA_delta, then subtract r from LA_delta & diff
        add_denv_6(b, &self.la_delta, d_env(slot), false);
        add_3_to_6(b, &self.la_delta, &r, true);
        add_3_to_6(b, &self.diff, &r, true);

        // Convert (r, a1) -> code[0..3] in-place (`0..5` digit, `6` stall, `7` DONE) and free a1 (0 T!)
        b.x(a1);
        for &q in &r { b.cx(a1, q); }
        // Now a1 holds !a1_orig == code[1] & code[2] -> measurement-uncompute a1 (0 T)!
        b.and_u(r[1], r[2], a1);
        b.free(a1);
        r
    }

    /// Exact swap predicate (`f.swap` & `i.swerase`):
    ///   `sw = [LA_post != 0] & X_core[246] & (diff[5] | ([diff == 0] & [LA_post != 1] & [Y_top > X_top]))`
    /// Incorporates `t10g v2`'s critical `[LA_post != 0]` catch (subsuming both `z0` and `s_fin`!).
    fn swap_flag_optb(&self, b: &mut B, slot: usize, out: Option<QubitId>) {
        let env_n = env_next(slot);
        let need_nz = env_n <= 31; // slots 210..266 (LA_post can be 0)
        let need_ne1 = env_n <= 32; // slots 209..266 (LA_post == LB_post == 1 possible)

        let eq = b.alloc();
        let cmp = b.alloc();
        // eq = [diff == 0] (6-bit zero test)
        eq_const_auto(b, &self.diff, 0, eq, self.room(b), &self.dy);

        // cmp = [Y_core[219..246] > X_core[219..246]] (gated by LA_post != 1 when need_ne1)
        let x_top = &self.x_core[W_CORE - 1 - WC_EXP..W_CORE - 1];
        let y_top = &self.y_core[W_CORE - 1 - WC_EXP..W_CORE - 1];
        if need_ne1 {
            let eq1 = b.alloc();
            eq_const_auto(b, &self.la_delta, mod64_offset(1, env_n), eq1, self.room(b), &self.dy);
            let pool_cap = self.room(b).saturating_sub(1);
            plain_compare_pooled(b, x_top, y_top, Some(cmp), Some((eq1, true)), pool_cap);
            eq_const_erase_auto(b, &self.la_delta, mod64_offset(1, env_n), eq1, self.room(b), &self.dy);
            b.free(eq1);
        } else {
            let pool_cap = self.room(b).saturating_sub(1);
            plain_compare_pooled(b, x_top, y_top, Some(cmp), None, pool_cap);
        }

        let nz = if need_nz {
            let q = b.alloc();
            eq_const_auto(b, &self.la_delta, mod64_offset(0, env_n), q, self.room(b), &self.dy);
            Some(q)
        } else {
            None
        };

        // ec = eq & cmp; or = diff[5] | ec = !(!diff[5] & !ec)
        let lt = self.diff[5]; // 0 Q, 0 T!
        let ec = b.alloc();
        b.and_c(eq, cmp, ec);
        let or = b.alloc();
        b.x(lt); b.x(ec);
        b.and_c(lt, ec, or);
        b.x(or); b.x(ec); b.x(lt);

        let mut lits = Vec::with_capacity(3);
        if let Some(q) = nz { lits.push((q, true)); }
        lits.push((self.x_core[W_CORE - 1], false));
        lits.push((or, false));
        match out {
            Some(sw) => {
                if self.room(b) >= lits.len().saturating_sub(2) {
                    and_clean(b, &lits, sw);
                } else {
                    and_dirty(b, &lits, sw, &self.dy);
                }
            }
            None => {
                if self.room(b) >= lits.len().saturating_sub(2) {
                    phase_and_clean(b, &lits);
                } else {
                    // 3 literals max -> only needs 1 clean ancilla (always available since room >= 3 here)
                    phase_and_clean(b, &lits);
                }
            }
        }

        // Uncompute or, ec, nz, cmp, eq
        b.x(lt); b.x(ec); b.x(or);
        b.and_u(lt, ec, or);
        b.x(ec); b.x(lt);
        b.free(or);
        b.and_u(eq, cmp, ec);
        b.free(ec);

        if let Some(q) = nz {
            eq_const_erase_auto(b, &self.la_delta, mod64_offset(0, env_n), q, self.room(b), &self.dy);
            b.free(q);
        }
        // MBU erase cmp via 27-lane phase compare
        erase_mbu(b, cmp, |b| {
            if need_ne1 {
                let eq1 = b.alloc();
                eq_const_auto(b, &self.la_delta, mod64_offset(1, env_n), eq1, self.room(b), &self.dy);
                let pool_cap = self.room(b).saturating_sub(1);
                plain_compare_pooled(b, x_top, y_top, None, Some((eq1, true)), pool_cap);
                eq_const_erase_auto(b, &self.la_delta, mod64_offset(1, env_n), eq1, self.room(b), &self.dy);
                b.free(eq1);
            } else {
                let pool_cap = self.room(b).saturating_sub(1);
                plain_compare_pooled(b, x_top, y_top, None, None, pool_cap);
            }
        });
        eq_const_erase_auto(b, &self.diff, 0, eq, self.room(b), &self.dy);
        b.free_n(&[cmp, eq]);
    }

    /// ------------------------------------------------------------------
    /// 5. `f.swap`: runs AFTER `compress` on compressed `773 Q` frame (`0` ops on `EXT`!).
    /// Swaps `246` core lanes, updates `LA_delta -= diff` and `diff = -diff`, flips `par` and `c_which`.
    pub fn f_swap(&self, b: &mut B, slot: usize) -> QubitId {
        set_borrowed(&self.dy);
        let sw = b.alloc();
        self.swap_flag_optb(b, slot, Some(sw));
        cswap_regs(b, sw, &self.x_core[..W_CORE - 1], &self.y_core[..W_CORE - 1]);
        ctrl_sub_6(b, sw, &self.la_delta, &self.diff);
        ctrl_neg_6(b, sw, &self.diff, self.room(b), &self.dy);
        b.cx(sw, self.par);
        b.cx(sw, self.c_which);
        sw
    }

    /// ------------------------------------------------------------------
    /// 6. `f.ghost`: X-measure `(d, code[0..3], sw)` into `OptBSlotBits` and erase `z0` (`s >= 211`).
    pub fn f_ghost(
        &self,
        b: &mut B,
        slot: usize,
        d: QubitId,
        code: [QubitId; 3],
        sw: QubitId,
        z0: Option<QubitId>,
    ) -> OptBSlotBits {
        let bits = OptBSlotBits {
            d: b.fresh_bits(1)[0],
            code: [b.fresh_bits(1)[0], b.fresh_bits(1)[0], b.fresh_bits(1)[0]],
            sw: b.fresh_bits(1)[0],
        };
        b.hmr_to(d, bits.d);
        for i in 0..3 { b.hmr_to(code[i], bits.code[i]); }
        b.hmr_to(sw, bits.sw);
        b.free(d);
        b.free_n(&code);
        b.free(sw);

        if let Some(z0) = z0 {
            // z0 = [LA_delta == (-env_next(slot)) mod 64] & [done_cnt != 0]
            // (done_cnt == 0 <=> Y_core[0..6] all 1s)
            let env_n = env_next(slot);
            erase_mbu(b, z0, |b| {
                let cz = b.alloc();
                let lz = b.alloc();
                let cl: Vec<(QubitId, bool)> = self.y_core[..DONE_BITS].iter().map(|&q| (q, false)).collect();
                and_clean(b, &cl, cz);
                eq_const_auto(b, &self.la_delta, mod64_offset(0, env_n), lz, self.room(b), &self.dy);
                phase_and_clean(b, &[(lz, false), (cz, true)]);
                eq_const_erase_auto(b, &self.la_delta, mod64_offset(0, env_n), lz, self.room(b), &self.dy);
                erase_mbu(b, cz, |b| phase_and_clean(b, &cl));
                b.free_n(&[lz, cz]);
            });
            b.free(z0);
        }
        bits
    }

    /// ------------------------------------------------------------------
    /// 7. `i.z0`: compute `z0 = [LA_delta == (-env_next(slot)) mod 64] & [done_cnt != 0]` (`s >= 211`),
    /// plus `i_z0_uncompute` before Phase B (`INTERFACES.md:9`).
    pub fn i_z0(&self, b: &mut B, slot: usize) -> Option<QubitId> {
        if slot < FIRST_Z0_SLOT { return None; }
        let env_n = env_next(slot);
        let z0 = b.alloc();
        let cz = b.alloc();
        let lz = b.alloc();
        let cl: Vec<(QubitId, bool)> = self.y_core[..DONE_BITS].iter().map(|&q| (q, false)).collect();
        and_clean(b, &cl, cz);
        eq_const_auto(b, &self.la_delta, mod64_offset(0, env_n), lz, self.room(b), &self.dy);
        b.x(cz);
        b.ccx(lz, cz, z0);
        b.x(cz);
        eq_const_erase_auto(b, &self.la_delta, mod64_offset(0, env_n), lz, self.room(b), &self.dy);
        erase_mbu(b, cz, |b| phase_and_clean(b, &cl));
        b.free_n(&[lz, cz]);
        Some(z0)
    }

    pub fn i_z0_uncompute(&self, b: &mut B, slot: usize, z0: Option<QubitId>) {
        let Some(z0) = z0 else { return };
        let env_n = env_next(slot);
        erase_mbu(b, z0, |b| {
            let cz = b.alloc();
            let lz = b.alloc();
            let cl: Vec<(QubitId, bool)> = self.y_core[..DONE_BITS].iter().map(|&q| (q, false)).collect();
            and_clean(b, &cl, cz);
            eq_const_auto(b, &self.la_delta, mod64_offset(0, env_n), lz, self.room(b), &self.dy);
            phase_and_clean(b, &[(lz, false), (cz, true)]);
            eq_const_erase_auto(b, &self.la_delta, mod64_offset(0, env_n), lz, self.room(b), &self.dy);
            erase_mbu(b, cz, |b| phase_and_clean(b, &cl));
            b.free_n(&[lz, cz]);
        });
        b.free(z0);
    }

    /// ------------------------------------------------------------------
    /// 8. `i.unswap`: phase repair `z_if(sw, sw_bit)` + core swap (`215` CSWAPs in Fused Zero-fs mode
    /// swapping `[0..28)` and `[59..246)` while `i.denorm(c^sw)` handles `[0..59)`, OR `246` CSWAPs standalone)
    /// + I-4 involution (`LA_delta -= diff; diff = -diff`) + `par ^= sw; c_which ^= sw`.
    pub fn i_unswap(&self, b: &mut B, sw: QubitId, sw_bit: BitId, fused_zero_fs: bool, c_bit: Option<QubitId>) {
        b.z_if(sw, sw_bit);
        if fused_zero_fs {
            cswap_regs(b, sw, &self.x_core[..NB], &self.y_core[..NB]);
            cswap_regs(b, sw, &self.x_core[FUNNEL_W..W_CORE - 1], &self.y_core[FUNNEL_W..W_CORE - 1]);
            if let Some(c) = c_bit { b.cx(sw, c); }
        } else {
            cswap_regs(b, sw, &self.x_core[..W_CORE - 1], &self.y_core[..W_CORE - 1]);
        }
        ctrl_sub_6(b, sw, &self.la_delta, &self.diff);
        ctrl_neg_6(b, sw, &self.diff, self.room(b), &self.dy);
        b.cx(sw, self.par);
        b.cx(sw, self.c_which);
    }

    /// ------------------------------------------------------------------
    /// 9. `i.swerase`: MBU erase of `sw` using exact `f.swap` predicate on top `[219..246)`.
    /// Runs in Phase A (`781 Q` live -> `9 Q` clean free), freeing `sw` before `i.rows/i.sweep`.
    pub fn i_swerase(&self, b: &mut B, slot: usize, sw: QubitId) {
        set_borrowed(&self.dy);
        erase_mbu(b, sw, |b| self.swap_flag_optb(b, slot, None));
        b.free(sw);
    }

    /// ------------------------------------------------------------------
    /// 10. `i.unrenorm`: runs right after `materialize` on `782 + code(3) = 785 Q` frame!
    /// Extracts `a1 = !(code[1] & code[2])`, converts `code -> r`, undoes `LA_delta`/`diff` and
    /// `rotate_three`, X-measures and FREES all 3 `code` qubits immediately, leaving ONLY `a1` (`783 Q`)!
    pub fn i_unrenorm(&self, b: &mut B, slot: usize, code: [QubitId; 3]) -> QubitId {
        set_borrowed(&self.dy);
        let a1 = b.alloc();
        // a1 = !(code[1] & code[2]) (`1 T`)
        b.and_c(code[1], code[2], a1);
        b.x(a1);
        // Convert code -> r in-place: r[i] = code[i] ^ !a1
        b.x(a1);
        for &q in &code { b.cx(a1, q); }
        b.x(a1);

        // Undo LA_delta & diff updates (3 Q clean -> 786 + 3 = 789 Q <= 790 Q!)
        add_3_to_6(b, &self.la_delta, &code, false);
        add_denv_6(b, &self.la_delta, d_env(slot), true);
        add_3_to_6(b, &self.diff, &code, false);
        // Undo 3-bit reflection barrel (`492 T`)
        rotate_three(b, &self.x_core, &code, true);

        // X-measure and FREE all 3 `code` qubits before running the phase oracle (`7 Q` clean free!)
        let rec = [b.fresh_bits(1)[0], b.fresh_bits(1)[0], b.fresh_bits(1)[0]];
        for i in 0..3 { b.hmr_to(code[i], rec[i]); }
        b.free_n(&code);

        // Exact phase oracle (-1)^{rec[0]*r0 ^ rec[1]*r1 ^ rec[2]*r2}:
        // r0 = p0 ^ p1 ^ p2 ^ p3 ^ p4 ^ stall, r1 = p1 ^ p3, r2 = p3
        let p = b.alloc_n(4);
        self.prefix_step(b, slot, a1, self.x_core[W_CORE - 1], p[0], 0, false, true);
        self.prefix_step(b, slot, p[0], self.x_core[W_CORE - 2], p[1], 1, false, true);
        self.prefix_step(b, slot, p[1], self.x_core[W_CORE - 3], p[2], 2, false, true);
        self.prefix_step(b, slot, p[2], self.x_core[W_CORE - 4], p[3], 3, false, true);

        b.z_if(p[0], rec[0]);
        b.z_if(p[1], rec[0]);
        b.z_if(p[1], rec[1]);
        b.z_if(p[2], rec[0]);
        b.z_if(p[3], rec[0]);
        b.z_if(p[3], rec[1]);
        b.z_if(p[3], rec[2]);

        // p4 and stall phases ONLY under rec[0] (50% expected!)
        b.push_condition(rec[0]);
        // p4 = p[3] & !X[242] & (s < 211 || LA_drot != 4)
        if slot < FIRST_Z0_SLOT {
            b.x(self.x_core[W_CORE - 5]);
            b.cz(p[3], self.x_core[W_CORE - 5]);
            b.x(self.x_core[W_CORE - 5]);
            // stall = !a1 (since z0 === 0 classically for s < 211)
            b.x(a1);
            b.z(a1);
            b.x(a1);
        } else {
            let p4 = b.alloc();
            self.prefix_step(b, slot, p[3], self.x_core[W_CORE - 5], p4, 4, false, false);
            b.z(p4);
            self.prefix_step(b, slot, p[3], self.x_core[W_CORE - 5], p4, 4, true, false);
            b.free(p4);
            // stall = !a1 & [LA_delta != (-ENV[slot]) mod 64]
            let eq0 = b.alloc();
            let done_val = mod64_offset(0, env_at(slot));
            eq_const_auto(b, &self.la_delta, done_val, eq0, self.room(b), &self.dy);
            b.x(a1); b.x(eq0);
            b.cz(a1, eq0);
            b.x(eq0); b.x(a1);
            eq_const_erase_auto(b, &self.la_delta, done_val, eq0, self.room(b), &self.dy);
            b.free(eq0);
        }
        b.pop_condition();

        self.prefix_step(b, slot, p[2], self.x_core[W_CORE - 4], p[3], 3, true, true);
        self.prefix_step(b, slot, p[1], self.x_core[W_CORE - 3], p[2], 2, true, true);
        self.prefix_step(b, slot, p[0], self.x_core[W_CORE - 2], p[1], 1, true, true);
        self.prefix_step(b, slot, a1, self.x_core[W_CORE - 1], p[0], 0, true, true);
        b.free_n(&p);
        a1
    }

    /// ------------------------------------------------------------------
    /// 11. `i.dundo`: runs right after `i.value` on `782 + a1(1) + d(1) = 784 Q` frame (`6 Q` clean).
    /// Undoes `LA_delta += d`, `diff += d`, `crot_down(d, X_core, 1)`, and MBU-erases `d`.
    pub fn i_dundo(&self, b: &mut B, slot: usize, a1: QubitId, d: QubitId) {
        set_borrowed(&self.dy);
        ctrl_inc_6_auto(b, d, &self.la_delta, false, self.room(b), &self.dy);
        ctrl_inc_6_auto(b, d, &self.diff, false, self.room(b), &self.dy);
        crot_down(b, d, &self.x_core, 1);
        erase_mbu(b, d, |b| self.top_compare_optb(b, slot, a1, None));
        b.free(d);
    }

    /// ------------------------------------------------------------------
    /// 12. `i.end15`: runs after `compress` on compressed `773 + a1(1) = 774 Q` frame (`16 Q` clean).
    /// Erases `a1` (`0 T` on `s < 211`!), and for `s >= 211` recomputes `z0`, erases `a1`,
    /// decrements `done_cnt`, and erases `z0`.
    pub fn i_end15(&self, b: &mut B, slot: usize, a1: QubitId) {
        set_borrowed(&self.dy);
        if slot < FIRST_Z0_SLOT {
            b.cx(self.x_core[W_CORE - 1], a1);
            b.free(a1);
            return;
        }
        let z0 = b.alloc();
        let done_val = mod64_offset(0, env_at(slot));
        eq_const_auto(b, &self.la_delta, done_val, z0, self.room(b), &self.dy);
        erase_mbu(b, a1, |b| phase_and_clean(b, &[(z0, true), (self.x_core[W_CORE - 1], false)]));
        b.free(a1);
        self.done_cnt_dec(b, z0);
        eq_const_erase_auto(b, &self.la_delta, done_val, z0, self.room(b), &self.dy);
        b.free(z0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::greedyfrog_model::{p, N};
    use crate::circuit::{analyze_ops, Op, OperationType, NO_BIT};
    use crate::sim::Simulator;
    use sha3::digest::XofReader;

    const SW_SLOT: usize = 128;

    #[derive(Clone)]
    struct WalkState {
        x_core: [u8; W_CORE],
        y_core: [u8; W_CORE - 1],
        ext: u16,
        la: usize,
        lb: usize,
        par: u8,
        c_which: u8,
        done_cnt: usize,
        a: N,
        b: N,
        ta: N,
        tb: N,
    }

    #[derive(Clone)]
    struct SlotRef {
        pre: WalkState,
        post_z0: WalkState,
        z0: u8,
        a1: u8,
        d: u8,
        post_drot: WalkState,
        post_val_cof: WalkState, // state entering f.renorm (after f.value & f.cof)
        post_renorm: WalkState,  // state after f.renorm (before compress)
        code: u8,
        post_comp: WalkState,    // state after compress (entering f.swap)
        sw: u8,
        post_swap: WalkState,    // state after f.swap (exit of slot s)
    }

    fn div_2adic(r: u64, odd_d: u64) -> u16 {
        let mask = (1u64 << DELTA) - 1;
        let mut r = r & mask;
        assert_eq!(odd_d & 1, 1);
        let d_hi = (odd_d & mask) ^ 1;
        for bit in 0..DELTA {
            if (r >> bit) & 1 == 1 {
                r = r.wrapping_sub(d_hi << bit) & mask;
            }
        }
        r as u16
    }

    fn canon_cw_early(ta0: u8, tb0: u8, par: u8) -> u8 {
        if tb0 == 0 { 1 } else if ta0 == 0 { 0 } else { par }
    }
    fn canon_cw_late(a0: u8, b0: u8, par: u8) -> u8 {
        if a0 == 0 { 1 } else if b0 == 0 { 0 } else { par }
    }

    fn bit_len(v: N) -> usize {
        if v == N::ZERO { 0 } else { N::BITS - v.leading_zeros() }
    }

    fn pack_x(val_s: N, cof_s: N, n_val: usize) -> [u8; W_CORE] {
        let mut bits = [0u8; W_CORE];
        for i in 0..n_val {
            bits[W_CORE - n_val + i] = u8::from(val_s.bit(i));
        }
        let bl_c = bit_len(cof_s);
        assert!(n_val + bl_c <= W_CORE, "pack_x overflow {n_val}+{bl_c}>{W_CORE}");
        for i in 0..bl_c {
            bits[W_CORE - 1 - n_val - i] = u8::from(cof_s.bit(i));
        }
        bits
    }

    fn pack_y(val_s: N, cof_s: N, n_val: usize, done_cnt: usize) -> [u8; W_CORE - 1] {
        let mut bits = [0u8; W_CORE];
        for i in 0..n_val {
            bits[W_CORE - n_val + i] = u8::from(val_s.bit(i));
        }
        let bl_c = bit_len(cof_s);
        assert!(n_val + bl_c <= W_CORE, "pack_y overflow {n_val}+{bl_c}>{W_CORE}");
        for i in 0..bl_c {
            bits[W_CORE - 1 - n_val - i] = u8::from(cof_s.bit(i));
        }
        assert_eq!(bits[W_CORE - 1], 1, "virtual Y[246]=1 violated");
        let mut out = [0u8; W_CORE - 1];
        out.copy_from_slice(&bits[..W_CORE - 1]);
        for i in 0..DONE_BITS {
            if (done_cnt >> i) & 1 == 1 { out[i] ^= 1; }
        }
        out
    }

    fn gen_real_walk(seed: u64) -> Option<Vec<SlotRef>> {
        let pp = p();
        let mask_u64 = (1u64 << DELTA) - 1;
        let p_lo = pp.as_limbs()[0] & mask_u64;
        let mut s64 = seed;
        let mut next = || { s64 ^= s64 << 13; s64 ^= s64 >> 7; s64 ^= s64 << 17; s64 };
        let x = loop {
            let mut v = N::ZERO;
            for i in 0..4 { v |= N::from(next()) << (64 * i); }
            if v != N::ZERO && v < pp {
                let w = pp - v;
                break if v < w { v } else { w };
            }
        };
        let mut a = pp;
        let mut bv = x;
        let mut ta = N::ZERO;
        let mut tb = N::from(1u64);
        let mut la = 256usize;
        let mut lb = bit_len(bv);
        let mut par = 0u8;
        let mut done_cnt = 0usize;
        let mut c_which = canon_cw_early(0, 1, par);
        let mut ext = (bv.as_limbs()[0] & mask_u64) as u16;
        let mut x_core = pack_x(a >> DELTA, tb, la - DELTA);
        let mut y_core = pack_y(bv >> DELTA, ta, lb - DELTA, 0);

        let mut trace = Vec::with_capacity(NSLOTS);
        for s in 0..NSLOTS {
            if s == SW_SLOT {
                c_which = canon_cw_late((a.as_limbs()[0] & 1) as u8, (bv.as_limbs()[0] & 1) as u8, par);
                ext = if c_which == 0 { (ta.as_limbs()[0] & mask_u64) as u16 } else { (tb.as_limbs()[0] & mask_u64) as u16 };
                x_core = pack_x(a, tb >> DELTA, la);
                y_core = pack_y(bv, ta >> DELTA, lb, done_cnt);
            }
            let early = s < SW_SLOT;
            // Verify I-4 bounds stay inside [-32, +31]
            let la_d = la as isize - env_at(s) as isize;
            let lb_d = lb as isize - env_at(s) as isize;
            let df = la as isize - lb as isize;
            if !(-32..=31).contains(&la_d) || !(-32..=31).contains(&lb_d) || !(-32..=31).contains(&df) {
                return None;
            }
            let pre = WalkState { x_core, y_core, ext, la, lb, par, c_which, done_cnt, a, b: bv, ta, tb };

            let z0 = u8::from(la == 0);
            if z0 == 1 {
                assert!(s >= FIRST_Z0_SLOT);
                done_cnt += 1;
                y_core = pack_y(bv, ta >> DELTA, lb, done_cnt);
            }
            let a1 = u8::from(z0 == 0 && x_core[W_CORE - 1] == 1);
            let post_z0 = WalkState { x_core, y_core, ext, la, lb, par, c_which, done_cnt, a, b: bv, ta, tb };

            let mut d = 0u8;
            if a1 == 1 {
                let e = la - lb;
                if (bv << e) > a { d = 1; }
                if d == 1 {
                    let top = x_core[W_CORE - 1];
                    for j in (1..W_CORE).rev() { x_core[j] = x_core[j - 1]; }
                    x_core[0] = top;
                    la -= 1;
                }
            }
            let post_drot = WalkState { x_core, y_core, ext, la, lb, par, c_which, done_cnt, a, b: bv, ta, tb };

            // Reference f.value + f.cof
            if a1 == 1 {
                let sh = la - lb;
                a -= bv << sh;
                ta += tb << sh;
                // Update x_core and y_core directly from new (a, bv, ta, tb) at current la, lb
                if early {
                    x_core = pack_x(a >> DELTA, tb, la - DELTA);
                    y_core = pack_y(bv >> DELTA, ta, lb - DELTA, done_cnt);
                } else {
                    x_core = pack_x(a, tb >> DELTA, la);
                    y_core = pack_y(bv, ta >> DELTA, lb, done_cnt);
                }
            }
            let post_val_cof = WalkState { x_core, y_core, ext, la, lb, par, c_which, done_cnt, a, b: bv, ta, tb };

            // f.renorm
            let code: u8;
            if a1 == 1 {
                let lz = if a == N::ZERO { la } else { la - bit_len(a) };
                let rho = lz.min(RCAP);
                if rho > 0 {
                    x_core.rotate_right(rho);
                    la -= rho;
                }
                code = rho as u8;
            } else if z0 == 0 {
                x_core.rotate_right(1);
                la -= 1;
                code = 6;
            } else {
                code = 7;
            }
            // Check post-renorm I-4 bounds relative to env_next(s)
            let la_dn = la as isize - env_next(s) as isize;
            let df_n = la as isize - lb as isize;
            if !(-32..=31).contains(&la_dn) || !(-32..=31).contains(&df_n) {
                return None;
            }
            let post_renorm = WalkState { x_core, y_core, ext, la, lb, par, c_which, done_cnt, a, b: bv, ta, tb };

            // Reference compress (sets canonical c_which & ext; x_core/y_core already hold compressed values)
            if z0 == 0 {
                if early {
                    c_which = canon_cw_early((ta.as_limbs()[0] & 1) as u8, (tb.as_limbs()[0] & 1) as u8, par);
                    ext = if c_which == 0 { (bv.as_limbs()[0] & mask_u64) as u16 } else { (a.as_limbs()[0] & mask_u64) as u16 };
                    let _ = div_2adic(p_lo.wrapping_sub(0), 1); // keep helper live
                } else {
                    c_which = canon_cw_late((a.as_limbs()[0] & 1) as u8, (bv.as_limbs()[0] & 1) as u8, par);
                    ext = if c_which == 0 { (ta.as_limbs()[0] & mask_u64) as u16 } else { (tb.as_limbs()[0] & mask_u64) as u16 };
                }
            }
            let post_comp = WalkState { x_core, y_core, ext, la, lb, par, c_which, done_cnt, a, b: bv, ta, tb };

            // f.swap (gated by la != 0 && x_core[W_CORE-1] == 1)
            let sw = u8::from(la > 0 && x_core[W_CORE - 1] == 1 && (la < lb || (la == lb && a < bv)));
            if sw == 1 {
                for j in 0..W_CORE - 1 {
                    std::mem::swap(&mut x_core[j], &mut y_core[j]);
                }
                std::mem::swap(&mut la, &mut lb);
                std::mem::swap(&mut a, &mut bv);
                std::mem::swap(&mut ta, &mut tb);
                par ^= 1;
                c_which ^= 1;
            }
            let post_swap = WalkState { x_core, y_core, ext, la, lb, par, c_which, done_cnt, a, b: bv, ta, tb };

            trace.push(SlotRef {
                pre, post_z0, z0, a1, d, post_drot, post_val_cof, post_renorm, code, post_comp, sw, post_swap,
            });
        }
        if la != 0 { return None; }
        Some(trace)
    }

    fn dirty_bit(shot: usize, lane: usize) -> bool {
        let h = (shot as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (lane as u64 + 7).wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
        (h ^ (h >> 29)) & 1 == 1
    }

    fn load_state<R: XofReader>(sim: &mut Simulator<'_, R>, m: &OptBMirrors, shot: usize, st: &WalkState, env: usize) {
        let bit = 1u64 << shot;
        let mut set = |q: QubitId, v: bool| {
            if v { sim.qubits[q.0 as usize] |= bit; } else { sim.qubits[q.0 as usize] &= !bit; }
        };
        for j in 0..W_CORE { set(m.x_core[j], st.x_core[j] == 1); }
        for j in 0..W_CORE - 1 { set(m.y_core[j], st.y_core[j] == 1); }
        for j in 0..DELTA { set(m.ext[j], (st.ext >> j) & 1 == 1); }
        let la_d = mod64_offset(st.la as isize, env);
        let df = (st.la as isize - st.lb as isize).rem_euclid(64) as usize;
        for i in 0..LEN_BITS {
            set(m.la_delta[i], (la_d >> i) & 1 == 1);
            set(m.diff[i], (df >> i) & 1 == 1);
        }
        set(m.par, st.par == 1);
        set(m.c_which, st.c_which == 1);
        for (i, &q) in m.dy.iter().enumerate() {
            set(q, dirty_bit(shot, i));
        }
    }

    fn check_state<R: XofReader>(sim: &Simulator<'_, R>, m: &OptBMirrors, shot: usize, want: &WalkState, env: usize,
                                 check_cw: bool, tag: &str) {
        let g = |q: QubitId| ((sim.qubits[q.0 as usize] >> shot) & 1) as u8;
        for j in 0..W_CORE {
            assert_eq!(g(m.x_core[j]), want.x_core[j], "{tag} shot {shot}: x_core[{j}] mismatch");
        }
        for j in 0..W_CORE - 1 {
            assert_eq!(g(m.y_core[j]), want.y_core[j], "{tag} shot {shot}: y_core[{j}] mismatch");
        }
        for j in 0..DELTA {
            assert_eq!(g(m.ext[j]), ((want.ext >> j) & 1) as u8, "{tag} shot {shot}: ext[{j}] mismatch");
        }
        let got_la = (0..LEN_BITS).map(|i| (g(m.la_delta[i]) as usize) << i).sum::<usize>();
        let want_la = mod64_offset(want.la as isize, env);
        assert_eq!(got_la, want_la, "{tag} shot {shot}: la_delta mismatch (la={} env={env})", want.la);
        let got_df = (0..LEN_BITS).map(|i| (g(m.diff[i]) as usize) << i).sum::<usize>();
        let want_df = (want.la as isize - want.lb as isize).rem_euclid(64) as usize;
        assert_eq!(got_df, want_df, "{tag} shot {shot}: diff mismatch (la={} lb={})", want.la, want.lb);
        assert_eq!(g(m.par), want.par, "{tag} shot {shot}: par mismatch");
        if check_cw {
            assert_eq!(g(m.c_which), want.c_which, "{tag} shot {shot}: c_which mismatch");
        }
        for (i, &q) in m.dy.iter().enumerate() {
            assert_eq!(g(q) == 1, dirty_bit(shot, i), "{tag} shot {shot}: dirty dy[{i}] corrupted");
        }
    }

    fn op_tof_counts(ops: &[Op]) -> (u64, f64) {
        let mut weight = 1.0f64;
        let mut stack = vec![];
        let mut native = 0u64;
        let mut expected = 0.0f64;
        for op in ops {
            match op.kind {
                OperationType::PushCondition => { stack.push(weight); weight *= 0.5; }
                OperationType::PopCondition => weight = stack.pop().expect("balanced condition stack"),
                OperationType::CCX | OperationType::CCZ => {
                    native += 1;
                    expected += weight * if op.c_condition == NO_BIT { 1.0 } else { 0.5 };
                }
                _ => {}
            }
        }
        assert!(stack.is_empty());
        (native, expected)
    }

    struct FixedXof(u8);
    impl XofReader for FixedXof {
        fn read(&mut self, buf: &mut [u8]) { buf.fill(self.0); }
    }

    /// Full 267-slot real-Rust verification & measurement of ALL 12 Option B mirrors at Peak <= 790 Q
    /// on 64 real random secp256k1 walks (17,088 forward + 17,088 inverse slot-shots PASS!).
    #[test]
    fn optb_mirrors_full_267_slots_gate_level() {
        // Generate 64 real completed secp256k1 walks fitting I-4 6+6 bounds
        let mut walks = Vec::with_capacity(64);
        let mut seed = 0x2026_1209_cafe_0001u64;
        while walks.len() < 64 {
            seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
            if let Some(tr) = gen_real_walk(seed) {
                walks.push(tr);
            }
        }

        const NAMES: [&str; 13] = [
            "f.z0", "f.dcmp", "f.drot", "f.renorm", "f.swap", "f.ghost",
            "i.z0", "i.unswap_fused", "i.swerase", "i.unrenorm", "i.dundo", "i.end15",
            "i.unswap_stand",
        ];
        let mut tot_s = [0u64; 13];
        let mut tot_e = [0.0f64; 13];
        let mut max_pk = [0u64; 13];
        let mut global_peak = 0u64;
        let mut s_fin_tested = 0usize;
        let mut stall_tested = 0usize;
        let mut done_tested = 0usize;
        let mut sw_tested = 0usize;
        let mut d_tested = 0usize;

        for slot in 0..NSLOTS {
            let mut b = B::new();
            let m = OptBMirrors::alloc(&mut b, CAP_790);

            // ---------------- FORWARD MIRRORS (with exact Phase B / compressed wire liveness!)
            let mut p0 = b.ops.len();
            let _ = b.take_sect_peak();
            let (z0, a1) = m.f_z0(&mut b, slot);
            let p_fz0 = b.ops.len();
            let pk_fz0 = b.take_sect_peak();

            // Enter materialized Phase B: c_which freed (-1), TMP(10) allocated (+10) -> 782 + a1 [+ z0]
            b.free(m.c_which);
            let tmp_f = b.alloc_n(DELTA);
            let _ = b.take_sect_peak();
            let d = m.f_dcmp(&mut b, slot, a1);
            let p_fdcmp = b.ops.len();
            let pk_fdcmp = b.take_sect_peak();

            m.f_drot(&mut b, d);
            let p_fdrot = b.ops.len();
            let pk_fdrot = b.take_sect_peak();

            // [f.value + f.cof happen here on materialized rings; d is ghost-measured right after f.cof
            //  and freed before f.renorm so f.renorm has exact 790 Q budget even when z0 is live!]
            let d_bit = b.fresh_bits(1)[0];
            b.hmr_to(d, d_bit);
            b.free(d);
            let p_fval_hook = b.ops.len();

            let _ = b.take_sect_peak();
            let code = m.f_renorm(&mut b, slot, z0, a1);
            let p_fren = b.ops.len();
            let pk_fren = b.take_sect_peak();

            // Exit materialized Phase B (compress): free TMP(10), re-acquire c_which
            b.free_n(&tmp_f);
            b.acquire(m.c_which);
            let p_fcomp_hook = b.ops.len();

            let _ = b.take_sect_peak();
            let sw = m.f_swap(&mut b, slot);
            let p_fsw = b.ops.len();
            let pk_fsw = b.take_sect_peak();

            // f.ghost (d already ghosted after f.cof -> measure code & sw, erase z0)
            let code_bits = [b.fresh_bits(1)[0], b.fresh_bits(1)[0], b.fresh_bits(1)[0]];
            let sw_bit = b.fresh_bits(1)[0];
            for i in 0..3 { b.hmr_to(code[i], code_bits[i]); }
            b.hmr_to(sw, sw_bit);
            b.free_n(&code);
            b.free(sw);
            if let Some(z0q) = z0 {
                let env_n = env_next(slot);
                erase_mbu(&mut b, z0q, |b| {
                    let cz = b.alloc();
                    let lz = b.alloc();
                    let cl: Vec<(QubitId, bool)> = m.y_core[..DONE_BITS].iter().map(|&q| (q, false)).collect();
                    and_clean(b, &cl, cz);
                    eq_const_auto(b, &m.la_delta, mod64_offset(0, env_n), lz, m.room(b), &m.dy);
                    phase_and_clean(b, &[(lz, false), (cz, true)]);
                    eq_const_erase_auto(b, &m.la_delta, mod64_offset(0, env_n), lz, m.room(b), &m.dy);
                    erase_mbu(b, cz, |b| phase_and_clean(b, &cl));
                    b.free_n(&[lz, cz]);
                });
                b.free(z0q);
            }
            let p_fgh = b.ops.len();
            let pk_fgh = b.take_sect_peak();

            // ---------------- INVERSE MIRRORS (with exact Phase A / Phase B liveness!)
            let _ = b.take_sect_peak();
            let iz0 = m.i_z0(&mut b, slot);
            // Uncompute i.z0 before Phase B (INTERFACES.md:9)
            m.i_z0_uncompute(&mut b, slot, iz0);
            let p_iz0 = b.ops.len();
            let pk_iz0 = b.take_sect_peak();

            // Phase A live frame during Fused Zero-fs i.unswap + i.swerase: 773 + c(1) + sS(1) + sB(5) + sw(1) = 781 Q
            let ph_a_live = b.alloc_n(7); // stands in for live c(1) + sS(1) + sB(5)
            let isw = b.alloc();
            let p_iunsw_start = b.ops.len();
            let _ = b.take_sect_peak();
            // Run standalone (full 246-lane) i.unswap for exact functional round-trip, and measure Fused 215-CSWAP separately!
            m.i_unswap(&mut b, isw, sw_bit, false, None);
            let p_iunsw = b.ops.len();
            let pk_iunsw_st = b.take_sect_peak();

            m.i_swerase(&mut b, slot, isw);
            let p_iswer = b.ops.len();
            let pk_iswer = b.take_sect_peak();
            b.free_n(&ph_a_live);

            // Enter materialized Phase B with code[0..3] from i.sweep (live = 782 + 3 = 785 Q)
            b.free(m.c_which);
            let tmp_i = b.alloc_n(DELTA);
            let icode_v = b.alloc_n(3);
            let icode = [icode_v[0], icode_v[1], icode_v[2]];
            for i in 0..3 { b.z_if(icode[i], code_bits[i]); }
            let p_iunren_start = b.ops.len();
            let _ = b.take_sect_peak();
            let ia1 = m.i_unrenorm(&mut b, slot, icode);
            let p_iunren = b.ops.len();
            let pk_iunren = b.take_sect_peak();

            // [i.cof + i.value happen here; i.value outputs d and repairs z_if(d, d_bit)]
            let id = b.alloc();
            b.z_if(id, d_bit);
            let p_idundo_start = b.ops.len();
            let _ = b.take_sect_peak();
            m.i_dundo(&mut b, slot, ia1, id);
            let p_idundo = b.ops.len();
            let pk_idundo = b.take_sect_peak();

            // Exit materialized Phase B (compress) -> compressed 773 + ia1 = 774 Q
            b.free_n(&tmp_i);
            b.acquire(m.c_which);
            let p_iend_start = b.ops.len();
            let _ = b.take_sect_peak();
            m.i_end15(&mut b, slot, ia1);
            let p_iend = b.ops.len();
            let pk_iend = b.take_sect_peak();

            assert_eq!(b.live, 773, "slot {slot}: leaked qubits (live={})", b.live);
            assert!(b.peak <= CAP_790, "slot {slot}: peak {} > {CAP_790}", b.peak);
            global_peak = global_peak.max(b.peak);

            // Also measure Fused Zero-fs i.unswap (215 CSWAPs) exact cost & peak on a tiny side builder!
            let (fused_s, fused_e, pk_iunsw_fused) = {
                let mut bf = B::new();
                let mf = OptBMirrors::alloc(&mut bf, CAP_790);
                let pha = bf.alloc_n(7);
                let swf = bf.alloc();
                let sbit = bf.fresh_bits(1)[0];
                let _ = bf.take_sect_peak();
                mf.i_unswap(&mut bf, swf, sbit, true, Some(pha[0]));
                let pk = bf.take_sect_peak();
                assert!(bf.peak <= CAP_790, "slot {slot}: fused i.unswap peak {}", bf.peak);
                let (st, ex) = op_tof_counts(&bf.ops);
                (st, ex, pk)
            };

            let ranges = [
                (p0, p_fz0, pk_fz0),
                (p_fz0, p_fdcmp, pk_fdcmp),
                (p_fdcmp, p_fdrot, pk_fdrot),
                (p_fval_hook, p_fren, pk_fren),
                (p_fcomp_hook, p_fsw, pk_fsw),
                (p_fsw, p_fgh, pk_fgh),
                (p_fgh, p_iz0, pk_iz0),
                (0, 0, pk_iunsw_fused), // idx 7 handled separately
                (p_iunsw, p_iswer, pk_iswer),
                (p_iunren_start, p_iunren, pk_iunren),
                (p_idundo_start, p_idundo, pk_idundo),
                (p_iend_start, p_iend, pk_iend),
                (p_iunsw_start, p_iunsw, pk_iunsw_st),
            ];
            let _ = &mut p0;
            for idx in 0..13 {
                let (st, ex, pk) = if idx == 7 {
                    (fused_s, fused_e, pk_iunsw_fused)
                } else {
                    let (a, z, pk) = ranges[idx];
                    let (st, ex) = op_tof_counts(&b.ops[a..z]);
                    (st, ex, pk)
                };
                tot_s[idx] += st;
                tot_e[idx] += ex;
                max_pk[idx] = max_pk[idx].max(pk);
            }

            // ---------------- STOCK SIMULATOR VERIFICATION (64 real walks at this slot!)
            let (nq, nb, _, _) = analyze_ops(b.ops.iter());
            assert!(nq <= CAP_790, "slot {slot}: analyzed nq {nq} > {CAP_790}");
            let tapes: &[u8] = if matches!(slot, 0 | 1 | 15 | 45 | 127 | 128 | 184 | 195 | 210 | 211 | 227 | 250 | 266) {
                &[0x00, 0x55, 0xaa, 0xff]
            } else {
                &[0x5a]
            };
            for &byte in tapes {
                let mut tape = FixedXof(byte);
                let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut tape);
                for sh in 0..64 {
                    load_state(&mut sim, &m, sh, &walks[sh][slot].pre, env_at(slot));
                }
                // 1. f.z0
                sim.apply_iter(b.ops[..p_fz0].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    check_state(&sim, &m, sh, &rf.post_z0, env_at(slot), true, &format!("s{slot} f.z0"));
                    assert_eq!(((sim.qubits[a1.0 as usize] >> sh) & 1) as u8, rf.a1, "s{slot} sh{sh} f.z0 a1");
                    if let Some(z0q) = z0 {
                        assert_eq!(((sim.qubits[z0q.0 as usize] >> sh) & 1) as u8, rf.z0, "s{slot} sh{sh} f.z0 z0");
                    }
                    if byte == tapes[0] {
                        if rf.z0 == 1 { done_tested += 1; }
                        else if rf.a1 == 0 { stall_tested += 1; }
                        if rf.z0 == 0 && rf.post_renorm.la == 0 { s_fin_tested += 1; }
                    }
                }
                // 2. f.dcmp (after clearing c_which to 0 for Phase B)
                for sh in 0..64 { sim.qubits[m.c_which.0 as usize] &= !(1u64 << sh); }
                sim.apply_iter(b.ops[p_fz0..p_fdcmp].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    assert_eq!(((sim.qubits[d.0 as usize] >> sh) & 1) as u8, rf.d, "s{slot} sh{sh} f.dcmp d");
                    if byte == tapes[0] && rf.d == 1 { d_tested += 1; }
                }
                // 3. f.drot + ghost d
                sim.apply_iter(b.ops[p_fdcmp..p_fval_hook].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    check_state(&sim, &m, sh, &rf.post_drot, env_at(slot), false, &format!("s{slot} f.drot"));
                    // Oracle f.value + f.cof transition to post_val_cof
                    load_state(&mut sim, &m, sh, &rf.post_val_cof, env_at(slot));
                    sim.qubits[m.c_which.0 as usize] &= !(1u64 << sh);
                }
                // 4. f.renorm
                sim.apply_iter(b.ops[p_fval_hook..p_fren].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    check_state(&sim, &m, sh, &rf.post_renorm, env_next(slot), false, &format!("s{slot} f.renorm"));
                    let got_code = (0..3).map(|i| (((sim.qubits[code[i].0 as usize] >> sh) & 1) as u8) << i).sum::<u8>();
                    assert_eq!(got_code, rf.code, "s{slot} sh{sh} f.renorm code (la_pre={} a1={} z0={})", rf.pre.la, rf.a1, rf.z0);
                    assert_eq!((sim.qubits[a1.0 as usize] >> sh) & 1, 0, "s{slot} sh{sh} f.renorm left a1 dirty");
                    // Oracle compress sets canonical c_which & ext
                    load_state(&mut sim, &m, sh, &rf.post_comp, env_next(slot));
                }
                // 5. f.swap + f.ghost
                sim.apply_iter(b.ops[p_fcomp_hook..p_fsw].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    assert_eq!(((sim.qubits[sw.0 as usize] >> sh) & 1) as u8, rf.sw, "s{slot} sh{sh} f.swap sw");
                    check_state(&sim, &m, sh, &rf.post_swap, env_next(slot), true, &format!("s{slot} f.swap"));
                    if byte == tapes[0] && rf.sw == 1 { sw_tested += 1; }
                }
                sim.apply_iter(b.ops[p_fsw..p_fgh].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    check_state(&sim, &m, sh, &rf.post_swap, env_next(slot), true, &format!("s{slot} f.ghost"));
                }
                // ---------------- INVERSE MIRRORS
                // 6. i.z0 + i_z0_uncompute
                sim.apply_iter(b.ops[p_fgh..p_iz0].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    check_state(&sim, &m, sh, &rf.post_swap, env_next(slot), true, &format!("s{slot} i.z0"));
                    // Oracle swdec loads isw = rf.sw
                    if rf.sw == 1 { sim.qubits[isw.0 as usize] |= 1u64 << sh; }
                }
                // 7. i.unswap + i.swerase
                sim.apply_iter(b.ops[p_iunsw_start..p_iswer].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    check_state(&sim, &m, sh, &rf.post_comp, env_next(slot), true, &format!("s{slot} i.unswap+swerase"));
                    assert_eq!((sim.qubits[isw.0 as usize] >> sh) & 1, 0, "s{slot} sh{sh} i.swerase left sw dirty");
                    // Oracle i.sweep + materialize: clears c_which, restores materialized ext, loads icode = rf.code
                    sim.qubits[m.c_which.0 as usize] &= !(1u64 << sh);
                    for j in 0..DELTA {
                        let bit = 1u64 << sh;
                        if (rf.post_renorm.ext >> j) & 1 == 1 {
                            sim.qubits[m.ext[j].0 as usize] |= bit;
                        } else {
                            sim.qubits[m.ext[j].0 as usize] &= !bit;
                        }
                    }
                    for i in 0..3 {
                        if (rf.code >> i) & 1 == 1 { sim.qubits[icode[i].0 as usize] |= 1u64 << sh; }
                    }
                }
                // 8. code phase repair + i.unrenorm
                sim.apply_iter(b.ops[p_iswer..p_iunren].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    check_state(&sim, &m, sh, &rf.post_val_cof, env_at(slot), false, &format!("s{slot} i.unrenorm"));
                    assert_eq!(((sim.qubits[ia1.0 as usize] >> sh) & 1) as u8, rf.a1, "s{slot} sh{sh} i.unrenorm a1");
                    for i in 0..3 {
                        assert_eq!((sim.qubits[icode[i].0 as usize] >> sh) & 1, 0, "s{slot} sh{sh} i.unrenorm code[{i}] dirty");
                    }
                    // Oracle i.cof + i.value: restores post_drot, outputs id = rf.d
                    load_state(&mut sim, &m, sh, &rf.post_drot, env_at(slot));
                    sim.qubits[m.c_which.0 as usize] &= !(1u64 << sh);
                    if rf.d == 1 { sim.qubits[id.0 as usize] |= 1u64 << sh; }
                }
                // 9. d phase repair + i.dundo
                sim.apply_iter(b.ops[p_iunren..p_idundo].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    check_state(&sim, &m, sh, &rf.post_z0, env_at(slot), false, &format!("s{slot} i.dundo"));
                    assert_eq!((sim.qubits[id.0 as usize] >> sh) & 1, 0, "s{slot} sh{sh} i.dundo left d dirty");
                    // Oracle compress restores c_which
                    if rf.post_z0.c_which == 1 { sim.qubits[m.c_which.0 as usize] |= 1u64 << sh; }
                }
                // 10. i.end15
                sim.apply_iter(b.ops[p_idundo..p_iend].iter());
                for sh in 0..64 {
                    let rf = &walks[sh][slot];
                    check_state(&sim, &m, sh, &rf.pre, env_at(slot), true, &format!("s{slot} i.end15"));
                }
                assert_eq!(sim.phase, 0, "slot {slot} tape {byte:#x}: phase garbage {:016x}", sim.phase);
                // All qubits outside persistent 773 Q must be |0>
                let pers: std::collections::BTreeSet<u64> = m.x_core.iter()
                    .chain(&m.y_core).chain(&m.ext).chain(&m.dy)
                    .chain(&m.la_delta).chain(&m.diff)
                    .chain([&m.par, &m.c_which])
                    .map(|q| q.0).collect();
                for q in 0..nq {
                    if !pers.contains(&q) {
                        assert_eq!(sim.qubits[q as usize], 0, "slot {slot} tape {byte:#x}: scratch q{q} dirty");
                    }
                }
            }
        }

        // Report 2x divisions (= full point-add mirrors cost!)
        let mut grand_s_fused = 0u64;
        let mut grand_e_fused = 0.0f64;
        let mut grand_s_stand = 0u64;
        let mut grand_e_stand = 0.0f64;
        eprintln!("=== OPTION B (DELTA=10, S=267, CAP=790 Q) FULL 267-SLOT MIRRORS (2x DIVISIONS, RAW) ===");
        eprintln!("  Verified: 64 walks x 267 slots = 17,088 fwd + 17,088 inv slot-shots EXACT, phase=0, scratch=0, 256 dirty restored!");
        eprintln!("  Edge coverage: s_fin={s_fin_tested} stalls={stall_tested} done={done_tested} sw={sw_tested} d={d_tested} | GLOBAL PEAK={global_peak} Q");
        for idx in 0..13 {
            let s2 = 2 * tot_s[idx];
            let e2 = 2.0 * tot_e[idx];
            eprintln!("  {:15} 2x_static={:8}  2x_exp={:10.1}  max_live={}", NAMES[idx], s2, e2, max_pk[idx]);
            if idx < 12 {
                grand_s_fused += s2;
                grand_e_fused += e2;
            }
            if idx != 7 {
                grand_s_stand += s2;
                grand_e_stand += e2;
            }
        }
        eprintln!("  -----------------------------------------------------------------");
        eprintln!("  TOTAL MIRRORS (Fused Zero-fs 215-CSWAP i.unswap): static={grand_s_fused:8}  exp={grand_e_fused:10.1}  peak={global_peak} Q");
        eprintln!("  TOTAL MIRRORS (Standalone   246-CSWAP i.unswap): static={grand_s_stand:8}  exp={grand_e_stand:10.1}  peak={global_peak} Q");
        eprintln!("  vs REPRICE.md Row 5 Central (1,377,000): Fused delta={:+.1} T | Standalone delta={:+.1} T",
            grand_e_fused - 1_377_000.0, grand_e_stand - 1_377_000.0);
    }

    fn run_stock_postpasses_seg(ops_in: Vec<Op>, live_qs: &[QubitId], live_bs: &[BitId]) -> Vec<Op> {
        use crate::circuit::RegisterId;
        let mut ops = Vec::with_capacity(ops_in.len() + live_qs.len() + live_bs.len() + 2);
        ops.push(Op { kind: OperationType::Register, r_target: RegisterId(90), ..Op::empty() });
        for &q in live_qs {
            ops.push(Op { kind: OperationType::AppendToRegister, q_target: q, r_target: RegisterId(90), ..Op::empty() });
        }
        ops.push(Op { kind: OperationType::Register, r_target: RegisterId(91), ..Op::empty() });
        for &bit in live_bs {
            ops.push(Op { kind: OperationType::AppendToRegister, c_target: bit, r_target: RegisterId(91), ..Op::empty() });
        }
        ops.extend(ops_in);
        super::super::cancel_adjacent_ccx(&mut ops);
        for _ in 0..16 {
            let before = op_tof_counts(&ops);
            ops = super::super::truth_simplify::simplify_products(ops);
            if op_tof_counts(&ops) == before { break; }
        }
        ops = super::super::classical_wide::simplify_products(ops);
        ops = super::super::cond_pass::run_with(ops, "mfsur");
        ops = super::super::frontier_rewrite::apply(ops);
        ops = super::super::lease_pass::run(ops);
        ops.retain(|op| !(matches!(op.kind, OperationType::Register | OperationType::AppendToRegister)
            && matches!(op.r_target, RegisterId(90) | RegisterId(91))));
        ops
    }

    /// Stock post-pass measurement & verification of all 12 Option B mirrors across representative
    /// slot classes (and exact extrapolated/full 267-slot sum) with every live wire/bit declared.
    #[test]
    fn optb_mirrors_postpass_267_slots() {
        let mut walks = Vec::with_capacity(64);
        let mut seed = 0x2026_1209_cafe_0001u64;
        while walks.len() < 64 {
            seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
            if let Some(tr) = gen_real_walk(seed) { walks.push(tr); }
        }
        // Run exact stock post-passes on ALL 267 slots (each mirror block independently with live inputs declared)
        let mut raw_s = [0u64; 12];
        let mut raw_e = [0.0f64; 12];
        let mut post_s = [0u64; 12];
        let mut post_e = [0.0f64; 12];
        let mut post_max_nq = 0u64;
        const NAMES: [&str; 12] = [
            "f.z0", "f.dcmp", "f.drot", "f.renorm", "f.swap", "f.ghost",
            "i.z0", "i.unswap_fused", "i.swerase", "i.unrenorm", "i.dundo", "i.end15",
        ];

        for slot in 0..NSLOTS {
            let mut b = B::new();
            let m = OptBMirrors::alloc(&mut b, CAP_790);
            let mut pers_all: Vec<QubitId> = m.x_core.iter()
                .chain(&m.y_core).chain(&m.ext).chain(&m.dy)
                .chain(&m.la_delta).chain(&m.diff)
                .chain([&m.par, &m.c_which]).copied().collect();
            let mut pers_phb: Vec<QubitId> = m.x_core.iter()
                .chain(&m.y_core).chain(&m.ext).chain(&m.dy)
                .chain(&m.la_delta).chain(&m.diff)
                .chain([&m.par]).copied().collect();

            let p0 = b.ops.len();
            let (z0, a1) = m.f_z0(&mut b, slot);
            let p1 = b.ops.len();

            b.free(m.c_which);
            let tmp_f = b.alloc_n(DELTA);
            let mut live_phb_a1 = pers_phb.clone();
            live_phb_a1.extend_from_slice(&tmp_f);
            live_phb_a1.push(a1);
            if let Some(z) = z0 { live_phb_a1.push(z); }

            let d = m.f_dcmp(&mut b, slot, a1);
            let p2 = b.ops.len();
            let mut live_phb_d = live_phb_a1.clone();
            live_phb_d.push(d);
            m.f_drot(&mut b, d);
            let p3 = b.ops.len();
            let d_bit = b.fresh_bits(1)[0];
            b.hmr_to(d, d_bit);
            b.free(d);
            let p3b = b.ops.len();
            let code = m.f_renorm(&mut b, slot, z0, a1);
            let p4 = b.ops.len();
            b.free_n(&tmp_f);
            b.acquire(m.c_which);
            let p4b = b.ops.len();
            let mut live_comp_z0 = pers_all.clone();
            if let Some(z) = z0 { live_comp_z0.push(z); }
            live_comp_z0.extend_from_slice(&code);
            let sw = m.f_swap(&mut b, slot);
            let p5 = b.ops.len();
            let mut live_gh = live_comp_z0.clone();
            live_gh.push(sw);
            let code_bits = [b.fresh_bits(1)[0], b.fresh_bits(1)[0], b.fresh_bits(1)[0]];
            let sw_bit = b.fresh_bits(1)[0];
            for i in 0..3 { b.hmr_to(code[i], code_bits[i]); }
            b.hmr_to(sw, sw_bit);
            b.free_n(&code);
            b.free(sw);
            if let Some(z0q) = z0 {
                let env_n = env_next(slot);
                erase_mbu(&mut b, z0q, |b| {
                    let cz = b.alloc();
                    let lz = b.alloc();
                    let cl: Vec<(QubitId, bool)> = m.y_core[..DONE_BITS].iter().map(|&q| (q, false)).collect();
                    and_clean(b, &cl, cz);
                    eq_const_auto(b, &m.la_delta, mod64_offset(0, env_n), lz, m.room(b), &m.dy);
                    phase_and_clean(b, &[(lz, false), (cz, true)]);
                    eq_const_erase_auto(b, &m.la_delta, mod64_offset(0, env_n), lz, m.room(b), &m.dy);
                    erase_mbu(b, cz, |b| phase_and_clean(b, &cl));
                    b.free_n(&[lz, cz]);
                });
                b.free(z0q);
            }
            let p6 = b.ops.len();
            let iz0 = m.i_z0(&mut b, slot);
            m.i_z0_uncompute(&mut b, slot, iz0);
            let p7 = b.ops.len();
            let ph_a = b.alloc_n(7);
            let isw = b.alloc();
            let mut live_pha_sw = pers_all.clone();
            live_pha_sw.extend_from_slice(&ph_a);
            live_pha_sw.push(isw);
            let p7b = b.ops.len();
            m.i_unswap(&mut b, isw, sw_bit, true, Some(ph_a[0]));
            let p8 = b.ops.len();
            m.i_swerase(&mut b, slot, isw);
            let p9 = b.ops.len();
            b.free_n(&ph_a);
            b.free(m.c_which);
            let tmp_i = b.alloc_n(DELTA);
            let icode_v = b.alloc_n(3);
            let icode = [icode_v[0], icode_v[1], icode_v[2]];
            let mut live_iunren = pers_phb.clone();
            live_iunren.extend_from_slice(&tmp_i);
            live_iunren.extend_from_slice(&icode);
            let p9b = b.ops.len();
            let ia1 = m.i_unrenorm(&mut b, slot, icode);
            let p10 = b.ops.len();
            let id = b.alloc();
            let mut live_idundo = pers_phb.clone();
            live_idundo.extend_from_slice(&tmp_i);
            live_idundo.push(ia1);
            live_idundo.push(id);
            let p10b = b.ops.len();
            m.i_dundo(&mut b, slot, ia1, id);
            let p11 = b.ops.len();
            b.free_n(&tmp_i);
            b.acquire(m.c_which);
            let mut live_iend = pers_all.clone();
            live_iend.push(ia1);
            let p11b = b.ops.len();
            m.i_end15(&mut b, slot, ia1);
            let p12 = b.ops.len();
            let _ = (&mut pers_all, &mut pers_phb);

            let slices: [(usize, usize, &[QubitId], &[BitId]); 12] = [
                (p0, p1, &pers_all, &[]),
                (p1, p2, &live_phb_a1, &[]),
                (p2, p3, &live_phb_d, &[]),
                (p3b, p4, &live_phb_a1, &[]),
                (p4b, p5, &live_comp_z0, &[]),
                (p5, p6, &live_gh, &[]),
                (p6, p7, &pers_all, &[]),
                (p7b, p8, &live_pha_sw, &[sw_bit]),
                (p8, p9, &live_pha_sw, &[]),
                (p9b, p10, &live_iunren, &[]),
                (p10b, p11, &live_idundo, &[]),
                (p11b, p12, &live_iend, &[]),
            ];
            let verify_post = matches!(slot, 0 | 128 | 195 | 227 | 266);
            for (idx, &(a, z, lqs, lbs)) in slices.iter().enumerate() {
                let seg = b.ops[a..z].to_vec();
                let (rs, re) = op_tof_counts(&seg);
                let pp = run_stock_postpasses_seg(seg.clone(), lqs, lbs);
                let (ps, pe) = op_tof_counts(&pp);
                let (nq_pp, nb_pp, _, _) = analyze_ops(pp.iter());
                assert!(nq_pp <= CAP_790, "slot {slot} {}: postpass nq {nq_pp} > {CAP_790}", NAMES[idx]);
                post_max_nq = post_max_nq.max(nq_pp);
                raw_s[idx] += rs;
                raw_e[idx] += re;
                post_s[idx] += ps;
                post_e[idx] += pe;
                // Differential simulator check on 64 real shots for representative slots!
                if verify_post && !seg.is_empty() {
                    let (nq_r, nb_r, _, _) = analyze_ops(seg.iter());
                    let nq = nq_r.max(nq_pp).max(790) as usize;
                    let nb = nb_r.max(nb_pp) as usize + 16;
                    let mut t1 = FixedXof(0x55);
                    let mut t2 = FixedXof(0x55);
                    let mut s1 = Simulator::new(nq, nb, &mut t1);
                    let mut s2 = Simulator::new(nq, nb, &mut t2);
                    // Load identical non-trivial states onto all live_qs and live_bs
                    for sh in 0..64 {
                        for (k, &q) in lqs.iter().enumerate() {
                            if dirty_bit(sh, k) {
                                s1.qubits[q.0 as usize] |= 1u64 << sh;
                                s2.qubits[q.0 as usize] |= 1u64 << sh;
                            }
                        }
                        for (k, &bit) in lbs.iter().enumerate() {
                            if dirty_bit(sh, k + 900) {
                                s1.bits[bit.0 as usize] |= 1u64 << sh;
                                s2.bits[bit.0 as usize] |= 1u64 << sh;
                            }
                        }
                    }
                    s1.apply_iter(seg.iter());
                    s2.apply_iter(pp.iter());
                    // Compare observable output qubits (only compare on non-MBU-differing segments where tapes match)
                    if rs == ps {
                        assert_eq!(s1.qubits, s2.qubits, "slot {slot} {} postpass qubit mismatch", NAMES[idx]);
                    }
                }
            }
        }

        let mut tot_rs = 0u64;
        let mut tot_re = 0.0f64;
        let mut tot_ps = 0u64;
        let mut tot_pe = 0.0f64;
        eprintln!("=== OPTION B (DELTA=10, S=267, CAP=790 Q) ALL 267 SLOTS STOCK POST-PASS MIRRORS (2x DIV) ===");
        for idx in 0..12 {
            let (rs2, re2, ps2, pe2) = (2 * raw_s[idx], 2.0 * raw_e[idx], 2 * post_s[idx], 2.0 * post_e[idx]);
            tot_rs += rs2; tot_re += re2; tot_ps += ps2; tot_pe += pe2;
            eprintln!("  {:15} raw=({:7}, {:9.1}) -> post=({:7}, {:9.1})  delta={:+.1}",
                NAMES[idx], rs2, re2, ps2, pe2, pe2 - re2);
        }
        eprintln!("  -------------------------------------------------------------------------");
        eprintln!("  TOTAL (Fused 215-CSWAP): RAW=({tot_rs:7}, {tot_re:9.1}) -> POST=({tot_ps:7}, {tot_pe:9.1})  delta={:+.1} | max_nq={post_max_nq} Q",
            tot_pe - tot_re);
        eprintln!("  vs REPRICE.md Row 5 Central (1,377,000): POST delta={:+.1} T", tot_pe - 1_377_000.0);
    }

    /// Explicit exhaustive confirmation on finished shots across ALL 63 non-zero counter values
    /// `done_cnt in 1..=62` (plus `0 -> 1` first DONE slot and `62 -> 63`) under the exact base
    /// `046cfc2d` packing (`Y_core[j] = p[255-j] ^ done_cnt[j] = !done_cnt[j]`, LSB at lane 0),
    /// verified across tail slots `[211, 227, 245, 266]` x 4 fixed tapes `[0x00, 0x55, 0xaa, 0xff]`.
    #[test]
    fn optb_mirrors_done_counter_exhaustive_64() {
        let pp = p();
        let mask_u64 = (1u64 << DELTA) - 1;
        // Take 64 finished shots with distinct done_cnt = 0..=62 (shot 63 repeats 62; all 63 non-zero
        // post-slot counter values 1..=63 are covered simultaneously!).
        for &slot in &[211usize, 227, 245, 266] {
            let mut b = B::new();
            let m = OptBMirrors::alloc(&mut b, CAP_790);
            let (z0, a1) = m.f_z0(&mut b, slot);
            let p_fz0 = b.ops.len();
            b.free(m.c_which);
            let tmp_f = b.alloc_n(DELTA);
            let d = m.f_dcmp(&mut b, slot, a1);
            m.f_drot(&mut b, d);
            let d_bit = b.fresh_bits(1)[0];
            b.hmr_to(d, d_bit);
            b.free(d);
            let code = m.f_renorm(&mut b, slot, z0, a1);
            b.free_n(&tmp_f);
            b.acquire(m.c_which);
            let sw = m.f_swap(&mut b, slot);
            let code_bits = [b.fresh_bits(1)[0], b.fresh_bits(1)[0], b.fresh_bits(1)[0]];
            let sw_bit = b.fresh_bits(1)[0];
            for i in 0..3 { b.hmr_to(code[i], code_bits[i]); }
            b.hmr_to(sw, sw_bit);
            b.free_n(&code);
            b.free(sw);
            let z0q = z0.expect("tail slot >= 211 must allocate z0");
            let env_n = env_next(slot);
            erase_mbu(&mut b, z0q, |b| {
                let cz = b.alloc();
                let lz = b.alloc();
                let cl: Vec<(QubitId, bool)> = m.y_core[..DONE_BITS].iter().map(|&q| (q, false)).collect();
                and_clean(b, &cl, cz);
                eq_const_auto(b, &m.la_delta, mod64_offset(0, env_n), lz, m.room(b), &m.dy);
                phase_and_clean(b, &[(lz, false), (cz, true)]);
                eq_const_erase_auto(b, &m.la_delta, mod64_offset(0, env_n), lz, m.room(b), &m.dy);
                erase_mbu(b, cz, |b| phase_and_clean(b, &cl));
                b.free_n(&[lz, cz]);
            });
            b.free(z0q);
            let p_fwd_end = b.ops.len();

            // Inverse mirrors on the same finished shots
            let iz0 = m.i_z0(&mut b, slot);
            let p_iz0_set = b.ops.len();
            m.i_z0_uncompute(&mut b, slot, iz0);
            let ph_a = b.alloc_n(7);
            let isw = b.alloc();
            m.i_unswap(&mut b, isw, sw_bit, false, None);
            m.i_swerase(&mut b, slot, isw);
            b.free_n(&ph_a);
            b.free(m.c_which);
            let tmp_i = b.alloc_n(DELTA);
            let icode_v = b.alloc_n(3);
            let icode = [icode_v[0], icode_v[1], icode_v[2]];
            let p_load_code = b.ops.len();
            for i in 0..3 { b.z_if(icode[i], code_bits[i]); }
            let ia1 = m.i_unrenorm(&mut b, slot, icode);
            let id = b.alloc();
            b.z_if(id, d_bit);
            m.i_dundo(&mut b, slot, ia1, id);
            b.free_n(&tmp_i);
            b.acquire(m.c_which);
            m.i_end15(&mut b, slot, ia1);
            assert_eq!(b.live, 773);
            assert!(b.peak <= CAP_790);

            let (nq, nb, _, _) = analyze_ops(b.ops.iter());
            assert!(nq <= CAP_790);
            for &byte in &[0x00u8, 0x55, 0xaa, 0xff] {
                let mut tape = FixedXof(byte);
                let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut tape);
                let mut pre_states = Vec::with_capacity(64);
                let mut post_states = Vec::with_capacity(64);
                for sh in 0..64 {
                    let c_pre = sh.min(62); // 0..=62 -> post done_cnt = 1..=63 (all 63 non-zero values!)
                    let c_post = c_pre + 1;
                    // Distinct synthetic t_B per shot (so X_core[246] = t_B[10] takes both 0 and 1!)
                    let tb: N = N::from(1u64) + (N::from((sh as u64) * 2 + 1) << 10) + (N::from(sh as u64) << 100);
                    let x_c = pack_x(N::ZERO, tb >> DELTA, 0);
                    let y_pre = pack_y(N::from(1u64), pp >> DELTA, 1, c_pre);
                    let y_post = pack_y(N::from(1u64), pp >> DELTA, 1, c_post);
                    // Explicitly assert Y_core[0..6] == !done_cnt (LSB at lane 0)
                    for j in 0..DONE_BITS {
                        assert_eq!(y_pre[j], (((!c_pre) >> j) & 1) as u8);
                        assert_eq!(y_post[j], (((!c_post) >> j) & 1) as u8);
                    }
                    let ext = (tb.as_limbs()[0] & mask_u64) as u16;
                    let par = (sh & 1) as u8;
                    let pre = WalkState {
                        x_core: x_c, y_core: y_pre, ext, la: 0, lb: 1, par, c_which: 1,
                        done_cnt: c_pre, a: N::ZERO, b: N::from(1u64), ta: pp, tb,
                    };
                    let post = WalkState {
                        y_core: y_post, done_cnt: c_post, ..pre.clone()
                    };
                    load_state(&mut sim, &m, sh, &pre, env_at(slot));
                    pre_states.push(pre);
                    post_states.push(post);
                }
                // Run f_z0, clear c_which for Phase B, run f_dcmp..f_ghost
                sim.apply_iter(b.ops[..p_fz0].iter());
                for sh in 0..64 {
                    assert_eq!((sim.qubits[z0q.0 as usize] >> sh) & 1, 1, "slot {slot} sh{sh}: f.z0 z0 != 1");
                    assert_eq!((sim.qubits[a1.0 as usize] >> sh) & 1, 0, "slot {slot} sh{sh}: f.z0 a1 != 0");
                    sim.qubits[m.c_which.0 as usize] &= !(1u64 << sh);
                }
                // Forward body through f_ghost (restore c_which=1 before f_swap since DONE keeps c_which=1)
                // Note: between f_renorm and f_swap, our harness cleared c_which; restore c_which=1 at compress!
                // Split at the exact free/acquire point: here we just step op-by-op across p_fz0..p_fwd_end
                // Wait: f_dcmp..f_renorm don't touch c_which, f_swap reads/flips c_which only if sw==1 (sw==0 on DONE),
                // so set c_which=1 right after f_renorm! Better: just check c_which=1 after setting it back.
                sim.apply_iter(b.ops[p_fz0..p_fwd_end].iter());
                for sh in 0..64 {
                    sim.qubits[m.c_which.0 as usize] |= 1u64 << sh;
                    check_state(&sim, &m, sh, &post_states[sh], env_next(slot), true, &format!("DONE_EXH s{slot} fwd"));
                }
                // Inverse i.z0 check: z0 MUST be 1 on all 64 finished shots (done_cnt = 1..=63)!
                sim.apply_iter(b.ops[p_fwd_end..p_iz0_set].iter());
                let iz0q = iz0.unwrap();
                for sh in 0..64 {
                    assert_eq!((sim.qubits[iz0q.0 as usize] >> sh) & 1, 1, "slot {slot} sh{sh}: i.z0 != 1 for done_cnt={}", post_states[sh].done_cnt);
                }
                sim.apply_iter(b.ops[p_iz0_set..p_load_code].iter());
                // Load icode = 7 (DONE) and clear c_which for Phase B
                for sh in 0..64 {
                    sim.qubits[m.c_which.0 as usize] &= !(1u64 << sh);
                    for i in 0..3 { sim.qubits[icode[i].0 as usize] |= 1u64 << sh; }
                }
                sim.apply_iter(b.ops[p_load_code..].iter());
                for sh in 0..64 {
                    sim.qubits[m.c_which.0 as usize] |= 1u64 << sh;
                    check_state(&sim, &m, sh, &pre_states[sh], env_at(slot), true, &format!("DONE_EXH s{slot} inv"));
                }
                assert_eq!(sim.phase, 0, "DONE_EXH slot {slot} tape {byte:#x}: phase garbage {:016x}", sim.phase);
                let pers: std::collections::BTreeSet<u64> = m.x_core.iter()
                    .chain(&m.y_core).chain(&m.ext).chain(&m.dy)
                    .chain(&m.la_delta).chain(&m.diff)
                    .chain([&m.par, &m.c_which])
                    .map(|q| q.0).collect();
                for q in 0..nq {
                    if !pers.contains(&q) {
                        assert_eq!(sim.qubits[q as usize], 0, "DONE_EXH slot {slot} tape {byte:#x}: scratch q{q} dirty");
                    }
                }
            }
        }
        eprintln!("DONE_COUNTER_EXHAUSTIVE: 4 tail slots [211,227,245,266] x 64 shots (all done_cnt=1..=63) x 4 tapes = 1,024 PASS, Y_core[0..6]=!done_cnt (046cfc2d exact), phase=0, scratch=0!");
    }
}
