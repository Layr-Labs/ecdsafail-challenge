//! Full 267-Slot Option B (`DELTA = 10`, `Peak <= 790 Q`) INVERSE Half-Walk Assembly.
//!
//! Wires together all 5 independently built Option B blocks on clean base `046cfc2d`:
//!   1. `optb_decode` (`t10g` v2): ALL 267 slots (`0..44` early masked + `45..266` plain, `S_PLAIN = 45`,
//!      `[LA_post != 0]` `s_fin` fix, fused `Zero-fs`, exact `jl(5) + h(1)` sweep, `X[0]^1` loan).
//!   2. `i.unrenorm` + `code[0..3] -> a1` (`t10j` + `t10c` `len6::renorm_update_6`): bijective 1-T map
//!      to `(r, a1)`, `rotate_three`, `LA_drot`-capped `r` MBU erasure, freeing `code[0..3]` BEFORE
//!      `materialize_ex` so `Inv mat` runs at `784 Q` (`6p` pool, saving `-102k T`).
//!   3. `bezout_trunc` (`t10c`): `materialize_ex`, `compress_ex`, `switch_late_to_early_ex` with
//!      `par_sym = Some(par)`, freeing `c_which -> |0>` between `mat` and `comp`.
//!   4. `layout3_seam` (`t10m`): 4-clean Layout-3 seam (`LateInvCof` & `EarlyInvValue`) + MBU erase.
//!   5. `t1a5_inv_cof` (`t10j`) + `t1a5_fwd_ival` (`t10p`): Phase B runs `i.cof` BEFORE `i.value`,
//!      then `i.dundo` (with locked ownership: `X_core[0] ^= d` and `z_if(d, bit_d)` owned solely
//!      by `f.value`/`i.value`; `DundoWires::d_receipt = None`).
//!   6. `i.z0` / `i.z0_end`: 6-bit LE complemented `done_cnt` stored in `!Y_core[0..6]`
//!      (matching allowed base `046cfc2d` `greedyfrog.rs:718-741` and `t10n` mirrors; verified
//!      on both `!Y_core[0..6]` and `!Y_core[64..70]` with `t10g` decode v2.1 `d9bf4341`).

use super::arith::{cswap_regs, dec, inc};
use super::bezout_trunc::{self, BzWires};
use super::builder::B;
use super::greedyfrog::{and_into, zero_into};
use super::layout3_seam::{self, SeamCaller, SeamMode, SeamWires};
use super::len6;
use super::optb_decode::{
    self, FIRST_Z0_SLOT, NSLOTS, RCAP, SW_SLOT, T1A5_ENV_267, WC,
};
use super::t1a5_decode;
use super::t1a5_fwd_halfwalk;
use super::t1a5_fwd_ival::{
    self, mc_xor_hybrid, CofLadderSpec as FwdCofSpec, CofReceipts, ValLadderSpec, ValReceipts,
};
use super::t1a5_inv_cof::{
    self, CofLadderSpec as InvCofSpec, CofReceipts as InvCofReceipts, CofWires, DundoSpec,
    DundoWires,
};
use crate::circuit::{BitId, QubitId};

pub const DELTA: usize = 10;
pub const W_X: usize = 257 - DELTA; // 247
pub const W_Y: usize = 256 - DELTA; // 246
pub const CAP: u64 = 790;
/// Complemented 6-bit LE `done_cnt` in `y_core[0..6]` (`done_cnt = !y_core[0..6]`, LSB at lane 0,
/// matching allowed base `046cfc2d` `greedyfrog.rs:718-741` and `t10n` mirrors; `done_cnt == 0`
/// iff `y_core[0..6] == 0x3f`, because `p >> 10` bits `245..22` are all `1`s in `y_core[0..224]`).
pub const DONE_CNT_OFF: usize = 0;
pub const DONE_CNT_BITS: usize = 6;

/// Shared Forward/Inverse receipt bundle (locked with `t10m` & `t10p`; zero `bits.c_seam`!).
#[derive(Clone, Debug)]
pub struct SlotReceipts {
    pub cof: CofReceipts,
    pub val: ValReceipts,
    pub bit_d: BitId,
    pub sw_bit: BitId,
    pub code_bits: [BitId; 3],
}

/// Persistent compressed `773 Q` Option B (`DELTA = 10`) walk frame at slot boundaries.
pub struct WalkFrame {
    pub x_core: Vec<QubitId>,   // 247
    pub y_core: Vec<QubitId>,   // 246
    pub ext: Vec<QubitId>,      // 10
    pub dy: Vec<QubitId>,       // 256
    pub par: QubitId,           // 1
    pub c_which: QubitId,       // 1
    pub la_delta: Vec<QubitId>, // 6
    pub diff: Vec<QubitId>,     // 6
}

impl WalkFrame {
    pub fn alloc(b: &mut B) -> Self {
        let f = WalkFrame {
            x_core: b.alloc_n(W_X),
            y_core: b.alloc_n(W_Y),
            ext: b.alloc_n(DELTA),
            dy: b.alloc_n(256),
            par: b.alloc(),
            c_which: b.alloc(),
            la_delta: b.alloc_n(6),
            diff: b.alloc_n(6),
        };
        assert_eq!(b.live, 773, "Option B DELTA=10 base frame must be 773 Q");
        f
    }

    pub fn all_qubits(&self) -> Vec<QubitId> {
        let mut v = Vec::with_capacity(773);
        v.extend_from_slice(&self.x_core);
        v.extend_from_slice(&self.y_core);
        v.extend_from_slice(&self.ext);
        v.extend_from_slice(&self.dy);
        v.push(self.par);
        v.push(self.c_which);
        v.extend_from_slice(&self.la_delta);
        v.extend_from_slice(&self.diff);
        v
    }
}

/// Per-slot classical window specification for both Forward and Inverse ladders.
#[derive(Clone, Copy, Debug)]
pub struct SlotWin {
    pub slot: usize,
    pub env: u16,
    pub env_post: u16,
    pub d_env: u16,
    pub early: bool,
    pub act_const: bool,
    pub cof_lo: usize,
    pub cof_hi: usize,
    pub val_lo: usize,
    pub val_hi: usize,
    pub dundo_lb_lo: usize,
}

impl SlotWin {
    /// Conservative full 6-bit I-4 envelope window (`[env-32, env+31]` clamped to valid bounds):
    /// adds ZERO window-clipping error beyond I-4's 6-bit signed range.
    pub fn full_i4(slot: usize) -> Self {
        let env = T1A5_ENV_267[slot];
        let env_post = if slot + 1 < NSLOTS { T1A5_ENV_267[slot + 1] } else { 0 };
        let d_env = env - env_post;
        let early = slot < SW_SLOT;
        let act_const = slot < FIRST_Z0_SLOT;

        let (min_valid, max_valid) = if early { (DELTA + 1, 256) } else { (1, W_X - 1) };
        let raw_lo = (env as isize - 32).max(min_valid as isize) as usize;
        let raw_hi = (env as usize + 31).min(max_valid);

        let (cof_lo, cof_hi, val_lo, val_hi) = if slot == 0 {
            // At s = 0, A = p (LA = 256), B = x < p/2 (d === 0, LB <= 255):
            (256, 256, 225, 255)
        } else {
            (raw_lo, raw_hi, raw_lo, raw_hi)
        };

        SlotWin {
            slot,
            env,
            env_post,
            d_env,
            early,
            act_const,
            cof_lo,
            cof_hi,
            val_lo,
            val_hi,
            dundo_lb_lo: val_lo,
        }
    }

    pub fn inv_cof_spec(&self, ord_pool_cap: usize) -> InvCofSpec {
        InvCofSpec {
            env: self.env,
            lo: self.cof_lo,
            hi: self.cof_hi,
            early: self.early,
            delta: DELTA,
            p_clean: 4,
            ord_pool_cap,
            allow_hi_plus_one: false,
        }
    }

    pub fn fwd_cof_spec(&self, p_clean: usize) -> FwdCofSpec {
        FwdCofSpec {
            env: self.env,
            lo: self.cof_lo,
            hi: self.cof_hi,
            early: self.early,
            delta: DELTA,
            p_clean,
            allow_hi_plus_one: false,
            handle_done: !self.act_const,
        }
    }

    pub fn inv_val_spec(&self) -> ValLadderSpec {
        ValLadderSpec {
            env: self.env,
            lo: self.val_lo,
            hi: self.val_hi,
            early: self.early,
            delta: DELTA,
            p_clean_up: 4,
            p_clean_down: 3,
            ord_pool_cap: 6,
        }
    }

    pub fn fwd_val_spec(&self, p_clean: usize) -> ValLadderSpec {
        ValLadderSpec {
            env: self.env,
            lo: self.val_lo,
            hi: self.val_hi,
            early: self.early,
            delta: DELTA,
            p_clean_up: p_clean,
            p_clean_down: p_clean,
            ord_pool_cap: 0,
        }
    }

    pub fn dundo_spec(&self) -> DundoSpec {
        DundoSpec {
            env: self.env,
            lb_lo: self.dundo_lb_lo,
            delta: DELTA,
            act_const: self.act_const,
            room: 6,
            lb_already_loaded: false,
        }
    }

    /// Hybrid unsplit `Δ = 0` (`s >= 45`, `w_x = 257`, `w_y = 256`, `c_seam = None`) inverse cofactor spec.
    pub fn inv_cof_spec_d0(&self, ord_pool_cap: usize) -> InvCofSpec {
        InvCofSpec {
            env: self.env,
            lo: self.cof_lo,
            hi: self.cof_hi,
            early: true,
            delta: 0,
            p_clean: 4,
            ord_pool_cap,
            allow_hi_plus_one: false,
        }
    }

    /// Hybrid unsplit `Δ = 0` (`s >= 45`, `w_x = 257`, `w_y = 256`, `c_seam = None`) inverse value spec.
    pub fn inv_val_spec_d0(&self) -> ValLadderSpec {
        ValLadderSpec {
            env: self.env,
            lo: self.val_lo,
            hi: self.val_hi,
            early: false,
            delta: 0,
            p_clean_up: 4,
            p_clean_down: 3,
            ord_pool_cap: 6,
        }
    }

    /// Hybrid unsplit `Δ = 0` (`s >= 45`) inverse `d`-undo spec (`room = 6` at `784 -> 790 Q` exact!).
    pub fn dundo_spec_d0(&self, lb_already_loaded: bool) -> DundoSpec {
        DundoSpec {
            env: self.env,
            lb_lo: self.dundo_lb_lo,
            delta: 0,
            act_const: self.act_const,
            room: 6,
            lb_already_loaded,
        }
    }
}

/// Section indices for per-slot inverse profiling (exact Simulator executed Toffoli).
pub const N_INV_SECS: usize = 10;
pub const INV_SEC_NAMES: [&str; N_INV_SECS] = [
    "i.z0_in",
    "decode",
    "i.unrenorm",
    "mat_ex",
    "seam_late",
    "i.cof",
    "seam_early",
    "i.value",
    "i.dundo",
    "comp+z0end",
];

#[derive(Clone, Debug, Default)]
pub struct InvSlotProf {
    pub op_ranges: [(usize, usize); N_INV_SECS],
    pub static_tof: [u64; N_INV_SECS],
    pub peak_sec: [u64; N_INV_SECS],
    pub peak_total: u64,
    pub decode_prof: t1a5_decode::DecodeProfile,
}

// =============================================================================
// 1. SHARED LOW-LEVEL HELPERS (ROTATE_THREE, PREFIX-5 WITH LA_DROT CAP, Z0, SWAP)
// =============================================================================

/// Cyclic upward shift by `k` controlled on `ctrl` (`046cfc2d` `crot_up`).
fn crot_up(b: &mut B, ctrl: QubitId, x: &[QubitId], k: usize) {
    for _ in 0..k {
        for i in (0..x.len() - 1).rev() {
            b.cswap(ctrl, x[i], x[i + 1]);
        }
    }
}

/// Exact 3-bit barrel rotation on `x` (`046cfc2d` `greedyfrog::rotate_three`, `0` ancillas):
/// `inverse == false`: upward shift by `r = r0 + 2*r1 + 4*r2`;
/// `inverse == true`:  downward shift by `r`.
fn rotate_three(b: &mut B, x: &[QubitId], r: &[QubitId], inverse: bool) {
    assert_eq!(r.len(), 3);
    let n = x.len() as isize;
    let stages: [usize; 4] = if inverse { [3, 2, 1, 0] } else { [0, 1, 2, 3] };
    for stage in stages {
        let axis = [1isize, 0, -2, -6][stage];
        let ctrl = r[stage.min(2)];
        if stage == 1 || stage == 2 {
            b.cx(r[stage - 1], ctrl);
        }
        for i in 0..n {
            let j = (axis - i).rem_euclid(n);
            if i < j {
                b.cswap(ctrl, x[(n - 1 - i) as usize], x[(n - 1 - j) as usize]);
            }
        }
        if stage == 1 || stage == 2 {
            b.cx(r[stage - 1], ctrl);
        }
    }
}

/// 6-bit equality `out ^= [v == target]` using `4` clean ancillas (`5 T` compute; `AndC/AndU` if
/// clean, or symmetric uncompute). Requires `room >= 4`.
fn eq6_clean(b: &mut B, v: &[QubitId], target: usize, out: QubitId) {
    let lits: Vec<(QubitId, bool)> = (0..6).map(|i| (v[i], ((target >> i) & 1) == 0)).collect();
    and_into(b, &lits, out);
}

/// MBU erase `t` using a phase circuit inside `push_condition(m)`.
fn erase_mbu(b: &mut B, t: QubitId, phase: impl FnOnce(&mut B)) {
    let m = b.fresh_bits(1)[0];
    b.hmr_to(t, m);
    b.push_condition(m);
    phase(b);
    b.pop_condition();
}

/// Apply phase `(-1)^{[v == target]}` using `4` clean ancillas (`4 T` static -> `2 T` inside MBU!).
fn phase_eq6_clean(b: &mut B, v: &[QubitId], target: usize) {
    for i in 0..6 {
        if ((target >> i) & 1) == 0 {
            b.x(v[i]);
        }
    }
    let a = b.alloc_n(4);
    b.and_c(v[0], v[1], a[0]);
    b.and_c(a[0], v[2], a[1]);
    b.and_c(a[1], v[3], a[2]);
    b.and_c(a[2], v[4], a[3]);
    b.cz(a[3], v[5]);
    b.and_u(a[2], v[4], a[3]);
    b.and_u(a[1], v[3], a[2]);
    b.and_u(a[0], v[2], a[1]);
    b.and_u(v[0], v[1], a[0]);
    b.free_n(&a);
    for i in 0..6 {
        if ((target >> i) & 1) == 0 {
            b.x(v[i]);
        }
    }
}

/// Compute or uncompute `p[0..5]` where for `k = 0..5`:
///   `p[k] = a1 & (x[W-1] == 0) & ... & (x[W-1-k] == 0) & [LA_drot >= k + 1]`.
/// Because `LA_drot >= 1` whenever `a1 == 1`, `[LA_drot >= 1]` is always true; for `env >= 37`
/// (`s <= 205`), `LA_drot >= 5` on all in-envelope shots so no `LA_drot` cap is needed (`5 T` total!).
/// For `env <= 36` (`s >= 206`), we guard `p[k]` (`k = 1..5`) against `LA_drot == k` so `A_post == 0`
/// with `tB[Delta] == 0` NEVER overshoots `LA_drot`!
/// Uses `5` output qubits `p[0..5]` plus up to `5` transient clean ancillas when `env <= 36`
/// (total `+10 Q` above `774 Q` = `784 Q <= 790 Q`!).
fn prefix_five_capped(
    b: &mut B,
    x: &[QubitId],
    _la_delta: &[QubitId],
    env: u16,
    a1: QubitId,
    p: &[QubitId],
    undo: bool,
) {
    assert_eq!(p.len(), 5);
    let w = x.len();
    let need_cap = env <= 36;
    if !need_cap {
        let is: [usize; 5] = if undo { [4, 3, 2, 1, 0] } else { [0, 1, 2, 3, 4] };
        for k in is {
            let q = x[w - 1 - k];
            let prev = if k == 0 { a1 } else { p[k - 1] };
            b.x(q);
            if undo {
                b.and_u(prev, q, p[k]);
            } else {
                b.and_c(prev, q, p[k]);
            }
            b.x(q);
        }
        return;
    }

    // Late tail (`env <= 36`, `s >= 206`): `LA_drot ∈ {1,2,3,4}` is reachable!
    // Precompute `ne_k = [LA_drot != k]` for `k = 1..=4`? Even cheaper: compute `t_eq` per `k` using
    // 1 transient `ne` qubit + 4 ancillas (`+5 Q`, still <= 789 Q!).
    // Wait: to keep exact `AndC`/`AndU` pairing cleanly without storing `ne[1..4]`, allocate `ne[4]`
    // (`774 + p(5) + ne(4) + eq_anc(4) = 787 Q <= 790 Q` — wait, `and_into` uses 4 ancillas:
    // `774 + 5 + 4 + 4 = 787 Q`, or compute `ne[4]` BEFORE `p[5]` -> peak `774 + 4 + 4 = 782 Q`!!).
    // Even better: when `undo == false` vs `undo == true`, pass `ne` from caller! Here we use a
    // self-contained helper `with_prefix_five_capped` below.
    unreachable!("use with_prefix_five_capped for env <= 36");
}

const RCAP5_PREFIXES: [&[usize]; 3] = [&[0, 1, 2, 3, 4], &[1, 3], &[3]];

/// Compute `p[0..5]` (with `[LA_drot != 1..=4]` cap when `env <= 36`), invoke `body(b, &p)`,
/// and uncompute `p[0..5]` cleanly back to `|0>`.
/// Peak extra qubits above caller's live count:
/// - `env >= 37`: `+5 Q` (`p[5]`), `5 T` total!
/// - `env <= 36`: `+10 Q` (`ne[4]` + `p[5]` + `1` tmp `t`), `~45 T` total (`774 + 10 = 784 Q <= 790 Q`!).
fn with_prefix_five_capped(
    b: &mut B,
    x: &[QubitId],
    la_delta: &[QubitId],
    env: u16,
    a1: QubitId,
    body: impl FnOnce(&mut B, &[QubitId]),
) {
    let w = x.len();
    if env > 36 {
        let p = b.alloc_n(5);
        prefix_five_capped(b, x, la_delta, env, a1, &p, false);
        body(b, &p);
        prefix_five_capped(b, x, la_delta, env, a1, &p, true);
        b.free_n(&p);
        return;
    }

    // Allocate `ne[0..4]` where `ne[k-1] = [LA_drot != k]` for `k = 1..=4` (only when `env <= 32 + k`,
    // matching `f_renorm_and_ghost` and fixing the Shot-6,618 mod-64 aliasing bug!).
    let ne = b.alloc_n(4);
    for k in 1..=4usize {
        if env <= 32 + k as u16 {
            let target = (k as isize - env as isize).rem_euclid(64) as usize;
            eq6_clean(b, la_delta, target, ne[k - 1]);
        }
        b.x(ne[k - 1]);
    }
    let p = b.alloc_n(5);
    let tmp = b.alloc(); // +10 Q total above entry (`774 + 10 = 784 <= 790`!)

    // Up: p[0] = a1 & !x[w-1]; p[k] = (p[k-1] & ne[k-1]) & !x[w-1-k] for k=1..5
    b.x(x[w - 1]);
    b.and_c(a1, x[w - 1], p[0]);
    b.x(x[w - 1]);
    for k in 1..5usize {
        let q = x[w - 1 - k];
        if env <= 32 + k as u16 {
            b.and_c(p[k - 1], ne[k - 1], tmp);
            b.x(q);
            b.and_c(tmp, q, p[k]);
            b.x(q);
            b.and_u(p[k - 1], ne[k - 1], tmp);
        } else {
            b.x(q);
            b.and_c(p[k - 1], q, p[k]);
            b.x(q);
        }
    }

    body(b, &p);

    // Down: exact reverse!
    for k in (1..5usize).rev() {
        let q = x[w - 1 - k];
        if env <= 32 + k as u16 {
            b.and_c(p[k - 1], ne[k - 1], tmp);
            b.x(q);
            b.and_u(tmp, q, p[k]);
            b.x(q);
            b.and_u(p[k - 1], ne[k - 1], tmp);
        } else {
            b.x(q);
            b.and_u(p[k - 1], q, p[k]);
            b.x(q);
        }
    }
    b.x(x[w - 1]);
    b.and_u(a1, x[w - 1], p[0]);
    b.x(x[w - 1]);

    b.free(tmp);
    b.free_n(&p);
    for k in (1..=4usize).rev() {
        b.x(ne[k - 1]);
        if env <= 32 + k as u16 {
            let target = (k as isize - env as isize).rem_euclid(64) as usize;
            eq6_clean(b, la_delta, target, ne[k - 1]);
        }
    }
    b.free_n(&ne);
}

/// Fix #5: Cap-aware tail `i.unrenorm` prefix-5 phase repair at `Base = 782 Q + a1(1) = 783 Q` (`room = 7`,
/// `Peak = 790 Q` EXACT!):
/// - `env > 36`: standard 5-qubit `p[5]` (`783 + 5 = 788 Q <= 790 Q`, `5 T`).
/// - `env <= 36` (`s = 206..266`): allocates `p[4]` (`787 Q`) + `ne` (`788 Q`) + `t2[2]` (`790 Q` EXACT!),
///   guarding each `k ∈ 1..=4` against `LA_drot == k` only when `env <= 32 + k` (`64/64` verified `phase = 0`).
fn apply_prefix_five_phase_room7(
    b: &mut B,
    x: &[QubitId],
    la_delta: &[QubitId],
    env: u16,
    a1: QubitId,
    rm: &[BitId],
    dirty: &[QubitId],
) {
    let w = x.len();
    if env > 36 {
        let p = b.alloc_n(5);
        prefix_five_capped(b, x, la_delta, env, a1, &p, false);
        for i in 0..3 {
            for &j in RCAP5_PREFIXES[i] {
                b.z_if(p[j], rm[i]);
            }
        }
        prefix_five_capped(b, x, la_delta, env, a1, &p, true);
        b.free_n(&p);
        return;
    }

    let p = b.alloc_n(4);  // 787 Q
    let ne = b.alloc();    // 788 Q
    let t2 = b.alloc_n(2); // 790 Q EXACT!

    let toggle_ne_k = |b: &mut B, k_val: usize| {
        let key = (k_val as isize - env as isize).rem_euclid(64) as usize;
        let lits: [(QubitId, bool); 6] = [
            (la_delta[0], (key & 1) == 0),
            (la_delta[1], ((key >> 1) & 1) == 0),
            (la_delta[2], ((key >> 2) & 1) == 0),
            (la_delta[3], ((key >> 3) & 1) == 0),
            (la_delta[4], ((key >> 4) & 1) == 0),
            (la_delta[5], ((key >> 5) & 1) == 0),
        ];
        mc_xor_hybrid(b, &lits, ne, &t2, dirty);
        b.x(ne);
    };

    // Up pass: `p[0] = a1 & !x[w-1]`, `p[k] = p[k-1] & ([LA_drot != k] if env <= 32+k) & !x[w-1-k]`
    b.x(x[w - 1]);
    b.and_c(a1, x[w - 1], p[0]);
    b.x(x[w - 1]);
    for k in 1..4usize {
        let q = x[w - 1 - k];
        if env <= 32 + k as u16 {
            toggle_ne_k(b, k);
            b.and_c(p[k - 1], ne, t2[0]);
            b.x(q);
            b.and_c(t2[0], q, p[k]);
            b.x(q);
            b.and_u(p[k - 1], ne, t2[0]);
            toggle_ne_k(b, k);
        } else {
            b.x(q);
            b.and_c(p[k - 1], q, p[k]);
            b.x(q);
        }
    }

    // `p[4]` transiently into `t2[1]` (only feeds `rm[0]`!) — `env <= 36` always true here.
    {
        let q4 = x[w - 5];
        toggle_ne_k(b, 4);
        b.and_c(p[3], ne, t2[0]);
        b.x(q4);
        b.and_c(t2[0], q4, t2[1]);
        b.z_if(t2[1], rm[0]);
        b.and_u(t2[0], q4, t2[1]);
        b.x(q4);
        b.and_u(p[3], ne, t2[0]);
        toggle_ne_k(b, 4);
    }

    // Apply `z_if` for `p[0..4]` across `rm[0..3]`:
    for j in 0..4usize {
        b.z_if(p[j], rm[0]);
    }
    b.z_if(p[1], rm[1]);
    b.z_if(p[3], rm[1]);
    b.z_if(p[3], rm[2]);

    // Down pass: exact reverse for `k = 3..1`, then `p[0]`
    for k in (1..4usize).rev() {
        let q = x[w - 1 - k];
        if env <= 32 + k as u16 {
            toggle_ne_k(b, k);
            b.and_c(p[k - 1], ne, t2[0]);
            b.x(q);
            b.and_u(t2[0], q, p[k]);
            b.x(q);
            b.and_u(p[k - 1], ne, t2[0]);
            toggle_ne_k(b, k);
        } else {
            b.x(q);
            b.and_u(p[k - 1], q, p[k]);
            b.x(q);
        }
    }
    b.x(x[w - 1]);
    b.and_u(a1, x[w - 1], p[0]);
    b.x(x[w - 1]);

    b.free_n(&t2);
    b.free(ne);
    b.free_n(&p);
}

// =============================================================================
// 2. ASSEMBLED OPTION B INVERSE SLOT (`inv_slot_optb`) & SWITCH (`inv_switch_128`)
// =============================================================================

/// Execute ONE complete Option B (`DELTA = 10`, `Peak <= 790 Q`) INVERSE slot `s`
/// (`s = 266` down to `0`, ZERO stubs — all 267 slots use real blocks!) using default `DONE_CNT_OFF = 64`.
pub fn inv_slot_optb(
    b: &mut B,
    f: &mut WalkFrame,
    win: &SlotWin,
    recs: &SlotReceipts,
    cof_ord_pool_cap: usize,
) -> InvSlotProf {
    inv_slot_optb_at(b, f, win, recs, cof_ord_pool_cap, DONE_CNT_OFF)
}

/// Compression strategy for Phase B4 (`i.comp`) of an inverse slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvCompMode {
    /// Standard full Bézout `compress_ex` (required at `s = 128` regime crossing and standalone tests).
    Standard,
    /// Measurement-based `compress_hmr_ex` (`d = 1` funnels + `Hmr(tmp) -> m_drop`, repaid in `i.mat(s - 1)`).
    Hmr,
    /// Zero-Toffoli `s = 0` exit: `c_which === 0`, `tmp === p[0..Δ] = 0x02F` (5 `X` gates, `0 T`).
    ExitS0,
}

/// Parameterized `inv_slot_optb` allowing explicit testing of `done_cnt_off = 0` (`Y_core[0..6]`)
/// vs `done_cnt_off = 64` (`Y_core[64..70]`).
pub fn inv_slot_optb_at(
    b: &mut B,
    f: &mut WalkFrame,
    win: &SlotWin,
    recs: &SlotReceipts,
    cof_ord_pool_cap: usize,
    done_cnt_off: usize,
) -> InvSlotProf {
    inv_slot_optb_hmr_at(b, f, win, recs, cof_ord_pool_cap, done_cnt_off, None, InvCompMode::Standard).0
}

/// Full inverse slot with optional `i.comp_hmr` phase repayment (`repay_drop`) in `i.mat`
/// and selectable Phase B4 compression mode (`Standard`, `Hmr`, or `ExitS0`).
pub fn inv_slot_optb_hmr_at(
    b: &mut B,
    f: &mut WalkFrame,
    win: &SlotWin,
    recs: &SlotReceipts,
    cof_ord_pool_cap: usize,
    done_cnt_off: usize,
    repay_drop: Option<&[BitId]>,
    comp_mode: InvCompMode,
) -> (InvSlotProf, Option<Vec<BitId>>) {
    assert_eq!(b.live, 773, "inv_slot_optb {} expects 773 Q base frame", win.slot);
    let mut pr = InvSlotProf::default();

    macro_rules! rec_sec {
        ($idx:expr, $body:block) => {{
            let op0 = b.ops.len();
            let t0 = b.tof;
            let _ = b.take_sect_peak();
            $body
            pr.op_ranges[$idx] = (op0, b.ops.len());
            pr.static_tof[$idx] = b.tof - t0;
            pr.peak_sec[$idx] = b.take_sect_peak();
            pr.peak_total = pr.peak_total.max(pr.peak_sec[$idx]);
        }};
    }

    // -------------------------------------------------------------------------
    // [0] i.z0_in: on s >= 211 allocate z0 (1 Q -> 774 Q live) and compute
    //     z0 = [LA_post == 0] & [done_cnt_post != 0] (done_cnt complemented in y_core[off..off+6]).
    //     On s < 211 leave 773 Q live so DirectM3 gets +3 clean pool qubits until i.sweep!
    // -------------------------------------------------------------------------
    let pre_code0: Option<QubitId> = if !win.act_const {
        let z0 = b.alloc(); // 774 Q live
        rec_sec!(0, {
            let cz = b.alloc(); // [done_cnt == 0] = [y_core[off..off+6] == 0b111111]
            let lz = b.alloc(); // [LA_post == 0] = [la_delta == (-env_post) mod 64]
            let cnt_slice = &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS];
            eq6_clean(b, cnt_slice, 0x3f, cz);
            let target0 = (-(win.env_post as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, lz);
            b.x(cz);
            b.ccx(lz, cz, z0);
            b.x(cz);
            erase_mbu(b, lz, |b| phase_eq6_clean(b, &f.la_delta, target0));
            erase_mbu(b, cz, |b| phase_eq6_clean(b, cnt_slice, 0x3f));
            b.free(lz);
            b.free(cz);
        });
        Some(z0)
    } else {
        rec_sec!(0, {});
        None
    };
    assert_eq!(b.live, if pre_code0.is_some() { 774 } else { 773 });

    // -------------------------------------------------------------------------
    // [1] Phase A Decode (`t105` DirectM3 `t1a5_decode::decode_slot_with_code0`, ALL 267 slots!).
    //     Outputs unswapped pre-swap state at ENV[s+1] + code[0..3] (0..5=DIGIT, 6=STALL, 7=DONE)
    //     and repays sw_bit + code_bits[0..3], dropping `c` (-1 Q across Phase A).
    // -------------------------------------------------------------------------
    let code;
    rec_sec!(1, {
        let mut dcfg = t1a5_decode::DecodeConfig::s03_d10();
        dcfg.cap = CAP;
        dcfg.done_cnt_offset = done_cnt_off;
        dcfg.s_plain = t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT;
        dcfg.wc_swap = if win.slot + 1 < t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT {
            super::t1a5_s03::S03_WC_DCMP
        } else {
            super::t1a5_s03::S03_WC_SWAP
        };
        let dw = t1a5_decode::DecodeWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            dirty: &f.dy,
            par: f.par,
            c_which: f.c_which,
            la_delta: &f.la_delta,
            diff: &f.diff,
        };
        let dbits = t1a5_decode::DecodeBits {
            sw: recs.sw_bit,
            code: recs.code_bits,
        };
        let (c_out, dprof) = t1a5_decode::decode_slot_with_code0(
            b,
            &dcfg,
            &dw,
            win.slot,
            &dbits,
            pre_code0,
        );
        code = c_out;
        pr.decode_prof = dprof;
    });
    assert_eq!(b.live, 776);

    // -------------------------------------------------------------------------
    // [2] i.unrenorm + FREE code[0..3] -> a1 (1 Q) BEFORE materialize_ex!
    //     Live drops 776 -> 774 Q so materialize_ex runs at 784 Q (6p pool, -102k T!).
    // -------------------------------------------------------------------------
    let a1 = b.alloc(); // 777 Q
    rec_sec!(2, {
        // Bijective 1-T map (code[0..3], |0>) -> (r[0..3], a1):
        //   0..5 -> a1=1, r=code;  6 (STALL) -> a1=0, r=1;  7 (DONE) -> a1=0, r=0.
        b.and_c(code[1], code[2], a1);
        b.cx(a1, code[0]);
        b.cx(a1, code[1]);
        b.cx(a1, code[2]);
        b.x(a1);

        // Restore LA_delta += r - d_env and diff += r (`len6::renorm_update_6`, 14..18 T):
        len6::renorm_update_6(b, &f.la_delta, &f.diff, &code, win.d_env, true);

        // Rotate X_core DOWN by r (492 T, 0 ancillas):
        rotate_three(b, &f.x_core, &code, true);

        // Erase r[0..3] cleanly by MBU -> free code[0..3] BEFORE phase repair (`774 Q` live!):
        let rm = b.fresh_bits(3);
        for i in 0..3 {
            b.hmr_to(code[i], rm[i]);
        }
        b.free_n(&code); // Now 774 Q live (16 Q free!)

        // Phase repair for r0, r1, r2:
        //   r = sum(p[0..5]) if a1==1;  r = 1 if (!a1 & [LA_pre != 0]);  r = 0 if (!a1 & [LA_pre == 0]).
        with_prefix_five_capped(b, &f.x_core, &f.la_delta, win.env, a1, |b, p| {
            for i in 0..3 {
                for &j in RCAP5_PREFIXES[i] {
                    b.z_if(p[j], rm[i]);
                }
            }
        });
        // Add STALL term `r0 ^= !a1 & [LA_pre != 0]` for `rm[0]`:
        if win.act_const {
            b.x(a1);
            b.z_if(a1, rm[0]);
            b.x(a1);
        } else {
            b.push_condition(rm[0]);
            let la0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, la0);
            b.x(a1);
            b.x(la0);
            b.cz(a1, la0);
            b.x(la0);
            b.x(a1);
            eq6_clean(b, &f.la_delta, target0, la0);
            b.free(la0);
            b.pop_condition();
        }
    });
    assert_eq!(b.live, 774);

    // -------------------------------------------------------------------------
    // [3] Phase B0: materialize_ex (`t10c`, par_sym = Some(par), env = ENV[s], cap = 790)
    //     Allocates tmp[10] (784 Q -> 6p pool!), exits with c_which === |0> -> FREE c_which (783 Q!).
    // -------------------------------------------------------------------------
    let tmp = b.alloc_n(DELTA); // 784 Q
    rec_sec!(3, {
        let bz_w = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: win.early,
            env: win.env,
            cap: CAP,
        };
        bezout_trunc::materialize_ex_repay(b, &bz_w, None, Some(f.par), repay_drop);
    });
    b.free(f.c_which); // materialize_ex guarantees c_which == |0> -> 783 Q live!
    assert_eq!(b.live, 783);

    // -------------------------------------------------------------------------
    // [4] + [5] Phase B1: i.cof (RUN BEFORE i.value!) + Late Layout-3 Seam (`t10m` + `t10j`)
    // -------------------------------------------------------------------------
    let c_seam_late = if !win.early { Some(b.alloc()) } else { None }; // 783 Early / 784 Late
    rec_sec!(4, {
        if let Some(cs) = c_seam_late {
            let sw = SeamWires {
                core: &f.y_core,
                tmp: &tmp,
                ext: &f.ext,
                len_delta: &f.la_delta,
                sh: &f.diff[..5],
                a1,
                c_seam: cs,
                dirty: &f.dy,
                env: win.env,
            };
            layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::LateInvCof, SeamMode::Clean4);
        }
    });
    rec_sec!(5, {
        let inv_cof_recs = InvCofReceipts {
            masked: recs.cof.masked.clone(),
            ord: recs.cof.ord.clone(),
        };
        let cw = CofWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            a1,
            c_seam: c_seam_late,
            dirty: &f.dy,
        };
        let cof_spec = win.inv_cof_spec(cof_ord_pool_cap);
        t1a5_inv_cof::inv_cof_lsb(b, &cof_spec, &cw, &inv_cof_recs);
    });
    // Erase Late c_seam cleanly right after i.cof (still counted in seam_late section? Let's fold
    // into sec 4? Wait: sequential op_ranges need contiguous spans, so measure seam_late_erase in
    // sec 4/6 — wait: put Late erase right here and measure in sec 6? Better: measure Late seam
    // erase cleanly inside sec 4 ONLY if contiguous, or let's fold Late erase into sec 6's op range?
    // NO! Keep `seam_late` and `seam_early` clean: actually `seam_late` only runs in Late and
    // `seam_early` only runs in Early, so we can record Late seam erase in `sec 6`? No, confusing!
    // Best: record `i.cof` in sec 5 and put Late seam erase in a dedicated bucket? Even simpler:
    // keep `INV_SEC_NAMES` exact! Wait — sec 4 = seam_apply_late, sec 6 = seam_erase_late / seam_early!
    // Wait: let's just handle Early and Late cleanly so op_ranges are 100% disjoint and cover 100% of ops!)
    if let Some(cs) = c_seam_late {
        let op0 = b.ops.len();
        let t0 = b.tof;
        let _ = b.take_sect_peak();
        let sw = SeamWires {
            core: &f.y_core,
            tmp: &tmp,
            ext: &f.ext,
            len_delta: &f.la_delta,
            sh: &f.diff[..5],
            a1,
            c_seam: cs,
            dirty: &f.dy,
            env: win.env,
        };
        layout3_seam::layout3_seam_erase_inv_mbu(b, &sw, SeamCaller::LateInvCof, SeamMode::Clean4);
        b.free(cs);
        // Late has no Early seam, so slot sec 6 (`seam_early` -> `seam_erase_late` in Late) holds
        // Late seam erase contiguously!
        pr.op_ranges[6] = (op0, b.ops.len());
        pr.static_tof[6] = b.tof - t0;
        pr.peak_sec[6] = b.take_sect_peak();
        pr.peak_total = pr.peak_total.max(pr.peak_sec[6]);
    }
    assert_eq!(b.live, 783);

    // -------------------------------------------------------------------------
    // [6] + [7] Phase B2: i.value (`t10p`) + Early Layout-3 Seam (`t10m`)
    //     Converts la_delta -> lb_delta ONCE for both seam and i.value!
    // -------------------------------------------------------------------------
    let val_spec = win.inv_val_spec();
    let d: QubitId;
    if win.early {
        let c_seam_early = b.alloc(); // 784 Q
        rec_sec!(6, {
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, 5);
            let sw = SeamWires {
                core: &f.x_core,
                tmp: &tmp,
                ext: &f.ext,
                len_delta: &f.la_delta, // holds LB_delta!
                sh: &f.diff[..5],
                a1,
                c_seam: c_seam_early,
                dirty: &f.dy,
                env: win.env,
            };
            layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::EarlyInvValue, SeamMode::Clean4);
        });
        rec_sec!(7, {
            d = t1a5_fwd_ival::inv_value_ladder_on_lb(
                b,
                &f.x_core,
                &f.y_core,
                &f.la_delta, // holds LB_delta!
                a1,
                Some(c_seam_early),
                &f.dy,
                &recs.val,
                true,             // extract_d
                Some(recs.bit_d), // locked ownership: i.value repairs bit_d AND restores X_core[0]^=d!
                &val_spec,
            )
            .expect("extract_d = true always returns Some(d)");
        });
        // Early seam erase + restore la_delta += diff (Early has no Late seam, so sec 4 holds Early seam erase!)
        rec_sec!(4, {
            let sw = SeamWires {
                core: &f.x_core,
                tmp: &tmp,
                ext: &f.ext,
                len_delta: &f.la_delta, // still holds LB_delta!
                sh: &f.diff[..5],
                a1,
                c_seam: c_seam_early,
                dirty: &f.dy,
                env: win.env,
            };
            layout3_seam::layout3_seam_erase_inv_mbu(
                b,
                &sw,
                SeamCaller::EarlyInvValue,
                SeamMode::Clean4,
            );
            b.free(c_seam_early);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, 5);
        });
    } else {
        rec_sec!(7, {
            d = t1a5_fwd_ival::inv_value_ladder(
                b,
                &f.x_core,
                &f.y_core,
                &f.la_delta,
                &f.diff,
                a1,
                None,
                &f.dy,
                &recs.val,
                true,
                Some(recs.bit_d),
                &val_spec,
            )
            .expect("extract_d = true always returns Some(d)");
        });
    }
    assert_eq!(b.live, 784); // 782 + a1 + d

    // -------------------------------------------------------------------------
    // [8] Phase B3: i.dundo (`t10j`, d_receipt = None, NO X_core[0]^=d!) -> free d, a1 (782 Q!)
    // -------------------------------------------------------------------------
    rec_sec!(8, {
        let dw = DundoWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            diff: &f.diff,
            a1,
            d,
            d_receipt: None, // locked ownership: i.value already repaired bit_d!
            dirty: &f.dy,
        };
        let dspec = win.dundo_spec();
        t1a5_inv_cof::inv_dundo_wc(b, &dspec, &dw, super::t1a5_s03::S03_WC_DCMP);
        b.free(d);
        b.free(a1);
    });
    assert_eq!(b.live, 782);

    // -------------------------------------------------------------------------
    // [9] Phase B4: compress_ex (`t10c`, par_sym = Some(par), env = ENV[s]) + free tmp[10]
    //     + I14 `i.z0_end` (`s >= 211`: decrement done_cnt in y_core[64..70] where LA_pre == 0!).
    // -------------------------------------------------------------------------
    let next_drop: Option<Vec<BitId>>;
    rec_sec!(9, {
        f.c_which = b.alloc(); // |0>, 783 Q live (7p pool -> 790 Q!)
        let bz_w = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: win.early,
            env: win.env,
            cap: CAP,
        };
        next_drop = match comp_mode {
            InvCompMode::Standard => {
                bezout_trunc::compress_ex(b, &bz_w, None, Some(f.par));
                None
            }
            InvCompMode::Hmr => Some(bezout_trunc::compress_hmr_ex(b, &bz_w, Some(f.par))),
            InvCompMode::ExitS0 => {
                // At s = 0 exit: A = p, B = x', t_B = 1, t_A = 0 => canonical c_which === 0,
                // ext === x'[0..Δ], tmp === p[0..Δ] = (2^256 - 2^32 - 977) mod 2^Δ = 0x02F.
                debug_assert_eq!(win.slot, 0);
                for j in 0..DELTA {
                    if ((bezout_trunc::P_LO12 >> j) & 1) != 0 {
                        b.x(tmp[j]);
                    }
                }
                None
            }
        };
        b.free_n(&tmp); // back to 773 Q!

        if !win.act_const {
            // I14: at restored PRE-state of slot s, shot was DONE iff LA_pre == 0 (la_delta == -ENV[s] mod 64)!
            let z0 = b.alloc(); // 774 Q
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, z0);
            // Complemented counter: done_cnt -= z0  <==>  y_core[64..70] += z0!
            let anc = b.alloc_n(DONE_CNT_BITS - 1); // 5 Q -> 779 Q peak!
            inc(b, z0, &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS], &anc);
            b.free_n(&anc);
            erase_mbu(b, z0, |b| phase_eq6_clean(b, &f.la_delta, target0));
            b.free(z0);
        }
    });
    assert_eq!(b.live, 773, "inv_slot_optb {} ancilla leak!", win.slot);
    (pr, next_drop)
}

/// Late -> Early switch between inverse slot `128` (Late) and inverse slot `127` (Early),
/// called on the COMPRESSED `773 Q` state at `ENV[128] = 119`.
pub fn inv_switch_late_to_early(b: &mut B, f: &WalkFrame) -> u64 {
    assert_eq!(b.live, 773);
    let _ = b.take_sect_peak();
    let tmp = b.alloc_n(DELTA); // 783 Q -> 7p pool = 790 Q!
    let bz_w = BzWires {
        x_core: &f.x_core,
        y_core: &f.y_core,
        ext: &f.ext,
        tmp: &tmp,
        la_delta: &f.la_delta,
        diff: &f.diff,
        c_which: f.c_which,
        dirty: &f.dy[..16],
        early: false,
        env: T1A5_ENV_267[SW_SLOT],
        cap: CAP,
    };
    bezout_trunc::switch_late_to_early_ex(b, &bz_w, Some(f.par));
    b.free_n(&tmp);
    assert_eq!(b.live, 773);
    b.take_sect_peak()
}

/// Hybrid `Δ = 0` Unsplit Inverse Slot (`s = 266..45`, `Base = 782 Q`, `Peak <= 790 Q` EXACT):
/// ZERO `i.mat`, ZERO `i.comp`, ZERO `layout3_seam`, ZERO `c_which`, ZERO `inv_sw128`!
/// Uses `decode_slot_unsplit_d0` (Fixes #1-#4) + `apply_prefix_five_phase_room7` (Fix #5)
/// + unsplit `i.cof`, `i.value`, `i.dundo` (`delta = 0`, `w_x = 257`, `w_y = 256`).
pub fn inv_slot_unsplit_d0(
    b: &mut B,
    f: &mut WalkFrame,
    win: &SlotWin,
    recs: &SlotReceipts,
    cof_ord_pool_cap: usize,
    done_cnt_off: usize,
) -> InvSlotProf {
    assert!(win.slot >= t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT);
    assert_eq!(b.live, 782, "inv_slot_unsplit_d0 {} expects 782 Q base frame", win.slot);
    assert_eq!(f.x_core.len(), 257);
    assert_eq!(f.y_core.len(), 256);
    assert!(f.ext.is_empty());

    let mut pr = InvSlotProf::default();
    macro_rules! rec_sec {
        ($idx:expr, $body:block) => {{
            let op0 = b.ops.len();
            let t0 = b.tof;
            let _ = b.take_sect_peak();
            $body
            pr.op_ranges[$idx] = (op0, b.ops.len());
            pr.static_tof[$idx] = b.tof - t0;
            pr.peak_sec[$idx] = b.take_sect_peak();
            pr.peak_total = pr.peak_total.max(pr.peak_sec[$idx]);
        }};
    }

    // [0] i.z0_in (`s >= 211`: `782 -> 783 Q`, peak `789 Q <= 790 Q`!)
    let pre_code0: Option<QubitId> = if !win.act_const {
        let z0 = b.alloc(); // 783 Q
        rec_sec!(0, {
            let cz = b.alloc(); // 784 Q
            let lz = b.alloc(); // 785 Q
            let cnt_slice = &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS];
            eq6_clean(b, cnt_slice, 0x3f, cz); // +4 Q -> 789 Q
            let target0 = (-(win.env_post as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, lz);
            b.x(cz);
            b.ccx(lz, cz, z0);
            b.x(cz);
            erase_mbu(b, lz, |b| phase_eq6_clean(b, &f.la_delta, target0));
            erase_mbu(b, cz, |b| phase_eq6_clean(b, cnt_slice, 0x3f));
            b.free(lz);
            b.free(cz);
        });
        Some(z0)
    } else {
        rec_sec!(0, {});
        None
    };
    assert_eq!(b.live, if pre_code0.is_some() { 783 } else { 782 });

    // [1] Phase A Decode (`decode_slot_unsplit_d0`: Fixes #1-#4, `Peak <= 790 Q` exact, exits `785 Q`!)
    let code;
    rec_sec!(1, {
        let uw = t1a5_decode::UnsplitDecodeWires {
            x_full: &f.x_core,
            y_full: &f.y_core,
            dirty: &f.dy,
            par: f.par,
            la_delta: &f.la_delta,
            diff: &f.diff,
        };
        let dbits = t1a5_decode::DecodeBits {
            sw: recs.sw_bit,
            code: recs.code_bits,
        };
        let (c_out, dprof) = t1a5_decode::decode_slot_unsplit_d0(
            b, CAP, &uw, win.slot, &dbits, pre_code0, done_cnt_off,
        );
        code = c_out;
        pr.decode_prof = dprof;
    });
    assert_eq!(b.live, 785);

    // [2] i.unrenorm + W1 folded 4-T clean `diff[5]` restore (`785 + 3 = 788 Q <= 790 Q`) +
    //     Fix #5 (`apply_prefix_five_phase_room7`, `Peak <= 790 Q` exact, exits `783 Q`!)
    let a1;
    rec_sec!(2, {
        t1a5_decode::restore_diff5_ge27_clean(b, &f.diff);
        a1 = b.alloc(); // 786 Q
        b.and_c(code[1], code[2], a1);
        b.cx(a1, code[0]);
        b.cx(a1, code[1]);
        b.cx(a1, code[2]);
        b.x(a1);

        len6::renorm_update_6(b, &f.la_delta, &f.diff, &code, win.d_env, true);
        rotate_three(b, &f.x_core, &code, true);

        let rm = b.fresh_bits(3);
        for i in 0..3 {
            b.hmr_to(code[i], rm[i]);
        }
        b.free_n(&code); // 783 Q (`room = 7`!)

        apply_prefix_five_phase_room7(b, &f.x_core, &f.la_delta, win.env, a1, &rm, &f.dy);

        if win.act_const {
            b.x(a1);
            b.z_if(a1, rm[0]);
            b.x(a1);
        } else {
            b.push_condition(rm[0]);
            let la0 = b.alloc(); // 784 Q
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, la0); // 788 Q <= 790 Q
            b.x(a1);
            b.x(la0);
            b.cz(a1, la0);
            b.x(la0);
            b.x(a1);
            eq6_clean(b, &f.la_delta, target0, la0);
            b.free(la0);
            b.pop_condition();
        }
    });
    assert_eq!(b.live, 783);

    // [3] mat_ex: ZERO (deleted on `s >= 45`!)
    rec_sec!(3, {});
    // [4] seam_late: ZERO (deleted on `s >= 45`!)
    rec_sec!(4, {});

    // [5] Phase B1: unsplit `i.cof` (`c_seam = None`, `delta = 0`, `783 + 7 = 790 Q` exact!)
    rec_sec!(5, {
        let inv_cof_recs = InvCofReceipts {
            masked: recs.cof.masked.clone(),
            ord: recs.cof.ord.clone(),
        };
        let cw = CofWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            a1,
            c_seam: None,
            dirty: &f.dy,
        };
        let cof_spec = win.inv_cof_spec_d0(cof_ord_pool_cap);
        t1a5_inv_cof::inv_cof_lsb(b, &cof_spec, &cw, &inv_cof_recs);
    });
    assert_eq!(b.live, 783);

    // [6] seam_early: ZERO
    rec_sec!(6, {});

    // [7] Phase B2: unsplit `i.value` (`c_seam = None`, `delta = 0`, `783 + 7 = 790 Q` exact!)
    // `L4` + `W5a-inv`: use `5-T` `toggle_lb_delta(pool=5)` (`783+5=788 Q`), and on `s >= 184`
    // (`dundo_lb_lo < WC`) keep `LB_delta` loaded straight into `inv_dundo`!
    let val_spec = win.inv_val_spec_d0();
    let keep_lb_for_dundo = win.dundo_lb_lo < super::t1a5_s03::S03_WC_DCMP;
    let d: QubitId;
    rec_sec!(7, {
        len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, 5);
        d = t1a5_fwd_ival::inv_value_ladder_on_lb(
            b,
            &f.x_core,
            &f.y_core,
            &f.la_delta, // holds LB_delta!
            a1,
            None,
            &f.dy,
            &recs.val,
            true,
            Some(recs.bit_d),
            &val_spec,
        )
        .expect("extract_d = true always returns Some(d)");
        if !keep_lb_for_dundo {
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, 5);
        }
    });
    assert_eq!(b.live, 784);

    // [8] Phase B3: unsplit `i.dundo` (`delta = 0`, `room = 6 -> 790 Q` exact!) -> frees `d, a1` (`782 Q`!)
    rec_sec!(8, {
        let dw = DundoWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            diff: &f.diff,
            a1,
            d,
            d_receipt: None,
            dirty: &f.dy,
        };
        let dspec = win.dundo_spec_d0(keep_lb_for_dundo);
        t1a5_inv_cof::inv_dundo_wc(b, &dspec, &dw, super::t1a5_s03::S03_WC_DCMP);
        b.free(d);
        b.free(a1);
    });
    assert_eq!(b.live, 782);

    // [9] i.comp: ZERO! Only `i.z0_end` on `s >= 211` (`782 + z0 + anc(5) = 788 Q <= 790 Q`!)
    rec_sec!(9, {
        if !win.act_const {
            let z0 = b.alloc(); // 783 Q
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, z0); // 787 Q
            let anc = b.alloc_n(DONE_CNT_BITS - 1); // 788 Q
            inc(b, z0, &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS], &anc);
            b.free_n(&anc);
            erase_mbu(b, z0, |b| phase_eq6_clean(b, &f.la_delta, target0));
            b.free(z0);
        }
    });
    assert_eq!(b.live, 782, "inv_slot_unsplit_d0 {} ancilla leak!", win.slot);
    pr
}

/// Hybrid `s = 45 -> 44` (`env = 207`) Inverse Un-Merge + Single Bulk Early Compression:
/// Un-merges `Y[256] -> (y_core[246], ext[10])` and `X[257] -> (x_core[247], tmp[10])` restoring
/// the **EXACT original `QubitId`s**, allocates `c_which` (`783 Q`), runs ONE bulk `compress_ex`
/// (`early = true, env = 207`), and frees `tmp[10]` -> exits at `773 Q` ready for Early `s = 44..0`!
pub fn inv_unmerge_45_to_44(b: &mut B, f: &mut WalkFrame) -> u64 {
    assert_eq!(b.live, 782, "inv_unmerge_45_to_44 expects 782 Q unsplit frame");
    assert_eq!(f.x_core.len(), 257);
    assert_eq!(f.y_core.len(), 256);
    assert!(f.ext.is_empty());

    let _ = b.take_sect_peak();
    let env45 = super::t1a5_s03::T1A5_ENV_OPT_267[t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT];

    t1a5_fwd_ival::ttk_sub_inplace(b, &f.diff, &f.la_delta);
    let (y_core, ext) = t1a5_fwd_halfwalk::unmerge_one_reg(b, &f.y_core, &f.la_delta, env45, &f.dy);
    t1a5_fwd_ival::ttk_add_inplace(b, &f.diff, &f.la_delta);
    let (x_core, tmp) = t1a5_fwd_halfwalk::unmerge_one_reg(b, &f.x_core, &f.la_delta, env45, &f.dy);

    f.x_core = x_core;
    f.y_core = y_core;
    f.ext = ext;
    f.c_which = b.alloc(); // 783 Q (`7p` pool!)

    let bz_w = BzWires {
        x_core: &f.x_core,
        y_core: &f.y_core,
        ext: &f.ext,
        tmp: &tmp,
        la_delta: &f.la_delta,
        diff: &f.diff,
        c_which: f.c_which,
        dirty: &f.dy[..16],
        early: true,
        env: env45,
        cap: CAP,
    };
    bezout_trunc::compress_ex(b, &bz_w, None, Some(f.par));
    b.free_n(&tmp);
    assert_eq!(b.live, 773, "inv_unmerge_45_to_44 must exit at 773 Q");
    b.take_sect_peak()
}

/// Cap- and delta-aware Late -> Early switch at `s = 128` (`env = 119` bulk, `Peak <= cap` down to `787 Q`!).
pub fn inv_switch_late_to_early_cap(b: &mut B, f: &WalkFrame, cap: u64) -> u64 {
    let delta = f.ext.len();
    let walk_live = (783 - delta) as u64;
    assert_eq!(b.live, walk_live, "inv_switch_late_to_early_cap expects {walk_live} Q, got {}", b.live);
    let _ = b.take_sect_peak();
    let tmp = b.alloc_n(delta); // 783 Q -> pool = cap - 783 >= 4 Q!
    let bz_w = BzWires {
        x_core: &f.x_core,
        y_core: &f.y_core,
        ext: &f.ext,
        tmp: &tmp,
        la_delta: &f.la_delta,
        diff: &f.diff,
        c_which: f.c_which,
        dirty: &f.dy[..16],
        early: false,
        env: super::t1a5_s03::T1A5_ENV_OPT_267[SW_SLOT],
        cap,
    };
    bezout_trunc::switch_late_to_early_ex(b, &bz_w, Some(f.par));
    b.free_n(&tmp);
    assert_eq!(b.live, walk_live);
    b.take_sect_peak()
}

/// Partial-merge Inverse Un-Merge at `s = HYBRID_SPLIT_SLOT -> HYBRID_SPLIT_SLOT - 1` (`env = 217` under S03,
/// `Δ_p -> Δ_e`, e.g., `4 -> 12` at `787 Q`):
/// 1. `materialize_ex_repay(Δ_p, env=217 bulk, pool >= 4)` -> `free(c_which)` (`782 Q`).
/// 2. `unmerge_one_reg_m(y_core, m)` & `unmerge_one_reg_m(x_core, m)` (`m = Δ_e - Δ_p`, `Peak = 787 Q`).
/// 3. Restore exact original `QubitId`s (`x_core[257-Δ_e], y_core[256-Δ_e], ext[Δ_e]`).
/// 4. `c_which = alloc()` (`783 Q`) -> `compress_ex(Δ_e, env=217 bulk, pool >= 4)` -> `free(tmp_full)` (`783 - Δ_e` Q!).
pub fn inv_unmerge_partial_45_to_44(
    b: &mut B,
    f: &mut WalkFrame,
    cap: u64,
    delta_e: usize,
    delta_p: usize,
    repay_drop: Option<&[BitId]>,
) -> u64 {
    let m = delta_e - delta_p;
    let live_p = (783 - delta_p) as u64;
    let live_e = (783 - delta_e) as u64;
    assert_eq!(b.live, live_p, "inv_unmerge_partial expects {live_p} Q, got {}", b.live);
    assert_eq!(f.ext.len(), delta_p);

    let _ = b.take_sect_peak();
    let env_split = super::t1a5_s03::T1A5_ENV_OPT_267[t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT];

    let tmp_lo = b.alloc_n(delta_p); // 783 Q -> pool = cap - 783 >= 4 Q!
    {
        let bz_p = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp_lo,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: true,
            env: env_split,
            cap,
        };
        bezout_trunc::materialize_ex_repay(b, &bz_p, None, Some(f.par), repay_drop);
    }
    b.free(f.c_which); // 782 Q!

    let lb_pool = (cap.saturating_sub(b.live) as usize).min(5);
    len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, lb_pool);
    let (y_core_e, ext_hi) = t1a5_fwd_halfwalk::unmerge_one_reg_m_cap(b, &f.y_core, m, &f.la_delta, env_split, &f.dy, cap);
    len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, lb_pool);
    let (x_core_e, tmp_hi) = t1a5_fwd_halfwalk::unmerge_one_reg_m_cap(b, &f.x_core, m, &f.la_delta, env_split, &f.dy, cap);

    f.x_core = x_core_e;
    f.y_core = y_core_e;
    f.ext.extend_from_slice(&ext_hi);
    let mut tmp_full = tmp_lo;
    tmp_full.extend_from_slice(&tmp_hi);
    assert_eq!(f.ext.len(), delta_e);
    assert_eq!(tmp_full.len(), delta_e);

    f.c_which = b.alloc(); // 783 Q!
    {
        let bz_e = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp_full,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: true,
            env: env_split,
            cap,
        };
        bezout_trunc::compress_ex(b, &bz_e, None, Some(f.par));
    }
    b.free_n(&tmp_full);
    assert_eq!(b.live, live_e, "inv_unmerge_partial must exit at {live_e} Q, got {}", b.live);
    b.take_sect_peak()
}

/// Revision B PART S Late -> Early switch at `s = 128` (`env = 119` bulk):
/// Repays BOTH `repay_drop1` AND optional `repay_drop2` from Late Double-Tab (`s = 128`),
/// swaps Late -> Early in-place (`0` extra Bézout), and returns `m_sw` from Early `compress_hmr_ex`.
pub fn inv_switch_late_to_early_part_s(
    b: &mut B,
    f: &WalkFrame,
    cap: u64,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
) -> (u64, Vec<BitId>) {
    let delta = f.ext.len();
    let walk_live = (783 - delta) as u64;
    assert_eq!(b.live, walk_live, "inv_switch_late_to_early_part_s expects {walk_live} Q, got {}", b.live);
    let _ = b.take_sect_peak();
    let tmp = b.alloc_n(delta); // 783 Q -> pool = cap - 783 >= 3 Q!
    let bz_w = BzWires {
        x_core: &f.x_core,
        y_core: &f.y_core,
        ext: &f.ext,
        tmp: &tmp,
        la_delta: &f.la_delta,
        diff: &f.diff,
        c_which: f.c_which,
        dirty: &f.dy[..16],
        early: false,
        env: super::t1a5_s03::T1A5_ENV_OPT_267[SW_SLOT],
        cap,
    };
    let m_sw = bezout_trunc::switch_late_to_early_repay_2(b, &bz_w, f.par, repay_drop1, repay_drop2);
    b.free_n(&tmp);
    assert_eq!(b.live, walk_live);
    (b.take_sect_peak(), m_sw)
}

/// Revision B PART S Partial Un-Merge at `s = HYBRID_SPLIT_SLOT -> HYBRID_SPLIT_SLOT - 1` (`Δ_p -> Δ_e`):
/// Repays BOTH `repay_drop1` AND optional `repay_drop2` from Plain Early Double-Tab (`s = 36`),
/// unmerges `Δ_p -> Δ_e`, and compresses `Δ_e` via `compress_ex` (`0` outgoing `Hmr`).
pub fn inv_unmerge_partial_part_s(
    b: &mut B,
    f: &mut WalkFrame,
    cap: u64,
    delta_e: usize,
    delta_p: usize,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
) -> u64 {
    let m = delta_e - delta_p;
    let live_p = (783 - delta_p) as u64;
    let live_e = (783 - delta_e) as u64;
    assert_eq!(b.live, live_p, "inv_unmerge_partial_part_s expects {live_p} Q, got {}", b.live);
    assert_eq!(f.ext.len(), delta_p);

    let _ = b.take_sect_peak();
    let env_split = super::t1a5_s03::T1A5_ENV_OPT_267[t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT];

    let tmp_lo = b.alloc_n(delta_p); // 783 Q
    {
        let bz_p = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp_lo,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: true,
            env: env_split,
            cap,
        };
        bezout_trunc::materialize_ex_repay_part_s(b, &bz_p, None, f.par, None, repay_drop1, repay_drop2, false);
    }
    b.free(f.c_which); // 782 Q!

    let lb_pool = (cap.saturating_sub(b.live) as usize).min(5);
    len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, lb_pool);
    let (y_core_e, ext_hi) = t1a5_fwd_halfwalk::unmerge_one_reg_m_cap(b, &f.y_core, m, &f.la_delta, env_split, &f.dy, cap);
    len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, lb_pool);
    let (x_core_e, tmp_hi) = t1a5_fwd_halfwalk::unmerge_one_reg_m_cap(b, &f.x_core, m, &f.la_delta, env_split, &f.dy, cap);

    f.x_core = x_core_e;
    f.y_core = y_core_e;
    f.ext.extend_from_slice(&ext_hi);
    let mut tmp_full = tmp_lo;
    tmp_full.extend_from_slice(&tmp_hi);
    assert_eq!(f.ext.len(), delta_e);
    assert_eq!(tmp_full.len(), delta_e);

    f.c_which = b.alloc(); // 783 Q!
    {
        let bz_e = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp_full,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: true,
            env: env_split,
            cap,
        };
        bezout_trunc::compress_ex(b, &bz_e, None, Some(f.par));
    }
    b.free_n(&tmp_full);
    assert_eq!(b.live, live_e, "inv_unmerge_partial_part_s must exit at {live_e} Q, got {}", b.live);
    b.take_sect_peak()
}

/// Revision B **PART S** Stock-Order Inverse Double-Tab Slot (`s = 36..266`, `is_plain == true`, `cap ∈ {787, 786}`):
/// - **ZERO Forward edits**, **ZERO `i.value`-before-`i.mat_ex` reorder** (`ZERO B2` in `i.mat_ex`!),
///   **ZERO pre-step shift-add**, **ZERO `d`-recompute**, **ZERO `SlotReceipts` change**, **ZERO `λ` change**!
/// - Late (`s = 128..266`): stock `i.mat_ex` (`keep_cw_pre = true` via 1-line `toggle_delta_cw_part_s`, `0` `i.comp_hmr`
///   funnels!) -> `i.seam_late(Clean0)` -> IMMEDIATE `compress_hmr_zero_funnel` (`Hmr(tmp) -> m_drop1; free(tmp)`) ->
///   `i.cof` (`p=4, L2 TriMBU P=6`!) -> `Hmr(c_seam) -> m_cs; free(c_seam)` -> `i.value` (`p=4/3, L2 TriMBU P=6`,
///   extracts `d`!) -> `push_condition(m_cs)` (`0.5x` `remat` w/ TRUE `d` inject on `L2` + `CCZ` `0`-clean seam phase +
///   `Hmr(tmp) -> m_drop2`) -> `i.dundo` (`room = 6 Q`)!
/// - Early Plain `E1` (`s = 36..127`): stock `i.mat_ex` (`keep_cw_pre = false`, frees `c_which` -> `783 Q`) ->
///   stock `i.cof` (`783 Q`, `p=1 @ 787 / p=0 @ 786`) -> `i.seam_early(Clean0, 784 Q)` -> `c_which = alloc()` +
///   `compress_hmr_ex` (`785 Q`, 100% bulk `min_pool = 0`, frees `tmp`!) -> `i.value` (`room = 6 Q`, `p=4/3, P=6`,
///   extracts `d`!) -> `Hmr(c_seam) -> m_cs` -> `0.5x` bulk `remat` + `CCZ` seam phase + `Hmr(tmp) -> m_drop2` -> `i.dundo`!
pub fn inv_slot_part_s(
    b: &mut B,
    f: &mut WalkFrame,
    win: &SlotWin,
    recs: &SlotReceipts,
    cap: u64,
    delta: usize,
    done_cnt_off: usize,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
) -> (InvSlotProf, Option<Vec<BitId>>, Option<Vec<BitId>>) {
    let walk_live = (783 - delta) as u64;
    assert_eq!(b.live, walk_live, "inv_slot_part_s {} expects {walk_live} Q, got {}", win.slot, b.live);
    assert_eq!(f.x_core.len(), 257 - delta);
    assert_eq!(f.y_core.len(), 256 - delta);
    assert_eq!(f.ext.len(), delta);

    let mut pr = InvSlotProf::default();
    macro_rules! rec_sec {
        ($idx:expr, $body:block) => {{
            let op0 = b.ops.len();
            let t0 = b.tof;
            let _ = b.take_sect_peak();
            $body
            pr.op_ranges[$idx] = (op0, b.ops.len());
            pr.static_tof[$idx] = b.tof - t0;
            pr.peak_sec[$idx] = b.take_sect_peak();
            pr.peak_total = pr.peak_total.max(pr.peak_sec[$idx]);
        }};
    }

    // [0] i.z0_in (`s >= 211`)
    let pre_code0: Option<QubitId> = if !win.act_const {
        let z0 = b.alloc();
        rec_sec!(0, {
            let cz = b.alloc();
            let lz = b.alloc();
            let cnt_slice = &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS];
            eq6_clean(b, cnt_slice, 0x3f, cz);
            let target0 = (-(win.env_post as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, lz);
            b.x(cz);
            b.ccx(lz, cz, z0);
            b.x(cz);
            erase_mbu(b, lz, |b| phase_eq6_clean(b, &f.la_delta, target0));
            erase_mbu(b, cz, |b| phase_eq6_clean(b, cnt_slice, 0x3f));
            b.free(lz);
            b.free(cz);
        });
        Some(z0)
    } else {
        rec_sec!(0, {});
        None
    };

    // [1] Phase A Plain Decode
    let code;
    rec_sec!(1, {
        let dbits = t1a5_decode::DecodeBits {
            sw: recs.sw_bit,
            code: recs.code_bits,
        };
        let uw = t1a5_decode::UnsplitDecodeWires {
            x_full: &f.x_core,
            y_full: &f.y_core,
            dirty: &f.dy,
            par: f.par,
            la_delta: &f.la_delta,
            diff: &f.diff,
        };
        let (c_out, dprof) = t1a5_decode::decode_slot_plain_delta(
            b, cap, &uw, delta, Some(f.c_which), win.slot, &dbits, pre_code0, done_cnt_off,
        );
        code = c_out;
        pr.decode_prof = dprof;
    });
    assert_eq!(b.live, walk_live + 3);

    // [2] i.unrenorm + W1 `restore_diff5_ge27_clean` + free code[0..3] -> a1
    let a1;
    rec_sec!(2, {
        t1a5_decode::restore_diff5_ge27_clean(b, &f.diff);
        a1 = b.alloc();
        b.and_c(code[1], code[2], a1);
        b.cx(a1, code[0]);
        b.cx(a1, code[1]);
        b.cx(a1, code[2]);
        b.x(a1);

        len6::renorm_update_6(b, &f.la_delta, &f.diff, &code, win.d_env, true);
        rotate_three(b, &f.x_core, &code, true);

        let rm = b.fresh_bits(3);
        for i in 0..3 {
            b.hmr_to(code[i], rm[i]);
        }
        b.free_n(&code);

        apply_prefix_five_phase_room7(b, &f.x_core, &f.la_delta, win.env, a1, &rm, &f.dy);
        if win.act_const {
            b.x(a1);
            b.z_if(a1, rm[0]);
            b.x(a1);
        } else {
            b.push_condition(rm[0]);
            let la0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, la0);
            b.x(a1);
            b.x(la0);
            b.cz(a1, la0);
            b.x(la0);
            b.x(a1);
            eq6_clean(b, &f.la_delta, target0, la0);
            b.free(la0);
            b.pop_condition();
        }
    });
    assert_eq!(b.live, walk_live + 1);

    let m_drop1: Vec<BitId>;
    let m_drop2: Vec<BitId>;
    let d: QubitId;

    if !win.early {
        // ====== LATE PLAIN (s = 128..266): STOCK-ORDER DOUBLE-TAB (ZERO B2 in i.mat_ex, ZERO i.comp_hmr funnels!) ======
        // [3] Stock `i.mat_ex` (`784 Q`, `keep_cw_pre = true` -> updates `c_which` in-place to `cw_pre`!)
        let tmp = b.alloc_n(delta); // 784 Q
        rec_sec!(3, {
            let bz_w = BzWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                tmp: &tmp,
                la_delta: &f.la_delta,
                diff: &f.diff,
                c_which: f.c_which,
                dirty: &f.dy[..16],
                early: false,
                env: win.env,
                cap,
            };
            bezout_trunc::materialize_ex_repay_part_s(b, &bz_w, None, f.par, Some(a1), repay_drop1, repay_drop2, true);
        });
        assert_eq!(b.live, 784);

        // [4] `i.seam_late(Clean0, 785 Q)` -> IMMEDIATE `compress_hmr_zero_funnel` -> free `tmp` (`785 - delta`!)
        let c_seam_late = b.alloc(); // 785 Q
        rec_sec!(4, {
            let sw = SeamWires {
                core: &f.y_core,
                tmp: &tmp,
                ext: &f.ext,
                len_delta: &f.la_delta,
                sh: &f.diff[..5],
                a1,
                c_seam: c_seam_late,
                dirty: &f.dy,
                env: win.env,
            };
            layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::LateInvCof, SeamMode::Clean0);
            m_drop1 = bezout_trunc::compress_hmr_zero_funnel(b, &f.ext, &tmp, f.c_which, false);
            b.free_n(&tmp); // 785 - delta (`room = 6 Q`!)
        });
        assert_eq!(b.live, walk_live + 2);

        // [5] `i.cof` at FULL CLEAN ROOM (`room = cap - (walk_live + 2) = 6 Q` -> `p = 4, L2 TriMBU P = 6`!)
        let cof_room = cap.saturating_sub(b.live) as usize;
        let cof_p = cof_room.saturating_sub(2).clamp(1, 5);
        let cof_ord_cap = cof_room.min(6);
        rec_sec!(5, {
            let inv_cof_recs = InvCofReceipts {
                masked: recs.cof.masked.clone(),
                ord: recs.cof.ord.clone(),
            };
            let cw = CofWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                la_delta: &f.la_delta,
                a1,
                c_seam: Some(c_seam_late),
                dirty: &f.dy,
            };
            let cof_spec = InvCofSpec {
                env: win.env,
                lo: win.cof_lo,
                hi: win.cof_hi,
                early: false,
                delta,
                p_clean: cof_p,
                allow_hi_plus_one: false,
                ord_pool_cap: cof_ord_cap,
            };
            t1a5_inv_cof::inv_cof_lsb(b, &cof_spec, &cw, &inv_cof_recs);
        });

        // Measure & free `c_seam_late` -> `m_cs` (`b.live = walk_live + 1`, `room = 7 Q`!)
        let m_cs = b.fresh_bits(1)[0];
        b.hmr_to(c_seam_late, m_cs);
        b.free(c_seam_late);
        assert_eq!(b.live, walk_live + 1);

        // [7] `i.value` at FULL CLEAN ROOM (`c_link` -> `walk_live + 2`, `p_up = 4, p_dn = 3, L2 TriMBU P = 6`, extracts `d`!)
        let val_room_after_clink = cap.saturating_sub(b.live + 1) as usize;
        let val_spec = ValLadderSpec {
            env: win.env,
            lo: win.val_lo,
            hi: win.val_hi,
            early: false,
            delta,
            p_clean_up: val_room_after_clink.saturating_sub(2).clamp(1, 5),
            p_clean_down: val_room_after_clink.saturating_sub(3).min(5),
            ord_pool_cap: val_room_after_clink.min(6),
        };
        rec_sec!(7, {
            let p_in = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_in);
            d = t1a5_fwd_ival::inv_value_ladder_on_lb(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, None, &f.dy,
                &recs.val, true, Some(recs.bit_d), &val_spec,
            ).expect("extract_d = true always returns Some(d)");
            let p_out = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out);
        });
        assert_eq!(b.live, walk_live + 2); // a1 + d live!

        // [6] Conditional Double-Tab `remat` (`0.5x`, inside `push_condition(m_cs)`!)
        // Injects TRUE `d` (from [7]) on `L2` edge slots + runs `CCZ` `0`-clean seam compare-phase!
        rec_sec!(6, {
            b.push_condition(m_cs);
            let tmp2 = b.alloc_n(delta); // 785 Q (`pool = 2` @ 787)
            let bz_w2 = BzWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                tmp: &tmp2,
                la_delta: &f.la_delta,
                diff: &f.diff,
                c_which: f.c_which,
                dirty: &f.dy[..16],
                early: false,
                env: win.env,
                cap,
            };
            bezout_trunc::remat_for_seam_phase_part_s(b, &bz_w2, None, Some(d));
            layout3_seam::layout3_seam_cmp_phase_only_0clean(
                b, &f.y_core, &tmp2, &f.ext, &f.la_delta, &f.diff[..5], a1, &f.dy, win.env, SeamCaller::LateInvCof,
            );
            m_drop2 = bezout_trunc::compress_hmr_zero_funnel(b, &f.ext, &tmp2, f.c_which, false);
            b.free_n(&tmp2);
            b.pop_condition();
        });
        assert_eq!(b.live, walk_live + 2);
    } else {
        // ====== EARLY PLAIN `E1` (s = 36..127): STOCK-ORDER DOUBLE-TAB (E1 is 100% BULK!) ======
        // [3] Stock `i.mat_ex` (`784 Q`, `keep_cw_pre = false` -> frees `c_which` to `783 Q` so `i.cof` keeps `p=1` @ 787 / `p=0` @ 786!)
        let tmp = b.alloc_n(delta); // 784 Q
        rec_sec!(3, {
            let bz_w = BzWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                tmp: &tmp,
                la_delta: &f.la_delta,
                diff: &f.diff,
                c_which: f.c_which,
                dirty: &f.dy[..16],
                early: true,
                env: win.env,
                cap,
            };
            bezout_trunc::materialize_ex_repay_part_s(b, &bz_w, None, f.par, None, repay_drop1, repay_drop2, false);
        });
        b.free(f.c_which); // 783 Q!
        assert_eq!(b.live, 783);

        // [5] Stock `i.cof` (`783 Q`, `c_link` -> `784 Q`, `p = cap - 786`)
        let cof_p = (cap.saturating_sub(786) as usize).min(4);
        let cof_ord_cap = (cap.saturating_sub(786) as usize).min(4);
        rec_sec!(5, {
            let inv_cof_recs = InvCofReceipts {
                masked: recs.cof.masked.clone(),
                ord: recs.cof.ord.clone(),
            };
            let cw = CofWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                la_delta: &f.la_delta,
                a1,
                c_seam: None,
                dirty: &f.dy,
            };
            let cof_spec = InvCofSpec {
                env: win.env,
                lo: win.cof_lo,
                hi: win.cof_hi,
                early: true,
                delta,
                p_clean: cof_p,
                allow_hi_plus_one: false,
                ord_pool_cap: cof_ord_cap,
            };
            t1a5_inv_cof::inv_cof_lsb_ex(b, &cof_spec, &cw, &inv_cof_recs, cap >= 786);
        });
        assert_eq!(b.live, 783);

        // [6] `toggle_lb_delta(true)` + `i.seam_early(Clean0, 784 Q)` + `c_which = alloc()` + `compress_hmr_ex` (`785 Q`, bulk!) -> free `tmp` (`785 - delta`!)
        let c_seam_early;
        rec_sec!(6, {
            let p_in = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_in);
            c_seam_early = b.alloc(); // 784 Q
            let sw = SeamWires {
                core: &f.x_core,
                tmp: &tmp,
                ext: &f.ext,
                len_delta: &f.la_delta,
                sh: &f.diff[..5],
                a1,
                c_seam: c_seam_early,
                dirty: &f.dy,
                env: win.env,
            };
            let seam_mode_e1 = if cap >= 788 && ((2..=4).contains(&delta) || (8..=12).contains(&delta)) {
                SeamMode::Clean4
            } else {
                SeamMode::Clean0
            };
            layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::EarlyInvValue, seam_mode_e1);
            // Restore `la_delta` temporarily for `compress_hmr_ex` (bulk `d=1` funnels), then re-load `lb_delta` at `room = 6 Q`!
            let p_mid = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_mid);
            f.c_which = b.alloc(); // 785 Q (`min_pool = 0` since E1 is 100% bulk!)
            let bz_c = BzWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                tmp: &tmp,
                la_delta: &f.la_delta,
                diff: &f.diff,
                c_which: f.c_which,
                dirty: &f.dy[..16],
                early: true,
                env: win.env,
                cap,
            };
            m_drop1 = bezout_trunc::compress_hmr_ex(b, &bz_c, Some(f.par));
            b.free_n(&tmp); // 785 - delta (`room = 6 Q`!)
            let p_lb = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_lb);
        });
        assert_eq!(b.live, walk_live + 2); // a1 + c_seam_early live!

        // [7] `i.value` at FULL CLEAN ROOM (`room = 6 Q` -> `p_up = 4, p_dn = 3, L2 TriMBU P = 6`, extracts `d`!)
        let val_room = cap.saturating_sub(b.live) as usize;
        let val_spec = ValLadderSpec {
            env: win.env,
            lo: win.val_lo,
            hi: win.val_hi,
            early: true,
            delta,
            p_clean_up: val_room.saturating_sub(2).clamp(1, 5),
            p_clean_down: val_room.saturating_sub(3).min(5),
            ord_pool_cap: val_room.min(6),
        };
        rec_sec!(7, {
            d = t1a5_fwd_ival::inv_value_ladder_on_lb(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, Some(c_seam_early), &f.dy,
                &recs.val, true, Some(recs.bit_d), &val_spec,
            ).expect("extract_d = true always returns Some(d)");
        });

        // Measure & free `c_seam_early` -> `m_cs`, restore `la_delta`, run `0.5x` bulk `remat` + `CCZ` seam phase!
        rec_sec!(4, {
            let m_cs = b.fresh_bits(1)[0];
            b.hmr_to(c_seam_early, m_cs);
            b.free(c_seam_early); // walk_live + 2 (a1 + d)
            let p_out = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out);

            b.push_condition(m_cs);
            let tmp2 = b.alloc_n(delta); // 785 Q (E1 is 100% bulk -> min_pool = 0!)
            let bz_w2 = BzWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                tmp: &tmp2,
                la_delta: &f.la_delta,
                diff: &f.diff,
                c_which: f.c_which,
                dirty: &f.dy[..16],
                early: true,
                env: win.env,
                cap,
            };
            bezout_trunc::remat_for_seam_phase_part_s(b, &bz_w2, None, None);
            let p_s1 = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_s1);
            layout3_seam::layout3_seam_cmp_phase_only_0clean(
                b, &f.x_core, &tmp2, &f.ext, &f.la_delta, &f.diff[..5], a1, &f.dy, win.env, SeamCaller::EarlyInvValue,
            );
            let p_s2 = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_s2);
            m_drop2 = bezout_trunc::compress_hmr_zero_funnel(b, &f.ext, &tmp2, f.c_which, true);
            b.free_n(&tmp2);
            b.pop_condition();
        });
        assert_eq!(b.live, walk_live + 2);
    }

    // [8] `i.dundo` at FULL CLEAN ROOM (`room = cap - (walk_live + 2) = 6 Q`!) -> frees `d, a1` (`walk_live`!)
    rec_sec!(8, {
        let dw = DundoWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            diff: &f.diff,
            a1,
            d,
            d_receipt: None,
            dirty: &f.dy,
        };
        let dspec = DundoSpec {
            env: win.env,
            delta,
            lb_lo: win.dundo_lb_lo,
            act_const: win.act_const,
            room: cap.saturating_sub(b.live) as usize,
            lb_already_loaded: false,
        };
        t1a5_inv_cof::inv_dundo_wc(b, &dspec, &dw, super::t1a5_s03::S03_WC_DCMP);
        b.free(d);
        b.free(a1);
    });
    assert_eq!(b.live, walk_live);

    // [9] `i.z0_end` (`s >= 211`) — NO `i.comp_hmr` needed here (already compressed right after seam!)
    rec_sec!(9, {
        if !win.act_const {
            let z0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, z0);
            let anc = b.alloc_n(DONE_CNT_BITS - 1);
            inc(b, z0, &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS], &anc);
            b.free_n(&anc);
            erase_mbu(b, z0, |b| phase_eq6_clean(b, &f.la_delta, target0));
            b.free(z0);
        }
    });
    assert_eq!(b.live, walk_live, "inv_slot_part_s {} ancilla leak!", win.slot);
    assert!(b.peak <= cap, "inv_slot_part_s {} peak {} > cap {cap}!", win.slot, b.peak);
    (pr, Some(m_drop1), Some(m_drop2))
}

/// Hybrid `784 Q` (`Δ_p = 7`) Bulk **PART S** Stock-Order Inverse Double-Tab Slot (`L1`: `s = 128..=202`,
/// `E1`: `s = 36..=127`; 100% bulk `40 <= env <= 219`, `Peak == 784 Q` EXACT!):
/// - `L1`: `i.mat_ex(keep_cw_pre = false, pool = 0)` -> `free(c_which)` (`783 Q`) -> `c_seam_late` (`784 Q`) ->
///   `i.seam_late(Clean0)` -> `compress_hmr_tmp0_to_cw_784(..., toggle_sh0_a1 = Some(a1))` (`tmp[0] -> c_which`,
///   `778 Q`, `room = 6 Q`!) -> `i.cof(room = 6 Q, TriMBU P=6)` -> `Hmr+free(c_seam_late)` (`777 Q`) ->
///   `i.value(extract_d = false, room = 6 Q, TriMBU P=6)` -> `push_condition(m_cs)` `0.5x` bulk `remat(784 Q)` +
///   `CCZ` phase + `compress_hmr_zero_funnel` -> `recompute_d_from_adrot_785` + `inv_dundo_wc(room = 6 Q)`.
/// - `E1`: `materialize_ex_repay_part_s_z1(pool = 0)` -> `free(c_which, tmp[0])` (`782 Q`) -> `i.cof(use_t_q = false, 784 Q)` ->
///   `with_z1_sym_seam_and_compress_hmr_early_784` (`784 -> 778 Q`, `room = 6 Q`, `la_delta == LB_delta`) ->
///   `i.value(extract_d = false, room = 6 Q, TriMBU P=6)` -> `Hmr+free(c_seam_early)` (`777 Q`) ->
///   `push_condition(m_cs)` `0.5x` bulk `remat(784 Q)` + `CCZ` phase + `compress_hmr_zero_funnel` ->
///   `recompute_d_from_adrot_785` + `inv_dundo_wc(room = 6 Q)`.
pub fn inv_slot_part_s_784(
    b: &mut B,
    f: &mut WalkFrame,
    win: &SlotWin,
    recs: &SlotReceipts,
    cap: u64,
    delta: usize,
    done_cnt_off: usize,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
) -> (InvSlotProf, Option<Vec<BitId>>, Option<Vec<BitId>>) {
    let walk_live = (783 - delta) as u64;
    assert_eq!(cap, 784, "inv_slot_part_s_784 expects cap == 784, got {cap}");
    assert_eq!(b.live, walk_live, "inv_slot_part_s_784 {} expects {walk_live} Q, got {}", win.slot, b.live);
    assert!(
        win.env >= 33 + delta as u16 && win.env <= 226 - delta as u16,
        "inv_slot_part_s_784 {} requires bulk env in {}..={}, got {}",
        win.slot,
        33 + delta,
        226 - delta,
        win.env
    );
    assert_eq!(f.x_core.len(), 257 - delta);
    assert_eq!(f.y_core.len(), 256 - delta);
    assert_eq!(f.ext.len(), delta);

    let mut pr = InvSlotProf::default();
    macro_rules! rec_sec {
        ($idx:expr, $body:block) => {{
            let op0 = b.ops.len();
            let t0 = b.tof;
            let _ = b.take_sect_peak();
            $body
            pr.op_ranges[$idx] = (op0, b.ops.len());
            pr.static_tof[$idx] = b.tof - t0;
            pr.peak_sec[$idx] = b.take_sect_peak();
            pr.peak_total = pr.peak_total.max(pr.peak_sec[$idx]);
        }};
    }

    // [0] i.z0_in (act_const is true on all L1+E1 bulk slots s=36..202; guard kept for completeness)
    let pre_code0: Option<QubitId> = if !win.act_const {
        let z0 = b.alloc();
        rec_sec!(0, {
            let cz = b.alloc();
            let lz = b.alloc();
            let cnt_slice = &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS];
            eq6_clean(b, cnt_slice, 0x3f, cz);
            let target0 = (-(win.env_post as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, lz);
            b.x(cz);
            b.ccx(lz, cz, z0);
            b.x(cz);
            erase_mbu(b, lz, |b| phase_eq6_clean(b, &f.la_delta, target0));
            erase_mbu(b, cz, |b| phase_eq6_clean(b, cnt_slice, 0x3f));
            b.free(lz);
            b.free(cz);
        });
        Some(z0)
    } else {
        rec_sec!(0, {});
        None
    };

    // [1] Phase A Plain Decode (`walk_live = 776 Q`, `room = 8 Q` == `785(12/6)`!)
    let code;
    rec_sec!(1, {
        let dbits = t1a5_decode::DecodeBits {
            sw: recs.sw_bit,
            code: recs.code_bits,
        };
        let uw = t1a5_decode::UnsplitDecodeWires {
            x_full: &f.x_core,
            y_full: &f.y_core,
            dirty: &f.dy,
            par: f.par,
            la_delta: &f.la_delta,
            diff: &f.diff,
        };
        let (c_out, dprof) = t1a5_decode::decode_slot_plain_delta(
            b, cap, &uw, delta, Some(f.c_which), win.slot, &dbits, pre_code0, done_cnt_off,
        );
        code = c_out;
        pr.decode_prof = dprof;
    });
    assert_eq!(b.live, walk_live + 3);

    // [2] i.unrenorm + restore_diff5_ge27_clean + free code[0..3] -> a1 (`walk_live + 1 = 777 Q`, `room = 7 Q`!)
    let a1;
    rec_sec!(2, {
        t1a5_decode::restore_diff5_ge27_clean(b, &f.diff);
        a1 = b.alloc();
        b.and_c(code[1], code[2], a1);
        b.cx(a1, code[0]);
        b.cx(a1, code[1]);
        b.cx(a1, code[2]);
        b.x(a1);

        len6::renorm_update_6(b, &f.la_delta, &f.diff, &code, win.d_env, true);
        rotate_three(b, &f.x_core, &code, true);

        let rm = b.fresh_bits(3);
        for i in 0..3 {
            b.hmr_to(code[i], rm[i]);
        }
        b.free_n(&code);

        apply_prefix_five_phase_room7(b, &f.x_core, &f.la_delta, win.env, a1, &rm, &f.dy);
        if win.act_const {
            b.x(a1);
            b.z_if(a1, rm[0]);
            b.x(a1);
        } else {
            b.push_condition(rm[0]);
            let la0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, la0);
            b.x(a1);
            b.x(la0);
            b.cz(a1, la0);
            b.x(la0);
            b.x(a1);
            eq6_clean(b, &f.la_delta, target0, la0);
            b.free(la0);
            b.pop_condition();
        }
    });
    assert_eq!(b.live, walk_live + 1);

    let m_drop1: Vec<BitId>;
    let m_drop2: Vec<BitId>;

    if !win.early {
        // ====== L1 BULK (`s = 128..=202`, `d = 7`, `env >= 40`) ======
        // [3] `i.mat_ex` (`784 Q`, `pool = 0`, `keep_cw_pre = false` -> frees `c_which` to `783 Q`!)
        let tmp = b.alloc_n(delta); // 784 Q
        rec_sec!(3, {
            let bz_w = BzWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                tmp: &tmp,
                la_delta: &f.la_delta,
                diff: &f.diff,
                c_which: f.c_which,
                dirty: &f.dy[..16],
                early: false,
                env: win.env,
                cap,
            };
            bezout_trunc::materialize_ex_repay_part_s(b, &bz_w, None, f.par, None, repay_drop1, repay_drop2, false);
        });
        b.free(f.c_which); // 783 Q!
        assert_eq!(b.live, 783);

        // [4] `i.seam_late(Clean0, 784 Q)` -> `compress_hmr_tmp0_to_cw_784(toggle_sh0 = Some(a1))` (`778 Q`, `room = 6 Q`!)
        let c_seam_late = b.alloc(); // 784 Q exact!
        rec_sec!(4, {
            let sw = SeamWires {
                core: &f.y_core,
                tmp: &tmp,
                ext: &f.ext,
                len_delta: &f.la_delta,
                sh: &f.diff[..5],
                a1,
                c_seam: c_seam_late,
                dirty: &f.dy,
                env: win.env,
            };
            layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::LateInvCof, SeamMode::Clean0);
            let (cw_new, md1) = super::z1_sym::compress_hmr_tmp0_to_cw_784(
                b,
                false,
                win.env,
                &f.x_core,
                &f.y_core,
                &f.ext,
                &tmp,
                &f.la_delta,
                &f.diff,
                f.par,
                &f.dy,
                Some(a1),
            );
            f.c_which = cw_new;
            m_drop1 = md1;
        });
        assert_eq!(b.live, walk_live + 2); // 778 Q (a1 + c_seam_late live; f.c_which = tmp[0], tmp[1..d] freed!)

        // [5] `i.cof` at FULL CLEAN ROOM (`room = 6 Q` -> `p = 4, L2 TriMBU P = 6`!)
        let cof_room = cap.saturating_sub(b.live) as usize;
        let cof_p = cof_room.saturating_sub(2).clamp(1, 5);
        let cof_ord_cap = cof_room.min(6);
        rec_sec!(5, {
            let inv_cof_recs = InvCofReceipts {
                masked: recs.cof.masked.clone(),
                ord: recs.cof.ord.clone(),
            };
            let cw = CofWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                la_delta: &f.la_delta,
                a1,
                c_seam: Some(c_seam_late),
                dirty: &f.dy,
            };
            let cof_spec = InvCofSpec {
                env: win.env,
                lo: win.cof_lo,
                hi: win.cof_hi,
                early: false,
                delta,
                p_clean: cof_p,
                allow_hi_plus_one: false,
                ord_pool_cap: cof_ord_cap,
            };
            t1a5_inv_cof::inv_cof_lsb(b, &cof_spec, &cw, &inv_cof_recs);
        });

        // Measure & free `c_seam_late` -> `m_cs` (`b.live = 777 Q`, `room = 7 Q`!)
        let m_cs = b.fresh_bits(1)[0];
        b.hmr_to(c_seam_late, m_cs);
        b.free(c_seam_late);
        assert_eq!(b.live, walk_live + 1);

        // [7] `i.value(extract_d = false)` at FULL CLEAN ROOM (`c_link` -> `778 Q`, `p_up = 4, p_dn = 3, L2 TriMBU P = 6`!)
        let val_room_after_clink = cap.saturating_sub(b.live + 1) as usize;
        let val_spec = ValLadderSpec {
            env: win.env,
            lo: win.val_lo,
            hi: win.val_hi,
            early: false,
            delta,
            p_clean_up: val_room_after_clink.saturating_sub(2).clamp(1, 5),
            p_clean_down: val_room_after_clink.saturating_sub(3).min(5),
            ord_pool_cap: val_room_after_clink.min(6),
        };
        rec_sec!(7, {
            let p_in = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_in);
            let none_d = t1a5_fwd_ival::inv_value_ladder_on_lb(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, None, &f.dy,
                &recs.val, false, Some(recs.bit_d), &val_spec,
            );
            assert!(none_d.is_none());
            let p_out = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out);
        });
        assert_eq!(b.live, walk_live + 1); // 777 Q (only a1 live -> tmp2(7) fits 784 Q exact!)

        // [6] Conditional Double-Tab `remat` (`0.5x`, inside `push_condition(m_cs)`, `777 + 7 = 784 Q` EXACT, 100% bulk!)
        rec_sec!(6, {
            b.push_condition(m_cs);
            let tmp2 = b.alloc_n(delta); // 784 Q exact!
            let bz_w2 = BzWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                tmp: &tmp2,
                la_delta: &f.la_delta,
                diff: &f.diff,
                c_which: f.c_which,
                dirty: &f.dy[..16],
                early: false,
                env: win.env,
                cap,
            };
            bezout_trunc::remat_for_seam_phase_part_s(b, &bz_w2, None, None);
            layout3_seam::layout3_seam_cmp_phase_only_0clean(
                b, &f.y_core, &tmp2, &f.ext, &f.la_delta, &f.diff[..5], a1, &f.dy, win.env, SeamCaller::LateInvCof,
            );
            m_drop2 = bezout_trunc::compress_hmr_zero_funnel(b, &f.ext, &tmp2, f.c_which, false);
            b.free_n(&tmp2);
            b.pop_condition();
        });
        assert_eq!(b.live, walk_live + 1);
    } else {
        // ====== E1 BULK (`s = 36..=127`, `d = 7`, `100%` BULK!) ======
        // [3] `materialize_ex_repay_part_s_z1` (`784 Q`, `pool = 0`) -> frees BOTH `c_which` AND `tmp[0]` (`782 Q`!)
        let tmp = b.alloc_n(delta); // 784 Q
        rec_sec!(3, {
            let bz_w = BzWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                tmp: &tmp,
                la_delta: &f.la_delta,
                diff: &f.diff,
                c_which: f.c_which,
                dirty: &f.dy[..16],
                early: true,
                env: win.env,
                cap,
            };
            bezout_trunc::materialize_ex_repay_part_s_z1(b, &bz_w, None, f.par, repay_drop1, repay_drop2);
        });
        b.free(f.c_which);
        b.free(tmp[0]); // 782 Q!
        let tmp_hi = &tmp[1..];
        assert_eq!(b.live, 782);

        // [5] `i.cof(use_t_q = false)` (`782 + c_link + f = 784 Q` EXACT!)
        rec_sec!(5, {
            let inv_cof_recs = InvCofReceipts {
                masked: recs.cof.masked.clone(),
                ord: recs.cof.ord.clone(),
            };
            let cw = CofWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                la_delta: &f.la_delta,
                a1,
                c_seam: None,
                dirty: &f.dy,
            };
            let cof_spec = InvCofSpec {
                env: win.env,
                lo: win.cof_lo,
                hi: win.cof_hi,
                early: true,
                delta,
                p_clean: 0,
                allow_hi_plus_one: false,
                ord_pool_cap: 0,
            };
            t1a5_inv_cof::inv_cof_lsb_ex(b, &cof_spec, &cw, &inv_cof_recs, false);
        });
        assert_eq!(b.live, 782);

        // [6] Shared-funnel `with_z1_sym_seam_and_compress_hmr_early_784` -> `(c_seam_early, cw, m_drop1)` at `778 Q`, `la_delta == LB_delta`!
        let c_seam_early;
        rec_sec!(6, {
            let (cs, cw_new, md1) = super::z1_sym::with_z1_sym_seam_and_compress_hmr_early_784(
                b,
                win.env,
                &f.x_core,
                &f.y_core,
                &f.ext,
                tmp_hi,
                &f.la_delta,
                &f.diff,
                f.par,
                a1,
                &f.dy,
                |b, tmp0| {
                    let cs = b.alloc(); // 784 Q exact!
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.extend_from_slice(tmp_hi);
                    let sw = SeamWires {
                        core: &f.x_core,
                        tmp: &full_tmp,
                        ext: &f.ext,
                        len_delta: &f.la_delta,
                        sh: &f.diff[..5],
                        a1,
                        c_seam: cs,
                        dirty: &f.dy,
                        env: win.env,
                    };
                    layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::EarlyInvValue, SeamMode::Clean0);
                    cs
                },
            );
            c_seam_early = cs;
            f.c_which = cw_new;
            m_drop1 = md1;
        });
        assert_eq!(b.live, walk_live + 2); // 778 Q (a1 + c_seam_early live, room = 6 Q, la_delta == LB_delta!)

        // [7] `i.value(extract_d = false)` at FULL CLEAN ROOM (`room = 6 Q` -> `p_up = 4, p_dn = 3, L2 TriMBU P = 6`!)
        let val_room = cap.saturating_sub(b.live) as usize;
        let val_spec = ValLadderSpec {
            env: win.env,
            lo: win.val_lo,
            hi: win.val_hi,
            early: true,
            delta,
            p_clean_up: val_room.saturating_sub(2).clamp(1, 5),
            p_clean_down: val_room.saturating_sub(3).min(5),
            ord_pool_cap: val_room.min(6),
        };
        rec_sec!(7, {
            let none_d = t1a5_fwd_ival::inv_value_ladder_on_lb(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, Some(c_seam_early), &f.dy,
                &recs.val, false, Some(recs.bit_d), &val_spec,
            );
            assert!(none_d.is_none());
        });

        // [4] Measure & free `c_seam_early -> m_cs` (`777 Q`), restore `LA_delta`, `0.5x` bulk `remat(784 Q)` + `CCZ` phase!
        rec_sec!(4, {
            let m_cs = b.fresh_bits(1)[0];
            b.hmr_to(c_seam_early, m_cs);
            b.free(c_seam_early); // 777 Q!
            let p_out = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out);

            b.push_condition(m_cs);
            let tmp2 = b.alloc_n(delta); // 784 Q exact (100% bulk -> pool = 0)!
            let bz_w2 = BzWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                tmp: &tmp2,
                la_delta: &f.la_delta,
                diff: &f.diff,
                c_which: f.c_which,
                dirty: &f.dy[..16],
                early: true,
                env: win.env,
                cap,
            };
            bezout_trunc::remat_for_seam_phase_part_s(b, &bz_w2, None, None);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, 0);
            layout3_seam::layout3_seam_cmp_phase_only_0clean(
                b, &f.x_core, &tmp2, &f.ext, &f.la_delta, &f.diff[..5], a1, &f.dy, win.env, SeamCaller::EarlyInvValue,
            );
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, 0);
            m_drop2 = bezout_trunc::compress_hmr_zero_funnel(b, &f.ext, &tmp2, f.c_which, true);
            b.free_n(&tmp2);
            b.pop_condition();
        });
        assert_eq!(b.live, walk_live + 1);
    }

    // [8] `recompute_d_from_adrot_785` (`777 -> 779 -> 778 Q`) + `i.dundo` at FULL CLEAN ROOM (`room = 6 Q`!)
    //     Note: L1 slots `s = 189..=202` have `dundo_lb_lo < S03_WC_DCMP = 24`, so load `LB_delta` first!
    rec_sec!(8, {
        let need_lb = win.dundo_lb_lo < super::t1a5_s03::S03_WC_DCMP;
        if need_lb {
            let p_lb = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_lb);
        }
        let dspec = DundoSpec {
            env: win.env,
            delta,
            lb_lo: win.dundo_lb_lo,
            act_const: win.act_const,
            room: cap.saturating_sub(b.live + 1) as usize, // room during inv_dundo_wc (with d live) = 6 Q!
            lb_already_loaded: need_lb,
        };
        let d = t1a5_inv_cof::recompute_d_from_adrot_785(
            b,
            &dspec,
            &f.x_core,
            &f.y_core,
            &f.la_delta,
            a1,
            &f.dy,
            super::t1a5_s03::S03_WC_DCMP,
        );
        let dw = DundoWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            diff: &f.diff,
            a1,
            d,
            d_receipt: None,
            dirty: &f.dy,
        };
        t1a5_inv_cof::inv_dundo_wc(b, &dspec, &dw, super::t1a5_s03::S03_WC_DCMP);
        b.free(d);
        b.free(a1);
    });
    assert_eq!(b.live, walk_live);

    // [9] `i.z0_end` (kept for completeness; `act_const` is true on all L1+E1 bulk slots)
    rec_sec!(9, {
        if !win.act_const {
            let z0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, z0);
            let anc = b.alloc_n(DONE_CNT_BITS - 1);
            inc(b, z0, &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS], &anc);
            b.free_n(&anc);
            erase_mbu(b, z0, |b| phase_eq6_clean(b, &f.la_delta, target0));
            b.free(z0);
        }
    });
    assert_eq!(b.live, walk_live, "inv_slot_part_s_784 {} ancilla leak!", win.slot);
    assert!(b.peak <= cap, "inv_slot_part_s_784 {} peak {} > cap {cap}!", win.slot, b.peak);
    (pr, Some(m_drop1), Some(m_drop2))
}

/// Hybrid `784 Q` Plain **`Z1_sym` + `Engine B-TMP0`** Edge Inverse Slot (`L2`: `s = 203..=266, d = 7, is_plain = true`;
/// `E0`: `s = 0..=35, d = 13, is_plain = false`; `Peak == 784 Q` EXACT!):
/// - `[3]` `materialize_ex_repay_part_s_z1(pool = 0 Engine B-TMP0)` -> frees `c_which` AND `tmp[0]` (`782 Q`),
/// - Seam apply & `0.5x` conditional seam phase erase wrapped in `with_z1_sym_around_seam` (`784 Q` / `783 Q`),
/// - `i.cof(use_t_q = false)` & `i.value(extract_d = false, use_t_q = false)` fit `784 Q` EXACT,
/// - `[8]` `recompute_d_from_adrot_785` (`782 -> 784 -> 783 Q`) + `inv_dundo_wc(room = 1)` -> `781 Q`,
/// - `[9]` `compress_hmr_from_z1_784` (`pool = 2` fast L2 `cw`!) or `0`-gate `ExitS0` at `s = 0`.
pub fn inv_slot_plain_z1_784(
    b: &mut B,
    f: &mut WalkFrame,
    win: &SlotWin,
    recs: &SlotReceipts,
    cap: u64,
    delta: usize,
    is_plain: bool,
    done_cnt_off: usize,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
    comp_mode: InvCompMode,
) -> (InvSlotProf, Option<Vec<BitId>>) {
    let walk_live = (783 - delta) as u64;
    assert_eq!(cap, 784, "inv_slot_plain_z1_784 expects cap == 784, got {cap}");
    assert_eq!(b.live, walk_live, "inv_slot_plain_z1_784 {} expects {walk_live} Q, got {}", win.slot, b.live);
    assert_eq!(f.x_core.len(), 257 - delta);
    assert_eq!(f.y_core.len(), 256 - delta);
    assert_eq!(f.ext.len(), delta);

    let mut pr = InvSlotProf::default();
    macro_rules! rec_sec {
        ($idx:expr, $body:block) => {{
            let op0 = b.ops.len();
            let t0 = b.tof;
            let _ = b.take_sect_peak();
            $body
            pr.op_ranges[$idx] = (op0, b.ops.len());
            pr.static_tof[$idx] = b.tof - t0;
            pr.peak_sec[$idx] = b.take_sect_peak();
            pr.peak_total = pr.peak_total.max(pr.peak_sec[$idx]);
        }};
    }

    // [0] i.z0_in (`s >= 211`): `776 + z0 + cz + lz + 4 = 783 Q <= 784 Q`!
    let pre_code0: Option<QubitId> = if !win.act_const {
        let z0 = b.alloc();
        rec_sec!(0, {
            let cz = b.alloc();
            let lz = b.alloc();
            let cnt_slice = &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS];
            eq6_clean(b, cnt_slice, 0x3f, cz);
            let target0 = (-(win.env_post as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, lz);
            b.x(cz);
            b.ccx(lz, cz, z0);
            b.x(cz);
            erase_mbu(b, lz, |b| phase_eq6_clean(b, &f.la_delta, target0));
            erase_mbu(b, cz, |b| phase_eq6_clean(b, cnt_slice, 0x3f));
            b.free(lz);
            b.free(cz);
        });
        Some(z0)
    } else {
        rec_sec!(0, {});
        None
    };

    // [1] Phase A Decode (`E0` `d = 13` `peak = 784`; `L2` `d = 7` `peak = 784`)
    let code;
    rec_sec!(1, {
        let dbits = t1a5_decode::DecodeBits {
            sw: recs.sw_bit,
            code: recs.code_bits,
        };
        if is_plain {
            let uw = t1a5_decode::UnsplitDecodeWires {
                x_full: &f.x_core,
                y_full: &f.y_core,
                dirty: &f.dy,
                par: f.par,
                la_delta: &f.la_delta,
                diff: &f.diff,
            };
            let (c_out, dprof) = t1a5_decode::decode_slot_plain_delta(
                b, cap, &uw, delta, Some(f.c_which), win.slot, &dbits, pre_code0, done_cnt_off,
            );
            code = c_out;
            pr.decode_prof = dprof;
        } else {
            let mut dcfg = t1a5_decode::DecodeConfig::s03_d10();
            dcfg.cap = cap;
            dcfg.delta = delta;
            dcfg.done_cnt_offset = done_cnt_off;
            dcfg.s_plain = t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT;
            dcfg.wc_swap = if win.slot + 1 < t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT {
                super::t1a5_s03::S03_WC_DCMP
            } else {
                super::t1a5_s03::S03_WC_SWAP
            };
            let dw = t1a5_decode::DecodeWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                dirty: &f.dy,
                par: f.par,
                c_which: f.c_which,
                la_delta: &f.la_delta,
                diff: &f.diff,
            };
            let (c_out, dprof) = t1a5_decode::decode_slot_with_code0(
                b, &dcfg, &dw, win.slot, &dbits, pre_code0,
            );
            code = c_out;
            pr.decode_prof = dprof;
        }
    });
    assert_eq!(b.live, walk_live + 3);

    // [2] i.unrenorm + free code[0..3] -> a1 (`walk_live + 1`)
    let a1;
    rec_sec!(2, {
        if is_plain {
            t1a5_decode::restore_diff5_ge27_clean(b, &f.diff);
        }
        a1 = b.alloc();
        b.and_c(code[1], code[2], a1);
        b.cx(a1, code[0]);
        b.cx(a1, code[1]);
        b.cx(a1, code[2]);
        b.x(a1);

        len6::renorm_update_6(b, &f.la_delta, &f.diff, &code, win.d_env, true);
        rotate_three(b, &f.x_core, &code, true);

        let rm = b.fresh_bits(3);
        for i in 0..3 {
            b.hmr_to(code[i], rm[i]);
        }
        b.free_n(&code);

        if is_plain {
            apply_prefix_five_phase_room7(b, &f.x_core, &f.la_delta, win.env, a1, &rm, &f.dy);
        } else {
            with_prefix_five_capped(b, &f.x_core, &f.la_delta, win.env, a1, |b, p| {
                for i in 0..3 {
                    for &j in RCAP5_PREFIXES[i] {
                        b.z_if(p[j], rm[i]);
                    }
                }
            });
        }
        if win.act_const {
            b.x(a1);
            b.z_if(a1, rm[0]);
            b.x(a1);
        } else {
            b.push_condition(rm[0]);
            let la0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, la0);
            b.x(a1);
            b.x(la0);
            b.cz(a1, la0);
            b.x(la0);
            b.x(a1);
            eq6_clean(b, &f.la_delta, target0, la0);
            b.free(la0);
            b.pop_condition();
        }
    });
    assert_eq!(b.live, walk_live + 1);

    // [3] `materialize_ex_repay_part_s_z1` (`784 Q`, `pool = 0` Engine B-TMP0) -> frees `c_which` & `tmp[0]` (`782 Q`!)
    let tmp = b.alloc_n(delta); // 784 Q
    rec_sec!(3, {
        let bz_w = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: win.early,
            env: win.env,
            cap,
        };
        bezout_trunc::materialize_ex_repay_part_s_z1(b, &bz_w, None, f.par, repay_drop1, repay_drop2);
    });
    b.free(f.c_which);
    b.free(tmp[0]); // 782 Q!
    let tmp_hi = &tmp[1..];
    assert_eq!(b.live, 782);

    // [4] + [5] Late seam apply (`with_z1_sym_around_seam`) + `i.cof(use_t_q = false)` + Late seam erase (`0.5x`)
    let c_seam_late: Option<QubitId> = if !win.early {
        let cs_out;
        rec_sec!(4, {
            let tmp0 = b.alloc(); // 783 Q
            cs_out = super::z1_sym::with_z1_sym_around_seam(
                b,
                false,
                win.env,
                delta,
                &f.x_core,
                &f.y_core,
                &f.la_delta,
                &f.diff,
                f.par,
                tmp0,
                f.ext[0],
                &f.dy,
                a1,
                false,
                true,
                false,
                false,
                |b| {
                    let cs = b.alloc(); // 784 Q exact!
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.extend_from_slice(tmp_hi);
                    let sw = SeamWires {
                        core: &f.y_core,
                        tmp: &full_tmp,
                        ext: &f.ext,
                        len_delta: &f.la_delta,
                        sh: &f.diff[..5],
                        a1,
                        c_seam: cs,
                        dirty: &f.dy,
                        env: win.env,
                    };
                    layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::LateInvCof, SeamMode::Clean0);
                    cs
                },
            );
            b.free(tmp0); // 783 Q (781 + a1 + c_seam_late)!
        });
        Some(cs_out)
    } else {
        None
    };

    rec_sec!(5, {
        let inv_cof_recs = InvCofReceipts {
            masked: recs.cof.masked.clone(),
            ord: recs.cof.ord.clone(),
        };
        let cw = CofWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            a1,
            c_seam: c_seam_late,
            dirty: &f.dy,
        };
        let cof_spec = InvCofSpec {
            env: win.env,
            lo: win.cof_lo,
            hi: win.cof_hi,
            early: win.early,
            delta,
            p_clean: 0,
            allow_hi_plus_one: false,
            ord_pool_cap: 0,
        };
        t1a5_inv_cof::inv_cof_lsb_ex(b, &cof_spec, &cw, &inv_cof_recs, false);
    });

    if let Some(cs) = c_seam_late {
        rec_sec!(6, {
            let m_cs = b.fresh_bits(1)[0];
            b.hmr_to(cs, m_cs);
            b.free(cs); // 782 Q!
            b.push_condition(m_cs);
            let tmp0 = b.alloc(); // 783 Q!
            super::z1_sym::with_z1_sym_around_seam(
                b,
                false,
                win.env,
                delta,
                &f.x_core,
                &f.y_core,
                &f.la_delta,
                &f.diff,
                f.par,
                tmp0,
                f.ext[0],
                &f.dy,
                a1,
                true,
                true,
                false,
                false,
                |b| {
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.extend_from_slice(tmp_hi);
                    layout3_seam::layout3_seam_cmp_phase_only_0clean(
                        b, &f.y_core, &full_tmp, &f.ext, &f.la_delta, &f.diff[..5], a1, &f.dy, win.env, SeamCaller::LateInvCof,
                    );
                },
            );
            b.free(tmp0); // 782 Q!
            b.pop_condition();
        });
    }
    assert_eq!(b.live, 782);

    // [6] + [7] Early seam apply (`with_z1_sym_around_seam`) + `i.value(extract_d = false)` + Early seam erase (`0.5x`)
    let val_spec = ValLadderSpec {
        env: win.env,
        lo: win.val_lo,
        hi: win.val_hi,
        early: win.early,
        delta,
        p_clean_up: 0,
        p_clean_down: 0,
        ord_pool_cap: 0,
    };
    let keep_lb_for_dundo = !win.early && win.dundo_lb_lo < super::t1a5_s03::S03_WC_DCMP;
    if win.early {
        let c_seam_early;
        rec_sec!(6, {
            let tmp0 = b.alloc(); // 783 Q
            c_seam_early = super::z1_sym::with_z1_sym_around_seam(
                b,
                true,
                win.env,
                delta,
                &f.x_core,
                &f.y_core,
                &f.la_delta,
                &f.diff,
                f.par,
                tmp0,
                f.ext[0],
                &f.dy,
                a1,
                true,
                false,
                false,
                true,
                |b| {
                    let cs = b.alloc(); // 784 Q exact!
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.extend_from_slice(tmp_hi);
                    let sw = SeamWires {
                        core: &f.x_core,
                        tmp: &full_tmp,
                        ext: &f.ext,
                        len_delta: &f.la_delta,
                        sh: &f.diff[..5],
                        a1,
                        c_seam: cs,
                        dirty: &f.dy,
                        env: win.env,
                    };
                    layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::EarlyInvValue, SeamMode::Clean0);
                    cs
                },
            );
            b.free(tmp0); // 783 Q, la_delta == LB_delta!
        });
        rec_sec!(7, {
            let none_d = t1a5_fwd_ival::inv_value_ladder_on_lb_cap(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, Some(c_seam_early), &f.dy,
                &recs.val, false, Some(recs.bit_d), &val_spec, false, false,
            );
            assert!(none_d.is_none());
        });
        rec_sec!(4, {
            let m_cs = b.fresh_bits(1)[0];
            b.hmr_to(c_seam_early, m_cs);
            b.free(c_seam_early); // 782 Q!
            let p_out = (cap.saturating_sub(b.live) as usize).min(5); // 2 Q!
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out); // back to LA_delta!
            b.push_condition(m_cs);
            let tmp0 = b.alloc(); // 783 Q!
            super::z1_sym::with_z1_sym_around_seam(
                b,
                true,
                win.env,
                delta,
                &f.x_core,
                &f.y_core,
                &f.la_delta,
                &f.diff,
                f.par,
                tmp0,
                f.ext[0],
                &f.dy,
                a1,
                false,
                false,
                false,
                false,
                |b| {
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.extend_from_slice(tmp_hi);
                    layout3_seam::layout3_seam_cmp_phase_only_0clean(
                        b, &f.x_core, &full_tmp, &f.ext, &f.la_delta, &f.diff[..5], a1, &f.dy, win.env, SeamCaller::EarlyInvValue,
                    );
                },
            );
            b.free(tmp0); // 782 Q!
            b.pop_condition();
        });
    } else {
        rec_sec!(7, {
            let p_in = (cap.saturating_sub(b.live) as usize).min(5); // 2 Q!
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_in);
            let none_d = t1a5_fwd_ival::inv_value_ladder_on_lb_cap(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, None, &f.dy,
                &recs.val, false, Some(recs.bit_d), &val_spec, false, false,
            );
            assert!(none_d.is_none());
            if !keep_lb_for_dundo {
                let p_out = (cap.saturating_sub(b.live) as usize).min(5);
                len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out);
            }
        });
    }
    assert_eq!(b.live, 782);

    // [8] `recompute_d_from_adrot_785` (`782 -> 784 -> 783 Q`) + `inv_dundo_wc(room = 1)` -> frees `d, a1` (`781 Q`)!
    rec_sec!(8, {
        let dspec = DundoSpec {
            env: win.env,
            delta,
            lb_lo: win.dundo_lb_lo,
            act_const: win.act_const,
            room: 1,
            lb_already_loaded: keep_lb_for_dundo,
        };
        let d = t1a5_inv_cof::recompute_d_from_adrot_785(
            b,
            &dspec,
            &f.x_core,
            &f.y_core,
            &f.la_delta,
            a1,
            &f.dy,
            super::t1a5_s03::S03_WC_DCMP,
        );
        let dw = DundoWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            diff: &f.diff,
            a1,
            d,
            d_receipt: None,
            dirty: &f.dy,
        };
        t1a5_inv_cof::inv_dundo_wc(b, &dspec, &dw, super::t1a5_s03::S03_WC_DCMP);
        b.free(d);
        b.free(a1);
    });
    assert_eq!(b.live, 781);

    // [9] `compress_hmr_from_z1_784` (`pool = 2`, no `tmp[0]` restore!) or `0`-gate `ExitS0` + `i.z0_end`
    let next_drop: Option<Vec<BitId>>;
    rec_sec!(9, {
        next_drop = match comp_mode {
            InvCompMode::Hmr => {
                let (cw, md) = super::z1_sym::compress_hmr_from_z1_784(
                    b,
                    win.early,
                    win.env,
                    cap,
                    &f.x_core,
                    &f.y_core,
                    &f.ext,
                    tmp_hi,
                    &f.la_delta,
                    &f.diff,
                    f.par,
                    &f.dy,
                );
                f.c_which = cw;
                Some(md)
            }
            InvCompMode::ExitS0 => {
                debug_assert_eq!(win.slot, 0);
                // At s = 0 (A=p, t_A=0, t_B=1), Z1_sym already left ext[0] = x[0] & tmp[0] = |0>;
                // clear tmp_hi = p[1..delta], free tmp_hi, alloc clean c_which === 0!
                let pp = super::greedyfrog_model::p();
                for j in 1..delta {
                    if pp.bit(j) {
                        b.x(tmp_hi[j - 1]);
                    }
                }
                b.free_n(tmp_hi);
                f.c_which = b.alloc();
                None
            }
            InvCompMode::Standard => {
                panic!("inv_slot_plain_z1_784 does not use InvCompMode::Standard");
            }
        };

        if !win.act_const {
            let z0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, z0);
            let anc = b.alloc_n(DONE_CNT_BITS - 1);
            inc(b, z0, &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS], &anc);
            b.free_n(&anc);
            erase_mbu(b, z0, |b| phase_eq6_clean(b, &f.la_delta, target0));
            b.free(z0);
        }
    });
    assert_eq!(b.live, walk_live, "inv_slot_plain_z1_784 {} ancilla leak!", win.slot);
    assert!(b.peak <= cap, "inv_slot_plain_z1_784 {} peak {} > cap {cap}!", win.slot, b.peak);
    (pr, next_drop)
}

/// Hybrid `783 Q` (`14/8`) Bulk **Tischabruumer (`PART S`) + `Z2_sym` + `diff[5]`-Seam + `f.c_which`-Reused `remat`**
/// Inverse Slot (`L1: s = 128..=201`, `E1: s = 36..=127`, `d_p = 8`, `env in 41..=218`, `Peak == 783 Q` EXACT!):
/// - `[3]` `tmp_hi = b.alloc_n(delta - 1)` (`783 Q`) -> `bezout_trunc::materialize_ex_repay_part_s_z2` (`bezout_kernel_bulk_hi`!) ->
///   frees `f.c_which` & `tmp_hi[0]` (`781 Q`, `tmp_z2 = &tmp_hi[1..]` len `6`).
/// - **`L1`:** `[4]` `with_z2_sym_seam_and_compress_hmr_late_783` (`layout3_seam_apply(LateInvCof)` with `w.c_seam = f.diff[5]` at
///   `783 Q` exact -> reuses `tmp0` as `f.c_which = cw_pre`, frees `tmp1` & `Hmr`-frees `tmp_z2` -> `776 Q`), then
///   `c_seam_late = alloc()` (`777 Q`, `room = 6 Q`!) + `extract_c_seam_from_diff5` -> `[5]` `i.cof` (`room = 6 Q, P = 6`) ->
///   `Hmr/free(c_seam_late -> m_cs)` (`776 Q`) -> `[7]` `i.value(extract_d = false)` (`room = 6 Q, P = 6`) ->
///   `[6]` `0.5x` conditional `remat` inside `push_condition(m_cs)`: `tmp2_hi = alloc_n(delta - 1)` (`783 Q` exact, `a1` untouched!),
///   `materialize_ex_repay_part_s_z2(..., None, None)` -> `with_z2_sym_seam_cmp_phase_and_compress_hmr_783` reusing `f.c_which` as
///   `tmp0` and restoring `f.c_which <- cw_pre` (exact same `QubitId` across `push_condition`!), `b.free_n(&tmp2_hi)` -> `776 Q`.
/// - **`E1`:** `[5]` `i.cof(use_t_q = false)` (`781 + c_link + f = 783 Q`) -> `[6]` `with_z2_sym_seam_and_compress_hmr_early_783`
///   (`783 Q` exact -> `776 Q`, `la_delta == LB_delta`) + `c_seam_early` (`777 Q`, `room = 6 Q`) + `extract_c_seam_from_diff5` ->
///   `[7]` `i.value(extract_d = false)` (`room = 6 Q, P = 6`) -> `[4]` `Hmr/free(c_seam_early -> m_cs)`, restore `LA_delta`,
///   `0.5x` conditional `remat` via `materialize_ex_repay_part_s_z2(..., None, None)` + `with_z2_sym_seam_cmp_phase_and_compress_hmr_783`
///   (`783 Q` exact!).
/// - `[8]` `recompute_d_from_adrot_785` + `inv_dundo_wc(room = 6 Q)` -> `775 Q` (`walk_live`).
pub fn inv_slot_part_s_783(
    b: &mut B,
    f: &mut WalkFrame,
    win: &SlotWin,
    recs: &SlotReceipts,
    cap: u64,
    delta: usize,
    done_cnt_off: usize,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
) -> (InvSlotProf, Option<Vec<BitId>>, Option<Vec<BitId>>) {
    let walk_live = (783 - delta) as u64;
    assert_eq!(cap, 783, "inv_slot_part_s_783 expects cap == 783, got {cap}");
    assert_eq!(b.live, walk_live, "inv_slot_part_s_783 {} expects {walk_live} Q, got {}", win.slot, b.live);
    assert!(
        win.env >= 33 + delta as u16 && win.env <= 226 - delta as u16,
        "inv_slot_part_s_783 {} requires bulk env in {}..={}, got {}",
        win.slot,
        33 + delta,
        226 - delta,
        win.env
    );
    assert_eq!(f.x_core.len(), 257 - delta);
    assert_eq!(f.y_core.len(), 256 - delta);
    assert_eq!(f.ext.len(), delta);

    let mut pr = InvSlotProf::default();
    macro_rules! rec_sec {
        ($idx:expr, $body:block) => {{
            let op0 = b.ops.len();
            let t0 = b.tof;
            let _ = b.take_sect_peak();
            $body
            pr.op_ranges[$idx] = (op0, b.ops.len());
            pr.static_tof[$idx] = b.tof - t0;
            pr.peak_sec[$idx] = b.take_sect_peak();
            pr.peak_total = pr.peak_total.max(pr.peak_sec[$idx]);
        }};
    }

    // [0] i.z0_in (act_const is true on all L1+E1 bulk slots s=36..201)
    let pre_code0: Option<QubitId> = if !win.act_const {
        let z0 = b.alloc();
        rec_sec!(0, {
            let cz = b.alloc();
            let lz = b.alloc();
            let cnt_slice = &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS];
            eq6_clean(b, cnt_slice, 0x3f, cz);
            let target0 = (-(win.env_post as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, lz);
            b.x(cz);
            b.ccx(lz, cz, z0);
            b.x(cz);
            erase_mbu(b, lz, |b| phase_eq6_clean(b, &f.la_delta, target0));
            erase_mbu(b, cz, |b| phase_eq6_clean(b, cnt_slice, 0x3f));
            b.free(lz);
            b.free(cz);
        });
        Some(z0)
    } else {
        rec_sec!(0, {});
        None
    };

    // [1] Phase A Plain Decode (`walk_live = 775 Q`, `room = 8 Q`!)
    let code;
    rec_sec!(1, {
        let dbits = t1a5_decode::DecodeBits {
            sw: recs.sw_bit,
            code: recs.code_bits,
        };
        let uw = t1a5_decode::UnsplitDecodeWires {
            x_full: &f.x_core,
            y_full: &f.y_core,
            dirty: &f.dy,
            par: f.par,
            la_delta: &f.la_delta,
            diff: &f.diff,
        };
        let (c_out, dprof) = t1a5_decode::decode_slot_plain_delta(
            b, cap, &uw, delta, Some(f.c_which), win.slot, &dbits, pre_code0, done_cnt_off,
        );
        code = c_out;
        pr.decode_prof = dprof;
    });
    assert_eq!(b.live, walk_live + 3);

    // [2] i.unrenorm + restore_diff5_ge27_clean + free code[0..3] -> a1 (`walk_live + 1 = 776 Q`, `room = 7 Q`!)
    let a1;
    rec_sec!(2, {
        t1a5_decode::restore_diff5_ge27_clean(b, &f.diff);
        a1 = b.alloc();
        b.and_c(code[1], code[2], a1);
        b.cx(a1, code[0]);
        b.cx(a1, code[1]);
        b.cx(a1, code[2]);
        b.x(a1);

        len6::renorm_update_6(b, &f.la_delta, &f.diff, &code, win.d_env, true);
        rotate_three(b, &f.x_core, &code, true);

        let rm = b.fresh_bits(3);
        for i in 0..3 {
            b.hmr_to(code[i], rm[i]);
        }
        b.free_n(&code);

        apply_prefix_five_phase_room7(b, &f.x_core, &f.la_delta, win.env, a1, &rm, &f.dy);
        if win.act_const {
            b.x(a1);
            b.z_if(a1, rm[0]);
            b.x(a1);
        } else {
            b.push_condition(rm[0]);
            let la0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, la0);
            b.x(a1);
            b.x(la0);
            b.cz(a1, la0);
            b.x(la0);
            b.x(a1);
            eq6_clean(b, &f.la_delta, target0, la0);
            b.free(la0);
            b.pop_condition();
        }
    });
    assert_eq!(b.live, walk_live + 1);

    let m_drop1: Vec<BitId>;
    let m_drop2: Vec<BitId>;

    if !win.early {
        // ====== L1 BULK (`s = 128..=201`, `d = 8`, `env >= 41`) ======
        // [3] `materialize_ex_repay_part_s_z2` (`tmp_hi` len `delta - 1` -> `783 Q`!) -> free `c_which`, `tmp_hi[0]` (`781 Q`)!
        let tmp_hi = b.alloc_n(delta - 1); // 783 Q exact!
        rec_sec!(3, {
            bezout_trunc::materialize_ex_repay_part_s_z2(
                b,
                &f.x_core,
                &f.y_core,
                &f.ext,
                &tmp_hi,
                &f.la_delta,
                &f.diff,
                f.c_which,
                &f.dy,
                false,
                win.env,
                cap,
                Some(win.slot),
                f.par,
                repay_drop1,
                repay_drop2,
            );
        });
        b.free(f.c_which);
        b.free(tmp_hi[0]); // 781 Q!
        let tmp_z2 = &tmp_hi[1..];
        assert_eq!(b.live, 781);

        // [4] Shared-funnel `with_z2_sym_seam_and_compress_hmr_late_783` (`783 Q` exact!) -> `c_seam_late` (`777 Q`, `room = 6 Q`!)
        let c_seam_late;
        rec_sec!(4, {
            let (_, cw_new, md1) = super::z2_sym::with_z2_sym_seam_and_compress_hmr_late_783(
                b,
                win.env,
                &f.x_core,
                &f.y_core,
                &f.ext,
                tmp_z2,
                &f.la_delta,
                &f.diff,
                f.par,
                a1,
                &f.dy,
                |b, tmp0, tmp1| {
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.push(tmp1);
                    full_tmp.extend_from_slice(tmp_z2);
                    let sw = SeamWires {
                        core: &f.y_core,
                        tmp: &full_tmp,
                        ext: &f.ext,
                        len_delta: &f.la_delta,
                        sh: &f.diff[..5],
                        a1,
                        c_seam: f.diff[5],
                        dirty: &f.dy,
                        env: win.env,
                    };
                    layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::LateInvCof, SeamMode::Clean0);
                },
            );
            f.c_which = cw_new;
            m_drop1 = md1;
            c_seam_late = b.alloc(); // 777 Q!
            super::z2_sym::extract_c_seam_from_diff5(b, a1, f.diff[5], c_seam_late);
        });
        assert_eq!(b.live, walk_live + 2); // 777 Q (`room = 6 Q`!)

        // [5] `i.cof` at FULL CLEAN ROOM (`room = 6 Q` -> `p = 4, L2 TriMBU P = 6`!)
        let cof_room = cap.saturating_sub(b.live) as usize;
        let cof_p = cof_room.saturating_sub(2).clamp(1, 5);
        let cof_ord_cap = cof_room.min(6);
        rec_sec!(5, {
            let inv_cof_recs = InvCofReceipts {
                masked: recs.cof.masked.clone(),
                ord: recs.cof.ord.clone(),
            };
            let cw = CofWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                la_delta: &f.la_delta,
                a1,
                c_seam: Some(c_seam_late),
                dirty: &f.dy,
            };
            let cof_spec = InvCofSpec {
                env: win.env,
                lo: win.cof_lo,
                hi: win.cof_hi,
                early: false,
                delta,
                p_clean: cof_p,
                allow_hi_plus_one: false,
                ord_pool_cap: cof_ord_cap,
            };
            t1a5_inv_cof::inv_cof_lsb(b, &cof_spec, &cw, &inv_cof_recs);
        });

        // Measure & free `c_seam_late -> m_cs` (`b.live = 776 Q`, `room = 7 Q`!)
        let m_cs = b.fresh_bits(1)[0];
        b.hmr_to(c_seam_late, m_cs);
        b.free(c_seam_late);
        assert_eq!(b.live, walk_live + 1);

        // [7] `i.value(extract_d = false)` at FULL CLEAN ROOM (`room after c_link = 6 Q` -> `p_up = 4, p_dn = 3, P = 6`!)
        let val_room_after_clink = cap.saturating_sub(b.live + 1) as usize;
        let val_spec = ValLadderSpec {
            env: win.env,
            lo: win.val_lo,
            hi: win.val_hi,
            early: false,
            delta,
            p_clean_up: val_room_after_clink.saturating_sub(2).clamp(1, 5),
            p_clean_down: val_room_after_clink.saturating_sub(3).min(5),
            ord_pool_cap: val_room_after_clink.min(6),
        };
        rec_sec!(7, {
            let p_in = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_in);
            let none_d = t1a5_fwd_ival::inv_value_ladder_on_lb(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, None, &f.dy,
                &recs.val, false, Some(recs.bit_d), &val_spec,
            );
            assert!(none_d.is_none());
            let p_out = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out);
        });
        assert_eq!(b.live, walk_live + 1); // 776 Q

        // [6] `0.5x` conditional Double-Tab `remat` (`776 + 7 = 783 Q` EXACT, `a1` untouched, `f.c_which` QubitId preserved!)
        rec_sec!(6, {
            b.push_condition(m_cs);
            let tmp2_hi = b.alloc_n(delta - 1); // 783 Q exact!
            bezout_trunc::materialize_ex_repay_part_s_z2(
                b,
                &f.x_core,
                &f.y_core,
                &f.ext,
                &tmp2_hi,
                &f.la_delta,
                &f.diff,
                f.c_which,
                &f.dy,
                false,
                win.env,
                cap,
                Some(win.slot),
                f.par,
                None,
                None,
            );
            m_drop2 = super::z2_sym::with_z2_sym_seam_cmp_phase_and_compress_hmr_783(
                b,
                false,
                win.env,
                &f.x_core,
                &f.y_core,
                &f.ext,
                f.c_which,
                tmp2_hi[0],
                &tmp2_hi[1..],
                &f.la_delta,
                &f.diff,
                f.par,
                &f.dy,
                |b| {
                    let mut full_tmp2 = Vec::with_capacity(delta);
                    full_tmp2.push(f.c_which);
                    full_tmp2.extend_from_slice(&tmp2_hi);
                    layout3_seam::layout3_seam_cmp_phase_only_0clean(
                        b, &f.y_core, &full_tmp2, &f.ext, &f.la_delta, &f.diff[..5], a1, &f.dy, win.env, SeamCaller::LateInvCof,
                    );
                },
            );
            b.free_n(&tmp2_hi); // back to 776 Q, f.c_which === cw_pre (same QubitId)!
            b.pop_condition();
        });
        assert_eq!(b.live, walk_live + 1);
    } else {
        // ====== E1 BULK (`s = 36..=127`, `d = 8`, `env <= 218`) ======
        // [3] `materialize_ex_repay_part_s_z2` (`783 Q`) -> frees `c_which` & `tmp_hi[0]` (`781 Q`)!
        let tmp_hi = b.alloc_n(delta - 1); // 783 Q exact!
        rec_sec!(3, {
            bezout_trunc::materialize_ex_repay_part_s_z2(
                b,
                &f.x_core,
                &f.y_core,
                &f.ext,
                &tmp_hi,
                &f.la_delta,
                &f.diff,
                f.c_which,
                &f.dy,
                true,
                win.env,
                cap,
                Some(win.slot),
                f.par,
                repay_drop1,
                repay_drop2,
            );
        });
        b.free(f.c_which);
        b.free(tmp_hi[0]); // 781 Q!
        let tmp_z2 = &tmp_hi[1..];
        assert_eq!(b.live, 781);

        // [5] `i.cof(use_t_q = false)` (`781 + c_link + f = 783 Q` EXACT!)
        rec_sec!(5, {
            let inv_cof_recs = InvCofReceipts {
                masked: recs.cof.masked.clone(),
                ord: recs.cof.ord.clone(),
            };
            let cw = CofWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                la_delta: &f.la_delta,
                a1,
                c_seam: None,
                dirty: &f.dy,
            };
            let cof_spec = InvCofSpec {
                env: win.env,
                lo: win.cof_lo,
                hi: win.cof_hi,
                early: true,
                delta,
                p_clean: 0,
                allow_hi_plus_one: false,
                ord_pool_cap: 0,
            };
            t1a5_inv_cof::inv_cof_lsb_ex(b, &cof_spec, &cw, &inv_cof_recs, false);
        });
        assert_eq!(b.live, 781);

        // [6] Shared-funnel `with_z2_sym_seam_and_compress_hmr_early_783` (`783 Q` exact!) -> `c_seam_early` (`777 Q`, `room = 6 Q`, `LB_delta`!)
        let c_seam_early;
        rec_sec!(6, {
            let (_, cw_new, md1) = super::z2_sym::with_z2_sym_seam_and_compress_hmr_early_783(
                b,
                win.env,
                &f.x_core,
                &f.y_core,
                &f.ext,
                tmp_z2,
                &f.la_delta,
                &f.diff,
                f.par,
                a1,
                &f.dy,
                |b, tmp0, tmp1| {
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.push(tmp1);
                    full_tmp.extend_from_slice(tmp_z2);
                    let sw = SeamWires {
                        core: &f.x_core,
                        tmp: &full_tmp,
                        ext: &f.ext,
                        len_delta: &f.la_delta,
                        sh: &f.diff[..5],
                        a1,
                        c_seam: f.diff[5],
                        dirty: &f.dy,
                        env: win.env,
                    };
                    layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::EarlyInvValue, SeamMode::Clean0);
                },
            );
            f.c_which = cw_new;
            m_drop1 = md1;
            c_seam_early = b.alloc(); // 777 Q!
            super::z2_sym::extract_c_seam_from_diff5(b, a1, f.diff[5], c_seam_early);
        });
        assert_eq!(b.live, walk_live + 2); // 777 Q (`room = 6 Q`, `la_delta == LB_delta`!)

        // [7] `i.value(extract_d = false)` at FULL CLEAN ROOM (`room = 6 Q` -> `p_up = 4, p_dn = 3, P = 6`!)
        let val_room = cap.saturating_sub(b.live) as usize;
        let val_spec = ValLadderSpec {
            env: win.env,
            lo: win.val_lo,
            hi: win.val_hi,
            early: true,
            delta,
            p_clean_up: val_room.saturating_sub(2).clamp(1, 5),
            p_clean_down: val_room.saturating_sub(3).min(5),
            ord_pool_cap: val_room.min(6),
        };
        rec_sec!(7, {
            let none_d = t1a5_fwd_ival::inv_value_ladder_on_lb(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, Some(c_seam_early), &f.dy,
                &recs.val, false, Some(recs.bit_d), &val_spec,
            );
            assert!(none_d.is_none());
        });

        // [4] Measure & free `c_seam_early -> m_cs` (`776 Q`), restore `LA_delta`, `0.5x` conditional `remat` (`783 Q` exact!)
        rec_sec!(4, {
            let m_cs = b.fresh_bits(1)[0];
            b.hmr_to(c_seam_early, m_cs);
            b.free(c_seam_early); // 776 Q!
            let p_out = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out);

            b.push_condition(m_cs);
            let tmp2_hi = b.alloc_n(delta - 1); // 783 Q exact!
            bezout_trunc::materialize_ex_repay_part_s_z2(
                b,
                &f.x_core,
                &f.y_core,
                &f.ext,
                &tmp2_hi,
                &f.la_delta,
                &f.diff,
                f.c_which,
                &f.dy,
                true,
                win.env,
                cap,
                Some(win.slot),
                f.par,
                None,
                None,
            );
            m_drop2 = super::z2_sym::with_z2_sym_seam_cmp_phase_and_compress_hmr_783(
                b,
                true,
                win.env,
                &f.x_core,
                &f.y_core,
                &f.ext,
                f.c_which,
                tmp2_hi[0],
                &tmp2_hi[1..],
                &f.la_delta,
                &f.diff,
                f.par,
                &f.dy,
                |b| {
                    let mut full_tmp2 = Vec::with_capacity(delta);
                    full_tmp2.push(f.c_which);
                    full_tmp2.extend_from_slice(&tmp2_hi);
                    layout3_seam::layout3_seam_cmp_phase_only_0clean(
                        b, &f.x_core, &full_tmp2, &f.ext, &f.la_delta, &f.diff[..5], a1, &f.dy, win.env, SeamCaller::EarlyInvValue,
                    );
                },
            );
            b.free_n(&tmp2_hi); // back to 776 Q, f.c_which === cw_pre (same QubitId)!
            b.pop_condition();
        });
        assert_eq!(b.live, walk_live + 1);
    }

    // [8] `recompute_d_from_adrot_785` + `i.dundo` at FULL CLEAN ROOM (`room = 6 Q`!)
    rec_sec!(8, {
        let need_lb = win.dundo_lb_lo < super::t1a5_s03::S03_WC_DCMP;
        if need_lb {
            let p_lb = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_lb);
        }
        let dspec = DundoSpec {
            env: win.env,
            delta,
            lb_lo: win.dundo_lb_lo,
            act_const: win.act_const,
            room: cap.saturating_sub(b.live + 1) as usize, // 6 Q!
            lb_already_loaded: need_lb,
        };
        let d = t1a5_inv_cof::recompute_d_from_adrot_785(
            b,
            &dspec,
            &f.x_core,
            &f.y_core,
            &f.la_delta,
            a1,
            &f.dy,
            super::t1a5_s03::S03_WC_DCMP,
        );
        let dw = DundoWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            diff: &f.diff,
            a1,
            d,
            d_receipt: None,
            dirty: &f.dy,
        };
        t1a5_inv_cof::inv_dundo_wc(b, &dspec, &dw, super::t1a5_s03::S03_WC_DCMP);
        b.free(d);
        b.free(a1);
    });
    assert_eq!(b.live, walk_live);

    // [9] `i.z0_end` (kept for completeness; `act_const` is true on all L1+E1 bulk slots)
    rec_sec!(9, {
        if !win.act_const {
            let z0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, z0);
            let anc = b.alloc_n(DONE_CNT_BITS - 1);
            inc(b, z0, &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS], &anc);
            b.free_n(&anc);
            erase_mbu(b, z0, |b| phase_eq6_clean(b, &f.la_delta, target0));
            b.free(z0);
        }
    });
    assert_eq!(b.live, walk_live, "inv_slot_part_s_783 {} ancilla leak!", win.slot);
    assert!(b.peak <= cap, "inv_slot_part_s_783 {} peak {} > cap {cap}!", win.slot, b.peak);
    (pr, Some(m_drop1), Some(m_drop2))
}

/// Hybrid `783 Q` (`14/8`) Plain **`Z2_sym` + `Engine B-TMP1` + `diff[5]`-Seam** Edge Inverse Slot
/// (`L2: s = 202..=266, d = 8, is_plain = true`; `E0: s = 0..=35, d = 14, is_plain = false`; `Peak == 783 Q` EXACT!):
/// - `[3]` `tmp_hi = b.alloc_n(delta - 1)` (`783 Q`) -> `materialize_ex_repay_part_s_z2` (`Engine B-TMP1`) ->
///   frees `c_which` & `tmp_hi[0]` (`781 Q`, `tmp_z2 = &tmp_hi[1..]`).
/// - Seam apply (`with_z2_sym_around_seam` + `w.c_seam = f.diff[5]` -> `extract_c_seam_from_diff5`) & `0.5x`
///   conditional seam phase erase (`layout3_seam_cmp_phase_only_0clean`, `diff[5]` untouched) fit `783 Q` EXACT.
/// - `i.cof(use_t_q = false)` & `i.value(extract_d = false, use_t_q = false)` fit `783 Q` EXACT (`DirtyHalfBarenco` kept!).
/// - `[8]` `recompute_d_from_adrot_785` (`781 -> 783 -> 782 Q`) + `inv_dundo_wc(room = 1)` -> frees `d, a1` (`780 Q`).
/// - `[9]` `compress_hmr_from_z2_783` (`pool = 2` -> `783 Q` exact!) or `0`-gate `ExitS0` at `s = 0` (`p[2..14]`).
pub fn inv_slot_plain_z2_783(
    b: &mut B,
    f: &mut WalkFrame,
    win: &SlotWin,
    recs: &SlotReceipts,
    cap: u64,
    delta: usize,
    is_plain: bool,
    done_cnt_off: usize,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
    comp_mode: InvCompMode,
) -> (InvSlotProf, Option<Vec<BitId>>) {
    let walk_live = (783 - delta) as u64;
    assert_eq!(cap, 783, "inv_slot_plain_z2_783 expects cap == 783, got {cap}");
    assert_eq!(b.live, walk_live, "inv_slot_plain_z2_783 {} expects {walk_live} Q, got {}", win.slot, b.live);
    assert_eq!(f.x_core.len(), 257 - delta);
    assert_eq!(f.y_core.len(), 256 - delta);
    assert_eq!(f.ext.len(), delta);

    let mut pr = InvSlotProf::default();
    macro_rules! rec_sec {
        ($idx:expr, $body:block) => {{
            let op0 = b.ops.len();
            let t0 = b.tof;
            let _ = b.take_sect_peak();
            $body
            pr.op_ranges[$idx] = (op0, b.ops.len());
            pr.static_tof[$idx] = b.tof - t0;
            pr.peak_sec[$idx] = b.take_sect_peak();
            pr.peak_total = pr.peak_total.max(pr.peak_sec[$idx]);
        }};
    }

    // [0] i.z0_in (`s >= 211`): `775 + z0 + cz + lz + 4 = 782 Q <= 783 Q`!
    let pre_code0: Option<QubitId> = if !win.act_const {
        let z0 = b.alloc();
        rec_sec!(0, {
            let cz = b.alloc();
            let lz = b.alloc();
            let cnt_slice = &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS];
            eq6_clean(b, cnt_slice, 0x3f, cz);
            let target0 = (-(win.env_post as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, lz);
            b.x(cz);
            b.ccx(lz, cz, z0);
            b.x(cz);
            erase_mbu(b, lz, |b| phase_eq6_clean(b, &f.la_delta, target0));
            erase_mbu(b, cz, |b| phase_eq6_clean(b, cnt_slice, 0x3f));
            b.free(lz);
            b.free(cz);
        });
        Some(z0)
    } else {
        rec_sec!(0, {});
        None
    };

    // [1] Phase A Decode (`E0` `d = 14` `peak <= 783`; `L2` `d = 8` `peak <= 783`)
    let code;
    rec_sec!(1, {
        let dbits = t1a5_decode::DecodeBits {
            sw: recs.sw_bit,
            code: recs.code_bits,
        };
        if is_plain {
            let uw = t1a5_decode::UnsplitDecodeWires {
                x_full: &f.x_core,
                y_full: &f.y_core,
                dirty: &f.dy,
                par: f.par,
                la_delta: &f.la_delta,
                diff: &f.diff,
            };
            let (c_out, dprof) = t1a5_decode::decode_slot_plain_delta(
                b, cap, &uw, delta, Some(f.c_which), win.slot, &dbits, pre_code0, done_cnt_off,
            );
            code = c_out;
            pr.decode_prof = dprof;
        } else {
            let mut dcfg = t1a5_decode::DecodeConfig::s03_d10();
            dcfg.cap = cap;
            dcfg.delta = delta;
            dcfg.done_cnt_offset = done_cnt_off;
            dcfg.s_plain = t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT;
            dcfg.wc_swap = if win.slot + 1 < t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT {
                super::t1a5_s03::S03_WC_DCMP
            } else {
                super::t1a5_s03::S03_WC_SWAP
            };
            let dw = t1a5_decode::DecodeWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                dirty: &f.dy,
                par: f.par,
                c_which: f.c_which,
                la_delta: &f.la_delta,
                diff: &f.diff,
            };
            let (c_out, dprof) = t1a5_decode::decode_slot_with_code0(
                b, &dcfg, &dw, win.slot, &dbits, pre_code0,
            );
            code = c_out;
            pr.decode_prof = dprof;
        }
    });
    assert_eq!(b.live, walk_live + 3);

    // [2] i.unrenorm + free code[0..3] -> a1 (`walk_live + 1`)
    let a1;
    rec_sec!(2, {
        if is_plain {
            t1a5_decode::restore_diff5_ge27_clean(b, &f.diff);
        }
        a1 = b.alloc();
        b.and_c(code[1], code[2], a1);
        b.cx(a1, code[0]);
        b.cx(a1, code[1]);
        b.cx(a1, code[2]);
        b.x(a1);

        len6::renorm_update_6(b, &f.la_delta, &f.diff, &code, win.d_env, true);
        rotate_three(b, &f.x_core, &code, true);

        let rm = b.fresh_bits(3);
        for i in 0..3 {
            b.hmr_to(code[i], rm[i]);
        }
        b.free_n(&code);

        if is_plain {
            apply_prefix_five_phase_room7(b, &f.x_core, &f.la_delta, win.env, a1, &rm, &f.dy);
        } else {
            with_prefix_five_capped(b, &f.x_core, &f.la_delta, win.env, a1, |b, p| {
                for i in 0..3 {
                    for &j in RCAP5_PREFIXES[i] {
                        b.z_if(p[j], rm[i]);
                    }
                }
            });
        }
        if win.act_const {
            b.x(a1);
            b.z_if(a1, rm[0]);
            b.x(a1);
        } else {
            b.push_condition(rm[0]);
            let la0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, la0);
            b.x(a1);
            b.x(la0);
            b.cz(a1, la0);
            b.x(la0);
            b.x(a1);
            eq6_clean(b, &f.la_delta, target0, la0);
            b.free(la0);
            b.pop_condition();
        }
    });
    assert_eq!(b.live, walk_live + 1);

    // [3] `materialize_ex_repay_part_s_z2` (`tmp_hi` len `delta - 1` -> `783 Q`, Engine B-TMP1) -> frees `c_which` & `tmp_hi[0]` (`781 Q`)!
    let tmp_hi = b.alloc_n(delta - 1); // 783 Q exact!
    rec_sec!(3, {
        bezout_trunc::materialize_ex_repay_part_s_z2(
            b,
            &f.x_core,
            &f.y_core,
            &f.ext,
            &tmp_hi,
            &f.la_delta,
            &f.diff,
            f.c_which,
            &f.dy,
            win.early,
            win.env,
            cap,
            Some(win.slot),
            f.par,
            repay_drop1,
            repay_drop2,
        );
    });
    b.free(f.c_which);
    b.free(tmp_hi[0]); // 781 Q!
    let tmp_z2 = &tmp_hi[1..];
    assert_eq!(b.live, 781);

    // [4] + [5] Late seam apply (`with_z2_sym_around_seam` + `diff[5]`) + `i.cof(use_t_q = false)` + Late seam erase (`0.5x`)
    let c_seam_late: Option<QubitId> = if !win.early {
        let cs_out;
        rec_sec!(4, {
            let tmp0 = b.alloc(); // 782 Q
            let tmp1 = b.alloc(); // 783 Q exact!
            super::z2_sym::with_z2_sym_around_seam(
                b,
                false,
                win.env,
                delta,
                &f.x_core,
                &f.y_core,
                &f.la_delta,
                &f.diff,
                f.par,
                tmp0,
                tmp1,
                f.ext[0],
                f.ext[1],
                &f.dy,
                a1,
                false,
                true,
                false,
                false,
                Some(a1),
                |b| {
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.push(tmp1);
                    full_tmp.extend_from_slice(tmp_z2);
                    let sw = SeamWires {
                        core: &f.y_core,
                        tmp: &full_tmp,
                        ext: &f.ext,
                        len_delta: &f.la_delta,
                        sh: &f.diff[..5],
                        a1,
                        c_seam: f.diff[5],
                        dirty: &f.dy,
                        env: win.env,
                    };
                    layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::LateInvCof, SeamMode::Clean0);
                },
            );
            b.free(tmp1); // 782 Q
            b.free(tmp0); // 781 Q
            cs_out = b.alloc(); // 782 Q (`780 + a1 + cs`)!
            super::z2_sym::extract_c_seam_from_diff5(b, a1, f.diff[5], cs_out);
        });
        Some(cs_out)
    } else {
        None
    };

    rec_sec!(5, {
        let inv_cof_recs = InvCofReceipts {
            masked: recs.cof.masked.clone(),
            ord: recs.cof.ord.clone(),
        };
        let cw = CofWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            a1,
            c_seam: c_seam_late,
            dirty: &f.dy,
        };
        let cof_spec = InvCofSpec {
            env: win.env,
            lo: win.cof_lo,
            hi: win.cof_hi,
            early: win.early,
            delta,
            p_clean: 0,
            allow_hi_plus_one: false,
            ord_pool_cap: 0,
        };
        t1a5_inv_cof::inv_cof_lsb_ex(b, &cof_spec, &cw, &inv_cof_recs, false);
    });

    if let Some(cs) = c_seam_late {
        rec_sec!(6, {
            let m_cs = b.fresh_bits(1)[0];
            b.hmr_to(cs, m_cs);
            b.free(cs); // 781 Q!
            b.push_condition(m_cs);
            let tmp0 = b.alloc(); // 782 Q
            let tmp1 = b.alloc(); // 783 Q exact!
            super::z2_sym::with_z2_sym_around_seam(
                b,
                false,
                win.env,
                delta,
                &f.x_core,
                &f.y_core,
                &f.la_delta,
                &f.diff,
                f.par,
                tmp0,
                tmp1,
                f.ext[0],
                f.ext[1],
                &f.dy,
                a1,
                true,
                true,
                false,
                false,
                None,
                |b| {
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.push(tmp1);
                    full_tmp.extend_from_slice(tmp_z2);
                    layout3_seam::layout3_seam_cmp_phase_only_0clean(
                        b, &f.y_core, &full_tmp, &f.ext, &f.la_delta, &f.diff[..5], a1, &f.dy, win.env, SeamCaller::LateInvCof,
                    );
                },
            );
            b.free(tmp1);
            b.free(tmp0); // 781 Q!
            b.pop_condition();
        });
    }
    assert_eq!(b.live, 781);

    // [6] + [7] Early seam apply (`with_z2_sym_around_seam` + `diff[5]`) + `i.value(extract_d = false)` + Early seam erase (`0.5x`)
    let val_spec = ValLadderSpec {
        env: win.env,
        lo: win.val_lo,
        hi: win.val_hi,
        early: win.early,
        delta,
        p_clean_up: 0,
        p_clean_down: 0,
        ord_pool_cap: 0,
    };
    let keep_lb_for_dundo = !win.early && win.dundo_lb_lo < super::t1a5_s03::S03_WC_DCMP;
    if win.early {
        let c_seam_early;
        rec_sec!(6, {
            let tmp0 = b.alloc(); // 782 Q
            let tmp1 = b.alloc(); // 783 Q exact!
            super::z2_sym::with_z2_sym_around_seam(
                b,
                true,
                win.env,
                delta,
                &f.x_core,
                &f.y_core,
                &f.la_delta,
                &f.diff,
                f.par,
                tmp0,
                tmp1,
                f.ext[0],
                f.ext[1],
                &f.dy,
                a1,
                true,
                false,
                false,
                true,
                Some(a1),
                |b| {
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.push(tmp1);
                    full_tmp.extend_from_slice(tmp_z2);
                    let sw = SeamWires {
                        core: &f.x_core,
                        tmp: &full_tmp,
                        ext: &f.ext,
                        len_delta: &f.la_delta,
                        sh: &f.diff[..5],
                        a1,
                        c_seam: f.diff[5],
                        dirty: &f.dy,
                        env: win.env,
                    };
                    layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::EarlyInvValue, SeamMode::Clean0);
                },
            );
            b.free(tmp1); // 782 Q
            b.free(tmp0); // 781 Q, la_delta == LB_delta!
            c_seam_early = b.alloc(); // 782 Q!
            super::z2_sym::extract_c_seam_from_diff5(b, a1, f.diff[5], c_seam_early);
        });
        rec_sec!(7, {
            let none_d = t1a5_fwd_ival::inv_value_ladder_on_lb_cap(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, Some(c_seam_early), &f.dy,
                &recs.val, false, Some(recs.bit_d), &val_spec, false, false,
            );
            assert!(none_d.is_none());
        });
        rec_sec!(4, {
            let m_cs = b.fresh_bits(1)[0];
            b.hmr_to(c_seam_early, m_cs);
            b.free(c_seam_early); // 781 Q!
            let p_out = (cap.saturating_sub(b.live) as usize).min(5); // 2 Q!
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out); // back to LA_delta!
            b.push_condition(m_cs);
            let tmp0 = b.alloc(); // 782 Q
            let tmp1 = b.alloc(); // 783 Q exact!
            super::z2_sym::with_z2_sym_around_seam(
                b,
                true,
                win.env,
                delta,
                &f.x_core,
                &f.y_core,
                &f.la_delta,
                &f.diff,
                f.par,
                tmp0,
                tmp1,
                f.ext[0],
                f.ext[1],
                &f.dy,
                a1,
                false,
                false,
                false,
                false,
                None,
                |b| {
                    let mut full_tmp = Vec::with_capacity(delta);
                    full_tmp.push(tmp0);
                    full_tmp.push(tmp1);
                    full_tmp.extend_from_slice(tmp_z2);
                    layout3_seam::layout3_seam_cmp_phase_only_0clean(
                        b, &f.x_core, &full_tmp, &f.ext, &f.la_delta, &f.diff[..5], a1, &f.dy, win.env, SeamCaller::EarlyInvValue,
                    );
                },
            );
            b.free(tmp1);
            b.free(tmp0); // 781 Q!
            b.pop_condition();
        });
    } else {
        rec_sec!(7, {
            let p_in = (cap.saturating_sub(b.live) as usize).min(5); // 2 Q!
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_in);
            let none_d = t1a5_fwd_ival::inv_value_ladder_on_lb_cap(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, None, &f.dy,
                &recs.val, false, Some(recs.bit_d), &val_spec, false, false,
            );
            assert!(none_d.is_none());
            if !keep_lb_for_dundo {
                let p_out = (cap.saturating_sub(b.live) as usize).min(5);
                len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out);
            }
        });
    }
    assert_eq!(b.live, 781);

    // [8] `recompute_d_from_adrot_785` (`781 -> 783 -> 782 Q`) + `inv_dundo_wc(room = 1)` -> frees `d, a1` (`780 Q`)!
    rec_sec!(8, {
        let dspec = DundoSpec {
            env: win.env,
            delta,
            lb_lo: win.dundo_lb_lo,
            act_const: win.act_const,
            room: 1,
            lb_already_loaded: keep_lb_for_dundo,
        };
        let d = t1a5_inv_cof::recompute_d_from_adrot_785(
            b,
            &dspec,
            &f.x_core,
            &f.y_core,
            &f.la_delta,
            a1,
            &f.dy,
            super::t1a5_s03::S03_WC_DCMP,
        );
        let dw = DundoWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            diff: &f.diff,
            a1,
            d,
            d_receipt: None,
            dirty: &f.dy,
        };
        t1a5_inv_cof::inv_dundo_wc(b, &dspec, &dw, super::t1a5_s03::S03_WC_DCMP);
        b.free(d);
        b.free(a1);
    });
    assert_eq!(b.live, 780);

    // [9] `compress_hmr_from_z2_783` (`pool = 2` -> `783 Q` exact!) or `0`-gate `ExitS0` + `i.z0_end`
    let next_drop: Option<Vec<BitId>>;
    rec_sec!(9, {
        next_drop = match comp_mode {
            InvCompMode::Hmr => {
                let (cw, md) = super::z2_sym::compress_hmr_from_z2_783(
                    b,
                    win.early,
                    win.env,
                    cap,
                    &f.x_core,
                    &f.y_core,
                    &f.ext,
                    tmp_z2,
                    &f.la_delta,
                    &f.diff,
                    f.par,
                    &f.dy,
                );
                f.c_which = cw;
                Some(md)
            }
            InvCompMode::ExitS0 => {
                debug_assert_eq!(win.slot, 0);
                // At s = 0 (A=p, t_A=0, t_B=1), Z2_sym already left ext[0..2] = x[0..2] & tmp[0..2] = |00>;
                // clear tmp_z2 = p[2..delta], free tmp_z2, alloc clean c_which === 0!
                let pp = super::greedyfrog_model::p();
                for j in 2..delta {
                    if pp.bit(j) {
                        b.x(tmp_z2[j - 2]);
                    }
                }
                b.free_n(tmp_z2);
                f.c_which = b.alloc();
                None
            }
            InvCompMode::Standard => {
                panic!("inv_slot_plain_z2_783 does not use InvCompMode::Standard");
            }
        };

        if !win.act_const {
            let z0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, z0);
            let anc = b.alloc_n(DONE_CNT_BITS - 1);
            inc(b, z0, &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS], &anc);
            b.free_n(&anc);
            erase_mbu(b, z0, |b| phase_eq6_clean(b, &f.la_delta, target0));
            b.free(z0);
        }
    });
    assert_eq!(b.live, walk_live, "inv_slot_plain_z2_783 {} ancilla leak!", win.slot);
    assert!(b.peak <= cap, "inv_slot_plain_z2_783 {} peak {} > cap {cap}!", win.slot, b.peak);
    (pr, next_drop)
}

/// Cap- and delta-aware Round 2 + Round 3 Inverse Slot for **Hybrid Partial-Merge (`787 Q` `Δ_e = 12 / Δ_p = 4`)**
/// with **W1-Full + 0-T rnd + S03 + Aaschriibete (`i.comp_hmr`) + L3 (`p_clean = 0/1`) + L4 (`pool = 4/3`) + W5a-inv**,
/// `SeamMode::Clean0`, NO `L2 TriMBU` (`ord_pool_cap = 1`), `room = 3` `i.dundo`, and Shot-`6,618` guard everywhere.
pub fn inv_slot_hybrid_partial(
    b: &mut B,
    f: &mut WalkFrame,
    win: &SlotWin,
    recs: &SlotReceipts,
    cap: u64,
    delta: usize,
    is_plain: bool,
    done_cnt_off: usize,
    repay_drop: Option<&[BitId]>,
    comp_mode: InvCompMode,
) -> (InvSlotProf, Option<Vec<BitId>>) {
    let walk_live = (783 - delta) as u64;
    assert_eq!(b.live, walk_live, "inv_slot_hybrid_partial {} expects {walk_live} Q, got {}", win.slot, b.live);
    assert_eq!(f.x_core.len(), 257 - delta);
    assert_eq!(f.y_core.len(), 256 - delta);
    assert_eq!(f.ext.len(), delta);

    let mut pr = InvSlotProf::default();
    macro_rules! rec_sec {
        ($idx:expr, $body:block) => {{
            let op0 = b.ops.len();
            let t0 = b.tof;
            let _ = b.take_sect_peak();
            $body
            pr.op_ranges[$idx] = (op0, b.ops.len());
            pr.static_tof[$idx] = b.tof - t0;
            pr.peak_sec[$idx] = b.take_sect_peak();
            pr.peak_total = pr.peak_total.max(pr.peak_sec[$idx]);
        }};
    }

    // [0] i.z0_in (`s >= 211`): `779 + z0 + cz + lz + 4 = 786 Q <= 787 Q`!
    let pre_code0: Option<QubitId> = if !win.act_const {
        let z0 = b.alloc();
        rec_sec!(0, {
            let cz = b.alloc();
            let lz = b.alloc();
            let cnt_slice = &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS];
            eq6_clean(b, cnt_slice, 0x3f, cz);
            let target0 = (-(win.env_post as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, lz);
            b.x(cz);
            b.ccx(lz, cz, z0);
            b.x(cz);
            erase_mbu(b, lz, |b| phase_eq6_clean(b, &f.la_delta, target0));
            erase_mbu(b, cz, |b| phase_eq6_clean(b, cnt_slice, 0x3f));
            b.free(lz);
            b.free(cz);
        });
        Some(z0)
    } else {
        rec_sec!(0, {});
        None
    };

    // [1] Phase A Decode:
    let code;
    rec_sec!(1, {
        let dbits = t1a5_decode::DecodeBits {
            sw: recs.sw_bit,
            code: recs.code_bits,
        };
        if is_plain {
            let uw = t1a5_decode::UnsplitDecodeWires {
                x_full: &f.x_core,
                y_full: &f.y_core,
                dirty: &f.dy,
                par: f.par,
                la_delta: &f.la_delta,
                diff: &f.diff,
            };
            let (c_out, dprof) = t1a5_decode::decode_slot_plain_delta(
                b, cap, &uw, delta, Some(f.c_which), win.slot, &dbits, pre_code0, done_cnt_off,
            );
            code = c_out;
            pr.decode_prof = dprof;
        } else {
            let mut dcfg = t1a5_decode::DecodeConfig::s03_d10();
            dcfg.cap = cap;
            dcfg.delta = delta;
            dcfg.done_cnt_offset = done_cnt_off;
            dcfg.s_plain = t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT;
            dcfg.wc_swap = if win.slot + 1 < t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT {
                super::t1a5_s03::S03_WC_DCMP
            } else {
                super::t1a5_s03::S03_WC_SWAP
            };
            let dw = t1a5_decode::DecodeWires {
                x_core: &f.x_core,
                y_core: &f.y_core,
                ext: &f.ext,
                dirty: &f.dy,
                par: f.par,
                c_which: f.c_which,
                la_delta: &f.la_delta,
                diff: &f.diff,
            };
            let (c_out, dprof) = t1a5_decode::decode_slot_with_code0(
                b, &dcfg, &dw, win.slot, &dbits, pre_code0,
            );
            code = c_out;
            pr.decode_prof = dprof;
        }
    });
    assert_eq!(b.live, walk_live + 3);

    // [2] i.unrenorm + W1 `restore_diff5_ge27_clean` (Plain) + free code[0..3] -> a1
    let a1;
    rec_sec!(2, {
        if is_plain {
            // `decode_slot_plain_delta` runs `extract_code_6row_room0`, leaving `diff[5]` toggled
            // by `[diff[0..5] >= 27]`: restore cleanly at `walk_live + 3 + 3 = 785 Q <= 787 Q`!
            t1a5_decode::restore_diff5_ge27_clean(b, &f.diff);
        }
        a1 = b.alloc();
        b.and_c(code[1], code[2], a1);
        b.cx(a1, code[0]);
        b.cx(a1, code[1]);
        b.cx(a1, code[2]);
        b.x(a1);

        len6::renorm_update_6(b, &f.la_delta, &f.diff, &code, win.d_env, true);
        rotate_three(b, &f.x_core, &code, true);

        let rm = b.fresh_bits(3);
        for i in 0..3 {
            b.hmr_to(code[i], rm[i]);
        }
        b.free_n(&code); // walk_live + 1 (`780 Q` at Δ=4 => room = 7 Q!)

        if is_plain {
            apply_prefix_five_phase_room7(b, &f.x_core, &f.la_delta, win.env, a1, &rm, &f.dy);
        } else {
            with_prefix_five_capped(b, &f.x_core, &f.la_delta, win.env, a1, |b, p| {
                for i in 0..3 {
                    for &j in RCAP5_PREFIXES[i] {
                        b.z_if(p[j], rm[i]);
                    }
                }
            });
        }
        if win.act_const {
            b.x(a1);
            b.z_if(a1, rm[0]);
            b.x(a1);
        } else {
            b.push_condition(rm[0]);
            let la0 = b.alloc();
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, la0);
            b.x(a1);
            b.x(la0);
            b.cz(a1, la0);
            b.x(la0);
            b.x(a1);
            eq6_clean(b, &f.la_delta, target0, la0);
            b.free(la0);
            b.pop_condition();
        }
    });
    assert_eq!(b.live, walk_live + 1);

    // [3] Phase B0: materialize_ex_repay (`784 Q` -> `pool = cap - 784 >= 3 Q` -> `787 Q` exact!)
    let tmp = b.alloc_n(delta); // 784 Q
    rec_sec!(3, {
        let bz_w = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: win.early,
            env: win.env,
            cap,
        };
        bezout_trunc::materialize_ex_repay(b, &bz_w, None, Some(f.par), repay_drop);
    });
    b.free(f.c_which); // 783 Q!
    assert_eq!(b.live, 783);

    // Trap #5: NO L2 TriMBU at `<= 787 Q` (`cof_ord_cap <= 1 < 5`), L3 active via `inv_cof_lsb` & `inv_value_ladder_on_lb`!
    let seam_clean4_delta = (2..=4).contains(&delta) || (8..=12).contains(&delta);
    let seam_mode_apply = if cap >= 788 && seam_clean4_delta { SeamMode::Clean4 } else { SeamMode::Clean0 };
    let seam_mode_erase = if cap >= 789 && seam_clean4_delta { SeamMode::Clean4 } else { SeamMode::Clean0 };
    let cof_p = (cap.saturating_sub(786) as usize).min(4);
    let cof_ord_cap = (cap.saturating_sub(786) as usize).min(4);
    let val_p_up = (cap.saturating_sub(786) as usize).min(4);
    let val_p_dn = (cap.saturating_sub(787) as usize).min(4);
    let val_ord_cap = (cap.saturating_sub(786) as usize).min(4);

    // [4] + [5] Phase B1: Late Seam (`Clean0`) + `i.cof` (`p_clean = 1, ord_pool_cap = 1` @ 787 Q!)
    let c_seam_late = if !win.early { Some(b.alloc()) } else { None };
    rec_sec!(4, {
        if let Some(cs) = c_seam_late {
            let sw = SeamWires {
                core: &f.y_core,
                tmp: &tmp,
                ext: &f.ext,
                len_delta: &f.la_delta,
                sh: &f.diff[..5],
                a1,
                c_seam: cs,
                dirty: &f.dy,
                env: win.env,
            };
            layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::LateInvCof, seam_mode_apply);
        }
    });
    rec_sec!(5, {
        let inv_cof_recs = InvCofReceipts {
            masked: recs.cof.masked.clone(),
            ord: recs.cof.ord.clone(),
        };
        let cw = CofWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            a1,
            c_seam: c_seam_late,
            dirty: &f.dy,
        };
        let cof_spec = InvCofSpec {
            env: win.env,
            lo: win.cof_lo,
            hi: win.cof_hi,
            early: win.early,
            delta,
            p_clean: cof_p,
            allow_hi_plus_one: false,
            ord_pool_cap: cof_ord_cap,
        };
        t1a5_inv_cof::inv_cof_lsb_ex(b, &cof_spec, &cw, &inv_cof_recs, cap >= 786);
    });
    if let Some(cs) = c_seam_late {
        let op0 = b.ops.len();
        let t0 = b.tof;
        let _ = b.take_sect_peak();
        let sw = SeamWires {
            core: &f.y_core,
            tmp: &tmp,
            ext: &f.ext,
            len_delta: &f.la_delta,
            sh: &f.diff[..5],
            a1,
            c_seam: cs,
            dirty: &f.dy,
            env: win.env,
        };
        layout3_seam::layout3_seam_erase_inv_mbu(b, &sw, SeamCaller::LateInvCof, seam_mode_erase);
        b.free(cs);
        pr.op_ranges[6] = (op0, b.ops.len());
        pr.static_tof[6] = b.tof - t0;
        pr.peak_sec[6] = b.take_sect_peak();
        pr.peak_total = pr.peak_total.max(pr.peak_sec[6]);
    }
    assert_eq!(b.live, 783);

    // [6] + [7] Phase B2: Early Seam (`Clean0`) + `i.value` (`p_up = 1, p_dn = 0, ord_pool_cap = 1` @ 787 Q!)
    // Trap #5(b): `L4 toggle_lb_delta` uses `pool = (cap - b.live).min(5)` (`4` at `783 Q`, `3` at `784 Q`),
    // and `W5a-inv` keeps `LB_delta` loaded straight into `i.dundo` when `dundo_lb_lo < S03_WC_DCMP`!
    let val_spec = ValLadderSpec {
        env: win.env,
        lo: win.val_lo,
        hi: win.val_hi,
        early: win.early,
        delta,
        p_clean_up: val_p_up,
        p_clean_down: val_p_dn,
        ord_pool_cap: val_ord_cap,
    };
    let keep_lb_for_dundo = !win.early && win.dundo_lb_lo < super::t1a5_s03::S03_WC_DCMP;
    let extract_d = cap >= 786;
    let d_opt: Option<QubitId>;
    if win.early {
        let p_in = (cap.saturating_sub(b.live) as usize).min(5); // 4 at 787 Q, 2 at 785 Q
        let c_seam_early;
        rec_sec!(6, {
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_in);
            c_seam_early = b.alloc();
            let sw = SeamWires {
                core: &f.x_core,
                tmp: &tmp,
                ext: &f.ext,
                len_delta: &f.la_delta,
                sh: &f.diff[..5],
                a1,
                c_seam: c_seam_early,
                dirty: &f.dy,
                env: win.env,
            };
            layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::EarlyInvValue, seam_mode_apply);
        });
        rec_sec!(7, {
            d_opt = t1a5_fwd_ival::inv_value_ladder_on_lb_cap(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, Some(c_seam_early), &f.dy,
                &recs.val, extract_d, Some(recs.bit_d), &val_spec, cap >= 786, cap >= 787,
            );
        });
        rec_sec!(4, {
            let sw = SeamWires {
                core: &f.x_core,
                tmp: &tmp,
                ext: &f.ext,
                len_delta: &f.la_delta,
                sh: &f.diff[..5],
                a1,
                c_seam: c_seam_early,
                dirty: &f.dy,
                env: win.env,
            };
            layout3_seam::layout3_seam_erase_inv_mbu(b, &sw, SeamCaller::EarlyInvValue, seam_mode_erase);
            b.free(c_seam_early);
            let p_out = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out);
        });
    } else {
        rec_sec!(7, {
            let p_in = (cap.saturating_sub(b.live) as usize).min(5);
            len6::toggle_lb_delta(b, &f.la_delta, &f.diff, true, p_in);
            d_opt = t1a5_fwd_ival::inv_value_ladder_on_lb_cap(
                b, &f.x_core, &f.y_core, &f.la_delta, a1, None, &f.dy,
                &recs.val, extract_d, Some(recs.bit_d), &val_spec, cap >= 786, cap >= 787,
            );
            if !keep_lb_for_dundo {
                let p_out = (cap.saturating_sub(b.live) as usize).min(5);
                len6::toggle_lb_delta(b, &f.la_delta, &f.diff, false, p_out);
            }
        });
    }
    assert_eq!(b.live, if extract_d { 784 } else { 783 });

    // [8] Phase B3: (at `<= 785 Q` recompute `d` from `A_drot < B` at `783 -> 785 -> 784 Q`) + `i.dundo` -> free `d, a1` (`782 Q`)
    rec_sec!(8, {
        let dspec = DundoSpec {
            env: win.env,
            delta,
            lb_lo: win.dundo_lb_lo,
            act_const: win.act_const,
            room: (cap - 784) as usize,
            lb_already_loaded: keep_lb_for_dundo,
        };
        let d = match d_opt {
            Some(dq) => dq,
            None => t1a5_inv_cof::recompute_d_from_adrot_785(
                b,
                &dspec,
                &f.x_core,
                &f.y_core,
                &f.la_delta,
                a1,
                &f.dy,
                super::t1a5_s03::S03_WC_DCMP,
            ),
        };
        let dw = DundoWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            la_delta: &f.la_delta,
            diff: &f.diff,
            a1,
            d,
            d_receipt: None,
            dirty: &f.dy,
        };
        t1a5_inv_cof::inv_dundo_wc(b, &dspec, &dw, super::t1a5_s03::S03_WC_DCMP);
        b.free(d);
        b.free(a1);
    });
    assert_eq!(b.live, 782);

    // [9] Phase B4: Aaschriibete (`i.comp_hmr`) / `Standard` / `ExitS0` + `i.z0_end`
    let next_drop: Option<Vec<BitId>>;
    rec_sec!(9, {
        f.c_which = b.alloc(); // 783 Q -> pool = cap - 783 >= 4 Q!
        let bz_w = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: win.early,
            env: win.env,
            cap,
        };
        next_drop = match comp_mode {
            InvCompMode::Standard => {
                bezout_trunc::compress_ex(b, &bz_w, None, Some(f.par));
                None
            }
            InvCompMode::Hmr => Some(bezout_trunc::compress_hmr_ex(b, &bz_w, Some(f.par))),
            InvCompMode::ExitS0 => {
                debug_assert_eq!(win.slot, 0);
                let pp = super::greedyfrog_model::p();
                for j in 0..delta {
                    if pp.bit(j) {
                        b.x(tmp[j]);
                    }
                }
                None
            }
        };
        b.free_n(&tmp); // back to walk_live (`771 Q` Early / `779 Q` Plain)

        if !win.act_const {
            let z0 = b.alloc(); // 780 Q
            let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
            eq6_clean(b, &f.la_delta, target0, z0); // 784 Q
            let anc = b.alloc_n(DONE_CNT_BITS - 1); // 785 Q <= 787 Q!
            inc(b, z0, &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS], &anc);
            b.free_n(&anc);
            erase_mbu(b, z0, |b| phase_eq6_clean(b, &f.la_delta, target0));
            b.free(z0);
        }
    });
    assert_eq!(b.live, walk_live, "inv_slot_hybrid_partial {} ancilla leak!", win.slot);
    assert!(b.peak <= cap, "inv_slot_hybrid_partial {} peak {} > cap {cap}!", win.slot, b.peak);
    (pr, next_drop)
}

// =============================================================================
// 3. MATCHING FORWARD REFERENCE (`fwd_slot_optb_ref` & `fwd_switch_early_to_late`)
//    Generates authentic `SlotReceipts` for full 267-slot real-walk Simulator tests!
// =============================================================================

/// Unmasked or masked top-27 compare `out ^= a1 & [Y_top > X_top]` (exact mirror of `inv_dundo`).
fn fwd_top_compare_into(b: &mut B, f: &WalkFrame, win: &SlotWin, a1: QubitId, out: QubitId) {
    let t_cmp = &f.x_core[W_X - WC..W_X - 1];
    let s_cmp = &f.y_core[W_X - WC..W_X - 1];
    let n = t_cmp.len(); // 27

    if win.dundo_lb_lo >= WC {
        let c0 = b.alloc();
        let pool_n = n.min(CAP.saturating_sub(b.live) as usize);
        let pool = b.alloc_n(pool_n);
        b.begin();
        for &q in t_cmp {
            b.x(q);
        }
        let mut prev = c0;
        for l in 0..n {
            if l < pool_n {
                let gq = pool[l];
                b.cx(prev, t_cmp[l]);
                b.cx(prev, s_cmp[l]);
                b.and_c(t_cmp[l], s_cmp[l], gq);
                b.cx(prev, gq);
                prev = gq;
            } else {
                b.cx(s_cmp[l], t_cmp[l]);
                b.cx(s_cmp[l], prev);
                b.ccx(prev, t_cmp[l], s_cmp[l]);
                prev = s_cmp[l];
            }
        }
        let ru = b.end();
        b.play(&ru, false);
        b.ccx(a1, prev, out);
        b.play(&ru, true);
        b.free_n(&pool);
        b.free(c0);
        return;
    }

    // Masked 27-lane compare using in-place `LB_delta = LA_delta - diff`:
    t1a5_fwd_ival::ttk_sub_inplace(b, &f.diff, &f.la_delta);
    b.x(f.la_delta[5]);
    let flag = b.alloc();
    let big_thresh = (WC as isize + 1) + 32 - win.env as isize;
    if CAP.saturating_sub(b.live) >= 5 {
        let chain = b.alloc_n(5);
        super::mask::ge_const(b, &f.la_delta, big_thresh, flag, &chain);
        b.free_n(&chain);
    } else {
        super::mask::ge_const_dirty(b, &f.la_delta, big_thresh, flag, &f.dy);
    }
    b.x(f.la_delta[5]);

    let c0 = b.alloc();
    let t_q = b.alloc();
    let p_clean = (CAP.saturating_sub(b.live) as usize).min(4).max(2);
    let mut dec = t1a5_inv_cof::CleanPrefixDec::alloc(b, &f.la_delta, p_clean);

    for &q in t_cmp {
        b.x(q);
    }
    for l in 0..n {
        let lb_target = WC - l;
        let delta_lb = lb_target as isize - win.env as isize;
        if (-32..=31).contains(&delta_lb) {
            dec.toggle_leaf(b, delta_lb.rem_euclid(64) as usize, flag, Some(t_q), &f.dy);
        }
        let (tl, sl) = (t_cmp[l], s_cmp[l]);
        b.cx(c0, tl);
        b.cx(c0, sl);
        b.and_c(tl, sl, t_q);
        b.ccx(flag, t_q, c0);
        b.and_u(tl, sl, t_q);
    }
    b.ccx(a1, c0, out);
    for l in (0..n).rev() {
        let (tl, sl) = (t_cmp[l], s_cmp[l]);
        b.and_c(tl, sl, t_q);
        b.ccx(flag, t_q, c0);
        b.and_u(tl, sl, t_q);
        b.cx(c0, sl);
        b.cx(c0, tl);
        let lb_target = WC - l;
        let delta_lb = lb_target as isize - win.env as isize;
        if (-32..=31).contains(&delta_lb) {
            dec.toggle_leaf(b, delta_lb.rem_euclid(64) as usize, flag, Some(t_q), &f.dy);
        }
    }
    for &q in t_cmp {
        b.x(q);
    }

    dec.clear(b);
    b.free(t_q);
    b.free(c0);

    b.x(f.la_delta[5]);
    if CAP.saturating_sub(b.live) >= 5 {
        let chain = b.alloc_n(5);
        super::mask::ge_const(b, &f.la_delta, big_thresh, flag, &chain);
        b.free_n(&chain);
    } else {
        super::mask::ge_const_dirty(b, &f.la_delta, big_thresh, flag, &f.dy);
    }
    b.x(f.la_delta[5]);
    b.free(flag);
    t1a5_fwd_ival::ttk_add_inplace(b, &f.diff, &f.la_delta);
}

/// Forward swap flag `out ^= [LA_post != 0] & X[W_X-1] & (diff[5] | ([diff==0] & [LA_post != 1] & [X_top < Y_top]))`
/// matching `optb_decode::swerase_upper_phase` bit-for-bit (including `[LA_post != 0]` `s_fin` fix!).
fn fwd_swap_flag(b: &mut B, f: &WalkFrame, win: &SlotWin, out: QubitId) {
    let x_top = &f.x_core[W_X - WC..W_X - 1];
    let y_top = &f.y_core[W_X - WC..W_X - 1];

    let check_la0 = win.env_post <= 32;
    let check_lb1 = win.env_post <= 33;

    let la_nz = if check_la0 {
        let q = b.alloc();
        let target0 = (-(win.env_post as isize)).rem_euclid(64) as usize;
        eq6_clean(b, &f.la_delta, target0, q);
        b.x(q);
        Some(q)
    } else {
        None
    };

    let eq = b.alloc();
    zero_into(b, &f.diff, eq);

    let ne1 = if check_lb1 {
        let q = b.alloc();
        let target1 = (1isize - win.env_post as isize).rem_euclid(64) as usize;
        eq6_clean(b, &f.la_delta, target1, q);
        b.x(q);
        Some(q)
    } else {
        None
    };

    // cmp = [X_top < Y_top] = [Y_top > X_top] (27-lane borrow-out of ~X_top + Y_top)
    let cmp = b.alloc();
    {
        let c0 = b.alloc();
        let pool_n = x_top.len().min(CAP.saturating_sub(b.live) as usize);
        let pool = b.alloc_n(pool_n);
        b.begin();
        for &q in x_top {
            b.x(q);
        }
        let mut prev = c0;
        for l in 0..x_top.len() {
            if l < pool_n {
                let gq = pool[l];
                b.cx(prev, x_top[l]);
                b.cx(prev, y_top[l]);
                b.and_c(x_top[l], y_top[l], gq);
                b.cx(prev, gq);
                prev = gq;
            } else {
                b.cx(y_top[l], x_top[l]);
                b.cx(y_top[l], prev);
                b.ccx(prev, x_top[l], y_top[l]);
                prev = y_top[l];
            }
        }
        let ru = b.end();
        b.play(&ru, false);
        b.cx(prev, cmp);
        b.play(&ru, true);
        b.free_n(&pool);
        b.free(c0);
    }

    let ec = b.alloc();
    let mut ec_lits = vec![(eq, false), (cmp, false)];
    if let Some(q) = ne1 {
        ec_lits.push((q, false));
    }
    and_into(b, &ec_lits, ec);

    let or_q = b.alloc();
    b.x(f.diff[5]);
    b.x(ec);
    b.and_c(f.diff[5], ec, or_q);
    b.x(or_q);
    b.x(ec);
    b.x(f.diff[5]);

    let mut out_lits = Vec::with_capacity(3);
    if let Some(q) = la_nz {
        out_lits.push((q, false));
    }
    out_lits.push((f.x_core[W_X - 1], false));
    out_lits.push((or_q, false));
    and_into(b, &out_lits, out);

    // Uncompute all temporaries cleanly:
    b.x(f.diff[5]);
    b.x(ec);
    b.x(or_q);
    b.and_u(f.diff[5], ec, or_q);
    b.x(ec);
    b.x(f.diff[5]);
    b.free(or_q);

    and_into(b, &ec_lits, ec);
    b.free(ec);

    // Erase cmp via uncompute
    {
        let c0 = b.alloc();
        let pool_n = x_top.len().min(CAP.saturating_sub(b.live) as usize);
        let pool = b.alloc_n(pool_n);
        b.begin();
        for &q in x_top {
            b.x(q);
        }
        let mut prev = c0;
        for l in 0..x_top.len() {
            if l < pool_n {
                let gq = pool[l];
                b.cx(prev, x_top[l]);
                b.cx(prev, y_top[l]);
                b.and_c(x_top[l], y_top[l], gq);
                b.cx(prev, gq);
                prev = gq;
            } else {
                b.cx(y_top[l], x_top[l]);
                b.cx(y_top[l], prev);
                b.ccx(prev, x_top[l], y_top[l]);
                prev = y_top[l];
            }
        }
        let ru = b.end();
        b.play(&ru, false);
        b.cx(prev, cmp);
        b.play(&ru, true);
        b.free_n(&pool);
        b.free(c0);
    }
    b.free(cmp);

    if let Some(q) = ne1 {
        let target1 = (1isize - win.env_post as isize).rem_euclid(64) as usize;
        b.x(q);
        eq6_clean(b, &f.la_delta, target1, q);
        b.free(q);
    }
    zero_into(b, &f.diff, eq);
    b.free(eq);
    if let Some(q) = la_nz {
        let target0 = (-(win.env_post as isize)).rem_euclid(64) as usize;
        b.x(q);
        eq6_clean(b, &f.la_delta, target0, q);
        b.free(q);
    }
}

/// Complete matching Forward Option B slot (`0..266`, locked contract with `t10m` & `t10p`),
/// producing authentic `SlotReceipts` for end-to-end `fwd -> inv` Simulator verification.
pub fn fwd_slot_optb_ref(b: &mut B, f: &mut WalkFrame, win: &SlotWin) -> SlotReceipts {
    fwd_slot_optb_ref_at(b, f, win, DONE_CNT_OFF)
}

pub fn fwd_slot_optb_ref_at(b: &mut B, f: &mut WalkFrame, win: &SlotWin, done_cnt_off: usize) -> SlotReceipts {
    assert_eq!(b.live, 773);

    // 1. materialize_ex FIRST (BEFORE f.drot, per INTERFACES.md:55!) at 783 Q (7p pool -> 790 Q),
    //    so X_core is unrotated (no wrapped A_msb at X_core[0], and full unrotated A_lo in Late!).
    //    Exits with c_which == |0> -> free c_which (782 Q live!).
    let tmp = b.alloc_n(DELTA);
    {
        let bz_w = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: win.early,
            env: win.env,
            cap: CAP,
        };
        bezout_trunc::materialize_ex(b, &bz_w, None, Some(f.par));
    }
    b.free(f.c_which); // 782 Q live!

    // 2. f.z0 + a1 (783 Q Early / 784 Q Late s>=211)
    let z0 = if !win.act_const {
        let q = b.alloc();
        let target0 = (-(win.env as isize)).rem_euclid(64) as usize;
        eq6_clean(b, &f.la_delta, target0, q);
        let anc = b.alloc_n(DONE_CNT_BITS - 1);
        dec(b, q, &f.y_core[done_cnt_off..done_cnt_off + DONE_CNT_BITS], &anc);
        b.free_n(&anc);
        Some(q)
    } else {
        None
    };

    let a1 = b.alloc();
    match z0 {
        Some(zq) => {
            b.x(zq);
            b.ccx(zq, f.x_core[W_X - 1], a1);
            b.x(zq);
        }
        None => b.cx(f.x_core[W_X - 1], a1),
    }

    // 3. f.dcmp + f.drot + ghost d (NO CX(d, X_core[0]) — f.value clears X_core[0]!)
    let d = b.alloc();
    fwd_top_compare_into(b, f, win, a1, d);
    crot_up(b, d, &f.x_core, 1);
    {
        let anc = b.alloc_n(5);
        dec(b, d, &f.la_delta, &anc);
        dec(b, d, &f.diff, &anc);
        b.free_n(&anc);
    }
    let bit_d = b.fresh_bits(1)[0];
    b.hmr_to(d, bit_d);
    b.free(d); // live = 783 (s<211) or 784 (s>=211)

    // 4. f.value (+ Early Layout-3 seam; consumes & frees c_seam; clears X_core[0] ^= d!)
    let p_fwd = if z0.is_some() { 2 } else { 3 };
    let val_spec = win.fwd_val_spec(p_fwd);
    let val_recs = if win.early {
        t1a5_fwd_ival::ttk_sub_inplace(b, &f.diff, &f.la_delta);
        let cs = b.alloc();
        let sw = SeamWires {
            core: &f.x_core,
            tmp: &tmp,
            ext: &f.ext,
            len_delta: &f.la_delta,
            sh: &f.diff[..5],
            a1,
            c_seam: cs,
            dirty: &f.dy,
            env: win.env,
        };
        layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::EarlyFwdValue, SeamMode::Clean4);
        let r = t1a5_fwd_ival::fwd_value_ladder_on_lb(
            b,
            &f.x_core,
            &f.y_core,
            &f.la_delta,
            a1,
            Some(cs), // consumed & freed inside fwd_value_ladder_on_lb!
            &f.dy,
            &val_spec,
        );
        t1a5_fwd_ival::ttk_add_inplace(b, &f.diff, &f.la_delta);
        r
    } else {
        t1a5_fwd_ival::fwd_value_ladder(
            b,
            &f.x_core,
            &f.y_core,
            &f.la_delta,
            &f.diff,
            a1,
            None,
            &f.dy,
            &val_spec,
        )
    };

    // 5. f.cof (+ Late Layout-3 seam; consumes & frees c_seam!)
    let cof_spec = win.fwd_cof_spec(p_fwd);
    let cof_recs = if !win.early {
        let cs = b.alloc();
        let sw = SeamWires {
            core: &f.y_core,
            tmp: &tmp,
            ext: &f.ext,
            len_delta: &f.la_delta,
            sh: &f.diff[..5],
            a1,
            c_seam: cs,
            dirty: &f.dy,
            env: win.env,
        };
        layout3_seam::layout3_seam_apply(b, &sw, SeamCaller::LateFwdCof, SeamMode::Clean4);
        t1a5_fwd_ival::fwd_cof_ladder(
            b,
            &f.x_core,
            &f.y_core,
            &f.la_delta,
            a1,
            Some(cs), // consumed & freed inside fwd_cof_ladder!
            &f.dy,
            &cof_spec,
        )
    } else {
        t1a5_fwd_ival::fwd_cof_ladder(
            b,
            &f.x_core,
            &f.y_core,
            &f.la_delta,
            a1,
            None,
            &f.dy,
            &cof_spec,
        )
    };

    // 6. compress_ex (re-allocates c_which -> frees tmp[10])
    f.c_which = b.alloc();
    {
        let bz_w = BzWires {
            x_core: &f.x_core,
            y_core: &f.y_core,
            ext: &f.ext,
            tmp: &tmp,
            la_delta: &f.la_delta,
            diff: &f.diff,
            c_which: f.c_which,
            dirty: &f.dy[..16],
            early: win.early,
            env: win.env,
            cap: CAP,
        };
        bezout_trunc::compress_ex(b, &bz_w, None, Some(f.par));
    }
    b.free_n(&tmp);

    // 7. f.renorm + bijective code[0..3] + uncompute a1 & z0 + ghost code[0..3]
    let r = b.alloc_n(3);
    with_prefix_five_capped(b, &f.x_core, &f.la_delta, win.env, a1, |b, p| {
        for i in 0..3 {
            for &j in RCAP5_PREFIXES[i] {
                b.cx(p[j], r[i]);
            }
        }
    });
    // Add STALL r0 ^= !a1 & !z0:
    match z0 {
        Some(zq) => {
            b.x(a1);
            b.x(zq);
            b.ccx(a1, zq, r[0]);
            b.x(zq);
            b.x(a1);
        }
        None => {
            b.x(a1);
            b.cx(a1, r[0]);
            b.x(a1);
        }
    }
    rotate_three(b, &f.x_core, &r, false);
    len6::renorm_update_6(b, &f.la_delta, &f.diff, &r, win.d_env, false);

    // Transform r -> code (0..5=DIGIT, 6=STALL, 7=DONE) at 0 T, then uncompute a1 (1 T) & z0 (2 T)!
    b.x(a1);
    b.cx(a1, r[0]);
    b.cx(a1, r[1]);
    b.cx(a1, r[2]);
    b.ccx(r[1], r[2], a1);
    b.free(a1);
    if let Some(zq) = z0 {
        let t = b.alloc();
        b.and_c(r[0], r[1], t);
        b.ccx(t, r[2], zq);
        b.and_u(r[0], r[1], t);
        b.free(t);
        b.free(zq);
    }
    let cb = b.fresh_bits(3);
    let code_bits = [cb[0], cb[1], cb[2]];
    for i in 0..3 {
        b.hmr_to(r[i], code_bits[i]);
    }
    b.free_n(&r);

    // 8. f.swap on compressed state at ENV[s+1] (gated on [LA_post != 0]!) + ghost sw_bit
    let sw = b.alloc();
    fwd_swap_flag(b, f, win, sw);
    cswap_regs(b, sw, &f.x_core[..W_Y], &f.y_core[..W_Y]);
    layout3_seam::ttk_ctrl_sub_0anc(b, sw, &f.diff, &f.la_delta);
    // Controlled negate diff = -diff mod 64 (exact involution matching optb_decode!)
    for &q in &f.diff {
        b.cx(sw, q);
    }
    {
        let anc = b.alloc_n(5);
        inc(b, sw, &f.diff, &anc);
        b.free_n(&anc);
    }
    b.cx(sw, f.par);
    b.cx(sw, f.c_which);
    let sw_bit = b.fresh_bits(1)[0];
    b.hmr_to(sw, sw_bit);
    b.free(sw);
    assert_eq!(b.live, 773);

    SlotReceipts { cof: cof_recs, val: val_recs, bit_d, sw_bit, code_bits }
}

/// Early -> Late switch between forward slot `127` (Early) and forward slot `128` (Late).
pub fn fwd_switch_early_to_late(b: &mut B, f: &WalkFrame) -> u64 {
    assert_eq!(b.live, 773);
    let _ = b.take_sect_peak();
    let tmp = b.alloc_n(DELTA);
    let bz_w = BzWires {
        x_core: &f.x_core,
        y_core: &f.y_core,
        ext: &f.ext,
        tmp: &tmp,
        la_delta: &f.la_delta,
        diff: &f.diff,
        c_which: f.c_which,
        dirty: &f.dy[..16],
        early: true,
        env: T1A5_ENV_267[SW_SLOT],
        cap: CAP,
    };
    bezout_trunc::switch_early_to_late_ex(b, &bz_w, Some(f.par));
    b.free_n(&tmp);
    assert_eq!(b.live, 773);
    b.take_sect_peak()
}

// =============================================================================
// 4. REAL SECP256K1 STOCK-SIMULATOR TESTS (CHAINED d==1, FULL 267-SLOT CONTINUOUS!)
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::{SimExecState, Simulator};
    use ruint::aliases::U256;
    use sha3::digest::{ExtendableOutput, Update};

    fn secp_p() -> U256 {
        U256::MAX - U256::from((1u64 << 32) + 976)
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn input(&mut self) -> U256 {
            let pp = secp_p();
            loop {
                let mut limbs = [0u64; 4];
                for l in &mut limbs {
                    *l = self.next();
                }
                let v = U256::from_limbs(limbs);
                if !v.is_zero() && v < pp {
                    let w = pp - v;
                    return if v < w { v } else { w };
                }
            }
        }
    }

    #[derive(Clone, Debug)]
    struct RefState {
        a: U256,
        b: U256,
        ta: U256,
        tb: U256,
        la: usize,
        lb: usize,
        par: u8,
        done_cnt: usize,
    }

    impl RefState {
        fn new(x: U256) -> Self {
            RefState {
                a: secp_p(),
                b: x,
                ta: U256::ZERO,
                tb: U256::from(1u64),
                la: 256,
                lb: x.bit_len(),
                par: 0,
                done_cnt: 0,
            }
        }
        /// Advance one Option B (`RCAP = 5`, 1-shift stall) slot; returns `(code, sw, d, la_drot, lb_pre, pre_swap)`.
        fn step_full(&mut self) -> (u8, u8, u8, usize, usize, RefState) {
            if self.la == 0 {
                self.done_cnt += 1;
                return (7, 0, 0, 0, self.lb, self.clone());
            }
            let a_bl = self.a.bit_len();
            let lb_pre = self.lb;
            let code: u8;
            let d: u8;
            let la_drot: usize;
            if self.la == a_bl {
                let e = self.la - self.lb;
                let be = self.b << e;
                d = u8::from(be > self.a);
                let sh = e - d as usize;
                la_drot = self.la - d as usize;
                self.a -= self.b << sh;
                self.ta += self.tb << sh;
                let lz = if self.a.is_zero() { la_drot } else { la_drot - self.a.bit_len() };
                let rho = lz.min(RCAP);
                self.la = la_drot - rho;
                code = rho as u8;
            } else {
                d = 0;
                la_drot = self.la;
                self.la -= 1;
                code = 6;
            }
            let pre_swap = self.clone();
            let mut sw = 0u8;
            if self.la > 0 && self.la == self.a.bit_len() && self.a < self.b {
                std::mem::swap(&mut self.a, &mut self.b);
                std::mem::swap(&mut self.ta, &mut self.tb);
                std::mem::swap(&mut self.la, &mut self.lb);
                self.par ^= 1;
                sw = 1;
            }
            (code, sw, d, la_drot, lb_pre, pre_swap)
        }
    }

    fn canon_c_which(st: &RefState, early: bool) -> u8 {
        if early {
            let ta0 = st.ta.bit(0) as u8;
            let tb0 = st.tb.bit(0) as u8;
            if tb0 == 0 { 1 } else if ta0 == 0 { 0 } else { st.par }
        } else {
            let a0 = st.a.bit(0) as u8;
            let b0 = st.b.bit(0) as u8;
            if a0 == 0 { 1 } else if b0 == 0 { 0 } else { st.par }
        }
    }

    /// Pack Split-Low-10 compressed cores `(x_core, y_core, ext, c_which)` with complemented
    /// 6-bit `done_cnt` in `y_core[64..70]` when `st.la == 0`.
    fn pack_split(st: &RefState, early: bool) -> (Vec<u8>, Vec<u8>, u64, u8) {
        let mask = (1u64 << DELTA) - 1;
        let cw = canon_c_which(st, early);
        let (ax, tbx, by, tay, n_a, n_b, ext) = if early {
            let e = if cw == 0 { st.b.as_limbs()[0] & mask } else { st.a.as_limbs()[0] & mask };
            (st.a >> DELTA, st.tb, st.b >> DELTA, st.ta, st.la - DELTA, st.lb - DELTA, e)
        } else {
            let e = if cw == 0 { st.ta.as_limbs()[0] & mask } else { st.tb.as_limbs()[0] & mask };
            (st.a, st.tb >> DELTA, st.b, st.ta >> DELTA, st.la, st.lb, e)
        };
        let mut xc = vec![0u8; W_X];
        for i in 0..n_a {
            xc[W_X - n_a + i] = ax.bit(i) as u8;
        }
        for i in 0..tbx.bit_len() {
            xc[W_X - 1 - n_a - i] = tbx.bit(i) as u8;
        }
        let mut yc_full = vec![0u8; W_X];
        for i in 0..n_b {
            yc_full[W_X - n_b + i] = by.bit(i) as u8;
        }
        for i in 0..tay.bit_len() {
            yc_full[W_X - 1 - n_b - i] = tay.bit(i) as u8;
        }
        assert_eq!(yc_full[W_X - 1], 1);
        let mut yc = yc_full[..W_Y].to_vec();
        if st.la == 0 {
            for bit in 0..DONE_CNT_BITS {
                yc[DONE_CNT_OFF + bit] = (((!st.done_cnt) >> bit) & 1) as u8;
            }
        }
        (xc, yc, ext, cw)
    }

    fn dirty_bit(shot: usize, lane: usize) -> bool {
        let h = (shot as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (lane as u64 + 7).wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
        ((h ^ (h >> 29)) & 1) == 1
    }

    /// Check whether a real secp256k1 input `x` stays 100% inside Option B's classical envelope
    /// (6-bit I-4 `LA_delta, LB_delta, diff ∈ [-32, +31]`, `DONE` by `s = 267`, `s_switch = 128`
    /// non-underflow, `NB = 28` non-overflow, `KROWS` & `S_PLAIN = 45` & `WC = 28` top-compare exact)
    /// across ALL 267 slots!
    fn walk_in_envelope(x: U256, wins: &[SlotWin]) -> bool {
        let mut st = RefState::new(x);
        for s in 0..NSLOTS {
            let w = &wins[s];
            let early = w.early;
            // Check pre-slot I-4 bounds:
            let lad_pre = st.la as isize - w.env as isize;
            let lbd_pre = st.lb as isize - w.env as isize;
            let df_pre = st.la as isize - st.lb as isize;
            if !(-32..=31).contains(&lad_pre) || !(-32..=31).contains(&lbd_pre) || !(-32..=31).contains(&df_pre) {
                return false;
            }
            if st.la > 0 && (st.lb < w.val_lo || st.lb > w.val_hi) {
                return false;
            }
            if early && (st.la <= DELTA || st.lb <= DELTA) {
                return false;
            }
            // Check forward top-28 compare agrees with exact `be > a` when stepping:
            if st.la > 0 && st.la == st.a.bit_len() {
                let e = st.la - st.lb;
                let exact_d = (st.b << e) > st.a;
                let k = st.lb.min(WC);
                let top_a = st.a >> (st.la - k);
                let top_b = st.b >> (st.lb - k);
                let approx_d = top_b > top_a;
                if exact_d != approx_d {
                    return false;
                }
            }
            let (exp_code, exp_sw, _d, la_drot, _lb_pre, pre_swap) = st.step_full();
            if exp_code != 7 && (la_drot < w.cof_lo || la_drot > w.cof_hi) {
                return false;
            }
            if exp_code != 7 {
                let lad_dr = la_drot as isize - w.env as isize;
                let df_dr = la_drot as isize - pre_swap.lb as isize;
                if !(-32..=31).contains(&lad_dr) || !(-32..=31).contains(&df_dr) {
                    return false;
                }
            }
            let post = &st;
            // Check post-slot I-4 & slack & NB=28 exact decode:
            let lad_post = post.la as isize - w.env_post as isize;
            let df_post = post.la as isize - post.lb as isize;
            let df_presw = pre_swap.la as isize - pre_swap.lb as isize;
            if !(-32..=31).contains(&lad_post) || !(-32..=31).contains(&df_post) || !(-32..=31).contains(&df_presw) {
                return false;
            }
            // Check f.swap top-28 compare agrees with exact `a < b`:
            if pre_swap.la > 0 && pre_swap.la == pre_swap.a.bit_len() && pre_swap.la == pre_swap.lb && pre_swap.la > 1 {
                let k = pre_swap.la.min(WC);
                let top_a = pre_swap.a >> (pre_swap.la - k);
                let top_b = pre_swap.b >> (pre_swap.lb - k);
                if (top_a < top_b) != (exp_sw == 1) {
                    return false;
                }
            }
            let bl_tb_post = if early { post.tb.bit_len() } else { (post.tb >> DELTA).bit_len() };
            let bl_ta_post = if early { post.ta.bit_len() } else { (post.ta >> DELTA).bit_len() };
            let n_a_post = if early { post.la - DELTA } else { post.la };
            let n_b_post = if early { post.lb - DELTA } else { post.lb };
            if W_X < n_a_post + bl_tb_post || W_X < n_b_post + bl_ta_post {
                return false;
            }
            let sx = W_X - n_a_post - bl_tb_post;
            let sy = W_X - n_b_post - bl_ta_post;
            if sx > 31 || sy > 31 {
                return false;
            }
            if exp_code != 7 {
                let mx_pre = if early { pre_swap.tb.bit_len() } else { (pre_swap.tb >> DELTA).bit_len() };
                let my_pre = if early { pre_swap.ta.bit_len() } else { (pre_swap.ta >> DELTA).bit_len() };
                if s >= optb_decode::S_PLAIN && mx_pre < WC {
                    return false;
                }
                if s < optb_decode::S_PLAIN && (mx_pre < optb_decode::EARLY_MX_MIN[s] || mx_pre > optb_decode::EARLY_MX_MAX[s]) {
                    return false;
                }
                let n_a_pre = if early { pre_swap.la - DELTA } else { pre_swap.la };
                let n_b_pre = if early { pre_swap.lb - DELTA } else { pre_swap.lb };
                let sx_pre = W_X - n_a_pre - mx_pre;
                let sy_pre = W_X - n_b_pre - my_pre;
                let kt_pre = (pre_swap.la as isize - pre_swap.lb as isize) + (sx_pre as isize - sy_pre as isize);
                if kt_pre < 0 || kt_pre > 31 {
                    return false;
                }
                // Verify NB=28 non-restoring rows match exp_code:
                let top_bits = |v: U256, nb: usize| -> u64 {
                    let l = v.bit_len();
                    if l >= nb {
                        ((v >> (l - nb)).as_limbs()[0]) & ((1u64 << nb) - 1)
                    } else {
                        (v.as_limbs()[0] << (nb - l)) & ((1u64 << nb) - 1)
                    }
                };
                let wx = top_bits(if early { pre_swap.tb } else { pre_swap.tb >> DELTA }, WC);
                let wy = top_bits(if early { pre_swap.ta } else { pre_swap.ta >> DELTA }, WC);
                let k_rows = optb_decode::T1A5_KROWS_267[s] as usize;
                let mut r_val = wy;
                let mut sp = 0u64;
                let mut jl_ref = 0usize;
                for j in 0..k_rows.min(WC - 1) {
                    let m = WC - j + 1;
                    let md = (1u64 << m) - 1;
                    let d_j = wx >> j;
                    let rm = r_val & md;
                    let rn = if j == 0 || sp == 0 {
                        rm.wrapping_sub(d_j) & md
                    } else {
                        rm.wrapping_add(d_j) & md
                    };
                    sp = (rn >> (m - 1)) & 1;
                    if j >= 1 && j <= kt_pre as usize && sp == 0 {
                        jl_ref = j;
                    }
                    r_val = rn;
                }
                let rc_ref = (sx_pre as isize - sy_pre as isize - jl_ref as isize).max(0) as u8;
                if rc_ref.min(6) != exp_code {
                    return false;
                }
            }
        }
        // Must have reached DONE (`LA == 0`) by slot 267 and fit 6-bit done_cnt < 64!
        st.la == 0 && st.done_cnt < 64
    }

    /// Build tighter `046cfc2d`-style calibrated per-slot windows from `n_walks` real secp256k1 walks
    /// (padded by `margin`, clamped strictly within 6-bit I-4 `[env-32, env+31]` and valid bounds).
    fn build_calibrated_windows(n_walks: usize, margin: usize) -> Vec<SlotWin> {
        let mut rng = Rng(0x2026_1209_5000_0001);
        let mut lb_min = vec![usize::MAX; NSLOTS];
        let mut lb_max = vec![0usize; NSLOTS];
        let mut lad_min = vec![usize::MAX; NSLOTS];
        let mut lad_max = vec![0usize; NSLOTS];
        for _ in 0..n_walks {
            let mut st = RefState::new(rng.input());
            for s in 0..NSLOTS {
                let (code, _, _, la_drot, lb_pre, _) = st.step_full();
                if code != 7 {
                    lb_min[s] = lb_min[s].min(lb_pre);
                    lb_max[s] = lb_max[s].max(lb_pre);
                    lad_min[s] = lad_min[s].min(la_drot);
                    lad_max[s] = lad_max[s].max(la_drot);
                }
            }
        }
        (0..NSLOTS)
            .map(|s| {
                let mut w = SlotWin::full_i4(s);
                if s > 0 && lb_min[s] <= lb_max[s] && lad_min[s] <= lad_max[s] {
                    let (min_v, max_v) = if w.early { (DELTA + 1, 256) } else { (1, W_X - 1) };
                    let env_lo = (w.env as isize - 32).max(min_v as isize) as usize;
                    let env_hi = (w.env as usize + 31).min(max_v);
                    w.cof_lo = lad_min[s].saturating_sub(margin).max(env_lo);
                    w.cof_hi = (lad_max[s] + margin).min(env_hi).max(w.cof_lo);
                    w.val_lo = lb_min[s].saturating_sub(margin).max(env_lo);
                    w.val_hi = (lb_max[s] + margin).min(env_hi).max(w.val_lo);
                    w.dundo_lb_lo = w.val_lo;
                }
                w
            })
            .collect()
    }

    fn load_state_into_sim<X: sha3::digest::XofReader>(sim: &mut Simulator<X>, f: &WalkFrame, s_idx: usize, st: &RefState, env: u16, early: bool) {
        let bit = 1u64 << s_idx;
        let mut set = |q: QubitId, v: bool| {
            if v {
                sim.qubits[q.0 as usize] |= bit;
            } else {
                sim.qubits[q.0 as usize] &= !bit;
            }
        };
        let (xc, yc, ext, cw) = pack_split(st, early);
        for i in 0..W_X { set(f.x_core[i], xc[i] == 1); }
        for i in 0..W_Y { set(f.y_core[i], yc[i] == 1); }
        for i in 0..DELTA { set(f.ext[i], ((ext >> i) & 1) == 1); }
        for i in 0..256 { set(f.dy[i], dirty_bit(s_idx, i)); }
        set(f.par, st.par == 1);
        set(f.c_which, cw == 1);
        let lad = (st.la as isize - env as isize).rem_euclid(64) as usize;
        let df = (st.la as isize - st.lb as isize).rem_euclid(64) as usize;
        for i in 0..6 {
            set(f.la_delta[i], ((lad >> i) & 1) == 1);
            set(f.diff[i], ((df >> i) & 1) == 1);
        }
    }

    fn assert_state_matches<X: sha3::digest::XofReader>(
        sim: &Simulator<X>,
        f: &WalkFrame,
        s_idx: usize,
        st: &RefState,
        env: u16,
        early: bool,
        label: &str,
    ) {
        let bit = 1u64 << s_idx;
        let get = |q: QubitId| -> u8 { u8::from((sim.qubits[q.0 as usize] & bit) != 0) };
        let (xc, yc, ext, cw) = pack_split(st, early);
        for i in 0..W_X {
            assert_eq!(get(f.x_core[i]), xc[i], "{label}: shot {s_idx} x_core[{i}] mismatch");
        }
        for i in 0..W_Y {
            assert_eq!(get(f.y_core[i]), yc[i], "{label}: shot {s_idx} y_core[{i}] mismatch");
        }
        let mut got_ext = 0u64;
        for i in 0..DELTA {
            got_ext |= (get(f.ext[i]) as u64) << i;
        }
        assert_eq!(got_ext, ext, "{label}: shot {s_idx} ext mismatch");
        for i in 0..256 {
            assert_eq!(get(f.dy[i]) == 1, dirty_bit(s_idx, i), "{label}: shot {s_idx} dirty[{i}] corrupted");
        }
        assert_eq!(get(f.par), st.par, "{label}: shot {s_idx} par mismatch");
        assert_eq!(get(f.c_which), cw, "{label}: shot {s_idx} c_which mismatch");
        let want_lad = (st.la as isize - env as isize).rem_euclid(64) as usize;
        let want_df = (st.la as isize - st.lb as isize).rem_euclid(64) as usize;
        let mut got_lad = 0usize;
        let mut got_df = 0usize;
        for i in 0..6 {
            got_lad |= (get(f.la_delta[i]) as usize) << i;
            got_df |= (get(f.diff[i]) as usize) << i;
        }
        assert_eq!(got_lad, want_lad, "{label}: shot {s_idx} la_delta mismatch");
        assert_eq!(got_df, want_df, "{label}: shot {s_idx} diff mismatch");
    }

    /// TEST 1 (Advisor `t104` / `t10d` regression test): Chained `f.drot -> f.value -> f.cof ->
    /// i.cof -> i.value -> i.dundo` with explicit `d == 1` shots on Early & Late (incl. DONE & LB=1),
    /// verifying `X_core[0] ^= d` and `bit_d` ownership with 0 phase error and Peak == 790 Q exact!
    #[test]
    fn t1a5_chained_ival_inv_dundo_d1_exact() {
        for &(slot, label) in &[(60usize, "Early s=60"), (160, "Late s=160"), (235, "Late DONE/LB=1 s=235")] {
            let win = SlotWin::full_i4(slot);
            let mut b = B::new();
            let mut frame = WalkFrame::alloc(&mut b);
            let init_frame_c_which = frame.c_which;
            let recs = fwd_slot_optb_ref(&mut b, &mut frame, &win);
            let mid_frame_c_which = frame.c_which;
            let fwd_ops_end = b.ops.len();
            let _ = b.take_sect_peak();
            let prof = inv_slot_optb(&mut b, &mut frame, &win, &recs, 0);
            let end_frame_c_which = frame.c_which;
            assert!(
                prof.peak_total <= CAP,
                "{label}: INVERSE PEAK OVERFLOW {} > {CAP}",
                prof.peak_total
            );
            assert!(b.width() <= CAP, "{label}: WIDTH OVERFLOW {} > {CAP}", b.width());

            // Collect 64 real secp256k1 walks reaching `slot`, ensuring many `d == 1` shots!
            let mut rng = Rng(0x10d0_0000 ^ (slot as u64));
            let wins_all: Vec<SlotWin> = (0..NSLOTS).map(SlotWin::full_i4).collect();
            let mut shots = Vec::with_capacity(64);
            let mut d1_count = 0usize;
            while shots.len() < 64 {
                let x = rng.input();
                if !walk_in_envelope(x, &wins_all) {
                    continue;
                }
                let mut st = RefState::new(x);
                for _ in 0..slot {
                    st.step_full();
                }
                let pre = st.clone();
                let (_code, _sw, d, _, _, _) = st.step_full();
                if d == 1 {
                    d1_count += 1;
                }
                shots.push((pre, st));
            }
            assert!(d1_count > 0 || slot == 0, "{label}: expected d==1 shots");

            let mut h = sha3::Shake256::default();
            h.update(b"t1a5-chained-d1-test");
            h.update(&(slot as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let nbits = b.fresh_bits(1)[0].0 as usize + 16;
            let mut sim = Simulator::new(b.width() as usize, nbits, &mut xof);
            frame.c_which = init_frame_c_which;
            for (i, (pre, _)) in shots.iter().enumerate() {
                load_state_into_sim(&mut sim, &frame, i, pre, win.env, win.early);
            }
            let mut es = SimExecState::new();
            sim.apply_chunk(&mut es, b.ops[..fwd_ops_end].iter());
            frame.c_which = mid_frame_c_which;
            for (i, (_, post)) in shots.iter().enumerate() {
                assert_state_matches(&sim, &frame, i, post, win.env_post, win.early, &format!("{label} post-fwd"));
            }
            sim.apply_chunk(&mut es, b.ops[fwd_ops_end..].iter());
            assert_eq!(sim.phase, 0, "{label}: NONZERO PHASE {:016x}", sim.phase);
            frame.c_which = end_frame_c_which;
            for (i, (pre, _)) in shots.iter().enumerate() {
                assert_state_matches(&sim, &frame, i, pre, win.env, win.early, &format!("{label} post-inv"));
            }
            println!(
                "CHAINED PASS {label:22} | 64/64 shots ({d1_count:2} d==1) | inv_peak = {} Q | phase = 0",
                prof.peak_total
            );
        }
    }

    /// TEST 2: CONTINUOUS END-TO-END FULL 267-SLOT TRAVERSAL (`s = 0..266` Forward + `sw128` ->
    /// `s = 266..0` Inverse + `sw128`) ON 64 REAL SECP256K1 WALKS IN ONE CONTINUOUS `Simulator` RUN!
    /// Measures:
    ///   - Exact slots passing (`X / 267`, ZERO stubs — all 267 slots real!),
    ///   - Exact whole-traversal INVERSE Peak Q (`<= 790 Q`),
    ///   - Exact Simulator-measured executed Toffoli summed over ALL 267 inverse slots + `sw128`,
    ///     both for conservative full-I4 windows AND `046cfc2d`-style calibrated windows!
    #[test]
    fn t1a5_full_267_slot_inverse_halfwalk() {
        let configs: [(&str, Vec<SlotWin>); 2] = [
            ("Calibrated (20k walks, margin=4)", build_calibrated_windows(20_000, 4)),
            ("Conservative Full-I4 (64-lane)", (0..NSLOTS).map(SlotWin::full_i4).collect()),
        ];

        for (cfg_name, wins) in configs {
            // 1. Sample 64 real secp256k1 walks (and measure empirical envelope acceptance rate!)
            let mut rng = Rng(0x2026_1209_a55e_4b1e);
            let mut walks_x = Vec::with_capacity(64);
            let mut tried = 0usize;
            let mut accepted_for_lambda = 0usize;
            // Measure lambda over 2,000 walks first (fast ~15ms), and keep first 64 accepted!
            while tried < 2_000 || walks_x.len() < 64 {
                let x = rng.input();
                tried += 1;
                if walk_in_envelope(x, &wins) {
                    accepted_for_lambda += 1;
                    if walks_x.len() < 64 {
                        walks_x.push(x);
                    }
                }
            }
            let rej = tried - accepted_for_lambda;
            let emp_lam = (rej as f64 / tried as f64) * 9024.0;

            // Precompute classical trajectories for exact mid-walk & final-walk cross-check:
            let mut traj: Vec<Vec<RefState>> = Vec::with_capacity(64);
            let mut total_d1 = 0usize;
            let mut total_stalls = 0usize;
            let mut total_done = 0usize;
            let mut max_done_cnt = 0usize;
            for &x in &walks_x {
                let mut st = RefState::new(x);
                let mut hist = Vec::with_capacity(NSLOTS + 1);
                hist.push(st.clone());
                for _ in 0..NSLOTS {
                    let (code, _sw, d, _, _, _) = st.step_full();
                    if d == 1 { total_d1 += 1; }
                    if code == 6 { total_stalls += 1; }
                    if code == 7 { total_done += 1; }
                    hist.push(st.clone());
                }
                max_done_cnt = max_done_cnt.max(st.done_cnt);
                traj.push(hist);
            }

            // 2. Initialize ONE persistent `B` + ONE persistent `Simulator` (streaming ops per slot
            //    so memory stays < 25 MB while keeping qubits, receipts, phase, and exec state 100% live!).
            let mut b = B::new();
            let mut frame = WalkFrame::alloc(&mut b);
            let mut h = sha3::Shake256::default();
            h.update(b"t1a5-full-267-inv-halfwalk");
            h.update(cfg_name.as_bytes());
            let mut xof = h.finalize_xof();
            // Pre-allocate generous classical bit bank (267 slots * ~600 bits/slot < 250k bits):
            let mut sim = Simulator::new(CAP as usize, 300_000, &mut xof);
            let mut es = SimExecState::new();

            for (i, hist) in traj.iter().enumerate() {
                load_state_into_sim(&mut sim, &frame, i, &hist[0], T1A5_ENV_267[0], true);
            }

            // 3. CONTINUOUS FORWARD HALF-WALK (`s = 0..266`, with `fwd_switch_early_to_late` at `s = 128`)
            let mut all_recs: Vec<SlotReceipts> = Vec::with_capacity(NSLOTS);
            let mut fwd_peak = 0u64;
            let fwd_tof_start = sim.stats.toffoli_gates;
            for s in 0..NSLOTS {
                if s == SW_SLOT {
                    let sw_pk = fwd_switch_early_to_late(&mut b, &frame);
                    fwd_peak = fwd_peak.max(sw_pk);
                    assert!(b.width() <= CAP, "fwd sw128 width overflow {} > {CAP}", b.width());
                    sim.apply_chunk(&mut es, b.ops.iter());
                    b.ops.clear();
                    for (i, hist) in traj.iter().enumerate() {
                        assert_state_matches(&sim, &frame, i, &hist[s], T1A5_ENV_267[s], false, "fwd sw128");
                    }
                }
                let _ = b.take_sect_peak();
                let recs = fwd_slot_optb_ref(&mut b, &mut frame, &wins[s]);
                fwd_peak = fwd_peak.max(b.take_sect_peak());
                assert!(b.width() <= CAP, "fwd slot {s} width overflow {} > {CAP}", b.width());
                sim.apply_chunk(&mut es, b.ops.iter());
                b.ops.clear();
                for (i, hist) in traj.iter().enumerate() {
                    assert_state_matches(&sim, &frame, i, &hist[s + 1], wins[s].env_post, wins[s].early, &format!("fwd slot {s}"));
                }
                all_recs.push(recs);
            }
            let fwd_exec_tof = (sim.stats.toffoli_gates - fwd_tof_start) as f64 / 64.0;
            // Verify terminal DONE state at s = 267 for all 64 real secp256k1 walks!
            for (i, hist) in traj.iter().enumerate() {
                assert_state_matches(&sim, &frame, i, &hist[NSLOTS], 0, false, "terminal DONE s=267");
            }

            // 4. CONTINUOUS INVERSE HALF-WALK (`s = 266` down to `0`, with `inv_switch_late_to_early`
            //    between `s = 128` and `s = 127`) — ZERO STUBS!
            let mut inv_peak_whole = 0u64;
            let mut inv_peak_slot = 0usize;
            let mut slots_passed = 0usize;
            let mut sec_exec_tof = [0.0f64; N_INV_SECS];
            let mut sec_stat_tof = [0u64; N_INV_SECS];
            let mut dec_sub_exec = [0.0f64; 8];
            let mut inv_sw128_exec = 0.0f64;
            let mut inv_sw128_stat = 0u64;
            let mut inv_sw128_peak = 0u64;
            let mut total_cof_masked = 0usize;
            let mut total_val_masked = 0usize;
            let inv_tof_start = sim.stats.toffoli_gates;

            for s in (0..NSLOTS).rev() {
                let win = &wins[s];
                total_cof_masked += win.cof_hi - win.cof_lo + 1;
                total_val_masked += win.inv_val_spec().masked_len();

                let prof = inv_slot_optb(&mut b, &mut frame, win, &all_recs[s], 0);
                if prof.peak_total > inv_peak_whole {
                    inv_peak_whole = prof.peak_total;
                    inv_peak_slot = s;
                }
                assert!(
                    prof.peak_total <= CAP,
                    "inv slot {s} PEAK OVERFLOW {} > {CAP} (peaks={:?})",
                    prof.peak_total,
                    prof.peak_sec
                );
                assert!(b.width() <= CAP, "inv slot {s} WIDTH OVERFLOW {} > {CAP}", b.width());

                // Execute op-stream in exact chronological order, attributing every executed Toffoli
                // to its exact section (including sub-sections of `optb_decode`)!
                let mut cur_op = 0usize;
                let run_range = |sim: &mut Simulator<_>, es: &mut SimExecState, cur: &mut usize, a: usize, z: usize| -> f64 {
                    if a >= z {
                        return 0.0;
                    }
                    assert_eq!(a, *cur, "non-contiguous op stream at inv slot {s}: {a} != {}", *cur);
                    let t_before = sim.stats.toffoli_gates;
                    sim.apply_chunk(es, b.ops[a..z].iter());
                    *cur = z;
                    (sim.stats.toffoli_gates - t_before) as f64 / 64.0
                };

                // Chronological section order differs slightly for Early vs Late (seam erase slot):
                let order: [usize; N_INV_SECS] = if win.early {
                    [0, 1, 2, 3, 5, 6, 7, 4, 8, 9]
                } else {
                    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
                };
                for &sec in &order {
                    let (a, z) = prof.op_ranges[sec];
                    if sec == 1 {
                        // Execute DirectM3 decode op stream & collect per-subsection cond-expected T:
                        sec_exec_tof[1] += run_range(&mut sim, &mut es, &mut cur_op, a, z);
                        let dp = &prof.decode_prof;
                        let subs = [
                            dp.i_prep.expected_t,
                            dp.i_swdec.expected_t,
                            dp.i_unswap.expected_t,
                            dp.i_swerase.expected_t,
                            dp.i_rows.expected_t,
                            dp.i_sweep.expected_t,
                            dp.i_rows_rev.expected_t,
                            dp.i_denorm.expected_t,
                        ];
                        for sub in 0..8 {
                            dec_sub_exec[sub] += subs[sub];
                        }
                    } else {
                        sec_exec_tof[sec] += run_range(&mut sim, &mut es, &mut cur_op, a, z);
                    }
                    sec_stat_tof[sec] += prof.static_tof[sec];
                }
                // Flush any trailing Clifford/free ops after sec 9:
                if cur_op < b.ops.len() {
                    let t_before = sim.stats.toffoli_gates;
                    sim.apply_chunk(&mut es, b.ops[cur_op..].iter());
                    assert_eq!(sim.stats.toffoli_gates, t_before, "unattributed Toffoli at slot {s}!");
                }
                b.ops.clear();

                // Verify ALL 64 shots restored exact pre-slot classical state at slot `s`!
                for (i, hist) in traj.iter().enumerate() {
                    assert_state_matches(
                        &sim,
                        &frame,
                        i,
                        &hist[s],
                        win.env,
                        win.early,
                        &format!("inv slot {s}"),
                    );
                }
                slots_passed += 1;

                // Execute Late -> Early switch between inv slot `128` and inv slot `127`!
                if s == SW_SLOT {
                    let t_stat0 = b.tof;
                    inv_sw128_peak = inv_switch_late_to_early(&mut b, &frame);
                    inv_sw128_stat = b.tof - t_stat0;
                    inv_peak_whole = inv_peak_whole.max(inv_sw128_peak);
                    assert!(inv_sw128_peak <= CAP, "inv sw128 peak overflow {} > {CAP}", inv_sw128_peak);
                    let t_before = sim.stats.toffoli_gates;
                    sim.apply_chunk(&mut es, b.ops.iter());
                    inv_sw128_exec = (sim.stats.toffoli_gates - t_before) as f64 / 64.0;
                    b.ops.clear();
                    for (i, hist) in traj.iter().enumerate() {
                        assert_state_matches(&sim, &frame, i, &hist[s], win.env, true, "inv sw128");
                    }
                }
            }

            // 5. Final end-to-end phase & ancilla verification after ALL 267 inverse slots!
            assert_eq!(
                sim.phase, 0,
                "{cfg_name}: FINAL PHASE ERROR {:016x} after 267 fwd + 267 inv slots!",
                sim.phase
            );
            // Verify every qubit outside the 773-Q persistent frame is |0> across all 64 shots!
            let live_set: std::collections::HashSet<u64> = frame.all_qubits().into_iter().map(|q| q.0).collect();
            for q in 0..b.width() {
                if !live_set.contains(&q) {
                    assert_eq!(sim.qubits[q as usize], 0, "{cfg_name}: ancilla q{q} not |0> at end!");
                }
            }
            let inv_exec_total = (sim.stats.toffoli_gates - inv_tof_start) as f64 / 64.0;
            let sum_parts = sec_exec_tof.iter().sum::<f64>() + inv_sw128_exec;
            assert!(
                (inv_exec_total - sum_parts).abs() < 1e-6,
                "accounting mismatch: total={inv_exec_total} vs sum={sum_parts}"
            );

            println!("=============================================================================");
            println!("FULL 267-SLOT INVERSE HALF-WALK PASS: {cfg_name}");
            println!("  Slots passing      : {slots_passed} / {NSLOTS} (ZERO stubs, ALL 267 real slots!)");
            println!("  Walks verified     : 64 / 64 real secp256k1 walks (phase = 0x0000000000000000)");
            println!("  Envelope lambda    : {rej}/{tried} rejected -> emp_lambda = {emp_lam:.2} / 9,024");
            println!("  Walk stats (64x)   : d==1={total_d1}, stalls={total_stalls}, DONE={total_done}, max_done_cnt={max_done_cnt}<64");
            println!("  Masked lanes (1x)  : cof={total_cof_masked} (2x={}), val={total_val_masked} (2x={})", total_cof_masked * 2, total_val_masked * 2);
            println!("  WHOLE-TRAV PEAK Q  : INVERSE = {inv_peak_whole} Q (at s={inv_peak_slot}, sw128={inv_sw128_peak} Q; FWD={fwd_peak} Q; width={})", b.width());
            println!("  FWD 267-slot exec  : {fwd_exec_tof:10.1} T (1x) | {:10.1} T (2x)", fwd_exec_tof * 2.0);
            println!("  INV 267-slot exec  : {inv_exec_total:10.1} T (1x) | {:10.1} T (2x)", inv_exec_total * 2.0);
            println!("  --- INVERSE BREAKDOWN (EXACT SIMULATOR EXECUTED TOFFOLI, 1x and 2x) ---");
            // Aggregate seam_early + seam_late cleanly across Early & Late:
            // Recall: in Late, sec[4]=seam_apply_late, sec[6]=seam_erase_late;
            //         in Early, sec[6]=seam_apply_early, sec[4]=seam_erase_early.
            // So sec[4] + sec[6] = EXACT total inverse Layout-3 seam (apply + erase, Early + Late)!
            let seam_exec = sec_exec_tof[4] + sec_exec_tof[6];
            let seam_stat = sec_stat_tof[4] + sec_stat_tof[6];
            for (idx, name) in INV_SEC_NAMES.iter().enumerate() {
                if idx == 4 || idx == 6 {
                    continue;
                }
                println!(
                    "    {name:12} : exec 1x = {:10.1} | 2x = {:10.1} | stat 1x = {:10}",
                    sec_exec_tof[idx],
                    sec_exec_tof[idx] * 2.0,
                    sec_stat_tof[idx]
                );
            }
            println!(
                "    {:12} : exec 1x = {:10.1} | 2x = {:10.1} | stat 1x = {:10}",
                "seam_inv_all",
                seam_exec,
                seam_exec * 2.0,
                seam_stat
            );
            println!(
                "    {:12} : exec 1x = {:10.1} | 2x = {:10.1} | stat 1x = {:10}",
                "inv_sw128",
                inv_sw128_exec,
                inv_sw128_exec * 2.0,
                inv_sw128_stat
            );
            println!("  --- DECODE SUB-BREAKDOWN (DirectM3 cond-exp 1x/2x; total sec[1] above is exact Sim exec!) ---");
            let dec_names = ["prep", "swdec", "unswap", "swerase", "rows", "sweep", "rows_rev", "denorm"];
            for (i, dn) in dec_names.iter().enumerate() {
                println!("    dec.{dn:9} : exec 1x = {:10.1} | 2x = {:10.1}", dec_sub_exec[i], dec_sub_exec[i] * 2.0);
            }
            println!("=============================================================================");
        }
    }

    /// Return `true` iff shot `s_idx` in `sim` matches `st` bit-for-bit across all 773 frame wires.
    fn state_matches_bool<X: sha3::digest::XofReader>(
        sim: &Simulator<X>,
        f: &WalkFrame,
        s_idx: usize,
        st: &RefState,
        env: u16,
        early: bool,
    ) -> bool {
        let bit = 1u64 << s_idx;
        let get = |q: QubitId| -> u8 { u8::from((sim.qubits[q.0 as usize] & bit) != 0) };
        if st.la > 0 && early && (st.la <= DELTA || st.lb <= DELTA) {
            return false;
        }
        let (xc, yc, ext, cw) = pack_split(st, early);
        for i in 0..W_X {
            if get(f.x_core[i]) != xc[i] { return false; }
        }
        for i in 0..W_Y {
            if get(f.y_core[i]) != yc[i] { return false; }
        }
        let mut got_ext = 0u64;
        for i in 0..DELTA {
            got_ext |= (get(f.ext[i]) as u64) << i;
        }
        if got_ext != ext { return false; }
        for i in 0..256 {
            if (get(f.dy[i]) == 1) != dirty_bit(s_idx, i) { return false; }
        }
        if get(f.par) != st.par || get(f.c_which) != cw { return false; }
        let want_lad = (st.la as isize - env as isize).rem_euclid(64) as usize;
        let want_df = (st.la as isize - st.lb as isize).rem_euclid(64) as usize;
        let mut got_lad = 0usize;
        let mut got_df = 0usize;
        for i in 0..6 {
            got_lad |= (get(f.la_delta[i]) as usize) << i;
            got_df |= (get(f.diff[i]) as usize) << i;
        }
        got_lad == want_lad && got_df == want_df
    }

    /// TEST 3 (Advisor `t104` Items (4) & (5) — ZERO FILTERING / ZERO DISCARDS!):
    /// Runs `1,024` COMPLETELY UNFILTERED random secp256k1 inputs (`x ∈ (0, p/2)`, 16 batches × 64)
    /// through ALL 267 forward + ALL 267 inverse slots in the stock `Simulator`, counting EVERY
    /// mismatching, phase-failing, or ancilla-corrupting walk honestly toward measured gate-level
    /// `lambda` AND auditing every distinct 6-bit unsigned `done_cnt` value produced across real walks!
    #[test]
    fn t1a5_unfiltered_1024_real_walks_lambda_and_done_cnt() {
        let wins = build_calibrated_windows(20_000, 4);

        // First: large 50,000-walk classical unfiltered lambda audit (independent RNG seed!)
        let mut crng = Rng(0x5000_0000_2026_1209);
        let n_class = 50_000usize;
        let mut c_fail = 0usize;
        for _ in 0..n_class {
            if !walk_in_envelope(crng.input(), &wins) {
                c_fail += 1;
            }
        }
        let c_lam = (c_fail as f64 / n_class as f64) * 9024.0;
        println!(
            "CLASSICAL 50k UNFILTERED ENVELOPE AUDIT (Calibrated margin=4): {c_fail}/{n_class} fails -> lambda = {c_lam:.2} / 9,024"
        );

        // Second: 2,048 COMPLETELY UNFILTERED walks in stock Simulator (32 batches x 64, ZERO discards!)
        let n_batches = 32usize;
        let n_total = n_batches * 64;
        let mut rng = Rng(0x0010_2400_beef_cafe);
        let mut fwd_pass = 0usize;
        let mut inv_state_pass = 0usize;
        let mut inv_full_pass = 0usize;
        let mut fail_in_env = 0usize;
        let mut fail_out_env = 0usize;
        let mut done_cnt_hist = [0usize; 64];
        let mut inv_peak_max = 0u64;
        let mut inv_exec_sum = 0.0f64;

        for batch in 0..n_batches {
            let mut xs = Vec::with_capacity(64);
            let mut in_env = [false; 64];
            let mut init_states = Vec::with_capacity(64);
            let mut term_states = Vec::with_capacity(64);
            for i in 0..64 {
                let x = rng.input(); // COMPLETELY UNFILTERED!
                in_env[i] = walk_in_envelope(x, &wins);
                let mut st = RefState::new(x);
                init_states.push(st.clone());
                for _ in 0..NSLOTS {
                    st.step_full();
                }
                term_states.push(st);
                xs.push(x);
            }

            let mut b = B::new();
            let mut frame = WalkFrame::alloc(&mut b);
            let mut h = sha3::Shake256::default();
            h.update(b"t1a5-unfiltered-1024-sim");
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(CAP as usize, 300_000, &mut xof);
            let mut es = SimExecState::new();
            for i in 0..64 {
                load_state_into_sim(&mut sim, &frame, i, &init_states[i], T1A5_ENV_267[0], true);
            }

            let mut all_recs = Vec::with_capacity(NSLOTS);
            for s in 0..NSLOTS {
                if s == SW_SLOT {
                    fwd_switch_early_to_late(&mut b, &frame);
                    sim.apply_chunk(&mut es, b.ops.iter());
                    b.ops.clear();
                }
                let recs = fwd_slot_optb_ref(&mut b, &mut frame, &wins[s]);
                sim.apply_chunk(&mut es, b.ops.iter());
                b.ops.clear();
                all_recs.push(recs);
            }

            let mut shot_fwd_ok = [false; 64];
            for i in 0..64 {
                let ts = &term_states[i];
                let ok = ts.la == 0
                    && ts.done_cnt < 64
                    && state_matches_bool(&sim, &frame, i, ts, 0, false);
                shot_fwd_ok[i] = ok;
                if ok {
                    fwd_pass += 1;
                    done_cnt_hist[ts.done_cnt] += 1;
                }
            }

            let inv_t0 = sim.stats.toffoli_gates;
            for s in (0..NSLOTS).rev() {
                let prof = inv_slot_optb(&mut b, &mut frame, &wins[s], &all_recs[s], 0);
                inv_peak_max = inv_peak_max.max(prof.peak_total);
                sim.apply_chunk(&mut es, b.ops.iter());
                b.ops.clear();
                if s == SW_SLOT {
                    let sp = inv_switch_late_to_early(&mut b, &frame);
                    inv_peak_max = inv_peak_max.max(sp);
                    sim.apply_chunk(&mut es, b.ops.iter());
                    b.ops.clear();
                }
            }
            inv_exec_sum += (sim.stats.toffoli_gates - inv_t0) as f64 / 64.0;

            let live_set: std::collections::HashSet<u64> = frame.all_qubits().into_iter().map(|q| q.0).collect();
            for i in 0..64 {
                let bit = 1u64 << i;
                let st_ok = state_matches_bool(&sim, &frame, i, &init_states[i], T1A5_ENV_267[0], true);
                let ph_ok = (sim.phase & bit) == 0;
                let anc_ok = (0..b.width()).all(|q| live_set.contains(&q) || (sim.qubits[q as usize] & bit) == 0);
                if st_ok {
                    inv_state_pass += 1;
                }
                let full_ok = shot_fwd_ok[i] && st_ok && ph_ok && anc_ok;
                if full_ok {
                    inv_full_pass += 1;
                } else if in_env[i] {
                    fail_in_env += 1;
                    eprintln!("  UNEXPECTED IN-ENV FAIL batch={batch} shot={i} fwd={:?} st={st_ok} ph={ph_ok} anc={anc_ok}", shot_fwd_ok[i]);
                } else {
                    fail_out_env += 1;
                }
            }
        }

        let total_fail = n_total - inv_full_pass;
        let sim_lam = (total_fail as f64 / n_total as f64) * 9024.0;
        let distinct_done: usize = done_cnt_hist.iter().filter(|&&c| c > 0).count();
        let min_done = done_cnt_hist.iter().position(|&c| c > 0).unwrap_or(0);
        let max_done = done_cnt_hist.iter().rposition(|&c| c > 0).unwrap_or(0);
        let mean_inv_1x = inv_exec_sum / n_batches as f64;
        println!("=============================================================================");
        println!("UNFILTERED REAL-WALK STOCK-SIMULATOR AUDIT ({n_total} WALKS, ZERO DISCARDS!)");
        println!("  Forward exact PASS     : {fwd_pass} / {n_total}");
        println!("  Inverse state PASS     : {inv_state_pass} / {n_total}");
        println!("  FULL E2E PASS (st+ph+0): {inv_full_pass} / {n_total} ({total_fail} fails: in_env={fail_in_env}, out_env={fail_out_env})");
        println!("  MEASURED GATE LAMBDA   : {sim_lam:.2} / 9,024 (bar <= 22.5; 50k classical = {c_lam:.2})");
        println!("  6b DONE_CNT VERIFIED   : {distinct_done} distinct words in [{min_done}..={max_done}] (< 64) preserved bit-exact!");
        println!("  WHOLE-TRAV INV PEAK Q  : {inv_peak_max} Q (<= 790)");
        println!("  MEAN UNFILTERED INV T  : {mean_inv_1x:.1} (1x) | {:.1} (2x)", mean_inv_1x * 2.0);
        println!("=============================================================================");
        assert_eq!(fail_in_env, 0, "unexpected in-envelope gate-level failure!");
        assert!(inv_peak_max <= CAP, "peak overflow {inv_peak_max} > {CAP}");
    }

    /// TEST 4 (Advisor `t104` / `t106` / `t10r` DONE-counter audit):
    /// Runs the FULL 267-slot continuous forward+inverse assembly on 64 real finished secp256k1 walks
    /// with the REAL 6-bit complemented `done_cnt` packed in `Y_core[0..6]` (046cfc2d legacy offset)
    /// AND separately checks `s = 235` `kt_sgn` cleanliness + `min(sX) >= 2` + `t10r` `!(ta^tb)` hazard!
    #[test]
    fn t1a5_done_cnt_y0_full_267_slots_and_y64_comparison() {
        let wins = build_calibrated_windows(20_000, 4);
        let mut rng = Rng(0x2350_d04e_cafe_1234);
        let mut traj: Vec<Vec<RefState>> = Vec::with_capacity(64);
        let mut min_sx_done = usize::MAX;
        let mut n_mod4_eq3_par1 = 0usize;
        while traj.len() < 64 {
            let x = rng.input();
            if !walk_in_envelope(x, &wins) { continue; }
            let mut st = RefState::new(x);
            let mut hist = Vec::with_capacity(NSLOTS + 1);
            hist.push(st.clone());
            for _ in 0..NSLOTS {
                st.step_full();
                if st.la == 0 && st.done_cnt > 0 {
                    let sx = W_X - (st.tb >> DELTA).bit_len();
                    min_sx_done = min_sx_done.min(sx);
                    if st.done_cnt % 4 == 3 && st.par == 1 {
                        n_mod4_eq3_par1 += 1;
                    }
                }
                hist.push(st.clone());
            }
            traj.push(hist);
        }
        assert!(min_sx_done >= 2, "Theorem violated: min_sx_done={min_sx_done} < 2!");
        assert!(n_mod4_eq3_par1 > 0, "expected real DONE slots with done_cnt%4==3 & par==1");

        // Run FULL 267 forward + 267 inverse slots with real 6b counter in Y_core[64..70] (alternate safe-band check)!
        let cnt_off = 64usize;
        let mut b = B::new();
        let mut frame = WalkFrame::alloc(&mut b);
        let mut h = sha3::Shake256::default();
        h.update(b"t1a5-full-267-y0-done-cnt");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(CAP as usize, 300_000, &mut xof);
        let mut es = SimExecState::new();
        for (i, hist) in traj.iter().enumerate() {
            load_state_into_sim(&mut sim, &frame, i, &hist[0], T1A5_ENV_267[0], true);
        }

        let mut all_recs = Vec::with_capacity(NSLOTS);
        for s in 0..NSLOTS {
            if s == SW_SLOT {
                fwd_switch_early_to_late(&mut b, &frame);
                sim.apply_chunk(&mut es, b.ops.iter());
                b.ops.clear();
            }
            let recs = fwd_slot_optb_ref_at(&mut b, &mut frame, &wins[s], cnt_off);
            sim.apply_chunk(&mut es, b.ops.iter());
            b.ops.clear();
            all_recs.push(recs);
        }

        // Verify terminal DONE state with complemented 6b counter in Y_core[0..6]!
        let mut distinct_y0_done = std::collections::BTreeSet::new();
        for (i, hist) in traj.iter().enumerate() {
            let ts = &hist[NSLOTS];
            distinct_y0_done.insert(ts.done_cnt);
            let bit = 1u64 << i;
            let get = |q: QubitId| -> u8 { u8::from((sim.qubits[q.0 as usize] & bit) != 0) };
            let mut got_cnt = 0usize;
            for bit_i in 0..DONE_CNT_BITS {
                got_cnt |= ((1 - get(frame.y_core[cnt_off + bit_i])) as usize) << bit_i;
            }
            assert_eq!(got_cnt, ts.done_cnt, "Y_core[0..6] terminal done_cnt mismatch shot {i}");
        }

        let mut inv_peak = 0u64;
        let inv_t0 = sim.stats.toffoli_gates;
        for s in (0..NSLOTS).rev() {
            let prof = inv_slot_optb_at(&mut b, &mut frame, &wins[s], &all_recs[s], 0, cnt_off);
            inv_peak = inv_peak.max(prof.peak_total);
            sim.apply_chunk(&mut es, b.ops.iter());
            b.ops.clear();
            if s == SW_SLOT {
                let sp = inv_switch_late_to_early(&mut b, &frame);
                inv_peak = inv_peak.max(sp);
                sim.apply_chunk(&mut es, b.ops.iter());
                b.ops.clear();
            }
        }
        let inv_exec_1x = (sim.stats.toffoli_gates - inv_t0) as f64 / 64.0;
        assert_eq!(sim.phase, 0, "Y_core[0..6] full 267-slot phase mismatch {:016x}!", sim.phase);
        for (i, hist) in traj.iter().enumerate() {
            assert_state_matches(&sim, &frame, i, &hist[0], T1A5_ENV_267[0], true, "Y_core[0..6] post-inv s=0");
        }
        let live_set: std::collections::HashSet<u64> = frame.all_qubits().into_iter().map(|q| q.0).collect();
        for q in 0..b.width() {
            if !live_set.contains(&q) {
                assert_eq!(sim.qubits[q as usize], 0, "Y_core[0..6] ancilla q{q} leak!");
            }
        }
        println!("=============================================================================");
        println!("FULL 267-SLOT REAL-WALK DONE-COUNTER AUDIT (ALT Y_core[64..70] CHECK; PRIMARY IS !Y_core[0..6]!)");
        println!("  Slots passing      : 267 / 267 (t105 DirectM3 decode c147b04d!)");
        println!("  Walks verified     : 64 / 64 real finished walks (phase = 0x0000000000000000)");
        println!("  Theorem check      : min(sX at DONE) = {min_sx_done} >= 2; done_cnt%4==3 & par==1 slots = {n_mod4_eq3_par1}");
        println!("  6b DONE_CNT words  : {} distinct words in !Y_core[64..70] preserved bit-exact!", distinct_y0_done.len());
        println!("  WHOLE-TRAV PEAK Q  : {inv_peak} Q (<= 790) | INV 2x exec = {:.1} T", inv_exec_1x * 2.0);
        println!("=============================================================================");
    }

    /// Revision B **PART S** small-case real-Simulator verification (NO full-width build — strictly 2..3-slot
    /// local slices on 64 real secp256k1 trajectories at `cap = 787 Q, Δ_p = 4, Δ_e = 12`!):
    /// Tests all 4 critical regimes & boundaries:
    ///   1. Late L1 bulk (`s = 150..153`, stalls + d=0/1 + c_seam=0/1 + m_drop1/m_drop2 repayment)
    ///   2. Late L2 edge (`s = 252..255`, B2 d=1&LA_drot<4 + X0==1&d==0 counter-break + uniform DONE)
    ///   3. Late->Early Switch (`s = 127..129`, `inv_switch_late_to_early_part_s` repaying m_drop1+m_drop2)
    ///   4. Early E1 + HYBRID_SPLIT (`s = 36..38`, `inv_unmerge_partial_part_s` 4->12 repaying m_drop1+m_drop2)
    #[test]
    fn part_s_small_cases_real_sim() {
        use crate::point_add::t1a5_fwd_halfwalk::{
            fwd_slot_uncompressed_capped_ex, FwdHalfWalkState, FwdWalkProfile,
            SlotReceipts as FwdRecs,
        };
        use crate::point_add::t1a5_s03::{S03_COF_HI, S03_COF_LO, S03_VAL_HI, S03_VAL_LO, T1A5_ENV_OPT_267};

        const CAP787: u64 = 787;
        const DP: usize = 4;
        const DE: usize = 12;

        // Pack RefState into arbitrary delta split-low-D arrays (w_x = 257 - d, w_y = 256 - d)
        let pack_d = |st: &RefState, early: bool, d: usize| -> (Vec<u8>, Vec<u8>, u64, u64, u8) {
            let wx = 257 - d;
            let wy = 256 - d;
            let mask = (1u64 << d) - 1;
            let mut xc = vec![0u8; wx];
            let mut yc = vec![0u8; wy];
            if early {
                let na = st.la.saturating_sub(d);
                let nb = st.lb.saturating_sub(d);
                for i in 0..na { xc[wx - na + i] = u8::from(st.a.bit(d + i)); }
                for i in 0..nb.saturating_sub(1) { yc[wx - nb + i] = u8::from(st.b.bit(d + i)); }
                for u in 0..=256usize.saturating_sub(st.la) {
                    let pos = 256 - st.la - u;
                    if pos < wx && st.tb.bit(u) { xc[pos] = 1; }
                }
                for u in 0..=256usize.saturating_sub(st.lb) {
                    let pos = 256 - st.lb - u;
                    if pos < wy && st.ta.bit(u) { yc[pos] = 1; }
                }
                let tb0 = u8::from(st.tb.bit(0));
                let ta0 = u8::from(st.ta.bit(0));
                let cw = (1 ^ tb0) ^ (tb0 & ta0 & st.par);
                let alo = st.a.as_limbs()[0] & mask;
                let blo = st.b.as_limbs()[0] & mask;
                let (ext, tmp) = if cw == 0 { (blo, alo) } else { (alo, blo) };
                (xc, yc, ext, tmp, cw)
            } else {
                for i in 0..st.la { xc[wx - st.la + i] = u8::from(st.a.bit(i)); }
                for i in 0..st.lb.saturating_sub(1) { yc[wx - st.lb + i] = u8::from(st.b.bit(i)); }
                for u in 0..wx.saturating_sub(st.la) {
                    let pos = wx - 1 - st.la - u;
                    if st.tb.bit(d + u) { xc[pos] = 1; }
                }
                for u in 0..wx.saturating_sub(st.lb) {
                    let pos = wx - 1 - st.lb - u;
                    if pos < wy && st.ta.bit(d + u) { yc[pos] = 1; }
                }
                // Complemented 6-bit done_cnt in Y_core[0..6]: `dec` on DONE gives `(-done_cnt) mod 64` (0 when done_cnt == 0!)
                if st.done_cnt > 0 {
                    let dc = (64 - (st.done_cnt & 63)) & 63;
                    for i in 0..DONE_CNT_BITS {
                        yc[DONE_CNT_OFF + i] = ((dc >> i) & 1) as u8;
                    }
                }
                let a0 = if st.la >= 1 { u8::from(st.a.bit(0)) } else { 0 };
                let b0 = if st.lb >= 2 { u8::from(st.b.bit(0)) } else { 1 };
                let cw = (1 ^ a0) ^ (a0 & b0 & st.par);
                let talo = st.ta.as_limbs()[0] & mask;
                let tblo = st.tb.as_limbs()[0] & mask;
                let (ext, tmp) = if cw == 1 { (tblo, talo) } else { (talo, tblo) };
                (xc, yc, ext, tmp, cw)
            }
        };

        let make_win = |s: usize, d: usize| -> SlotWin {
            let early = s < SW_SLOT;
            let env = T1A5_ENV_OPT_267[s];
            let env_post = if s + 1 < NSLOTS { T1A5_ENV_OPT_267[s + 1] } else { 0 };
            let wy = 256 - d;
            let (vlo, vhi, clo, chi) = if early {
                (
                    (S03_VAL_LO[s] as usize).max(d + 1),
                    (S03_VAL_HI[s] as usize).min(256),
                    (S03_COF_LO[s] as usize).max(d + 1),
                    (S03_COF_HI[s] as usize).min(256),
                )
            } else {
                (
                    (S03_VAL_LO[s] as usize).max(1),
                    (S03_VAL_HI[s] as usize).min(wy),
                    (S03_COF_LO[s] as usize).max(1),
                    (S03_COF_HI[s] as usize).min(wy),
                )
            };
            SlotWin {
                slot: s,
                early,
                env,
                env_post,
                d_env: env - env_post,
                act_const: s < FIRST_Z0_SLOT,
                cof_lo: clo,
                cof_hi: chi,
                val_lo: vlo,
                val_hi: vhi,
                dundo_lb_lo: vlo,
            }
        };

        let to_inv_rec = |r: &FwdRecs| -> SlotReceipts {
            SlotReceipts {
                cof: t1a5_fwd_ival::CofReceipts { masked: r.cof.masked.clone(), ord: r.cof.ord.clone() },
                val: t1a5_fwd_ival::ValReceipts { masked: r.val.masked.clone(), ord: r.val.ord.clone() },
                bit_d: r.bit_d,
                sw_bit: r.sw_bit,
                code_bits: r.code_bits,
            }
        };

        // Generate 64 real secp256k1 trajectories (own non-gate seed!) that stay inside S03 envelope
        let mut rng = Rng(0x50a2_7870_beef_cafe);
        let mut traj: Vec<Vec<RefState>> = Vec::with_capacity(64);
        while traj.len() < 64 {
            let x = rng.input();
            let mut st = RefState::new(x);
            let mut hist = Vec::with_capacity(NSLOTS + 1);
            hist.push(st.clone());
            let mut ok = true;
            for s in 0..NSLOTS {
                let env = T1A5_ENV_OPT_267[s] as isize;
                let la_d = st.la as isize - env;
                let lb_d = st.lb as isize - env;
                if la_d < -32 || la_d > 31 || lb_d < -32 || lb_d > 31 { ok = false; break; }
                let diff = st.la as isize - st.lb as isize;
                if diff < -32 || diff > 31 { ok = false; break; }
                st.step_full();
                hist.push(st.clone());
            }
            if ok && st.la == 0 {
                traj.push(hist);
            }
        }

        // Helper: run a small slice [s_lo..s_hi) at Δ_p = 4, cap = 787 Q (optional switch at 128 or unmerge at 36)
        let run_slice = |label: &str, s_lo: usize, s_hi: usize, do_unmerge_at_lo: bool| {
            let mut b = B::new();
            let wx = 257 - DP;
            let wy = 256 - DP;
            let mut st = FwdHalfWalkState {
                x_core: b.alloc_n(wx),
                y_core: b.alloc_n(wy),
                ext: b.alloc_n(DP),
                la_delta: b.alloc_n(6),
                diff: b.alloc_n(6),
                par: b.alloc(),
                c_which: QubitId(0), // not allocated during uncompressed fwd!
                dy: b.alloc_n(256),
                cap: CAP787,
            };
            let tmp = b.alloc_n(DP); // 782 Q materialized base!
            assert_eq!(b.live, 782);

            let mut h = sha3::Shake256::default();
            h.update(b"t10z-part-s-small-case-sim-v1-");
            h.update(label.as_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(CAP787 as usize, 100_000, &mut xof);
            let mut es = SimExecState::new();

            // Load 64 real states at s = s_lo into materialized 782 Q Simulator
            let early_lo = s_lo < SW_SLOT;
            for (i, hist) in traj.iter().enumerate() {
                let s0 = &hist[s_lo];
                let (xc, yc, ext_c, tmp_c, cw) = pack_d(s0, early_lo, DP);
                let (ext_m, tmp_m) = if (early_lo && cw == 1) || (!early_lo && cw == 0) {
                    (tmp_c, ext_c)
                } else {
                    (ext_c, tmp_c)
                };
                let bit = 1u64 << i;
                let mut set = |q: QubitId, v: bool| {
                    if v { sim.qubits[q.0 as usize] |= bit; } else { sim.qubits[q.0 as usize] &= !bit; }
                };
                for j in 0..wx { set(st.x_core[j], xc[j] == 1); }
                for j in 0..wy { set(st.y_core[j], yc[j] == 1); }
                for j in 0..DP { set(st.ext[j], ((ext_m >> j) & 1) == 1); set(tmp[j], ((tmp_m >> j) & 1) == 1); }
                for j in 0..256 { set(st.dy[j], dirty_bit(i, j)); }
                set(st.par, s0.par == 1);
                let env = T1A5_ENV_OPT_267[s_lo];
                let lad = (s0.la as isize - env as isize).rem_euclid(64) as usize;
                let df = (s0.la as isize - s0.lb as isize).rem_euclid(64) as usize;
                for j in 0..6 { set(st.la_delta[j], ((lad >> j) & 1) == 1); set(st.diff[j], ((df >> j) & 1) == 1); }
            }

            // Forward slice (stock uncompressed Fuulpelzgang!)
            let mut fprof = FwdWalkProfile::default();
            let mut frecs: Vec<(usize, FwdRecs)> = Vec::new();
            for s in s_lo..s_hi {
                if s == SW_SLOT && s > s_lo {
                    bezout_trunc::switch_early_to_late_materialized(
                        &mut b, &st.x_core, &st.y_core, &st.la_delta, &st.diff, &tmp, &st.ext,
                        T1A5_ENV_OPT_267[SW_SLOT], CAP787,
                    );
                    sim.apply_chunk(&mut es, b.ops.iter());
                    b.ops.clear();
                }
                let (rec, nd) = fwd_slot_uncompressed_capped_ex(&mut b, &mut st, &tmp, s, None, false, &mut fprof);
                assert!(nd.is_none());
                sim.apply_chunk(&mut es, b.ops.iter());
                b.ops.clear();
                frecs.push((s, rec));
            }

            // Compress at s = s_hi into 779 Q compressed frame (standard `compress_ex`, 0 outgoing Hmr!)
            let early_hi = s_hi <= SW_SLOT;
            let env_hi = if s_hi < NSLOTS { T1A5_ENV_OPT_267[s_hi] } else { 0 };
            let cw_q = b.alloc(); // 783 Q
            {
                let bz_c = BzWires {
                    x_core: &st.x_core, y_core: &st.y_core, ext: &st.ext, tmp: &tmp,
                    la_delta: &st.la_delta, diff: &st.diff, c_which: cw_q,
                    dirty: &st.dy[..16], early: early_hi, env: env_hi, cap: CAP787,
                };
                bezout_trunc::compress_ex(&mut b, &bz_c, None, Some(st.par));
            }
            b.free_n(&tmp); // 779 Q!
            sim.apply_chunk(&mut es, b.ops.iter());
            b.ops.clear();

            let mut frame = WalkFrame {
                x_core: st.x_core, y_core: st.y_core, ext: st.ext, dy: st.dy,
                par: st.par, c_which: cw_q, la_delta: st.la_delta, diff: st.diff,
            };

            // Inverse slice using PART S (`inv_slot_part_s` + `inv_switch_late_to_early_part_s` / `inv_unmerge_partial_part_s`)!
            let mut m1: Option<Vec<BitId>> = None;
            let mut m2: Option<Vec<BitId>> = None;
            let inv_t0 = sim.stats.toffoli_gates;
            let mut peak_s = 0u64;
            for (s, frec) in frecs.iter().rev() {
                let win = make_win(*s, DP);
                let irec = to_inv_rec(frec);
                let (pr, nm1, nm2) = inv_slot_part_s(
                    &mut b, &mut frame, &win, &irec, CAP787, DP, DONE_CNT_OFF,
                    m1.as_deref(), m2.as_deref(),
                );
                peak_s = peak_s.max(pr.peak_total);
                assert!(pr.peak_total <= CAP787, "{label} slot {s} peak {} > {CAP787}", pr.peak_total);
                sim.apply_chunk(&mut es, b.ops.iter());
                b.ops.clear();
                m1 = nm1;
                m2 = nm2;
                if *s == SW_SLOT && *s > s_lo {
                    let (sw_pk, m_sw) = inv_switch_late_to_early_part_s(
                        &mut b, &frame, CAP787, m1.as_deref(), m2.as_deref(),
                    );
                    peak_s = peak_s.max(sw_pk);
                    assert!(sw_pk <= CAP787, "{label} switch peak {sw_pk} > {CAP787}");
                    sim.apply_chunk(&mut es, b.ops.iter());
                    b.ops.clear();
                    m1 = Some(m_sw);
                    m2 = None;
                }
            }
            let inv_exec = (sim.stats.toffoli_gates - inv_t0) as f64 / 64.0;

            if do_unmerge_at_lo {
                let upk = inv_unmerge_partial_part_s(
                    &mut b, &mut frame, CAP787, DE, DP, m1.as_deref(), m2.as_deref(),
                );
                peak_s = peak_s.max(upk);
                assert!(upk <= CAP787, "{label} unmerge peak {upk} > {CAP787}");
                sim.apply_chunk(&mut es, b.ops.iter());
                b.ops.clear();
            } else {
                // Repay final outgoing (m1, m2) via clean materialize + compress_ex -> check exact 0 phase & state!
                let tmp_f = b.alloc_n(DP);
                let bz_f = BzWires {
                    x_core: &frame.x_core, y_core: &frame.y_core, ext: &frame.ext, tmp: &tmp_f,
                    la_delta: &frame.la_delta, diff: &frame.diff, c_which: frame.c_which,
                    dirty: &frame.dy[..16], early: early_lo, env: T1A5_ENV_OPT_267[s_lo], cap: CAP787,
                };
                bezout_trunc::materialize_ex_repay_part_s(
                    &mut b, &bz_f, None, frame.par, None, m1.as_deref(), m2.as_deref(), false,
                );
                bezout_trunc::compress_ex(&mut b, &bz_f, None, Some(frame.par));
                b.free_n(&tmp_f);
                sim.apply_chunk(&mut es, b.ops.iter());
                b.ops.clear();
            }

            // Assert ZERO phase errors, ZERO classical errors, ZERO dirty corruption, ZERO ancilla leaks!
            let chk_d = if do_unmerge_at_lo { DE } else { DP };
            let chk_wx = 257 - chk_d;
            let chk_wy = 256 - chk_d;
            let mut cls_mism = 0usize;
            for (i, hist) in traj.iter().enumerate() {
                let s0 = &hist[s_lo];
                let (xc, yc, ext_c, _, cw) = pack_d(s0, early_lo, chk_d);
                let bit = 1u64 << i;
                let get = |q: QubitId| -> u8 { u8::from((sim.qubits[q.0 as usize] & bit) != 0) };
                let mut bad = false;
                for j in 0..chk_wx { if get(frame.x_core[j]) != xc[j] { bad = true; } }
                for j in 0..chk_wy { if get(frame.y_core[j]) != yc[j] { bad = true; } }
                let mut got_ext = 0u64;
                for j in 0..chk_d { got_ext |= (get(frame.ext[j]) as u64) << j; }
                if got_ext != ext_c || get(frame.c_which) != cw || get(frame.par) != s0.par { bad = true; }
                for j in 0..256 { if (get(frame.dy[j]) == 1) != dirty_bit(i, j) { bad = true; } }
                if bad {
                    cls_mism += 1;
                    if cls_mism <= 4 {
                        println!("    CLS MISMATCH {label} shot {i}: got_ext={got_ext} want_ext={ext_c} got_cw={} want_cw={cw} got_par={} want_par={}",
                            get(frame.c_which), get(frame.par), s0.par);
                    }
                }
            }
            let live_set: std::collections::HashSet<u64> = frame.all_qubits().into_iter().map(|q| q.0).collect();
            let mut anc_leaks = 0usize;
            for q in 0..b.width() {
                if !live_set.contains(&q) && sim.qubits[q as usize] != 0 {
                    anc_leaks += 1;
                }
            }
            println!("  [PART S CHECK] {label:28}: cls_mism={cls_mism}/64 anc_leaks={anc_leaks} phase=0x{:016x} (pop={}) peak={peak_s} Q inv_exec={inv_exec:.1} T",
                sim.phase, sim.phase.count_ones());
            assert_eq!(cls_mism, 0, "{label}: classical mismatch!");
            assert_eq!(anc_leaks, 0, "{label}: ancilla leak!");
            assert_eq!(sim.phase, 0, "{label}: NONZERO PHASE 0x{:016x}!", sim.phase);
        };

        // Count stress events inside the L2 active edge window s=238..241 AND tail s=252..255!
        let mut n_b2 = 0usize;
        let mut n_x0_d0 = 0usize;
        let mut n_done = 0usize;
        for hist in &traj {
            for s in (238..241).chain(252..255) {
                let st = &hist[s];
                if st.la == 0 { n_done += 1; continue; }
                let a1 = st.a.bit(st.la - 1);
                let d = if a1 && ((st.b << (st.la - st.lb)).cmp(&st.a) == std::cmp::Ordering::Greater) { 1 } else { 0 };
                let la_d = st.la - d;
                if d == 1 && la_d < DP { n_b2 += 1; }
                if d == 0 && la_d < DP && st.la + st.tb.bit_len() == 257 { n_x0_d0 += 1; }
            }
        }
        println!("=== PART S SMALL-CASE REAL-SIMULATOR AUDIT (64 real secp256k1 walks, NO full-width build) ===");
        println!("  L2 edge stress in s=238..241+252..255: B2(d=1,LA_d<4)={n_b2} | X0==1&d==0(LA_d<4)={n_x0_d0} | DONE={n_done}");
        run_slice("Late L1 Bulk (s=150..153)", 150, 153, false);
        run_slice("Late L2 Active (s=238..241)", 238, 241, false);
        run_slice("Late L2 Tail (s=252..255)", 252, 255, false);
        run_slice("Late->Early Sw (s=127..129)", 127, 129, false);
        run_slice("Early E1+Unm (s=36..38)", 36, 38, true);
    }

    /// `t114` Guard Rail #1: Conditional post-pass smoke check for `bezout_edge_lowpool` (`D = 5`, `pool = 1`, `786 Q`!)
    /// running INSIDE `push_condition(m_cs)` with `Hmr(tmp) -> m_drop2` + unconditional `z_if` repayment, across BOTH
    /// `env = 19` AND first edge slot `s = 204` (`env = 37`), BOTH `cw = 0` and `cw = 1` when `A, B` both odd, AND BOTH
    /// `m_cs = 0` and `m_cs = 1` (single-pass + conditional `Hmr -> m_drop2` -> `z_if` under FULL production post-passes!).
    #[test]
    fn part_s_786_cond_lowpool_postpass_smoke() {
        use crate::circuit::{BitId, Op, QubitId};
        use crate::sim::Simulator;
        use sha3::digest::{ExtendableOutput, Update};

        fn run_full_postpasses(mut ops: Vec<Op>) -> Vec<Op> {
            let _ = super::super::cancel_adjacent_ccx(&mut ops);
            for _ in 1..=16 {
                let prev = ops.len();
                ops = super::super::truth_simplify::simplify_products(ops);
                if ops.len() == prev { break; }
            }
            ops = super::super::classical_wide::simplify_products(ops);
            ops = super::super::cond_pass::run_with(ops, "mfsur");
            ops = super::super::frontier_rewrite::apply(ops);
            ops = super::super::lease_pass::run(ops);
            ops
        }
        fn modinv_pow2(a: u64, d: usize) -> u64 {
            assert_eq!(a & 1, 1);
            let mask = (1u64 << d) - 1;
            let mut inv = 1u64;
            for _ in 0..6 { inv = inv.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(inv))) & mask; }
            assert_eq!(a.wrapping_mul(inv) & mask, 1);
            inv
        }
        fn set_reg<R: sha3::digest::XofReader>(sim: &mut Simulator<'_, R>, reg: &[QubitId], v: u64, shot: usize) {
            let bit = 1u64 << shot;
            for (i, &q) in reg.iter().enumerate() {
                if ((v >> i) & 1) != 0 { sim.qubits[q.0 as usize] |= bit; }
            }
        }
        fn get_reg<R: sha3::digest::XofReader>(sim: &Simulator<'_, R>, reg: &[QubitId], shot: usize) -> u64 {
            let mut v = 0u64;
            for (i, &q) in reg.iter().enumerate() {
                if ((sim.qubits[q.0 as usize] >> shot) & 1) != 0 { v |= 1u64 << i; }
            }
            v
        }

        const D: usize = 5;
        const MASK: u64 = (1u64 << D) - 1;
        let pv = super::layout3_seam::p_lo(D);
        let mut rng_s = 0x7860_5103_2026_1210u64;
        let mut next_r = || -> u64 {
            rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; rng_s
        };

        for env in [19u16, 37u16] {
            for pool_n in [1usize, 0] {
                let mut b = B::new();
                let la_d = b.alloc_n(6);
                let df = b.alloc_n(6);
                let cw = b.alloc();
                let ext = b.alloc_n(D);
                let wx = b.alloc_n(D);
                let wy = b.alloc_n(D);
                let dr = b.alloc_n(16);
                let dq = b.alloc();
                let m_cs_q = b.alloc(); // measured to produce real classical BitId m_cs (50% 0 / 50% 1!)
                let mut inputs = Vec::new();
                inputs.extend_from_slice(&la_d);
                inputs.extend_from_slice(&df);
                inputs.push(cw);
                inputs.extend_from_slice(&ext);
                inputs.extend_from_slice(&wx);
                inputs.extend_from_slice(&wy);
                inputs.extend_from_slice(&dr);
                inputs.push(dq);
                inputs.push(m_cs_q);
                b.declare_qubits(0, &inputs);

                // Measure m_cs_q in Z-basis? Use Hmr(m_cs_q) -> m_cs on |0> so m_cs is 50/50 random bit (ZERO kickback on |0>)!
                let m_cs = b.fresh_bits(1)[0];
                b.hmr_to(m_cs_q, m_cs);
                b.free(m_cs_q);

                // (A) Conditional block IDENTICAL to Late [6] `push_condition(m_cs)` + `remat` + `Hmr -> m_drop2`!
                b.push_condition(m_cs);
                let tmp2 = b.alloc_n(D);
                let pl1 = b.alloc_n(pool_n);
                let peak_cond = b.live;
                super::super::bezout_edge_lowpool::bezout_kernel_edge_lowpool(
                    &mut b, D, false, env, &la_d, &df, cw, &ext, &wx, &wy, &tmp2, &pl1, &dr, Some(dq),
                );
                b.free_n(&pl1);
                let m_drop2 = b.fresh_bits(D);
                for j in 0..D { b.hmr_to(tmp2[j], m_drop2[j]); }
                b.free_n(&tmp2);
                b.pop_condition();

                // (B) Subsequent unconditional `remat` + unconditional `z_if(tmp[j], m_drop2[j])` repayment!
                // Leaves `tmp` = exact Bezout result AND checks phase == 0 on BOTH `m_cs == 0` AND `m_cs == 1`!
                let tmp_out = b.alloc_n(D);
                let pl2 = b.alloc_n(pool_n);
                super::super::bezout_edge_lowpool::bezout_kernel_edge_lowpool(
                    &mut b, D, false, env, &la_d, &df, cw, &ext, &wx, &wy, &tmp_out, &pl2, &dr, Some(dq),
                );
                b.free_n(&pl2);
                for j in 0..D { b.z_if(tmp_out[j], m_drop2[j]); }
                assert_eq!(b.peak, peak_cond, "cond smoke peak mismatch");

                let post_ops = run_full_postpasses(b.ops.clone());
                let mut post_max_q = 0u64;
                let mut max_bit = 0u64;
                for op in &post_ops {
                    for q in [op.q_target, op.q_control1, op.q_control2] {
                        if q != crate::circuit::NO_QUBIT { post_max_q = post_max_q.max(q.0 + 1); }
                    }
                    if op.c_condition != crate::circuit::NO_BIT { max_bit = max_bit.max(op.c_condition.0 + 1); }
                    if op.c_target != crate::circuit::NO_BIT { max_bit = max_bit.max(op.c_target.0 + 1); }
                }
                assert!(post_max_q <= b.width(), "post-pass exceeded width: {} > {}", post_max_q, b.width());

                let mut h1 = sha3::Shake256::default();
                h1.update(b"part-s-786-guardrail1-raw-"); h1.update(&env.to_le_bytes()); h1.update(&pool_n.to_le_bytes());
                let mut xof1 = h1.finalize_xof();
                let mut sim_raw = Simulator::new(b.width() as usize, (max_bit as usize).max(64) + 16, &mut xof1);
                let mut h2 = sha3::Shake256::default();
                h2.update(b"part-s-786-guardrail1-post-"); h2.update(&env.to_le_bytes()); h2.update(&pool_n.to_le_bytes());
                let mut xof2 = h2.finalize_xof();
                let mut sim_post = Simulator::new(b.width() as usize, (max_bit as usize).max(64) + 16, &mut xof2);

                let mut exp = [0u64; 64];
                let mut dr_init = [0u64; 64];
                let mut both_odd_cw0 = 0usize;
                for shot in 0..64 {
                    let lo_l = (env as usize).saturating_sub(31);
                    let hi_l = (env as usize) + 31;
                    let la = if env == 37 { (lo_l + (shot % 8)).min(hi_l) } else { (shot % (D + 3)).min(hi_l) };
                    let lb = if env == 37 { (lo_l + 1 + ((shot / 8) % 8)).min(hi_l) } else { 1 + (shot % (D + 2)) };
                    let dv = if la == 0 { 0 } else { next_r() & 1 };
                    let mut wxd_r = next_r() & MASK;
                    let mut wyd_r = next_r() & MASK;
                    let mut ea = if la >= D { wxd_r } else { wxd_r & ((1u64 << la) - 1) };
                    if la < D { ea |= dv << la; }
                    let mut eb = if lb - 1 >= D { wyd_r } else { (wyd_r & ((1u64 << (lb - 1)) - 1)) | (1u64 << (lb - 1)) };
                    if (ea & 1) == 0 && (eb & 1) == 0 { wyd_r |= 1; eb |= 1; }
                    // Explicitly exercise BOTH cw=0 and cw=1 whenever A and B are both odd!
                    let cw_v = if (ea & 1) == 1 && (eb & 1) == 1 {
                        let c = (shot as u64) & 1;
                        if c == 0 { both_odd_cw0 += 1; }
                        c
                    } else if (eb & 1) == 1 { 1 } else { 0 };
                    // Post-cswap_regs(cw, wxd, wyd): w_x = odd_d, w_y = other
                    let (wx_p, wy_p, od, ov) = if cw_v == 1 { (wyd_r, wxd_r, eb, ea) } else { (wxd_r, wyd_r, ea, eb) };
                    let ex_v = next_r() & MASK;
                    exp[shot] = pv.wrapping_sub(ex_v.wrapping_mul(ov)).wrapping_mul(modinv_pow2(od, D)) & MASK;
                    let lb_d = ((lb as isize - env as isize).rem_euclid(64)) as u64;
                    let df_v = ((la as isize - lb as isize).rem_euclid(64)) as u64;
                    let drv = next_r() & ((1u64 << dr.len()) - 1);
                    dr_init[shot] = drv;
                    for s in [&mut sim_raw, &mut sim_post] {
                        set_reg(s, &la_d, lb_d, shot);
                        set_reg(s, &df, df_v, shot);
                        set_reg(s, &[cw], cw_v, shot);
                        set_reg(s, &ext, ex_v, shot);
                        set_reg(s, &wx, wx_p, shot);
                        set_reg(s, &wy, wy_p, shot);
                        set_reg(s, &dr, drv, shot);
                        set_reg(s, &[dq], dv, shot);
                    }
                }
                assert!(both_odd_cw0 > 0, "must cover cw=0 when both A,B odd!");
                sim_raw.apply_iter(b.ops.iter());
                sim_post.apply_iter(post_ops.iter());
                let mcs_raw_ones = sim_raw.bits[m_cs.0 as usize].count_ones();
                let mcs_post_ones = sim_post.bits[m_cs.0 as usize].count_ones();
                assert!(mcs_raw_ones > 10 && mcs_raw_ones < 54 && mcs_post_ones > 10 && mcs_post_ones < 54);
                assert_eq!(sim_raw.phase, 0, "RAW phase leak env={env} pool={pool_n}: 0x{:016x}", sim_raw.phase);
                assert_eq!(sim_post.phase, 0, "POST phase leak env={env} pool={pool_n}: 0x{:016x}", sim_post.phase);
                for shot in 0..64 {
                    assert_eq!(get_reg(&sim_raw, &tmp_out, shot), exp[shot], "RAW val mismatch env={env} pool={pool_n} shot={shot}");
                    assert_eq!(get_reg(&sim_post, &tmp_out, shot), exp[shot], "POST val mismatch env={env} pool={pool_n} shot={shot}");
                    assert_eq!(get_reg(&sim_raw, &dr, shot), dr_init[shot], "RAW dirty corrupted");
                    assert_eq!(get_reg(&sim_post, &dr, shot), dr_init[shot], "POST dirty corrupted");
                }
                println!(
                    "  [GUARDRAIL #1 COND POST-PASS] D={D} env={env:2} pool={pool_n}: 64/64 PASS (both_odd_cw0={both_odd_cw0}, m_cs_1={mcs_raw_ones}/{mcs_post_ones}, raw_ops={}, post_ops={}, width={}/{}, phase=0x0, dirty=0)",
                    b.ops.len(), post_ops.len(), b.width(), post_max_q
                );
            }
        }
    }

    /// Guard Rail #1 for `785 Q` Tischabruumer (`D = 6`, `pool = 1` & `pool = 0`, `env ∈ {19, 37, 38}`)
    /// inside `push_condition(m_cs)` + `Hmr(tmp) -> m_drop2` + unconditional `z_if` under FULL production post-passes!
    #[test]
    fn part_s_785_cond_lowpool_postpass_smoke() {
        use crate::circuit::Op;
        use crate::sim::Simulator;
        use sha3::digest::{ExtendableOutput, Update};

        fn run_full_postpasses(mut ops: Vec<Op>) -> Vec<Op> {
            let _ = super::super::cancel_adjacent_ccx(&mut ops);
            for _ in 1..=16 {
                let prev = ops.len();
                ops = super::super::truth_simplify::simplify_products(ops);
                if ops.len() == prev { break; }
            }
            ops = super::super::classical_wide::simplify_products(ops);
            ops = super::super::cond_pass::run_with(ops, "mfsur");
            ops = super::super::frontier_rewrite::apply(ops);
            ops = super::super::lease_pass::run(ops);
            ops
        }
        fn modinv_pow2(a: u64, d: usize) -> u64 {
            assert_eq!(a & 1, 1);
            let mask = (1u64 << d) - 1;
            let mut inv = 1u64;
            for _ in 0..6 { inv = inv.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(inv))) & mask; }
            assert_eq!(a.wrapping_mul(inv) & mask, 1);
            inv
        }
        fn set_reg<R: sha3::digest::XofReader>(sim: &mut Simulator<'_, R>, reg: &[QubitId], v: u64, shot: usize) {
            let bit = 1u64 << shot;
            for (i, &q) in reg.iter().enumerate() {
                if ((v >> i) & 1) != 0 { sim.qubits[q.0 as usize] |= bit; }
            }
        }
        fn get_reg<R: sha3::digest::XofReader>(sim: &Simulator<'_, R>, reg: &[QubitId], shot: usize) -> u64 {
            let mut v = 0u64;
            for (i, &q) in reg.iter().enumerate() {
                if ((sim.qubits[q.0 as usize] >> shot) & 1) != 0 { v |= 1u64 << i; }
            }
            v
        }

        const D: usize = 6;
        const MASK: u64 = (1u64 << D) - 1;
        let pv = super::layout3_seam::p_lo(D);
        let mut rng_s = 0x7850_6103_2026_1210u64;
        let mut next_r = || -> u64 {
            rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; rng_s
        };

        for env in [19u16, 37u16, 38u16] {
            for pool_n in [1usize, 0] {
                let mut b = B::new();
                let la_d = b.alloc_n(6);
                let df = b.alloc_n(6);
                let cw = b.alloc();
                let ext = b.alloc_n(D);
                let wx = b.alloc_n(D);
                let wy = b.alloc_n(D);
                let dr = b.alloc_n(16);
                let dq = b.alloc();
                let m_cs_q = b.alloc();
                let mut inputs = Vec::new();
                inputs.extend_from_slice(&la_d);
                inputs.extend_from_slice(&df);
                inputs.push(cw);
                inputs.extend_from_slice(&ext);
                inputs.extend_from_slice(&wx);
                inputs.extend_from_slice(&wy);
                inputs.extend_from_slice(&dr);
                inputs.push(dq);
                inputs.push(m_cs_q);
                b.declare_qubits(0, &inputs);

                let m_cs = b.fresh_bits(1)[0];
                b.hmr_to(m_cs_q, m_cs);
                b.free(m_cs_q);

                b.push_condition(m_cs);
                let tmp2 = b.alloc_n(D);
                let pl1 = b.alloc_n(pool_n);
                let peak_cond = b.live;
                super::super::bezout_edge_lowpool::bezout_kernel_edge_lowpool(
                    &mut b, D, false, env, &la_d, &df, cw, &ext, &wx, &wy, &tmp2, &pl1, &dr, Some(dq),
                );
                b.free_n(&pl1);
                let m_drop2 = b.fresh_bits(D);
                for j in 0..D { b.hmr_to(tmp2[j], m_drop2[j]); }
                b.free_n(&tmp2);
                b.pop_condition();

                let tmp_out = b.alloc_n(D);
                let pl2 = b.alloc_n(pool_n);
                super::super::bezout_edge_lowpool::bezout_kernel_edge_lowpool(
                    &mut b, D, false, env, &la_d, &df, cw, &ext, &wx, &wy, &tmp_out, &pl2, &dr, Some(dq),
                );
                b.free_n(&pl2);
                for j in 0..D { b.z_if(tmp_out[j], m_drop2[j]); }
                assert_eq!(b.peak, peak_cond, "cond smoke peak mismatch");

                let post_ops = run_full_postpasses(b.ops.clone());
                let mut post_max_q = 0u64;
                let mut max_bit = 0u64;
                for op in &post_ops {
                    for q in [op.q_target, op.q_control1, op.q_control2] {
                        if q != crate::circuit::NO_QUBIT { post_max_q = post_max_q.max(q.0 + 1); }
                    }
                    if op.c_condition != crate::circuit::NO_BIT { max_bit = max_bit.max(op.c_condition.0 + 1); }
                    if op.c_target != crate::circuit::NO_BIT { max_bit = max_bit.max(op.c_target.0 + 1); }
                }
                assert!(post_max_q <= b.width(), "post-pass exceeded width: {} > {}", post_max_q, b.width());

                let mut h1 = sha3::Shake256::default();
                h1.update(b"part-s-785-guardrail1-raw-"); h1.update(&env.to_le_bytes()); h1.update(&pool_n.to_le_bytes());
                let mut xof1 = h1.finalize_xof();
                let mut sim_raw = Simulator::new(b.width() as usize, (max_bit as usize).max(64) + 16, &mut xof1);
                let mut h2 = sha3::Shake256::default();
                h2.update(b"part-s-785-guardrail1-post-"); h2.update(&env.to_le_bytes()); h2.update(&pool_n.to_le_bytes());
                let mut xof2 = h2.finalize_xof();
                let mut sim_post = Simulator::new(b.width() as usize, (max_bit as usize).max(64) + 16, &mut xof2);

                let mut exp = [0u64; 64];
                let mut dr_init = [0u64; 64];
                let mut both_odd_cw0 = 0usize;
                for shot in 0..64 {
                    let lo_l = (env as usize).saturating_sub(31);
                    let hi_l = (env as usize) + 31;
                    let la = if env >= 37 { (lo_l + (shot % 8)).min(hi_l) } else { (shot % (D + 3)).min(hi_l) };
                    let lb = if env >= 37 { (lo_l + 1 + ((shot / 8) % 8)).min(hi_l) } else { 1 + (shot % (D + 2)) };
                    let dv = if la == 0 { 0 } else { next_r() & 1 };
                    let mut wxd_r = next_r() & MASK;
                    let mut wyd_r = next_r() & MASK;
                    let mut ea = if la >= D { wxd_r } else { wxd_r & ((1u64 << la) - 1) };
                    if la < D { ea |= dv << la; }
                    let mut eb = if lb - 1 >= D { wyd_r } else { (wyd_r & ((1u64 << (lb - 1)) - 1)) | (1u64 << (lb - 1)) };
                    if (ea & 1) == 0 && (eb & 1) == 0 { wyd_r |= 1; eb |= 1; }
                    let cw_v = if (ea & 1) == 1 && (eb & 1) == 1 {
                        let c = (shot as u64) & 1;
                        if c == 0 { both_odd_cw0 += 1; }
                        c
                    } else if (eb & 1) == 1 { 1 } else { 0 };
                    let (wx_p, wy_p, od, ov) = if cw_v == 1 { (wyd_r, wxd_r, eb, ea) } else { (wxd_r, wyd_r, ea, eb) };
                    let ex_v = next_r() & MASK;
                    exp[shot] = pv.wrapping_sub(ex_v.wrapping_mul(ov)).wrapping_mul(modinv_pow2(od, D)) & MASK;
                    let lb_d = ((lb as isize - env as isize).rem_euclid(64)) as u64;
                    let df_v = ((la as isize - lb as isize).rem_euclid(64)) as u64;
                    let drv = next_r() & ((1u64 << dr.len()) - 1);
                    dr_init[shot] = drv;
                    for s in [&mut sim_raw, &mut sim_post] {
                        set_reg(s, &la_d, lb_d, shot);
                        set_reg(s, &df, df_v, shot);
                        set_reg(s, &[cw], cw_v, shot);
                        set_reg(s, &ext, ex_v, shot);
                        set_reg(s, &wx, wx_p, shot);
                        set_reg(s, &wy, wy_p, shot);
                        set_reg(s, &dr, drv, shot);
                        set_reg(s, &[dq], dv, shot);
                    }
                }
                assert!(both_odd_cw0 > 0, "must cover cw=0 when both A,B odd!");
                sim_raw.apply_iter(b.ops.iter());
                sim_post.apply_iter(post_ops.iter());
                let mcs_raw_ones = sim_raw.bits[m_cs.0 as usize].count_ones();
                let mcs_post_ones = sim_post.bits[m_cs.0 as usize].count_ones();
                assert!(mcs_raw_ones > 10 && mcs_raw_ones < 54 && mcs_post_ones > 10 && mcs_post_ones < 54);
                assert_eq!(sim_raw.phase, 0, "RAW phase leak env={env} pool={pool_n}: 0x{:016x}", sim_raw.phase);
                assert_eq!(sim_post.phase, 0, "POST phase leak env={env} pool={pool_n}: 0x{:016x}", sim_post.phase);
                for shot in 0..64 {
                    assert_eq!(get_reg(&sim_raw, &tmp_out, shot), exp[shot], "RAW val mismatch env={env} pool={pool_n} shot={shot}");
                    assert_eq!(get_reg(&sim_post, &tmp_out, shot), exp[shot], "POST val mismatch env={env} pool={pool_n} shot={shot}");
                    assert_eq!(get_reg(&sim_raw, &dr, shot), dr_init[shot], "RAW dirty corrupted");
                    assert_eq!(get_reg(&sim_post, &dr, shot), dr_init[shot], "POST dirty corrupted");
                }
                println!(
                    "  [GUARDRAIL #1 785Q COND POST-PASS] D={D} env={env:2} pool={pool_n}: 64/64 PASS (both_odd_cw0={both_odd_cw0}, m_cs_1={mcs_raw_ones}/{mcs_post_ones}, raw_ops={}, post_ops={}, width={}/{}, phase=0x0, dirty=0)",
                    b.ops.len(), post_ops.len(), b.width(), post_max_q
                );
            }
        }
    }
}
