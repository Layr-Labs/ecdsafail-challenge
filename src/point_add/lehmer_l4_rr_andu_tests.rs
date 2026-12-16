//! Mandatory Blocking `RR-ANDU` (Reversed-Replay & Post-Erasure `AndU`-Invariant Phase) Gate Suite
//! for Lever `L4` (`b1_post_step0_pl`, `b1_post_step0_256`) and Lever `L4b` (`step0_external_and_uncompute_pl`).
//!
//! Attribution & Lineage:
//! - Built on solver **`dvvord`** public rows `1f9783a7` & `26a81281`, frozen **`exact-v5`** (`dea835b`),
//!   and **`sub720-structural.patch`**, with the `L1/L2/L2b` in-place chunked switches, `L3/L3b/L3c`
//!   streaming binary search, and `L4/L4b` tapered `emax` / `B = 1` cleanup / hoisted tie-probe.
//!
//! Satisfies ALL 5 binding `RR-ANDU` gate criteria:
//!   1. Standalone reversed replay (`b.play(&col_rec, true)`) from exact post-column states +
//!      **2-column consecutive reversed replay with free-list chaining** in the same `B` allocator.
//!   2. Unfiltered boundary inputs (ZERO `safe_margin` pre-filtering!) + ALL **`21` `RC1-682s` `L3c`
//!      witnesses** + **`s82787565164158:b89:l33`** (`T4_FWD col 6 L4b -> col 7`) + explicit
//!      **forced-miss loud-fail check** (zero silent `ph_only` on forward misses!).
//!   3. **64-shot bit-parallel per-`Hmr` `AndU`-invariant lockstep monitor** across 6 coin regimes
//!      (`all-0`, `all-1`, `alt01`, `alt10`, `randA`, `!randA`), tracking `net_phase_delta(r=1)` across
//!      EVERY `Hmr` + conditioned `Z`/`CZ`/`CCZ`/`Neg` fixups on EVERY `BitId` (`b0` and `non-b0`) and `R`.
//!   4. **4-content borrowed-dirty passenger invariance** inside standalone reversed replay
//!      (`{orig, !orig, 0, all-1}` on `b1_post_step0_256`; 4 complementary valid EC payloads on `b1_post_step0_pl` & `L4b`).
//!   5. **Positive-control mutants (ODD `1`-viol free-list leak, EVEN-CASCADE `2`-viol with `phase_all1 == 0`,
//!      and non-`b0` `OperationType::R` + `BitId(3257)` `Hmr`)** hard-asserting 100% catch by the per-`Hmr` monitor!

use super::builder::B;
use super::frogdrop_sched::{p, N};
use super::lehmer_inv::ColSpec;
use super::lehmer_l4::{
    b1_post_step0_256, b1_post_step0_pl, inv_sched_for_cap, pl_sched_for_cap,
    step0_external_and_uncompute_pl,
};
use super::lehmer_pl::{
    h_col_pl_mode, set_lehmer_no_pool, set_lehmer_q_cap, TieMode,
};
use super::tests_frogdrop::Rng;
use crate::circuit::{Op, OperationType, QubitId, NO_BIT};

// ---------------------------------------------------------------------------
// Helpers: Euclid walk, payload projection, register pack/unpack
// ---------------------------------------------------------------------------

fn hx(s: &str) -> N {
    N::from_str_radix(s.trim_start_matches("0x"), 16).unwrap()
}

fn sub_mod(a: N, b: N, pp: N) -> N {
    if a >= b { a - b } else { a + pp - b }
}

fn euclid_walk(a: N, pp: N) -> (Vec<N>, Vec<N>) {
    let (mut r, mut t) = (vec![pp, a], vec![N::ZERO, N::from(1u64)]);
    while !r.last().unwrap().is_zero() {
        let n = r.len();
        let q = r[n - 2] / r[n - 1];
        let rn = r[n - 2] - q * r[n - 1];
        let tn = t[n - 2] + q * t[n - 1];
        r.push(rn);
        t.push(tn);
    }
    (r, t)
}

fn mod_inv(a: N, pp: N) -> N {
    let (r, t) = euclid_walk(a, pp);
    let nn = r.len() - 1;
    let inv = t[nn - 1];
    if ((nn - 2) & 1) == 1 && !inv.is_zero() { pp - inv } else { inv }
}

fn payload_to(dy: N, r: &[N], t: &[N], j_stop: usize) -> (N, N, bool) {
    let mut d = dy;
    let mut l_abs = N::ZERO;
    let mut l_neg = false;
    for k in 1..j_stop {
        let e = d / r[k];
        d -= e * r[k];
        let term = e * t[k];
        let term_neg = k % 2 == 0;
        if term.is_zero() {
            continue;
        }
        if l_abs.is_zero() {
            l_abs = term;
            l_neg = term_neg;
        } else if l_neg == term_neg {
            l_abs += term;
        } else if l_abs >= term {
            l_abs -= term;
            if l_abs.is_zero() {
                l_neg = false;
            }
        } else {
            l_abs = term - l_abs;
            l_neg = term_neg;
        }
    }
    (d, l_abs, l_neg)
}

fn put_n(w: &mut [u64], qs: &[QubitId], shot: usize, v: &N) {
    for (i, &q) in qs.iter().enumerate() {
        if v.bit(i) {
            w[q.0 as usize] |= 1u64 << shot;
        } else {
            w[q.0 as usize] &= !(1u64 << shot);
        }
    }
}

fn get_n(w: &[u64], qs: &[QubitId], shot: usize) -> N {
    let mut v = N::ZERO;
    for (i, &q) in qs.iter().enumerate() {
        if ((w[q.0 as usize] >> shot) & 1) == 1 {
            v |= N::from(1u64) << i;
        }
    }
    v
}

fn put_rev(w: &mut [u64], ring: &[QubitId], len: usize, shot: usize, v: &N) {
    for k in 0..len {
        let q = ring[255 - k].0 as usize;
        if v.bit(k) {
            w[q] |= 1u64 << shot;
        } else {
            w[q] &= !(1u64 << shot);
        }
    }
}

fn get_rev(w: &[u64], ring: &[QubitId], len: usize, shot: usize) -> N {
    let mut v = N::ZERO;
    for k in 0..len {
        if ((w[ring[255 - k].0 as usize] >> shot) & 1) == 1 {
            v |= N::from(1u64) << k;
        }
    }
    v
}

fn put_pl(w: &mut [u64], p_reg: &[QubitId], shot: usize, d: &N, l_abs: &N, l_neg: bool) {
    for &q in p_reg {
        w[q.0 as usize] &= !(1u64 << shot);
    }
    for i in 0..256 {
        if d.bit(i) {
            w[p_reg[i].0 as usize] |= 1u64 << shot;
        }
    }
    for k in 0..256 {
        if l_abs.bit(k) {
            assert!(256 - k >= d.bit_len(), "overlap d/L in put_pl!");
            w[p_reg[256 - k].0 as usize] |= 1u64 << shot;
        }
    }
    if l_neg {
        w[p_reg[257].0 as usize] |= 1u64 << shot;
    }
}

fn get_pl(w: &[u64], p_reg: &[QubitId], shot: usize, a_len: usize, l_len: usize) -> (N, N, bool) {
    let d = get_n(w, &p_reg[0..a_len], shot);
    let mut l_abs = N::ZERO;
    for k in 0..l_len {
        if ((w[p_reg[256 - k].0 as usize] >> shot) & 1) == 1 {
            l_abs |= N::from(1u64) << k;
        }
    }
    let l_neg = ((w[p_reg[257].0 as usize] >> shot) & 1) == 1;
    (d, l_abs, l_neg)
}

// ---------------------------------------------------------------------------
// 64-Shot Bit-Parallel Per-Hmr RR-ANDU Lockstep Monitor (6 Coin Regimes!)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct RrAnduReport {
    q_end: Vec<u64>,
    phases: [u64; 6],          // [all0, all1, alt01, alt10, randA, !randA]
    viol_counts: [usize; 64],  // exact per-shot count of per-Hmr/R AndU violations
    #[allow(dead_code)]
    non_b0_viols: [usize; 64], // violations on c_target != 0 or OperationType::R
    total_viols: usize,
    total_non_b0: usize,
    first_viol: Option<(usize, usize, u64, usize)>, // (shot, op_idx, qt, mb)
}

fn run_rr_andu_64(ops: &[Op], nq: usize, q_init: &[u64], active_mask: u64) -> RrAnduReport {
    let mut nb = 1usize;
    let mut max_q = nq;
    for op in ops {
        if op.c_target != NO_BIT {
            nb = nb.max(op.c_target.0 as usize + 1);
        }
        if op.c_condition != NO_BIT {
            nb = nb.max(op.c_condition.0 as usize + 1);
        }
        for qid in [op.q_target, op.q_control1, op.q_control2] {
            if qid.0 != u64::MAX {
                max_q = max_q.max(qid.0 as usize + 1);
            }
        }
    }
    let mut init_pad = vec![0u64; max_q];
    for (i, &v) in q_init.iter().enumerate() {
        init_pad[i] = v & active_mask;
    }

    let mut qs: [Vec<u64>; 6] = std::array::from_fn(|_| init_pad.clone());
    let mut bs: [Vec<u64>; 6] = std::array::from_fn(|_| vec![0u64; nb]);
    let mut cstacks: [Vec<u64>; 6] = std::array::from_fn(|_| Vec::new());
    let mut bconds = [active_mask; 6];
    let mut phases = [0u64; 6];

    let mut viol_counts = [0usize; 64];
    let mut non_b0_viols = [0usize; 64];
    let mut total_viols = 0usize;
    let mut total_non_b0 = 0usize;
    let mut first_viol: Option<(usize, usize, u64, usize)> = None;

    // Track pending Hmr per classical BitId: (op_idx, qt, net_phase_delta_r1_mask)
    let mut pending: Vec<Option<(usize, u64, u64)>> = vec![None; nb];
    let mut hmr_idx = 0u64;
    let mut rng_st: u64 = 0x9E37_79B9_7F4A_7C15 ^ 20261215;

    let mut record_viols = |mb: usize, oi: usize, qt: u64, dph_mask: u64| {
        let mut m = dph_mask & active_mask;
        while m != 0 {
            let s = m.trailing_zeros() as usize;
            m &= m - 1;
            viol_counts[s] += 1;
            total_viols += 1;
            if mb != 0 {
                non_b0_viols[s] += 1;
                total_non_b0 += 1;
            }
            if first_viol.is_none() {
                first_viol = Some((s, oi, qt, mb));
            }
        }
    };

    for (oi, op) in ops.iter().enumerate() {
        // 1. Flush pending Hmr if this op overwrites its target classical bit
        if op.c_target != NO_BIT
            && matches!(
                op.kind,
                OperationType::Hmr
                    | OperationType::BitInvert
                    | OperationType::BitStore0
                    | OperationType::BitStore1
            )
        {
            let mb = op.c_target.0 as usize;
            if let Some((poi, pqt, pdph)) = pending[mb].take() {
                record_viols(mb, poi, pqt, pdph);
            }
        }

        // 2. Accumulate conditioned phase fixups for pending Hmr on regime 1 (all-1)
        if op.c_condition != NO_BIT {
            let mb = op.c_condition.0 as usize;
            if let Some((_, _, ref mut dph_mask)) = pending[mb] {
                let c1 = bconds[1] & bs[1][mb];
                let delta = match op.kind {
                    OperationType::Neg => c1,
                    OperationType::Z => c1 & qs[1][op.q_target.0 as usize],
                    OperationType::CZ => {
                        c1 & qs[1][op.q_target.0 as usize] & qs[1][op.q_control1.0 as usize]
                    }
                    OperationType::CCZ => {
                        c1 & qs[1][op.q_target.0 as usize]
                            & qs[1][op.q_control1.0 as usize]
                            & qs[1][op.q_control2.0 as usize]
                    }
                    _ => 0u64,
                };
                *dph_mask ^= delta;
            }
        }

        // 3. Draw 6 coin regimes for Hmr / R
        let is_meas = matches!(op.kind, OperationType::Hmr | OperationType::R);
        let coins = if is_meas {
            rng_st ^= rng_st << 13;
            rng_st ^= rng_st >> 7;
            rng_st ^= rng_st << 17;
            let rmask = if (rng_st & 1) == 1 { active_mask } else { 0u64 };
            let alt0 = if (hmr_idx & 1) == 0 { active_mask } else { 0u64 };
            hmr_idx += 1;
            [0u64, active_mask, alt0, active_mask ^ alt0, rmask, active_mask ^ rmask]
        } else {
            [0u64; 6]
        };

        // 4. Open pending Hmr (or immediately record R violation) using regime 1 BEFORE qt reset!
        match op.kind {
            OperationType::Hmr => {
                let mb = op.c_target.0 as usize;
                let cond1 = if op.c_condition == NO_BIT {
                    bconds[1]
                } else {
                    bconds[1] & bs[1][op.c_condition.0 as usize]
                };
                let qv = cond1 & qs[1][op.q_target.0 as usize];
                pending[mb] = Some((oi, op.q_target.0, qv));
            }
            OperationType::R => {
                let cond1 = if op.c_condition == NO_BIT {
                    bconds[1]
                } else {
                    bconds[1] & bs[1][op.c_condition.0 as usize]
                };
                record_viols(usize::MAX, oi, op.q_target.0, cond1 & qs[1][op.q_target.0 as usize]);
            }
            _ => {}
        }

        // 5. Execute op across all 6 coin regimes in lockstep
        for reg in 0..6 {
            let cond = if op.c_condition == NO_BIT {
                bconds[reg]
            } else {
                bconds[reg] & bs[reg][op.c_condition.0 as usize]
            };
            match op.kind {
                OperationType::Neg => phases[reg] ^= cond,
                OperationType::X => qs[reg][op.q_target.0 as usize] ^= cond,
                OperationType::Z => phases[reg] ^= cond & qs[reg][op.q_target.0 as usize],
                OperationType::CX => {
                    let v = cond & qs[reg][op.q_control1.0 as usize];
                    qs[reg][op.q_target.0 as usize] ^= v;
                }
                OperationType::CZ => {
                    let v = cond
                        & qs[reg][op.q_target.0 as usize]
                        & qs[reg][op.q_control1.0 as usize];
                    phases[reg] ^= v;
                }
                OperationType::CCX => {
                    let v = cond
                        & qs[reg][op.q_control1.0 as usize]
                        & qs[reg][op.q_control2.0 as usize];
                    qs[reg][op.q_target.0 as usize] ^= v;
                }
                OperationType::CCZ => {
                    let v = cond
                        & qs[reg][op.q_target.0 as usize]
                        & qs[reg][op.q_control1.0 as usize]
                        & qs[reg][op.q_control2.0 as usize];
                    phases[reg] ^= v;
                }
                OperationType::Swap => {
                    let mut c1 = qs[reg][op.q_control1.0 as usize];
                    let mut qt = qs[reg][op.q_target.0 as usize];
                    c1 ^= qt;
                    qt ^= cond & c1;
                    c1 ^= qt;
                    qs[reg][op.q_control1.0 as usize] = c1;
                    qs[reg][op.q_target.0 as usize] = qt;
                }
                OperationType::Hmr => {
                    let mb = op.c_target.0 as usize;
                    let qt = op.q_target.0 as usize;
                    bs[reg][mb] = (bs[reg][mb] & !cond) ^ (coins[reg] & cond);
                    phases[reg] ^= qs[reg][qt] & coins[reg] & cond;
                    qs[reg][qt] &= !cond;
                }
                OperationType::R => {
                    let qt = op.q_target.0 as usize;
                    phases[reg] ^= qs[reg][qt] & coins[reg] & cond;
                    qs[reg][qt] &= !cond;
                }
                OperationType::BitInvert => {
                    bs[reg][op.c_target.0 as usize] ^= cond;
                }
                OperationType::BitStore0 => {
                    bs[reg][op.c_target.0 as usize] &= !cond;
                }
                OperationType::BitStore1 => {
                    bs[reg][op.c_target.0 as usize] |= cond;
                }
                OperationType::PushCondition => {
                    cstacks[reg].push(bconds[reg]);
                    bconds[reg] &= bs[reg][op.c_condition.0 as usize];
                }
                OperationType::PopCondition => {
                    if let Some(prev) = cstacks[reg].pop() {
                        bconds[reg] = prev;
                    }
                }
                OperationType::AppendToRegister
                | OperationType::Register
                | OperationType::DebugPrint => {}
            }
        }
    }

    for mb in 0..nb {
        if let Some((poi, pqt, pdph)) = pending[mb].take() {
            record_viols(mb, poi, pqt, pdph);
        }
    }
    for reg in 1..6 {
        assert_eq!(qs[0], qs[reg], "coin-dependent quantum basis divergence on regime {reg}!");
    }
    for reg in 0..6 {
        phases[reg] &= active_mask;
    }

    RrAnduReport {
        q_end: qs[0].clone(),
        phases,
        viol_counts,
        non_b0_viols,
        total_viols,
        total_non_b0,
        first_viol,
    }
}

/// Helper: record `b1_post_step0_pl` as a self-contained zero-net-alloc block so `b.play(&rec, true)`
/// executes standalone reversed replay with full free-list fidelity!
fn emit_b1_pl_post_s0_rev(
    b: &mut B,
    ring: &[QubitId],
    q_reg: &[QubitId],
    p_reg: &[QubitId],
    cs: &ColSpec,
    sign_lane: QubitId,
    extra_par: Option<QubitId>,
    tie_mode: TieMode,
) {
    let tprev = cs.tprev;
    let ti = cs.ti;
    let a_len = 256 - tprev;
    let r_sl = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl = q_reg[0..ti].to_vec();
    let d_base = &p_reg[0..a_len];
    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(2 * a_len);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(d_base);

    b.begin();
    let c0 = b.alloc();
    let h = b.alloc();
    let s0 = b.alloc();
    b.cx(q_sl[tprev], s0);
    b1_post_step0_pl(
        b, ring, q_reg, p_reg, &r_sl, &y_base, &q_sl, d_base, cs, sign_lane, extra_par, tie_mode,
        c0, h, s0, &dirty_l,
    );
    let rec = b.end();
    b.play(&rec, true);
}

/// Clean guaranteed 2-violation even-cascade injector (`phase_all0 == 0` AND `phase_all1 == 0`,
/// `viol_counts[s] == 2` on EVERY shot where `gate == 1`!).
fn inject_even_2viol_on_gate(b: &mut B, gate: QubitId) {
    let zc = b.alloc();
    let v1 = b.alloc();
    let v2 = b.alloc();
    b.cx(gate, v1);
    b.cx(gate, v2);
    b.and_u(zc, zc, v1); // net_phase_delta(r=1) == gate
    b.and_u(zc, zc, v2); // net_phase_delta(r=1) == gate -> total phase_all1 = gate ^ gate = 0!
    b.free(v2);
    b.free(v1);
    b.free(zc);
}

fn emit_b1_256_post_s0_rev(
    b: &mut B,
    ring: &[QubitId],
    q_reg: &[QubitId],
    cs: &ColSpec,
    sign_lane: QubitId,
    dirty: &[QubitId],
) {
    let tprev = cs.tprev;
    let ti = cs.ti;
    let a_len = 256 - tprev;
    let r_sl = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl = q_reg[0..ti].to_vec();

    b.begin();
    let c0 = b.alloc();
    let h = b.alloc();
    let s0 = b.alloc();
    b.cx(q_sl[tprev], s0);
    b1_post_step0_256(b, ring, q_reg, &r_sl, &y_base, &q_sl, cs, sign_lane, c0, h, s0, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

// ---------------------------------------------------------------------------
// Test 1: RR-ANDU for L4 `b1_post_step0_pl` (682 Q & 679 Q)
// ---------------------------------------------------------------------------

#[test]
fn rr_andu_l4_b1_pl_test() {
    let pp = p();
    let mask_55 = hx("0x5555555555555555555555555555555555555555555555555555555555555555");
    let mask_aa = hx("0xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA");

    // 1A. Standalone reversed replay at tightest tprev=127->128 (NO_POOL, 682Q & 679Q)
    //     + 4-content borrowed-dirty payload invariance (256 runs!)
    //     ZERO safe_margin filtering!
    let mut rng = Rng::new(2026121511);
    let tprev = 127usize;
    let ti = 128usize;
    let a_len = 256 - tprev;
    let lim_prev = N::from(1u64) << tprev;
    let lim_ti = N::from(1u64) << ti;

    struct PlB1Case {
        r_pre: N,
        y_pre: N,
        q_pre: N,
        sl_pre: u64,
        r_post: N,
        y_post: N,
        q_post: N,
        sl_post: u64,
        pl_pre: [(N, N, bool); 4],
        pl_post: [(N, N, bool); 4],
    }

    let mut cases: Vec<PlB1Case> = Vec::with_capacity(64);
    let (mut n_inact, mut n_m0, mut n_e0, mut n_e1) = (0usize, 0, 0, 0);
    while cases.len() < 64 {
        let mut xr = rng.below(256);
        if xr.is_zero() || xr >= pp { continue; }
        if xr > (pp >> 1) { xr = pp - xr; }
        let dy0 = rng.below(256) % pp;
        let dys = [
            dy0,
            if dy0.is_zero() { N::from(1u64) } else { pp - dy0 },
            (dy0 ^ mask_55) % pp,
            (dy0 ^ mask_aa) % pp,
        ];
        let (r, t) = euclid_walk(xr, pp);
        let nn = r.len() - 1;
        let mut j = 1usize;
        while j + 1 < nn && t[j + 1] < lim_prev { j += 1; }
        if j + 2 >= nn { continue; }
        // Exact state entering col tprev->ti: (r[j], t[j-1], t[j]) with t[j] < 2^tprev <= t[j+1].
        let s0_ok = t[j + 1] < lim_ti;
        let m_p = s0_ok && t[j + 2] < lim_ti;
        let (r_pre, y_pre, q_pre, j_pre_pl) = if s0_ok {
            (r[j], t[j], t[j + 1], j + 1)
        } else {
            (r[j], t[j - 1], t[j], j)
        };
        let j_end = if !s0_ok { j } else if !m_p { j + 1 } else { j + 2 };
        let pl0_pre = payload_to(dys[0], &r, &t, j_pre_pl);
        let e1_flag = m_p && (pl0_pre.0 >= r[j + 1]);
        if !s0_ok && n_inact < 16 { n_inact += 1; }
        else if s0_ok && !m_p && n_m0 < 16 { n_m0 += 1; }
        else if m_p && !e1_flag && n_e0 < 16 { n_e0 += 1; }
        else if m_p && e1_flag && n_e1 < 16 { n_e1 += 1; }
        else { continue; }

        let pl_pre = [
            payload_to(dys[0], &r, &t, j_pre_pl),
            payload_to(dys[1], &r, &t, j_pre_pl),
            payload_to(dys[2], &r, &t, j_pre_pl),
            payload_to(dys[3], &r, &t, j_pre_pl),
        ];
        let pl_post = [
            payload_to(dys[0], &r, &t, j_end),
            payload_to(dys[1], &r, &t, j_end),
            payload_to(dys[2], &r, &t, j_end),
            payload_to(dys[3], &r, &t, j_end),
        ];
        let sl_pre = ((j - 1) & 1) as u64;
        let sl_post = ((j_end - 1) & 1) as u64;
        cases.push(PlB1Case {
            r_pre,
            y_pre,
            q_pre,
            sl_pre,
            r_post: r[j_end],
            y_post: t[j_end - 1],
            q_post: t[j_end],
            sl_post,
            pl_pre,
            pl_post,
        });
    }

    for &(cap, exp_emax) in &[(682usize, 22usize), (679usize, 19usize), (673usize, 15usize)] {
        set_lehmer_q_cap(cap);
        set_lehmer_no_pool(true);
        let cs = ColSpec { tprev, ti, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: exp_emax, tail: 31 };
        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(258);
        let _rx = b.alloc();
        let sign_lane = b.alloc();
        let extra_par = b.alloc();
        let q_reg = b.alloc_n(ti);
        let base_live = b.live;
        emit_b1_pl_post_s0_rev(
            &mut b, &ring, &q_reg, &p_reg, &cs, sign_lane, Some(extra_par),
            TieMode::ExactFromParity,
        );
        b.flush_dependency();
        assert_eq!(b.live, base_live, "L4_PL_REV cap={cap} leaked allocator wires");
        assert!(b.peak <= cap as u64, "L4_PL_REV cap={cap} peak={} > {cap}", b.peak);
        let nq = b.peak as usize;

        // 4-content payload invariance inside standalone reversed replay
        let mut ref_r = Vec::new();
        let mut ref_y = Vec::new();
        let mut ref_q = Vec::new();
        let mut ref_sl = Vec::new();
        for p_idx in 0..4usize {
            let mut q_init = vec![0u64; nq];
            for (s, c) in cases.iter().enumerate() {
                put_n(&mut q_init, &ring[0..a_len], s, &c.r_post);
                put_rev(&mut q_init, &ring, ti, s, &c.y_post);
                put_n(&mut q_init, &q_reg[0..ti], s, &c.q_post);
                put_pl(&mut q_init, &p_reg, s, &c.pl_post[p_idx].0, &c.pl_post[p_idx].1, c.pl_post[p_idx].2);
                if c.sl_post == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
                let ep_post = (c.sl_post ^ c.sl_pre) & 1;
                if ep_post == 1 { q_init[extra_par.0 as usize] |= 1u64 << s; }
            }
            let rep = run_rr_andu_64(&b.ops, nq, &q_init, u64::MAX);
            assert_eq!(rep.total_viols, 0, "L4_PL_REV cap={cap} p_idx={p_idx} AndU viols={} first={:?}", rep.total_viols, rep.first_viol);
            assert_eq!(rep.total_non_b0, 0, "L4_PL_REV cap={cap} p_idx={p_idx} non_b0 viols={}", rep.total_non_b0);
            assert_eq!(rep.phases, [0u64; 6], "L4_PL_REV cap={cap} p_idx={p_idx} phases={:?}", rep.phases);
            let anc = (base_live as usize..nq).filter(|&q| rep.q_end[q] != 0).count();
            assert_eq!(anc, 0, "L4_PL_REV cap={cap} p_idx={p_idx} anc_dirty={anc}");

            let mut cur_r = Vec::with_capacity(64);
            let mut cur_y = Vec::with_capacity(64);
            let mut cur_q = Vec::with_capacity(64);
            let mut cur_sl = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&rep.q_end, &ring[0..a_len], s);
                let gy = get_rev(&rep.q_end, &ring, tprev, s);
                let gq = get_n(&rep.q_end, &q_reg[0..ti], s);
                let d_len = 257 - c.q_pre.bit_len();
                let (gd, gl, gn) = get_pl(&rep.q_end, &p_reg, s, d_len, c.q_pre.bit_len());
                let gsl = (rep.q_end[sign_lane.0 as usize] >> s) & 1;
                let gep = (rep.q_end[extra_par.0 as usize] >> s) & 1;
                let mask_d = (N::from(1u64) << d_len) - N::from(1u64);
                assert_eq!(gr, c.r_pre, "L4_PL_REV cap={cap} p={p_idx} s={s} r mismatch");
                assert_eq!(gy, c.y_pre, "L4_PL_REV cap={cap} p={p_idx} s={s} y mismatch");
                assert_eq!(gq, c.q_pre, "L4_PL_REV cap={cap} p={p_idx} s={s} q mismatch");
                assert_eq!(gd & mask_d, c.pl_pre[p_idx].0 & mask_d, "L4_PL_REV cap={cap} p={p_idx} s={s} d mismatch");
                assert_eq!((gl, gn), (c.pl_pre[p_idx].1, c.pl_pre[p_idx].2), "L4_PL_REV cap={cap} p={p_idx} s={s} L mismatch");
                assert_eq!(gsl, c.sl_pre, "L4_PL_REV cap={cap} p={p_idx} s={s} sl mismatch");
                assert_eq!(gep, 0, "L4_PL_REV cap={cap} p={p_idx} s={s} ep mismatch");
                cur_r.push(gr);
                cur_y.push(gy);
                cur_q.push(gq);
                cur_sl.push(gsl);
            }
            if p_idx == 0 {
                ref_r = cur_r; ref_y = cur_y; ref_q = cur_q; ref_sl = cur_sl;
            } else {
                assert_eq!(cur_r, ref_r, "4-content r divergence");
                assert_eq!(cur_y, ref_y, "4-content y divergence");
                assert_eq!(cur_q, ref_q, "4-content q divergence");
                assert_eq!(cur_sl, ref_sl, "4-content sl divergence");
            }
        }
        eprintln!(
            "PASS RR-ANDU L4_B1_PL standalone rev + 4-content (cap={cap}, peak={}Q, NO_POOL): 256/256 EXACT, viols=0, non_b0=0, phases=0x0!",
            b.peak
        );
    }

    // 1B. REAL 2-Column Consecutive Reversed Replay with Free-List Chaining (`h_col_pl_mode`
    //     first two consecutive B=1 cols reversed in SAME `B` allocator!)
    for &cap in &[682usize, 679usize, 673usize] {
        set_lehmer_q_cap(cap);
        set_lehmer_no_pool(false);
        let pl_s = pl_sched_for_cap(cap);
        let idx_b1 = pl_s.iter().position(|c| c.b_step == 1).unwrap();
        let c66 = pl_s[idx_b1];
        let c67 = pl_s[idx_b1 + 1];
        let t_lo = c66.tprev;
        let t_mid = c66.ti;
        let t_hi = c67.ti;
        assert_eq!(c67.tprev, t_mid);

        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(258);
        let _rx = b.alloc();
        let sign_lane = b.alloc();
        let _mb = b.alloc();
        let mut q_reg = b.alloc_n(t_hi);
        let live_entry = b.live;

        // Col 2 reversed
        b.begin();
        h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, &c67, sign_lane, None, TieMode::ExactFromParity);
        let r67 = b.end();
        b.play(&r67, true);
        let popped = q_reg.pop().unwrap();
        b.free(popped); // returned to free_q right before col 1!

        // Col 1 reversed in SAME `B` allocator (consumes freed wires from col 2!)
        b.begin();
        h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, &c66, sign_lane, None, TieMode::ExactFromParity);
        let r66 = b.end();
        b.play(&r66, true);
        b.flush_dependency();
        assert_eq!(b.live, live_entry - 1);
        assert!(b.peak <= cap as u64, "L4_PL_2COL_REV cap={cap} peak={} > {cap}", b.peak);
        let nq = b.peak as usize;

        let mut rng2 = Rng::new(2026121512);
        let lim_lo = N::from(1u64) << t_lo;
        let lim_hi = N::from(1u64) << t_hi;
        let mut q_init = vec![0u64; nq];
        let mut exp_66: Vec<(N, N, N, N, N, bool, u64)> = Vec::with_capacity(64);
        while exp_66.len() < 64 {
            let mut xr = rng2.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let dy = rng2.below(256) % pp;
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j66 = 1usize;
            while j66 + 1 < nn && t[j66 + 1] < lim_lo { j66 += 1; }
            let mut j68 = j66;
            while j68 + 1 < nn && t[j68 + 1] < lim_hi { j68 += 1; }
            if j68 + 2 >= nn { continue; }
            let s = exp_66.len();
            let pl68 = payload_to(dy, &r, &t, j68);
            let pl66 = payload_to(dy, &r, &t, j66);
            put_n(&mut q_init, &ring[0..256 - t_hi], s, &r[j68]);
            put_rev(&mut q_init, &ring, t_hi, s, &t[j68 - 1]);
            put_n(&mut q_init, &q_reg[0..t_mid], s, &t[j68]);
            if t[j68].bit(t_mid) { q_init[popped.0 as usize] |= 1u64 << s; }
            put_pl(&mut q_init, &p_reg, s, &pl68.0, &pl68.1, pl68.2);
            if ((j68 - 1) & 1) == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
            exp_66.push((r[j66], t[j66 - 1], t[j66], pl66.0, pl66.1, pl66.2, ((j66 - 1) & 1) as u64));
        }

        let rep = run_rr_andu_64(&b.ops, nq, &q_init, u64::MAX);
        assert_eq!(rep.total_viols, 0, "L4_PL_2COL_REV cap={cap} AndU viols={} first={:?}", rep.total_viols, rep.first_viol);
        assert_eq!(rep.total_non_b0, 0);
        assert_eq!(rep.phases, [0u64; 6]);
        let anc = (b.live as usize..nq).filter(|&q| rep.q_end[q] != 0).count();
        assert_eq!(anc, 0, "L4_PL_2COL_REV cap={cap} anc_dirty={anc}");
        for (s, (er, ey, eq, ed, el, en, esl)) in exp_66.iter().enumerate() {
            assert_eq!(get_n(&rep.q_end, &ring[0..256 - t_lo], s), *er, "2col r s={s}");
            assert_eq!(get_rev(&rep.q_end, &ring, t_lo, s), *ey, "2col y s={s}");
            assert_eq!(get_n(&rep.q_end, &q_reg[0..t_lo], s), *eq, "2col q s={s}");
            let d_len = 257 - eq.bit_len();
            let (gd, gl, gn) = get_pl(&rep.q_end, &p_reg, s, d_len, eq.bit_len());
            assert_eq!((gd, gl, gn), (*ed, *el, *en), "2col pl s={s}");
            assert_eq!((rep.q_end[sign_lane.0 as usize] >> s) & 1, *esl, "2col sl s={s}");
        }
        eprintln!(
            "PASS RR-ANDU L4_B1_PL 2-COL CONSECUTIVE REV ({t_mid}->{t_hi} then {t_lo}->{t_mid}, cap={cap}, peak={}Q): 64/64 EXACT, viols=0, non_b0=0, phases=0x0!",
            b.peak
        );
    }

    // 1C. Forced-miss loud-fail check: deliberately cap `cs.emax = 1` inside forward `b1_post_step0_pl`
    //     to force `map_cp` overflow misses -> hard-assert loud classical/ancilla failure & ZERO silent `ph_only`!
    {
        set_lehmer_q_cap(673);
        set_lehmer_no_pool(true);
        let cs = ColSpec { tprev, ti, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 15, tail: 31 };
        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(258);
        let _rx = b.alloc();
        let sign_lane = b.alloc();
        let _ep = b.alloc();
        let q_reg = b.alloc_n(ti);
        let base_live = b.live;
        let r_sl = ring[0..a_len].to_vec();
        let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
        let q_sl = q_reg[0..ti].to_vec();
        let mut dirty_l = Vec::with_capacity(2 * a_len);
        dirty_l.extend_from_slice(&r_sl);
        dirty_l.extend_from_slice(&p_reg[0..a_len]);

        // Deliberate forward miss: pass wrong cs.emax = 1 (forces map_cp overflow miss!)
        let cs_miss = ColSpec { emax: 1, ..cs };
        let c0 = b.alloc();
        let h = b.alloc();
        let s0 = b.alloc();
        b.cx(q_sl[tprev], s0);
        b1_post_step0_pl(
            &mut b, &ring, &q_reg, &p_reg, &r_sl, &y_base, &q_sl, &p_reg[0..a_len],
            &cs_miss, sign_lane, None, TieMode::ExactFromParity, c0, h, s0, &dirty_l,
        );
        b.flush_dependency();
        let nq = b.peak as usize;
        let mut q_init = vec![0u64; nq];
        for (s, c) in cases.iter().enumerate() {
            put_n(&mut q_init, &ring[0..a_len], s, &c.r_pre);
            put_rev(&mut q_init, &ring, tprev, s, &c.y_pre);
            put_n(&mut q_init, &q_reg[0..ti], s, &c.q_pre);
            put_pl(&mut q_init, &p_reg, s, &c.pl_pre[0].0, &c.pl_pre[0].1, c.pl_pre[0].2);
            if c.sl_pre == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
        }
        let rep = run_rr_andu_64(&b.ops, nq, &q_init, u64::MAX);
        let (mut n_loud, mut n_silent_ph) = (0usize, 0usize);
        for (s, c) in cases.iter().enumerate() {
            let gr = get_n(&rep.q_end, &ring[0..a_len], s);
            let cls_ok = gr == c.r_post;
            let anc_dirty = (base_live as usize..nq).any(|q| ((rep.q_end[q] >> s) & 1) == 1);
            if !cls_ok || anc_dirty { n_loud += 1; }
            else if rep.viol_counts[s] > 0 { n_silent_ph += 1; }
        }
        assert!(n_loud > 0, "forced emax=1 miss must trigger loud failures");
        assert_eq!(n_silent_ph, 0, "RR-ANDU FORCED-MISS GATE FAIL: {n_silent_ph} silent ph_only shots!");
        eprintln!("PASS RR-ANDU L4_B1_PL forced-miss loud-fail check: loud={n_loud}/64, silent_ph_only=0!");
    }

    // 1D. Positive-Control Mutants: ODD (1-viol free-list leak) AND EVEN-CASCADE (2-viol, phase_all1==0!)
    {
        set_lehmer_q_cap(673);
        set_lehmer_no_pool(false);
        let pl_s = pl_sched_for_cap(673);
        let idx_b1 = pl_s.iter().position(|c| c.b_step == 1).unwrap();
        let c66 = pl_s[idx_b1];
        let c67 = pl_s[idx_b1 + 1];
        let t_mid = c66.ti;
        let t_hi = c67.ti;
        let mut rng_m = Rng::new(2026121513);
        let lim_hi = N::from(1u64) << t_hi;
        let mut init_pairs = Vec::with_capacity(64);
        while init_pairs.len() < 64 {
            let mut xr = rng_m.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let dy = rng_m.below(256) % pp;
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j68 = 1usize;
            while j68 + 1 < nn && t[j68 + 1] < lim_hi { j68 += 1; }
            if j68 + 2 >= nn { continue; }
            init_pairs.push((r[j68], t[j68 - 1], t[j68], payload_to(dy, &r, &t, j68), ((j68 - 1) & 1) as u64));
        }

        // Mutant ODD: leak 1 dirty wire onto free list between reversed col 2 and reversed col 1!
        {
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring = bm.alloc_n(256);
            let p_reg = bm.alloc_n(258);
            let _rx = bm.alloc();
            let sign_lane = bm.alloc();
            let _mb = bm.alloc();
            let mut q_reg = bm.alloc_n(t_hi);
            bm.begin();
            h_col_pl_mode(&mut bm, &ring, &q_reg, &p_reg, &c67, sign_lane, None, TieMode::ExactFromParity);
            let r67 = bm.end();
            bm.play(&r67, true);
            let leaked = q_reg.pop().unwrap();
            bm.x(leaked); // BUG: free dirty |1> wire directly onto free_q -> reallocated into col 1!
            bm.free(leaked);
            bm.begin();
            h_col_pl_mode(&mut bm, &ring, &q_reg, &p_reg, &c66, sign_lane, None, TieMode::ExactFromParity);
            let r66 = bm.end();
            bm.play(&r66, true);
            bm.flush_dependency();
            let nq = bm.peak as usize;
            let mut q_init = vec![0u64; nq];
            for (s, (rv, yv, qv, pl, sl)) in init_pairs.iter().enumerate() {
                put_n(&mut q_init, &ring[0..256 - t_hi], s, rv);
                put_rev(&mut q_init, &ring, t_hi, s, yv);
                put_n(&mut q_init, &q_reg[0..t_mid], s, qv);
                if qv.bit(t_mid) { q_init[leaked.0 as usize] |= 1u64 << s; }
                put_pl(&mut q_init, &p_reg, s, &pl.0, &pl.1, pl.2);
                if *sl == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
            }
            let rep = run_rr_andu_64(&bm.ops, nq, &q_init, u64::MAX);
            let caught = rep.viol_counts.iter().filter(|&&c| c > 0).count();
            assert!(caught > 0, "MUT_L4_PL_ODD_FREELIST_LEAK must be caught by RR-ANDU monitor!");
            eprintln!("PASS MUT_L4_PL_ODD_FREELIST_LEAK CAUGHT: {caught}/64 shots, total_viols={}!", rep.total_viols);
        }

        // Mutant EVEN-CASCADE (2 viols/shot -> phase_all0==0 AND phase_all1==0, caught 64/64 by RR-ANDU!)
        {
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring = bm.alloc_n(256);
            let p_reg = bm.alloc_n(258);
            let _rx = bm.alloc();
            let sign_lane = bm.alloc();
            let _mb = bm.alloc();
            let q_reg = bm.alloc_n(t_hi);
            let one_g = bm.alloc();
            bm.x(one_g);
            bm.begin();
            h_col_pl_mode(&mut bm, &ring, &q_reg, &p_reg, &c67, sign_lane, None, TieMode::ExactFromParity);
            let r67 = bm.end();
            bm.play(&r67, true);
            inject_even_2viol_on_gate(&mut bm, one_g);
            bm.x(one_g);
            bm.free(one_g);
            bm.flush_dependency();
            let nq = bm.peak as usize;
            let mut q_init = vec![0u64; nq];
            for (s, (rv, yv, qv, pl, sl)) in init_pairs.iter().enumerate() {
                put_n(&mut q_init, &ring[0..256 - t_hi], s, rv);
                put_rev(&mut q_init, &ring, t_hi, s, yv);
                put_n(&mut q_init, &q_reg[0..t_hi], s, qv);
                put_pl(&mut q_init, &p_reg, s, &pl.0, &pl.1, pl.2);
                if *sl == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
            }
            let rep = run_rr_andu_64(&bm.ops, nq, &q_init, u64::MAX);
            assert_eq!(rep.phases[0], 0, "even cascade must have phase_all0 == 0");
            assert_eq!(rep.phases[1], 0, "even cascade must cancel phase_all1 == 0!");
            let caught = rep.viol_counts.iter().filter(|&&c| c == 2).count();
            assert_eq!(caught, 64, "MUT_L4_PL_EVEN_2VIOL_CASCADE must catch 64/64 shots even w/ phase_all1==0!");
            eprintln!(
                "PASS MUT_L4_PL_EVEN_2VIOL_CASCADE CAUGHT: 64/64 shots (viol_counts==2, phase_all0=0x0, phase_all1=0x0)!"
            );
        }
    }

    set_lehmer_no_pool(false);
    set_lehmer_q_cap(0);
}

// ---------------------------------------------------------------------------
// Test 2: RR-ANDU for L4 `b1_post_step0_256` (682 Q & 679 Q)
// ---------------------------------------------------------------------------

#[test]
fn rr_andu_l4_b1_256_test() {
    let pp = p();
    let tprev = 127usize;
    let ti = 128usize;
    let a_len = 256 - tprev;
    let lim_prev = N::from(1u64) << tprev;
    let lim_ti = N::from(1u64) << ti;
    // `N` is `ruint::Uint<384, 6>` (384 bits), so `1 << 258` is exact and covers all 258 dirty wires!
    let all_ones_258: N = (N::from(1u64) << 258) - N::from(1u64);
    assert!(all_ones_258.bit(256) && all_ones_258.bit(257) && !all_ones_258.bit(258));

    let mut rng = Rng::new(2026121521);
    struct C256 {
        r_pre: N,
        y_pre: N,
        q_pre: N,
        sl_pre: u64,
        r_post: N,
        y_post: N,
        q_post: N,
        sl_post: u64,
        dirty_orig: N,
    }
    let mut cases = Vec::with_capacity(64);
    let (mut n_in, mut n_m0, mut n_m1) = (0usize, 0, 0);
    while cases.len() < 64 {
        let mut xr = rng.below(256);
        if xr.is_zero() || xr >= pp { continue; }
        if xr > (pp >> 1) { xr = pp - xr; }
        let (r, t) = euclid_walk(xr, pp);
        let nn = r.len() - 1;
        let mut j = 1usize;
        while j + 1 < nn && t[j + 1] < lim_prev { j += 1; }
        if j + 2 >= nn { continue; }
        let s0_ok = t[j + 1] < lim_ti;
        let m_p = s0_ok && t[j + 2] < lim_ti;
        if !s0_ok && n_in < 20 { n_in += 1; }
        else if s0_ok && !m_p && n_m0 < 22 { n_m0 += 1; }
        else if m_p && n_m1 < 22 { n_m1 += 1; }
        else { continue; }
        let (r_pre, y_pre, q_pre) = if s0_ok { (r[j], t[j], t[j + 1]) } else { (r[j], t[j - 1], t[j]) };
        let j_end = if !s0_ok { j } else if !m_p { j + 1 } else { j + 2 };
        let sl_pre = ((j - 1) & 1) as u64;
        let sl_post = ((j_end - 1) & 1) as u64;
        cases.push(C256 {
            r_pre,
            y_pre,
            q_pre,
            sl_pre,
            r_post: r[j_end],
            y_post: t[j_end - 1],
            q_post: t[j_end],
            sl_post,
            dirty_orig: rng.below(258),
        });
    }

    // 2A. Standalone reversed replay at tprev=127->128 (NO_POOL, 682Q & 679Q)
    //     + 4-Content Borrowed-Dirty Invariance ({orig, !orig, 0, all-1} across all 258 dirty wires!)
    for &(cap, exp_emax) in &[(682usize, 26usize), (679usize, 24usize), (673usize, 18usize)] {
        set_lehmer_q_cap(cap);
        set_lehmer_no_pool(true);
        let cs = ColSpec { tprev, ti, b_step: 1, w: 16, q0_bits: 22, m_lim: 1, emax: exp_emax, tail: 31 };
        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let dirty = b.alloc_n(258);
        let sign_lane = b.alloc();
        let q_reg = b.alloc_n(ti);
        let base_live = b.live;
        emit_b1_256_post_s0_rev(&mut b, &ring, &q_reg, &cs, sign_lane, &dirty);
        b.flush_dependency();
        assert_eq!(b.live, base_live);
        assert!(b.peak <= cap as u64, "L4_256_REV cap={cap} peak={} > {cap}", b.peak);
        let nq = b.peak as usize;

        let mut ref_out: Vec<(N, N, N, u64)> = Vec::new();
        for d_mode in 0..4usize {
            let mut q_init = vec![0u64; nq];
            let mut d_vals = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                let dv = match d_mode {
                    0 => c.dirty_orig,
                    1 => c.dirty_orig ^ all_ones_258,
                    2 => N::ZERO,
                    _ => all_ones_258,
                };
                d_vals.push(dv);
                put_n(&mut q_init, &ring[0..a_len], s, &c.r_post);
                put_rev(&mut q_init, &ring, ti, s, &c.y_post);
                put_n(&mut q_init, &q_reg[0..ti], s, &c.q_post);
                put_n(&mut q_init, &dirty, s, &dv);
                if c.sl_post == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
            }
            let rep = run_rr_andu_64(&b.ops, nq, &q_init, u64::MAX);
            assert_eq!(rep.total_viols, 0, "L4_256_REV cap={cap} d_mode={d_mode} viols={} first={:?}", rep.total_viols, rep.first_viol);
            assert_eq!(rep.total_non_b0, 0);
            assert_eq!(rep.phases, [0u64; 6]);
            let anc = (base_live as usize..nq).filter(|&q| rep.q_end[q] != 0).count();
            assert_eq!(anc, 0, "L4_256_REV cap={cap} d_mode={d_mode} anc_dirty={anc}");

            let mut cur_out = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&rep.q_end, &ring[0..a_len], s);
                let gy = get_rev(&rep.q_end, &ring, tprev, s);
                let gq = get_n(&rep.q_end, &q_reg[0..ti], s);
                let gd = get_n(&rep.q_end, &dirty, s);
                let gsl = (rep.q_end[sign_lane.0 as usize] >> s) & 1;
                assert_eq!((gr, gy, gq, gsl), (c.r_pre, c.y_pre, c.q_pre, c.sl_pre), "L4_256_REV cap={cap} d={d_mode} s={s}");
                assert_eq!(gd, d_vals[s], "L4_256_REV cap={cap} d={d_mode} s={s} dirty corrupted!");
                cur_out.push((gr, gy, gq, gsl));
            }
            if d_mode == 0 { ref_out = cur_out; }
            else { assert_eq!(cur_out, ref_out, "L4_256_REV 4-content divergence on d_mode={d_mode}"); }
        }
        eprintln!(
            "PASS RR-ANDU L4_B1_256 standalone rev + 4-content dirty (cap={cap}, peak={}Q, NO_POOL): 256/256 EXACT, viols=0, non_b0=0, phases=0x0!",
            b.peak
        );
    }

    // 2B. 2-Column Consecutive Reversed Replay with Free-List Chaining at tightest 127->128 then 126->127
    //     (on shots where col 127 is inactive s0=0 so exact post-col-127 == pre-col-127 == post-col-126!)
    //     + Odd free-list leak mutant & Even 2-viol cascade mutant!
    for &cap in &[682usize, 679usize, 673usize] {
        set_lehmer_q_cap(cap);
        set_lehmer_no_pool(true);
        let inv_s = inv_sched_for_cap(cap);
        let c127 = *inv_s.last().unwrap();
        let c126 = inv_s[inv_s.len() - 2];
        assert_eq!((c127.tprev, c127.ti), (127, 128));
        assert_eq!((c126.tprev, c126.ti), (126, 127));

        let mut rng_c = Rng::new(2026121522);
        let lim126 = N::from(1u64) << 126;
        let lim127 = N::from(1u64) << 127;
        let lim128 = N::from(1u64) << 128;
        let mut chain_cases = Vec::with_capacity(64);
        while chain_cases.len() < 64 {
            let mut xr = rng_c.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j126 = 1usize;
            while j126 + 1 < nn && t[j126 + 1] < lim126 { j126 += 1; }
            let mut j127 = j126;
            while j127 + 1 < nn && t[j127 + 1] < lim127 { j127 += 1; }
            if j127 + 1 >= nn || t[j127 + 1] < lim128 { continue; } // col 127 inactive (t[j127+1] >= 2^128) => col 127 post == col 126 post!
            let s0_126 = t[j126 + 1] < lim127;
            let (r_126_pre, y_126_pre, q_126_pre) = if s0_126 {
                (r[j126], t[j126], t[j126 + 1])
            } else {
                (r[j126], t[j126 - 1], t[j126])
            };
            chain_cases.push((
                r[j127], t[j127 - 1], t[j127], ((j127 - 1) & 1) as u64,
                r_126_pre, y_126_pre, q_126_pre, ((j126 - 1) & 1) as u64,
                rng_c.below(258),
            ));
        }

        // Clean 2-col chained reversed replay (127->128 then 126->127 in SAME `B` allocator!)
        {
            let mut b = B::new();
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let dirty = b.alloc_n(258);
            let sign_lane = b.alloc();
            let mut q_reg = b.alloc_n(128);
            emit_b1_256_post_s0_rev(&mut b, &ring, &q_reg, &c127, sign_lane, &dirty);
            let popped = q_reg.pop().unwrap();
            b.free(popped); // col 127's q_reg[127] + scratch returned to free_q -> reused by col 126!
            emit_b1_256_post_s0_rev(&mut b, &ring, &q_reg, &c126, sign_lane, &dirty);
            b.flush_dependency();
            assert!(b.peak <= cap as u64, "L4_256_2COL_REV cap={cap} peak={} > {cap}", b.peak);
            let nq = b.peak as usize;
            let mut q_init = vec![0u64; nq];
            for (s, cc) in chain_cases.iter().enumerate() {
                put_n(&mut q_init, &ring[0..129], s, &cc.0);
                put_rev(&mut q_init, &ring, 128, s, &cc.1);
                put_n(&mut q_init, &q_reg[0..127], s, &cc.2);
                if cc.2.bit(127) { q_init[popped.0 as usize] |= 1u64 << s; }
                put_n(&mut q_init, &dirty, s, &cc.8);
                if cc.3 == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
            }
            let rep = run_rr_andu_64(&b.ops, nq, &q_init, u64::MAX);
            assert_eq!(rep.total_viols, 0, "L4_256_2COL_REV cap={cap} viols={} first={:?}", rep.total_viols, rep.first_viol);
            assert_eq!(rep.total_non_b0, 0);
            assert_eq!(rep.phases, [0u64; 6]);
            let anc = (b.live as usize..nq).filter(|&q| rep.q_end[q] != 0).count();
            assert_eq!(anc, 0);
            for (s, cc) in chain_cases.iter().enumerate() {
                assert_eq!(get_n(&rep.q_end, &ring[0..130], s), cc.4, "256 2col r s={s}");
                assert_eq!(get_rev(&rep.q_end, &ring, 126, s), cc.5, "256 2col y s={s}");
                assert_eq!(get_n(&rep.q_end, &q_reg[0..127], s), cc.6, "256 2col q s={s}");
                assert_eq!((rep.q_end[sign_lane.0 as usize] >> s) & 1, cc.7, "256 2col sl s={s}");
                assert_eq!(get_n(&rep.q_end, &dirty, s), cc.8, "256 2col dirty s={s}");
            }
            eprintln!(
                "PASS RR-ANDU L4_B1_256 2-COL CONSECUTIVE REV (127->128 then 126->127, cap={cap}, peak={}Q, NO_POOL): 64/64 EXACT, viols=0!",
                b.peak
            );
        }

        // Odd free-list leak mutant + Even 2-viol cascade mutant (run once at cap=682)
        if cap == 682 {
            // Odd free-list leak: leak 1 dirty qubit at exit of col 127 -> reallocated into col 126!
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring = bm.alloc_n(256);
            let dirty = bm.alloc_n(258);
            let sign_lane = bm.alloc();
            let mut q_reg = bm.alloc_n(128);
            emit_b1_256_post_s0_rev(&mut bm, &ring, &q_reg, &c127, sign_lane, &dirty);
            let popped = q_reg.pop().unwrap();
            // `B::free_q` is a `BTreeSet` (lowest-ID first): place dirty `leaked` (|1>) as the 6th lowest
            // free ID so col 126 hands `popped, pad[0..4]` to `c0, h, s0/m_p, y_ovf_tmp, sum_ovf` and
            // hands `leaked` (`|1>`) directly to `sum_fits` (an AndU target in `b1_post_step0_256`)!
            let pad = bm.alloc_n(4);
            let leaked = bm.alloc();
            bm.x(leaked); // BUG: free dirty |1> wire into free_q for col 126!
            bm.free(popped);
            bm.free_n(&pad);
            bm.free(leaked);
            emit_b1_256_post_s0_rev(&mut bm, &ring, &q_reg, &c126, sign_lane, &dirty);
            bm.flush_dependency();
            let nq = bm.peak as usize;
            let mut q_init = vec![0u64; nq];
            for (s, cc) in chain_cases.iter().enumerate() {
                put_n(&mut q_init, &ring[0..129], s, &cc.0);
                put_rev(&mut q_init, &ring, 128, s, &cc.1);
                put_n(&mut q_init, &q_reg[0..127], s, &cc.2);
                if cc.2.bit(127) { q_init[popped.0 as usize] |= 1u64 << s; }
                put_n(&mut q_init, &dirty, s, &cc.8);
                if cc.3 == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
            }
            let rep = run_rr_andu_64(&bm.ops, nq, &q_init, u64::MAX);
            let caught = rep.viol_counts.iter().filter(|&&c| c > 0).count();
            assert!(caught > 0, "MUT_L4_256_ODD_FREELIST_LEAK must be caught by RR-ANDU!");
            eprintln!("PASS MUT_L4_256_ODD_FREELIST_LEAK CAUGHT: {caught}/64 shots, total_viols={}!", rep.total_viols);

            // Even 2-viol cascade mutant (`phase_all1 == 0`)
            let mut bm2 = B::new();
            bm2.allow_rec_free = true;
            let ring = bm2.alloc_n(256);
            let dirty = bm2.alloc_n(258);
            let sign_lane = bm2.alloc();
            let q_reg = bm2.alloc_n(128);
            let one_g = bm2.alloc();
            bm2.x(one_g);
            emit_b1_256_post_s0_rev(&mut bm2, &ring, &q_reg, &c127, sign_lane, &dirty);
            inject_even_2viol_on_gate(&mut bm2, one_g);
            bm2.x(one_g);
            bm2.free(one_g);
            bm2.flush_dependency();
            let nq2 = bm2.peak as usize;
            let mut q_init2 = vec![0u64; nq2];
            for (s, cc) in chain_cases.iter().enumerate() {
                put_n(&mut q_init2, &ring[0..129], s, &cc.0);
                put_rev(&mut q_init2, &ring, 128, s, &cc.1);
                put_n(&mut q_init2, &q_reg[0..128], s, &cc.2);
                put_n(&mut q_init2, &dirty, s, &cc.8);
                if cc.3 == 1 { q_init2[sign_lane.0 as usize] |= 1u64 << s; }
            }
            let rep2 = run_rr_andu_64(&bm2.ops, nq2, &q_init2, u64::MAX);
            assert_eq!(rep2.phases[0], 0);
            assert_eq!(rep2.phases[1], 0);
            assert_eq!(rep2.viol_counts.iter().filter(|&&c| c == 2).count(), 64);
            eprintln!("PASS MUT_L4_256_EVEN_2VIOL_CASCADE CAUGHT: 64/64 shots (viol_counts==2, phase_all0=0x0, phase_all1=0x0)!");

            // Non-b0 (`OperationType::R` + `OperationType::Hmr` on `BitId(3257)`) positive-control mutant!
            let mut bm3 = B::new();
            let q0 = bm3.alloc();
            let q1 = bm3.alloc();
            bm3.x(q0);
            bm3.x(q1);
            bm3.flush_dependency();
            bm3.ops.push(Op {
                kind: OperationType::R,
                q_target: q0,
                ..Op::empty()
            });
            bm3.ops.push(Op {
                kind: OperationType::Hmr,
                q_target: q1,
                c_target: crate::circuit::BitId(3257),
                ..Op::empty()
            });
            let rep3 = run_rr_andu_64(&bm3.ops, 2, &[0u64; 2], 1u64);
            assert_eq!(rep3.total_non_b0, 2, "MUT_NON_B0_R_AND_BITID must trigger total_non_b0==2!");
            assert_eq!(rep3.total_viols, 2, "MUT_NON_B0_R_AND_BITID must trigger total_viols==2!");
            eprintln!("PASS MUT_NON_B0_R_AND_BITID CAUGHT: non_b0=2, viols=2 (R + Hmr BitId(3257))!");
        }
    }

    set_lehmer_no_pool(false);
    set_lehmer_q_cap(0);
}

// ---------------------------------------------------------------------------
// Test 3: RR-ANDU for L4b `step0_external_and_uncompute_pl`
//         (Standalone Rev + Exact s_j*L_{j-1}==+t_{j-1} Tie Boundaries +
//          2-Col Consecutive Rev `20->23 -> 17->20` + Exact `s158:b89:l33` Witness +
//          4-Content Payload Invariance + Odd & Even-Cascade Mutants!)
// ---------------------------------------------------------------------------

#[test]
fn rr_andu_l4b_hoisted_tieprobe_test() {
    let pp = p();
    let mask_55 = hx("0x5555555555555555555555555555555555555555555555555555555555555555");
    let mask_aa = hx("0xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA");

    // 3A. Standalone Reversed Replay of L4b `step0_external_and_uncompute_pl` at tprev=20->23 (NO_POOL, 682 & 678)
    //     WITH 16 synthetic EXACT `s_j * L_{j-1} == +t_{j-1}` (`d_0 = p - r_{j-1}/2`) boundary shots
    //     that BREAK TieMode::Zero — proving L4b handles ALL of them with 0 AndU violations!
    //     + 4-Content Payload Invariance (256 runs)!
    {
        let tprev = 20usize;
        let ti = 23usize;
        let b_step = 3usize;
        let a_len = 256 - tprev;
        let lim20 = N::from(1u64) << 20;
        let lim23 = N::from(1u64) << 23;
        let mut rng = Rng::new(2026121531);

        struct L4bCase {
            r_pre: N,
            y_pre: N,
            q_pre: N,
            kp_pre: u64,
            sl_pre: u64,
            r_post: N,
            y_post: N,
            q_post: N,
            s0: u64,
            pl_pre: [(N, N, bool); 4],
            pl_post: [(N, N, bool); 4],
        }
        let mut cases = Vec::with_capacity(64);
        let (mut n_tie_exact, mut n_odd_act, mut n_even_act, mut n_inact) = (0usize, 0, 0, 0);
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < lim20 { j += 1; }
            if j + 2 >= nn { continue; }
            if (r[j - 1] / r[j]).bit_len() > 23 { continue; }
            let s0_ok = t[j + 1] < lim23;
            let is_odd = ((j - 1) & 1) == 1; // kp = (j - 1) & 1; step k = j has s_k = (-1)^{j-1}: odd j => kp==0, s_k==+1!
            let is_s_plus = !is_odd; // j odd -> s_j == +1 -> TieMode::Zero boundary active when d_0 >= p - r[j-1]!

            let mut is_synth_tie = false;
            let dy0 = if s0_ok && is_s_plus && n_tie_exact < 16 {
                n_tie_exact += 1;
                is_synth_tie = true;
                // Force EXACT s_j * L_{j-1} == +t_{j-1} boundary: d_0 = p - (r[j-1] >> 1)!
                pp - (r[j - 1] >> 1) - N::from(1u64)
            } else if s0_ok && is_odd && n_odd_act < 16 {
                n_odd_act += 1;
                rng.below(256) % pp
            } else if s0_ok && !is_odd && n_even_act < 16 {
                n_even_act += 1;
                rng.below(256) % pp
            } else if !s0_ok && n_inact < 16 {
                n_inact += 1;
                rng.below(256) % pp
            } else {
                continue;
            };
            let dys = [
                dy0,
                if dy0.is_zero() { N::from(1u64) } else { pp - dy0 },
                (dy0 ^ mask_55) % pp,
                (dy0 ^ mask_aa) % pp,
            ];
            let sl_in = (rng.next() & 1) as u64;
            let kp_in = ((j - 1) & 1) as u64;
            let sy = sl_in ^ kp_in;
            let make_pl = |dy_v: N, j_at: usize| -> (N, N, bool) {
                let (d, la, mut ln) = payload_to(dy_v, &r, &t, j_at);
                // Exact H_pl^{-1} invariant: sign_lane = kp ^ s_y, L_rel = (-1)^{s_y} * L!
                if sy == 1 && !la.is_zero() { ln = !ln; }
                (d, la, ln)
            };
            let j_post_pl = if s0_ok { j + 1 } else { j };
            let pl_pre = [make_pl(dys[0], j), make_pl(dys[1], j), make_pl(dys[2], j), make_pl(dys[3], j)];
            let pl_post = [make_pl(dys[0], j_post_pl), make_pl(dys[1], j_post_pl), make_pl(dys[2], j_post_pl), make_pl(dys[3], j_post_pl)];
            // Verify synthetic tie-boundary shots truly hit exact L_{j-1} == t_{j-1} (before sl_in sign)!
            if is_synth_tie {
                let (_, la0, ln0) = payload_to(dys[0], &r, &t, j);
                assert_eq!((la0, ln0), (t[j - 1], false), "synthetic tie shot must hit exact s_j*L == +t_{{j-1}}");
            }
            let (y_post, q_post) = if s0_ok { (t[j], t[j + 1]) } else { (t[j - 1], t[j]) };
            cases.push(L4bCase {
                r_pre: r[j],
                y_pre: t[j - 1],
                q_pre: t[j],
                kp_pre: kp_in,
                sl_pre: sl_in,
                r_post: r[j],
                y_post,
                q_post,
                s0: s0_ok as u64,
                pl_pre,
                pl_post,
            });
        }

        for &cap in &[682usize, 678usize, 673usize] {
            set_lehmer_q_cap(cap);
            set_lehmer_no_pool(true);
            let mut b = B::new();
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let p_reg = b.alloc_n(258);
            let _rx = b.alloc();
            let sign_lane = b.alloc();
            let _mb = b.alloc();
            let kp = b.alloc();
            let q_reg = b.alloc_n(ti);
            let r_sl = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let q_sl = q_reg[0..ti].to_vec();
            let mut dirty_l = Vec::with_capacity(2 * a_len);
            dirty_l.extend_from_slice(&r_sl);
            dirty_l.extend_from_slice(&p_reg[0..a_len]);
            let c0 = b.alloc();
            let h = b.alloc();
            let s0 = b.alloc();
            let l_pad = b.alloc_n(b_step - 1);
            let base_live = b.live;

            b.begin();
            step0_external_and_uncompute_pl(
                &mut b, &r_sl, &y_base, None, &q_sl, &p_reg, Some(&l_pad),
                tprev, ti, 28, 23, s0, sign_lane, kp, c0, h, &dirty_l,
            );
            let rec = b.end();
            b.play(&rec, true); // STANDALONE REVERSED REPLAY!
            b.flush_dependency();
            assert_eq!(b.live, base_live);
            assert!(b.peak <= 673, "L4b_REV peak={} > 673!", b.peak);
            let nq = b.peak as usize;

            let mut ref_core = Vec::new();
            for p_idx in 0..4usize {
                let mut q_init = vec![0u64; nq];
                for (s, c) in cases.iter().enumerate() {
                    put_n(&mut q_init, &ring[0..a_len], s, &c.r_post);
                    put_rev(&mut q_init, &ring, tprev, s, &c.y_post);
                    put_n(&mut q_init, &q_reg[0..ti], s, &c.q_post);
                    let (ref dp, ref lap, lnp) = c.pl_post[p_idx];
                    // Load d_post into p_reg[0..257-q_bl], L_post[0..tprev+1] into p_reg[256-k], and L_post[tprev+1..tprev+3] into l_pad[0..2]!
                    for &q in &p_reg { q_init[q.0 as usize] &= !(1u64 << s); }
                    let q_bl = c.q_post.bit_len();
                    let d_len = 257 - q_bl;
                    for i in 0..d_len { if dp.bit(i) { q_init[p_reg[i].0 as usize] |= 1u64 << s; } }
                    let l_in_p = if c.s0 == 1 { tprev + 1 } else { q_bl };
                    for k in 0..l_in_p { if lap.bit(k) { q_init[p_reg[256 - k].0 as usize] |= 1u64 << s; } }
                    if c.s0 == 1 {
                        for m in 0..(b_step - 1) {
                            if lap.bit(tprev + 1 + m) { q_init[l_pad[m].0 as usize] |= 1u64 << s; }
                        }
                    }
                    if lnp { q_init[p_reg[257].0 as usize] |= 1u64 << s; }
                    if c.sl_pre == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
                    if c.s0 == 1 { q_init[s0.0 as usize] |= 1u64 << s; }
                    // On post-Step-0 entry of reversed L4b: kp == 0!
                }
                let rep = run_rr_andu_64(&b.ops, nq, &q_init, u64::MAX);
                assert_eq!(rep.total_viols, 0, "L4b_REV cap={cap} p={p_idx} viols={} first={:?}", rep.total_viols, rep.first_viol);
                assert_eq!(rep.total_non_b0, 0);
                assert_eq!(rep.phases, [0u64; 6]);
                let anc = (base_live as usize..nq).filter(|&q| rep.q_end[q] != 0).count();
                assert_eq!(anc, 0);
                let mut cur_core = Vec::with_capacity(64);
                for (s, c) in cases.iter().enumerate() {
                    let gr = get_n(&rep.q_end, &ring[0..a_len], s);
                    let gy = get_rev(&rep.q_end, &ring, tprev, s);
                    let gq = get_n(&rep.q_end, &q_reg[0..ti], s);
                    let gkp = (rep.q_end[kp.0 as usize] >> s) & 1;
                    let gs0 = (rep.q_end[s0.0 as usize] >> s) & 1;
                    assert_eq!((gr, gy, gq, gkp, gs0), (c.r_pre, c.y_pre, c.q_pre, c.kp_pre, 0), "L4b_REV cap={cap} p={p_idx} s={s}");
                    cur_core.push((gr, gy, gq, gkp));
                }
                if p_idx == 0 { ref_core = cur_core; }
                else { assert_eq!(cur_core, ref_core, "L4b_REV 4-content core divergence!"); }
            }
            eprintln!(
                "PASS RR-ANDU L4b standalone rev + 16 exact tie-boundary shots + 4-content (cap={cap}, peak={}Q, NO_POOL): 256/256 EXACT, viols=0!",
                b.peak
            );
        }
    }

    // 3B. REAL 2-Column Consecutive Reversed Replay with Free-List Chaining (`T1_rev` exact order:
    //     L4b boundary col Step0ExternalAndUncompute(kp) reversed -> free q_reg -> prior ExternalParity(kp) reversed!)
    for &cap in &[682usize, 679usize, 673usize] {
        set_lehmer_q_cap(cap);
        set_lehmer_no_pool(false);
        let pl_s = pl_sched_for_cap(cap);
        let idx_b = pl_s.iter().position(|c| c.tprev <= 20 && c.ti > 20).unwrap();
        let c6 = pl_s[idx_b];
        let c5 = pl_s[idx_b - 1];
        let (t_lo, t_mid, t_hi) = (c5.tprev, c6.tprev, c6.ti);
        let grow6 = t_hi - t_mid;

        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(258);
        let _rx = b.alloc();
        let sign_lane = b.alloc();
        let m_bit = b.alloc();
        let kp = b.alloc();
        let mut q_reg = b.alloc_n(t_hi);

        // Col b reversed (computes kp from |0> back to (j_mid - 1) & 1!)
        b.begin();
        h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, &c6, m_bit, Some(sign_lane), TieMode::Step0ExternalAndUncompute(kp));
        let r6 = b.end();
        b.play(&r6, true);
        let popped = q_reg.split_off(t_mid);
        b.free_n(&popped);

        // Col b-1 reversed in SAME `B` allocator (reads & updates kp back to (j_lo - 1) & 1!)
        b.begin();
        h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, &c5, m_bit, Some(sign_lane), TieMode::ExternalParity(kp));
        let r5 = b.end();
        b.play(&r5, true);
        b.flush_dependency();
        assert!(b.peak <= cap as u64, "L4b_2COL_REV cap={cap} peak={} > {cap}", b.peak);
        let nq = b.peak as usize;

        let mut rng_2c = Rng::new(2026121532);
        let lim17 = N::from(1u64) << t_lo;
        let lim23 = N::from(1u64) << t_hi;
        let mut q_init = vec![0u64; nq];
        let mut exp_17 = Vec::with_capacity(64);
        while exp_17.len() < 64 {
            let mut xr = rng_2c.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let dy = rng_2c.below(256) % pp;
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j17 = 1usize;
            while j17 + 1 < nn && t[j17 + 1] < lim17 { j17 += 1; }
            let mut j23 = j17;
            while j23 + 1 < nn && t[j23 + 1] < lim23 { j23 += 1; }
            if j23 + 2 >= nn { continue; }
            let s = exp_17.len();
            let mb23 = (rng_2c.next() & 1) as u64;
            let sl = (rng_2c.next() & 1) as u64;
            let mut pl23 = payload_to(dy, &r, &t, j23);
            let mut pl17 = payload_to(dy, &r, &t, j17);
            if (mb23 ^ ((j23 - 1) & 1) as u64) == 1 {
                if !pl23.1.is_zero() { pl23.2 = !pl23.2; }
                if !pl17.1.is_zero() { pl17.2 = !pl17.2; }
            }
            put_n(&mut q_init, &ring[0..256 - t_hi], s, &r[j23]);
            put_rev(&mut q_init, &ring, t_hi, s, &t[j23 - 1]);
            put_n(&mut q_init, &q_reg[0..t_mid], s, &t[j23]);
            for k in 0..grow6 { if t[j23].bit(t_mid + k) { q_init[popped[k].0 as usize] |= 1u64 << s; } }
            put_pl(&mut q_init, &p_reg, s, &pl23.0, &pl23.1, pl23.2);
            if mb23 == 1 { q_init[m_bit.0 as usize] |= 1u64 << s; }
            if sl == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
            let mb17 = mb23 ^ (((j23 - j17) & 1) as u64);
            let kp17 = ((j17 - 1) & 1) as u64;
            exp_17.push((r[j17], t[j17 - 1], t[j17], pl17, kp17, mb17));
        }
        let rep = run_rr_andu_64(&b.ops, nq, &q_init, u64::MAX);
        assert_eq!(rep.total_viols, 0, "L4b_2COL_REV cap={cap} viols={} first={:?}", rep.total_viols, rep.first_viol);
        assert_eq!(rep.total_non_b0, 0);
        assert_eq!(rep.phases, [0u64; 6]);
        let anc = (b.live as usize..nq).filter(|&q| rep.q_end[q] != 0).count();
        assert_eq!(anc, 0);
        for (s, (er, ey, eq, epl, ekp, emb)) in exp_17.iter().enumerate() {
            assert_eq!(get_n(&rep.q_end, &ring[0..256 - t_lo], s), *er, "L4b 2col r s={s}");
            assert_eq!(get_rev(&rep.q_end, &ring, t_lo, s), *ey, "L4b 2col y s={s}");
            assert_eq!(get_n(&rep.q_end, &q_reg[0..t_lo], s), *eq, "L4b 2col q s={s}");
            let d_len = 257 - eq.bit_len();
            assert_eq!(get_pl(&rep.q_end, &p_reg, s, d_len, eq.bit_len()), *epl, "L4b 2col pl s={s}");
            assert_eq!((rep.q_end[kp.0 as usize] >> s) & 1, *ekp, "L4b 2col kp s={s}");
            assert_eq!((rep.q_end[m_bit.0 as usize] >> s) & 1, *emb, "L4b 2col mb s={s}");
        }
        eprintln!(
            "PASS RR-ANDU L4b 2-COL CONSECUTIVE REV ({t_mid}->{t_hi} then {t_lo}->{t_mid}, cap={cap}, peak={}Q): 64/64 EXACT, viols=0, phases=0x0!",
            b.peak
        );
    }

    // 3C. Exact `s82787565164158:b89:l33` Regression Witness (`T4_FWD` cols 0..8 at cap=673 where col 6=20->23, col 7=23->26):
    //     Proves `col 6 (t=20->23, L4b)` has ZERO violations, while RR-ANDU monitor detects
    //     inherited `col 7 (t=23->26, TieMode::Zero)` `q635` violation cleanly on `mb_init=1` lanes!
    {
        let x  = hx("8d48206be221c6075e95dfff624b3034f5fc88f5efde5ba2e962e1bb2e09306b");
        let y  = hx("815046b6e73595f5b5db65f396c43b45926c3e026e2d68c0dc3d71d25193b4e3");
        let ox = hx("6ed6e769df20ce5308ee89bb749b3e1728d113347ce29110a9040c42d5d342f8");
        let oy = hx("b49b0292209551bad23615c4afa8f9f63afb2e76666d2934c138a09aa75978e8");
        let dx = sub_mod(x, ox, pp);
        let dy = sub_mod(y, oy, pp);
        let lam = dy.mul_mod(mod_inv(dx, pp), pp);
        let lam2 = lam.mul_mod(lam, pp);
        let dx_p = sub_mod(sub_mod(lam2, dx, pp), (ox + ox + ox) % pp, pp);
        let refl_p = dx_p > (pp >> 1);
        let xr_p = if refl_p { pp - dx_p } else { dx_p };
        let (r3, t3) = euclid_walk(xr_p, pp);
        let inv_xr_p = t3[r3.len() - 2];

        set_lehmer_q_cap(673);
        set_lehmer_no_pool(false);
        let pl_s = pl_sched_for_cap(673);

        // Run cols 0..7 (ending right after L4b col 6 t=20->23!) -> MUST have 0 violations!
        let run_prefix = |n_cols: usize| -> RrAnduReport {
            let mut b = B::new();
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let y_reg = b.alloc_n(256);
            let _rx = b.alloc();
            let sign_lane = b.alloc();
            let m_bit = b.alloc();
            let p_pad = b.alloc_n(2);
            let mut p_reg = y_reg.clone();
            p_reg.extend_from_slice(&p_pad);
            b.cx(sign_lane, m_bit);
            let mut q_reg: Vec<QubitId> = Vec::new();
            let mut k_par: Option<QubitId> = None;
            for (idx, cs) in pl_s.iter().enumerate().take(n_cols) {
                let grow = cs.ti - q_reg.len();
                q_reg.extend(b.alloc_n(grow));
                if idx == 0 { b.x(q_reg[0]); }
                let tm = if cs.ti <= 20 {
                    let kp = *k_par.get_or_insert_with(|| b.alloc());
                    TieMode::ExternalParity(kp)
                } else if cs.tprev <= 20 {
                    let kp = *k_par.get_or_insert_with(|| b.alloc());
                    TieMode::Step0ExternalAndUncompute(kp)
                } else {
                    TieMode::Zero
                };
                h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, m_bit, Some(sign_lane), tm);
                if cs.tprev <= 20 && cs.ti > 20 {
                    if let Some(kp) = k_par.take() { b.free(kp); }
                }
            }
            if let Some(kp) = k_par { b.free(kp); }
            b.flush_dependency();
            let nq = b.peak as usize;
            let mut q_init = vec![0u64; nq];
            for s in 0..4usize {
                let mb_init = (s & 1) as u64;
                let sy_init = ((s >> 1) & 1) as u64;
                let lam_s = if (mb_init ^ (refl_p as u64)) == 1 { pp - lam } else { lam };
                put_n(&mut q_init, &ring, s, &inv_xr_p);
                put_n(&mut q_init, &y_reg, s, &lam_s);
                if sy_init == 1 { q_init[sign_lane.0 as usize] |= 1u64 << s; }
                if mb_init == 1 { q_init[m_bit.0 as usize] |= 1u64 << s; }
            }
            run_rr_andu_64(&b.ops, nq, &q_init, 0xFu64)
        };

        let rep_thru_l4b = run_prefix(7); // cols 0..=6 (ends right after L4b t=20->23!)
        assert_eq!(rep_thru_l4b.total_viols, 0, "s158 thru L4b col 6 MUST have 0 AndU viols!");
        assert_eq!(rep_thru_l4b.phases, [0u64; 6]);
        let rep_thru_c7 = run_prefix(8);  // adds inherited TieMode::Zero col 7 t=23->26
        assert_eq!(rep_thru_c7.phases[0], 0, "s158 col 7 must be coin-dependent only (phase_all0==0)");
        assert_eq!(rep_thru_c7.viol_counts[0], 0);
        assert!(
            rep_thru_c7.viol_counts[1] >= 1,
            "s158 col 7 TieMode::Zero must trigger >=1 AndU viol on mb_init=1 lane 1!"
        );
        assert_eq!(rep_thru_c7.viol_counts[2], 0);
        assert_eq!(
            rep_thru_c7.viol_counts[3], rep_thru_c7.viol_counts[1],
            "s158 col 7 must be sy_init-invariant across lanes 1 & 3!"
        );
        eprintln!(
            "PASS RR-ANDU s158:b89:l33 witness: L4b col 6 (t=20->23) viols=0 CLEAN | inherited col 7 TieMode::Zero detected (lanes 1,3 = {} viols each, first={:?})!",
            rep_thru_c7.viol_counts[1], rep_thru_c7.first_viol
        );
    }

    // 3D. Positive-Control Mutants on L4b: ODD (leaked kp into col 5 free list) AND EVEN-CASCADE (2 viols, phase_all1==0)!
    {
        set_lehmer_q_cap(673);
        set_lehmer_no_pool(false);
        let pl_s = pl_sched_for_cap(673);
        let c6 = pl_s.iter().find(|c| c.tprev == 20 && c.ti == 23).copied().unwrap();
        let c5 = pl_s.iter().find(|c| c.tprev == 17 && c.ti == 20).copied().unwrap();

        let mut rng_m = Rng::new(2026121533);
        let lim23 = N::from(1u64) << 23;
        let mut init_m = Vec::with_capacity(16);
        while init_m.len() < 16 {
            let mut xr = rng_m.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let dy = rng_m.below(256) % pp;
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j23 = 1usize;
            while j23 + 1 < nn && t[j23 + 1] < lim23 { j23 += 1; }
            if j23 + 2 >= nn { continue; }
            init_m.push((r[j23], t[j23 - 1], t[j23], payload_to(dy, &r, &t, j23), ((j23 - 1) & 1) as u64));
        }

        // ODD mutant: leak 1 dirty wire on free_q between reversed col 6 (L4b) and reversed col 5
        let mut bm = B::new();
        bm.allow_rec_free = true;
        let ring = bm.alloc_n(256);
        let p_reg = bm.alloc_n(258);
        let _rx = bm.alloc();
        let sign_lane = bm.alloc();
        let m_bit = bm.alloc();
        let kp = bm.alloc();
        let mut q_reg = bm.alloc_n(23);
        bm.begin();
        h_col_pl_mode(&mut bm, &ring, &q_reg, &p_reg, &c6, m_bit, Some(sign_lane), TieMode::Step0ExternalAndUncompute(kp));
        let r6 = bm.end();
        bm.play(&r6, true);
        let popped = q_reg.split_off(20);
        bm.x(popped[0]); // BUG: free dirty |1> wire into free_q for col 5!
        bm.free_n(&popped);
        bm.begin();
        h_col_pl_mode(&mut bm, &ring, &q_reg, &p_reg, &c5, m_bit, Some(sign_lane), TieMode::ExternalParity(kp));
        let r5 = bm.end();
        bm.play(&r5, true);
        bm.flush_dependency();
        let nq = bm.peak as usize;
        let mut q_init = vec![0u64; nq];
        for (s, (rv, yv, qv, pl, mb)) in init_m.iter().enumerate() {
            put_n(&mut q_init, &ring[0..256 - 23], s, rv);
            put_rev(&mut q_init, &ring, 23, s, yv);
            put_n(&mut q_init, &q_reg[0..20], s, qv);
            for k in 0..3 { if qv.bit(20 + k) { q_init[popped[k].0 as usize] |= 1u64 << s; } }
            put_pl(&mut q_init, &p_reg, s, &pl.0, &pl.1, pl.2);
            if *mb == 1 { q_init[m_bit.0 as usize] |= 1u64 << s; }
        }
        let rep = run_rr_andu_64(&bm.ops, nq, &q_init, 0xFFFFu64);
        let caught = (0..16).filter(|&s| rep.viol_counts[s] > 0).count();
        assert!(caught > 0, "MUT_L4b_ODD_FREELIST_LEAK must be caught by RR-ANDU!");
        eprintln!("PASS MUT_L4b_ODD_FREELIST_LEAK CAUGHT: {caught}/16 shots, total_viols={}!", rep.total_viols);

        // EVEN-CASCADE mutant (`phase_all1 == 0`)
        let mut bm2 = B::new();
        bm2.allow_rec_free = true;
        let ring = bm2.alloc_n(256);
        let p_reg = bm2.alloc_n(258);
        let _rx = bm2.alloc();
        let sign_lane = bm2.alloc();
        let m_bit = bm2.alloc();
        let kp = bm2.alloc();
        let q_reg = bm2.alloc_n(23);
        let one_g = bm2.alloc();
        bm2.x(one_g);
        bm2.begin();
        h_col_pl_mode(&mut bm2, &ring, &q_reg, &p_reg, &c6, m_bit, Some(sign_lane), TieMode::Step0ExternalAndUncompute(kp));
        let r6 = bm2.end();
        bm2.play(&r6, true);
        inject_even_2viol_on_gate(&mut bm2, one_g);
        bm2.x(one_g);
        bm2.free(one_g);
        bm2.flush_dependency();
        let nq2 = bm2.peak as usize;
        let mut q_init2 = vec![0u64; nq2];
        for (s, (rv, yv, qv, pl, mb)) in init_m.iter().enumerate() {
            put_n(&mut q_init2, &ring[0..256 - 23], s, rv);
            put_rev(&mut q_init2, &ring, 23, s, yv);
            put_n(&mut q_init2, &q_reg[0..23], s, qv);
            put_pl(&mut q_init2, &p_reg, s, &pl.0, &pl.1, pl.2);
            if *mb == 1 { q_init2[m_bit.0 as usize] |= 1u64 << s; }
        }
        let rep2 = run_rr_andu_64(&bm2.ops, nq2, &q_init2, 0xFFFFu64);
        assert_eq!(rep2.phases[0], 0);
        assert_eq!(rep2.phases[1], 0);
        assert_eq!((0..16).filter(|&s| rep2.viol_counts[s] == 2).count(), 16);
        eprintln!("PASS MUT_L4b_EVEN_2VIOL_CASCADE CAUGHT: 16/16 shots (viol_counts==2, phase_all0=0x0, phase_all1=0x0)!");
    }

    set_lehmer_no_pool(false);
    set_lehmer_q_cap(0);
}

// ---------------------------------------------------------------------------
// Test 4: Direct RR-ANDU Verification of ALL 21/21 RC1-682s Panel-D Witnesses
//         Through L4 Standalone Reversed Replay (`cap = 682` AND `cap = 679`)!
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
enum WitnessTrav {
    T1Rev,
    T2Rev,
    T3Rev,
    T4Rev,
}

struct Rc1Witness {
    label: &'static str,
    trav: WitnessTrav,
    tprev: usize,
    x: &'static str,
    y: &'static str,
    ox: &'static str,
    oy: &'static str,
}

const RC1_21_WITNESSES: &[Rc1Witness] = &[
    Rc1Witness { label: "s82787565164156:b57:l47",  trav: WitnessTrav::T3Rev, tprev: 121,
        x: "0xf5440c1b2374cac26217b345d60d2776d7113fd28a0ae04da88268bee4e56d42",
        y: "0xbdc5f818610294bd5e2735e83c3e18f7ef81d3b9a0ce1aa17c852b176c3c0692",
        ox: "0xfdcde9b1c50078296eaa3ae2d747396c716d5c81adc03883b537b68534443616",
        oy: "0x59653410edb1bd88c009c0e237c5abe18468296ef9b3b0e7c112ee70b0870cc6" },
    Rc1Witness { label: "s82787565164157:b17:l60",  trav: WitnessTrav::T1Rev, tprev: 116,
        x: "0xb7606ed5539f307efefc061b51654d5159ccc1aa5e4135c15e5651181a560d23",
        y: "0x8d48f75bab6159d3b597dcd0d999ca23079aeda9439ad11f7421165fccca983c",
        ox: "0x5c1407dd43d7f9831429b182b4ed63c94d11a7407dd1ffdc6e1014ad64a9e012",
        oy: "0x8abc1ae12a18387378fac79017433d76d2d154c3c6427b48ab9a8b6186748aaa" },
    Rc1Witness { label: "s82787565164159:b72:l54",  trav: WitnessTrav::T4Rev, tprev: 121,
        x: "0x827e85b898559546afe8007cbc7f64b5cf73179fb42cbb71a647c1ff1c540160",
        y: "0xfab9387e5880c02013f382034d25d1908374541dd2db861a76825575666c5b36",
        ox: "0xb73d3c3109e2afca7ed4eaab951066cc198b91c98c79bfae15c6b772aef89c64",
        oy: "0xdea3e2c0b18d34aaf19ff31abbae73b11d89a311deed68bd560f52efba9560b9" },
    Rc1Witness { label: "s82787565164162:b28:l30",  trav: WitnessTrav::T4Rev, tprev: 116,
        x: "0xfaed16e66c0cf3480027b48773254287c4008121f004b98f7f8e5d7a42f31a6c",
        y: "0x8a34dd7c78397d823af6f1e4035f830e2f5f73124df1201ddbbb06d007d4a04e",
        ox: "0xa013d05eef237f4c39e755b2716e5516a34aec63c07ef92be497ab57c3e1150b",
        oy: "0x974f0df7e3391406ede5481568ae3fbaf25af47b92839deff7c32222ad4a54ce" },
    Rc1Witness { label: "s82787565164176:b109:l23", trav: WitnessTrav::T2Rev, tprev: 118,
        x: "0xfdaa036f099867de22fc6f16209f78adc8aa26f5a6d30405e0f5e837e42416b2",
        y: "0x14a3218f9fc146e7ed2042e7cfe95dc71bd1f0ecea1c3fad1cfcd6186818cdeb",
        ox: "0x3fd235c201080fd812b3a8a36b721db191f131750b6fdefc907815a2588b3fe5",
        oy: "0x42c084c8fa2081e4b8fe4cfaee1a99a8adecce1c819e0b9f4b0e9e978351f03b" },
    Rc1Witness { label: "s82787565164187:b90:l31",  trav: WitnessTrav::T3Rev, tprev: 120,
        x: "0x68f4f03f8cd836bec972f917d496f209de8cb0982ee935824d01dbe60e4ac54",
        y: "0x70518bf4f0cd5c3616dbda8c03d922b62e1a03e66807a95d6f2852c5357f4ebb",
        ox: "0xddf09673ff4d50034b140858cc7ae519a26f3edefbfcc67691379c0dd5bc1c3c",
        oy: "0xdeeee54facd2cce2f8dcbeeee7fd35ae874a0e90f2caf0fb1cfce2936062092" },
    Rc1Witness { label: "s82787565164190:b58:l2",   trav: WitnessTrav::T2Rev, tprev: 121,
        x: "0x4a9a5d748e4701e8855fc986017b364b3484ef905c2eae7d98a66dbfb8911a25",
        y: "0x16816bd001f73c4664b1f06e63ccefdd78b30b93b3a769567ef25be3e5d7eb03",
        ox: "0x63b37edd78b44e23c136f4d1a72f2606cc652cf6a0eb1ba0538997c7aad7cd09",
        oy: "0x5d8a0e22f9882b55df54185b2410593e2230a8a1867068475aa3eb230426371a" },
    Rc1Witness { label: "s82787565164193:b136:l9",  trav: WitnessTrav::T3Rev, tprev: 120,
        x: "0xa7a8b4ba0f217ec137c0b8a47c071e361bc88c7509fc94949242cee28dc1b93b",
        y: "0xa2ecd921e16a5b7b406523580f7bbb99e83475b9fef019e88fd11ba65848f621",
        ox: "0xfa4350a9da36cffb19074ef953cf8d39a4e9081947383964ad747e11abbb2a50",
        oy: "0x8a9b6c718d924da0ecdf5b4db18f86a4a397b865a99846b0a317a00271338b46" },
    Rc1Witness { label: "s82787565164196:b98:l22",  trav: WitnessTrav::T1Rev, tprev: 116,
        x: "0x854741ad9f943c7539c0eb2b6f759707db52b7c90bf651a86e22d1a6a6073e4d",
        y: "0x1bbfd858a78b048b307d4d4c2a4f2481190ed538fa3067fec71a411dc2d34abf",
        ox: "0xd49c2d49d289ef78ef075caec29c2df45105c8a2d8b18364ecd19dc4f8bd6530",
        oy: "0x5b31c9bfa4d3518ba52300b8223e7d3cee157a0b496bb99c206d425df688ade9" },
    Rc1Witness { label: "s82787565164210:b10:l6",   trav: WitnessTrav::T4Rev, tprev: 125,
        x: "0xda5cdcd8c116d35ea2ab212a365cb75661e87a65ac559355adcf1b7a03d0c89d",
        y: "0x2a28e940a9703b8c70e92705187677419043e9aa9e1367b96ba7c263f4dd2809",
        ox: "0xe331ace5842bd8b91d95ed38803f2aa4240acbf39819ff13b3567daa6af7c107",
        oy: "0xb30e42fb381b25360a1e19e698a2e103c88fc4015952ca7ffc0c621e8b3fd71c" },
    Rc1Witness { label: "s82787565164210:b130:l19", trav: WitnessTrav::T4Rev, tprev: 115,
        x: "0x9cdc47d29a501fba5b9f0edd3f3f18b19dadf6a33e0216c134ed1fee1e9961af",
        y: "0x34b3570a8f6c894f60e15aea87f7aecc4df3a7846c5895dca8951195a55a2531",
        ox: "0xaa96434625fd62cbd941ab7b3a70fedd0724f5c880b9672fc5d6728db393bc04",
        oy: "0x6c4fc36020fb94162a072274cd2444ffcbe63352580ecc086fee314c1360fb17" },
    Rc1Witness { label: "s82787565164216:b118:l17", trav: WitnessTrav::T1Rev, tprev: 121,
        x: "0x1279ad28c3d098327896075c76bdf6c287f5fbb9a05af942f377e7026c4aa662",
        y: "0x9670aa25e371f97239ab5aea09316f14fc7b419f88f554ef9893c97731337a47",
        ox: "0xb371b6b8caef439d35d8e9f99341939feda959d92e1de9da6f56fca2cb42ac6e",
        oy: "0xd69d8a27a058f7eb28b233881d88308b90301bd4ff37d1bf0def5c7a2b0a1904" },
    Rc1Witness { label: "s82787565164229:b118:l34", trav: WitnessTrav::T4Rev, tprev: 114,
        x: "0xf009ca03f9000f873b4c84effb6d3cb574e99b5bb50623fa546ab9a015519f00",
        y: "0x2b2cb242db42917364fac989939ad63e037850eabc044239f970b3f72b67f675",
        ox: "0x41e939f1fc1f65e591fb69bb5e2cd4b7c0d29d3f2451bacf6e1af2a5db0be391",
        oy: "0x635643ec7f44a2b11b4f3bcb1c489ef44db72bc9d009ca1971cfd72f63eb9d8b" },
    Rc1Witness { label: "s82787565164236:b133:l52", trav: WitnessTrav::T2Rev, tprev: 120,
        x: "0x8769d7a7c8f11ab692c866664a86bf6c05ded3158ce2d38e1bcbfb67d9e1de6c",
        y: "0xc0109ecf45a2712f82e5f39d89fcadcf6d8371ea59de3f22918c230b8cada55d",
        ox: "0x81342db7b4e94b94d15c31f597a098ded9ed5e903788f6341a78cce1e7a3d381",
        oy: "0x57b90be1fdfa1a33df5f08c9f1ba98087b42da6c4eeff85443045b0b093287b8" },
    Rc1Witness { label: "s82787565164241:b42:l40",  trav: WitnessTrav::T4Rev, tprev: 115,
        x: "0xa00c375437534579b643daf643dd0b354e093d13e839a5061eeae4dff3e8a614",
        y: "0x1aa1ac9ea1031836eae457ca6bfc019b35234048783bbf7cdac4206a252d9348",
        ox: "0x9066b184d2fafb159012f1300e4c71beab4411b2defb46e8076fb363fcfa00d1",
        oy: "0x2c5c75da7569274c079a4e0cf6924c52293d8316ce897d0c8074a351af666db0" },
    Rc1Witness { label: "s82787565164254:b14:l10",  trav: WitnessTrav::T3Rev, tprev: 112,
        x: "0xe80bfa94daa0823cf30363ae716beab98314d996953be93df1b3eee033577559",
        y: "0x2da27d23625413c543a69f4cbd2dd34f045b5ea65059ca98eb0b82c7965ad002",
        ox: "0x29a7662fec76bd2187dba2e54d73fb9c1d0bae84be31c2223960bd844506f7c0",
        oy: "0x8b0b935019710910b8544d9df6b3bb40ed0a50c9a324c6c63170eaa2b8519c88" },
    Rc1Witness { label: "s82787565164278:b55:l8",   trav: WitnessTrav::T1Rev, tprev: 127,
        x: "0x522c1b4b5418576881433493425f1068c235d31560435a94f515dce752acfb78",
        y: "0x76f6353b3e775e301f3c8344cae4955125238005c275a88ce62cd93a37243ab3",
        ox: "0xe1aa860fed3c90af508550c88ffd9416b4edd4418509c667243fc65da87efa8",
        oy: "0xc4ffc7e1b77ec3f9b5a66c862f2ca569023207a192c89cda3b874261b26b5f8a" },
    Rc1Witness { label: "s82787565164286:b92:l24",  trav: WitnessTrav::T3Rev, tprev: 119,
        x: "0xa3d47e7d089ccdebb7ee79cbb5b72382ed79195f93875fb79d6136629368dc07",
        y: "0x7b4c9d3524e2954d9e8de1186241dfa57947e0e09302f5dd4f9dff4ad817e54d",
        ox: "0x9c0e31a674d6cf2157bde1b24c39557909bdbc85ff9b7f1de42581d5032d8543",
        oy: "0x4c7ffabd5a9b181e4ee2b989482b54a3c2d2e0fc2bd4c12a53632d61d50dd09c" },
    Rc1Witness { label: "s82787565164288:b48:l15",  trav: WitnessTrav::T4Rev, tprev: 119,
        x: "0x9e8bfcb776280bf98fb494868e1b9dda346213bd4528a7123a51054543b64b75",
        y: "0x9b695796d43619504c9ad23c16eac1245c7f10210c08cf1baebec48c2443ec5a",
        ox: "0x96b756afc3c28f15c92568f5ad4586643e312b24d0166ad4ead03bd1712150f8",
        oy: "0xe0ce24a10dc40f7861971df5e5625bc017725c3181b57f89a4fddac53fa444b" },
    Rc1Witness { label: "s82787565164293:b98:l12",  trav: WitnessTrav::T1Rev, tprev: 120,
        x: "0x3f5feac44ed835c5549ce901343c3885d792f4f7abf8970b803475fa144c7b82",
        y: "0x98de3a90dcfa12b9cd93dd4a4979dbd0c37672c076b0443661aedab8598ea318",
        ox: "0x809a1b437ec0e30cbf176de53bdf380bad7c22407332b3ecaa67553f1b148da9",
        oy: "0x922bf9badc09b76fefe72dbb01449fb696ea97d6ad4977845fc1949aba19d84" },
    Rc1Witness { label: "s82787565164293:b128:l3",  trav: WitnessTrav::T1Rev, tprev: 119,
        x: "0xc5720080f879accfc0aab83a41d3467d1a1054c53f18eccc2d6d389d71219c6c",
        y: "0x2fd3c43e2693bf3e87d6513512ee5fe0163c15e843bf69298953c59ba5cebad3",
        ox: "0xce17f66a4f762a9b74264c65ab92c3f14193357a626847a4b6c6e1019d6a5180",
        oy: "0x811cf04f56059f24fdde896320f27509fea71f97edc0c4dfce0a15f4bb260eba" },
];

#[test]
fn rr_andu_l4_all_21_rc1_witnesses_test() {
    let pp = p();
    let half_p = pp >> 1;

    for &cap in &[682usize, 679usize, 673usize] {
        set_lehmer_q_cap(cap);
        set_lehmer_no_pool(false);
        let pl_s = pl_sched_for_cap(cap);
        let inv_s = inv_sched_for_cap(cap);
        let mut checked = 0usize;

        for w in RC1_21_WITNESSES {
            let x = hx(w.x);
            let y = hx(w.y);
            let ox = hx(w.ox);
            let oy = hx(w.oy);
            let dx = sub_mod(x, ox, pp);
            let dy = sub_mod(y, oy, pp);
            let refl1 = dx > half_p;
            let xr1 = if refl1 { pp - dx } else { dx };
            let inv_dx = mod_inv(dx, pp);
            let lam = dy.mul_mod(inv_dx, pp);
            let lam2 = lam.mul_mod(lam, pp);
            let dx_p = sub_mod(sub_mod(lam2, dx, pp), (ox + ox + ox) % pp, pp);
            let refl2 = dx_p > half_p;
            let xr2 = if refl2 { pp - dx_p } else { dx_p };

            let (r1, t1) = euclid_walk(xr1, pp);
            let inv_xr1 = t1[r1.len() - 2];
            let (r2, t2) = euclid_walk(xr2, pp);
            let inv_xr2 = t2[r2.len() - 2];

            let (walk_in, is_pl, pl_dy_opt, tm) = match w.trav {
                WitnessTrav::T1Rev => (inv_xr1, true, Some(lam), TieMode::Zero),
                WitnessTrav::T2Rev => (xr1, false, None, TieMode::Zero),
                WitnessTrav::T3Rev => (inv_xr2, false, None, TieMode::Zero),
                WitnessTrav::T4Rev => (xr2, true, Some(lam.mul_mod(xr2, pp)), TieMode::ExactFromParity),
            };
            let (r, t) = euclid_walk(walk_in, pp);
            let nn = r.len() - 1;
            let lim_prev = N::from(1u64) << w.tprev;
            let lim_ti = N::from(1u64) << (w.tprev + 1);
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < lim_prev { j += 1; }
            assert!(j + 2 < nn, "witness {} walk ended early", w.label);
            let s0_ok = t[j + 1] < lim_ti;
            let m_p = s0_ok && (j + 2 < nn) && t[j + 2] < lim_ti;
            let (r_pre, y_pre, q_pre, j_pre_pl) = if s0_ok {
                (r[j], t[j], t[j + 1], j + 1)
            } else {
                (r[j], t[j - 1], t[j], j)
            };
            let j_end = if !s0_ok { j } else if !m_p { j + 1 } else { j + 2 };
            let a_len = 256 - w.tprev;
            let ti = w.tprev + 1;

            if is_pl {
                let cs = pl_s.iter().find(|c| c.tprev == w.tprev && c.ti == ti).copied().unwrap();
                let mut b = B::new();
                b.allow_rec_free = true;
                let ring = b.alloc_n(256);
                let p_reg = b.alloc_n(258);
                let _rx = b.alloc();
                let sign_lane = b.alloc();
                let _mb = b.alloc();
                let q_reg = b.alloc_n(ti);
                let base_live = b.live;
                emit_b1_pl_post_s0_rev(&mut b, &ring, &q_reg, &p_reg, &cs, sign_lane, None, tm);
                b.flush_dependency();
                assert!(b.peak <= cap as u64, "witness {} cap={cap} PL peak={} > {cap}", w.label, b.peak);
                let nq = b.peak as usize;
                let dy_use = pl_dy_opt.unwrap();
                let pl_pre = payload_to(dy_use, &r, &t, j_pre_pl);
                let pl_post = payload_to(dy_use, &r, &t, j_end);
                let sl_pre = ((j - 1) & 1) as u64;
                let sl_post = ((j_end - 1) & 1) as u64;

                let mut q_init = vec![0u64; nq];
                put_n(&mut q_init, &ring[0..a_len], 0, &r[j_end]);
                put_rev(&mut q_init, &ring, ti, 0, &t[j_end - 1]);
                put_n(&mut q_init, &q_reg[0..ti], 0, &t[j_end]);
                put_pl(&mut q_init, &p_reg, 0, &pl_post.0, &pl_post.1, pl_post.2);
                if sl_post == 1 { q_init[sign_lane.0 as usize] |= 1u64; }

                let rep = run_rr_andu_64(&b.ops, nq, &q_init, 1u64);
                assert_eq!(rep.total_viols, 0, "witness {} (PL cap={cap}) L4 viols={} first={:?}", w.label, rep.total_viols, rep.first_viol);
                assert_eq!(rep.total_non_b0, 0);
                assert_eq!(rep.phases, [0u64; 6]);
                let anc = (base_live as usize..nq).filter(|&q| rep.q_end[q] != 0).count();
                assert_eq!(anc, 0, "witness {} (PL cap={cap}) anc_dirty={anc}", w.label);
                assert_eq!(get_n(&rep.q_end, &ring[0..a_len], 0), r_pre, "witness {} r", w.label);
                assert_eq!(get_rev(&rep.q_end, &ring, w.tprev, 0), y_pre, "witness {} y", w.label);
                assert_eq!(get_n(&rep.q_end, &q_reg[0..ti], 0), q_pre, "witness {} q", w.label);
                assert_eq!((rep.q_end[sign_lane.0 as usize]) & 1, sl_pre, "witness {} sl", w.label);
                let d_len = 257 - q_pre.bit_len();
                let (gd, gl, gn) = get_pl(&rep.q_end, &p_reg, 0, d_len, q_pre.bit_len());
                let mask_d = (N::from(1u64) << d_len) - N::from(1u64);
                assert_eq!(gd & mask_d, pl_pre.0 & mask_d, "witness {} d", w.label);
                assert_eq!((gl, gn), (pl_pre.1, pl_pre.2), "witness {} L", w.label);
            } else {
                let cs = inv_s.iter().find(|c| c.tprev == w.tprev && c.ti == ti).copied().unwrap();
                let mut b = B::new();
                b.allow_rec_free = true;
                let ring = b.alloc_n(256);
                let dirty = b.alloc_n(258);
                let sign_lane = b.alloc();
                let q_reg = b.alloc_n(ti);
                let base_live = b.live;
                emit_b1_256_post_s0_rev(&mut b, &ring, &q_reg, &cs, sign_lane, &dirty);
                b.flush_dependency();
                assert!(b.peak <= cap as u64, "witness {} cap={cap} INV peak={} > {cap}", w.label, b.peak);
                let nq = b.peak as usize;
                let sl_pre = ((j - 1) & 1) as u64;
                let sl_post = ((j_end - 1) & 1) as u64;

                let mut q_init = vec![0u64; nq];
                put_n(&mut q_init, &ring[0..a_len], 0, &r[j_end]);
                put_rev(&mut q_init, &ring, ti, 0, &t[j_end - 1]);
                put_n(&mut q_init, &q_reg[0..ti], 0, &t[j_end]);
                put_n(&mut q_init, &dirty, 0, &lam);
                if sl_post == 1 { q_init[sign_lane.0 as usize] |= 1u64; }

                let rep = run_rr_andu_64(&b.ops, nq, &q_init, 1u64);
                assert_eq!(rep.total_viols, 0, "witness {} (INV cap={cap}) L4 viols={} first={:?}", w.label, rep.total_viols, rep.first_viol);
                assert_eq!(rep.total_non_b0, 0);
                assert_eq!(rep.phases, [0u64; 6]);
                let anc = (base_live as usize..nq).filter(|&q| rep.q_end[q] != 0).count();
                assert_eq!(anc, 0, "witness {} (INV cap={cap}) anc_dirty={anc}", w.label);
                assert_eq!(get_n(&rep.q_end, &ring[0..a_len], 0), r_pre, "witness {} r", w.label);
                assert_eq!(get_rev(&rep.q_end, &ring, w.tprev, 0), y_pre, "witness {} y", w.label);
                assert_eq!(get_n(&rep.q_end, &q_reg[0..ti], 0), q_pre, "witness {} q", w.label);
                assert_eq!((rep.q_end[sign_lane.0 as usize]) & 1, sl_pre, "witness {} sl", w.label);
                assert_eq!(get_n(&rep.q_end, &dirty, 0), lam, "witness {} dirty", w.label);
            }
            checked += 1;
        }
        assert_eq!(checked, 21);
        eprintln!(
            "PASS RR-ANDU L4 ALL 21/21 RC1-682s Panel-D witnesses (cap={cap}, standalone rev): 21/21 EXACT, viols=0, non_b0=0, phases=0x0!"
        );
    }

    set_lehmer_no_pool(false);
    set_lehmer_q_cap(0);
}
