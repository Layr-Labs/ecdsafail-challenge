//! Hard-assert + dual-dirty-passenger + mutant + end-to-end B=1 column verification suite for Lever L3 & L3b
//! (Hybrid Full-`q0` / Chunked `c`-bit Zero-`q0` Streaming BSearch + `barrel_rot` `erase_qchunk_streaming_lzt`
//! / `div_rem_inplace_lzt_add_rem` + zero-`q_tmp` Step 0 payload advance).
//!
//! Attribution: Built on solver `dvvord` (`1f9783a7`, `720 x 82,164,684` T), upstream (public rows `551fadcb` / `6fbe52e1`) frozen
//! `exact-v5` (`dea835b`), `sub720-structural.patch` (public rows `551fadcb` / `6fbe52e1`), and Lever L1/L2 (`06658a4`).
//! Lever L3/L3b implementation & verification: Lever L3/L3b.

use super::builder::B;
use super::frogdrop_sched::{p, N};
use super::lehmer_inv::{
    div_rem_inplace_lzt_add_rem, erase_qchunk_streaming_lzt, erase_qk_streaming_lzt, ColSpec,
};
use super::lehmer_pl::{
    h_col_256, h_col_pl_mode, l3b_streaming_plan, set_lehmer_force_l3, set_lehmer_no_pool,
    set_lehmer_q_cap, step0_streaming_bsearch_advance, step0_streaming_bsearch_advance_chunked,
    step0_streaming_bsearch_pl, step0_streaming_bsearch_pl_chunked, TieMode, LEHMER_Q_CAP,
};
use super::tests_frogdrop::{run, Rng};
use crate::circuit::QubitId;

fn put_n(w: &mut [u64], qs: &[QubitId], shot: usize, v: &N) {
    for (i, &q) in qs.iter().enumerate() {
        if v.bit(i) {
            w[q.0 as usize] |= 1 << shot;
        } else {
            w[q.0 as usize] &= !(1 << shot);
        }
    }
}

fn get_n(w: &mut [u64], qs: &[QubitId], shot: usize) -> N {
    let mut v = N::ZERO;
    for (i, &q) in qs.iter().enumerate() {
        if (w[q.0 as usize] >> shot) & 1 == 1 {
            v |= N::from(1u64) << i;
        }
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

fn put_pl(w: &mut [u64], p_reg: &[QubitId], shot: usize, d: &N, l_abs: &N, l_neg: bool) {
    for i in 0..259 {
        w[p_reg[i].0 as usize] &= !(1 << shot);
    }
    for i in 0..256 {
        if d.bit(i) {
            w[p_reg[i].0 as usize] |= 1 << shot;
        }
    }
    for k in 0..256 {
        if l_abs.bit(k) {
            assert!(257 - k >= d.bit_len(), "overlap d/L in put_pl!");
            w[p_reg[257 - k].0 as usize] |= 1 << shot;
        }
    }
    if l_neg {
        w[p_reg[258].0 as usize] |= 1 << shot;
    }
}

fn expected_p_bits(d: &N, l_abs: &N, l_neg: bool) -> Vec<u64> {
    let mut exp = vec![0u64; 259];
    for i in 0..256 {
        if d.bit(i) {
            exp[i] = 1;
        }
    }
    for k in 0..256 {
        if l_abs.bit(k) {
            exp[257 - k] = 1;
        }
    }
    if l_neg {
        exp[258] = 1;
    }
    exp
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

/// Exact secp256k1 walk state at column boundary `t[j-1] < t[j] < 2^{tprev} <= t[j+1]`.
struct ColWalkCase {
    rj: N,
    tm1: N,
    tj: N,
    sl_in: u64,
    step0_ok: u64,
    q0_val: u64,
    // Step 0 exit state for (r, t)
    y_after_s0: N,
    q_after_s0: N,
    // Full B=1 column exit state (including optional second step m_p)
    m_total: usize, // 0, 1, or 2
    r_col_out: N,
    y_col_out: N,
    q_col_out: N,
    sl_col_out: u64,
    // TWO independent random payloads on the SAME walk (proves p_reg dirty-passenger invariance!)
    d_in: [N; 2],
    l_abs_in: [N; 2],
    l_neg_in: [bool; 2],
    d_s0_out: [N; 2],
    l_abs_s0_out: [N; 2],
    l_neg_s0_out: [bool; 2],
    d_col_out: [N; 2],
    l_abs_col_out: [N; 2],
    l_neg_col_out: [bool; 2],
    // Two independent random 259-bit dirty contents for standalone dirty tests
    dirty1: N,
    dirty2: N,
}

fn sample_col_cases(
    seed: u64,
    tprev: usize,
    q0_bits: usize,
    emax_lim: usize,
    acc_w: usize,
    require_hi_q: usize,
) -> Vec<ColWalkCase> {
    let pp = p();
    let mut rng = Rng::new(seed);
    let lim_prev = N::from(1u64) << tprev;
    let lim_next = N::from(1u64) << (tprev + 1);
    let q0_cap = N::from(1u64) << q0_bits;
    // Keep away from the extreme 2^{-(acc_w-4)} top_prod rounding boundary in unit correctness tests
    let safe_shift = 256usize.saturating_sub(acc_w.saturating_sub(5));
    let safe_margin = N::from(1u64) << safe_shift;

    let mut cases = Vec::with_capacity(64);
    let mut n_act = 0usize;
    let mut n_inact = 0usize;
    let mut n_hi_q = 0usize;
    let mut n_m2 = 0usize;

    while cases.len() < 64 {
        let mut xr = rng.below(256);
        if xr.is_zero() || xr >= pp {
            continue;
        }
        if xr > (pp >> 1) {
            xr = pp - xr;
        }
        let mut dy0 = rng.below(256);
        if dy0 >= pp {
            dy0 -= pp;
        }
        let mut dy1 = rng.below(256);
        if dy1 >= pp {
            dy1 -= pp;
        }
        let (r, t) = euclid_walk(xr, pp);
        let nn = r.len() - 1;
        let mut j = 1usize;
        while j + 1 < nn && t[j + 1] < lim_prev {
            j += 1;
        }
        if j + 2 >= nn {
            continue;
        }
        let q0 = r[j - 1] / r[j];
        if q0 >= q0_cap {
            continue;
        }
        let step0_ok = if t[j + 1] < lim_next { 1u64 } else { 0u64 };

        // Check top_prod_acc_signed safety margin for r[j] * (t[j-1] + q*t[j]) vs 2^256
        // For active shots: r[j]*t[j+1] = p - r[j+1]*t[j], gap to 2^256 >= r[j+1]*t[j];
        // r[j]*(t[j+1]+t[j]) - 2^256 >= (r[j]-r[j+1])*t[j] - (2^256 - p).
        let prod_hi_ok = if step0_ok == 1 {
            r[j + 1] * t[j] > safe_margin && (r[j] - r[j + 1]) * t[j] > safe_margin
        } else {
            // Largest q* with t[j-1] + q* * t[j] < 2^{ti}
            let q_star = (lim_next - N::from(1u64) - t[j - 1]) / t[j];
            let y_plus = t[j - 1] + (q_star + N::from(1u64)) * t[j];
            let prod_next = r[j] * y_plus;
            let two256 = N::from(1u64) << 256;
            prod_next + safe_margin < two256
        };
        if !prod_hi_ok {
            continue;
        }

        // Check full B=1 column step (m_total = 0, 1, or 2) and emax v2 bounds
        let (m_total, r_col_out, y_col_out, q_col_out) = if step0_ok == 0 {
            (0usize, r[j], t[j - 1], t[j])
        } else if t[j + 2] < lim_next {
            // Verify m_p acc safety and v2 bounds
            if (r[j + 1] * t[j + 1]) <= safe_margin {
                continue;
            }
            if r[j].trailing_zeros() > emax_lim
                || t[j].trailing_zeros() > emax_lim
                || t[j + 2].trailing_zeros() > emax_lim
                || r[j + 2].trailing_zeros() > emax_lim
            {
                continue;
            }
            (2usize, r[j + 2], t[j + 1], t[j + 2])
        } else {
            if r[j].trailing_zeros() > emax_lim
                || t[j].trailing_zeros() > emax_lim
                || t[j + 1].trailing_zeros() > emax_lim
                || r[j + 1].trailing_zeros() > emax_lim
            {
                continue;
            }
            (1usize, r[j + 1], t[j], t[j + 1])
        };

        let q0_u64 = q0.as_limbs()[0];
        let is_hi_q = step0_ok == 1 && q0_u64 >= 32;
        if cases.len() >= 44 && n_act < 24 && step0_ok == 0 {
            continue;
        }
        if cases.len() >= 48 && n_inact < 16 && step0_ok == 1 {
            continue;
        }
        if cases.len() >= 54 && n_hi_q < require_hi_q && !is_hi_q {
            continue;
        }
        if cases.len() >= 58 && n_m2 < 6 && m_total != 2 {
            continue;
        }

        let (d0_in, l0_in, n0_in) = payload_to(dy0, &r, &t, j);
        let (d1_in, l1_in, n1_in) = payload_to(dy1, &r, &t, j);
        let j_s0 = j + step0_ok as usize;
        let (d0_s0, l0_s0, n0_s0) = payload_to(dy0, &r, &t, j_s0);
        let (d1_s0, l1_s0, n1_s0) = payload_to(dy1, &r, &t, j_s0);
        let j_col = j + m_total;
        let (d0_col, l0_col, n0_col) = payload_to(dy0, &r, &t, j_col);
        let (d1_col, l1_col, n1_col) = payload_to(dy1, &r, &t, j_col);

        if step0_ok == 1 {
            n_act += 1;
        } else {
            n_inact += 1;
        }
        if is_hi_q {
            n_hi_q += 1;
        }
        if m_total == 2 {
            n_m2 += 1;
        }

        cases.push(ColWalkCase {
            rj: r[j],
            tm1: t[j - 1],
            tj: t[j],
            sl_in: ((j - 1) & 1) as u64,
            step0_ok,
            q0_val: q0_u64,
            y_after_s0: if step0_ok == 1 { t[j] } else { t[j - 1] },
            q_after_s0: if step0_ok == 1 { t[j + 1] } else { t[j] },
            m_total,
            r_col_out,
            y_col_out,
            q_col_out,
            sl_col_out: ((j + m_total - 1) & 1) as u64,
            d_in: [d0_in, d1_in],
            l_abs_in: [l0_in, l1_in],
            l_neg_in: [n0_in, n1_in],
            d_s0_out: [d0_s0, d1_s0],
            l_abs_s0_out: [l0_s0, l1_s0],
            l_neg_s0_out: [n0_s0, n1_s0],
            d_col_out: [d0_col, d1_col],
            l_abs_col_out: [l0_col, l1_col],
            l_neg_col_out: [n0_col, n1_col],
            dirty1: rng.below(256),
            dirty2: rng.below(256),
        });
    }
    eprintln!(
        "Sampled 64 real secp256k1 walks (tprev={tprev}, q0_bits={q0_bits}, acc_w={acc_w}): act={n_act}, inact={n_inact}, hi_q(>=32)={n_hi_q}, m2={n_m2}"
    );
    cases
}

/// Gate 1: Hard-assert + dual-dirty-passenger + adversarial `clz(tj)` tests for BOTH L3 division kernels
/// (`erase_qk_streaming_lzt` and `div_rem_inplace_lzt_add_rem`) at `NO_POOL` (`pool = []`).
#[test]
fn l3_erase_qk_and_div_rem_lzt_hard_assert_test() {
    let mut rng = Rng::new(2026121431);
    let tprev = 127usize;
    let ti = tprev + 1;
    let q0_bits = 20usize;

    // --- PART A: `erase_qk_streaming_lzt` across k in {0, 1, 5, 19}, gated=false & gated=true ---
    for &(gated, k) in &[(false, 0usize), (true, 0), (false, 1), (true, 5), (true, 19)] {
        struct ErCase {
            y_sl: N,
            tj: N,
            qk_in: u64,
            g: u64,
            exp_qk: u64,
            dirty1: N,
            dirty2: N,
        }
        let adv_clz = [0usize, 1, 2, 5, 10, 18, 19, 20, 21, 25, 30];
        let mut cases = Vec::with_capacity(64);
        for s in 0..64 {
            let g = if gated {
                if s < 8 { 0 } else { (s & 1) as u64 }
            } else {
                1
            };
            let (tj, y_sl, qk_in, exp_qk) = if g == 0 && s < 4 {
                // Extreme inactive edge case: tj == 0! Must be exact identity!
                let y = rng.below(ti);
                let qk = (s & 1) as u64;
                (N::ZERO, y, qk, qk)
            } else {
                let clz_v = if s < adv_clz.len() * 2 {
                    adv_clz[s % adv_clz.len()]
                } else {
                    (rng.next() as usize) % 24
                };
                let bl = tprev - clz_v;
                let tj = (N::from(1u64) << (bl - 1)) | rng.below(bl - 1);
                let tm1 = rng.below(bl) % tj;
                // Choose Q_curr < 2^{q0_bits - k} such that tm1 + Q_curr * (tj << k) < 2^{ti}
                let lim_y = N::from(1u64) << ti;
                let max_q_fit = if k < ti && (tj << k) < lim_y {
                    let room = lim_y - N::from(1u64) - tm1;
                    let qf = room / (tj << k);
                    let qcap = (N::from(1u64) << (q0_bits - k)) - N::from(1u64);
                    if qf < qcap { qf.as_limbs()[0] } else { qcap.as_limbs()[0] }
                } else {
                    0u64
                };
                let q_curr = if max_q_fit == 0 {
                    0u64
                } else if s % 3 == 0 {
                    max_q_fit
                } else if s % 3 == 1 {
                    max_q_fit.saturating_sub(1)
                } else {
                    rng.next() % (max_q_fit + 1)
                };
                let y_after = tm1 + (tj << k) * N::from(q_curr);
                assert!(y_after < lim_y);
                let true_lsb = q_curr & 1;
                let qk_init = if g == 1 { true_lsb } else { (s & 1) as u64 };
                let qk_expected = if g == 1 { 0 } else { qk_init };
                (tj, y_after, qk_init, qk_expected)
            };
            cases.push(ErCase {
                y_sl,
                tj,
                qk_in,
                g,
                exp_qk,
                dirty1: rng.below(256),
                dirty2: rng.below(256),
            });
        }

        let mut b = B::new();
        let y_reg = b.alloc_n(ti);
        let tj_reg = b.alloc_n(tprev);
        let qk_q = b.alloc();
        let g_q = if gated { Some(b.alloc()) } else { None };
        let dirty_reg = b.alloc_n(256);
        let sum_ovf = b.alloc();
        let g_sub = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let base_live = b.live;

        let tof0 = b.tof;
        erase_qk_streaming_lzt(&mut b, &y_reg, sum_ovf, &tj_reg, k, q0_bits, qk_q, g_q, g_sub, c0, h, &[], &dirty_reg);
        b.flush_dependency();
        let tof_used = b.tof - tof0;

        // Hard assert exact scratch budget: lzt(5) + q_pad(1) + do_div(1) + temps(5) = 12 Q (ZERO hidden carries!)
        assert_eq!(b.live, base_live, "erase_qk_streaming_lzt leaked qubits!");
        assert_eq!(
            b.peak,
            base_live + 12,
            "erase_qk_streaming_lzt (gated={gated}, k={k}) peak {} != base+12 ({})",
            b.peak,
            base_live + 12
        );

        let mut prev_out: Option<Vec<u64>> = None;
        for pass in 0..2 {
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &y_reg, s, &c.y_sl);
                    put_n(w, &tj_reg, s, &c.tj);
                    if c.qk_in == 1 { w[qk_q.0 as usize] |= 1 << s; }
                    if let Some(gq) = g_q {
                        if c.g == 1 { w[gq.0 as usize] |= 1 << s; }
                    }
                    put_n(w, &dirty_reg, s, if pass == 0 { &c.dirty1 } else { &c.dirty2 });
                }
            });
            assert_eq!(sim.phase, 0, "erase_qk_streaming_lzt (gated={gated}, k={k}, pass={pass}) PHASE ERROR: {:016x}", sim.phase);
            assert_eq!(sim.q[sum_ovf.0 as usize], 0);
            assert_eq!(sim.q[g_sub.0 as usize], 0);
            assert_eq!(sim.q[c0.0 as usize], 0);
            assert_eq!(sim.q[h.0 as usize], 0);
            for q in (base_live as usize)..(b.peak as usize) {
                assert_eq!(sim.q[q], 0, "erase_qk_streaming_lzt scratch leak q{q}: {:016x}", sim.q[q]);
            }
            let mut cur_out = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &y_reg, s), c.y_sl, "y_sl modified shot {s}");
                assert_eq!(get_n(&mut sim.q, &tj_reg, s), c.tj, "tj modified shot {s}");
                let exp_d = if pass == 0 { c.dirty1 } else { c.dirty2 };
                assert_eq!(get_n(&mut sim.q, &dirty_reg, s), exp_d, "dirty corrupted pass={pass} shot {s}");
                let got_qk = (sim.q[qk_q.0 as usize] >> s) & 1;
                assert_eq!(got_qk, c.exp_qk, "qk mismatch (gated={gated}, k={k}, pass={pass}, shot={s})");
                cur_out.push(got_qk);
            }
            if let Some(ref prev) = prev_out {
                assert_eq!(&cur_out, prev, "erase_qk_streaming_lzt depended on dirty content!");
            }
            prev_out = Some(cur_out);
        }
        eprintln!(
            "PASS l3_erase_qk_streaming_lzt (gated={gated}, k={k}, NO_POOL): 64/64 x2-dirty EXACT (incl clz 0..30 & tj=0), peak=base+12 (0 hidden carries), T={tof_used}"
        );
    }

    // --- PART B: `div_rem_inplace_lzt_add_rem` (is_sub=true & is_sub=false, NO_POOL, ZERO q_tmp, ZERO ge_chain!) ---
    for &is_sub in &[true, false] {
        struct RemCase {
            l_in: N,
            y_base: N,
            q_reg: N,
            step0_ok: u64,
            exp_l_out: N,
            dirty1: N,
            dirty2: N,
        }
        let adv_clz = [0usize, 1, 2, 10, 18, 19];
        let l_bits = ti + 3;
        let l_mask = (N::from(1u64) << l_bits) - N::from(1u64);
        let mut cases = Vec::with_capacity(64);
        for s in 0..64 {
            let step0_ok = if s < 16 { 0u64 } else { 1u64 };
            let l_in = rng.below(l_bits);
            let (y_base, q_reg, exp_l_out) = if step0_ok == 0 {
                let yb = if s < 4 { N::ZERO } else { rng.below(tprev) };
                let qr = rng.below(tprev);
                (yb, qr, l_in)
            } else {
                let clz_v = if s < 16 + adv_clz.len() * 3 {
                    adv_clz[(s - 16) % adv_clz.len()]
                } else {
                    (rng.next() as usize) % q0_bits
                };
                let bl = tprev - clz_v;
                let tj = (N::from(1u64) << (bl - 1)) | rng.below(bl - 1);
                let tm1 = rng.below(bl) % tj;
                let lim_prev = N::from(1u64) << tprev;
                let lim_next = N::from(1u64) << ti;
                let q_min = (lim_prev - tm1 + tj - N::from(1u64)) / tj;
                let q_max_fit = (lim_next - N::from(1u64) - tm1) / tj;
                let q_cap = (N::from(1u64) << q0_bits) - N::from(1u64);
                let q_hi = if q_max_fit < q_cap { q_max_fit } else { q_cap };
                let q_val = if q_hi <= q_min {
                    q_min
                } else {
                    q_min + N::from(rng.next() % ((q_hi - q_min).as_limbs()[0] + 1))
                };
                let tjp1 = tm1 + q_val * tj;
                assert!(tjp1 >= lim_prev && tjp1 < lim_next);
                let exp_l = if is_sub {
                    (l_in + (N::from(1u64) << l_bits) - tm1) & l_mask
                } else {
                    (l_in + tm1) & l_mask
                };
                (tj, tjp1, exp_l)
            };
            cases.push(RemCase {
                l_in,
                y_base,
                q_reg,
                step0_ok,
                exp_l_out,
                dirty1: rng.below(256),
                dirty2: rng.below(256),
            });
        }

        let mut b = B::new();
        let l_ext = b.alloc_n(l_bits);
        let q_reg = b.alloc_n(ti);
        let y_base = b.alloc_n(tprev);
        let step0_ok = b.alloc();
        let g_tmp = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let dirty_reg = b.alloc_n(256);
        let base_live = b.live;

        let tof0 = b.tof;
        div_rem_inplace_lzt_add_rem(
            &mut b, &l_ext, &q_reg, &y_base, q0_bits, step0_ok, is_sub, g_tmp, c0, h, &[], &dirty_reg,
        );
        b.flush_dependency();
        let tof_used = b.tof - tof0;

        // Hard assert ONLY +8 Q (q_pad0 + q_pad1 + lzt(5) + do_div(1) — ZERO q_tmp, ZERO ge_chain!)
        assert_eq!(b.live, base_live);
        assert_eq!(
            b.peak,
            base_live + 8,
            "div_rem_inplace_lzt_add_rem (is_sub={is_sub}) peak {} != base+8 ({})",
            b.peak,
            base_live + 8
        );

        let mut prev_out: Option<Vec<N>> = None;
        for pass in 0..2 {
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &l_ext, s, &c.l_in);
                    put_n(w, &q_reg, s, &c.q_reg);
                    put_n(w, &y_base, s, &c.y_base);
                    if c.step0_ok == 1 { w[step0_ok.0 as usize] |= 1 << s; }
                    put_n(w, &dirty_reg, s, if pass == 0 { &c.dirty1 } else { &c.dirty2 });
                }
            });
            assert_eq!(sim.phase, 0, "div_rem_inplace_lzt_add_rem phase error!");
            assert_eq!(sim.q[g_tmp.0 as usize], 0);
            assert_eq!(sim.q[c0.0 as usize], 0);
            assert_eq!(sim.q[h.0 as usize], 0);
            for q in (base_live as usize)..(b.peak as usize) {
                assert_eq!(sim.q[q], 0, "div_rem_inplace_lzt_add_rem scratch leak q{q}");
            }
            let mut cur_out = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &q_reg, s), c.q_reg, "q_reg corrupted shot {s}");
                assert_eq!(get_n(&mut sim.q, &y_base, s), c.y_base, "y_base corrupted shot {s}");
                let exp_d = if pass == 0 { c.dirty1 } else { c.dirty2 };
                assert_eq!(get_n(&mut sim.q, &dirty_reg, s), exp_d, "dirty corrupted pass={pass} shot {s}");
                let gl = get_n(&mut sim.q, &l_ext, s);
                assert_eq!(gl, c.exp_l_out, "l_ext mismatch (is_sub={is_sub}, pass={pass}, shot={s})");
                cur_out.push(gl);
            }
            if let Some(ref prev) = prev_out {
                assert_eq!(&cur_out, prev, "div_rem_inplace_lzt_add_rem depended on dirty content!");
            }
            prev_out = Some(cur_out);
        }
        eprintln!(
            "PASS l3_div_rem_inplace_lzt_add_rem (is_sub={is_sub}, NO_POOL): 64/64 x2-dirty EXACT, peak=base+8 (ZERO q_tmp, ZERO ge_chain!), T={tof_used}"
        );
    }
}

/// Gate 2: Hard-assert + dual-dirty-passenger (EVERY borrowed wire of `p_reg[0..259]`) + 2-mutant test
/// for `step0_streaming_bsearch_advance` at exact persistent base (`646 Q` at `t=127`, `590 Q` at `t=71`, `NO_POOL`).
#[test]
fn l3_step0_streaming_bsearch_advance_hard_assert_test() {
    set_lehmer_no_pool(true);
    set_lehmer_q_cap(682);

    // Test 3 exact operating points:
    //  (1) tprev=127, q0=20, acc=28 -> exact peak 681 Q!
    //  (2) tprev=127, q0=22, acc=29 -> exact peak 682 Q!
    //  (3) tprev=71,  q0=23, acc=40 -> exact peak 637 Q (<< 682 Q)!
    for &(tprev, q0_bits, acc_w, exp_peak) in &[
        (127usize, 20usize, 28usize, 681u64),
        (127, 22, 29, 682),
        (71, 23, 40, 637),
    ] {
        let ti = tprev + 1;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121440 + tprev as u64 + q0_bits as u64, tprev, q0_bits, 30, acc_w, 6);

        let mut b = B::new();
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(259); // ALL 259 wires are borrowed dirty wires!
        let q_reg = b.alloc_n(ti);
        let _refl = b.alloc();
        let _sl = b.alloc();
        let _mb = b.alloc();
        let base_live = b.live;
        assert_eq!(base_live, (518 + ti) as u64);

        let c0 = b.alloc();
        let h = b.alloc();
        let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
        let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();

        let tof0 = b.tof;
        b.reset_local_peak();
        let step0_ok = step0_streaming_bsearch_advance(&mut b, &r_sl, &y_base, &q_reg, q0_bits, acc_w, c0, h, &p_reg);
        let peak_adv = b.reset_local_peak();
        b.cx(q_reg[tprev], step0_ok); // verify exact q_reg[tprev] == step0_ok identity before freeing
        let step0_copy = b.alloc();
        b.cx(q_reg[tprev], step0_copy);
        b.free(step0_ok);
        b.free(h);
        b.free(c0);
        b.flush_dependency();
        let tof_used = b.tof - tof0;

        assert_eq!(b.live, base_live + 1, "step0_streaming_bsearch_advance leaked qubits!");
        assert_eq!(
            peak_adv, exp_peak,
            "L3 BSearch (tprev={tprev}, q0={q0_bits}, acc={acc_w}) peak {peak_adv} != exact {exp_peak} Q!"
        );
        assert_eq!(b.peak, exp_peak);

        let mut prev_out: Option<Vec<(N, N, u64)>> = None;
        for pass in 0..2 {
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &r_sl, s, &c.rj);
                    put_n(w, &y_base, s, &c.tm1);
                    put_n(w, &q_reg, s, &c.tj);
                    // Put 259-bit random dirty content on EVERY wire of p_reg[0..259]!
                    let d_lo = if pass == 0 { c.dirty1 } else { c.dirty2 };
                    put_n(w, &p_reg[0..256], s, &d_lo);
                    for hi_i in 0..3 {
                        if ((c.q0_val >> (hi_i + pass * 3)) & 1) == 1 {
                            w[p_reg[256 + hi_i].0 as usize] |= 1 << s;
                        }
                    }
                }
            });
            assert_eq!(sim.phase, 0, "L3 BSearch (tprev={tprev}, pass={pass}) PHASE ERROR: {:016x}", sim.phase);
            // Assert step0_ok identity check left original wire clean & ALL scratch q >= base_live (except step0_copy) == 0
            for q in (base_live as usize)..(b.peak as usize) {
                if q == step0_copy.0 as usize { continue; }
                assert_eq!(sim.q[q], 0, "L3 BSearch SCRATCH LEAK pass={pass} q{q}: {:016x}", sim.q[q]);
            }
            let mut cur_out = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &r_sl, s), c.rj, "r_sl corrupted shot {s}");
                // Check EVERY wire of p_reg[0..259] restored bit-for-bit!
                let exp_lo = if pass == 0 { c.dirty1 } else { c.dirty2 };
                assert_eq!(get_n(&mut sim.q, &p_reg[0..256], s), exp_lo, "p_reg[0..256] dirty corrupted pass={pass} shot {s}");
                for hi_i in 0..3 {
                    let exp_hi = (c.q0_val >> (hi_i + pass * 3)) & 1;
                    let got_hi = (sim.q[p_reg[256 + hi_i].0 as usize] >> s) & 1;
                    assert_eq!(got_hi, exp_hi, "p_reg[{}] dirty corrupted pass={pass} shot {s}", 256 + hi_i);
                }
                let gy = get_n(&mut sim.q, &y_base, s);
                let gq = get_n(&mut sim.q, &q_reg, s);
                let gok = (sim.q[step0_copy.0 as usize] >> s) & 1;
                assert_eq!(gok, c.step0_ok, "step0_ok mismatch (tprev={tprev}, pass={pass}, shot={s}, q0={})", c.q0_val);
                assert_eq!(gy, c.y_after_s0, "y_base mismatch (tprev={tprev}, pass={pass}, shot={s})");
                assert_eq!(gq, c.q_after_s0, "q_reg mismatch (tprev={tprev}, pass={pass}, shot={s})");
                cur_out.push((gy, gq, gok));
            }
            if let Some(ref prev) = prev_out {
                assert_eq!(&cur_out, prev, "L3 BSearch output depended on p_reg dirty passenger content!");
            }
            prev_out = Some(cur_out);
        }
        eprintln!(
            "PASS l3_step0_streaming_bsearch_advance (tprev={tprev}->{} q0={q0_bits} acc={acc_w} NO_POOL): 64/64 x2-dirty(259Q) EXACT, 0 phase, ALL scratch CLEAN, peak=={} Q, T={tof_used}",
            ti, peak_adv
        );
    }

    // --- MUTANT #1: shrink q0_bits = 4 (< hi_q shots with q0 >= 32) -> MUST fail loudly! ---
    {
        let tprev = 127usize;
        let ti = 128usize;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121440 + 127 + 20, tprev, 20, 30, 28, 6);
        let mut bm = B::new();
        let ring_m = bm.alloc_n(256);
        let p_m = bm.alloc_n(259);
        let q_m = bm.alloc_n(ti);
        let c0_m = bm.alloc();
        let h_m = bm.alloc();
        let r_sl_m: Vec<QubitId> = ring_m[0..a_len].to_vec();
        let y_base_m: Vec<QubitId> = (0..tprev).map(|k| ring_m[255 - k]).collect();
        let s0_m = step0_streaming_bsearch_advance(&mut bm, &r_sl_m, &y_base_m, &q_m, 4, 28, c0_m, h_m, &p_m);
        bm.flush_dependency();
        let sim_m = run(&bm.ops, bm.peak as usize, &|w| {
            for (s, c) in cases.iter().enumerate() {
                put_n(w, &r_sl_m, s, &c.rj);
                put_n(w, &y_base_m, s, &c.tm1);
                put_n(w, &q_m, s, &c.tj);
                put_n(w, &p_m[0..256], s, &c.dirty1);
            }
        });
        let mut caught = 0usize;
        let mut sim_m = sim_m;
        for (s, c) in cases.iter().enumerate() {
            let gok = (sim_m.q[s0_m.0 as usize] >> s) & 1;
            let gq = get_n(&mut sim_m.q, &q_m, s);
            if gok != c.step0_ok || gq != c.q_after_s0 {
                caught += 1;
            }
        }
        assert!(caught >= 6, "L3 BSearch mutant q0=4 should catch >= 6 hi-q shots, caught {caught}");
        eprintln!("PASS l3_step0_streaming_bsearch_advance MUTANT #1 CAUGHT (q0=4 -> {caught}/64 wrong step0_ok/q_out)!");
    }

    // --- MUTANT #2: break erase_qk_streaming_lzt by calling it with wrong k+1 -> MUST leave qk dirty! ---
    {
        let tprev = 127usize;
        let ti = 128usize;
        let mut bm = B::new();
        let y_m = bm.alloc_n(ti);
        let tj_m = bm.alloc_n(tprev);
        let qk_m = bm.alloc();
        let dirty_m = bm.alloc_n(256);
        let sum_m = bm.alloc();
        let gsub_m = bm.alloc();
        let c0_m = bm.alloc();
        let h_m = bm.alloc();
        // Wrong bit k=1 passed when value was built for k=0 with odd q_curr=3!
        erase_qk_streaming_lzt(&mut bm, &y_m, sum_m, &tj_m, 1, 20, qk_m, None, gsub_m, c0_m, h_m, &[], &dirty_m);
        bm.flush_dependency();
        let tj_val = (N::from(1u64) << 120) + N::from(12345u64);
        let tm1_val = N::from(777u64);
        let y_val = tm1_val + tj_val * N::from(3u64); // q_curr at k=0 is 3 (odd -> qk=1), but at k=1 is 1? Use q_curr=5 (at k=0 odd=1, at k=1 is 2 even=0 -> mismatch!)
        let y_val5 = tm1_val + tj_val * N::from(5u64);
        let sim_m = run(&bm.ops, bm.peak as usize, &|w| {
            put_n(w, &y_m, 0, &y_val5);
            put_n(w, &tj_m, 0, &tj_val);
            w[qk_m.0 as usize] |= 1; // qk_in = 1 (true LSB for k=0)
            let _ = y_val;
        });
        assert_ne!((sim_m.q[qk_m.0 as usize]) & 1, 0, "MUTANT #2 NOT CAUGHT: wrong k should fail to erase qk!");
        eprintln!("PASS l3_erase_qk_streaming_lzt MUTANT #2 CAUGHT (wrong k=1 vs k=0 left qk=1 != 0)!");
    }

    set_lehmer_no_pool(false);
    set_lehmer_q_cap(LEHMER_Q_CAP);
}

/// Gate 3: Full L3 `B = 1` Stage 1.0 (`step0_streaming_bsearch_pl`: Streaming BSearch + `step0_payload_div_d_inplace`
/// + `step0_payload_update_l_after_adv_lzt`) at exact `646 Q` base + `NO_POOL`:
///   - Verifies exact peaks: `681 Q` (`q0=20, acc=28`), `682 Q` (`q0=22, acc=29`), `637 Q` (`t=71, q0=23, acc=40`).
///   - Verifies 64/64 × 2 independent random payloads `(dy0, dy1)` (ExactFromParity AND TieMode::Zero).
///   - Verifies exact gate-for-gate round-trip inverse (`fwd` + `inv` -> exact identity, proving `H_pl^{-1}` & `T4`!).
#[test]
fn l3_step0_streaming_bsearch_pl_full_s10_hard_assert_test() {
    set_lehmer_no_pool(true);
    set_lehmer_q_cap(682);

    for &(tprev, q0_bits, acc_w, tie_mode, exp_peak) in &[
        (127usize, 20usize, 28usize, TieMode::ExactFromParity, 681u64),
        (127, 22, 29, TieMode::Zero, 682),
        (71, 23, 40, TieMode::ExactFromParity, 637),
    ] {
        let ti = tprev + 1;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121470 + tprev as u64 + q0_bits as u64, tprev, q0_bits, 30, acc_w, 4);

        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(259);
        let q_reg = b.alloc_n(ti);
        let _refl = b.alloc();
        let sign_lane = b.alloc();
        let _mb = b.alloc();
        let base_live = b.live;
        assert_eq!(base_live, (518 + ti) as u64);

        let c0 = b.alloc();
        let h = b.alloc();
        let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
        let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
        let mut dirty_l = Vec::with_capacity(2 * a_len);
        dirty_l.extend_from_slice(&r_sl);
        dirty_l.extend_from_slice(&p_reg[0..a_len]);

        let tof0 = b.tof;
        b.reset_local_peak();
        b.begin();
        let s0_ok = step0_streaming_bsearch_pl(
            &mut b, &r_sl, &y_base, &q_reg, &p_reg, tprev, ti, q0_bits, acc_w,
            sign_lane, tie_mode, c0, h, &dirty_l,
        );
        b.cx(q_reg[tprev], s0_ok);
        b.free(s0_ok);
        let s10_rec = b.end();
        b.play(&s10_rec, false);
        let pk_s10 = b.peak;
        b.flush_dependency();
        let tof_used = b.tof - tof0;

        assert_eq!(b.live, base_live + 2, "L3 S1.0 PL leaked qubits!");
        assert_eq!(
            pk_s10, exp_peak,
            "L3 S1.0 PL (tprev={tprev}, q0={q0_bits}, acc={acc_w}, {tie_mode:?}) peak {pk_s10} != exact {exp_peak} Q!"
        );

        let mut prev_walk: Option<Vec<(N, N, u64)>> = None;
        for pass in 0..2 {
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &r_sl, s, &c.rj);
                    put_n(w, &y_base, s, &c.tm1);
                    put_n(w, &q_reg, s, &c.tj);
                    put_pl(w, &p_reg, s, &c.d_in[pass], &c.l_abs_in[pass], c.l_neg_in[pass]);
                    if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim.phase, 0, "L3 S1.0 PL (tprev={tprev}, pass={pass}) PHASE ERROR: {:016x}", sim.phase);
            for q in (base_live as usize)..(b.peak as usize) {
                assert_eq!(sim.q[q], 0, "L3 S1.0 PL SCRATCH LEAK pass={pass} q{q}: {:016x}", sim.q[q]);
            }
            let mut cur_walk = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &r_sl, s), c.rj, "r_sl corrupted shot {s}");
                let gy = get_n(&mut sim.q, &y_base, s);
                let gq = get_n(&mut sim.q, &q_reg, s);
                let gok = (sim.q[q_reg[tprev].0 as usize] >> s) & 1;
                assert_eq!(gok, c.step0_ok, "step0_ok mismatch shot {s}");
                assert_eq!(gy, c.y_after_s0, "y_base mismatch shot {s}");
                assert_eq!(gq, c.q_after_s0, "q_reg mismatch shot {s}");
                let mut got_p = vec![0u64; 259];
                for i in 0..259 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }
                let exp_p = expected_p_bits(&c.d_s0_out[pass], &c.l_abs_s0_out[pass], c.l_neg_s0_out[pass]);
                assert_eq!(got_p, exp_p, "L3 S1.0 PL p_reg (d, L) mismatch (tprev={tprev}, {tie_mode:?}, pass={pass}, shot={s}, ok={})", c.step0_ok);
                cur_walk.push((gy, gq, gok));
            }
            if let Some(ref prev) = prev_walk {
                assert_eq!(&cur_walk, prev, "L3 S1.0 PL walk depended on p_reg payload content!");
            }
            prev_walk = Some(cur_walk);
        }

        // Exact round-trip inverse check (proves H_pl^{-1} & T4 compatibility!)
        b.play(&s10_rec, true);
        b.free(h);
        b.free(c0);
        b.flush_dependency();
        assert_eq!(b.live, base_live, "L3 S1.0 PL round-trip leaked qubits!");
        let mut sim_rt = run(&b.ops, b.peak as usize, &|w| {
            for (s, c) in cases.iter().enumerate() {
                put_n(w, &r_sl, s, &c.rj);
                put_n(w, &y_base, s, &c.tm1);
                put_n(w, &q_reg, s, &c.tj);
                put_pl(w, &p_reg, s, &c.d_in[0], &c.l_abs_in[0], c.l_neg_in[0]);
                if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
            }
        });
        assert_eq!(sim_rt.phase, 0, "L3 S1.0 PL round-trip PHASE ERROR!");
        for q in (base_live as usize)..(b.peak as usize) {
            assert_eq!(sim_rt.q[q], 0, "L3 S1.0 PL round-trip SCRATCH LEAK q{q}");
        }
        for (s, c) in cases.iter().enumerate() {
            assert_eq!(get_n(&mut sim_rt.q, &r_sl, s), c.rj, "RT rj shot {s}");
            assert_eq!(get_n(&mut sim_rt.q, &y_base, s), c.tm1, "RT tm1 shot {s}");
            assert_eq!(get_n(&mut sim_rt.q, &q_reg, s), c.tj, "RT tj shot {s}");
            let mut got_p = vec![0u64; 259];
            for i in 0..259 { got_p[i] = (sim_rt.q[p_reg[i].0 as usize] >> s) & 1; }
            let exp_p = expected_p_bits(&c.d_in[0], &c.l_abs_in[0], c.l_neg_in[0]);
            assert_eq!(got_p, exp_p, "RT p_reg shot {s}");
        }

        eprintln!(
            "PASS l3_step0_streaming_bsearch_pl (tprev={tprev}->{} q0={q0_bits} acc={acc_w} {tie_mode:?} NO_POOL): 64/64 x2-payload EXACT + round-trip OK, 0 phase, ALL scratch CLEAN, peak=={} Q, T={tof_used}",
            ti, pk_s10
        );
    }

    // Also verify POOLED mode (`NO_POOL=false`, `cap=682`) — real production build mode!
    set_lehmer_no_pool(false);
    set_lehmer_q_cap(682);
    for &(tprev, q0_bits, acc_w) in &[(71usize, 23usize, 40usize), (127, 20, 29)] {
        let ti = tprev + 1;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121479 + tprev as u64, tprev, q0_bits, 30, acc_w, 4);
        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(259);
        let q_reg = b.alloc_n(ti);
        let _refl = b.alloc();
        let sign_lane = b.alloc();
        let _mb = b.alloc();
        let base_live = b.live;
        let c0 = b.alloc();
        let h = b.alloc();
        let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
        let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
        let mut dirty_l = Vec::with_capacity(2 * a_len);
        dirty_l.extend_from_slice(&r_sl);
        dirty_l.extend_from_slice(&p_reg[0..a_len]);

        let tof0 = b.tof;
        let s0_ok = step0_streaming_bsearch_pl(
            &mut b, &r_sl, &y_base, &q_reg, &p_reg, tprev, ti, q0_bits, acc_w,
            sign_lane, TieMode::ExactFromParity, c0, h, &dirty_l,
        );
        b.cx(q_reg[tprev], s0_ok);
        b.free(s0_ok);
        b.free(h);
        b.free(c0);
        b.flush_dependency();
        let tof_used = b.tof - tof0;
        assert_eq!(b.live, base_live, "POOLED L3 S1.0 leaked qubits!");
        assert!(b.peak <= 682, "POOLED L3 S1.0 exceeded cap=682: peak={}", b.peak);

        let mut sim = run(&b.ops, b.peak as usize, &|w| {
            for (s, c) in cases.iter().enumerate() {
                put_n(w, &r_sl, s, &c.rj);
                put_n(w, &y_base, s, &c.tm1);
                put_n(w, &q_reg, s, &c.tj);
                put_pl(w, &p_reg, s, &c.d_in[0], &c.l_abs_in[0], c.l_neg_in[0]);
                if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
            }
        });
        assert_eq!(sim.phase, 0, "POOLED L3 S1.0 PHASE ERROR: {:016x}", sim.phase);
        for q in (base_live as usize)..(b.peak as usize) {
            assert_eq!(sim.q[q], 0, "POOLED L3 S1.0 SCRATCH LEAK q{q}: {:016x}", sim.q[q]);
        }
        for (s, c) in cases.iter().enumerate() {
            assert_eq!(get_n(&mut sim.q, &y_base, s), c.y_after_s0);
            assert_eq!(get_n(&mut sim.q, &q_reg, s), c.q_after_s0);
            let mut got_p = vec![0u64; 259];
            for i in 0..259 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }
            assert_eq!(got_p, expected_p_bits(&c.d_s0_out[0], &c.l_abs_s0_out[0], c.l_neg_s0_out[0]));
        }
        eprintln!(
            "PASS l3_step0_streaming_bsearch_pl (tprev={tprev}->{} q0={q0_bits} acc={acc_w} POOLED cap=682): 64/64 EXACT, 0 phase, ALL scratch CLEAN, peak={} Q (<=682), T={tof_used}",
            ti, b.peak
        );
    }

    set_lehmer_no_pool(false);
    set_lehmer_q_cap(LEHMER_Q_CAP);
}

/// Gate 4: End-to-end `B = 1` column integration through actual `h_col_pl_mode` and `h_col_256`
/// verifying automatic L3 activation at `cap = 682` (`PL t=71->72, t=127->128`; `INV t=73->74, t=127->128`).
#[test]
fn l3_full_b1_column_h_col_256_and_pl_gate_test() {
    set_lehmer_no_pool(true);
    set_lehmer_q_cap(682);

    // --- PART A: `h_col_pl_mode` (B=1 at tprev=71->72 q0=23 AND tprev=127->128 q0=20) ---
    for &(tprev, q0_bits, emax) in &[(71usize, 23usize, 22usize), (127, 20, 20)] {
        let ti = tprev + 1;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121480 + tprev as u64, tprev, q0_bits, emax, 29, 3);
        let cs = ColSpec { tprev, ti, b_step: 1, w: 20, q0_bits, m_lim: 1, emax, tail: 31 };

        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(259);
        let q_reg = b.alloc_n(ti);
        let _refl = b.alloc();
        let sign_lane = b.alloc();
        let _mb = b.alloc();
        let base_live = b.live;

        let tof0 = b.tof;
        h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, &cs, sign_lane, None, TieMode::ExactFromParity);
        b.flush_dependency();
        let tof_used = b.tof - tof0;
        assert_eq!(b.live, base_live, "h_col_pl_mode leaked qubits!");

        for pass in 0..2 {
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring[0..a_len], s, &c.rj);
                    for k in 0..tprev {
                        if c.tm1.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; }
                    }
                    put_n(w, &q_reg, s, &c.tj);
                    put_pl(w, &p_reg, s, &c.d_in[pass], &c.l_abs_in[pass], c.l_neg_in[pass]);
                    if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim.phase, 0, "h_col_pl_mode (tprev={tprev}, pass={pass}) PHASE ERROR: {:016x}", sim.phase);
            for q in (base_live as usize)..(b.peak as usize) {
                assert_eq!(sim.q[q], 0, "h_col_pl_mode SCRATCH LEAK pass={pass} q{q}: {:016x}", sim.q[q]);
            }
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &ring[0..256 - ti], s);
                let mut gy = N::ZERO;
                for k in 0..ti {
                    if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gy |= N::from(1u64) << k; }
                }
                let gq = get_n(&mut sim.q, &q_reg, s);
                let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                let mut got_p = vec![0u64; 259];
                for i in 0..259 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }
                let exp_p = expected_p_bits(&c.d_col_out[pass], &c.l_abs_col_out[pass], c.l_neg_col_out[pass]);
                assert_eq!(gr, c.r_col_out, "h_col_pl_mode r_out mismatch (tprev={tprev}, shot={s}, m={})", c.m_total);
                assert_eq!(gy, c.y_col_out, "h_col_pl_mode y_out mismatch (tprev={tprev}, shot={s}, m={})", c.m_total);
                assert_eq!(gq, c.q_col_out, "h_col_pl_mode q_out mismatch (tprev={tprev}, shot={s}, m={})", c.m_total);
                assert_eq!(gsl, c.sl_col_out, "h_col_pl_mode sign_lane mismatch (tprev={tprev}, shot={s})");
                assert_eq!(got_p, exp_p, "h_col_pl_mode p_reg mismatch (tprev={tprev}, pass={pass}, shot={s}, m={})", c.m_total);
            }
        }
        eprintln!(
            "PASS l3_h_col_pl_mode (tprev={tprev}->{} q0={q0_bits} NO_POOL cap=682): 64/64 x2-payload EXACT, 0 phase, ALL scratch CLEAN, T={tof_used}",
            ti
        );
    }

    // --- PART B: `h_col_256` (B=1 at tprev=73->74 q0=23 [forced L3] AND tprev=127->128 q0=22 [auto L3], x2 random 256-bit dirty!) ---
    for &(tprev, q0_bits, emax, force_l3) in &[
        (73usize, 23usize, 22usize, true),
        (127, 22, 20, false),
    ] {
        set_lehmer_force_l3(force_l3);
        let ti = tprev + 1;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121490 + tprev as u64, tprev, q0_bits, emax, 32, 3);
        let cs = ColSpec { tprev, ti, b_step: 1, w: 20, q0_bits, m_lim: 1, emax, tail: 31 };

        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let dirty = b.alloc_n(256);
        let q_reg = b.alloc_n(ti);
        let _refl = b.alloc();
        let sign_lane = b.alloc();
        let _mb = b.alloc();
        let base_live = b.live;

        let tof0 = b.tof;
        h_col_256(&mut b, &ring, &q_reg, &cs, sign_lane, &dirty);
        b.flush_dependency();
        let tof_used = b.tof - tof0;
        assert_eq!(b.live, base_live, "h_col_256 leaked qubits!");

        let mut prev_out: Option<Vec<(N, N, N, u64)>> = None;
        for pass in 0..2 {
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring[0..a_len], s, &c.rj);
                    for k in 0..tprev {
                        if c.tm1.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; }
                    }
                    put_n(w, &q_reg, s, &c.tj);
                    put_n(w, &dirty, s, if pass == 0 { &c.dirty1 } else { &c.dirty2 });
                    if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim.phase, 0, "h_col_256 (tprev={tprev}, pass={pass}) PHASE ERROR: {:016x}", sim.phase);
            for q in (base_live as usize)..(b.peak as usize) {
                assert_eq!(sim.q[q], 0, "h_col_256 SCRATCH LEAK pass={pass} q{q}: {:016x}", sim.q[q]);
            }
            let mut cur_out = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                let exp_d = if pass == 0 { c.dirty1 } else { c.dirty2 };
                assert_eq!(get_n(&mut sim.q, &dirty, s), exp_d, "h_col_256 dirty corrupted pass={pass} shot {s}");
                let gr = get_n(&mut sim.q, &ring[0..256 - ti], s);
                let mut gy = N::ZERO;
                for k in 0..ti {
                    if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gy |= N::from(1u64) << k; }
                }
                let gq = get_n(&mut sim.q, &q_reg, s);
                let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                assert_eq!(gr, c.r_col_out, "h_col_256 r_out mismatch (tprev={tprev}, shot={s}, m={})", c.m_total);
                assert_eq!(gy, c.y_col_out, "h_col_256 y_out mismatch (tprev={tprev}, shot={s}, m={})", c.m_total);
                assert_eq!(gq, c.q_col_out, "h_col_256 q_out mismatch (tprev={tprev}, shot={s}, m={})", c.m_total);
                assert_eq!(gsl, c.sl_col_out, "h_col_256 sign_lane mismatch (tprev={tprev}, shot={s})");
                cur_out.push((gr, gy, gq, gsl));
            }
            if let Some(ref prev) = prev_out {
                assert_eq!(&cur_out, prev, "h_col_256 output depended on dirty content!");
            }
            prev_out = Some(cur_out);
        }
        eprintln!(
            "PASS l3_h_col_256 (tprev={tprev}->{} q0={q0_bits} force_l3={force_l3} NO_POOL cap=682): 64/64 x2-dirty(256Q) EXACT, 0 phase, ALL scratch CLEAN, T={tof_used}",
            ti
        );
    }

    set_lehmer_force_l3(false);
    set_lehmer_no_pool(false);
    set_lehmer_q_cap(LEHMER_Q_CAP);
}

/// Gate L3b-1: Hard-assert + dual-dirty-passenger + mutant test for multi-bit `erase_qchunk_streaming_lzt`
/// (`chunk_len in {2, 4, 5, 11}`, gated & ungated, adversarial `clz 0..30`, `g=0 & tj=0`, `NO_POOL`).
#[test]
fn l3b_erase_qchunk_hard_assert_test() {
    let mut rng = Rng::new(2026121501);
    let tprev = 127usize;
    let ti = tprev + 1;
    let q0_bits = 20usize;
    let adv_clz = [0usize, 1, 2, 5, 10, 18, 19, 20, 21, 25, 30];

    for &(gated, k_lo, chunk_len) in &[
        (false, 0usize, 2usize),
        (true, 0, 4),
        (true, 0, 11),
        (false, 5, 5),
        (true, 16, 4),
    ] {
        struct ChunkCase {
            y_sl: N,
            tj: N,
            q_in: u64,
            g: u64,
            exp_q: u64,
            dirty1: N,
            dirty2: N,
        }
        let mut cases = Vec::with_capacity(64);
        let chunk_mask = (1u64 << chunk_len) - 1;
        let lim_y = N::from(1u64) << ti;
        for s in 0..64 {
            let g = if gated {
                if s < 8 { 0 } else { (s & 1) as u64 }
            } else {
                1
            };
            let (tj, y_sl, q_in, exp_q) = if g == 0 && s < 4 {
                let y = rng.below(ti);
                let qv = rng.next() & chunk_mask;
                (N::ZERO, y, qv, qv)
            } else {
                let clz_v = if s < adv_clz.len() * 2 {
                    adv_clz[s % adv_clz.len()]
                } else {
                    (rng.next() as usize) % 24
                };
                let bl = tprev - clz_v;
                let tj = (N::from(1u64) << (bl - 1)) | rng.below(bl - 1);
                let tm1 = rng.below(bl) % tj;
                let mut y = tm1;
                let mut q_curr = 0u64;
                for bit in (0..(q0_bits - k_lo)).rev() {
                    let k = k_lo + bit;
                    if clz_v >= k.saturating_sub(1) {
                        let cand = y + (tj << k);
                        if cand < lim_y && ((rng.next() & 1) == 1 || s % 5 == 0) {
                            y = cand;
                            q_curr |= 1u64 << bit;
                        }
                    }
                }
                let q_init = if g == 1 { q_curr & chunk_mask } else { rng.next() & chunk_mask };
                let q_exp = if g == 1 { 0 } else { q_init };
                (tj, y, q_init, q_exp)
            };
            cases.push(ChunkCase {
                y_sl,
                tj,
                q_in,
                g,
                exp_q,
                dirty1: rng.below(256),
                dirty2: rng.below(256),
            });
        }

        let mut b = B::new();
        let y_reg = b.alloc_n(ti);
        let tj_reg = b.alloc_n(tprev);
        let q_chunk = b.alloc_n(chunk_len);
        let g_q = if gated { Some(b.alloc()) } else { None };
        let dirty_reg = b.alloc_n(256);
        let sum_ovf = b.alloc();
        let g_sub = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let base_live = b.live;

        let tof0 = b.tof;
        erase_qchunk_streaming_lzt(
            &mut b, &y_reg, sum_ovf, &tj_reg, k_lo, q0_bits, &q_chunk, g_q, g_sub, c0, h, &[], &dirty_reg,
        );
        b.flush_dependency();
        let tof_used = b.tof - tof0;

        // Exact +12 Q scratch regardless of chunk_len (0 hidden carries!)
        assert_eq!(b.live, base_live);
        assert_eq!(
            b.peak,
            base_live + 12,
            "erase_qchunk_streaming_lzt (gated={gated}, k_lo={k_lo}, c={chunk_len}) peak {} != base+12",
            b.peak
        );

        let mut prev_out: Option<Vec<u64>> = None;
        for pass in 0..2 {
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &y_reg, s, &c.y_sl);
                    put_n(w, &tj_reg, s, &c.tj);
                    put_n(w, &q_chunk, s, &N::from(c.q_in));
                    if let Some(gq) = g_q {
                        if c.g == 1 { w[gq.0 as usize] |= 1 << s; }
                    }
                    put_n(w, &dirty_reg, s, if pass == 0 { &c.dirty1 } else { &c.dirty2 });
                }
            });
            assert_eq!(sim.phase, 0);
            for q in (base_live as usize)..(b.peak as usize) {
                assert_eq!(sim.q[q], 0, "erase_qchunk scratch leak q{q}");
            }
            let mut cur_out = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &y_reg, s), c.y_sl);
                assert_eq!(get_n(&mut sim.q, &tj_reg, s), c.tj);
                let exp_d = if pass == 0 { c.dirty1 } else { c.dirty2 };
                assert_eq!(get_n(&mut sim.q, &dirty_reg, s), exp_d);
                let got_q = get_n(&mut sim.q, &q_chunk, s).as_limbs()[0];
                assert_eq!(
                    got_q, c.exp_q,
                    "erase_qchunk mismatch (gated={gated}, k_lo={k_lo}, c={chunk_len}, pass={pass}, shot={s})"
                );
                cur_out.push(got_q);
            }
            if let Some(ref prev) = prev_out {
                assert_eq!(&cur_out, prev);
            }
            prev_out = Some(cur_out);
        }
        eprintln!(
            "PASS l3b_erase_qchunk_streaming_lzt (gated={gated}, k_lo={k_lo}, c={chunk_len}, NO_POOL): 64/64 x2-dirty EXACT, peak=base+12 (0 hidden carries), T={tof_used}"
        );
    }

    // Mutant: flipping bit 2 of q_chunk input MUST leave non-zero residual in q_chunk[2]!
    {
        let mut bm = B::new();
        let y_m = bm.alloc_n(ti);
        let tj_m = bm.alloc_n(tprev);
        let qc_m = bm.alloc_n(4);
        let dirty_m = bm.alloc_n(256);
        let sum_m = bm.alloc();
        let gsub_m = bm.alloc();
        let c0_m = bm.alloc();
        let h_m = bm.alloc();
        erase_qchunk_streaming_lzt(&mut bm, &y_m, sum_m, &tj_m, 0, 20, &qc_m, None, gsub_m, c0_m, h_m, &[], &dirty_m);
        bm.flush_dependency();
        let tj_val = (N::from(1u64) << 118) + N::from(999u64);
        let y_val = N::from(123u64) + tj_val * N::from(13u64); // true low 4 bits = 13 (0b1101)
        let mut sim_m = run(&bm.ops, bm.peak as usize, &|w| {
            put_n(w, &y_m, 0, &y_val);
            put_n(w, &tj_m, 0, &tj_val);
            put_n(w, &qc_m, 0, &N::from(13u64 ^ 4u64)); // mutated bit 2!
        });
        let got = get_n(&mut sim_m.q, &qc_m, 0).as_limbs()[0];
        assert_eq!(got, 4, "L3b erase_qchunk mutant should leave exact residual 4, got {got}");
        eprintln!("PASS l3b_erase_qchunk MUTANT CAUGHT (corrupted q_chunk[2] -> residual=0b{got:04b} != 0)!");
    }
}

/// Gate L3b-2: Hard-assert + dual-dirty-passenger + round-trip + 2-mutant test covering BOTH
/// Zone 1 (FULL_Q0: `c == q0_bits`, 0 `erase_qchunk`) AND Zone 2 (CHUNKED: `c in {2, 4, 11}`, deferred bottom chunk)
/// under BOTH `NO_POOL` and `POOLED cap = 682`!
#[test]
fn l3b_hybrid_full_q0_and_chunked_advance_hard_assert_test() {
    // Verify L3c planner invariants across ALL PL t=71..127 and INV t=73..127 at BOTH cap=682 AND cap=679:
    for &cap in &[682usize, 679usize] {
        let mut pl_z1 = 0usize;
        let mut inv_z1 = 0usize;
        for t in 71..=127usize {
            let q0 = if t <= 114 { 23 } else if t <= 119 { 22 } else if t <= 123 { 21 } else { 20 };
            let live_pl = 521 + t;
            let (ws, c) = l3b_streaming_plan(live_pl, q0, cap);
            let ovh = if c == q0 { pl_z1 += 1; 3 } else { 4 };
            assert!(live_pl + ovh + c + ws <= cap, "PL plan overflow cap={cap} t={t}: live={live_pl} c={c} ws={ws}");
            assert!(ws >= 17 && c >= 1, "PL plan underflow cap={cap} t={t}: c={c} ws={ws}");
            assert!(q0.div_ceil(c) <= 2, "PL cap={cap} t={t} needs >2 chunks (q0={q0}, c={c})!");
        }
        for t in 73..=127usize {
            let q0 = if t <= 117 { 23 } else { 22 };
            let live_inv = 518 + t;
            let (ws, c) = l3b_streaming_plan(live_inv, q0, cap);
            let ovh = if c == q0 { inv_z1 += 1; 3 } else { 4 };
            assert!(live_inv + ovh + c + ws <= cap, "INV plan overflow cap={cap} t={t}: live={live_inv} c={c} ws={ws}");
            assert!(ws >= 17 && c >= 1, "INV plan underflow cap={cap} t={t}: c={c} ws={ws}");
            assert!(q0.div_ceil(c) <= 2, "INV cap={cap} t={t} needs >2 chunks (q0={q0}, c={c})!");
        }
        eprintln!("PASS l3c_planner (cap={cap}): PL Zone1={pl_z1}/57 INV Zone1={inv_z1}/55, ALL tail <=2 chunks, ALL ws>=17, ALL <={cap}Q!");
    }

    // --- PART A: `step0_streaming_bsearch_advance_chunked` (NO_POOL, 64/64 x2-dirty on ALL 259Q/256Q!) ---
    // Covers Zone 1 (ovf=q_reg[tprev] -> -1 Q, ZERO reverse BSearch, zoom at ws=17 & ws=16) AND Zone 2 (2 chunks, 682Q & 679Q)!
    set_lehmer_no_pool(true);
    set_lehmer_q_cap(682);
    for &(label, tprev, q0_bits, ws_w, chunk_c, base_extra, exp_peak) in &[
        ("ZONE1_FULLQ0_PL_t71", 71usize, 23usize, 30usize, 23usize, 3usize, 648u64),
        ("ZONE1_FULLQ0_PL_t104", 104, 23, 30, 23, 3, 681),
        ("L3C_Z1_ZOOM_PL_t120_682Q", 120, 21, 17, 21, 3, 682),
        ("L3C_Z1_ZOOM16_PL_t121_682Q", 121, 21, 16, 21, 3, 682),
        ("L3C_Z1_ZOOM_PL_t116_679Q", 116, 22, 17, 22, 3, 679),
        ("L3C_Z2_2CHUNK_PL_t127_682Q", 127, 20, 20, 10, 3, 682),
        ("L3C_Z2_2CHUNK_PL_t127_679Q", 127, 20, 17, 10, 3, 679),
        ("L3C_Z2_2CHUNK_INV_t127_679Q", 127, 22, 19, 11, 0, 679),
    ] {
        let ti = tprev + 1;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121510 + tprev as u64 + chunk_c as u64, tprev, q0_bits, 30, ws_w.max(24), 6);

        let mut b = B::new();
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(256 + base_extra); // 259 for PL, 256 for INV
        let q_reg = b.alloc_n(ti);
        let _refl = b.alloc();
        let _sl = b.alloc();
        let _mb = b.alloc();
        let base_live = b.live;
        let c0 = b.alloc();
        let h = b.alloc();
        let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
        let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();

        let tof0 = b.tof;
        b.reset_local_peak();
        let s0_ok = step0_streaming_bsearch_advance_chunked(
            &mut b, &r_sl, &y_base, &q_reg, q0_bits, ws_w, chunk_c, c0, h, &p_reg,
        );
        let pk = b.reset_local_peak();
        b.cx(q_reg[tprev], s0_ok);
        let s0_copy = b.alloc();
        b.cx(q_reg[tprev], s0_copy);
        b.free(s0_ok);
        b.free(h);
        b.free(c0);
        b.flush_dependency();
        let tof_used = b.tof - tof0;

        assert_eq!(b.live, base_live + 1);
        assert_eq!(pk, exp_peak, "{label}: peak {pk} != exact {exp_peak} Q!");
        assert_eq!(b.peak, exp_peak);

        let mut prev_out: Option<Vec<(N, N, u64)>> = None;
        for pass in 0..2 {
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &r_sl, s, &c.rj);
                    put_n(w, &y_base, s, &c.tm1);
                    put_n(w, &q_reg, s, &c.tj);
                    put_n(w, &p_reg[0..256], s, if pass == 0 { &c.dirty1 } else { &c.dirty2 });
                    for hi_i in 0..base_extra {
                        if ((c.q0_val >> (hi_i + pass * 3)) & 1) == 1 {
                            w[p_reg[256 + hi_i].0 as usize] |= 1 << s;
                        }
                    }
                }
            });
            assert_eq!(sim.phase, 0, "{label} pass={pass} PHASE ERROR");
            for q in (base_live as usize)..(b.peak as usize) {
                if q == s0_copy.0 as usize { continue; }
                assert_eq!(sim.q[q], 0, "{label} SCRATCH LEAK pass={pass} q{q}");
            }
            let mut cur_out = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &r_sl, s), c.rj);
                let exp_lo = if pass == 0 { c.dirty1 } else { c.dirty2 };
                assert_eq!(get_n(&mut sim.q, &p_reg[0..256], s), exp_lo);
                for hi_i in 0..base_extra {
                    let exp_hi = (c.q0_val >> (hi_i + pass * 3)) & 1;
                    assert_eq!((sim.q[p_reg[256 + hi_i].0 as usize] >> s) & 1, exp_hi);
                }
                let gy = get_n(&mut sim.q, &y_base, s);
                let gq = get_n(&mut sim.q, &q_reg, s);
                let gok = (sim.q[s0_copy.0 as usize] >> s) & 1;
                assert_eq!(gok, c.step0_ok, "{label} step0_ok mismatch shot {s}");
                assert_eq!(gy, c.y_after_s0, "{label} y_base mismatch shot {s}");
                assert_eq!(gq, c.q_after_s0, "{label} q_reg mismatch shot {s}");
                cur_out.push((gy, gq, gok));
            }
            if let Some(ref prev) = prev_out {
                assert_eq!(&cur_out, prev);
            }
            prev_out = Some(cur_out);
        }
        eprintln!(
            "PASS l3c_advance ({label}, t={tprev}->{} q0={q0_bits} ws={ws_w} c={chunk_c} NO_POOL): 64/64 x2-dirty EXACT, 0 phase, ALL scratch CLEAN, peak=={pk} Q, T={tof_used}",
            ti
        );
    }

    // --- PART B: Full S1.0 PL (`step0_streaming_bsearch_pl_chunked`) Zone 1A/1B/2 at cap=682 & cap=679 + RT inverse ---
    set_lehmer_no_pool(false);
    for &(label, cap, tprev, q0_bits) in &[
        ("POOLED_682_Z1A_t71", 682usize, 71usize, 23usize),
        ("POOLED_682_Z1A_t108", 682, 108, 23),
        ("POOLED_682_Z1B_t109", 682, 109, 23),
        ("POOLED_682_Z1B_t120", 682, 120, 21),
        ("POOLED_682_Z2_t127", 682, 127, 20),
        ("POOLED_679_Z1A_t105", 679, 105, 23),
        ("POOLED_679_Z1B_t116", 679, 116, 22),
        ("POOLED_679_Z2_t127", 679, 127, 20),
    ] {
        set_lehmer_q_cap(cap);
        let ti = tprev + 1;
        let a_len = 256 - tprev;
        let (ws_w, chunk_c) = l3b_streaming_plan(521 + tprev, q0_bits, cap);
        let cases = sample_col_cases(2026121540 + tprev as u64 + cap as u64, tprev, q0_bits, 30, ws_w.max(24), 4);
        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(259);
        let q_reg = b.alloc_n(ti);
        let _refl = b.alloc();
        let sign_lane = b.alloc();
        let _mb = b.alloc();
        let base_live = b.live;
        let c0 = b.alloc();
        let h = b.alloc();
        let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
        let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
        let mut dirty_l = Vec::with_capacity(2 * a_len);
        dirty_l.extend_from_slice(&r_sl);
        dirty_l.extend_from_slice(&p_reg[0..a_len]);

        let tof0 = b.tof;
        b.begin();
        let s0_ok = step0_streaming_bsearch_pl_chunked(
            &mut b, &r_sl, &y_base, &q_reg, &p_reg, tprev, ti, q0_bits, ws_w, chunk_c,
            sign_lane, TieMode::ExactFromParity, c0, h, &dirty_l,
        );
        b.cx(q_reg[tprev], s0_ok);
        b.free(s0_ok);
        let rec = b.end();
        b.play(&rec, false);
        b.flush_dependency();
        let tof_used = b.tof - tof0;
        assert!(b.peak <= cap as u64, "{label}: peak {} > {cap}!", b.peak);

        for pass in 0..2 {
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &r_sl, s, &c.rj);
                    put_n(w, &y_base, s, &c.tm1);
                    put_n(w, &q_reg, s, &c.tj);
                    put_pl(w, &p_reg, s, &c.d_in[pass], &c.l_abs_in[pass], c.l_neg_in[pass]);
                    if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim.phase, 0);
            for q in (base_live as usize)..(b.peak as usize) {
                assert_eq!(sim.q[q], 0, "{label} scratch leak q{q}");
            }
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &y_base, s), c.y_after_s0);
                assert_eq!(get_n(&mut sim.q, &q_reg, s), c.q_after_s0);
                let mut got_p = vec![0u64; 259];
                for i in 0..259 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }
                assert_eq!(got_p, expected_p_bits(&c.d_s0_out[pass], &c.l_abs_s0_out[pass], c.l_neg_s0_out[pass]));
            }
        }
        // Round-trip inverse check
        b.play(&rec, true);
        b.free(h);
        b.free(c0);
        b.flush_dependency();
        assert_eq!(b.live, base_live);
        let mut sim_rt = run(&b.ops, b.peak as usize, &|w| {
            for (s, c) in cases.iter().enumerate() {
                put_n(w, &r_sl, s, &c.rj);
                put_n(w, &y_base, s, &c.tm1);
                put_n(w, &q_reg, s, &c.tj);
                put_pl(w, &p_reg, s, &c.d_in[0], &c.l_abs_in[0], c.l_neg_in[0]);
                if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
            }
        });
        assert_eq!(sim_rt.phase, 0);
        for (s, c) in cases.iter().enumerate() {
            assert_eq!(get_n(&mut sim_rt.q, &y_base, s), c.tm1);
            assert_eq!(get_n(&mut sim_rt.q, &q_reg, s), c.tj);
        }
        eprintln!(
            "PASS l3c_pl_s10 ({label}, t={tprev}->{} q0={q0_bits} ws={ws_w} c={chunk_c} POOLED cap={cap}): 64/64 x2-payload + RT OK, peak={} Q (<={cap}), T={tof_used}",
            ti, b.peak
        );
    }

    // --- PART C: Mutants in Zone 1 (q0=4, c=4), Zone 2 (q0=4, c=2), and Zone 1A PL (q0=4, c=4) ---
    set_lehmer_no_pool(true);
    set_lehmer_q_cap(682);
    for &(label, chunk_c) in &[("ZONE1_FULLQ0_MUT", 4usize), ("ZONE2_CHUNK2_MUT", 2usize)] {
        let tprev = 127usize;
        let ti = 128usize;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121590, tprev, 20, 30, 28, 6);
        let mut bm = B::new();
        let ring_m = bm.alloc_n(256);
        let p_m = bm.alloc_n(259);
        let q_m = bm.alloc_n(ti);
        let c0_m = bm.alloc();
        let h_m = bm.alloc();
        let r_sl_m: Vec<QubitId> = ring_m[0..a_len].to_vec();
        let y_base_m: Vec<QubitId> = (0..tprev).map(|k| ring_m[255 - k]).collect();
        let s0_m = step0_streaming_bsearch_advance_chunked(
            &mut bm, &r_sl_m, &y_base_m, &q_m, 4, 20, chunk_c, c0_m, h_m, &p_m,
        );
        bm.flush_dependency();
        let mut sim_m = run(&bm.ops, bm.peak as usize, &|w| {
            for (s, c) in cases.iter().enumerate() {
                put_n(w, &r_sl_m, s, &c.rj);
                put_n(w, &y_base_m, s, &c.tm1);
                put_n(w, &q_m, s, &c.tj);
                put_n(w, &p_m[0..256], s, &c.dirty1);
            }
        });
        let mut caught = 0usize;
        for (s, c) in cases.iter().enumerate() {
            let gok = (sim_m.q[s0_m.0 as usize] >> s) & 1;
            let gq = get_n(&mut sim_m.q, &q_m, s);
            if gok != c.step0_ok || gq != c.q_after_s0 {
                caught += 1;
            }
        }
        assert!(caught >= 6, "{label} should catch >= 6 hi-q shots, caught {caught}");
        eprintln!("PASS {label} CAUGHT (q0=4, c={chunk_c} -> {caught}/64 wrong step0_ok/q_out)!");
    }

    // Mutant #3: Zone 1A direct pre-swap PL (t=108, q0=4, c=4) MUST catch >= 6 hi-q shots!
    {
        let tprev = 108usize;
        let ti = 109usize;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121599, tprev, 23, 30, 28, 6);
        let mut bm = B::new();
        let ring_m = bm.alloc_n(256);
        let p_m = bm.alloc_n(259);
        let q_m = bm.alloc_n(ti);
        let _refl = bm.alloc();
        let sl_m = bm.alloc();
        let _mb = bm.alloc();
        let c0_m = bm.alloc();
        let h_m = bm.alloc();
        let r_sl_m: Vec<QubitId> = ring_m[0..a_len].to_vec();
        let y_base_m: Vec<QubitId> = (0..tprev).map(|k| ring_m[255 - k]).collect();
        let mut dl_m = Vec::with_capacity(2 * a_len);
        dl_m.extend_from_slice(&r_sl_m);
        dl_m.extend_from_slice(&p_m[0..a_len]);
        let _s0_m = step0_streaming_bsearch_pl_chunked(
            &mut bm, &r_sl_m, &y_base_m, &q_m, &p_m, tprev, ti, 4, 20, 4, sl_m, TieMode::ExactFromParity, c0_m, h_m, &dl_m,
        );
        bm.flush_dependency();
        let mut sim_m = run(&bm.ops, bm.peak as usize, &|w| {
            for (s, c) in cases.iter().enumerate() {
                put_n(w, &r_sl_m, s, &c.rj);
                put_n(w, &y_base_m, s, &c.tm1);
                put_n(w, &q_m, s, &c.tj);
                put_pl(w, &p_m, s, &c.d_in[0], &c.l_abs_in[0], c.l_neg_in[0]);
                if c.sl_in == 1 { w[sl_m.0 as usize] |= 1 << s; }
            }
        });
        let mut caught = 0usize;
        for (s, c) in cases.iter().enumerate() {
            let gq = get_n(&mut sim_m.q, &q_m, s);
            if gq != c.q_after_s0 { caught += 1; }
        }
        assert!(caught >= 6, "ZONE1A_PL_MUT should catch >= 6 hi-q shots, caught {caught}");
        eprintln!("PASS ZONE1A_PL_MUT CAUGHT (t=108 q0=4 c=4 -> {caught}/64 wrong q_out)!");
    }

    set_lehmer_no_pool(false);
    set_lehmer_q_cap(LEHMER_Q_CAP);
}

// ============================================================================
// Lever L3c ph_without_cls Root-Cause Fix & Mandatory RR-ANDU Blocking Gate
// (Lever L3c RR-ANDU gate).
//
// Attribution: Built on solver `dvvord` (`1f9783a7`, `26a81281`), upstream (public rows `551fadcb` / `6fbe52e1`)
// `exact-v5` (`dea835b`) & `sub720-structural.patch`, Lever L1/L2/L2b,
// Lever L4/L4b, release gate, and independent audit.
// Removes inherited `dvvord 26a81281` (`lehmer_pl.rs:764-803`) unwritten `q0[..k]`
// / 0-T fail-loud dirty-guard, 3-pass/2-pass zoom, adds 0-T fail-loud `CX(q0, r_sl)` guard before `b.free_n`,
// and upgrades precision with 3-pass/2-pass zoom + `ws_cap = 72`.
// ============================================================================

const L3C_21_WITNESSES: [(&str, &str, &str, &str, &str); 21] = [
    ("s82787565164156:b57:l47", "f5440c1b2374cac26217b345d60d2776d7113fd28a0ae04da88268bee4e56d42", "bdc5f818610294bd5e2735e83c3e18f7ef81d3b9a0ce1aa17c852b176c3c0692", "fdcde9b1c50078296eaa3ae2d747396c716d5c81adc03883b537b68534443616", "59653410edb1bd88c009c0e237c5abe18468296ef9b3b0e7c112ee70b0870cc6"),
    ("s82787565164157:b17:l60", "b7606ed5539f307efefc061b51654d5159ccc1aa5e4135c15e5651181a560d23", "8d48f75bab6159d3b597dcd0d999ca23079aeda9439ad11f7421165fccca983c", "5c1407dd43d7f9831429b182b4ed63c94d11a7407dd1ffdc6e1014ad64a9e012", "8abc1ae12a18387378fac79017433d76d2d154c3c6427b48ab9a8b6186748aaa"),
    ("s82787565164159:b72:l54", "827e85b898559546afe8007cbc7f64b5cf73179fb42cbb71a647c1ff1c540160", "fab9387e5880c02013f382034d25d1908374541dd2db861a76825575666c5b36", "b73d3c3109e2afca7ed4eaab951066cc198b91c98c79bfae15c6b772aef89c64", "dea3e2c0b18d34aaf19ff31abbae73b11d89a311deed68bd560f52efba9560b9"),
    ("s82787565164162:b28:l30", "faed16e66c0cf3480027b48773254287c4008121f004b98f7f8e5d7a42f31a6c", "8a34dd7c78397d823af6f1e4035f830e2f5f73124df1201ddbbb06d007d4a04e", "a013d05eef237f4c39e755b2716e5516a34aec63c07ef92be497ab57c3e1150b", "974f0df7e3391406ede5481568ae3fbaf25af47b92839deff7c32222ad4a54ce"),
    ("s82787565164176:b109:l23", "fdaa036f099867de22fc6f16209f78adc8aa26f5a6d30405e0f5e837e42416b2", "14a3218f9fc146e7ed2042e7cfe95dc71bd1f0ecea1c3fad1cfcd6186818cdeb", "3fd235c201080fd812b3a8a36b721db191f131750b6fdefc907815a2588b3fe5", "42c084c8fa2081e4b8fe4cfaee1a99a8adecce1c819e0b9f4b0e9e978351f03b"),
    ("s82787565164187:b90:l31", "68f4f03f8cd836bec972f917d496f209de8cb0982ee935824d01dbe60e4ac54", "70518bf4f0cd5c3616dbda8c03d922b62e1a03e66807a95d6f2852c5357f4ebb", "ddf09673ff4d50034b140858cc7ae519a26f3edefbfcc67691379c0dd5bc1c3c", "deeee54facd2cce2f8dcbeeee7fd35ae874a0e90f2caf0fb1cfce2936062092"),
    ("s82787565164190:b58:l2", "4a9a5d748e4701e8855fc986017b364b3484ef905c2eae7d98a66dbfb8911a25", "16816bd001f73c4664b1f06e63ccefdd78b30b93b3a769567ef25be3e5d7eb03", "63b37edd78b44e23c136f4d1a72f2606cc652cf6a0eb1ba0538997c7aad7cd09", "5d8a0e22f9882b55df54185b2410593e2230a8a1867068475aa3eb230426371a"),
    ("s82787565164193:b136:l9", "a7a8b4ba0f217ec137c0b8a47c071e361bc88c7509fc94949242cee28dc1b93b", "a2ecd921e16a5b7b406523580f7bbb99e83475b9fef019e88fd11ba65848f621", "fa4350a9da36cffb19074ef953cf8d39a4e9081947383964ad747e11abbb2a50", "8a9b6c718d924da0ecdf5b4db18f86a4a397b865a99846b0a317a00271338b46"),
    ("s82787565164196:b98:l22", "854741ad9f943c7539c0eb2b6f759707db52b7c90bf651a86e22d1a6a6073e4d", "1bbfd858a78b048b307d4d4c2a4f2481190ed538fa3067fec71a411dc2d34abf", "d49c2d49d289ef78ef075caec29c2df45105c8a2d8b18364ecd19dc4f8bd6530", "5b31c9bfa4d3518ba52300b8223e7d3cee157a0b496bb99c206d425df688ade9"),
    ("s82787565164210:b10:l6", "da5cdcd8c116d35ea2ab212a365cb75661e87a65ac559355adcf1b7a03d0c89d", "2a28e940a9703b8c70e92705187677419043e9aa9e1367b96ba7c263f4dd2809", "e331ace5842bd8b91d95ed38803f2aa4240acbf39819ff13b3567daa6af7c107", "b30e42fb381b25360a1e19e698a2e103c88fc4015952ca7ffc0c621e8b3fd71c"),
    ("s82787565164210:b130:l19", "9cdc47d29a501fba5b9f0edd3f3f18b19dadf6a33e0216c134ed1fee1e9961af", "34b3570a8f6c894f60e15aea87f7aecc4df3a7846c5895dca8951195a55a2531", "aa96434625fd62cbd941ab7b3a70fedd0724f5c880b9672fc5d6728db393bc04", "6c4fc36020fb94162a072274cd2444ffcbe63352580ecc086fee314c1360fb17"),
    ("s82787565164216:b118:l17", "1279ad28c3d098327896075c76bdf6c287f5fbb9a05af942f377e7026c4aa662", "9670aa25e371f97239ab5aea09316f14fc7b419f88f554ef9893c97731337a47", "b371b6b8caef439d35d8e9f99341939feda959d92e1de9da6f56fca2cb42ac6e", "d69d8a27a058f7eb28b233881d88308b90301bd4ff37d1bf0def5c7a2b0a1904"),
    ("s82787565164229:b118:l34", "f009ca03f9000f873b4c84effb6d3cb574e99b5bb50623fa546ab9a015519f00", "2b2cb242db42917364fac989939ad63e037850eabc044239f970b3f72b67f675", "41e939f1fc1f65e591fb69bb5e2cd4b7c0d29d3f2451bacf6e1af2a5db0be391", "635643ec7f44a2b11b4f3bcb1c489ef44db72bc9d009ca1971cfd72f63eb9d8b"),
    ("s82787565164236:b133:l52", "8769d7a7c8f11ab692c866664a86bf6c05ded3158ce2d38e1bcbfb67d9e1de6c", "c0109ecf45a2712f82e5f39d89fcadcf6d8371ea59de3f22918c230b8cada55d", "81342db7b4e94b94d15c31f597a098ded9ed5e903788f6341a78cce1e7a3d381", "57b90be1fdfa1a33df5f08c9f1ba98087b42da6c4eeff85443045b0b093287b8"),
    ("s82787565164241:b42:l40", "a00c375437534579b643daf643dd0b354e093d13e839a5061eeae4dff3e8a614", "1aa1ac9ea1031836eae457ca6bfc019b35234048783bbf7cdac4206a252d9348", "9066b184d2fafb159012f1300e4c71beab4411b2defb46e8076fb363fcfa00d1", "2c5c75da7569274c079a4e0cf6924c52293d8316ce897d0c8074a351af666db0"),
    ("s82787565164254:b14:l10", "e80bfa94daa0823cf30363ae716beab98314d996953be93df1b3eee033577559", "2da27d23625413c543a69f4cbd2dd34f045b5ea65059ca98eb0b82c7965ad002", "29a7662fec76bd2187dba2e54d73fb9c1d0bae84be31c2223960bd844506f7c0", "8b0b935019710910b8544d9df6b3bb40ed0a50c9a324c6c63170eaa2b8519c88"),
    ("s82787565164278:b55:l8", "522c1b4b5418576881433493425f1068c235d31560435a94f515dce752acfb78", "76f6353b3e775e301f3c8344cae4955125238005c275a88ce62cd93a37243ab3", "e1aa860fed3c90af508550c88ffd9416b4edd4418509c667243fc65da87efa8", "c4ffc7e1b77ec3f9b5a66c862f2ca569023207a192c89cda3b874261b26b5f8a"),
    ("s82787565164286:b92:l24", "a3d47e7d089ccdebb7ee79cbb5b72382ed79195f93875fb79d6136629368dc07", "7b4c9d3524e2954d9e8de1186241dfa57947e0e09302f5dd4f9dff4ad817e54d", "9c0e31a674d6cf2157bde1b24c39557909bdbc85ff9b7f1de42581d5032d8543", "4c7ffabd5a9b181e4ee2b989482b54a3c2d2e0fc2bd4c12a53632d61d50dd09c"),
    ("s82787565164288:b48:l15", "9e8bfcb776280bf98fb494868e1b9dda346213bd4528a7123a51054543b64b75", "9b695796d43619504c9ad23c16eac1245c7f10210c08cf1baebec48c2443ec5a", "96b756afc3c28f15c92568f5ad4586643e312b24d0166ad4ead03bd1712150f8", "e0ce24a10dc40f7861971df5e5625bc017725c3181b57f89a4fddac53fa444b"),
    ("s82787565164293:b98:l12", "3f5feac44ed835c5549ce901343c3885d792f4f7abf8970b803475fa144c7b82", "98de3a90dcfa12b9cd93dd4a4979dbd0c37672c076b0443661aedab8598ea318", "809a1b437ec0e30cbf176de53bdf380bad7c22407332b3ecaa67553f1b148da9", "922bf9badc09b76fefe72dbb01449fb696ea97d6ad4977845fc1949aba19d84"),
    ("s82787565164293:b128:l3", "c5720080f879accfc0aab83a41d3467d1a1054c53f18eccc2d6d389d71219c6c", "2fd3c43e2693bf3e87d6513512ee5fe0163c15e843bf69298953c59ba5cebad3", "ce17f66a4f762a9b74264c65ab92c3f14193357a626847a4b6c6e1019d6a5180", "811cf04f56059f24fdde896320f27509fea71f97edc0c4dfce0a15f4bb260eba"),
];

struct ExactAnduSim {
    q: Vec<u64>,
    b: Vec<u64>,
    phase_all1: u64,
    phase_all0: u64,
    andu_viols: [u32; 64],
    total_viols: u64,
    pending_hmr: Option<(u64, u64)>,
    cond_stack: Vec<u64>,
    base_cond: u64,
}

impl ExactAnduSim {
    fn new(nq: usize, nb: usize) -> Self {
        Self {
            q: vec![0u64; nq],
            b: vec![0u64; nb],
            phase_all1: 0,
            phase_all0: 0,
            andu_viols: [0u32; 64],
            total_viols: 0,
            pending_hmr: None,
            cond_stack: Vec::new(),
            base_cond: u64::MAX,
        }
    }
    fn apply_ops(&mut self, ops: &[crate::circuit::Op], rng_mask: u64) {
        use crate::circuit::{OperationType, NO_BIT};
        for op in ops {
            let cond = if op.c_condition != NO_BIT {
                self.base_cond & self.b[op.c_condition.0 as usize]
            } else {
                self.base_cond
            };
            match op.kind {
                OperationType::CCX => {
                    let v = cond & self.q[op.q_control1.0 as usize] & self.q[op.q_control2.0 as usize];
                    self.q[op.q_target.0 as usize] ^= v;
                }
                OperationType::CX => {
                    let v = cond & self.q[op.q_control1.0 as usize];
                    self.q[op.q_target.0 as usize] ^= v;
                }
                OperationType::Swap => {
                    let mut q_c1 = self.q[op.q_control1.0 as usize];
                    let mut q_t = self.q[op.q_target.0 as usize];
                    q_c1 ^= q_t;
                    q_t ^= cond & q_c1;
                    q_c1 ^= q_t;
                    self.q[op.q_control1.0 as usize] = q_c1;
                    self.q[op.q_target.0 as usize] = q_t;
                }
                OperationType::X => {
                    self.q[op.q_target.0 as usize] ^= cond;
                }
                OperationType::CCZ => {
                    let v = cond
                        & self.q[op.q_target.0 as usize]
                        & self.q[op.q_control1.0 as usize]
                        & self.q[op.q_control2.0 as usize];
                    self.phase_all1 ^= v;
                    self.phase_all0 ^= v;
                }
                OperationType::CZ => {
                    let v = cond & self.q[op.q_target.0 as usize] & self.q[op.q_control1.0 as usize];
                    if let Some((m_bit, qt_hmr)) = self.pending_hmr.take() {
                        if op.c_condition.0 == m_bit {
                            let cz_raw = self.base_cond
                                & self.q[op.q_target.0 as usize]
                                & self.q[op.q_control1.0 as usize];
                            let mut viol = qt_hmr ^ cz_raw;
                            while viol != 0 {
                                let lane = viol.trailing_zeros() as usize;
                                self.andu_viols[lane] += 1;
                                self.total_viols += 1;
                                viol &= viol - 1;
                            }
                        }
                    }
                    self.phase_all1 ^= v;
                    if op.c_condition == NO_BIT {
                        self.phase_all0 ^= v;
                    }
                }
                OperationType::Z => {
                    let v = cond & self.q[op.q_target.0 as usize];
                    self.phase_all1 ^= v;
                    if op.c_condition == NO_BIT {
                        self.phase_all0 ^= v;
                    }
                }
                OperationType::Neg => {
                    self.phase_all1 ^= cond;
                    if op.c_condition == NO_BIT {
                        self.phase_all0 ^= cond;
                    }
                }
                OperationType::Hmr => {
                    let qt = self.q[op.q_target.0 as usize] & cond;
                    self.pending_hmr = Some((op.c_target.0, qt));
                    self.b[op.c_target.0 as usize] &= !cond;
                    self.b[op.c_target.0 as usize] ^= rng_mask & cond;
                    self.phase_all1 ^= qt & rng_mask;
                    self.q[op.q_target.0 as usize] &= !cond;
                }
                OperationType::R => {
                    let qt = self.q[op.q_target.0 as usize] & cond;
                    self.phase_all1 ^= qt & rng_mask;
                    self.q[op.q_target.0 as usize] &= !cond;
                }
                OperationType::BitInvert => {
                    self.b[op.c_target.0 as usize] ^= cond;
                }
                OperationType::BitStore0 => {
                    self.b[op.c_target.0 as usize] &= !cond;
                }
                OperationType::BitStore1 => {
                    self.b[op.c_target.0 as usize] |= cond;
                }
                OperationType::PushCondition => {
                    self.cond_stack.push(self.base_cond);
                    self.base_cond &= self.b[op.c_condition.0 as usize];
                }
                OperationType::PopCondition => {
                    if let Some(v) = self.cond_stack.pop() {
                        self.base_cond = v;
                    }
                }
                OperationType::AppendToRegister | OperationType::Register | OperationType::DebugPrint => {}
            }
        }
    }
}

/// Mandatory `RR-ANDU` single-column forced-miss gate (RR-ANDU forced-miss gate):
/// Injects a 1-bit approximation error at `k*` in Zone 1B (`tprev=116, k*=2`), 3-pass Zone 1B
/// (`tprev=119, k*=0`), and Zone 2 (`tprev=125, k*=3`). Hard-asserts:
///   - `0` silent `ph_only` shots (`cls_ok && !anc_dirty && has_viol`)
///   - `100%` of `step0_ok == 1` injected shots fail `cls_ok` visibly (`r_out != r_exp`)
///   - `0` AndU violations inside the column (`total_viols == 0`, `phase_all1 == 0`)!
#[test]
fn l3c_rr_andu_forced_miss_single_col_test() {
    use super::lehmer_l4::pl_sched_q682;
    use super::lehmer_pl::L3C_TEST_FORCE_MISS;

    set_lehmer_q_cap(682);
    set_lehmer_no_pool(false);
    let pl_s = pl_sched_q682();

    for &(tprev, miss_k, zone_name) in &[
        (116usize, 2usize, "ZONE1B_t116_k2"),
        (119usize, 0usize, "ZONE1B_3PASS_t119_k0"),
        (125usize, 3usize, "ZONE2_t125_k3"),
    ] {
        let cs = pl_s.iter().find(|c| c.tprev == tprev).unwrap();
        let ti = cs.ti;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121511 + tprev as u64, tprev, cs.q0_bits, 30, 28, 32);

        let mut b_fwd = B::new();
        b_fwd.allow_rec_free = true;
        let ring_f = b_fwd.alloc_n(256);
        let p_f = b_fwd.alloc_n(259);
        let _rf = b_fwd.alloc();
        let sl_f = b_fwd.alloc();
        let _mf = b_fwd.alloc();
        let q_f = b_fwd.alloc_n(ti);
        L3C_TEST_FORCE_MISS.with(|c| c.set(None));
        h_col_pl_mode(&mut b_fwd, &ring_f, &q_f, &p_f, cs, sl_f, None, TieMode::Zero);
        b_fwd.flush_dependency();
        assert!(b_fwd.peak <= 682, "RR-ANDU {zone_name} fwd peak {} > 682", b_fwd.peak);

        let mut b_rev = B::new();
        b_rev.allow_rec_free = true;
        let ring_r = b_rev.alloc_n(256);
        let p_r = b_rev.alloc_n(259);
        let _rr = b_rev.alloc();
        let sl_r = b_rev.alloc();
        let _mr = b_rev.alloc();
        let q_r = b_rev.alloc_n(ti);
        L3C_TEST_FORCE_MISS.with(|c| c.set(Some((tprev, miss_k))));
        b_rev.begin();
        h_col_pl_mode(&mut b_rev, &ring_r, &q_r, &p_r, cs, sl_r, None, TieMode::Zero);
        let rec = b_rev.end();
        b_rev.play(&rec, true);
        b_rev.flush_dependency();
        L3C_TEST_FORCE_MISS.with(|c| c.set(None));
        assert!(b_rev.peak <= 682, "RR-ANDU {zone_name} rev peak {} > 682", b_rev.peak);

        let nq = (b_fwd.peak.max(b_rev.peak) as usize).max(682);
        let nb = (b_fwd.bits_end().max(b_rev.bits_end()) as usize).max(64);
        let mut sim = ExactAnduSim::new(nq, nb);
        for (s, c) in cases.iter().enumerate() {
            put_n(&mut sim.q, &ring_f[0..a_len], s, &c.rj);
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring_f[255 - k]).collect();
            put_n(&mut sim.q, &y_base, s, &c.tm1);
            put_n(&mut sim.q, &q_f[0..tprev], s, &c.tj);
            put_pl(&mut sim.q, &p_f, s, &c.d_in[0], &c.l_abs_in[0], c.l_neg_in[0]);
            if c.sl_in == 1 { sim.q[sl_f.0 as usize] |= 1 << s; }
        }
        sim.apply_ops(&b_fwd.ops, u64::MAX);
        assert_eq!(sim.total_viols, 0, "clean fwd {zone_name} must have 0 viols");

        sim.phase_all1 = 0;
        sim.phase_all0 = 0;
        sim.andu_viols = [0; 64];
        sim.total_viols = 0;
        sim.pending_hmr = None;
        sim.apply_ops(&b_rev.ops, u64::MAX);

        let mut silent_ph_only = 0usize;
        let mut visible_cls_fail = 0usize;
        let mut ok1_lanes = 0usize;
        for (s, c) in cases.iter().enumerate() {
            if c.step0_ok == 0 { continue; }
            ok1_lanes += 1;
            let r_out = get_n(&mut sim.q, &ring_r[0..a_len], s);
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring_r[255 - k]).collect();
            let y_out = get_n(&mut sim.q, &y_base, s);
            let q_out = get_n(&mut sim.q, &q_r[0..tprev], s);
            let cls_ok = r_out == c.rj && y_out == c.tm1 && q_out == c.tj;
            let anc_dirty = (518 + ti..nq).any(|qi| ((sim.q[qi] >> s) & 1) == 1);
            let has_viol = sim.andu_viols[s] > 0 || ((sim.phase_all1 >> s) & 1) == 1;
            if !cls_ok { visible_cls_fail += 1; }
            if cls_ok && !anc_dirty && has_viol { silent_ph_only += 1; }
        }
        eprintln!(
            "RR-ANDU FORCED_MISS [{zone_name}]: ok1={ok1_lanes} silent_ph_only={silent_ph_only} visible_cls_fail={visible_cls_fail} total_andu_viols={}",
            sim.total_viols
        );
        assert_eq!(silent_ph_only, 0, "{zone_name} MUST have 0 silent_ph_only!");
        assert_eq!(visible_cls_fail, ok1_lanes, "{zone_name} MUST fail cls_ok visibly on 100% of ok1 forced-miss shots!");
        assert_eq!(sim.total_viols, 0, "{zone_name} MUST have 0 AndU violations inside column!");
    }
    set_lehmer_q_cap(LEHMER_Q_CAP);
}

/// Mandatory `RR-ANDU` blocking gate for L3c (RR-ANDU blocking gate):
///   1. Odd (`1`-viol) & Even (`2`-viol, `phase_all1 == 0`) per-Hmr monitor cascade self-mutants.
///   2. Standalone reversed replay (`play(&rec, true)`) + 4-content valid payload invariance across
///      `Z1B_t116`, `Z1B_3PASS_t119`, `Z2_t125` (`4 x 64 = 256` shots each, `0` AndU viols, `<= 682 Q`).
///   3. 4-content arbitrary 256-bit dirty-passenger invariance on `h_col_256` (`INV t=120`, `256/256` exact).
///   4. 2-consecutive-column (`116 -> 115` & `120 -> 119`) free-list chaining test: clean chain (`0` viols)
///      AND forced-miss at `col(t_hi)` chained into `col(t_lo)` proving `0` silent `ph_only` across free-list!
#[test]
fn l3c_rr_andu_freelist_and_4dirty_gate_test() {
    use super::lehmer_l4::{inv_sched_q682, pl_sched_q682};
    use super::lehmer_pl::L3C_TEST_FORCE_MISS;
    use crate::circuit::{BitId, Op, OperationType};

    set_lehmer_q_cap(682);
    set_lehmer_no_pool(false);
    L3C_TEST_FORCE_MISS.with(|c| c.set(None));
    let pl_s = pl_sched_q682();
    let inv_s = inv_sched_q682();
    let pp_rr = p();

    // 1. Odd (1-viol) & Even (2-viol, phase_all1 == 0) per-Hmr monitor self-mutants
    {
        let ops_odd = vec![
            Op { kind: OperationType::X, q_target: QubitId(2), ..Op::empty() },
            Op { kind: OperationType::Hmr, q_target: QubitId(2), c_target: BitId(1), ..Op::empty() },
            Op { kind: OperationType::CZ, q_target: QubitId(0), q_control1: QubitId(1), c_condition: BitId(1), ..Op::empty() },
        ];
        let mut sim_odd = ExactAnduSim::new(4, 8);
        sim_odd.apply_ops(&ops_odd, u64::MAX);
        assert_eq!(sim_odd.andu_viols[0], 1, "ODD_1VIOL_MUT must report 1 violation");
        assert_eq!(sim_odd.phase_all1 & 1, 1, "ODD_1VIOL_MUT phase_all1 == 1");

        let mut ops_even = ops_odd.clone();
        ops_even.extend_from_slice(&ops_odd);
        let mut sim_even = ExactAnduSim::new(4, 8);
        sim_even.apply_ops(&ops_even, u64::MAX);
        assert_eq!(sim_even.phase_all1 & 1, 0, "EVEN_2VIOL_MUT cancels phase_all1 == 0!");
        assert_eq!(sim_even.andu_viols[0], 2, "EVEN_2VIOL_MUT must STILL catch 2 violations!");
        eprintln!("RR-ANDU PASS: ODD_1VIOL_MUT (viols=1, ph1=1) & EVEN_2VIOL_MUT (viols=2, ph1=0) CAUGHT!");
    }

    // 2. Standalone reversed replay + 4-content valid payload invariance (t=116, 119, 125)
    for &(tprev, tag) in &[(116usize, "Z1B_t116"), (119usize, "Z1B_3PASS_t119"), (125usize, "Z2_t125")] {
        let cs = pl_s.iter().find(|c| c.tprev == tprev).unwrap();
        let ti = cs.ti;
        let a_len = 256 - tprev;

        let mut b_fwd = B::new();
        b_fwd.allow_rec_free = true;
        let ring_f = b_fwd.alloc_n(256);
        let p_f = b_fwd.alloc_n(259);
        let _rf = b_fwd.alloc();
        let sl_f = b_fwd.alloc();
        let _mf = b_fwd.alloc();
        let q_f = b_fwd.alloc_n(ti);
        b_fwd.begin();
        h_col_pl_mode(&mut b_fwd, &ring_f, &q_f, &p_f, cs, sl_f, None, TieMode::Zero);
        let rec = b_fwd.end();
        b_fwd.play(&rec, false);
        b_fwd.flush_dependency();
        assert!(b_fwd.peak <= 682, "RR-ANDU {tag} fwd peak {} > 682", b_fwd.peak);

        let mut b_rev = B::new();
        b_rev.allow_rec_free = true;
        let ring_r = b_rev.alloc_n(256);
        let p_r = b_rev.alloc_n(259);
        let _rr = b_rev.alloc();
        let sl_r = b_rev.alloc();
        let _mr = b_rev.alloc();
        let q_r = b_rev.alloc_n(ti);
        b_rev.begin();
        h_col_pl_mode(&mut b_rev, &ring_r, &q_r, &p_r, cs, sl_r, None, TieMode::Zero);
        let rec_r = b_rev.end();
        b_rev.play(&rec_r, true);
        b_rev.flush_dependency();
        assert!(b_rev.peak <= 682, "RR-ANDU {tag} rev peak {} > 682", b_rev.peak);

        let mut cases4: Vec<(N, N, N, u64, [(N, N, bool); 4])> = Vec::with_capacity(64);
        {
            let mut rng4 = Rng::new(2026121541 + tprev as u64);
            let lim_prev = N::from(1u64) << tprev;
            let lim_next = N::from(1u64) << (tprev + 1);
            let q0_cap = N::from(1u64) << cs.q0_bits;
            while cases4.len() < 64 {
                let mut xr = rng4.below(256);
                if xr.is_zero() || xr >= pp_rr { continue; }
                if xr > (pp_rr >> 1) { xr = pp_rr - xr; }
                let (r, t) = euclid_walk(xr, pp_rr);
                let nn = r.len() - 1;
                let mut j = 1usize;
                while j + 1 < nn && t[j + 1] < lim_prev { j += 1; }
                if j + 2 >= nn { continue; }
                if (r[j - 1] / r[j]) >= q0_cap { continue; }
                if r[j].trailing_zeros() > 20 || t[j].trailing_zeros() > 20 || t[j + 1].trailing_zeros() > 20 || r[j + 1].trailing_zeros() > 20 { continue; }
                if t[j + 1] < lim_next && t[j + 2] < lim_next && (r[j + 2].trailing_zeros() > 20 || t[j + 2].trailing_zeros() > 20) { continue; }
                let mut pls = [(N::ZERO, N::ZERO, false); 4];
                for pl in &mut pls {
                    let mut dy = rng4.below(256);
                    if dy >= pp_rr { dy -= pp_rr; }
                    *pl = payload_to(dy, &r, &t, j);
                }
                cases4.push((r[j], t[j - 1], t[j], ((j - 1) & 1) as u64, pls));
            }
        }

        let nq = (b_fwd.peak.max(b_rev.peak) as usize).max(682);
        let nb = (b_fwd.bits_end().max(b_rev.bits_end()) as usize).max(64);
        let mut ref_r_mid = Vec::new();
        for content_idx in 0..4usize {
            let mut sim = ExactAnduSim::new(nq, nb);
            for (s, (rj, tm1, tj, sl_in, pls)) in cases4.iter().enumerate() {
                let (d_val, l_val, l_neg) = pls[content_idx];
                put_n(&mut sim.q, &ring_f[0..a_len], s, rj);
                let y_base: Vec<QubitId> = (0..tprev).map(|k| ring_f[255 - k]).collect();
                put_n(&mut sim.q, &y_base, s, tm1);
                put_n(&mut sim.q, &q_f[0..tprev], s, tj);
                put_pl(&mut sim.q, &p_f, s, &d_val, &l_val, l_neg);
                if *sl_in == 1 { sim.q[sl_f.0 as usize] |= 1 << s; }
            }
            sim.apply_ops(&b_fwd.ops, u64::MAX);
            assert_eq!(sim.total_viols, 0, "RR-ANDU {tag} c={content_idx} fwd viols={}", sim.total_viols);
            let cur_r_mid: Vec<N> = (0..64).map(|s| get_n(&mut sim.q, &ring_f, s)).collect();
            if content_idx == 0 {
                ref_r_mid = cur_r_mid;
            } else {
                assert_eq!(cur_r_mid, ref_r_mid, "RR-ANDU {tag} c={content_idx} ring output differs across dirty content!");
            }
            sim.apply_ops(&b_rev.ops, u64::MAX);
            assert_eq!(sim.total_viols, 0, "RR-ANDU {tag} c={content_idx} rev viols={}", sim.total_viols);
            assert_eq!(sim.phase_all1, 0, "RR-ANDU {tag} c={content_idx} phase_all1={:#x}", sim.phase_all1);
            let anc_dirty = (518 + ti..nq).filter(|&qi| sim.q[qi] != 0).count();
            assert_eq!(anc_dirty, 0, "RR-ANDU {tag} c={content_idx} anc_dirty={anc_dirty}");
            for (s, (rj, tm1, tj, _, pls)) in cases4.iter().enumerate() {
                assert_eq!(get_n(&mut sim.q, &ring_r[0..a_len], s), *rj);
                let y_base: Vec<QubitId> = (0..tprev).map(|k| ring_r[255 - k]).collect();
                assert_eq!(get_n(&mut sim.q, &y_base, s), *tm1);
                assert_eq!(get_n(&mut sim.q, &q_r[0..tprev], s), *tj);
                let (d_exp, l_exp, l_neg_exp) = pls[content_idx];
                let mut exp_p = vec![0u64; 259];
                let p_ids: Vec<QubitId> = (0..259).map(|i| QubitId(i as u64)).collect();
                put_pl(&mut exp_p, &p_ids, 0, &d_exp, &l_exp, l_neg_exp);
                for bit in 0..259 {
                    assert_eq!((sim.q[p_r[bit].0 as usize] >> s) & 1, exp_p[bit] & 1);
                }
            }
        }
        eprintln!("RR-ANDU PASS [{tag}]: 4-content payload invariance x 64 = 256/256 EXACT, 0 AndU viols, peak={}", b_fwd.peak.max(b_rev.peak));
    }

    // 3. 4-content arbitrary 256-bit dirty-passenger invariance on h_col_256 (INV t=120, 3-pass zoom cl=19!)
    {
        let tprev = 120usize;
        let cs = inv_s.iter().find(|c| c.tprev == tprev).unwrap();
        let ti = cs.ti;
        let a_len = 256 - tprev;
        let cases = sample_col_cases(2026121545, tprev, cs.q0_bits, 30, 28, 32);

        let mut b_fwd = B::new();
        b_fwd.allow_rec_free = true;
        let ring_f = b_fwd.alloc_n(256);
        let dirty_f = b_fwd.alloc_n(256);
        let _rf = b_fwd.alloc();
        let sl_f = b_fwd.alloc();
        let _mf = b_fwd.alloc();
        let q_f = b_fwd.alloc_n(ti);
        b_fwd.begin();
        h_col_256(&mut b_fwd, &ring_f, &q_f, cs, sl_f, &dirty_f);
        let rec = b_fwd.end();
        b_fwd.play(&rec, false);
        b_fwd.flush_dependency();
        assert!(b_fwd.peak <= 682, "RR-ANDU INV_t120 fwd peak {} > 682", b_fwd.peak);

        let mut b_rev = B::new();
        b_rev.allow_rec_free = true;
        let ring_r = b_rev.alloc_n(256);
        let dirty_r = b_rev.alloc_n(256);
        let _rr = b_rev.alloc();
        let sl_r = b_rev.alloc();
        let _mr = b_rev.alloc();
        let q_r = b_rev.alloc_n(ti);
        b_rev.begin();
        h_col_256(&mut b_rev, &ring_r, &q_r, cs, sl_r, &dirty_r);
        let rec_r = b_rev.end();
        b_rev.play(&rec_r, true);
        b_rev.flush_dependency();
        assert!(b_rev.peak <= 682, "RR-ANDU INV_t120 rev peak {} > 682", b_rev.peak);

        let nq = (b_fwd.peak.max(b_rev.peak) as usize).max(682);
        let nb = (b_fwd.bits_end().max(b_rev.bits_end()) as usize).max(64);
        let mut rng_d = Rng::new(2026121546);
        let mut ref_r_mid = Vec::new();
        for content_idx in 0..4usize {
            let mut d_vals = Vec::with_capacity(64);
            let mut sim = ExactAnduSim::new(nq, nb);
            for (s, c) in cases.iter().enumerate() {
                let dv = rng_d.below(256);
                d_vals.push(dv);
                put_n(&mut sim.q, &ring_f[0..a_len], s, &c.rj);
                let y_base: Vec<QubitId> = (0..tprev).map(|k| ring_f[255 - k]).collect();
                put_n(&mut sim.q, &y_base, s, &c.tm1);
                put_n(&mut sim.q, &q_f[0..tprev], s, &c.tj);
                put_n(&mut sim.q, &dirty_f, s, &dv);
                if c.sl_in == 1 { sim.q[sl_f.0 as usize] |= 1 << s; }
            }
            sim.apply_ops(&b_fwd.ops, u64::MAX);
            assert_eq!(sim.total_viols, 0);
            let cur_r_mid: Vec<N> = (0..64).map(|s| get_n(&mut sim.q, &ring_f, s)).collect();
            if content_idx == 0 { ref_r_mid = cur_r_mid; } else { assert_eq!(cur_r_mid, ref_r_mid); }
            for (s, dv) in d_vals.iter().enumerate() { assert_eq!(get_n(&mut sim.q, &dirty_f, s), *dv); }
            sim.apply_ops(&b_rev.ops, u64::MAX);
            assert_eq!(sim.total_viols, 0);
            assert_eq!(sim.phase_all1, 0);
            for (s, dv) in d_vals.iter().enumerate() { assert_eq!(get_n(&mut sim.q, &dirty_r, s), *dv); }
        }
        eprintln!("RR-ANDU PASS [INV_t120_3PASS_256b_DIRTY]: 4-content 256-bit dirty x 64 = 256/256 EXACT, 0 AndU viols, peak={}", b_fwd.peak.max(b_rev.peak));
    }

    // 4. 2-consecutive-column free-list chaining (116 -> 115 & 120 -> 119)
    for &(t_lo, t_hi, miss_k, tag) in &[(115usize, 116usize, 2usize, "CHAIN_116_TO_115"), (119usize, 120usize, 0usize, "CHAIN_120_TO_119")] {
        let cs_lo = pl_s.iter().find(|c| c.tprev == t_lo).unwrap();
        let cs_hi = pl_s.iter().find(|c| c.tprev == t_hi).unwrap();
        let a_lo = 256 - t_lo;
        let cases = sample_col_cases(2026121550 + t_lo as u64, t_lo, cs_lo.q0_bits, 30, 28, 32);

        for &(force_miss, label) in &[(None, "CLEAN_CHAIN"), (Some((t_hi, miss_k)), "FORCED_MISS_CHAIN")] {
            let mut b = B::new();
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let p_reg = b.alloc_n(259);
            let _rf = b.alloc();
            let sl = b.alloc();
            let _mb = b.alloc();
            let mut q_reg = b.alloc_n(cs_lo.ti);
            L3C_TEST_FORCE_MISS.with(|c| c.set(None));
            h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs_lo, sl, None, TieMode::Zero);
            q_reg.extend(b.alloc_n(1));
            h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs_hi, sl, None, TieMode::Zero);

            L3C_TEST_FORCE_MISS.with(|c| c.set(force_miss));
            b.begin();
            h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs_hi, sl, None, TieMode::Zero);
            let rec_hi = b.end();
            b.play(&rec_hi, true);
            L3C_TEST_FORCE_MISS.with(|c| c.set(None));
            let freed_q = q_reg.pop().unwrap();
            b.free(freed_q);
            b.begin();
            h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs_lo, sl, None, TieMode::Zero);
            let rec_lo = b.end();
            b.play(&rec_lo, true);
            b.flush_dependency();
            assert!(b.peak <= 682, "RR-ANDU {tag} {label} peak {} > 682", b.peak);

            let nq = (b.peak as usize).max(682);
            let nb = (b.bits_end() as usize).max(64);
            let mut sim = ExactAnduSim::new(nq, nb);
            for (s, c) in cases.iter().enumerate() {
                put_n(&mut sim.q, &ring[0..a_lo], s, &c.rj);
                let y_base: Vec<QubitId> = (0..t_lo).map(|k| ring[255 - k]).collect();
                put_n(&mut sim.q, &y_base, s, &c.tm1);
                put_n(&mut sim.q, &q_reg[0..t_lo], s, &c.tj);
                put_pl(&mut sim.q, &p_reg, s, &c.d_in[0], &c.l_abs_in[0], c.l_neg_in[0]);
                if c.sl_in == 1 { sim.q[sl.0 as usize] |= 1 << s; }
            }
            sim.apply_ops(&b.ops, u64::MAX);

            let mut silent_ph_only = 0usize;
            let mut cls_fail = 0usize;
            for (s, c) in cases.iter().enumerate() {
                let r_out = get_n(&mut sim.q, &ring[0..a_lo], s);
                let y_base: Vec<QubitId> = (0..t_lo).map(|k| ring[255 - k]).collect();
                let y_out = get_n(&mut sim.q, &y_base, s);
                let q_out = get_n(&mut sim.q, &q_reg[0..t_lo], s);
                let cls_ok = r_out == c.rj && y_out == c.tm1 && q_out == c.tj;
                let anc_dirty = (518 + cs_lo.ti..nq).any(|qi| ((sim.q[qi] >> s) & 1) == 1);
                let has_viol = sim.andu_viols[s] > 0 || ((sim.phase_all1 >> s) & 1) == 1;
                if !cls_ok { cls_fail += 1; }
                if cls_ok && !anc_dirty && has_viol { silent_ph_only += 1; }
            }
            eprintln!(
                "RR-ANDU [{tag}] {label:18}: peak={} silent_ph_only={silent_ph_only}/64 cls_fail={cls_fail}/64 total_viols={}",
                b.peak, sim.total_viols
            );
            assert_eq!(silent_ph_only, 0, "RR-ANDU {tag} {label} MUST have 0 silent_ph_only!");
            if force_miss.is_none() {
                assert_eq!(cls_fail, 0, "RR-ANDU {tag} CLEAN_CHAIN must have 0 cls_fail");
                assert_eq!(sim.total_viols, 0, "RR-ANDU {tag} CLEAN_CHAIN must have 0 AndU viols");
            } else {
                assert_eq!(cls_fail, 64, "RR-ANDU {tag} FORCED_MISS_CHAIN must fail cls_ok visibly on 64/64!");
            }
        }
    }
    set_lehmer_q_cap(LEHMER_Q_CAP);
}

/// Mandatory `RR-ANDU` full 4-traversal 682Q EC point add gate on ALL 21 L3c witnesses + 43 random +
/// full-circuit forced-miss (`tprev=116, k*=2`):
///   - Clean run: HARD-ASSERTS `0/21` bad witnesses, `0/64` silent `ph_only`, `0/64` `cls_fail`,
///     `0` total per-Hmr `AndU` violations, `op_nq == width == peak == 682`!
///   - Forced-miss run: HARD-ASSERTS `0/64` silent `ph_only` and `>= 32/64` visible `cls_fail`!
#[test]
fn l3c_rr_andu_full_ec_21witness_and_forced_miss_test() {
    use super::lehmer_l4::{inv_sched_q682, pl_sched_q682};
    use super::lehmer_pl::{point_add_lehmer_pair, L3C_TEST_FORCE_MISS};
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    type U = ruint::aliases::U256;

    let hx = |h: &str| U::from_str_radix(h, 16).unwrap();
    let curve = WeierstrassEllipticCurve {
        modulus: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
        a: U::ZERO, b: U::from(7u64),
        gx: hx("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
        gy: hx("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
        order: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
    };
    let u_to_n = |u: U| -> N {
        let l = u.as_limbs();
        N::from_limbs([l[0], l[1], l[2], l[3], 0, 0])
    };
    let to_u = |v: &N| -> U { U::from_limbs(v.as_limbs()[0..4].try_into().unwrap()) };

    let mut batch: Vec<(String, U, U, U, U, U, U)> = Vec::with_capacity(64);
    for &(name, xs, ys, oxs, oys) in &L3C_21_WITNESSES {
        let (x, y, ox, oy) = (hx(xs), hx(ys), hx(oxs), hx(oys));
        let (ex, ey) = curve.add(x, y, ox, oy);
        batch.push((name.to_string(), x, y, ox, oy, ex, ey));
    }
    let mut rng = Rng::new(2026121521);
    while batch.len() < 64 {
        let k1 = to_u(&(rng.below(250) + N::from(1u64)));
        let k2 = to_u(&(rng.below(250) + N::from(1u64)));
        let (x, y) = curve.mul(curve.gx, curve.gy, k1);
        let (ox, oy) = curve.mul(curve.gx, curve.gy, k2);
        let (ex, ey) = curve.add(x, y, ox, oy);
        batch.push((format!("rand_{}", batch.len()), x, y, ox, oy, ex, ey));
    }

    let run_full_ec = |force_miss: Option<(usize, usize)>, tag: &str| -> (usize, usize, usize, u64) {
        set_lehmer_q_cap(682);
        set_lehmer_no_pool(false);
        L3C_TEST_FORCE_MISS.with(|c| c.set(force_miss));

        let tmp = std::env::temp_dir().join(format!("l3c_rc1b_{tag}_{}.ops.bin", std::process::id()));
        let _ = std::fs::remove_file(&tmp);
        std::env::set_var("LOWQ_EXACT_STREAM_PATH", &tmp);

        let pl_s = pl_sched_q682();
        let inv_s = inv_sched_q682();
        let mut b = B::new();
        let (xr, yr) = point_add_lehmer_pair(&mut b, &pl_s, &inv_s);
        b.flush_dependency();
        let n_ops = b.finish_stream().expect("stream active");
        std::env::remove_var("LOWQ_EXACT_STREAM_PATH");

        let nq = b.width() as usize;
        let peak = b.peak;
        let tof = b.tof;
        assert!(peak <= 682 && nq <= 682, "{tag}: peak={peak} width={nq} > 682!");

        let nb = (b.bits_end() as usize).max(4096);
        let mut sim = ExactAnduSim::new(nq, nb);
        for (s, (_, x, y, ox, oy, _, _)) in batch.iter().enumerate() {
            put_n(&mut sim.q, &xr, s, &u_to_n(*x));
            put_n(&mut sim.q, &yr, s, &u_to_n(*y));
            for i in 0..256 {
                if ox.bit(i) { sim.b[2001 + i] |= 1 << s; }
                if oy.bit(i) { sim.b[3001 + i] |= 1 << s; }
            }
        }
        let mut rdr = crate::ops_io::OpsReader::open(&tmp).expect("open stream");
        let mut chunk = Vec::with_capacity(1 << 18);
        while rdr.read_chunk(&mut chunk, 1 << 18, true).expect("read chunk") > 0 {
            sim.apply_ops(&chunk, u64::MAX);
        }
        let _ = std::fs::remove_file(&tmp);

        let mut wit21_bad = 0usize;
        let mut silent_ph_only = 0usize;
        let mut cls_fail = 0usize;
        for (s, (name, _, _, _, _, ex, ey)) in batch.iter().enumerate() {
            let gx = get_n(&mut sim.q, &xr, s);
            let gy = get_n(&mut sim.q, &yr, s);
            let cls_ok = to_u(&gx) == *ex && to_u(&gy) == *ey;
            let anc_dirty = (512..nq).any(|qi| ((sim.q[qi] >> s) & 1) == 1);
            let has_viol = sim.andu_viols[s] > 0 || ((sim.phase_all1 >> s) & 1) == 1;
            if !cls_ok { cls_fail += 1; }
            if s < 21 && (has_viol || !cls_ok || anc_dirty) {
                wit21_bad += 1;
                eprintln!(
                    "  [{tag}] lane={s:2} {name:26} cls_ok={cls_ok} anc_dirty={anc_dirty} ph1={} andu_viols={}",
                    (sim.phase_all1 >> s) & 1, sim.andu_viols[s]
                );
            }
            if cls_ok && !anc_dirty && has_viol { silent_ph_only += 1; }
        }
        eprintln!(
            "FULL_EC [{tag}]: Q={nq} peak={peak} T={tof} ops={n_ops} | wit21_bad={wit21_bad}/21 silent_ph_only={silent_ph_only}/64 cls_fail={cls_fail}/64 total_andu_viols={}",
            sim.total_viols
        );
        L3C_TEST_FORCE_MISS.with(|c| c.set(None));
        set_lehmer_q_cap(LEHMER_Q_CAP);
        (wit21_bad, silent_ph_only, cls_fail, sim.total_viols)
    };

    let (wf, sf, cf, vf) = run_full_ec(None, "RC1B_682_21WIT_CLEAN");
    assert_eq!(wf, 0, "RC1b-682 MUST have 0/21 bad witnesses!");
    assert_eq!(sf, 0, "RC1b-682 MUST have 0/64 silent_ph_only!");
    assert_eq!(cf, 0, "RC1b-682 MUST have 0/64 cls_fail!");
    assert_eq!(vf, 0, "RC1b-682 MUST have 0 total per-Hmr AndU violations!");

    let (_wm, sm, cm, _vm) = run_full_ec(Some((116, 2)), "RC1B_682_FORCED_MISS_t116_k2");
    assert_eq!(sm, 0, "RC1b-682 FORCED-MISS MUST have 0 silent_ph_only!");
    assert!(cm >= 32, "RC1b-682 FORCED-MISS MUST fail cls_ok visibly (got {cm}/64)!");
}
