//! Verification & benchmark harness for `Q = 625` (`max_q <= 624`) `Sym-(128, 128)` walk prototype
//! (`OPT_OUTER_CTRL_LOAN`, `k = 0..=126` leasing, 3-helper `t_final`, 3-helper `k = 127`).

use super::post_pass;
use super::walkpair_k5::{
    self, emit_compute_t_hat_k127_3h_pub, emit_t_final_sym128_3h, emit_t_final_sym128_3h_ex,
    emit_uncompute_t_hat_k127_3h_pub, emit_w1_k127_3h, emit_w1_level_0,
    emit_w1_level_4h, emit_w1_level_exact, emit_w1_level_fast, emit_w1_sym128_walk,
    emit_w1_sym128_walk_625, emit_w2_k127_3h, emit_w2_k127_3h_ex, emit_w2_level_0,
    emit_w2_level_4h, emit_w2_level_exact, emit_w2_level_fast, emit_w2_sym128_full_core,
    emit_w2_sym128_full_core_625, sym128_body_params, sym128_body_params_625,
    sym128_k126_params_625, sym128_k127_params, sym128_k127_params_625, Emit, WalkConfig,
    WalkParams, H3_LANES_625, H4_LANES_626, OPT_OUTER_CTRL_LOAN, SIG_LANE_625, SIG_LANE_626,
    SYM128_K126_BITS_625, SYM128_TFINAL_T0_BIT, V_LANES_E19_625, V_LANES_E19_626,
};
use super::{row_to_op, Row, NONE};
use crate::circuit::OperationType;
use quantum_ecc::eval_stream::secp256k1;
use quantum_ecc::sim::{SimExecState, Simulator};
use alloy_primitives::U256;
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use std::sync::atomic::Ordering;

fn xof_seeded(tag: &[u8]) -> impl XofReader {
    let mut h = Shake256::default();
    h.update(tag);
    h.finalize_xof()
}

fn sim_rows<R: XofReader>(sim: &mut Simulator<'_, R>, st: &mut SimExecState, rows: &[Row]) {
    let mut buf = Vec::with_capacity(65_536);
    for chunk in rows.chunks(65_536) {
        buf.clear();
        for &r in chunk {
            buf.push(row_to_op(r));
        }
        sim.apply_chunk(st, buf.iter());
    }
}

fn row_stats(rows: &[Row]) -> (usize, usize, usize, u16) {
    let mut ccx = 0usize;
    let mut hmr = 0usize;
    let mut mq = 0u16;
    for &r in rows {
        if r[0] == 13 {
            ccx += 1;
        } else if r[0] == 12 {
            hmr += 1;
        }
        if let Some(q) = super::cuts::row_max_qubit(r) {
            if q > mq {
                mq = q;
            }
        }
    }
    (rows.len(), ccx, hmr, mq)
}

fn run_post_width(rows: &[Row], width: usize) -> (usize, usize, usize, u16) {
    post_pass::set_pp_ops_clean(true);
    let mut chunks: Vec<Vec<Row>> = Vec::new();
    let mut cur = Vec::with_capacity(12_000_000);
    let mut depth = 0i32;
    for &r in rows {
        if r[0] == 15 {
            depth += 1;
        } else if r[0] == 16 {
            depth -= 1;
        }
        cur.push(r);
        if cur.len() >= 10_000_000 && depth == 0 {
            chunks.push(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() {
        chunks.push(cur);
    }
    // Process up to 4 chunks in parallel (exact chunk-by-chunk equivalence, 4x faster):
    let mut processed: Vec<Vec<Row>> = Vec::with_capacity(chunks.len());
    let mut idx = 0usize;
    while idx < chunks.len() {
        let end = (idx + 4).min(chunks.len());
        let batch: Vec<Vec<Row>> = chunks[idx..end].iter().cloned().collect();
        let res: Vec<Vec<Row>> = std::thread::scope(|sc| {
            let handles: Vec<_> = batch
                .into_iter()
                .map(|c| sc.spawn(move || post_pass::run_chunk_width(c, post_pass::RECIPE, width)))
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        processed.extend(res);
        idx = end;
    }
    let mut out_rows = Vec::new();
    let mut tail_sink = post_pass::TailSchnSwpSink::new_default(|sl: &[Row]| {
        out_rows.extend_from_slice(sl);
    });
    for c in processed {
        tail_sink.push_slice(&c);
    }
    let _ = tail_sink.finish();
    post_pass::set_pp_ops_clean(false);

    // Also run OpFoldSink directly on post-passed rows for exact almond-lab comparison:
    let mut fold_ops = 0usize;
    let mut fold_t = 0usize;
    let mut fold = super::row_a_post::almond_post::OpFoldSink::new(|op: &crate::circuit::Op| {
        fold_ops += 1;
        if op.kind == OperationType::CCX || op.kind == OperationType::CCZ {
            fold_t += 1;
        }
    });
    fold.push_rows(&out_rows);
    let _ = fold.finish();
    let (_, _, hmr, mq) = row_stats(&out_rows);
    (fold_ops, fold_t, hmr, mq)
}

fn gen_64_inputs(seed: &[u8]) -> ([U256; 64], [U256; 64]) {
    let p = secp256k1().modulus;
    let mut xof = xof_seeded(seed);
    let mut us = [U256::ZERO; 64];
    let mut ws = [U256::ZERO; 64];
    for s in 0..64 {
        loop {
            let mut b = [0u8; 32];
            xof.read(&mut b);
            let v = U256::from_le_bytes(b);
            if v > U256::ZERO && v < p {
                us[s] = v;
                break;
            }
        }
        loop {
            let mut b = [0u8; 32];
            xof.read(&mut b);
            let v = U256::from_le_bytes(b);
            if v < p {
                ws[s] = v;
                break;
            }
        }
    }
    (us, ws)
}

fn pack_u256(vals: &[U256; 64], lanes: &[u16], dst: &mut [u64]) {
    for (j, &q) in lanes.iter().enumerate() {
        let mut m = 0u64;
        for s in 0..64 {
            if vals[s].bit(j) {
                m |= 1u64 << s;
            }
        }
        dst[q as usize] = m;
    }
}

fn unpack_u256(lanes: &[u16], src: &[u64]) -> [U256; 64] {
    let mut out = [U256::ZERO; 64];
    for (j, &q) in lanes.iter().enumerate() {
        let m = src[q as usize];
        for s in 0..64 {
            if ((m >> s) & 1) != 0 {
                out[s].set_bit(j, true);
            }
        }
    }
    out
}

/// Classical `Sym-(128, 128)` walk up to `r_lim` (e.g., `r_lim = 128` for full 128 levels, `r_lim = 129` for `k = 0..=126`).
fn half_gcd_to_rlim(u: U256, p: U256, r_lim: usize) -> (U256, U256, U256, bool) {
    let mut r_prev = p;
    let mut r_cur = u;
    let mut v_prev = U256::ZERO;
    let mut v_cur = U256::from(1u64);
    let mut sig = false;
    while r_cur.bit_len() > r_lim {
        let q = r_prev / r_cur;
        let rem = r_prev % r_cur;
        let v_next = v_prev + q * v_cur;
        r_prev = r_cur;
        r_cur = rem;
        v_prev = v_cur;
        v_cur = v_next;
        sig = !sig;
    }
    // `r_prev * v_cur + r_cur * v_prev == p`
    (r_cur, v_cur, v_prev, sig)
}

/// Exhaustive `65,520 / 65,520` `N = 16` (`P = 65521`) test proving `OPT_OUTER_CTRL_LOAN` is
/// 100.000% exact across EVERY valid input, including forced tight `f = 1, 2, 3` `case123` calls!
#[test]
#[ignore]
fn test_outer_ctrl_loan_n16_exhaustive() {
    let p = WalkParams::n16();
    let cfg = WalkConfig::exact();

    // 1. Direct unit test of `case123_replace_ex_cap_ex` on `f = 1, 2, 3` with `OPT_OUTER_CTRL_LOAN = true`
    //    for BOTH active (`outer = 1`) and inactive (`outer = 0`, dirty `outer = 0` + dirty `vlast`)!
    OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    for &f_clean in &[1usize, 2, 3] {
        for &sign_cleanup in &[false, true] {
            for &add_mode in &[0u8, 1, 2] {
                // 0: None (P - B*X), 1: Some(NONE) (P + B*X), 2: Some(q_add) dynamic
                let mut e = Emit::buffered(49);
                let outer = 40u16;
                let q_add = 41u16;
                let x_reg: Vec<u16> = (0..10).collect(); // 10-bit X
                let a_reg: Vec<u16> = (10..17).collect(); // 7-bit A
                let b_reg: Vec<u16> = (17..24).collect(); // 7-bit B
                let need_fc = f_clean + usize::from(add_mode == 2);
                let fc: Vec<u16> = (24..24 + need_fc as u16).collect();
                let dirty: Vec<u16> = (30..40).collect();
                let add_b = match add_mode {
                    0 => None,
                    1 => Some(NONE),
                    _ => Some(q_add),
                };
                walkpair_k5::case123_replace_ex_cap_ex(
                    &mut e,
                    &p,
                    &[outer],
                    &x_reg,
                    &a_reg,
                    &b_reg,
                    &fc,
                    &dirty,
                    sign_cleanup,
                    add_b,
                    usize::MAX,
                    false,
                );
                let rows = e.into_rows();

                // Test 64 random coprime pairs (32 active outer=1, 32 inactive outer=0) + dirty passenger invariance!
                let mut xof = xof_seeded(b"outer-loan-n16-unit");
                let mut sim = Simulator::new(49, 1024, &mut xof);
                let mut exp_x = [0u64; 64];
                let mut init_a = [0u64; 64];
                let mut init_b = [0u64; 64];
                let mut init_d = [0u64; 64];
                let mut outer_m = 0u64;
                let mut qadd_m = 0u64;
                let mut rng = 0x1234_5678_9abc_def1u64;
                let mut next_u64 = || {
                    rng ^= rng << 13;
                    rng ^= rng >> 7;
                    rng ^= rng << 17;
                    rng
                };
                for s in 0..64usize {
                    let act = s < 32;
                    if act {
                        outer_m |= 1u64 << s;
                    }
                    let qadd_v = (next_u64() & 1) != 0;
                    if qadd_v {
                        qadd_m |= 1u64 << s;
                    }
                    let a_val = loop {
                        let a = (next_u64() % 126) + 1;
                        let b = (next_u64() % 126) + 1;
                        if (a & 1) == 1 || (b & 1) == 1 {
                            init_a[s] = a;
                            init_b[s] = b;
                            break a;
                        }
                    };
                    let b_val = init_b[s];
                    // Pick valid x_0 such that A*y +/- B*x_0 == P (mod 2^10) with clean sign!
                    // Specifically pick random y in [-256, 255] if sign_cleanup else [0, 511]
                    let is_add = add_mode == 1 || (add_mode == 2 && qadd_v);
                    let p_u: i64 = 65521;
                    // Find (x0, y) with A*y + (is_add ? -B : +B)*x0 == P (mod 2^20)?
                    // Wait: case123 maps x -> y such that A*y = (P + (is_add ? +B*x : -B*x)) mod 2^10 (exact div by 2^a or 2^b)
                    // So pick x0 directly, compute num = P +/- B*x0 (as i64), require exact divisibility by gcd(2^7, A) or B!
                    let ca = a_val.trailing_zeros();
                    let cb = b_val.trailing_zeros();
                    let (x0, y_want) = loop {
                        let cand_x = next_u64() % 512;
                        if cb == 0 {
                            let num = if is_add { p_u + (b_val as i64) * (cand_x as i64) } else { p_u - (b_val as i64) * (cand_x as i64) };
                            if (num & ((1i64 << ca) - 1)) == 0 {
                                let a_odd = (a_val >> ca) as i64;
                                // Compute a_odd^{-1} mod 2^10
                                let mut inv = 1i64;
                                for _ in 0..10 {
                                    inv = inv.wrapping_mul(2i64.wrapping_sub(a_odd.wrapping_mul(inv))) & 1023;
                                }
                                let y = ((num >> ca).wrapping_mul(inv)) & 1023;
                                break (cand_x, y as u64);
                            }
                        } else {
                            // B even, A odd: y = (P +/- B*x0) * A^{-1} mod 2^(10+cb)
                            let num = if is_add { p_u + (b_val as i64) * (cand_x as i64) } else { p_u - (b_val as i64) * (cand_x as i64) };
                            let modw = 1i64 << (10 + cb);
                            let mut inv = 1i64;
                            for _ in 0..18 {
                                inv = inv.wrapping_mul(2i64.wrapping_sub((a_val as i64).wrapping_mul(inv))) & (modw - 1);
                            }
                            let y_full = (num.rem_euclid(modw)).wrapping_mul(inv) & (modw - 1);
                            let hi = y_full >> 10;
                            let sign_bit = (y_full >> 9) & 1;
                            let hi_ok = if sign_cleanup {
                                if sign_bit == 0 { hi == 0 } else { hi == (1i64 << cb) - 1 }
                            } else {
                                hi == 0
                            };
                            if hi_ok {
                                break (cand_x, (y_full & 1023) as u64);
                            }
                        }
                    };
                    exp_x[s] = if act { y_want } else { x0 };
                    init_d[s] = next_u64() & 1023;
                    for j in 0..10 {
                        if ((x0 >> j) & 1) != 0 { sim.qubits[j] |= 1u64 << s; }
                        if ((init_d[s] >> j) & 1) != 0 { sim.qubits[30 + j] |= 1u64 << s; }
                    }
                    for j in 0..7 {
                        if ((a_val >> j) & 1) != 0 { sim.qubits[10 + j] |= 1u64 << s; }
                        if ((b_val >> j) & 1) != 0 { sim.qubits[17 + j] |= 1u64 << s; }
                    }
                }
                sim.qubits[outer as usize] = outer_m;
                sim.qubits[q_add as usize] = qadd_m;
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &rows);
                assert_eq!(sim.phase, 0, "f={f_clean} sc={sign_cleanup} add={add_mode}: phase != 0");
                assert_eq!(sim.qubits[outer as usize], outer_m, "outer corrupted");
                assert_eq!(sim.qubits[q_add as usize], qadd_m, "q_add corrupted");
                for &q in &fc {
                    assert_eq!(sim.qubits[q as usize], 0, "fc q{q} dirty (f={f_clean} sc={sign_cleanup} add={add_mode})");
                }
                for s in 0..64 {
                    let mut gx = 0u64;
                    let mut ga = 0u64;
                    let mut gb = 0u64;
                    let mut gd = 0u64;
                    for j in 0..10 {
                        if ((sim.qubits[j] >> s) & 1) != 0 { gx |= 1u64 << j; }
                        if ((sim.qubits[30 + j] >> s) & 1) != 0 { gd |= 1u64 << j; }
                    }
                    for j in 0..7 {
                        if ((sim.qubits[10 + j] >> s) & 1) != 0 { ga |= 1u64 << j; }
                        if ((sim.qubits[17 + j] >> s) & 1) != 0 { gb |= 1u64 << j; }
                    }
                    assert_eq!(gx, exp_x[s], "f={f_clean} sc={sign_cleanup} add={add_mode} shot={s}: x mismatch");
                    assert_eq!(ga, init_a[s], "a mismatch");
                    assert_eq!(gb, init_b[s], "b mismatch");
                    assert_eq!(gd, init_d[s], "dirty mismatch");
                }
            }
        }
    }
    eprintln!("[M] case123 OPT_OUTER_CTRL_LOAN unit (f=1,2,3 x sc=0,1 x add=0,1,2 x 64 shots): 100% PASS!");

    // 2. Exhaustive 65,520 / 65,520 N = 16 coupled W1 + W2 walk with OPT_OUTER_CTRL_LOAN = true!
    let mut w1_rows = Vec::new();
    {
        let mut sink = |r| w1_rows.push(r);
        let mut e = Emit::streaming(&mut sink, p.width);
        walkpair_k5::emit_w1_core(&mut e, &p, cfg);
    }
    let mut w2_rows = Vec::new();
    {
        let mut sink = |r| w2_rows.push(r);
        let mut e = Emit::streaming(&mut sink, p.width);
        walkpair_k5::emit_w2_core(&mut e, &p, cfg);
    }
    OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);

    let mut xof = xof_seeded(b"n16-outer-loan-exhaustive");
    let mut total_ok = 0usize;
    let mut u_start = 1u64;
    while u_start < 65521 {
        let cnt = (65521 - u_start).min(64) as usize;
        let mut sim = Simulator::new(p.width, 4096, &mut xof);
        for s in 0..cnt {
            let u = u_start + s as u64;
            let pass = (u.wrapping_mul(0x9e37) ^ 0x5a5a) & 0xfff;
            for j in 0..16 {
                if ((u >> j) & 1) != 0 { sim.qubits[p.r_lanes[j] as usize] |= 1u64 << s; }
            }
            for (j, &pq) in p.p_lanes.iter().enumerate() {
                if ((pass >> (j % 12)) & 1) != 0 { sim.qubits[pq as usize] |= 1u64 << s; }
            }
            sim.qubits[p.v_lanes[0] as usize] |= 1u64 << s;
        }
        let init_q = sim.qubits.clone();
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &w1_rows);
        sim_rows(&mut sim, &mut st, &w2_rows);
        assert_eq!(sim.phase, 0, "N=16 phase leak at u_start={u_start}");
        assert_eq!(sim.qubits, init_q, "N=16 qubit mismatch at u_start={u_start}");
        for b in p.bit_base..=p.scratch_bit {
            assert_eq!(sim.bits[b as usize], 0, "N=16 bit {b} leak at u_start={u_start}");
        }
        total_ok += cnt;
        u_start += cnt as u64;
    }
    assert_eq!(total_ok, 65520);
    eprintln!("[M] N=16 EXHAUSTIVE 65,520/65,520 PASS with OPT_OUTER_CTRL_LOAN=true! w1_raw={} w2_raw={}", w1_rows.len(), w2_rows.len());
}

/// Measure `[M]` exact `Q = 626` baseline vs `OPT_OUTER_CTRL_LOAN = true` AND `Q = 625` `k = 0..=126`
/// (`v_lim = 126` + `k = 126` 4h, `max_q <= 624`) RAW + POST ops, plus per-level `k = 122..127` breakdown!
#[test]
#[ignore]
fn bench_step1_step2_outer_loan_and_k0_126_625() {
    let p_secp = secp256k1().modulus;
    let (us, ws) = gen_64_inputs(b"q625-step1-step2-64");
    let cfg = WalkConfig::n256_q626_c20_k123();

    // -----------------------------------------------------------------------
    // A. Per-level RAW ops on Q=626 (`k=122..127`) with OPT_OUTER_CTRL_LOAN = false vs true
    // -----------------------------------------------------------------------
    for &loan in &[false, true] {
        OPT_OUTER_CTRL_LOAN.store(loan, Ordering::Relaxed);
        let p_body = sym128_body_params();
        let p_k127 = sym128_k127_params();
        let mut tot_tail_w1 = 0usize;
        let mut tot_tail_w2 = 0usize;
        for k in 122..=126usize {
            let mut r1 = Vec::new();
            { let mut s = |r| r1.push(r); let mut e = Emit::streaming(&mut s, 626); emit_w1_level_exact(&mut e, &p_body, k, cfg); }
            let mut r2 = Vec::new();
            { let mut s = |r| r2.push(r); let mut e = Emit::streaming(&mut s, 626); emit_w2_level_exact(&mut e, &p_body, k, cfg); }
            tot_tail_w1 += r1.len();
            tot_tail_w2 += r2.len();
            eprintln!("[M] Q626 loan={loan:<5} k={k}: W1_raw={:>10} W2_raw={:>10} pair={:>10}", r1.len(), r2.len(), r1.len() + r2.len());
        }
        {
            let d127 = cfg.d_cap_c_for(&p_body, 127);
            let c127 = cfg.ctz_for(&p_body, 127);
            let mut r1 = Vec::new();
            { let mut s = |r| r1.push(r); let mut e = Emit::streaming(&mut s, 626); walkpair_k5::emit_w1_k127_sym128(&mut e, &p_k127, d127, c127); }
            let mut r2 = Vec::new();
            { let mut s = |r| r2.push(r); let mut e = Emit::streaming(&mut s, 626); walkpair_k5::emit_w2_k127_sym128(&mut e, &p_k127, d127, c127); }
            tot_tail_w1 += r1.len();
            tot_tail_w2 += r2.len();
            eprintln!("[M] Q626 loan={loan:<5} k=127: W1_raw={:>10} W2_raw={:>10} pair={:>10}", r1.len(), r2.len(), r1.len() + r2.len());
        }
        eprintln!("[M] Q626 loan={loan:<5} TAIL(122..=127) W1={tot_tail_w1} W2={tot_tail_w2} pair={} 4W={}", tot_tail_w1 + tot_tail_w2, 2 * (tot_tail_w1 + tot_tail_w2));

        // Full Q=626 W1 + W2_full_core (incl t_final) RAW + POST + 64/64 exactness!
        let mut w1_rows = Vec::new();
        {
            let mut s = |r| w1_rows.push(r);
            let mut e = Emit::streaming(&mut s, 626);
            emit_w1_sym128_walk(&mut e, cfg);
        }
        let mut w2_rows = Vec::new();
        {
            let mut s = |r| w2_rows.push(r);
            let mut e = Emit::streaming(&mut s, 626);
            emit_w2_sym128_full_core(&mut e, cfg);
        }
        let (w1o, w1c, w1h, w1q) = row_stats(&w1_rows);
        let (w2o, w2c, w2h, w2q) = row_stats(&w2_rows);
        let (w1po, w1pt, w1ph, w1pq) = run_post_width(&w1_rows, 626);
        let (w2po, w2pt, w2ph, w2pq) = run_post_width(&w2_rows, 626);
        eprintln!(
            "[M] Q626 FULL loan={loan:<5} | W1 raw={w1o} ({w1c}ccx {w1h}hmr mq={w1q}) post={w1po} ({w1pt}T {w1ph}hmr mq={w1pq}) | W2+tfin raw={w2o} ({w2c}ccx {w2h}hmr mq={w2q}) post={w2po} ({w2pt}T {w2ph}hmr mq={w2pq}) | 4W_post={}",
            2 * (w1po + w2po)
        );

        // 64/64 exact secp256k1 verification under PushCondition(768) (32 active + 32 inactive? Here all 64 active + 0 phase/anc/bits!)
        let mut xof = xof_seeded(b"q626-loan-64");
        let mut sim = Simulator::new(626, 65536, &mut xof);
        sim.bits[768] = !0u64;
        pack_u256(&us, &(0..256u16).collect::<Vec<_>>(), &mut sim.qubits);
        pack_u256(&ws, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
        sim.qubits[V_LANES_E19_626[0] as usize] = !0u64;
        let init_q = sim.qubits.clone();
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim, &mut st, &w1_rows);
        // Check mid-walk (r_final, |v_final|, sig_final) vs classical half_gcd_to_rlim(128):
        let got_r = unpack_u256(&(0..128u16).collect::<Vec<_>>(), &sim.qubits);
        let got_v = unpack_u256(&V_LANES_E19_626, &sim.qubits);
        for s in 0..64 {
            let (er, ev, _, es) = half_gcd_to_rlim(us[s], p_secp, 128);
            assert_eq!(got_r[s], er, "Q626 loan={loan} W1 r mismatch shot {s}");
            assert_eq!(got_v[s], ev, "Q626 loan={loan} W1 v mismatch shot {s}");
            assert_eq!(((sim.qubits[SIG_LANE_626 as usize] >> s) & 1) != 0, es, "Q626 loan={loan} W1 sig mismatch shot {s}");
        }
        for &q in &H4_LANES_626 {
            assert_eq!(sim.qubits[q as usize], 0, "Q626 W1 helper q{q} dirty");
        }
        sim_rows(&mut sim, &mut st, &w2_rows);
        sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);
        assert_eq!(sim.phase, 0, "Q626 loan={loan} phase leak: {:#x}", sim.phase);
        assert_eq!(sim.qubits, init_q, "Q626 loan={loan} W1+W2 round-trip qubit mismatch!");
        for b in 62552..=63999 {
            assert_eq!(sim.bits[b], 0, "Q626 loan={loan} bit {b} leak!");
        }
        eprintln!("[M] Q626 loan={loan:<5} 64/64 EXACT ROUND-TRIP PASS (phase=0, anc=0, bits=0)!");
    }

    // -----------------------------------------------------------------------
    // B. Q = 625 (`max_q <= 624`) `k = 0..=126` (`v_lim = 126` + `k = 126` 4h):
    //    Per-level `k = 122..126` + full `k = 0..=126` round-trip (`W1_0..126` + `W2_126..0`)
    //    with `OPT_OUTER_CTRL_LOAN = false` vs `true`!
    // -----------------------------------------------------------------------
    let p_body_625 = sym128_body_params_625();
    let p_k126_625 = sym128_k126_params_625();
    for &loan in &[false, true] {
        OPT_OUTER_CTRL_LOAN.store(loan, Ordering::Relaxed);
        let mut w1_625 = Vec::new();
        {
            let mut s = |r| w1_625.push(r);
            let mut e = Emit::streaming(&mut s, 625);
            emit_w1_level_0(&mut e, &p_body_625);
            for k in 1..p_body_625.v_lim {
                let before = e.ops_count();
                if k >= 2 && k <= cfg.k_fast_w1 {
                    emit_w1_level_fast(&mut e, &p_body_625, k, cfg);
                } else {
                    emit_w1_level_exact(&mut e, &p_body_625, k, cfg);
                }
                let _ = before;
            }
            let d126 = cfg.d_cap_c_for(&p_body_625, 126);
            let c126 = cfg.ctz_for(&p_body_625, 126);
            emit_w1_level_4h(&mut e, &p_k126_625, 126, d126, c126, SYM128_K126_BITS_625);
        }
        let mut w2_625 = Vec::new();
        {
            let mut s = |r| w2_625.push(r);
            let mut e = Emit::streaming(&mut s, 625);
            let d126 = cfg.d_cap_c_for(&p_body_625, 126);
            let c126 = cfg.ctz_for(&p_body_625, 126);
            emit_w2_level_4h(&mut e, &p_k126_625, 126, d126, c126, SYM128_K126_BITS_625);
            for k in (1..p_body_625.v_lim).rev() {
                if k >= 2 && k <= cfg.k_fast_w2 {
                    emit_w2_level_fast(&mut e, &p_body_625, k, cfg);
                } else {
                    emit_w2_level_exact(&mut e, &p_body_625, k, cfg);
                }
            }
            emit_w2_level_0(&mut e, &p_body_625);
        }
        // Per-level `k = 122..=126` breakdown on Q=625:
        for k in 122..=125usize {
            let mut r1 = Vec::new();
            { let mut s = |r| r1.push(r); let mut e = Emit::streaming(&mut s, 625); emit_w1_level_exact(&mut e, &p_body_625, k, cfg); }
            let mut r2 = Vec::new();
            { let mut s = |r| r2.push(r); let mut e = Emit::streaming(&mut s, 625); emit_w2_level_exact(&mut e, &p_body_625, k, cfg); }
            eprintln!("[M] Q625 loan={loan:<5} k={k}: W1_raw={:>10} W2_raw={:>10} pair={:>10}", r1.len(), r2.len(), r1.len() + r2.len());
        }
        {
            let d126 = cfg.d_cap_c_for(&p_body_625, 126);
            let c126 = cfg.ctz_for(&p_body_625, 126);
            let mut r1 = Vec::new();
            { let mut s = |r| r1.push(r); let mut e = Emit::streaming(&mut s, 625); emit_w1_level_4h(&mut e, &p_k126_625, 126, d126, c126, SYM128_K126_BITS_625); }
            let mut r2 = Vec::new();
            { let mut s = |r| r2.push(r); let mut e = Emit::streaming(&mut s, 625); emit_w2_level_4h(&mut e, &p_k126_625, 126, d126, c126, SYM128_K126_BITS_625); }
            eprintln!("[M] Q625 loan={loan:<5} k=126(4h): W1_raw={:>10} W2_raw={:>10} pair={:>10}", r1.len(), r2.len(), r1.len() + r2.len());
        }

        let (w1o, w1c, w1h, w1q) = row_stats(&w1_625);
        let (w2o, w2c, w2h, w2q) = row_stats(&w2_625);
        assert!(w1q <= 624, "Q625 W1_0..126 max_q={w1q} > 624!");
        assert!(w2q <= 624, "Q625 W2_126..0 max_q={w2q} > 624!");
        let (w1po, w1pt, w1ph, w1pq) = run_post_width(&w1_625, 625);
        let (w2po, w2pt, w2ph, w2pq) = run_post_width(&w2_625, 625);
        assert!(w1pq <= 624 && w2pq <= 624, "Q625 post max_q > 624!");
        eprintln!(
            "[M] Q625 k=0..126 loan={loan:<5} | W1 raw={w1o} ({w1c}ccx {w1h}hmr mq={w1q}) post={w1po} ({w1pt}T {w1ph}hmr mq={w1pq}) | W2 raw={w2o} ({w2c}ccx {w2h}hmr mq={w2q}) post={w2po} ({w2pt}T {w2ph}hmr mq={w2pq}) | pair_post={}",
            w1po + w2po
        );

        // 64/64 exact secp256k1 verification of `W1(0..=126) -> check (r, T, t, sig) -> W2(126..=0)` at Q = 625!
        let mut xof = xof_seeded(b"q625-k0-126-64");
        let mut sim = Simulator::new(625, 65536, &mut xof);
        sim.bits[768] = !0u64;
        pack_u256(&us, &(0..256u16).collect::<Vec<_>>(), &mut sim.qubits);
        pack_u256(&ws, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
        sim.qubits[V_LANES_E19_625[0] as usize] = !0u64;
        let init_q = sim.qubits.clone();
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim, &mut st, &w1_625);
        let got_r = unpack_u256(&(0..129u16).collect::<Vec<_>>(), &sim.qubits);
        let got_v = unpack_u256(&V_LANES_E19_625[..127], &sim.qubits);
        let t127_lanes: Vec<u16> = (0..127).map(|j| 255 - j as u16).collect();
        let got_t = unpack_u256(&t127_lanes, &sim.qubits);
        for s in 0..64 {
            let (er, ev, et, es) = half_gcd_to_rlim(us[s], p_secp, 129);
            assert_eq!(got_r[s], er, "Q625 loan={loan} k=0..126 W1 r mismatch shot {s}");
            assert_eq!(got_v[s], ev, "Q625 loan={loan} k=0..126 W1 v mismatch shot {s}");
            assert_eq!(got_t[s], et, "Q625 loan={loan} k=0..126 W1 t mismatch shot {s}");
            assert_eq!(((sim.qubits[SIG_LANE_625 as usize] >> s) & 1) != 0, es, "Q625 loan={loan} k=0..126 W1 sig mismatch shot {s}");
        }
        // Check ALL 3 permanent helpers [499, 500, 501] AND V[127]=502 are 0 clean at k=126 exit!
        for &q in &[499u16, 500, 501, 502] {
            assert_eq!(sim.qubits[q as usize], 0, "Q625 W1(0..=126) clean q{q} dirty!");
        }
        sim_rows(&mut sim, &mut st, &w2_625);
        sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);
        assert_eq!(sim.phase, 0, "Q625 loan={loan} k=0..126 phase leak: {:#x}", sim.phase);
        assert_eq!(sim.qubits, init_q, "Q625 loan={loan} k=0..126 round-trip qubit mismatch!");
        for b in 62552..=63999 {
            assert_eq!(sim.bits[b], 0, "Q625 loan={loan} k=0..126 bit {b} leak!");
        }
        eprintln!("[M] Q625 k=0..126 loan={loan:<5} 64/64 EXACT ROUND-TRIP PASS (max_q<=624, phase=0, anc=0, bits=0)!");
    }
    OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
}

/// Milestone A Certification (`Q = 625`, `max_q <= 624`):
/// (1) Isolated `emit_w1_k127_3h` + `emit_w2_k127_3h` stress-testing ALL `d` regimes (`d=0`, `d=1..5`, `d>=6`, `ov_t=1`,
///     `s_bit=1`, `fire2=1`, `f1=0`) + `mutant_drop_ov_repay` catch;
/// (2) Full coupled `Q = 625` `W1(0..=127) + W2(127..=0)` 64/64 exact secp256k1 round-trip + `[M]` RAW/POST counts!
#[test]
#[ignore]
fn test_k127_3h_625_cert_and_coupled() {
    let p_secp = secp256k1().modulus;
    let p_body = sym128_body_params_625();
    let p_k126 = sym128_k126_params_625();
    let p_k127 = sym128_k127_params_625();
    let cfg = WalkConfig::n256_q626_tail([24, 20, 20, 20, 20, 20], 123);
    OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);

    let d127 = cfg.d_cap_c_for(&p_body, 127);
    let c127 = cfg.ctz_for(&p_body, 127);
    assert!(d127 <= 20, "d127={d127} > 20");

    // 1. Emit standalone `k = 127 (3h)` W1 + W2 + mutant W2:
    let mut w1_127 = Vec::new();
    {
        let mut s = |r| w1_127.push(r);
        let mut e = Emit::streaming(&mut s, 625);
        emit_w1_k127_3h(&mut e, &p_k127, d127, c127);
    }
    let mut w2_127 = Vec::new();
    {
        let mut s = |r| w2_127.push(r);
        let mut e = Emit::streaming(&mut s, 625);
        emit_w2_k127_3h(&mut e, &p_k127, d127, c127);
    }
    let mut w2_127_mut = Vec::new();
    {
        let mut s = |r| w2_127_mut.push(r);
        let mut e = Emit::streaming(&mut s, 625);
        emit_w2_k127_3h_ex(&mut e, &p_k127, d127, c127, true);
    }
    let (r1o, r1c, r1h, r1q) = row_stats(&w1_127);
    let (r2o, r2c, r2h, r2q) = row_stats(&w2_127);
    assert!(r1q <= 624, "k=127 3h W1 max_q={r1q} > 624!");
    assert!(r2q <= 624, "k=127 3h W2 max_q={r2q} > 624!");
    let (p1o, p1t, p1h, p1q) = run_post_width(&w1_127, 625);
    let (p2o, p2t, p2h, p2q) = run_post_width(&w2_127, 625);
    assert!(p1q <= 624 && p2q <= 624, "k=127 3h post max_q > 624!");
    eprintln!(
        "[M] Q625 k=127(3h, d={d127}, c={c127}) | W1 raw={r1o} ({r1c}ccx {r1h}hmr mq={r1q}) post={p1o} ({p1t}T {p1h}hmr mq={p1q}) | W2 raw={r2o} ({r2c}ccx {r2h}hmr mq={r2q}) post={p2o} ({p2t}T {p2h}hmr mq={p2q}) | pair_raw={} pair_post={}",
        r1o + r2o,
        p1o + p2o
    );

    // 2. Construct 64 adversarial/diverse `k = 127` inputs hitting EVERY regime (`f1=0`, `d=0`, `d=1..5`, `d>=6`, `ov_t=1`, `s_bit=1`, `fire2=1`)!
    let mut xof_in = xof_seeded(b"q625-k127-3h-stress-inputs");
    let mut stress_u = Vec::with_capacity(64);
    let mut cnt_f0 = 0usize;
    let mut cnt_d0 = 0usize;
    let mut cnt_d15 = 0usize;
    let mut cnt_d6p = 0usize;
    let mut cnt_ov = 0usize;
    let mut cnt_sb = 0usize;
    let mut cnt_f2 = 0usize;
    let mut tries = 0usize;
    while stress_u.len() < 64 {
        tries += 1;
        assert!(tries < 2_000_000, "could not find diverse k=127 stress inputs");
        let mut b = [0u8; 32];
        xof_in.read(&mut b);
        let u = U256::from_le_bytes(b);
        if u == U256::ZERO || u >= p_secp {
            continue;
        }
        let (r_old, v_old, t_old, _sig_old) = half_gcd_to_rlim(u, p_secp, 129);
        let f1 = r_old.bit(128);
        if !f1 {
            if cnt_f0 < 8 {
                cnt_f0 += 1;
                stress_u.push(u);
            }
            continue;
        }
        let j = v_old.bit_len();
        if j > 127 || 127 - j >= d127 {
            continue;
        }
        let d = 127 - j;
        // Check exact q_hat (w = d + 4) to classify ov_t / s_bit / fire2:
        let w = d + 4;
        let sr = 129 - w;
        let st = j - w;
        let sh_q = w - 3;
        let p_hi = p_k127.p_shr_u128(sr + st + sh_q);
        let r_hi: u128 = (r_old >> sr).to();
        let t_lo: u128 = (v_old >> st).to();
        let t_hi: u128 = (t_old >> st).to();
        let q_hi = p_hi / r_hi;
        let t_top = t_hi >> sh_q;
        let mut rem = q_hi.wrapping_sub(t_top) & ((1u128 << w) - 1);
        let mut q_hat = 0u128;
        if rem >= t_lo {
            q_hat |= 1u128 << (d + 1);
            rem -= t_lo;
        }
        for s in (0..=d).rev() {
            let win = (rem << 1) | (((t_hi >> s) & 1) ^ 1);
            if win >= t_lo {
                q_hat |= 1u128 << s;
                rem = win - t_lo;
            } else {
                rem = win;
            }
        }
        let t_hat = t_old + U256::from(q_hat) * v_old;
        let is_ov = t_hat.bit_len() > 128;
        let t_hat_c = if is_ov { t_hat - v_old } else { t_hat };
        let is_sb = t_hat_c > p_secp / r_old;
        let r1 = if is_sb {
            let t_new = t_hat_c - v_old;
            (p_secp - r_old * t_new) / v_old
        } else {
            (p_secp - r_old * t_hat_c) / v_old
        };
        let is_f2 = r1.bit(128);

        let want = (d >= 6 && cnt_d6p < 12)
            || (is_ov && cnt_ov < 8)
            || (is_sb && cnt_sb < 10)
            || (is_f2 && cnt_f2 < 10)
            || (d == 0 && cnt_d0 < 10)
            || ((1..=5).contains(&d) && cnt_d15 < 10)
            || tries > 20_000;
        if want {
            if d == 0 { cnt_d0 += 1; } else if d <= 5 { cnt_d15 += 1; } else { cnt_d6p += 1; }
            if is_ov { cnt_ov += 1; }
            if is_sb { cnt_sb += 1; }
            if is_f2 { cnt_f2 += 1; }
            stress_u.push(u);
        }
    }
    eprintln!(
        "[M] Q625 k=127(3h) 64-shot stress mix (tries={tries}): f1=0:{cnt_f0} d=0:{cnt_d0} d=1..5:{cnt_d15} d>=6:{cnt_d6p} ov_t:{cnt_ov} s_bit:{cnt_sb} fire2:{cnt_f2}"
    );
    assert!(cnt_f0 >= 4 && cnt_d0 >= 4 && cnt_d15 >= 4 && cnt_d6p >= 4 && cnt_sb >= 4 && cnt_f2 >= 4);

    // Run isolated `k = 127 (3h)` W1 -> verify exact `(r, T, t, sig)` -> W2 -> verify exact round-trip + mutant!
    let (_, ws_stress) = gen_64_inputs(b"q625-k127-3h-ws");
    let mut r_in = [U256::ZERO; 64];
    let mut v_in = [U256::ZERO; 64];
    let mut t_in = [U256::ZERO; 64];
    let mut sig_in_m = 0u64;
    for s in 0..64 {
        let (r0, v0, t0, sg0) = half_gcd_to_rlim(stress_u[s], p_secp, 129);
        r_in[s] = r0;
        v_in[s] = v0;
        t_in[s] = t0;
        if sg0 {
            sig_in_m |= 1u64 << s;
        }
    }
    let run_isolated = |w2_rows: &[Row]| -> (u64, Vec<u64>, Vec<u64>, Vec<u64>) {
        let mut xof = xof_seeded(b"q625-k127-3h-sim");
        let mut sim = Simulator::new(625, 65536, &mut xof);
        sim.bits[768] = !0u64;
        pack_u256(&r_in, &(0..129u16).collect::<Vec<_>>(), &mut sim.qubits);
        pack_u256(&t_in, &p_k127.t_reg(127), &mut sim.qubits);
        pack_u256(&v_in, &V_LANES_E19_625[..127], &mut sim.qubits);
        pack_u256(&ws_stress, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
        sim.qubits[SIG_LANE_625 as usize] = sig_in_m;
        let init_q = sim.qubits.clone();
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim, &mut st, &w1_127);

        let got_r = unpack_u256(&(0..128u16).collect::<Vec<_>>(), &sim.qubits);
        let got_v = unpack_u256(&V_LANES_E19_625[..128], &sim.qubits);
        let got_t = unpack_u256(&p_k127.t_reg(128), &sim.qubits);
        for s in 0..64 {
            let (er, ev, et, es) = half_gcd_to_rlim(stress_u[s], p_secp, 128);
            assert_eq!(got_r[s], er, "k=127 3h W1 r mismatch shot {s}");
            assert_eq!(got_v[s], ev, "k=127 3h W1 v mismatch shot {s}");
            assert_eq!(got_t[s], et, "k=127 3h W1 t mismatch shot {s}");
            assert_eq!(((sim.qubits[SIG_LANE_625 as usize] >> s) & 1) != 0, es, "k=127 3h W1 sig mismatch shot {s}");
        }
        for &q in &H3_LANES_625 {
            assert_eq!(sim.qubits[q as usize], 0, "k=127 3h W1 clean helper q{q} dirty!");
        }

        sim_rows(&mut sim, &mut st, w2_rows);
        sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);
        (sim.phase, sim.qubits, init_q, sim.bits[62552..=63999].to_vec())
    };

    let (ph, q_end, q_init, bits_end) = run_isolated(&w2_127);
    if ph != 0 || q_end != q_init || bits_end.iter().any(|&v| v != 0) {
        let mut q_diff_lanes = Vec::new();
        for (q, (&a, &b)) in q_end.iter().zip(q_init.iter()).enumerate() {
            if a != b {
                q_diff_lanes.push((q, a ^ b));
            }
        }
        let mut b_diff = Vec::new();
        for (i, &v) in bits_end.iter().enumerate() {
            if v != 0 {
                b_diff.push((62552 + i, v));
            }
        }
        eprintln!(
            "[DIAG] k=127 3h W2 FAIL: ph={ph:#x} q_diff_count={} first_q_diffs={:?} b_diffs={:?}",
            q_diff_lanes.len(),
            &q_diff_lanes[..q_diff_lanes.len().min(12)],
            &b_diff[..b_diff.len().min(12)]
        );
        // Quick bisect: run ONLY `emit_compute_t_hat_k127_3h(correct_ov=false)` + `emit_uncompute_t_hat_k127_3h`!
        let mut r_th_fwd = Vec::new();
        let mut r_th_rev = Vec::new();
        {
            let mut s = |r| r_th_fwd.push(r);
            let mut e = Emit::streaming(&mut s, 625);
            emit_compute_t_hat_k127_3h_pub(&mut e, &p_k127, d127, false);
        }
        {
            let mut s = |r| r_th_rev.push(r);
            let mut e = Emit::streaming(&mut s, 625);
            emit_uncompute_t_hat_k127_3h_pub(&mut e, &p_k127, d127, false);
        }
        let mut xof2 = xof_seeded(b"q625-k127-3h-bisect");
        let mut sim2 = Simulator::new(625, 65536, &mut xof2);
        sim2.bits[768] = !0u64;
        pack_u256(&r_in, &(0..129u16).collect::<Vec<_>>(), &mut sim2.qubits);
        pack_u256(&t_in, &p_k127.t_reg(127), &mut sim2.qubits);
        pack_u256(&v_in, &V_LANES_E19_625[..127], &mut sim2.qubits);
        pack_u256(&ws_stress, &(256..493u16).collect::<Vec<_>>(), &mut sim2.qubits);
        sim2.qubits[SIG_LANE_625 as usize] = sig_in_m;
        let init2 = sim2.qubits.clone();
        let mut st2 = SimExecState::new();
        sim_rows(&mut sim2, &mut st2, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim2, &mut st2, &r_th_fwd);
        let mut ov_mask = 0u64;
        for d in 0..d127 {
            ov_mask |= sim2.bits[63189 + d];
        }
        // On ov=0 shots, h1=0 matches exact entry to emit_uncompute_t_hat_k127_3h; print ov_0 mask diff!
        sim_rows(&mut sim2, &mut st2, &r_th_rev);
        sim_rows(&mut sim2, &mut st2, &[[16, NONE, NONE, NONE]]);
        let mut q2_mask = 0u64;
        for (a, b) in sim2.qubits.iter().zip(init2.iter()) {
            q2_mask |= a ^ b;
        }
        eprintln!(
            "[DIAG] T_hat fwd+rev ONLY (excl ov_mask={ov_mask:#x}): ph_no_ov={:#x} q_diff_no_ov={:#x} q_diff_all={:#x}",
            sim2.phase & !ov_mask,
            q2_mask & !ov_mask,
            q2_mask
        );
    }
    assert_eq!(ph, 0, "k=127 3h isolated phase leak: {ph:#x}");
    assert_eq!(q_end, q_init, "k=127 3h isolated qubit mismatch!");
    assert!(bits_end.iter().all(|&v| v == 0), "k=127 3h isolated bit leak!");
    let (ph_mut, q_mut, q_mut_init, _) = run_isolated(&w2_127_mut);
    assert_eq!(q_mut, q_mut_init, "mutant should preserve classical state");
    assert_ne!(ph_mut, 0, "mutant_drop_ov_repay was NOT caught (phase == 0)!");
    eprintln!(
        "[M] Q625 k=127(3h) ISOLATED 64/64 ALL-REGIME STRESS PASS (max_q<=624, phase=0, anc=0, bits=0, mutant_ov_phase={ph_mut:#x} CAUGHT)!"
    );

    // 3. Full coupled `Q = 625` `W1(0..=127) + W2(127..=0)` round-trip on 64 fresh secp256k1 walks!
    let (us, ws) = gen_64_inputs(b"q625-full-walk-k0-127-64");
    let mut w1_all = Vec::new();
    {
        let mut s = |r| w1_all.push(r);
        let mut e = Emit::streaming(&mut s, 625);
        emit_w1_level_0(&mut e, &p_body);
        for k in 1..p_body.v_lim {
            if k >= 2 && k <= cfg.k_fast_w1 {
                emit_w1_level_fast(&mut e, &p_body, k, cfg);
            } else {
                emit_w1_level_exact(&mut e, &p_body, k, cfg);
            }
        }
        emit_w1_level_4h(&mut e, &p_k126, 126, cfg.d_cap_c_for(&p_body, 126), cfg.ctz_for(&p_body, 126), SYM128_K126_BITS_625);
        emit_w1_k127_3h(&mut e, &p_k127, d127, c127);
    }
    let mut w2_all = Vec::new();
    {
        let mut s = |r| w2_all.push(r);
        let mut e = Emit::streaming(&mut s, 625);
        emit_w2_k127_3h(&mut e, &p_k127, d127, c127);
        emit_w2_level_4h(&mut e, &p_k126, 126, cfg.d_cap_c_for(&p_body, 126), cfg.ctz_for(&p_body, 126), SYM128_K126_BITS_625);
        for k in (1..p_body.v_lim).rev() {
            if k >= 2 && k <= cfg.k_fast_w2 {
                emit_w2_level_fast(&mut e, &p_body, k, cfg);
            } else {
                emit_w2_level_exact(&mut e, &p_body, k, cfg);
            }
        }
        emit_w2_level_0(&mut e, &p_body);
    }
    let (w1o, w1c, w1h, w1q) = row_stats(&w1_all);
    let (w2o, w2c, w2h, w2q) = row_stats(&w2_all);
    assert!(w1q <= 624 && w2q <= 624);
    let (w1po, w1pt, w1ph, w1pq) = run_post_width(&w1_all, 625);
    let (w2po, w2pt, w2ph, w2pq) = run_post_width(&w2_all, 625);
    assert!(w1pq <= 624 && w2pq <= 624);
    eprintln!(
        "[M] Q625 FULL k=0..=127 (excl t_final, c20, loan=true) | W1 raw={w1o} ({w1c}ccx {w1h}hmr mq={w1q}) post={w1po} ({w1pt}T {w1ph}hmr mq={w1pq}) | W2 raw={w2o} ({w2c}ccx {w2h}hmr mq={w2q}) post={w2po} ({w2pt}T {w2ph}hmr mq={w2pq}) | pair_post={}",
        w1po + w2po
    );

    let mut xof = xof_seeded(b"q625-full-k0-127-sim");
    let mut sim = Simulator::new(625, 65536, &mut xof);
    sim.bits[768] = !0u64;
    pack_u256(&us, &(0..256u16).collect::<Vec<_>>(), &mut sim.qubits);
    pack_u256(&ws, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
    sim.qubits[V_LANES_E19_625[0] as usize] = !0u64;
    let init_q = sim.qubits.clone();
    let mut st = SimExecState::new();
    sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
    sim_rows(&mut sim, &mut st, &w1_all);
    let got_r = unpack_u256(&(0..128u16).collect::<Vec<_>>(), &sim.qubits);
    let got_v = unpack_u256(&V_LANES_E19_625[..128], &sim.qubits);
    let got_t = unpack_u256(&p_k127.t_reg(128), &sim.qubits);
    for s in 0..64 {
        let (er, ev, et, es) = half_gcd_to_rlim(us[s], p_secp, 128);
        assert_eq!(got_r[s], er, "Q625 full W1(0..=127) r mismatch shot {s}");
        assert_eq!(got_v[s], ev, "Q625 full W1(0..=127) v mismatch shot {s}");
        assert_eq!(got_t[s], et, "Q625 full W1(0..=127) t mismatch shot {s}");
        assert_eq!(((sim.qubits[SIG_LANE_625 as usize] >> s) & 1) != 0, es, "Q625 full W1(0..=127) sig mismatch shot {s}");
    }
    for &q in &H3_LANES_625 {
        assert_eq!(sim.qubits[q as usize], 0, "Q625 full W1(0..=127) helper q{q} dirty!");
    }
    sim_rows(&mut sim, &mut st, &w2_all);
    sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);
    assert_eq!(sim.phase, 0, "Q625 full k=0..=127 phase leak: {:#x}", sim.phase);
    assert_eq!(sim.qubits, init_q, "Q625 full k=0..=127 round-trip mismatch!");
    for b in 62552..=63999 {
        assert_eq!(sim.bits[b], 0, "Q625 full k=0..=127 bit {b} leak!");
    }
    eprintln!("[M] Q625 FULL k=0..=127 64/64 EXACT ROUND-TRIP PASS (max_q<=624, phase=0, anc=0, bits=0)!");
    OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
}

/// Milestone B Certification (`Q = 625`, `max_q <= 624`):
/// (1) Standalone `emit_t_final_sym128_3h` stress-testing ALL `sh = 0, sh = 1, sh >= 2`, `q_top = 0/1`,
///     `T_final` even (`e = 1, 2..5, 6..31`) AND odd (`e = 0`), `r_final >= T_final`, + `mutant_drop_repay` catch!
/// (2) COMPLETE END-TO-END `Q = 625` WALK PAIR `W1(0..=127 + t_final Hmr) + W2(t_final_3h + 127..=0)` 64/64
///     EXACT ROUND-TRIP at BOTH `c20` AND `c16` (`max_q <= 624`, `phase = 0`, `anc = 0`, `bits = 0`) + `[M]` 4W POST ops!
#[test]
#[ignore]
fn test_full_q625_walk_with_tfinal_3h() {
    let p_secp = secp256k1().modulus;
    let p_k127 = sym128_k127_params_625();
    let t_fin_lanes = p_k127.t_reg(128);

    // 1. Standalone `emit_t_final_sym128_3h` + mutant:
    let mut tf_rows = Vec::new();
    {
        let mut s = |r| tf_rows.push(r);
        let mut e = Emit::streaming(&mut s, 625);
        emit_t_final_sym128_3h(
            &mut e,
            &p_k127.r_lanes[..128],
            &p_k127.v_lanes,
            &t_fin_lanes,
            H3_LANES_625,
            &p_k127.p_lanes,
            SYM128_TFINAL_T0_BIT,
        );
    }
    let mut tf_mut_rows = Vec::new();
    {
        let mut s = |r| tf_mut_rows.push(r);
        let mut e = Emit::streaming(&mut s, 625);
        emit_t_final_sym128_3h_ex(
            &mut e,
            &p_k127.r_lanes[..128],
            &p_k127.v_lanes,
            &t_fin_lanes,
            H3_LANES_625,
            &p_k127.p_lanes,
            SYM128_TFINAL_T0_BIT,
            true,
        );
    }
    let (tfo, tfc, tfh, tfq) = row_stats(&tf_rows);
    assert!(tfq <= 624, "t_final_3h max_q={tfq} > 624!");
    let (tfpo, tfpt, tfph, tfpq) = run_post_width(&tf_rows, 625);
    assert!(tfpq <= 624, "t_final_3h post max_q={tfpq} > 624!");
    eprintln!(
        "[M] Q625 t_final_3h (259w Relay2n2 + walkgen/Step5) | raw={tfo} ({tfc}ccx {tfh}hmr mq={tfq}) | post={tfpo} ({tfpt}T {tfph}hmr mq={tfpq})"
    );

    // Build 64 diverse real secp256k1 `t_final` stress shots covering sh=0 (r>=T & r<T), sh=1, sh>=2, e=0, e=1, e=2..5, e>=6!
    let mut xof_in = xof_seeded(b"q625-tfinal-3h-stress");
    let mut r_arr = [U256::ZERO; 64];
    let mut v_arr = [U256::ZERO; 64];
    let mut t_arr = [U256::ZERO; 64];
    let mut idx = 0usize;
    let mut c_sh0_ge = 0usize;
    let mut c_sh0_lt = 0usize;
    let mut c_sh1 = 0usize;
    let mut c_sh2 = 0usize;
    let mut c_e0 = 0usize;
    let mut c_e1 = 0usize;
    let mut c_e25 = 0usize;
    let mut c_e6p = 0usize;
    let mut tries = 0usize;
    while idx < 64 {
        tries += 1;
        assert!(tries < 2_000_000, "could not gather 64 diverse t_final shots");
        let mut b = [0u8; 32];
        xof_in.read(&mut b);
        let u = U256::from_le_bytes(b);
        if u == U256::ZERO || u >= p_secp {
            continue;
        }
        let (rf, vf, tf, _) = half_gcd_to_rlim(u, p_secp, 128);
        let bl = vf.bit_len();
        if !(100..=128).contains(&bl) {
            continue;
        }
        let sh = 128 - bl;
        let ctz = vf.trailing_zeros();
        if ctz > 31 {
            continue;
        }
        let want = (sh == 0 && rf >= vf && c_sh0_ge < 10)
            || (sh == 0 && rf < vf && c_sh0_lt < 8)
            || (sh == 1 && c_sh1 < 10)
            || (sh >= 2 && c_sh2 < 10)
            || (ctz == 0 && c_e0 < 10)
            || (ctz == 1 && c_e1 < 8)
            || ((2..=5).contains(&ctz) && c_e25 < 8)
            || (ctz >= 6 && c_e6p < 8)
            || tries > 20_000;
        if want {
            if sh == 0 && rf >= vf { c_sh0_ge += 1; }
            else if sh == 0 { c_sh0_lt += 1; }
            else if sh == 1 { c_sh1 += 1; }
            else { c_sh2 += 1; }
            if ctz == 0 { c_e0 += 1; }
            else if ctz == 1 { c_e1 += 1; }
            else if ctz <= 5 { c_e25 += 1; }
            else { c_e6p += 1; }
            r_arr[idx] = rf;
            v_arr[idx] = vf;
            t_arr[idx] = tf;
            idx += 1;
        }
    }
    eprintln!(
        "[M] Q625 t_final_3h 64-shot stress mix: sh0_ge={c_sh0_ge} sh0_lt={c_sh0_lt} sh1={c_sh1} sh2+={c_sh2} | e0={c_e0} e1={c_e1} e2..5={c_e25} e6+={c_e6p}"
    );
    let (_, ws_tf) = gen_64_inputs(b"q625-tfinal-3h-ws");
    let run_tf = |rows: &[Row]| -> (u64, [U256; 64], [U256; 64], [U256; 64], Vec<u64>, Vec<u64>, Vec<u64>) {
        let mut xof = xof_seeded(b"q625-tfinal-3h-sim");
        let mut sim = Simulator::new(625, 65536, &mut xof);
        sim.bits[768] = !0u64;
        pack_u256(&r_arr, &(0..128u16).collect::<Vec<_>>(), &mut sim.qubits);
        pack_u256(&v_arr, &V_LANES_E19_625, &mut sim.qubits);
        pack_u256(&ws_tf, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
        let init_p: Vec<u64> = (256..493).map(|q| sim.qubits[q]).collect();
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim, &mut st, rows);
        sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);
        let gr = unpack_u256(&(0..128u16).collect::<Vec<_>>(), &sim.qubits);
        let gv = unpack_u256(&V_LANES_E19_625, &sim.qubits);
        let gt = unpack_u256(&t_fin_lanes, &sim.qubits);
        let end_p: Vec<u64> = (256..493).map(|q| sim.qubits[q]).collect();
        let end_h: Vec<u64> = H3_LANES_625.iter().map(|&q| sim.qubits[q as usize]).collect();
        let _ = init_p;
        (sim.phase, gr, gv, gt, end_p, end_h, sim.bits[62552..=63999].to_vec())
    };
    let (ph, gr, gv, gt, end_p, end_h, bits_end) = run_tf(&tf_rows);
    let mut init_p_ref = vec![0u64; 625];
    pack_u256(&ws_tf, &(256..493u16).collect::<Vec<_>>(), &mut init_p_ref);
    if ph != 0 || end_p != &init_p_ref[256..493] || end_h.iter().any(|&v| v != 0) || bits_end.iter().any(|&v| v != 0) || gr != r_arr || gv != v_arr || gt != t_arr {
        let mut r_bad = Vec::new();
        let mut v_bad = Vec::new();
        let mut t_bad = Vec::new();
        for s in 0..64 {
            if gr[s] != r_arr[s] { r_bad.push(s); }
            if gv[s] != v_arr[s] { v_bad.push(s); }
            if gt[s] != t_arr[s] { t_bad.push(s); }
        }
        let p_bad: usize = end_p.iter().zip(init_p_ref[256..493].iter()).filter(|(a, b)| a != b).count();
        eprintln!("[DIAG] t_final_3h: ph={ph:#x} p_bad={p_bad} end_h={end_h:?} r_bad={r_bad:?} v_bad={v_bad:?} t_bad={t_bad:?}");
        for &s in [4usize, 12, 26, 33, 36, 42, 45, 58].iter() {
            eprintln!("  shot {s:2}: r_got={:#x} r_exp={:#x} (r_got+v-r_exp)={:#x} | t_xor={:#x}",
                gr[s], r_arr[s], gr[s].wrapping_add(v_arr[s]).wrapping_sub(r_arr[s]), gt[s] ^ t_arr[s]);
        }
        for (i, (&a, &b)) in end_p.iter().zip(init_p_ref[256..493].iter()).enumerate() {
            if a != b {
                eprintln!("  p_bad wire q{} (dpool[{i}]): xor={:#x}", 256 + i, a ^ b);
            }
        }
    }
    assert_eq!(ph, 0, "t_final_3h phase leak: {ph:#x}");
    assert_eq!(end_p, &init_p_ref[256..493], "t_final_3h dirty passenger corrupted!");
    assert!(end_h.iter().all(|&v| v == 0), "t_final_3h clean helper dirty: {end_h:?}");
    assert!(bits_end.iter().all(|&v| v == 0), "t_final_3h classical bit leak!");
    for s in 0..64 {
        assert_eq!(gr[s], r_arr[s], "t_final_3h r mismatch shot {s}");
        assert_eq!(gv[s], v_arr[s], "t_final_3h v mismatch shot {s}");
        assert_eq!(gt[s], t_arr[s], "t_final_3h t_out mismatch shot {s}");
    }
    let (ph_mut, _, _, gt_mut, _, _, _) = run_tf(&tf_mut_rows);
    assert_eq!(gt_mut, t_arr, "t_final_3h mutant should preserve classical output");
    assert_ne!(ph_mut, 0, "t_final_3h mutant_drop_repay NOT caught (phase == 0)!");
    eprintln!(
        "[M] Q625 t_final_3h STANDALONE 64/64 ALL-REGIME PASS (max_q<=624, phase=0, anc=0, bits=0, mutant_phase={ph_mut:#x} CAUGHT)!"
    );

    // 2. COMPLETE END-TO-END `Q = 625` WALK PAIR `W1 + t_final_3h + W2` at BOTH `c20` AND `c16` (`OPT_OUTER_CTRL_LOAN = true`)!
    OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    let (us, ws) = gen_64_inputs(b"q625-complete-end2end-walk-64");
    for &(label, tail) in &[
        ("c20", [24usize, 20, 20, 20, 20, 20]),
        ("c16", [16usize, 16, 16, 16, 16, 16]),
    ] {
        let cfg = WalkConfig::n256_q626_tail(tail, 123);
        let mut w1 = Vec::new();
        {
            let mut s = |r| w1.push(r);
            let mut e = Emit::streaming(&mut s, 625);
            emit_w1_sym128_walk_625(&mut e, cfg);
        }
        let mut w2 = Vec::new();
        {
            let mut s = |r| w2.push(r);
            let mut e = Emit::streaming(&mut s, 625);
            emit_w2_sym128_full_core_625(&mut e, cfg);
        }
        let (w1o, w1c, w1h, w1q) = row_stats(&w1);
        let (w2o, w2c, w2h, w2q) = row_stats(&w2);
        assert!(w1q <= 624 && w2q <= 624, "Q625 {label} max_q > 624!");
        let (w1po, w1pt, w1ph, w1pq) = run_post_width(&w1, 625);
        let (w2po, w2pt, w2ph, w2pq) = run_post_width(&w2, 625);
        assert!(w1pq <= 624 && w2pq <= 624, "Q625 {label} post max_q > 624!");
        eprintln!(
            "[M] Q625 COMPLETE WALK ({label}, loan=true) | W1 raw={w1o} ({w1c}ccx {w1h}hmr mq={w1q}) post={w1po} ({w1pt}T {w1ph}hmr mq={w1pq}) | W2+tfin3h raw={w2o} ({w2c}ccx {w2h}hmr mq={w2q}) post={w2po} ({w2pt}T {w2ph}hmr mq={w2pq}) | 4W_post={}",
            2 * (w1po + w2po)
        );

        let mut xof = xof_seeded(b"q625-complete-walk-sim");
        let mut sim = Simulator::new(625, 65536, &mut xof);
        sim.bits[768] = !0u64;
        pack_u256(&us, &(0..256u16).collect::<Vec<_>>(), &mut sim.qubits);
        pack_u256(&ws, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
        sim.qubits[V_LANES_E19_625[0] as usize] = !0u64;
        let init_q = sim.qubits.clone();
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim, &mut st, &w1);
        // Check W1 exit: `r_0..128 = r_final`, `r_128..256 = 0` (erased!), `V = T_final`, `H = 0`!
        let got_r = unpack_u256(&(0..128u16).collect::<Vec<_>>(), &sim.qubits);
        let got_v = unpack_u256(&V_LANES_E19_625, &sim.qubits);
        for s in 0..64 {
            let (er, ev, _, es) = half_gcd_to_rlim(us[s], p_secp, 128);
            assert_eq!(got_r[s], er, "Q625 {label} W1 r mismatch shot {s}");
            assert_eq!(got_v[s], ev, "Q625 {label} W1 v mismatch shot {s}");
            assert_eq!(((sim.qubits[SIG_LANE_625 as usize] >> s) & 1) != 0, es, "Q625 {label} W1 sig mismatch shot {s}");
        }
        for q in 128..256usize {
            assert_eq!(sim.qubits[q], 0, "Q625 {label} W1 erased t_final q{q} dirty!");
        }
        for &q in &H3_LANES_625 {
            assert_eq!(sim.qubits[q as usize], 0, "Q625 {label} W1 helper q{q} dirty!");
        }

        // Run W2 (`t_final_3h` + `127..=0`) and verify EXACT restoration of ALL 625 qubits, 0 phase, 0 bit leaks!
        sim_rows(&mut sim, &mut st, &w2);
        sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);
        assert_eq!(sim.phase, 0, "Q625 {label} complete walk phase leak: {:#x}", sim.phase);
        assert_eq!(sim.qubits, init_q, "Q625 {label} complete walk qubit mismatch!");
        for b in 62552..=63999 {
            assert_eq!(sim.bits[b], 0, "Q625 {label} complete walk bit {b} leak!");
        }
        eprintln!("[M] Q625 COMPLETE WALK ({label}, loan=true) 64/64 EXACT END-TO-END ROUND-TRIP PASS (max_q<=624, phase=0, anc=0, bits=0)!");
    }
    OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
}

/// Fast Wave-3 standalone `t_final_3h` 64/64 ALL-REGIME cert + mutant + `f6 x alt` 4W `c20` A/B!
#[test]
#[ignore]
fn test_wave3_tfinal_and_f6alt() {
    let p_secp = secp256k1().modulus;
    let p_k127 = sym128_k127_params_625();
    let t_fin_lanes = p_k127.t_reg(128);

    // 1. Standalone `t_final_3h` + mutant:
    let mut tf_rows = Vec::new();
    {
        let mut s = |r| tf_rows.push(r);
        let mut e = Emit::streaming(&mut s, 625);
        emit_t_final_sym128_3h(&mut e, &p_k127.r_lanes[..128], &p_k127.v_lanes, &t_fin_lanes, H3_LANES_625, &p_k127.p_lanes, SYM128_TFINAL_T0_BIT);
    }
    let mut tf_mut_rows = Vec::new();
    {
        let mut s = |r| tf_mut_rows.push(r);
        let mut e = Emit::streaming(&mut s, 625);
        emit_t_final_sym128_3h_ex(&mut e, &p_k127.r_lanes[..128], &p_k127.v_lanes, &t_fin_lanes, H3_LANES_625, &p_k127.p_lanes, SYM128_TFINAL_T0_BIT, true);
    }
    let (tfo, tfc, tfh, tfq) = row_stats(&tf_rows);
    assert!(tfq <= 624, "wave3 t_final_3h max_q={tfq} > 624!");
    let (tfpo, tfpt, tfph, tfpq) = run_post_width(&tf_rows, 625);
    assert!(tfpq <= 624, "wave3 t_final_3h post max_q={tfpq} > 624!");
    eprintln!("[M] WAVE3 Q625 t_final_3h | raw={tfo} ({tfc}ccx {tfh}hmr mq={tfq}) | post={tfpo} ({tfpt}T {tfph}hmr mq={tfpq})");

    let mut xof_in = xof_seeded(b"q625-tfinal-3h-stress");
    let mut r_arr = [U256::ZERO; 64];
    let mut v_arr = [U256::ZERO; 64];
    let mut t_arr = [U256::ZERO; 64];
    let mut idx = 0usize;
    let (mut c_sh0_ge, mut c_sh0_lt, mut c_sh1, mut c_sh2) = (0usize, 0, 0, 0);
    let (mut c_e0, mut c_e1, mut c_e25, mut c_e6p) = (0usize, 0, 0, 0);
    while idx < 64 {
        let mut b = [0u8; 32];
        xof_in.read(&mut b);
        let u = U256::from_le_bytes(b);
        if u == U256::ZERO || u >= p_secp { continue; }
        let (rv, vv, tv, _) = half_gcd_to_rlim(u, p_secp, 128);
        if rv == U256::ZERO || vv == U256::ZERO || tv == U256::ZERO { continue; }
        let bl = vv.bit_len();
        if bl < 100 || bl > 128 { continue; }
        let sh = 128 - bl;
        let tz = vv.trailing_zeros();
        let need_e = (c_e1 < 10 && tz == 1) || (c_e25 < 10 && (2..=5).contains(&tz)) || (c_e6p < 8 && tz >= 6);
        let need_sh = (c_sh0_ge < 10 && sh == 0 && rv >= vv) || (c_sh0_lt < 10 && sh == 0 && rv < vv) || (c_sh1 < 10 && sh == 1) || (c_sh2 < 10 && sh >= 2);
        if (idx < 48 && !need_e && !need_sh) || (idx >= 56 && c_e6p < 8 && tz < 6) { continue; }
        r_arr[idx] = rv; v_arr[idx] = vv; t_arr[idx] = tv;
        if sh == 0 && rv >= vv { c_sh0_ge += 1; } else if sh == 0 { c_sh0_lt += 1; } else if sh == 1 { c_sh1 += 1; } else { c_sh2 += 1; }
        if tz == 0 { c_e0 += 1; } else if tz == 1 { c_e1 += 1; } else if tz <= 5 { c_e25 += 1; } else { c_e6p += 1; }
        idx += 1;
    }
    let mut xof_p = xof_seeded(b"q625-tfinal-3h-dirty-p");
    let mut init_p_ref = vec![0u64; 625];
    for q in 256..493usize {
        let mut b = [0u8; 8]; xof_p.read(&mut b); init_p_ref[q] = u64::from_le_bytes(b);
    }
    let run_tf = |rows: &[Row]| -> (u64, [U256; 64], [U256; 64], [U256; 64], Vec<u64>, [u64; 3], Vec<u64>) {
        let mut xof = xof_seeded(b"q625-tfinal-3h-sim");
        let mut sim = Simulator::new(625, 65536, &mut xof);
        sim.bits[768] = !0u64;
        for q in 256..493usize { sim.qubits[q] = init_p_ref[q]; }
        pack_u256(&r_arr, &p_k127.r_lanes[..128], &mut sim.qubits);
        pack_u256(&v_arr, &p_k127.v_lanes, &mut sim.qubits);
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim, &mut st, rows);
        sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);
        let gr = unpack_u256(&p_k127.r_lanes[..128], &sim.qubits);
        let gv = unpack_u256(&p_k127.v_lanes, &sim.qubits);
        let gt = unpack_u256(&t_fin_lanes, &sim.qubits);
        let end_p: Vec<u64> = (256..493usize).map(|q| sim.qubits[q]).collect();
        let end_h = [sim.qubits[H3_LANES_625[0] as usize], sim.qubits[H3_LANES_625[1] as usize], sim.qubits[H3_LANES_625[2] as usize]];
        let bits_end: Vec<u64> = (62552..=63999).map(|b| sim.bits[b]).collect();
        (sim.phase, gr, gv, gt, end_p, end_h, bits_end)
    };
    let (ph, gr, gv, gt, end_p, end_h, bits_end) = run_tf(&tf_rows);
    assert_eq!(ph, 0, "wave3 t_final_3h phase leak: {ph:#x}");
    assert_eq!(end_p, &init_p_ref[256..493], "wave3 t_final_3h dirty passenger corrupted!");
    assert!(end_h.iter().all(|&v| v == 0), "wave3 t_final_3h clean helper dirty: {end_h:?}");
    assert!(bits_end.iter().all(|&v| v == 0), "wave3 t_final_3h classical bit leak!");
    for s in 0..64 {
        assert_eq!(gr[s], r_arr[s], "wave3 t_final_3h r mismatch shot {s}");
        assert_eq!(gv[s], v_arr[s], "wave3 t_final_3h v mismatch shot {s}");
        assert_eq!(gt[s], t_arr[s], "wave3 t_final_3h t_out mismatch shot {s}");
    }
    let (ph_mut, _, _, gt_mut, _, _, _) = run_tf(&tf_mut_rows);
    assert_eq!(gt_mut, t_arr, "wave3 t_final_3h mutant should preserve classical output");
    assert_ne!(ph_mut, 0, "wave3 t_final_3h mutant NOT caught!");
    eprintln!("[M] WAVE3 Q625 t_final_3h STANDALONE 64/64 PASS (e0={c_e0} e1={c_e1} e2..5={c_e25} e6+={c_e6p}, mutant={ph_mut:#x} CAUGHT)!");

    // 2. Exact `f6T_altT` 4W `c20` total (verified #1 ops winner in 0057):
    OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    let cfg = WalkConfig::n256_q626_c20_k123();
    for &(label, f6, alt) in &[("f6T_altT", true, true)] {
        super::walkpair_k5::set_tail_opts(true, true, true, f6, true, alt);
        let mut w1 = Vec::new();
        { let mut s = |r| w1.push(r); let mut e = Emit::streaming(&mut s, 625); emit_w1_sym128_walk_625(&mut e, cfg); }
        let mut w2 = Vec::new();
        { let mut s = |r| w2.push(r); let mut e = Emit::streaming(&mut s, 625); emit_w2_sym128_full_core_625(&mut e, cfg); }
        let (w1po, w1pt, _, w1pq) = run_post_width(&w1, 625);
        let (w2po, w2pt, _, w2pq) = run_post_width(&w2, 625);
        assert!(w1pq <= 624 && w2pq <= 624);
        eprintln!(
            "[M] WAVE3 4W_AB {label} | W1 raw={} post={} | W2+tf raw={} post={} | 4W_post={} (4W_T={})",
            w1.len(), w1po, w2.len(), w2po, 2 * (w1po + w2po), 2 * (w1pt + w2pt)
        );
    }
    super::walkpair_k5::set_tail_opts(true, true, true, true, true, true);
    OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
}
