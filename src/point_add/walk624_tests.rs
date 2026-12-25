//! Phase-1 `Q = 624` (`max_q <= 623`) walk prototype verification & exact `POST624` benchmark suite:
//!   1. `test_case123_0h_n16_exhaustive`: zero-clean-helper `case123_0h` exactness across ALL
//!      `a_val in 0..7`, `b_val in 1..7`, `(always_add, sign_cleanup) in {(F,F), (F,T), (T,F)}`,
//!      `en_outer in {0, 1}`, both-even & `ctz >= ctz_cap` identities, random nonzero dirty `p_lanes`,
//!      `phase == 0`, `hmr == 0`, ZERO clean helpers allocated!
//!   2. `test_case123_0h_n256_cert_and_bench`: `64/64` all-regime secp256k1 (`N = 256`, `m_x = 130`)
//!      verification (all 3 modes!) + exact `[M]` RAW & `POST624` ops/T cost at `ctz_cap = 16, 18, 20`
//!      vs `Q = 625` `f_eff = 2`!

use super::post_pass;
use super::walkpair_k5::{
    case123_0h, case123_replace_ex_cap, emit_compute_t_hat_k127_2h, emit_t_final_sym128_2h,
    emit_t_final_sym128_2h_ex, emit_uncompute_t_hat_k127_2h, emit_w1_k127_2h,
    emit_w1_sym128_walk_624, emit_w2_k127_2h, emit_w2_k127_2h_ex, emit_w2_sym128_full_core_624,
    emit_w2_sym128_walk_body_624, sym128_body_params_624, sym128_k127_params_624,
    sym128_k127_params_625, Emit, WalkConfig, WalkParams, H2_LANES_624, OPT_OUTER_CTRL_LOAN,
    SIG_LANE_624, SYM128_TFINAL_T0_BIT, V_LANES_E19_624, WALK_MBU_SCRATCH_BIT,
};
use super::{row_to_op, Row, NONE};
use crate::circuit::OperationType;
use alloy_primitives::U256;
use quantum_ecc::eval_stream::secp256k1;
use quantum_ecc::sim::{SimExecState, Simulator};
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
    let mut processed: Vec<Vec<Row>> = Vec::with_capacity(chunks.len());
    let mut idx = 0usize;
    while idx < chunks.len() {
        let end = (idx + 8).min(chunks.len());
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

fn pack_u64(vals: &[u64; 64], lanes: &[u16], dst: &mut [u64]) {
    for (j, &q) in lanes.iter().enumerate() {
        let mut m = 0u64;
        for s in 0..64 {
            if ((vals[s] >> j) & 1) != 0 {
                m |= 1u64 << s;
            }
        }
        dst[q as usize] = m;
    }
}

fn unpack_u64(lanes: &[u16], src: &[u64]) -> [u64; 64] {
    let mut out = [0u64; 64];
    for (j, &q) in lanes.iter().enumerate() {
        let m = src[q as usize];
        for s in 0..64 {
            if ((m >> s) & 1) != 0 {
                out[s] |= 1u64 << j;
            }
        }
    }
    out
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

fn modinv_pow2_u64(a: u64, bits: usize) -> u64 {
    assert!(a & 1 == 1);
    let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
    let mut inv = 1u64;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(inv))) & mask;
    }
    inv & mask
}

fn modinv_pow2_u256(a: U256, bits: usize) -> U256 {
    assert!(a.bit(0));
    let mask = if bits == 256 {
        U256::MAX
    } else {
        (U256::from(1u64) << bits) - U256::from(1u64)
    };
    let mut inv = U256::from(1u64);
    for _ in 0..8 {
        let two = U256::from(2u64);
        inv = inv.wrapping_mul(two.wrapping_sub(a.wrapping_mul(inv))) & mask;
    }
    inv & mask
}

fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

fn rand_u256_bits(rng: &mut u64, bits: usize) -> U256 {
    let mut limbs = [0u64; 4];
    for limb in &mut limbs {
        *limb = splitmix64(rng);
    }
    let v = U256::from_limbs(limbs);
    if bits >= 256 {
        v
    } else {
        v & ((U256::from(1u64) << bits) - U256::from(1u64))
    }
}

#[test]
fn test_case123_0h_n16_exhaustive() {
    let p = WalkParams::n16();
    let p_val: i128 = 65521;
    // Register layout with LITERALLY ZERO clean helpers:
    //   x_reg = 0..m_x, a_reg = 10..17, b_reg = 17..24, en_outer = 24, dirty = 25..45 (20 dirty qubits!)
    let a_reg: Vec<u16> = (10..17).collect();
    let b_reg: Vec<u16> = (17..24).collect();
    let en_outer: u16 = 24;
    let dirty: Vec<u16> = (25..45).collect();
    let width = 45usize;
    let ctz_cap = 7usize;

    let mut rng = 0x624_0016_cafe_babeu64;
    let mut total_shots = 0usize;

    for &(always_add, sign_cleanup) in &[(false, false), (false, true), (true, false)] {
        for &m_x in &[9usize, 10usize] {
            let x_reg: Vec<u16> = (0..m_x as u16).collect();
            let mask_x = (1u64 << m_x) - 1;
            let mut em = Emit::buffered(width);
            case123_0h(
                &mut em,
                &p,
                &[en_outer],
                &x_reg,
                &a_reg,
                &b_reg,
                &dirty,
                sign_cleanup,
                always_add,
                ctz_cap,
            );
            let rows = em.into_rows();
            let (raw_ops, raw_ccx, raw_hmr, mq) = row_stats(&rows);
            assert_eq!(raw_hmr, 0, "case123_0h must emit 0 Hmr");
            assert!(
                (mq as usize) < width,
                "case123_0h exceeded allocated zero-helper width: mq={} >= {}",
                mq,
                width
            );

            // Pack 4 batches x 64 shots = 256 shots per (mode, m_x), covering every a_val/b_val + signed/unsigned + edges!
            for batch in 0..4usize {
                let mut x_in = [0u64; 64];
                let mut a_in = [0u64; 64];
                let mut b_in = [0u64; 64];
                let mut d_in = [0u64; 64];
                let mut exp_x = [0u64; 64];
                let mut en_m = 0u64;

                for s in 0..64usize {
                    d_in[s] = splitmix64(&mut rng) & ((1u64 << dirty.len()) - 1);
                    let (en_v, av, bv, xv, ev) = if s < 28 {
                        // Branch 1: ALL a_val in 0..7 (4x each)
                        let a_val = s % ctz_cap;
                        let en_v = s < 24;
                        let a_odd = ((splitmix64(&mut rng) & ((1u64 << (7 - a_val)) - 1)) | 1)
                            & ((1u64 << (7 - a_val)) - 1);
                        let av = a_odd << a_val;
                        let bv = (splitmix64(&mut rng) & 0x7f) | 1;
                        let x_hi = splitmix64(&mut rng) & ((1u64 << (m_x - a_val)) - 1);
                        let x_lo = if a_val == 0 {
                            0
                        } else {
                            let mask_a = (1u64 << a_val) - 1;
                            let inv_b = modinv_pow2_u64(bv, a_val);
                            let rhs = if always_add {
                                p.c_p & mask_a
                            } else {
                                0u64.wrapping_sub(p.c_p) & mask_a
                            };
                            rhs.wrapping_mul(inv_b) & mask_a
                        };
                        let xv = (x_lo | (x_hi << a_val)) & mask_x;
                        let num: i128 = if always_add {
                            p_val + (bv as i128) * (xv as i128)
                        } else {
                            p_val - (bv as i128) * (xv as i128)
                        };
                        assert_eq!(num & ((1i128 << a_val) - 1), 0);
                        let q = (num >> a_val).rem_euclid(1i128 << m_x) as u64;
                        let y_exp = q.wrapping_mul(modinv_pow2_u64(a_odd, m_x)) & mask_x;
                        (en_v, av, bv, xv, if en_v { y_exp } else { xv })
                    } else if s < 52 {
                        // Branch 2: ALL b_val in 1..7 (4x each, including negative Y when sign_cleanup=true!)
                        let b_val = 1 + ((s - 28) % (ctz_cap - 1));
                        let en_v = s < 48;
                        let b_odd = ((splitmix64(&mut rng) & ((1u64 << (7 - b_val)) - 1)) | 1)
                            & ((1u64 << (7 - b_val)) - 1);
                        let bv = b_odd << b_val;
                        let av = (splitmix64(&mut rng) & 0x7f) | 1;
                        let mask_b = (1u64 << b_val) - 1;
                        let inv_a = modinv_pow2_u64(av, b_val);
                        let rhs = 0u64.wrapping_sub(p.c_p) & mask_b;
                        let y_lo = rhs.wrapping_mul(inv_a) & mask_b;
                        let mut y_hi = splitmix64(&mut rng) & ((1u64 << (m_x - b_val)) - 1);
                        // Force both positive (MSB=0) and negative (MSB=1) Y when sign_cleanup=true:
                        if sign_cleanup {
                            let sign_bit_pos = m_x - 1 - b_val;
                            if (s & 1) == 1 {
                                y_hi |= 1u64 << sign_bit_pos;
                            } else {
                                y_hi &= !(1u64 << sign_bit_pos);
                            }
                        }
                        let y_2s = (y_lo | (y_hi << b_val)) & mask_x;
                        let y_signed: i128 = if sign_cleanup && ((y_2s >> (m_x - 1)) & 1) == 1 {
                            (y_2s as i128) - (1i128 << m_x)
                        } else {
                            y_2s as i128
                        };
                        let num: i128 = if always_add {
                            -p_val + (av as i128) * y_signed
                        } else {
                            p_val - (av as i128) * y_signed
                        };
                        assert_eq!(num & ((1i128 << b_val) - 1), 0);
                        let q = (num >> b_val).rem_euclid(1i128 << m_x) as u64;
                        let xv = q.wrapping_mul(modinv_pow2_u64(b_odd, m_x)) & mask_x;
                        (en_v, av, bv, xv, if en_v { y_2s } else { xv })
                    } else if s < 56 {
                        // Both even -> identity
                        let xv = splitmix64(&mut rng) & mask_x;
                        let av = splitmix64(&mut rng) & 0x7e;
                        let bv = splitmix64(&mut rng) & 0x7e;
                        (true, av, bv, xv, xv)
                    } else if s < 60 {
                        // ctz >= ctz_cap -> identity
                        let xv = splitmix64(&mut rng) & mask_x;
                        if (s & 1) == 0 {
                            (true, 0, (splitmix64(&mut rng) & 0x7f) | 1, xv, xv)
                        } else {
                            (true, (splitmix64(&mut rng) & 0x7f) | 1, 0, xv, xv)
                        }
                    } else {
                        // en = 0 on arbitrary non-divisible input -> identity
                        let xv = splitmix64(&mut rng) & mask_x;
                        let av = splitmix64(&mut rng) & 0x7f;
                        let bv = splitmix64(&mut rng) & 0x7f;
                        (false, av, bv, xv, xv)
                    };
                    if en_v {
                        en_m |= 1u64 << s;
                    }
                    a_in[s] = av;
                    b_in[s] = bv;
                    x_in[s] = xv;
                    exp_x[s] = ev;
                }

                let mut xof = xof_seeded(b"q624-case123-0h-n16");
                let mut sim = Simulator::new(width, 16, &mut xof);
                sim.qubits[en_outer as usize] = en_m;
                pack_u64(&x_in, &x_reg, &mut sim.qubits);
                pack_u64(&a_in, &a_reg, &mut sim.qubits);
                pack_u64(&b_in, &b_reg, &mut sim.qubits);
                pack_u64(&d_in, &dirty, &mut sim.qubits);

                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &rows);

                let got_x = unpack_u64(&x_reg, &sim.qubits);
                let got_a = unpack_u64(&a_reg, &sim.qubits);
                let got_b = unpack_u64(&b_reg, &sim.qubits);
                let got_d = unpack_u64(&dirty, &sim.qubits);
                assert_eq!(sim.phase, 0, "N16 nonzero phase add={} sc={} m_x={} batch={}", always_add, sign_cleanup, m_x, batch);
                assert_eq!(sim.qubits[en_outer as usize], en_m, "N16 en corrupted");
                for s in 0..64 {
                    assert_eq!(
                        got_x[s], exp_x[s],
                        "N16 x mismatch add={} sc={} m_x={} batch={} s={} a={:#x} b={:#x} x_in={:#x}",
                        always_add, sign_cleanup, m_x, batch, s, a_in[s], b_in[s], x_in[s]
                    );
                    assert_eq!(got_a[s], a_in[s], "N16 a corrupted s={}", s);
                    assert_eq!(got_b[s], b_in[s], "N16 b corrupted s={}", s);
                    assert_eq!(got_d[s], d_in[s], "N16 dirty corrupted s={}", s);
                }
                total_shots += 64;
            }

            println!(
                "[N16 case123_0h] add={} sc={} m_x={} raw_ops={} raw_ccx={} mq={}",
                always_add, sign_cleanup, m_x, raw_ops, raw_ccx, mq
            );
        }
    }
    println!("CASE123_0H_N16_EXHAUSTIVE_PASS total_shots={}", total_shots);
}

#[test]
fn test_case123_0h_n256_cert_and_bench() {
    OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    let p = sym128_k127_params_625();
    let p_secp = secp256k1().modulus;

    // Exact Q=624 k=127 W1 Call-1 geometry with ZERO clean helpers (ALL qubits <= 623!):
    let r_reg: Vec<u16> = (0..129).collect();
    let x_reg_130: Vec<u16> = {
        let mut v = r_reg.clone();
        v.push(500);
        v
    };
    let a_reg: Vec<u16> = {
        let mut v: Vec<u16> = (493..499).collect();
        v.extend(503..624);
        assert_eq!(v.len(), 127);
        v
    };
    let b_reg: Vec<u16> = {
        let mut v: Vec<u16> = (129..256).collect();
        v.push(501);
        assert_eq!(v.len(), 128);
        v
    };
    let en_outer: u16 = 499;
    let dirty: Vec<u16> = (256..493).collect();
    assert_eq!(dirty.len(), 237);

    // 1. Exact [M] RAW & POST624 benchmark across ctz_cap = 16, 18, 20 vs Q=625 f_eff=2:
    for &ctz_cap in &[16usize, 18usize, 20usize] {
        let mut em = Emit::buffered(624);
        case123_0h(&mut em, &p, &[en_outer], &x_reg_130, &a_reg, &b_reg, &dirty, true, false, ctz_cap);
        let rows = em.into_rows();
        let (raw_ops, raw_ccx, raw_hmr, raw_mq) = row_stats(&rows);
        assert_eq!(raw_hmr, 0);
        assert!(raw_mq <= 623, "case123_0h exceeded max_q=623: {}", raw_mq);
        let (post_ops, post_t, post_hmr, post_mq) = run_post_width(&rows, 624);
        assert_eq!(post_hmr, 0);
        assert!(post_mq <= 623, "post624 exceeded max_q=623: {}", post_mq);
        println!(
            "[BENCH N256 case123_0h] ctz_cap={} RAW_ops={} RAW_ccx={} POST624_ops={} POST624_T={} mq={}",
            ctz_cap, raw_ops, raw_ccx, post_ops, post_t, post_mq
        );

        let mut em625 = Emit::buffered(625);
        case123_replace_ex_cap(
            &mut em625,
            &p,
            &[en_outer],
            &x_reg_130,
            &a_reg,
            &b_reg,
            &[624],
            &dirty,
            true,
            None,
            ctz_cap,
        );
        let rows625 = em625.into_rows();
        let (r625_ops, r625_ccx, _, _) = row_stats(&rows625);
        let (p625_ops, p625_t, _, _) = run_post_width(&rows625, 625);
        println!(
            "[BENCH N256 Q625_f2  ] ctz_cap={} RAW_ops={} RAW_ccx={} POST625_ops={} POST625_T={} | dPOST_ops={:+} dPOST_T={:+}",
            ctz_cap,
            r625_ops,
            r625_ccx,
            p625_ops,
            p625_t,
            post_ops as isize - p625_ops as isize,
            post_t as isize - p625_t as isize
        );
    }

    // 2. Full 64/64 all-regime N=256 simulation cert across ALL 3 modes at ctz_cap=18!
    let ctz_cap = 18usize;
    let m_x = 130usize;
    let mask_x = (U256::from(1u64) << m_x) - U256::from(1u64);
    let mut rng = 0x624_0256_dead_beefu64;

    for &(always_add, sign_cleanup) in &[(false, false), (false, true), (true, false)] {
        let mut em = Emit::buffered(624);
        case123_0h(
            &mut em,
            &p,
            &[en_outer],
            &x_reg_130,
            &a_reg,
            &b_reg,
            &dirty,
            sign_cleanup,
            always_add,
            ctz_cap,
        );
        let rows = em.into_rows();
        let (_, _, raw_hmr, raw_mq) = row_stats(&rows);
        assert_eq!(raw_hmr, 0);
        assert!(raw_mq <= 623);

        let mut x_in = [U256::ZERO; 64];
        let mut a_in = [U256::ZERO; 64];
        let mut b_in = [U256::ZERO; 64];
        let mut d_in = [U256::ZERO; 64];
        let mut exp_x = [U256::ZERO; 64];
        let mut en_m = 0u64;

        for shot in 0..64usize {
            d_in[shot] = rand_u256_bits(&mut rng, dirty.len());
            let (en_v, a_v, b_v, xv, ev) = if shot < 36 {
                // Branch 1: EVERY a_val in 0..18 covered 2x!
                let a_val = shot % ctz_cap;
                let en_v = shot != 35;
                let a_odd = rand_u256_bits(&mut rng, 127 - a_val) | U256::from(1u64);
                let a_v = a_odd << a_val;
                let b_v = rand_u256_bits(&mut rng, 128) | U256::from(1u64);
                let x_hi = rand_u256_bits(&mut rng, m_x - a_val);
                let x_lo = if a_val == 0 {
                    U256::ZERO
                } else {
                    let mask_a = (U256::from(1u64) << a_val) - U256::from(1u64);
                    let inv_b = modinv_pow2_u256(b_v, a_val);
                    let rhs = if always_add {
                        U256::ZERO.wrapping_sub(p_secp) & mask_a
                    } else {
                        p_secp & mask_a
                    };
                    rhs.wrapping_mul(inv_b) & mask_a
                };
                let xv = (x_lo | (x_hi << a_val)) & mask_x;
                let mod_tot = (U256::from(1u64) << (m_x + a_val)) - U256::from(1u64);
                let prod = b_v.wrapping_mul(xv) & mod_tot;
                let num = if always_add {
                    p_secp.wrapping_add(prod) & mod_tot
                } else {
                    p_secp.wrapping_sub(prod) & mod_tot
                };
                assert_eq!(num & ((U256::from(1u64) << a_val) - U256::from(1u64)), U256::ZERO);
                let q = (num >> a_val) & mask_x;
                let y_exp = q.wrapping_mul(modinv_pow2_u256(a_odd, m_x)) & mask_x;
                (en_v, a_v, b_v, xv, if en_v { y_exp } else { xv })
            } else if shot < 58 {
                // Branch 2: EVERY b_val in 1..18 covered (both positive & negative Y when sign_cleanup=true!)
                let b_val = 1 + ((shot - 36) % (ctz_cap - 1));
                let en_v = shot != 57;
                let b_odd = rand_u256_bits(&mut rng, 128 - b_val) | U256::from(1u64);
                let b_v = b_odd << b_val;
                let a_v = rand_u256_bits(&mut rng, 127) | U256::from(1u64);
                let mut y_hi = rand_u256_bits(&mut rng, m_x - b_val);
                if sign_cleanup {
                    let sbit = m_x - 1 - b_val;
                    y_hi.set_bit(sbit, (shot & 1) == 1);
                }
                let mask_b = (U256::from(1u64) << b_val) - U256::from(1u64);
                let inv_a = modinv_pow2_u256(a_v, b_val);
                let y_lo = (p_secp & mask_b).wrapping_mul(inv_a) & mask_b;
                let y_2s = (y_lo | (y_hi << b_val)) & mask_x;
                let mod_tot = (U256::from(1u64) << (m_x + b_val)) - U256::from(1u64);
                // Sign-extend y_2s to `m_x + b_val` bits when sign_cleanup && MSB==1!
                let y_ext = if sign_cleanup && y_2s.bit(m_x - 1) {
                    y_2s | (mod_tot & !mask_x)
                } else {
                    y_2s
                };
                let prod = a_v.wrapping_mul(y_ext) & mod_tot;
                let num = if always_add {
                    prod.wrapping_sub(p_secp) & mod_tot
                } else {
                    p_secp.wrapping_sub(prod) & mod_tot
                };
                assert_eq!(num & mask_b, U256::ZERO);
                let q = (num >> b_val) & mask_x;
                let xv = q.wrapping_mul(modinv_pow2_u256(b_odd, m_x)) & mask_x;
                (en_v, a_v, b_v, xv, if en_v { y_2s } else { xv })
            } else if shot < 60 {
                let a_v = rand_u256_bits(&mut rng, 127) & !U256::from(1u64);
                let b_v = rand_u256_bits(&mut rng, 128) & !U256::from(1u64);
                let xv = rand_u256_bits(&mut rng, m_x);
                (true, a_v, b_v, xv, xv)
            } else if shot < 62 {
                let a_v = rand_u256_bits(&mut rng, 127 - ctz_cap) << ctz_cap;
                let b_v = rand_u256_bits(&mut rng, 128) | U256::from(1u64);
                let xv = rand_u256_bits(&mut rng, m_x);
                (true, a_v, b_v, xv, xv)
            } else {
                let a_v = rand_u256_bits(&mut rng, 127);
                let b_v = rand_u256_bits(&mut rng, 128);
                let xv = rand_u256_bits(&mut rng, m_x);
                (false, a_v, b_v, xv, xv)
            };

            if en_v {
                en_m |= 1u64 << shot;
            }
            a_in[shot] = a_v;
            b_in[shot] = b_v;
            x_in[shot] = xv;
            exp_x[shot] = ev;
        }

        let mut xof = xof_seeded(b"q624-case123-0h-n256");
        let mut sim = Simulator::new(624, 64, &mut xof);
        sim.qubits[en_outer as usize] = en_m;
        pack_u256(&x_in, &x_reg_130, &mut sim.qubits);
        pack_u256(&a_in, &a_reg, &mut sim.qubits);
        pack_u256(&b_in, &b_reg, &mut sim.qubits);
        pack_u256(&d_in, &dirty, &mut sim.qubits);

        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &rows);

        let got_x = unpack_u256(&x_reg_130, &sim.qubits);
        let got_a = unpack_u256(&a_reg, &sim.qubits);
        let got_b = unpack_u256(&b_reg, &sim.qubits);
        let got_d = unpack_u256(&dirty, &sim.qubits);
        assert_eq!(sim.phase, 0, "N256 phase nonzero add={} sc={}", always_add, sign_cleanup);
        assert_eq!(sim.qubits[en_outer as usize], en_m, "N256 en corrupted");
        for shot in 0..64 {
            assert_eq!(got_x[shot], exp_x[shot], "N256 x mismatch add={} sc={} shot={}", always_add, sign_cleanup, shot);
            assert_eq!(got_a[shot], a_in[shot], "N256 a corrupted shot={}", shot);
            assert_eq!(got_b[shot], b_in[shot], "N256 b corrupted shot={}", shot);
            assert_eq!(got_d[shot], d_in[shot], "N256 dirty corrupted shot={}", shot);
        }
        println!(
            "CASE123_0H_N256_64_64_PASS always_add={} sign_cleanup={} ctz_cap={} max_q={}",
            always_add, sign_cleanup, ctz_cap, raw_mq
        );
    }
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
    (r_cur, v_cur, v_prev, sig)
}

fn build_k127_stress_64(p_k127: &WalkParams, d127: usize) -> Vec<U256> {
    let p_secp = secp256k1().modulus;
    let mut xof_in = xof_seeded(b"q624-k127-2h-stress-inputs");
    let mut stress_u = Vec::with_capacity(64);
    let (mut cnt_f0, mut cnt_d0, mut cnt_d15, mut cnt_d6p, mut cnt_ov, mut cnt_sb, mut cnt_f2) = (0, 0, 0, 0, 0, 0, 0);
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
        let (r_old, v_old, t_old, _) = half_gcd_to_rlim(u, p_secp, 129);
        if !r_old.bit(128) {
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
            if d == 0 {
                cnt_d0 += 1;
            } else if d <= 5 {
                cnt_d15 += 1;
            } else {
                cnt_d6p += 1;
            }
            if is_ov {
                cnt_ov += 1;
            }
            if is_sb {
                cnt_sb += 1;
            }
            if is_f2 {
                cnt_f2 += 1;
            }
            stress_u.push(u);
        }
    }
    println!(
        "[M] Q624 k=127(2h) 64-shot stress mix (tries={tries}): f1=0:{cnt_f0} d=0:{cnt_d0} d=1..5:{cnt_d15} d>=6:{cnt_d6p} ov_t:{cnt_ov} s_bit:{cnt_sb} fire2:{cnt_f2}"
    );
    assert!(cnt_f0 >= 4 && cnt_d0 >= 4 && cnt_d15 >= 4 && cnt_d6p >= 4 && cnt_ov >= 4 && cnt_sb >= 4 && cnt_f2 >= 4);
    stress_u
}

#[test]
fn test_t_hat_k127_2h_rt_and_mutant() {
    let p_secp = secp256k1().modulus;
    let p_k127 = sym128_k127_params_624();
    let d127 = 20usize;
    let stress_u = build_k127_stress_64(&p_k127, d127);

    let mut fwd = Vec::new();
    {
        let mut s = |r| fwd.push(r);
        let mut e = Emit::streaming(&mut s, 624);
        emit_compute_t_hat_k127_2h(&mut e, &p_k127, d127, false);
    }
    let mut rev = Vec::new();
    {
        let mut s = |r| rev.push(r);
        let mut e = Emit::streaming(&mut s, 624);
        emit_uncompute_t_hat_k127_2h(&mut e, &p_k127, d127, false);
    }
    let mut rev_mut = Vec::new();
    {
        let mut s = |r| rev_mut.push(r);
        let mut e = Emit::streaming(&mut s, 624);
        emit_uncompute_t_hat_k127_2h(&mut e, &p_k127, d127, true);
    }
    let (fo, fc, fh, fq) = row_stats(&fwd);
    let (ro, rc, rh, rq) = row_stats(&rev);
    assert!(fq <= 623 && rq <= 623, "T_hat_2h exceeded max_q=623: fwd={fq} rev={rq}");
    println!("[M] T_hat_k127_2h (d={d127}): fwd={fo} ({fc}ccx {fh}hmr mq={fq}) rev={ro} ({rc}ccx {rh}hmr mq={rq})");

    let (_, ws) = gen_64_inputs(b"q624-that-2h-ws");
    let mut r_in = [U256::ZERO; 64];
    let mut v_in = [U256::ZERO; 64];
    let mut t_in = [U256::ZERO; 64];
    let mut exp_that = [U256::ZERO; 64];
    let mut exp_ov_m = 0u64;
    let mut sig_m = 0u64;
    for s in 0..64 {
        let (r0, v0, t0, sg0) = half_gcd_to_rlim(stress_u[s], p_secp, 129);
        r_in[s] = r0;
        v_in[s] = v0;
        t_in[s] = t0;
        if sg0 {
            sig_m |= 1u64 << s;
        }
        if r0.bit(128) {
            let j = v0.bit_len();
            let d = 127 - j;
            let w = d + 4;
            let sr = 129 - w;
            let st = j - w;
            let sh_q = w - 3;
            let p_hi = p_k127.p_shr_u128(sr + st + sh_q);
            let r_hi: u128 = (r0 >> sr).to();
            let t_lo: u128 = (v0 >> st).to();
            let t_hi: u128 = (t0 >> st).to();
            let q_hi = p_hi / r_hi;
            let t_top = t_hi >> sh_q;
            let mut rem = q_hi.wrapping_sub(t_top) & ((1u128 << w) - 1);
            let mut q_hat = 0u128;
            if rem >= t_lo {
                q_hat |= 1u128 << (d + 1);
                rem -= t_lo;
            }
            for bit_s in (0..=d).rev() {
                let win = (rem << 1) | (((t_hi >> bit_s) & 1) ^ 1);
                if win >= t_lo {
                    q_hat |= 1u128 << bit_s;
                    rem = win - t_lo;
                } else {
                    rem = win;
                }
            }
            let th = t0 + U256::from(q_hat) * v0;
            exp_that[s] = th & ((U256::from(1u64) << 128) - U256::from(1u64));
            if th.bit(128) {
                exp_ov_m |= 1u64 << s;
            }
        } else {
            exp_that[s] = t0;
        }
    }

    let run = |rev_rows: &[Row]| -> (u64, Vec<u64>, Vec<u64>, Vec<u64>) {
        let mut xof = xof_seeded(b"q624-that-2h-sim");
        let mut sim = Simulator::new(624, 65536, &mut xof);
        pack_u256(&r_in, &(0..129u16).collect::<Vec<_>>(), &mut sim.qubits);
        pack_u256(&t_in, &p_k127.t_reg(127), &mut sim.qubits);
        pack_u256(&v_in, &p_k127.v_lanes[..127], &mut sim.qubits);
        pack_u256(&ws, &p_k127.p_lanes, &mut sim.qubits);
        sim.qubits[SIG_LANE_624 as usize] = sig_m;
        let init_q = sim.qubits.clone();

        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &fwd);
        let mut t_ext_lanes = p_k127.t_reg(127);
        t_ext_lanes.push(p_k127.v_lanes[127]);
        let got_that = unpack_u256(&t_ext_lanes, &sim.qubits);
        for s in 0..64 {
            assert_eq!(got_that[s], exp_that[s], "T_hat_2h fwd mismatch shot={s}");
        }
        assert_eq!(sim.qubits[H2_LANES_624[0] as usize], 0, "T_hat_2h fwd h0 dirty!");
        assert_eq!(sim.qubits[H2_LANES_624[1] as usize], 0, "T_hat_2h fwd h1 dirty!");

        // Inject `ov_t` into `h1` (`T_hat_raw` entry contract for `emit_uncompute_t_hat_k127_2h`):
        sim.qubits[H2_LANES_624[1] as usize] = exp_ov_m;
        sim_rows(&mut sim, &mut st, rev_rows);
        (sim.phase, sim.qubits, init_q, sim.bits)
    };

    let (ph, q_out, init_q, bits) = run(&rev);
    assert_eq!(ph, 0, "T_hat_2h RT phase leak: {ph:#x}");
    assert_eq!(q_out, init_q, "T_hat_2h RT qubit mismatch!");
    for b in 62552..=63999 {
        assert_eq!(bits[b], 0, "T_hat_2h RT bit {b} leak!");
    }
    let (ph_m, _, _, _) = run(&rev_mut);
    assert_ne!(ph_m, 0, "T_hat_2h mutant_drop_ov_repay was NOT caught!");
    println!("T_HAT_K127_2H_64_64_AND_MUTANT_PASS (max_q<=623, mutant_ph={ph_m:#x})");
}

#[test]
fn test_k127_2h_624_cert_and_coupled() {
    OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    let p_secp = secp256k1().modulus;
    let p_body = sym128_body_params_624();
    let p_k127 = sym128_k127_params_624();
    let cfg_c20 = WalkConfig::n256_q626_tail([24, 20, 20, 20, 20, 20], 123);
    let cfg_sel = WalkConfig::n256_q626_tail([24, 20, 20, 20, 18, 18], 123);

    let d127 = cfg_c20.d_cap_c_for(&p_body, 127);
    let c127 = cfg_c20.ctz_for(&p_body, 127);

    // 1. Isolated `k = 127 (2h)` W1 + W2 + mutant W2:
    let mut w1_127 = Vec::new();
    {
        let mut s = |r| w1_127.push(r);
        let mut e = Emit::streaming(&mut s, 624);
        emit_w1_k127_2h(&mut e, &p_k127, d127, c127);
    }
    let mut w2_127 = Vec::new();
    {
        let mut s = |r| w2_127.push(r);
        let mut e = Emit::streaming(&mut s, 624);
        emit_w2_k127_2h(&mut e, &p_k127, d127, c127);
    }
    let mut w2_127_mut = Vec::new();
    {
        let mut s = |r| w2_127_mut.push(r);
        let mut e = Emit::streaming(&mut s, 624);
        emit_w2_k127_2h_ex(&mut e, &p_k127, d127, c127, true);
    }
    let (r1o, r1c, r1h, r1q) = row_stats(&w1_127);
    let (r2o, r2c, r2h, r2q) = row_stats(&w2_127);
    assert!(r1q <= 623 && r2q <= 623, "k=127 2h exceeded max_q=623: W1={r1q} W2={r2q}");
    let (p1o, p1t, p1h, p1q) = run_post_width(&w1_127, 624);
    let (p2o, p2t, p2h, p2q) = run_post_width(&w2_127, 624);
    assert!(p1q <= 623 && p2q <= 623);
    println!(
        "[M] Q624 k=127(2h, d={d127}, c={c127}) | W1 raw={r1o} ({r1c}ccx {r1h}hmr mq={r1q}) post624={p1o} ({p1t}T {p1h}hmr mq={p1q}) | W2 raw={r2o} ({r2c}ccx {r2h}hmr mq={r2q}) post624={p2o} ({p2t}T {p2h}hmr mq={p2q}) | pair_post624={} ({}T)",
        p1o + p2o,
        p1t + p2t
    );

    // 2. 64-shot all-regime isolated `k = 127 (2h)` W1 -> verify exact `(r, T, t, sig)` -> W2 -> RT + mutant!
    let stress_u = build_k127_stress_64(&p_k127, d127);
    let (_, ws_stress) = gen_64_inputs(b"q624-k127-2h-ws");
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
        let mut xof = xof_seeded(b"q624-k127-2h-sim");
        let mut sim = Simulator::new(624, 65536, &mut xof);
        sim.bits[768] = !0u64;
        pack_u256(&r_in, &(0..129u16).collect::<Vec<_>>(), &mut sim.qubits);
        pack_u256(&t_in, &p_k127.t_reg(127), &mut sim.qubits);
        pack_u256(&v_in, &p_k127.v_lanes[..127], &mut sim.qubits);
        pack_u256(&ws_stress, &p_k127.p_lanes, &mut sim.qubits);
        sim.qubits[SIG_LANE_624 as usize] = sig_in_m;
        let init_q = sim.qubits.clone();

        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &w1_127);

        let got_r = unpack_u256(&(0..128u16).collect::<Vec<_>>(), &sim.qubits);
        let got_v = unpack_u256(&p_k127.v_lanes, &sim.qubits);
        let got_t = unpack_u256(&p_k127.t_reg(128), &sim.qubits);
        for s in 0..64 {
            let (er, ev, et, es) = half_gcd_to_rlim(stress_u[s], p_secp, 128);
            assert_eq!(got_r[s], er, "Q624 k=127 2h W1 r mismatch shot {s}");
            assert_eq!(got_v[s], ev, "Q624 k=127 2h W1 v mismatch shot {s}");
            assert_eq!(got_t[s], et, "Q624 k=127 2h W1 t mismatch shot {s}");
            assert_eq!(((sim.qubits[SIG_LANE_624 as usize] >> s) & 1) != 0, es, "Q624 k=127 2h W1 sig mismatch shot {s}");
        }
        for &h in &H2_LANES_624 {
            assert_eq!(sim.qubits[h as usize], 0, "Q624 k=127 2h W1 helper q{h} dirty!");
        }

        sim_rows(&mut sim, &mut st, w2_rows);
        (sim.phase, sim.qubits, init_q, sim.bits)
    };
    let (ph, q_out, init_q, bits) = run_isolated(&w2_127);
    assert_eq!(ph, 0, "Q624 k=127 2h RT phase leak: {ph:#x}");
    assert_eq!(q_out, init_q, "Q624 k=127 2h RT qubit mismatch!");
    for b in 62552..=63999 {
        assert_eq!(bits[b], 0, "Q624 k=127 2h RT bit {b} leak!");
    }
    let (ph_m, _, _, _) = run_isolated(&w2_127_mut);
    assert_ne!(ph_m, 0, "Q624 k=127 2h mutant_drop_ov_repay NOT caught!");
    println!("Q624_K127_2H_ISOLATED_64_64_AND_MUTANT_PASS (max_q<=623, mutant_ph={ph_m:#x})");

    // 3. Complete coupled `Q = 624` `W1(0..=127) + W2(127..=0)` 64/64 exact secp256k1 round-trip + POST624 cost (`c20` & `sel242018`)!
    let (us, ws) = gen_64_inputs(b"q624-full-walk-k0-127");
    for (tag, cfg) in [("c20_0lam", cfg_c20), ("sel242018", cfg_sel)] {
        let mut w1_all = Vec::new();
        {
            let mut s = |r| w1_all.push(r);
            let mut e = Emit::streaming(&mut s, 624);
            emit_w1_sym128_walk_624(&mut e, cfg);
        }
        let mut w2_all = Vec::new();
        {
            let mut s = |r| w2_all.push(r);
            let mut e = Emit::streaming(&mut s, 624);
            emit_w2_sym128_walk_body_624(&mut e, cfg);
        }
        let (r1o, r1c, r1h, r1q) = row_stats(&w1_all);
        let (r2o, r2c, r2h, r2q) = row_stats(&w2_all);
        assert!(r1q <= 623 && r2q <= 623, "Q624 full walk exceeded max_q=623: W1={r1q} W2={r2q}");
        let (p1o, p1t, p1h, p1q) = run_post_width(&w1_all, 624);
        let (p2o, p2t, p2h, p2q) = run_post_width(&w2_all, 624);
        assert!(p1q <= 623 && p2q <= 623);
        println!(
            "[M] Q624 WALK k=0..=127 ({tag}) | W1 raw={r1o} ({r1c}ccx {r1h}hmr mq={r1q}) post624={p1o} ({p1t}T {p1h}hmr) | W2 raw={r2o} ({r2c}ccx {r2h}hmr mq={r2q}) post624={p2o} ({p2t}T {p2h}hmr) | PAIR_POST624={} ({}T) | 2xPAIR(4W_no_tfin)={} ({}T)",
            p1o + p2o,
            p1t + p2t,
            2 * (p1o + p2o),
            2 * (p1t + p2t),
        );

        // Full 64/64 exact secp256k1 round-trip simulation (with classical oracle `t_final` re-injection between W1 Hmr & W2 repay):
        let mut xof = xof_seeded(b"q624-full-walk-sim");
        let mut sim = Simulator::new(624, 65536, &mut xof);
        sim.bits[768] = !0u64;
        pack_u256(&us, &(0..256u16).collect::<Vec<_>>(), &mut sim.qubits);
        pack_u256(&ws, &p_k127.p_lanes, &mut sim.qubits);
        sim.qubits[V_LANES_E19_624[0] as usize] = !0u64;
        let init_q = sim.qubits.clone();

        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim, &mut st, &w1_all);

        // Verify W1 exit `(r_final, |v_final|, sig_final)` exact, `t_final` erased to 0, ALL helpers 0!
        let got_r = unpack_u256(&(0..128u16).collect::<Vec<_>>(), &sim.qubits);
        let got_v = unpack_u256(&V_LANES_E19_624, &sim.qubits);
        let got_t = unpack_u256(&p_k127.t_reg(128), &sim.qubits);
        let mut exp_t = [U256::ZERO; 64];
        for s in 0..64 {
            let (er, ev, et, es) = half_gcd_to_rlim(us[s], p_secp, 128);
            assert_eq!(got_r[s], er, "Q624 {tag} W1 r mismatch shot {s}");
            assert_eq!(got_v[s], ev, "Q624 {tag} W1 v mismatch shot {s}");
            assert_eq!(got_t[s], U256::ZERO, "Q624 {tag} W1 t_final not erased shot {s}");
            assert_eq!(((sim.qubits[SIG_LANE_624 as usize] >> s) & 1) != 0, es, "Q624 {tag} W1 sig mismatch shot {s}");
            exp_t[s] = et;
        }
        for &h in &H2_LANES_624 {
            assert_eq!(sim.qubits[h as usize], 0, "Q624 {tag} W1 helper q{h} dirty!");
        }

        // Inject exact `t_final` (simulating `t_final_2h` output) and run full `W2(127..=0)`:
        pack_u256(&exp_t, &p_k127.t_reg(128), &mut sim.qubits);
        sim_rows(&mut sim, &mut st, &w2_all);
        sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);

        assert_eq!(sim.phase, 0, "Q624 {tag} full k=0..=127 RT phase leak: {:#x}", sim.phase);
        assert_eq!(sim.qubits, init_q, "Q624 {tag} full k=0..=127 RT qubit mismatch!");
        for b in 62552..=63999 {
            assert_eq!(sim.bits[b], 0, "Q624 {tag} full k=0..=127 bit {b} leak!");
        }
        println!("Q624_FULL_WALK_K0_127_64_64_PASS tag={tag} max_q<=623 phase=0 anc=0 bits=0");
    }
    OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
}

#[test]
fn test_t_final_sym128_2h_64_64_and_mutant() {
    let p_secp = secp256k1().modulus;
    let p_k127 = sym128_k127_params_624();
    let t_fin = p_k127.t_reg(128);
    let r_lanes = &p_k127.r_lanes[..128];

    // Emit `emit_t_final_sym128_2h` (clean & mutant) at `width = 624`:
    let mut rows = Vec::new();
    {
        let mut s = |r| rows.push(r);
        let mut e = Emit::streaming(&mut s, 624);
        emit_t_final_sym128_2h(
            &mut e,
            r_lanes,
            &p_k127.v_lanes,
            &t_fin,
            H2_LANES_624,
            &p_k127.p_lanes,
            SYM128_TFINAL_T0_BIT,
            p_k127.scratch_bit,
        );
    }
    let mut rows_mut = Vec::new();
    {
        let mut s = |r| rows_mut.push(r);
        let mut e = Emit::streaming(&mut s, 624);
        emit_t_final_sym128_2h_ex(
            &mut e,
            r_lanes,
            &p_k127.v_lanes,
            &t_fin,
            H2_LANES_624,
            &p_k127.p_lanes,
            SYM128_TFINAL_T0_BIT,
            p_k127.scratch_bit,
            true,
        );
    }
    let (ro, rc, rh, rq) = row_stats(&rows);
    for (idx, &[k, a, b, t]) in rows.iter().enumerate() {
        let bad = match k {
            8 | 9 => a == b,
            13 => a == b || a == t || b == t,
            _ => false,
        };
        if bad {
            panic!("BAD ROW at idx={idx}/{}: row=[{k}, {a}, {b}, {t}] prev={:?}", rows.len(), &rows[idx.saturating_sub(3)..idx]);
        }
    }
    assert!(rq <= 623, "t_final_2h exceeded max_q=623: {rq}");
    let (po, pt, ph, pq) = run_post_width(&rows, 624);
    assert!(pq <= 623, "t_final_2h POST624 exceeded max_q=623: {pq}");
    println!(
        "[M] Q624 t_final_sym128_2h (Relay2n1 258w): raw={ro} ({rc}ccx {rh}hmr mq={rq}) | post624={po} ({pt}T {ph}hmr mq={pq}) | 2x={}",
        2 * po
    );

    // Build all-regime 64-shot stress mix from real secp256k1 half-GCD states:
    // covers e=0 (sh=0 gt=0, sh=0 gt=1, sh>=1), e=1, e=2, e=3, e=4, e=5, e>=6!
    let mut rng = 0x624_7f1a_1234_5678u64;
    let mut r_in = [U256::ZERO; 64];
    let mut v_in = [U256::ZERO; 64];
    let mut exp_t = [U256::ZERO; 64];
    let (mut c_e0_sh0_lt, mut c_e0_sh0_ge, mut c_e0_sh1, mut c_e1, mut c_e2, mut c_e3, mut c_e4, mut c_e5, mut c_e6p) =
        (0usize, 0, 0, 0, 0, 0, 0, 0, 0);
    let mut filled = 0usize;
    let mut tries = 0usize;
    while filled < 64 {
        tries += 1;
        let u = rand_u256_bits(&mut rng, 256) % p_secp;
        if u.is_zero() {
            continue;
        }
        let (r0, v0, t0, _) = half_gcd_to_rlim(u, p_secp, 128);
        let sh = 128 - v0.bit_len();
        if sh > 28 {
            continue;
        }
        let e_ctz = v0.trailing_zeros();
        if e_ctz > 31 {
            continue;
        }
        let want = (e_ctz == 0 && sh == 0 && r0 < v0 && c_e0_sh0_lt < 6)
            || (e_ctz == 0 && sh == 0 && r0 >= v0 && c_e0_sh0_ge < 6)
            || (e_ctz == 0 && sh >= 1 && c_e0_sh1 < 8)
            || (e_ctz == 1 && c_e1 < 8)
            || (e_ctz == 2 && c_e2 < 6)
            || (e_ctz == 3 && c_e3 < 6)
            || (e_ctz == 4 && c_e4 < 6)
            || (e_ctz == 5 && c_e5 < 6)
            || (e_ctz >= 6 && c_e6p < 12)
            || tries > 200_000;
        if want {
            if e_ctz == 0 && sh == 0 && r0 < v0 { c_e0_sh0_lt += 1; }
            else if e_ctz == 0 && sh == 0 && r0 >= v0 { c_e0_sh0_ge += 1; }
            else if e_ctz == 0 { c_e0_sh1 += 1; }
            else if e_ctz == 1 { c_e1 += 1; }
            else if e_ctz == 2 { c_e2 += 1; }
            else if e_ctz == 3 { c_e3 += 1; }
            else if e_ctz == 4 { c_e4 += 1; }
            else if e_ctz == 5 { c_e5 += 1; }
            else { c_e6p += 1; }
            r_in[filled] = r0;
            v_in[filled] = v0;
            exp_t[filled] = t0;
            filled += 1;
        }
    }
    println!(
        "[M] Q624 t_final_2h 64-shot stress (tries={tries}): e0_sh0_lt={c_e0_sh0_lt} e0_sh0_ge={c_e0_sh0_ge} e0_sh1={c_e0_sh1} e1={c_e1} e2={c_e2} e3={c_e3} e4={c_e4} e5={c_e5} e6p={c_e6p}"
    );
    assert!(c_e0_sh0_lt >= 4 && c_e0_sh0_ge >= 4 && c_e0_sh1 >= 4 && c_e1 >= 4 && c_e2 >= 4 && c_e3 >= 4 && c_e4 >= 4 && c_e5 >= 4 && c_e6p >= 4);

    let (_, ws) = gen_64_inputs(b"q624-tfinal-2h-ws");
    let run_sim = |r_slice: &[Row]| -> (u64, [U256; 64], [U256; 64], [U256; 64], [U256; 64], [u64; 2], u64, u64) {
        let mut xof = xof_seeded(b"q624-tfinal-2h-sim");
        let mut sim = Simulator::new(624, 65536, &mut xof);
        pack_u256(&r_in, r_lanes, &mut sim.qubits);
        pack_u256(&v_in, &p_k127.v_lanes, &mut sim.qubits);
        pack_u256(&ws, &p_k127.p_lanes, &mut sim.qubits);
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, r_slice);
        (
            sim.phase,
            unpack_u256(&t_fin, &sim.qubits),
            unpack_u256(r_lanes, &sim.qubits),
            unpack_u256(&p_k127.v_lanes, &sim.qubits),
            unpack_u256(&p_k127.p_lanes, &sim.qubits),
            [sim.qubits[H2_LANES_624[0] as usize], sim.qubits[H2_LANES_624[1] as usize]],
            sim.bits[SYM128_TFINAL_T0_BIT as usize],
            sim.bits[p_k127.scratch_bit as usize],
        )
    };

    let (ph, got_t, got_r, got_v, got_ws, h_out, bt0, bcw) = run_sim(&rows);
    assert_eq!(ph, 0, "t_final_2h phase leak: {ph:#x}");
    assert_eq!(h_out, [0, 0], "t_final_2h helper leak: {h_out:?}");
    assert_eq!(bt0, 0, "t_final_2h b_t0 leak: {bt0:#x}");
    assert_eq!(bcw, 0, "t_final_2h b_cwrap leak: {bcw:#x}");
    for s in 0..64 {
        assert_eq!(got_t[s], exp_t[s], "t_final_2h t_out mismatch shot={s} r={:#x} v={:#x} ctz={}", r_in[s], v_in[s], v_in[s].trailing_zeros());
        assert_eq!(got_r[s], r_in[s], "t_final_2h r_reg corrupted shot={s}");
        assert_eq!(got_v[s], v_in[s], "t_final_2h v_lanes corrupted shot={s}");
        assert_eq!(got_ws[s], ws[s] & ((U256::from(1u64) << 237) - U256::from(1u64)), "t_final_2h dpool corrupted shot={s}");
    }
    let (ph_m, _, _, _, _, _, _, _) = run_sim(&rows_mut);
    assert_ne!(ph_m, 0, "t_final_2h mutant_drop_repay NOT caught!");
    println!("Q624_T_FINAL_SYM128_2H_64_64_AND_MUTANT_PASS (max_q<=623, mutant_ph={ph_m:#x})");
}

#[test]
fn test_w1_tfinal_w2_coupled_624_end_to_end() {
    // kf=(103,103) (`n256_fast`) and the production default (`resolve_walk_cfg_624`, kf=(99,99)), plus a
    // drop-repay mutant of the walk MBU (`ANDU` without its `CZ_c`) that must leak phase.
    let prod = super::cuts_624_wire::resolve_walk_cfg_624();
    for (cfg, mutant) in [(WalkConfig::n256_q626_tail([24, 20, 20, 20, 20, 20], 123), false), (prod, false), (prod, true)] {
        coupled_624_end_to_end(cfg, mutant);
    }
}

fn coupled_624_end_to_end(cfg: WalkConfig, mutant: bool) {
    OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    let p_secp = secp256k1().modulus;
    let p_k127 = sym128_k127_params_624();

    let mut w1_all = Vec::new();
    {
        let mut s = |r| w1_all.push(r);
        let mut e = Emit::streaming(&mut s, 624);
        emit_w1_sym128_walk_624(&mut e, cfg);
    }
    let mut w2_full = Vec::new();
    {
        let mut s = |r| w2_full.push(r);
        let mut e = Emit::streaming(&mut s, 624);
        emit_w2_sym128_full_core_624(&mut e, cfg);
    }
    let (_, _, _, r1q) = row_stats(&w1_all);
    let (_, _, _, r2q) = row_stats(&w2_full);
    assert!(r1q <= 623 && r2q <= 623, "Q624 end-to-end exceeded max_q=623: W1={r1q} W2={r2q}");
    // WALK_MBU_SCRATCH_BIT discipline: every Hmr into it is followed at once by its CZ_c repay, and each walk ends with BitStore0.
    for rows in [&w1_all, &w2_full] {
        let mut pend = false;
        let mut hmr = 0usize;
        for r in rows.iter() {
            let touches = r[1..].contains(&WALK_MBU_SCRATCH_BIT); // qubit ids are < 624, so this is a bit reference
            if pend {
                assert!(r[0] == 9 && r[3] == WALK_MBU_SCRATCH_BIT, "Hmr into WALK_MBU_SCRATCH_BIT not repaid at once: {r:?}");
                pend = false;
            }
            if r[0] == 12 && r[2] == WALK_MBU_SCRATCH_BIT { pend = true; hmr += 1; } else if touches { assert!(r[0] == 9 || r[0] == 4, "foreign touch of WALK_MBU_SCRATCH_BIT: {r:?}"); }
        }
        assert_eq!(rows.last().map(|r| (r[0], r[1])), Some((4, WALK_MBU_SCRATCH_BIT)), "walk must end with BitStore0(WALK_MBU_SCRATCH_BIT)");
        println!("[M] WALK_MBU_SCRATCH_BIT lint ok: {hmr} Hmr");
    }
    // Drop-repay mutant: remove every CZ_c repay of the walk MBU; the round trip must then leak phase.
    let (w1_all, w2_full) = if mutant {
        let drop = |v: &Vec<Row>| v.iter().copied().filter(|r| !(r[0] == 9 && r[3] == WALK_MBU_SCRATCH_BIT)).collect::<Vec<Row>>();
        (drop(&w1_all), drop(&w2_full))
    } else {
        (w1_all, w2_full)
    };

    // 100% LIVE END-TO-END quantum round-trip (ZERO classical oracle injection!):
    let (us, ws) = gen_64_inputs(b"q624-e2e-w1-tfin-w2");
    let mut xof = xof_seeded(b"q624-e2e-sim");
    let mut sim = Simulator::new(624, 65536, &mut xof);
    sim.bits[768] = !0u64;
    pack_u256(&us, &(0..256u16).collect::<Vec<_>>(), &mut sim.qubits);
    pack_u256(&ws, &p_k127.p_lanes, &mut sim.qubits);
    sim.qubits[V_LANES_E19_624[0] as usize] = !0u64;
    let init_q = sim.qubits.clone();

    let mut st = SimExecState::new();
    sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
    sim_rows(&mut sim, &mut st, &w1_all);

    // Check W1 exit:
    let got_r = unpack_u256(&(0..128u16).collect::<Vec<_>>(), &sim.qubits);
    let got_v = unpack_u256(&V_LANES_E19_624, &sim.qubits);
    for s in 0..64 {
        let (er, ev, _, es) = half_gcd_to_rlim(us[s], p_secp, 128);
        assert_eq!(got_r[s], er, "Q624 E2E W1 r mismatch shot {s}");
        assert_eq!(got_v[s], ev, "Q624 E2E W1 v mismatch shot {s}");
        assert_eq!(((sim.qubits[SIG_LANE_624 as usize] >> s) & 1) != 0, es, "Q624 E2E W1 sig mismatch shot {s}");
    }

    // Run full W2 (`emit_t_final_sym128_2h` + `emit_w2_sym128_walk_body_624`) directly from erased `t_final == 0`!
    sim_rows(&mut sim, &mut st, &w2_full);
    sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);

    if mutant {
        assert_ne!(sim.phase, 0, "walk MBU drop-repay mutant was NOT caught!");
        println!("Q624_E2E_MBU_DROP_REPAY_MUTANT_CAUGHT (phase={:#x})", sim.phase);
        OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
        return;
    }
    assert_eq!(sim.phase, 0, "Q624 E2E RT phase leak: {:#x}", sim.phase);
    assert_eq!(sim.qubits, init_q, "Q624 E2E RT qubit mismatch!");
    for b in (62552..=63999).chain(65200..=65204) {
        assert_eq!(sim.bits[b], 0, "Q624 E2E RT bit {b} leak!");
    }
    println!("Q624_E2E_W1_TFINAL2H_W2_64_64_PASS (kf=({},{}), max_q<=623, phase=0, qubits=exact, bits=0)", cfg.k_fast_w1, cfg.k_fast_w2);
    OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
}

