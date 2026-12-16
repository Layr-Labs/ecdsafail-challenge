//! GUMPIESEL LADDER (`Q = 786 .. 793`) — Real-Rust Stock-`Simulator` Standalone Block Sweeps (`t10p`).
//!
//! Measures every component that changes across the priority neighbouring caps
//! (`789 Δ=10`, `788 Δ=11`, `790 Δ=9/10`, `791 Δ=8`, `787 Δ=12`, plus `786`/`792` boundary checks):
//! 1. `gumpiesel_ladder_shell_sweep`: real `optb_shell::point_add_790` across `cap = 786..=793`
//!    (`64/64` real secp256k1 point adds on own generator-walk seeds, NEVER `s61..200` / panel D).
//! 2. `gumpiesel_ladder_ladders_sweep`: real `f.value`, `f.cof`, `i.value` (`d`-live & `A_rot_top`),
//!    and `i.cof` across `p_clean = 0..=5`, `ord_pool`, and `Δ ∈ {6, 7, 8, 9, 10, 11, 12}`.
//! 3. `gumpiesel_ladder_bz_seam_sweep`: real `bezout_trunc` (267-slot exact weighted `mat+comp+sw128`)
//!    and `layout3_seam` (`4c` & `0c`) across `Δ ∈ {7, 8, 9, 10, 11, 12}` and exact per-cap pools!

use super::bezout_trunc::{
    self, compress_ex, materialize_ex, switch_early_to_late_ex, BzWires,
};
use super::builder::B;
use super::layout3_seam::{
    layout3_seam_apply, layout3_seam_erase_inv_mbu, SeamCaller, SeamMode, SeamWires,
};
use super::optb_shell::{point_add_790, OptBWalkFrame};
use super::pointadd_t1a5::slice_tof_counts as op_tof_counts;
use super::t1a5_fwd_ival::{
    fwd_cof_ladder, fwd_value_ladder, inv_value_ladder, CofLadderSpec, ValLadderSpec, T1A5_ENV_267,
};
use super::t1a5_inv_cof::{self, inv_cof_lsb, CofLadderSpec as InvCofSpec, CofWires};
use crate::circuit::{analyze_ops, BitId, QubitId};
use crate::sim::Simulator;
use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
use alloy_primitives::U256;
use sha3::digest::{ExtendableOutput, Update};

type N512 = ruint::Uint<512, 8>;

fn p512() -> N512 {
    (N512::from(1u64) << 256) - (N512::from(1u64) << 32) - N512::from(977u64)
}

fn u256_to_n(u: U256) -> N512 {
    let l = u.as_limbs();
    let mut v = N512::ZERO;
    for i in 0..4 {
        v |= N512::from(l[i]) << (64 * i);
    }
    v
}

fn set_reg(qubits: &mut [u64], reg: &[QubitId], shot: usize, v: N512) {
    let bit = 1u64 << shot;
    for (i, &q) in reg.iter().enumerate() {
        if v.bit(i) {
            qubits[q.0 as usize] |= bit;
        } else {
            qubits[q.0 as usize] &= !bit;
        }
    }
}

fn get_reg(qubits: &[u64], reg: &[QubitId], shot: usize) -> N512 {
    let mut out = N512::ZERO;
    for (i, &q) in reg.iter().enumerate() {
        if ((qubits[q.0 as usize] >> shot) & 1) == 1 {
            out |= N512::from(1u64) << i;
        }
    }
    out
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn rand_u256(&mut self, bits: usize) -> U256 {
        let mut w = [0u64; 4];
        for i in 0..4 {
            w[i] = self.next();
        }
        let mut v = U256::from_limbs(w);
        if bits < 256 {
            let mask = (U256::from(1u64) << bits) - U256::from(1u64);
            v &= mask;
        }
        v
    }
}

// =============================================================================
// 1. REAL `optb_shell::point_add_790` SWEEP ACROSS `cap = 786 ..= 793`
// =============================================================================

#[test]
fn gumpiesel_ladder_shell_sweep() {
    let pp = p512();
    let curve = WeierstrassEllipticCurve {
        a: U256::ZERO,
        b: U256::from(7u64),
        gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
        gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
        modulus: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap(),
        order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
    };
    let mut pts_p = vec![];
    let mut pts_q = vec![];
    let mut pts_r = vec![];
    let (mut px, mut py) = (curve.gx, curve.gy);
    let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
    for _ in 0..64 {
        let (rx, ry) = curve.add(px, py, qx, qy);
        pts_p.push((px, py));
        pts_q.push((qx, qy));
        pts_r.push((rx, ry));
        (px, py) = curve.add(px, py, curve.gx, curve.gy);
        (qx, qy) = curve.add(qx, qy, rx, ry);
    }

    let inv_mod_p = |a: N512| -> N512 { a.pow_mod(pp - N512::from(2u64), pp) };

    eprintln!("\n=== GUMPIESEL LADDER: REAL `optb_shell` SWEEP (cap = 786..=793, 64/64 real secp256k1 adds) ===");
    eprintln!(
        "{:>4} | {:>6} {:>6} | {:>5} | {:>10} {:>11} | {:>11} | Status",
        "Cap", "pool10", "pool7", "Peak", "Static_T", "Exp_T_raw", "SimExec_T"
    );

    for cap in 786u64..=793u64 {
        let res = std::panic::catch_unwind(|| {
            let mut b = B::new();
            let mut fwd_marks: Vec<(usize, OptBWalkFrame)> = vec![];
            let mut inv_marks: Vec<(usize, OptBWalkFrame)> = vec![];
            let (x, y) = point_add_790(
                &mut b,
                cap,
                |b, frame, _div| {
                    fwd_marks.push((b.ops.len(), frame.clone()));
                },
                |b, frame, (), _div| {
                    inv_marks.push((b.ops.len(), frame.clone()));
                },
            );
            (b, x, y, fwd_marks, inv_marks)
        });

        match res {
            Err(_) => {
                eprintln!(
                    "{:>4} | {:>6} {:>6} |   ERR |          -           - |           - | PANIC (below pool floor)",
                    cap,
                    cap.saturating_sub(776),
                    cap.saturating_sub(769)
                );
            }
            Ok((b, x, y, fwd_marks, inv_marks)) => {
                let (st, ex) = op_tof_counts(&b.ops);
                let (nq, nb, _, _) = analyze_ops(b.ops.iter());
                assert!(b.peak <= cap && nq <= cap, "cap {cap}: peak {} / nq {}", b.peak, nq);

                let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
                let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();
                let mut h = sha3::Shake256::default();
                h.update(b"gumpiesel-shell-sweep-v2");
                h.update(&cap.to_le_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
                for s in 0..64 {
                    set_reg(&mut sim.qubits, &x, s, u256_to_n(pts_p[s].0));
                    set_reg(&mut sim.qubits, &y, s, u256_to_n(pts_p[s].1));
                    let qx_n = u256_to_n(pts_q[s].0);
                    let qy_n = u256_to_n(pts_q[s].1);
                    for i in 0..256 {
                        if qx_n.bit(i) { sim.bits[ox[i].0 as usize] |= 1u64 << s; }
                        if qy_n.bit(i) { sim.bits[oy[i].0 as usize] |= 1u64 << s; }
                    }
                }
                let mut cur = 0usize;
                for div in 0..2 {
                    let (fm, ref ff) = fwd_marks[div];
                    sim.apply_iter(b.ops[cur..fm].iter());
                    cur = fm;
                    let mut snap: Vec<(QubitId, u64)> = vec![];
                    for &q in ff.x_core.iter().chain(&ff.y_core).chain(&ff.ext).chain(&ff.la_delta).chain(&ff.diff) {
                        snap.push((q, sim.qubits[q.0 as usize]));
                    }
                    snap.push((ff.c_which, sim.qubits[ff.c_which.0 as usize]));

                    for s in 0..64 {
                        let bit = 1u64 << s;
                        let mut df = 0usize;
                        for b_i in 0..6 {
                            if ((sim.qubits[ff.diff[b_i].0 as usize] >> s) & 1) == 1 { df |= 1 << b_i; }
                        }
                        let lb = 256 - df;
                        let mut x_hi = N512::from(1u64) << (lb - 10 - 1);
                        for i in 0..(lb - 10 - 1) {
                            let lane = 247 - (lb - 10) + i;
                            if ((sim.qubits[ff.y_core[lane].0 as usize] >> s) & 1) == 1 {
                                x_hi |= N512::from(1u64) << i;
                            }
                        }
                        let mut x_lo = N512::ZERO;
                        for i in 0..10 {
                            if ((sim.qubits[ff.ext[i].0 as usize] >> s) & 1) == 1 {
                                x_lo |= N512::from(1u64) << i;
                            }
                        }
                        let xv = (x_hi << 10usize) | x_lo;
                        let inv_v = inv_mod_p(xv);
                        for &(q, _) in &snap { sim.qubits[q.0 as usize] &= !bit; }
                        for i in 0..10 {
                            if inv_v.bit(i) { sim.qubits[ff.ext[i].0 as usize] |= bit; }
                        }
                        for u in 0..246 {
                            if inv_v.bit(10 + u) {
                                sim.qubits[ff.x_core[246 - u].0 as usize] |= bit;
                            }
                        }
                        let p_hi: N512 = pp >> 10usize;
                        let done_cnt = ((div * 19 + s) % 57 + 1) as u64;
                        for u in 0..246 {
                            let mut val = p_hi.bit(u);
                            let idx = 245 - u;
                            if idx < 6 && ((done_cnt >> idx) & 1 == 1) { val = !val; }
                            if val { sim.qubits[ff.y_core[idx].0 as usize] |= bit; }
                        }
                        for i in 0..6 { sim.qubits[ff.diff[i].0 as usize] |= bit; }
                        sim.qubits[ff.c_which.0 as usize] |= bit;
                    }

                    let (im, _) = inv_marks[div];
                    sim.apply_iter(b.ops[cur..im].iter());
                    cur = im;
                    for &(q, val) in &snap { sim.qubits[q.0 as usize] = val; }
                }
                sim.apply_iter(b.ops[cur..].iter());
                assert_eq!(sim.phase, 0, "cap {cap}: non-zero phase {:016x}", sim.phase);
                for s in 0..64 {
                    assert_eq!(get_reg(&sim.qubits, &x, s), u256_to_n(pts_r[s].0), "cap {cap} shot {s} rx");
                    assert_eq!(get_reg(&sim.qubits, &y, s), u256_to_n(pts_r[s].1), "cap {cap} shot {s} ry");
                }
                let exec_t = sim.stats.toffoli_gates as f64 / 64.0;
                eprintln!(
                    "{:>4} | {:>6} {:>6} | {:>5} | {:>10} {:>11.1} | {:>11.1} | 64/64 PASS",
                    cap, cap - 776, cap - 769, nq, st, ex, exec_t
                );
            }
        }
    }
}

// =============================================================================
// 2. REAL LADDERS (`f.value`, `f.cof`, `i.value`, `i.cof`) SWEEP ACROSS `cap = 786..=793`
// =============================================================================

#[test]
fn gumpiesel_ladder_ladders_sweep() {
    let mut rng = Rng(0x2026_1209_b302_0001);
    let slot_e = 60usize;
    let env_e = T1A5_ENV_267[slot_e]; // 191
    let (vlo, vhi) = (172usize, 219usize); // M = 48

    eprintln!("\n=== GUMPIESEL LADDER: REAL `f.value` & `i.value` SWEEP (d-live vs A_rot_top, p=0..5, cap=786..793) ===");
    eprintln!(
        "{:<28} | {:>3} {:>2} | {:>5} {:>5} | {:>7} {:>7} | {:>7} {:>7} | Status",
        "Config", "Cap", "D", "PkFwd", "PkInv", "Fwd_T", "Fwd/m", "Inv_T", "Inv/m"
    );

    struct VCfg { name: &'static str, cap: u64, delta: usize, pf: usize, piu: usize, pid: usize, pool: usize, ext_d: bool }
    let vcfgs = [
        VCfg { name: "Q786_D12_Arot_p0_0",    cap: 786, delta: 12, pf: 0, piu: 0, pid: 0, pool: 0, ext_d: false },
        VCfg { name: "Q787_D12_dLive_p1_0",   cap: 787, delta: 12, pf: 0, piu: 1, pid: 0, pool: 0, ext_d: true  },
        VCfg { name: "Q787_D12_Arot_p1_1",    cap: 787, delta: 12, pf: 0, piu: 1, pid: 1, pool: 1, ext_d: false },
        VCfg { name: "Q788_D11_dLive_p2_1",   cap: 788, delta: 11, pf: 1, piu: 2, pid: 1, pool: 2, ext_d: true  },
        VCfg { name: "Q788_D11_Arot_p2_2",    cap: 788, delta: 11, pf: 1, piu: 2, pid: 2, pool: 2, ext_d: false },
        VCfg { name: "Q789_D10_dLive_p3_2",   cap: 789, delta: 10, pf: 2, piu: 3, pid: 2, pool: 3, ext_d: true  },
        VCfg { name: "Q789_D10_Arot_p3_3",    cap: 789, delta: 10, pf: 2, piu: 3, pid: 3, pool: 3, ext_d: false },
        VCfg { name: "Q790_D10_dLive_p4_3",   cap: 790, delta: 10, pf: 3, piu: 4, pid: 3, pool: 4, ext_d: true  },
        VCfg { name: "Q790_D09_dLive_p4_3",   cap: 790, delta: 9,  pf: 3, piu: 4, pid: 3, pool: 4, ext_d: true  },
        VCfg { name: "Q791_D08_dLive_p5_4",   cap: 791, delta: 8,  pf: 4, piu: 5, pid: 4, pool: 5, ext_d: true  },
        VCfg { name: "Q791_D08_Arot_p5_5",    cap: 791, delta: 8,  pf: 4, piu: 5, pid: 5, pool: 5, ext_d: false },
        VCfg { name: "Q792_D07_dLive_p5_5",   cap: 792, delta: 7,  pf: 5, piu: 5, pid: 5, pool: 6, ext_d: true  },
        VCfg { name: "Q793_D06_dLive_p5_5p7", cap: 793, delta: 6,  pf: 5, piu: 5, pid: 5, pool: 7, ext_d: true  },
    ];

    for c in &vcfgs {
        let sf = ValLadderSpec { env: env_e, lo: vlo, hi: vhi, early: true, delta: c.delta, p_clean_up: c.pf, p_clean_down: c.pf, ord_pool_cap: 0 };
        let si = ValLadderSpec { env: env_e, lo: vlo, hi: vhi, early: true, delta: c.delta, p_clean_up: c.piu, p_clean_down: c.pid, ord_pool_cap: c.pool };
        let w_x = sf.w_x();
        let w_y = sf.w_y();
        let m_len = sf.masked_len();
        let ord_len = sf.total_len() - m_len;

        let mut b = B::new();
        let x_core = b.alloc_n(w_x);
        let y_core = b.alloc_n(w_y);
        let _ext = b.alloc_n(c.delta);
        let _tmp = b.alloc_n(c.delta);
        let dy = b.alloc_n(256);
        let _par = b.alloc();
        let la_delta = b.alloc_n(6);
        let diff = b.alloc_n(6);
        let a1 = b.alloc();
        assert_eq!(b.live, 783);
        let cs_ref = b.alloc();
        let cs_fwd = b.alloc();
        b.cx(cs_ref, cs_fwd);
        let t0 = op_tof_counts(&b.ops).0;
        b.peak = b.live - 1;
        let recs = fwd_value_ladder(&mut b, &x_core, &y_core, &la_delta, &diff, a1, Some(cs_fwd), &dy, &sf);
        let pk_fwd = b.peak - 1;
        let t1 = op_tof_counts(&b.ops).0;
        let fwd_t = t1 - t0;

        b.peak = b.live;
        let _d_out = inv_value_ladder(&mut b, &x_core, &y_core, &la_delta, &diff, a1, Some(cs_ref), &dy, &recs, c.ext_d, None, &si);
        let pk_inv = b.peak;
        let t2 = op_tof_counts(&b.ops).0;
        let inv_t = t2 - t1;
        assert!(pk_inv <= c.cap, "{}: pk_inv {} > cap {}", c.name, pk_inv, c.cap);
        if c.cap >= 787 {
            assert!(pk_fwd <= c.cap, "{}: pk_fwd {} > cap {}", c.name, pk_fwd, c.cap);
        }

        let mut h = sha3::Shake256::default();
        h.update(b"gumpiesel-val-sweep");
        h.update(c.name.as_bytes());
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(b.width() as usize, 10_000 + b.ops.len(), &mut xof);
        let mut x_init = vec![U256::ZERO; 64];
        for sh in 0..64usize {
            let xv = rng.rand_u256(w_x);
            let yv = rng.rand_u256(w_y);
            let lb = vlo + (rng.next() as usize % (vhi - vlo + 1));
            let la = lb + (rng.next() as usize % 12);
            let a1v = (sh & 1) as u8;
            let csv = ((sh >> 1) & 1) as u8;
            x_init[sh] = xv;
            for i in 0..w_x { if xv.bit(i) { sim.qubits[x_core[i].0 as usize] |= 1u64 << sh; } }
            for i in 0..w_y { if yv.bit(i) { sim.qubits[y_core[i].0 as usize] |= 1u64 << sh; } }
            let la_d = (la as isize - env_e as isize).rem_euclid(64) as usize;
            let df = (la as isize - lb as isize).rem_euclid(64) as usize;
            for bit in 0..6 {
                if ((la_d >> bit) & 1) == 1 { sim.qubits[la_delta[bit].0 as usize] |= 1u64 << sh; }
                if ((df >> bit) & 1) == 1 { sim.qubits[diff[bit].0 as usize] |= 1u64 << sh; }
            }
            if a1v == 1 { sim.qubits[a1.0 as usize] |= 1u64 << sh; }
            if csv == 1 { sim.qubits[cs_ref.0 as usize] |= 1u64 << sh; }
        }
        sim.apply_iter(b.ops.iter());
        assert_eq!(sim.phase, 0, "{}: phase error {:016x}", c.name, sim.phase);
        for sh in 0..64 {
            for i in 0..w_x {
                assert_eq!(((sim.qubits[x_core[i].0 as usize] >> sh) & 1) == 1, x_init[sh].bit(i));
            }
        }
        let fwd_m = (fwd_t as f64 - 2.0 * ord_len as f64 - 19.0) / m_len as f64;
        let inv_m = (inv_t as f64 - 3.0 * ord_len as f64 + c.pool.min(ord_len - 1) as f64 - 19.0) / m_len as f64;
        eprintln!(
            "{:<28} | {:>3} {:>2} | {:>5} {:>5} | {:>7} {:>7.2} | {:>7} {:>7.2} | 64/64 PASS",
            c.name, c.cap, c.delta, pk_fwd, pk_inv, fwd_t, fwd_m, inv_t, inv_m
        );
    }

    eprintln!("\n=== GUMPIESEL LADDER: REAL `f.cof` & `i.cof` SWEEP (p_icof=2..5, cap=788..792, Late w/ c_seam) ===");
    eprintln!(
        "{:<26} | {:>3} {:>2} | {:>5} {:>5} | {:>7} {:>7} | {:>7} {:>7} | Status",
        "Config", "Cap", "D", "PkFwd", "PkInv", "Fwd_T", "Fwd/m", "Inv_T", "Inv/m"
    );
    let slot_l = 160usize;
    let env_l = T1A5_ENV_267[slot_l]; // 85
    let (lclo, lchi) = (64usize, 109usize); // M = 46
    struct CCfg { name: &'static str, cap: u64, delta: usize, pf: usize, pi: usize, pool: usize }
    let ccfgs = [
        CCfg { name: "Q788_D11_icof_p2_pool0", cap: 788, delta: 11, pf: 1, pi: 2, pool: 0 },
        CCfg { name: "Q789_D10_icof_p3_pool0", cap: 789, delta: 10, pf: 2, pi: 3, pool: 0 },
        CCfg { name: "Q789_D10_icof_p3_pool4", cap: 789, delta: 10, pf: 2, pi: 3, pool: 4 },
        CCfg { name: "Q790_D10_icof_p4_pool0", cap: 790, delta: 10, pf: 3, pi: 4, pool: 0 },
        CCfg { name: "Q790_D10_icof_p4_pool5", cap: 790, delta: 10, pf: 3, pi: 4, pool: 5 },
        CCfg { name: "Q790_D09_icof_p4_pool5", cap: 790, delta: 9,  pf: 3, pi: 4, pool: 5 },
        CCfg { name: "Q791_D08_icof_p5_pool0", cap: 791, delta: 8,  pf: 4, pi: 5, pool: 0 },
        CCfg { name: "Q791_D08_icof_p5_pool6", cap: 791, delta: 8,  pf: 4, pi: 5, pool: 6 },
        CCfg { name: "Q792_D07_icof_p5_pool7", cap: 792, delta: 7,  pf: 5, pi: 5, pool: 7 },
    ];
    for c in &ccfgs {
        let cf = CofLadderSpec { env: env_l, lo: lclo, hi: lchi, early: false, delta: c.delta, p_clean: c.pf, allow_hi_plus_one: false, handle_done: false };
        let ci = InvCofSpec { env: env_l, lo: lclo, hi: lchi, early: false, delta: c.delta, p_clean: c.pi, ord_pool_cap: c.pool, allow_hi_plus_one: false };
        let w_x = cf.w_x();
        let w_y = cf.w_y();
        let m_len = cf.masked_len();
        let ord_len = cf.total_len() - m_len;

        let mut b = B::new();
        let x_core = b.alloc_n(w_x);
        let y_core = b.alloc_n(w_y);
        let _ext = b.alloc_n(c.delta);
        let _tmp = b.alloc_n(c.delta);
        let dy = b.alloc_n(256);
        let _par = b.alloc();
        let la_delta = b.alloc_n(6);
        let _diff = b.alloc_n(6);
        let a1 = b.alloc();
        assert_eq!(b.live, 783);
        let cs_ref = b.alloc();
        let cs_fwd = b.alloc();
        b.cx(cs_ref, cs_fwd);
        let t0 = op_tof_counts(&b.ops).0;
        b.peak = b.live - 1;
        let recs_f = fwd_cof_ladder(&mut b, &x_core, &y_core, &la_delta, a1, Some(cs_fwd), &dy, &cf);
        let pk_fwd = b.peak - 1;
        let t1 = op_tof_counts(&b.ops).0;
        let fwd_t = t1 - t0;

        let recs_i = t1a5_inv_cof::CofReceipts { masked: recs_f.masked.clone(), ord: recs_f.ord.clone() };
        let cw = CofWires { x_core: &x_core, y_core: &y_core, la_delta: &la_delta, a1, c_seam: Some(cs_ref), dirty: &dy };
        b.peak = b.live;
        inv_cof_lsb(&mut b, &ci, &cw, &recs_i);
        let pk_inv = b.peak;
        let t2 = op_tof_counts(&b.ops).0;
        let inv_t = t2 - t1;
        assert!(pk_fwd <= c.cap && pk_inv <= c.cap, "{}: pk_fwd={pk_fwd} pk_inv={pk_inv} > cap {}", c.name, c.cap);

        let mut h = sha3::Shake256::default();
        h.update(b"gumpiesel-cof-sweep");
        h.update(c.name.as_bytes());
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(b.width() as usize, 10_000 + b.ops.len(), &mut xof);
        let mut y_init = vec![U256::ZERO; 64];
        for sh in 0..64usize {
            let xv = rng.rand_u256(w_x);
            let yv = rng.rand_u256(w_y);
            let la = lclo + (rng.next() as usize % (lchi - lclo + 1));
            let a1v = (sh & 1) as u8;
            let csv = ((sh >> 1) & 1) as u8;
            y_init[sh] = yv;
            for i in 0..w_x { if xv.bit(i) { sim.qubits[x_core[i].0 as usize] |= 1u64 << sh; } }
            for i in 0..w_y { if yv.bit(i) { sim.qubits[y_core[i].0 as usize] |= 1u64 << sh; } }
            let la_d = cf.key_for_la(la);
            for bit in 0..6 {
                if ((la_d >> bit) & 1) == 1 { sim.qubits[la_delta[bit].0 as usize] |= 1u64 << sh; }
            }
            if a1v == 1 { sim.qubits[a1.0 as usize] |= 1u64 << sh; }
            if csv == 1 { sim.qubits[cs_ref.0 as usize] |= 1u64 << sh; }
        }
        sim.apply_iter(b.ops.iter());
        assert_eq!(sim.phase, 0, "{}: phase error {:016x}", c.name, sim.phase);
        for sh in 0..64 {
            for i in 0..w_y {
                assert_eq!(((sim.qubits[y_core[i].0 as usize] >> sh) & 1) == 1, y_init[sh].bit(i));
            }
        }
        let fwd_m = (fwd_t as f64 - 2.0 * ord_len as f64) / m_len as f64;
        let inv_m = (inv_t as f64 - 3.0 * ord_len as f64 + c.pool.min(ord_len) as f64) / m_len as f64;
        eprintln!(
            "{:<26} | {:>3} {:>2} | {:>5} {:>5} | {:>7} {:>7.2} | {:>7} {:>7.2} | 64/64 PASS",
            c.name, c.cap, c.delta, pk_fwd, pk_inv, fwd_t, fwd_m, inv_t, inv_m
        );
    }
}

// =============================================================================
// 3. REAL `bezout_trunc` (267-SLOT EXACT SUM) & `layout3_seam` SWEEP ACROSS `(cap, Δ)`
// =============================================================================

#[test]
fn gumpiesel_ladder_bz_seam_sweep() {
    let pairs: &[(u64, usize)] = &[
        (787, 12),
        (788, 11),
        (789, 10),
        (789, 11),
        (790, 9),
        (790, 10),
        (791, 8),
        (791, 9),
        (791, 10),
        (792, 7),
        (792, 8),
    ];

    eprintln!("\n=== GUMPIESEL LADDER: REAL 267-SLOT `bezout_trunc` + `layout3_seam` SWEEP (2x divs = 1,068 passes) ===");
    eprintln!(
        "{:>3} {:>2} | {:>9} {:>9} {:>7} | {:>10} | {:>9} {:>9} | {:>10} | Peak",
        "Cap", "D", "FwdMatCmp", "InvMatCmp", "Sw128", "Row1a_2x", "Seam4c_2x", "Seam0c_2x", "Row1_Best"
    );

    for &(cap, delta) in pairs {
        let mut fwd_mc_1x = 0u64;
        let mut inv_mc_1x = 0u64;
        let mut max_pk = 0u64;

        for s in 0..267usize {
            let early = s < 128;
            let env = T1A5_ENV_267[s];
            let env_post = if s + 1 < 267 { T1A5_ENV_267[s + 1] } else { 0 };

            let measure_one = |is_mat: bool, env_u: u16, extra_live: usize| -> (u64, u64) {
                let mut b = B::new();
                let x_core = b.alloc_n(257 - delta);
                let y_core = b.alloc_n(256 - delta);
                let ext = b.alloc_n(delta);
                let tmp = b.alloc_n(delta);
                let dy = b.alloc_n(256);
                let par = b.alloc();
                let c_which = b.alloc();
                let la_delta = b.alloc_n(6);
                let diff = b.alloc_n(6);
                let _ex = b.alloc_n(extra_live);
                assert_eq!(b.live, 783 + extra_live as u64);
                let w = BzWires {
                    x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff,
                    c_which, tmp: &tmp, ext: &ext, early, env: env_u,
                    dirty: &dy[..16], cap,
                };
                if is_mat {
                    materialize_ex(&mut b, &w, Some(s), Some(par));
                } else {
                    compress_ex(&mut b, &w, Some(s), Some(par));
                }
                let (st, _) = op_tof_counts(&b.ops);
                (st, b.peak)
            };

            let (fm, p1) = measure_one(true, env, 0);
            let (fc, p2) = measure_one(false, env_post, 0);
            let (im, p3) = measure_one(true, env, 1);
            let (ic, p4) = measure_one(false, env, 0);
            fwd_mc_1x += fm + fc;
            inv_mc_1x += im + ic;
            max_pk = max_pk.max(p1).max(p2).max(p3).max(p4);
        }

        let sw128_1 = {
            let mut b = B::new();
            let x_core = b.alloc_n(257 - delta);
            let y_core = b.alloc_n(256 - delta);
            let ext = b.alloc_n(delta);
            let tmp = b.alloc_n(delta);
            let dy = b.alloc_n(256);
            let par = b.alloc();
            let c_which = b.alloc();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let w = BzWires {
                x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff,
                c_which, tmp: &tmp, ext: &ext, early: true, env: T1A5_ENV_267[128],
                dirty: &dy[..16], cap,
            };
            switch_early_to_late_ex(&mut b, &w, Some(par));
            max_pk = max_pk.max(b.peak);
            op_tof_counts(&b.ops).0
        };
        assert!(max_pk <= cap, "cap={cap} D={delta}: bz peak {max_pk} > cap");

        let (seam_4c_2x, seam_0c_2x) = if (8..=12).contains(&delta) {
            let m_seam = |mode: SeamMode| -> f64 {
                let mut bf = B::new();
                let core = bf.alloc_n(257 - delta);
                let tmp = bf.alloc_n(delta);
                let ext = bf.alloc_n(delta);
                let len_d = bf.alloc_n(6);
                let sh = bf.alloc_n(5);
                let a1 = bf.alloc();
                let cs = bf.alloc();
                let dy = bf.alloc_n(96);
                let sw = SeamWires { core: &core, tmp: &tmp, ext: &ext, len_delta: &len_d, sh: &sh, a1, c_seam: cs, dirty: &dy, env: 191 };
                layout3_seam_apply(&mut bf, &sw, SeamCaller::EarlyFwdValue, mode);
                let (_, fwd_e) = op_tof_counts(&bf.ops);

                let mut bi = B::new();
                let core = bi.alloc_n(257 - delta);
                let tmp = bi.alloc_n(delta);
                let ext = bi.alloc_n(delta);
                let len_d = bi.alloc_n(6);
                let sh = bi.alloc_n(5);
                let a1 = bi.alloc();
                let cs = bi.alloc();
                let dy = bi.alloc_n(96);
                let sw = SeamWires { core: &core, tmp: &tmp, ext: &ext, len_delta: &len_d, sh: &sh, a1, c_seam: cs, dirty: &dy, env: 191 };
                layout3_seam_apply(&mut bi, &sw, SeamCaller::EarlyInvValue, mode);
                layout3_seam_erase_inv_mbu(&mut bi, &sw, SeamCaller::EarlyInvValue, mode);
                let (_, inv_e) = op_tof_counts(&bi.ops);
                534.0 * (fwd_e + inv_e)
            };
            (m_seam(SeamMode::Clean4), m_seam(SeamMode::Clean0))
        } else {
            let m_seam_c = |use4: bool| -> f64 {
                let mut bf = B::new();
                let tmp = bf.alloc_n(delta);
                let ext = bf.alloc_n(delta);
                let slice = bf.alloc_n(63 + delta);
                let fsh = bf.alloc_n(6);
                let sh = bf.alloc_n(5);
                let a1 = bf.alloc();
                let cs = bf.alloc();
                let dy = bf.alloc_n(64);
                bezout_trunc::layout3_seam(&mut bf, &tmp, &ext, &slice, &fsh, &sh, None, a1, cs, &dy, true, true, false, use4);
                let (_, fwd_e) = op_tof_counts(&bf.ops);

                let mut bi = B::new();
                let tmp = bi.alloc_n(delta);
                let ext = bi.alloc_n(delta);
                let slice = bi.alloc_n(63 + delta);
                let fsh = bi.alloc_n(6);
                let sh = bi.alloc_n(5);
                let a1 = bi.alloc();
                let cs = bi.alloc();
                let dy = bi.alloc_n(64);
                bezout_trunc::layout3_seam(&mut bi, &tmp, &ext, &slice, &fsh, &sh, None, a1, cs, &dy, false, true, false, use4);
                bezout_trunc::erase_c_seam_mbu(&mut bi, &tmp, &ext, &slice, &fsh, &sh, None, a1, cs, &dy, true, use4);
                let (_, inv_e) = op_tof_counts(&bi.ops);
                534.0 * (fwd_e + inv_e)
            };
            (m_seam_c(true), m_seam_c(false))
        };

        let fwd_2x = 2 * fwd_mc_1x;
        let inv_2x = 2 * inv_mc_1x;
        let sw_4x = 4 * sw128_1;
        let row1a_2x = fwd_2x + inv_2x + sw_4x;
        let seam_best = if cap >= 789 {
            seam_4c_2x
        } else if cap == 788 {
            let f0 = 0.40 * (56.0 / 267.0);
            (1.0 - f0) * seam_4c_2x + f0 * seam_0c_2x
        } else {
            seam_0c_2x
        };
        let row1_best = row1a_2x as f64 + seam_best;
        eprintln!(
            "{:>3} {:>2} | {:>9} {:>9} {:>7} | {:>10} | {:>9.0} {:>9.0} | {:>10.0} | {:>4}",
            cap, delta, fwd_2x, inv_2x, sw_4x, row1a_2x, seam_4c_2x, seam_0c_2x, row1_best, max_pk
        );
    }
}
