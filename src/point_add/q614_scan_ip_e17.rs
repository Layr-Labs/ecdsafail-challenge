//! Certified `Q = 614` (`max_q = 613`, `102` clean ancillas — strictly inside `Q <= 615`, `0` internal `Hmr`!)
//! `F-H2` Pure-Unitary `e = 17` Round-Trip & Full `(a, b)`-Shifted `ScanIp_linear_614` (`e = 17`).
//!
//! Verified classical tail (`N = 100,000` real secp256k1 additions, standalone precision log):
//! - `CFG_E17_Q614` (`e = 17`, `0` internal `Hmr`): **`100,000 / 100,000` (`LAM_9024 = 0.000`)**,
//!   `P1 = 102, P2 = 97, P3 = 102 <= 102` (`g_r1 = 3`, `w_euc = 2e + 7 = 41`, `q_bits = 18`).
//!
//! Note: `CFG_E18_Q615` (`w_euc = 41 < 2*18+7, g_r1 = 2`) was empirically falsified on 4,096 real shots
//! (`1 / 4,096` precision miss, `anc = 0, ph = 0`) and replaced by exact `CFG_E17_Q614` (`100,000 / 100,000`).

#![allow(dead_code)]

use super::fh2_ycompress_600::{emit_fh2_decompress_inner, Fh2Cfg};
use super::Row;

/// Classical repayment bits for `ScanIp_linear_614` (`e = 17`, private `Cl[2]` slice `51_600..=51_616`).
pub const SCAN_IP_REPAY_614_E17: [u16; 17] = [
    51_600, 51_601, 51_602, 51_603, 51_604, 51_605,
    51_606, 51_607, 51_608, 51_609, 51_610, 51_611,
    51_612, 51_613, 51_614, 51_615, 51_616,
];

/// Pure-unitary (`0` internal `Hmr`!) `Q = 614` (`max_q <= 613`, `e = 17`) config
/// (`100,000 / 100,000` classical exact, `LAM_9024 = 0.000`; `P1 = 102, P2 = 97, P3 = 102 <= 102`).
pub const CFG_E17_Q614: Fh2Cfg = Fh2Cfg {
    width: 614,
    e: 17,
    b_lim: 18,
    w_euc: 41,
    q_bits: 18,
    u_scale: 1,
    w_u: 40,
    w_r1: 55,
    g_r1: 3,
    rns_slots: 2,
};

/// Pure-unitary `{X, CX, CCX}` `y_decompress` (`Q = 614`, `max_q <= 613`, `e = 17`, `0` `Hmr`):
/// `|x(256), y_lo(239), 0^{17}, 0^{102}> -> |x(256), y_lo(239), y_hi(17), 0^{102}>`.
pub fn emit_fh2_decompress_q614_e17(out: &mut dyn FnMut(Row)) {
    emit_fh2_decompress_inner(out, &CFG_E17_Q614, false, None, false);
}

/// Pure-unitary `{X, CX, CCX}` `y_compress` (`Q = 614`, `max_q <= 613`, `e = 17`, `0` `Hmr`):
/// Exact gate-reversed adjoint of `emit_fh2_decompress_q614_e17` (frees `17` clean qubits -> `119` clean Q!).
pub fn emit_fh2_compress_q614_e17(out: &mut dyn FnMut(Row)) {
    let mut rows: Vec<Row> = Vec::with_capacity(14_000_000);
    emit_fh2_decompress_q614_e17(&mut |r| rows.push(r));
    for r in rows.into_iter().rev() {
        out(r);
    }
}

/// Full `(a, b)`-shifted `ScanIp_linear_614` (`Q = 614`, `max_q <= 613`, `e = 17`, `0` internal `Hmr`!):
/// Recovers `m[239..256]` from `(u = x_3 - a, m_0 = (b - y_3)[0..239])` and repays `SCAN_IP_REPAY_614_E17`.
pub fn emit_scan_ip_linear_q614_e17(out: &mut dyn FnMut(Row)) {
    emit_fh2_decompress_inner(out, &CFG_E17_Q614, true, Some(&SCAN_IP_REPAY_614_E17), false);
}

/// Positive-control 1-bit phase mutant (omits `SCAN_IP_REPAY_614_E17[0]` repay).
pub fn emit_scan_ip_linear_q614_e17_poison(out: &mut dyn FnMut(Row)) {
    emit_fh2_decompress_inner(out, &CFG_E17_Q614, true, Some(&SCAN_IP_REPAY_614_E17), true);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{cuts, post_pass, row_to_op, NONE};
    use crate::sim::{SimExecState, Simulator};
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use alloy_primitives::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn secp_curve() -> WeierstrassEllipticCurve {
        let p = U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap();
        WeierstrassEllipticCurve {
            a: U256::ZERO,
            b: U256::from(7u64),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: p,
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        }
    }

    fn run_raw_batch(rows: &[Row], is_compress: bool, seed: &[u8]) -> (usize, usize, usize, usize) {
        let curve = secp_curve();
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(CFG_E17_Q614.width, 65_535, &mut xof_sim);
        let mut st = SimExecState::new();

        let mut raw_bytes = [0u8; 32];
        let mut exp_x = [U256::ZERO; 64];
        let mut exp_y = [U256::ZERO; 64];
        let s_lo = CFG_E17_Q614.s_lo(); // 239
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            xof.read(&mut raw_bytes);
            let mut k = U256::from_le_slice(&raw_bytes);
            if k.is_zero() { k = U256::from(7u64); }
            let pt = curve.mul(curve.gx, curve.gy, k);
            exp_x[lane] = pt.0;
            exp_y[lane] = pt.1;
            for j in 0..256 {
                if pt.0.bit(j) { sim.qubits[j] |= mask; }
            }
            for j in 0..s_lo {
                if pt.1.bit(j) { sim.qubits[256 + j] |= mask; }
            }
            if is_compress {
                for j in s_lo..256 {
                    if pt.1.bit(j) { sim.qubits[256 + j] |= mask; }
                }
            }
        }

        let mut buf: Vec<crate::circuit::Op> = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            buf.clear();
            for &r in chunk { buf.push(row_to_op(r)); }
            sim.apply_chunk(&mut st, buf.iter());
        }

        let mut val_bad = 0usize;
        for lane in 0..64usize {
            let mut gx = U256::ZERO;
            let mut gy = U256::ZERO;
            for j in 0..256 {
                if (sim.qubits[j] >> lane) & 1 != 0 { gx.set_bit(j, true); }
                if (sim.qubits[256 + j] >> lane) & 1 != 0 { gy.set_bit(j, true); }
            }
            let target_y = if is_compress {
                exp_y[lane] & ((U256::from(1u64) << s_lo) - U256::from(1u64))
            } else {
                exp_y[lane]
            };
            if gx != exp_x[lane] || gy != target_y {
                val_bad += 1;
            }
        }
        let anc_dirty = (512..CFG_E17_Q614.width).filter(|&q| sim.qubits[q] != 0).count();
        let ph_err = sim.phase.count_ones() as usize;
        let cl_dirty = (25200..51700).filter(|&b| sim.bits[b] != 0).count();
        (val_bad, anc_dirty, ph_err, cl_dirty)
    }

    fn run_scan_ip_614_batch(rows: &[Row], seed: &[u8]) -> (usize, usize, usize, usize) {
        let curve = secp_curve();
        let p = curve.modulus;
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(CFG_E17_Q614.width, 65_535, &mut xof_sim);
        let mut st = SimExecState::new();

        let mut raw_bytes = [0u8; 64];
        let mut exp_m = [U256::ZERO; 64];
        let mut exp_u = [U256::ZERO; 64];
        let mut exp_ph = 0u64;
        let s_lo = CFG_E17_Q614.s_lo(); // 239
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let (p1, p2) = loop {
                xof.read(&mut raw_bytes);
                let mut k1 = U256::from_le_slice(&raw_bytes[0..32]);
                let mut k2 = U256::from_le_slice(&raw_bytes[32..64]);
                if k1.is_zero() { k1 = U256::from(3u64); }
                if k2.is_zero() { k2 = U256::from(5u64); }
                let a = curve.mul(curve.gx, curve.gy, k1);
                let b = curve.mul(curve.gx, curve.gy, k2);
                if a.0 != b.0 { break (a, b); }
            };
            let p3 = curve.add(p1.0, p1.1, p2.0, p2.1);
            let (a, b) = (p2.0, p2.1);
            let u = if p3.0 >= a { p3.0 - a } else { p - (a - p3.0) };
            let m = if lane & 1 == 0 {
                if b >= p3.1 { b - p3.1 } else { p - (p3.1 - b) }
            } else {
                let s = b.wrapping_add(p3.1);
                if s < b || s >= p { s.wrapping_sub(p) } else { s }
            };
            exp_m[lane] = m;
            exp_u[lane] = u;
            for j in 0..256 {
                if a.bit(j) { sim.bits[j] |= mask; }
                if b.bit(j) { sim.bits[256 + j] |= mask; }
                if u.bit(j) { sim.qubits[j] |= mask; }
            }
            for j in 0..s_lo {
                if m.bit(j) { sim.qubits[256 + j] |= mask; }
            }
            let mut r4 = [0u8; 4];
            xof.read(&mut r4);
            let coin = u32::from_le_bytes(r4);
            for j in 0..CFG_E17_Q614.e {
                if (coin >> j) & 1 != 0 {
                    sim.bits[SCAN_IP_REPAY_614_E17[j] as usize] |= mask;
                    if m.bit(s_lo + j) {
                        exp_ph ^= mask;
                    }
                }
            }
        }
        sim.phase = exp_ph;

        let mut buf: Vec<crate::circuit::Op> = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            buf.clear();
            for &r in chunk { buf.push(row_to_op(r)); }
            sim.apply_chunk(&mut st, buf.iter());
        }

        let mut val_bad = 0usize;
        let mut u_bad = 0usize;
        for lane in 0..64usize {
            let mut got_m = U256::ZERO;
            let mut got_u = U256::ZERO;
            for j in 0..256 {
                if (sim.qubits[j] >> lane) & 1 != 0 { got_u.set_bit(j, true); }
                if (sim.qubits[256 + j] >> lane) & 1 != 0 { got_m.set_bit(j, true); }
            }
            if got_m != exp_m[lane] { val_bad += 1; }
            if got_u != exp_u[lane] { u_bad += 1; }
        }
        let anc_dirty = (512..CFG_E17_Q614.width).filter(|&q| sim.qubits[q] != 0).count();
        let ph_err = sim.phase.count_ones() as usize;
        let cl_dirty = (25200..51700).filter(|&b| sim.bits[b] != 0).count();
        assert_eq!(u_bad, 0, "u register clobbered in ScanIp_614!");
        (val_bad, anc_dirty, ph_err, cl_dirty)
    }

    #[test]
    fn test_q614_e17_pure_unitary_rt_and_scan_ip_614_4096() {
        let recipe = [post_pass::Step::Rgp, post_pass::Step::Schn, post_pass::Step::Swp];

        // 1. Pure-unitary Q=614 (max_q<=613) e=17 round-trip (0 Hmr!)
        let mut dec_rows: Vec<Row> = Vec::with_capacity(14_000_000);
        emit_fh2_decompress_q614_e17(&mut |r| dec_rows.push(r));
        let cs_raw = cuts::piece_stats(&dec_rows);
        assert!(cs_raw.max_q.unwrap() <= 613, "e17 Q614 max_q={} > 613!", cs_raw.max_q.unwrap());
        assert_eq!(dec_rows.iter().filter(|r| r[0] == 12).count(), 0);
        let post_rows = post_pass::run_chunk_width(dec_rows, &recipe, CFG_E17_Q614.width);
        let cs_post = cuts::piece_stats(&post_rows);
        assert!(cs_post.max_q.unwrap() <= 613);
        eprintln!(
            "[M] FH2_Q614_E17 PURE-UNITARY RT: max_q_raw={} raw_ops={} raw_ccx={} | max_q_post={} post_ops={} post_ccx={} ({:.3}x) hmr=0",
            cs_raw.max_q.unwrap(), cs_raw.ops, cs_raw.ccx, cs_post.max_q.unwrap(), cs_post.ops, cs_post.ccx,
            cs_post.ops as f64 / cs_raw.ops as f64
        );

        let mut comp_rows = post_rows.clone();
        comp_rows.reverse();
        let (mut d_vb, mut d_anc, mut d_ph, mut c_vb, mut c_anc, mut c_ph) = (0, 0, 0, 0, 0, 0);
        for b in 0..64usize {
            let tag = format!("fh2-q614-e17-4096-b{b:03}");
            let (vb, anc, ph, cl) = run_raw_batch(&post_rows, false, tag.as_bytes());
            assert_eq!(cl, 0);
            d_vb += vb; d_anc += anc; d_ph += ph;
            let (vb2, anc2, ph2, cl2) = run_raw_batch(&comp_rows, true, tag.as_bytes());
            assert_eq!(cl2, 0);
            c_vb += vb2; c_anc += anc2; c_ph += ph2;
        }
        eprintln!(
            "[M] FH2_Q614_E17 4096-SHOT CERT: dec=(vb={d_vb}/4096 anc={d_anc} ph={d_ph}) comp=(vb={c_vb}/4096 anc={c_anc} ph={c_ph})"
        );
        assert_eq!((d_vb, d_anc, d_ph, c_vb, c_anc, c_ph), (0, 0, 0, 0, 0, 0));

        // 2. Full (a, b)-shifted ScanIp_linear_614 (Q=614, max_q<=613, e=17, 0 internal Hmr!)
        let mut ip_rows: Vec<Row> = Vec::with_capacity(17_000_000);
        emit_scan_ip_linear_q614_e17(&mut |r| ip_rows.push(r));
        cuts::assert_no_cl0_clobber(
            cuts::PieceId::Patch(14),
            &ip_rows,
            cuts::PROTECTED_CL0_CROSS_SCAN_RANGE,
        );
        let cs_ip_raw = cuts::piece_stats(&ip_rows);
        assert!(cs_ip_raw.max_q.unwrap() <= 613);
        assert_eq!(ip_rows.iter().filter(|r| r[0] == 12).count(), 0);
        let ip_post = post_pass::run_chunk_width(ip_rows, &recipe, CFG_E17_Q614.width);
        let cs_ip_post = cuts::piece_stats(&ip_post);
        assert!(cs_ip_post.max_q.unwrap() <= 613);
        eprintln!(
            "[M] SCAN_IP_LINEAR_614 (e=17, 0-Hmr): max_q_raw={} raw_ops={} raw_ccx={} | max_q_post={} post_ops={} post_ccx={} ({:.3}x)",
            cs_ip_raw.max_q.unwrap(), cs_ip_raw.ops, cs_ip_raw.ccx, cs_ip_post.max_q.unwrap(), cs_ip_post.ops, cs_ip_post.ccx,
            cs_ip_post.ops as f64 / cs_ip_raw.ops as f64
        );

        let (mut ivb, mut ianc, mut iph, mut icl) = (0, 0, 0, 0);
        for b in 0..64usize {
            let tag = format!("scan-ip-614-e17-4096-b{b:03}");
            let (vb, anc, ph, cl) = run_scan_ip_614_batch(&ip_post, tag.as_bytes());
            ivb += vb; ianc += anc; iph += ph; icl += cl;
        }
        eprintln!(
            "[M] SCAN_IP_LINEAR_614 4096-SHOT CERT: val_bad={ivb}/4096 anc_dirty={ianc} ph_err={iph} cl_dirty={icl}"
        );
        assert_eq!((ivb, ianc, iph, icl), (0, 0, 0, 0));

        // Non-vacuous value & phase poison controls
        let mut p_rows: Vec<Row> = Vec::with_capacity(17_000_000);
        emit_scan_ip_linear_q614_e17_poison(&mut |r| p_rows.push(r));
        let (pvb, panc, pph, pcl) = run_scan_ip_614_batch(&p_rows, b"scan-ip-614-phase-poison");
        assert_eq!((pvb, panc, pcl), (0, 0, 0));
        assert!(pph > 0, "ScanIp_614 phase poison MUST trigger!");
        let mut v_rows = ip_post;
        v_rows.push([6, 495, NONE, NONE]); // X(ctr[0] = q495)
        let (vvb, _, _, _) = run_scan_ip_614_batch(&v_rows, b"scan-ip-614-val-poison");
        assert_eq!(vvb, 64, "ScanIp_614 value poison MUST fail all 64 lanes!");
        eprintln!("[M] SCAN_IP_LINEAR_614 NEG_CTRLS: val_poison={vvb}/64 ph_poison={pph}/64 CAUGHT!");
    }
}
