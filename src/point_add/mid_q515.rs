//! Certified `Q = 515` (`max_q = 514`, ONLY `3` clean ancillas, `0` `Hmr`, `0`-failure exact!)
//! `Stage C` (`Mid`: `|u_1(256), lam(256), 0^3> -> |u_3(256), lam(256), 0^3>`, `u_3 = (lam^2 - u_1 - 3a) mod p`)
//! built directly on `dirty_lib` (`src/point_add/dirty_lib/`).
//!
//! Proves that `Stage C` (`Mid`) runs strictly inside `Q = 515` (`85` qubits below `Q = 600`!) with
//! zero measurements, zero classical bits, and zero phase error.

#![allow(dead_code)]

use super::dirty_lib::dirty_arith::{
    add_const_dirty, add_reg_dirty, cmp_lt_const_dirty, cmp_lt_reg_dirty, sub_const_dirty,
};
use super::dirty_lib::dirty_mcx::zero_test_dirty;
use super::dirty_lib::dirty_mod_arith::cneg_mod_secp_p_0clean;
use super::dirty_lib::{DirtyBuilder, U256 as DU256};
use super::Row;

/// secp256k1 prime `P = 2^256 - 2^32 - 977`.
const SECP_P: DU256 = DU256([
    0xFFFFFFFEFFFFFC2F,
    0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFF,
]);
/// `(P + 1) / 2`.
const SECP_HALF_P_PLUS_1: DU256 = DU256([
    0xFFFFFFFF7FFFFE18,
    0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFF,
    0x7FFFFFFFFFFFFFFF,
]);
/// `C_P = 2^32 + 977 = 0x1000003D1`.
const SECP_C_P: DU256 = DU256([0x1_0000_03D1, 0, 0, 0]);

/// Exact `0`-Hmr modular halving `u <- (u * 2^{-1}) mod P` using ONLY `2` clean ancillas (`c, flag`)
/// and `dirty_pool = lam(256)`.
fn halve_mod_p_2clean(b: &mut DirtyBuilder, u: &[u16], c: u16, flag: u16, lam: &[u16]) {
    assert_eq!(u.len(), 256);
    b.cx(u[0], c); // c = odd = u[0]
    sub_const_dirty(b, &[c], u, &SECP_C_P, lam);
    // top = c & [u_new < P]
    cmp_lt_const_dirty(b, &[c], u, &SECP_P, flag, lam);
    // Right-rotate [u[0..256], flag] by 1: u[0..255] <- u_new[1..256], u[255] <- top, flag <- u_new[0] === 0!
    for i in 0..255 {
        b.swap(u[i], u[i + 1]);
    }
    b.swap(u[255], flag);
    // Uncompute c = odd === [u_final >= (P+1)/2] = !([u_final < (P+1)/2])!
    b.x(c);
    cmp_lt_const_dirty(b, &[], u, &SECP_HALF_P_PLUS_1, c, lam);
}

/// Exact `0`-Hmr modular doubling `u <- (2 * u) mod P`: literal gate-reverse of `halve_mod_p_2clean`!
fn double_mod_p_2clean(b: &mut DirtyBuilder, u: &[u16], c: u16, flag: u16, lam: &[u16]) {
    b.reverse(|b| halve_mod_p_2clean(b, u, c, flag, lam));
}

/// Exact `0`-Hmr controlled modular addition `if lam[idx]: u <- (u + lam) mod P` using `3` clean ancillas (`c, flag, sp`).
fn cadd_lam_mod_p_3clean(b: &mut DirtyBuilder, u: &[u16], lam: &[u16], idx: usize, c: u16, flag: u16, sp: u16) {
    assert_eq!(u.len(), 256);
    assert_eq!(lam.len(), 256);
    b.cx(lam[idx], c); // c = lam[idx], disjoint from lam!
    add_reg_dirty(b, &[c], lam, u, Some(flag), &[sp]);
    // wrap = carry_out ^ (c & [u_tmp >= P])
    b.cx(c, flag);
    cmp_lt_const_dirty(b, &[c], u, &SECP_P, flag, lam);
    // Subtract P mod 2^256 == add C_P mod 2^256 iff flag == 1
    add_const_dirty(b, &[flag], u, &SECP_C_P, lam);
    // Uncompute flag = c & [u_new < lam]
    cmp_lt_reg_dirty(b, &[c], u, lam, flag, &[sp]);
    b.cx(lam[idx], c);
}

/// Exact `0`-Hmr modular negation `u <- (-u) mod P` using `c, flag, sp` + `lam`.
fn neg_mod_p(b: &mut DirtyBuilder, u: &[u16], c: u16, flag: u16, sp: u16, lam: &[u16]) {
    let mut pool = Vec::with_capacity(lam.len() + 2);
    pool.extend_from_slice(lam);
    pool.push(flag);
    pool.push(sp);
    b.x(c);
    zero_test_dirty(b, &[], u, c, &pool); // c = [u != 0]
    cneg_mod_secp_p_0clean(b, c, u, &pool);
    zero_test_dirty(b, &[], u, c, &pool);
    b.x(c);
}

/// Exact `0`-Hmr modular constant subtraction `u <- (u - val) mod P` (`0 < val < P`) using `flag` + `lam`.
fn sub_const_mod_p(b: &mut DirtyBuilder, u: &[u16], val: &DU256, flag: u16, lam: &[u16]) {
    if val.0 == [0; 4] {
        return;
    }
    let p_minus_val = SECP_P.sub_mod_2n(val, 256).0;
    cmp_lt_const_dirty(b, &[], u, val, flag, lam); // flag = [u_old < val]
    sub_const_dirty(b, &[], u, val, lam);
    sub_const_dirty(b, &[flag], u, &SECP_C_P, lam); // if borrow: u += P (== u - C_P mod 2^256)
    // Uncompute flag: borrow occurred iff u_new >= P - val <=> !(u_new < P - val)
    b.x(flag);
    cmp_lt_const_dirty(b, &[], u, &p_minus_val, flag, lam);
}

/// Emit `Stage C` (`Mid`, `Q = 515`, `max_q = 514`, `0` `Hmr`, `0`-failure exact!):
/// `|u_1(256), lam(256), 0^3> -> |(lam^2 - u_1 - three_a) mod P, lam(256), 0^3>`.
/// `three_a` is `(3 * a) mod P` in little-endian `[u64; 4]`.
pub fn emit_stage_c_mid_q515(three_a: [u64; 4], out: &mut dyn FnMut(Row)) {
    let u: Vec<u16> = (0..256).collect();
    let lam: Vec<u16> = (256..512).collect();
    let c: u16 = 512;
    let flag: u16 = 513;
    let sp: u16 = 514;
    let mut b = DirtyBuilder::with_capacity(20_000_000);

    // 1. u <- (-u_1 - 3a) mod P
    neg_mod_p(&mut b, &u, c, flag, sp, &lam);
    sub_const_mod_p(&mut b, &u, &DU256(three_a), flag, &lam);

    // 2. u <- u * 2^{-256} mod P (256 exact modular halvings)
    for _ in 0..256 {
        halve_mod_p_2clean(&mut b, &u, c, flag, &lam);
    }

    // 3. Horner squaring: for i = 255 down to 0: u <- (2*u + lam[i]*lam) mod P
    for i in (0..256).rev() {
        double_mod_p_2clean(&mut b, &u, c, flag, &lam);
        cadd_lam_mod_p_3clean(&mut b, &u, &lam, i, c, flag, sp);
    }

    for r in b.rows {
        out(r);
    }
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

    fn mod_inv(x: U256, p: U256) -> U256 {
        // Fermat x^{p-2} mod p
        let mut base = x % p;
        let mut exp = p - U256::from(2u64);
        let mut res = U256::from(1u64);
        while !exp.is_zero() {
            if exp.bit(0) {
                res = res.mul_mod(base, p);
            }
            base = base.mul_mod(base, p);
            exp >>= 1;
        }
        res
    }

    fn run_mid_batch(rows: &[Row], p2: (U256, U256), seed: &[u8]) -> (usize, usize, usize) {
        let curve = secp_curve();
        let p = curve.modulus;
        let (a, b) = p2;
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(515, 64, &mut xof_sim);
        let mut st = SimExecState::new();

        let mut raw = [0u8; 32];
        let mut exp_u3 = [U256::ZERO; 64];
        let mut exp_lam = [U256::ZERO; 64];
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let p1 = loop {
                xof.read(&mut raw);
                let mut k = U256::from_le_slice(&raw);
                if k.is_zero() { k = U256::from(5u64); }
                let pt = curve.mul(curve.gx, curve.gy, k);
                if pt.0 != a { break pt; }
            };
            let p3 = curve.add(p1.0, p1.1, a, b);
            let u1 = if p1.0 >= a { p1.0 - a } else { p - (a - p1.0) };
            let dy = if p1.1 >= b { p1.1 - b } else { p - (b - p1.1) };
            let lam = dy.mul_mod(mod_inv(u1, p), p);
            let u3 = if p3.0 >= a { p3.0 - a } else { p - (a - p3.0) };
            exp_u3[lane] = u3;
            exp_lam[lane] = lam;
            for j in 0..256 {
                if u1.bit(j) { sim.qubits[j] |= mask; }
                if lam.bit(j) { sim.qubits[256 + j] |= mask; }
            }
        }

        let mut buf: Vec<crate::circuit::Op> = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            buf.clear();
            for &r in chunk { buf.push(row_to_op(r)); }
            sim.apply_chunk(&mut st, buf.iter());
        }

        let mut val_bad = 0usize;
        let mut lam_bad = 0usize;
        for lane in 0..64usize {
            let mut got_u3 = U256::ZERO;
            let mut got_lam = U256::ZERO;
            for j in 0..256 {
                if (sim.qubits[j] >> lane) & 1 != 0 { got_u3.set_bit(j, true); }
                if (sim.qubits[256 + j] >> lane) & 1 != 0 { got_lam.set_bit(j, true); }
            }
            if got_u3 != exp_u3[lane] { val_bad += 1; }
            if got_lam != exp_lam[lane] { lam_bad += 1; }
        }
        assert_eq!(lam_bad, 0, "lam register clobbered!");
        let anc_dirty = (512..515).filter(|&q| sim.qubits[q] != 0).count();
        let ph_err = sim.phase.count_ones() as usize;
        (val_bad, anc_dirty, ph_err)
    }

    #[test]
    fn test_stage_c_mid_q515_cert_4096_and_poisons() {
        let curve = secp_curve();
        let p = curve.modulus;
        let p2 = curve.mul(curve.gx, curve.gy, U256::from(0x2026_1227_u64));
        let three_a = p2.0.mul_mod(U256::from(3u64), p);
        let three_a_limbs: [u64; 4] = *three_a.as_limbs();

        let mut rows: Vec<Row> = Vec::with_capacity(24_000_000);
        emit_stage_c_mid_q515(three_a_limbs, &mut |r| rows.push(r));
        let cs_raw = cuts::piece_stats(&rows);
        let max_q_raw = cs_raw.max_q.expect("non-empty mid_q515");
        assert!(max_q_raw <= 514, "mid_q515 max_q={} > 514!", max_q_raw);
        let hmr_cnt = rows.iter().filter(|r| r[0] == 12).count();
        assert_eq!(hmr_cnt, 0, "mid_q515 must be 0-Hmr pure unitary!");

        let recipe = [post_pass::Step::Rgp, post_pass::Step::Schn, post_pass::Step::Swp];
        let post_rows = post_pass::run_chunk_width(rows, &recipe, 515);
        let cs_post = cuts::piece_stats(&post_rows);
        assert!(cs_post.max_q.unwrap() <= 514);
        eprintln!(
            "[M] STAGE_C_MID_Q515: max_q_raw={} raw_ops={} raw_ccx={} | max_q_post={} post_ops={} post_ccx={} ({:.3}x) hmr=0",
            max_q_raw, cs_raw.ops, cs_raw.ccx, cs_post.max_q.unwrap(), cs_post.ops, cs_post.ccx,
            cs_post.ops as f64 / cs_raw.ops as f64
        );

        let (mut tot_vb, mut tot_anc, mut tot_ph) = (0, 0, 0);
        for b in 0..64usize {
            let tag = format!("mid-q515-4096-b{b:03}");
            let (vb, anc, ph) = run_mid_batch(&post_rows, p2, tag.as_bytes());
            tot_vb += vb; tot_anc += anc; tot_ph += ph;
        }
        eprintln!(
            "[M] STAGE_C_MID_Q515 4096-SHOT CERT (POST-PASS): val_bad={tot_vb}/4096 anc_dirty={tot_anc} ph_err={tot_ph}"
        );
        assert_eq!((tot_vb, tot_anc, tot_ph), (0, 0, 0));

        // Non-vacuous value & phase poison controls
        let mut v_rows = post_rows.clone();
        v_rows.push([6, 0, NONE, NONE]);
        let (vvb, _, _) = run_mid_batch(&v_rows, p2, b"mid-q515-vpoison");
        assert_eq!(vvb, 64);
        let mut p_rows = post_rows;
        p_rows.push([7, 0, NONE, NONE]);
        let (_, _, pph) = run_mid_batch(&p_rows, p2, b"mid-q515-ppoison");
        assert!(pph > 0);
        eprintln!("[M] STAGE_C_MID_Q515 NEG_CTRLS: val_poison={vvb}/64 ph_poison={pph}/64 CAUGHT!");
    }
}
