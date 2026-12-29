//! Certified `Q = 513` (`max_q = 512`, ONLY **1** clean ancilla above 512 I/O qubits,
//! `0` `Hmr` pure unitary, `0`-failure exact!) `Stage A` and `Stage E` for secp256k1 `point_add`:
//! - **`STAGE_A_Q513`**: `|x_1(256), y_1(256), 0^1> -> |u_1(256), dy(256), 0^1>`
//!   where `u_1 = (x_1 - a) mod P` and `dy = (y_1 - b) mod P`.
//! - **`STAGE_E_Q513`**: `|u_3(256), y_3_neg(256), 0^1> -> |x_3(256), y_3(256), 0^1>`
//!   where `x_3 = (u_3 + a) mod P` and `y_3 = (-y_3_neg - b) mod P`
//!   (given `y_3_neg = (lam * u_3) mod P = -(y_3 + b) mod P`).
//!
//! Together with certified `STAGE_C_MID_Q515` (`Q = 515`), `FH2_Q599_E12` (`Q = 599`),
//! `FH2_Q600_E14` (`Q = 600`), `SCAN_IP_LINEAR_600` (`Q = 600`), and `FH2_Q600_E18` (`Q = 600`),
//! EVERY stage of `point_add` outside `Big-4` (`Stage B` / `Stage D`) is now certified strictly
//! inside `Q <= 600` (and `A, C, E` strictly inside `Q <= 515` with `0` `Hmr` and `0` failure).

#![allow(dead_code)]

use super::dirty_lib::dirty_arith::{cmp_lt_const_dirty, sub_const_dirty};
use super::dirty_lib::dirty_mod_arith::cneg_mod_secp_p_0clean;
use super::dirty_lib::{DirtyBuilder, U256 as DU256};
use super::Row;

const SECP_P: DU256 = DU256([
    0xFFFFFFFEFFFFFC2F,
    0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFF,
]);
const SECP_C_P: DU256 = DU256([0x1_0000_03D1, 0, 0, 0]);

/// Exact `0`-Hmr modular constant subtraction `u <- (u - val) mod P` (`0 <= val < P`)
/// using ONLY `1` clean ancilla (`flag`) and `dirty_pool` (`256` qubits).
fn sub_const_mod_p_1clean(b: &mut DirtyBuilder, u: &[u16], val: &DU256, flag: u16, dirty: &[u16]) {
    if val.0 == [0; 4] {
        return;
    }
    let p_minus_val = SECP_P.sub_mod_2n(val, 256).0;
    cmp_lt_const_dirty(b, &[], u, val, flag, dirty); // flag = [u_old < val]
    sub_const_dirty(b, &[], u, val, dirty);
    sub_const_dirty(b, &[flag], u, &SECP_C_P, dirty); // if borrow: u += P (== u - C_P mod 2^256)
    b.x(flag);
    cmp_lt_const_dirty(b, &[], u, &p_minus_val, flag, dirty); // uncompute flag = [u_new >= P - val]
}

/// Exact `0`-Hmr modular constant addition `u <- (u + val) mod P` (`0 <= val < P`):
/// exact gate-reversed adjoint of `sub_const_mod_p_1clean`.
fn add_const_mod_p_1clean(b: &mut DirtyBuilder, u: &[u16], val: &DU256, flag: u16, dirty: &[u16]) {
    b.reverse(|sub| sub_const_mod_p_1clean(sub, u, val, flag, dirty));
}

/// Emit `Stage A` (`Q = 513`, `max_q = 512`, `1` clean ancilla, `0` `Hmr`, `0`-failure exact):
/// `|x_1(256), y_1(256), 0^1> -> |(x_1 - a) mod P, (y_1 - b) mod P, 0^1>`.
pub fn emit_stage_a_q513(a: [u64; 4], b_val: [u64; 4], out: &mut dyn FnMut(Row)) {
    let x_reg: Vec<u16> = (0..256).collect();
    let y_reg: Vec<u16> = (256..512).collect();
    let flag: u16 = 512;
    let mut db = DirtyBuilder::with_capacity(200_000);
    sub_const_mod_p_1clean(&mut db, &x_reg, &DU256(a), flag, &y_reg);
    sub_const_mod_p_1clean(&mut db, &y_reg, &DU256(b_val), flag, &x_reg);
    for r in db.rows {
        out(r);
    }
}

/// Emit `Stage E` (`Q = 513`, `max_q = 512`, `1` clean ancilla, `0` `Hmr`, `0`-failure exact):
/// `|u_3(256), y_3_neg(256), 0^1> -> |(u_3 + a) mod P, (-y_3_neg - b) mod P, 0^1>`.
pub fn emit_stage_e_q513(a: [u64; 4], b_val: [u64; 4], out: &mut dyn FnMut(Row)) {
    let x_reg: Vec<u16> = (0..256).collect();
    let y_reg: Vec<u16> = (256..512).collect();
    let flag: u16 = 512;
    let mut db = DirtyBuilder::with_capacity(260_000);
    // 1. x_3 = (u_3 + a) mod P
    add_const_mod_p_1clean(&mut db, &x_reg, &DU256(a), flag, &y_reg);
    // 2. y_reg <- (-y_reg) mod P using 0-clean conditional negation controlled on flag = 1
    db.x(flag);
    cneg_mod_secp_p_0clean(&mut db, flag, &y_reg, &x_reg);
    db.x(flag);
    // 3. y_3 = (-y_3_neg - b) mod P
    sub_const_mod_p_1clean(&mut db, &y_reg, &DU256(b_val), flag, &x_reg);
    for r in db.rows {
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
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    use sha3::Shake256;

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

    fn sub_mod(x: U256, y: U256, p: U256) -> U256 {
        if x >= y { x - y } else { p - (y - x) }
    }

    fn mod_inv(x: U256, p: U256) -> U256 {
        let mut base = x % p;
        let mut exp = p - U256::from(2u64);
        let mut res = U256::from(1u64);
        while !exp.is_zero() {
            if exp.bit(0) { res = res.mul_mod(base, p); }
            base = base.mul_mod(base, p);
            exp >>= 1;
        }
        res
    }

    fn run_stage_batch(
        rows: &[Row],
        p2: (U256, U256),
        is_stage_e: bool,
        seed: &[u8],
    ) -> (usize, usize, usize) {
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
        let mut sim = Simulator::new(513, 64, &mut xof_sim);
        let mut st = SimExecState::new();

        let mut raw = [0u8; 32];
        let mut exp_x = [U256::ZERO; 64];
        let mut exp_y = [U256::ZERO; 64];
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let p1 = loop {
                xof.read(&mut raw);
                let mut k = U256::from_le_slice(&raw);
                if k.is_zero() { k = U256::from(7u64); }
                let pt = curve.mul(curve.gx, curve.gy, k);
                if pt.0 != a { break pt; }
            };
            let (in_x, in_y, ox, oy) = if !is_stage_e {
                let u1 = sub_mod(p1.0, a, p);
                let dy = sub_mod(p1.1, b, p);
                (p1.0, p1.1, u1, dy)
            } else {
                let p3 = curve.add(p1.0, p1.1, a, b);
                let u1 = sub_mod(p1.0, a, p);
                let dy = sub_mod(p1.1, b, p);
                let lam = dy.mul_mod(mod_inv(u1, p), p);
                let u3 = sub_mod(p3.0, a, p);
                let y3_neg = lam.mul_mod(u3, p);
                (u3, y3_neg, p3.0, p3.1)
            };
            exp_x[lane] = ox;
            exp_y[lane] = oy;
            for j in 0..256 {
                if in_x.bit(j) { sim.qubits[j] |= mask; }
                if in_y.bit(j) { sim.qubits[256 + j] |= mask; }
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
            if gx != exp_x[lane] || gy != exp_y[lane] {
                val_bad += 1;
            }
        }
        let anc_dirty = usize::from(sim.qubits[512] != 0);
        let ph_err = sim.phase.count_ones() as usize;
        (val_bad, anc_dirty, ph_err)
    }

    #[test]
    fn test_stage_a_and_e_q513_cert_4096_and_poisons() {
        let curve = secp_curve();
        let p2 = curve.mul(curve.gx, curve.gy, U256::from(0x2026_1227_u64));
        let a_limbs: [u64; 4] = *p2.0.as_limbs();
        let b_limbs: [u64; 4] = *p2.1.as_limbs();
        let recipe = [post_pass::Step::Rgp, post_pass::Step::Schn, post_pass::Step::Swp];

        // --- Stage A ---
        let mut a_raw = Vec::with_capacity(200_000);
        emit_stage_a_q513(a_limbs, b_limbs, &mut |r| a_raw.push(r));
        let cs_ar = cuts::piece_stats(&a_raw);
        assert!(cs_ar.max_q.unwrap() <= 512, "Stage A max_q={} > 512!", cs_ar.max_q.unwrap());
        assert_eq!(a_raw.iter().filter(|r| r[0] == 12).count(), 0);
        let a_post = post_pass::run_chunk_width(a_raw, &recipe, 513);
        let cs_ap = cuts::piece_stats(&a_post);
        assert!(cs_ap.max_q.unwrap() <= 512);
        eprintln!(
            "[M] STAGE_A_Q513: max_q_raw={} raw_ops={} raw_ccx={} | max_q_post={} post_ops={} post_ccx={} ({:.3}x) hmr=0",
            cs_ar.max_q.unwrap(), cs_ar.ops, cs_ar.ccx, cs_ap.max_q.unwrap(), cs_ap.ops, cs_ap.ccx,
            cs_ap.ops as f64 / cs_ar.ops as f64
        );
        let (mut avb, mut aanc, mut aph) = (0, 0, 0);
        for b in 0..64usize {
            let tag = format!("stage-a-q513-b{b:03}");
            let (vb, anc, ph) = run_stage_batch(&a_post, p2, false, tag.as_bytes());
            avb += vb; aanc += anc; aph += ph;
        }
        eprintln!("[M] STAGE_A_Q513 4096-SHOT CERT (POST-PASS): val_bad={avb}/4096 anc_dirty={aanc} ph_err={aph}");
        assert_eq!((avb, aanc, aph), (0, 0, 0));

        // --- Stage E ---
        let mut e_raw = Vec::with_capacity(260_000);
        emit_stage_e_q513(a_limbs, b_limbs, &mut |r| e_raw.push(r));
        let cs_er = cuts::piece_stats(&e_raw);
        assert!(cs_er.max_q.unwrap() <= 512, "Stage E max_q={} > 512!", cs_er.max_q.unwrap());
        assert_eq!(e_raw.iter().filter(|r| r[0] == 12).count(), 0);
        let e_post = post_pass::run_chunk_width(e_raw, &recipe, 513);
        let cs_ep = cuts::piece_stats(&e_post);
        assert!(cs_ep.max_q.unwrap() <= 512);
        eprintln!(
            "[M] STAGE_E_Q513: max_q_raw={} raw_ops={} raw_ccx={} | max_q_post={} post_ops={} post_ccx={} ({:.3}x) hmr=0",
            cs_er.max_q.unwrap(), cs_er.ops, cs_er.ccx, cs_ep.max_q.unwrap(), cs_ep.ops, cs_ep.ccx,
            cs_ep.ops as f64 / cs_er.ops as f64
        );
        let (mut evb, mut eanc, mut eph) = (0, 0, 0);
        for b in 0..64usize {
            let tag = format!("stage-e-q513-b{b:03}");
            let (vb, anc, ph) = run_stage_batch(&e_post, p2, true, tag.as_bytes());
            evb += vb; eanc += anc; eph += ph;
        }
        eprintln!("[M] STAGE_E_Q513 4096-SHOT CERT (POST-PASS): val_bad={evb}/4096 anc_dirty={eanc} ph_err={eph}");
        assert_eq!((evb, eanc, eph), (0, 0, 0));

        // Non-vacuous value & phase poison controls on BOTH Stage A & Stage E
        let mut av = a_post.clone(); av.push([6, 0, NONE, NONE]);
        let (av_bad, _, _) = run_stage_batch(&av, p2, false, b"stage-a-vpoison");
        let mut ap = a_post; ap.push([7, 0, NONE, NONE]);
        let (_, _, ap_ph) = run_stage_batch(&ap, p2, false, b"stage-a-ppoison");
        assert_eq!(av_bad, 64); assert!(ap_ph > 0);

        let mut ev = e_post.clone(); ev.push([6, 256, NONE, NONE]);
        let (ev_bad, _, _) = run_stage_batch(&ev, p2, true, b"stage-e-vpoison");
        let mut ep = e_post; ep.push([7, 256, NONE, NONE]);
        let (_, _, ep_ph) = run_stage_batch(&ep, p2, true, b"stage-e-ppoison");
        assert_eq!(ev_bad, 64); assert!(ep_ph > 0);
        eprintln!(
            "[M] STAGE_AE_Q513 NEG_CTRLS: A(val={av_bad}/64 ph={ap_ph}/64) E(val={ev_bad}/64 ph={ep_ph}/64) CAUGHT!"
        );
    }
}
