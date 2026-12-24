//! End-to-end `Q = 640` (`peak == width == 640`) reversible secp256k1 point-addition assembly.
//!
//! Architecture (`Q = 640`, 18 stages):
//!   - Walks 1..4 (`Q_eff = 650`, `e_w = 10` Hmr-erased low bits of `y` on Walks 1..3, `e4 = 24` on Walk 4):
//!     paired `sub100m_inv_sched(650)` + `play_product_pair` / `undo_staged_pair`, giving `extra = 9` clean wires
//!     at `tprev` boundaries (`640 - (256 + 128 + 1 + 246) = 9` exact!).
//!   - `erase_tprev_128` / `restore_tprev_128`: frees all `128` `tprev` wires between walks (`x[128..256]`).
//!   - Big-4 (`2x mul_128_mod_p` + `2x div_128_mod_p`) with `e_mid = 4` -> **`131` clean wires (`n_cache = 2`!)**.
//!   - 7 `Chli-Pruefer` quadratic scans (`E1, F18, Fp17, E5` at `e = 4`; `ScanB, ScanI, ScanBp` at `e = 10`
//!     with zero-bias rounding and `Bruch-Buegel` phase-paid uncomputation) + `scan_ip_linear` (`e = 24`).

#![allow(dead_code)]

use crate::circuit::{BitId, QubitId as Q};
use super::arith::{down_m, up_m, Dm};
use super::big4::{div_128_mod_p, mul_128_mod_p};
use super::sub100m_big4_fast::{mul_128_tight_hmr, repay_mul_phase_128};
use super::builder::{B, G};
use super::chli_pruefer::chli_pruefer_scan;
use super::lehmer_inv::{add_const_u64, ColSpec};
use super::lehmer_pl::{
    h_col_256, lehmer_outer_q_cap, lehmer_q_cap, set_lehmer_outer_q_cap, set_lehmer_q_cap,
    sub100m_inv_sched,
};
use super::modp_frogdrop::{ctrl_neg_nm, C};
use super::pointadd_frogdrop::{inverse_reflection, sq_horner};
use super::sub100m_scan::{scan_ip_linear, Rns10ClCache, ScanInputs, ScanKind};
use super::sub100m_scan_fast::ClModPCache;
use super::sub100m_tprev::{erase_tprev_128, restore_tprev_128};

pub const Q640_CAP: usize = 640;
pub const Q640_E_WALK: usize = 10; // Q_eff = 650 -> extra = 9 clean wires for erase/restore_tprev!
pub const Q640_E_MID: usize = 4;   // clean = 127 + 4 = 131 -> Big-4 full n_cache = 2!
pub const Q640_E_IP: usize = 12;   // High-precision ScanIp linear recovery at Q = 640 (clean = 128)!

/// Narrow 69-wire exact `z <- (z - c) mod p` (`sub=true`) or `z <- (z + c) mod p` (`sub=false`)
/// for classical 256-bit `c` (`BitId`), using 4x64-bit Cuccaro chunks + full 256-bit `add_const_u64(C)`.
/// Requires `clean.len() >= 69`, `dirty.len() >= 256`.
pub(crate) fn modadd_cl_narrow(
    b: &mut B,
    z: &[Q],
    c: &[BitId],
    sub: bool,
    clean: &[Q],
    dirty: &[Q],
) {
    assert_eq!(z.len(), 256);
    assert_eq!(c.len(), 256);
    assert!(clean.len() >= 69, "modadd_cl_narrow needs >= 69 clean wires, got {}", clean.len());
    assert!(dirty.len() >= 256, "modadd_cl_narrow needs >= 256 dirty wires, got {}", dirty.len());

    let t = &clean[0..64];
    let f1 = clean[64];
    let f2 = clean[65];
    let f3 = clean[66];
    let fk = clean[67];
    let c0 = clean[68];

    let load_bits = |b: &mut B, dst: &[Q], cb: &[BitId]| {
        for (&q, &bit) in dst.iter().zip(cb) {
            b.x_if(q, bit);
        }
    };
    let chunk = |b: &mut B, zz: &[Q], cb: &[BitId], cin: Q, cout: Q, cmpl: bool, write: bool| {
        load_bits(b, t, cb);
        let u = up_m(b, zz, t, cin, cmpl);
        b.play(&u, false);
        b.cx(t[63], cout);
        let d = down_m(b, zz, t, cin, if write { Dm::Sum } else { Dm::Restore }, cmpl);
        b.play(&d, false);
        load_bits(b, t, cb);
    };

    // 1. z +-= c (mod 2^256), recording chunk carries f1, f2, f3, fk
    chunk(b, &z[0..64], &c[0..64], c0, f1, sub, true);
    chunk(b, &z[64..128], &c[64..128], f1, f2, sub, true);
    chunk(b, &z[128..192], &c[128..192], f2, f3, sub, true);
    chunk(b, &z[192..256], &c[192..256], f3, fk, sub, true);

    // 2. Erase intermediate carries f3, f2, f1
    chunk(b, &z[128..192], &c[128..192], f2, f3, !sub, false);
    chunk(b, &z[64..128], &c[64..128], f1, f2, !sub, false);
    chunk(b, &z[0..64], &c[0..64], c0, f1, !sub, false);

    // 3. Fold fk * C across all 256 bits (`+C` on add wrap, `-C` on sub borrow)
    let mut d257 = Vec::with_capacity(257);
    d257.extend_from_slice(&dirty[0..256]);
    d257.push(t[0]);
    add_const_u64(b, z, C, Some(fk), sub, &d257);

    // 4. Erase fk via read-only comparison (!sub)
    chunk(b, &z[0..64], &c[0..64], c0, f1, !sub, false);
    chunk(b, &z[64..128], &c[64..128], f1, f2, !sub, false);
    chunk(b, &z[128..192], &c[128..192], f2, f3, !sub, false);
    chunk(b, &z[192..256], &c[192..256], f3, fk, !sub, false);
    chunk(b, &z[128..192], &c[128..192], f2, f3, !sub, false);
    chunk(b, &z[64..128], &c[64..128], f1, f2, !sub, false);
    chunk(b, &z[0..64], &c[0..64], c0, f1, !sub, false);
}

/// Move data currently stored on `cur[0..n]` onto target physical qubits `target[0..n]` using 0-T SWAPs.
/// Every qubit in `target` not in `cur` must be `|0>` (its zero state moves to the vacated `cur` slots).
fn move_reg_to_target(b: &mut B, cur: &[Q], target: &[Q]) {
    assert_eq!(cur.len(), target.len());
    let mut loc = cur.to_vec();
    for i in 0..loc.len() {
        if loc[i] != target[i] {
            let dst_q = target[i];
            let src_q = loc[i];
            b.swap(src_q, dst_q);
            if let Some(j) = loc[i + 1..].iter().position(|&q| q == dst_q) {
                loc[i + 1 + j] = src_q;
            }
            loc[i] = dst_q;
        }
    }
}

/// Run one paired forward Lehmer walk (`Walk 1` or `Walk 3`) at physical cap `Q = 640` with `e_w = 10`
/// erased bits of `y` (`y_dirty.len() == 246`, effective schedule `Q_eff = 650`).
/// Returns `(q_reg (128), staged_pair)` to be undone later by `b.undo_staged_pair(pair)`.
fn run_walk_q640(
    b: &mut B,
    x: &[Q],
    y_dirty: &[Q],
    sign: Q,
    sched: &[ColSpec],
) -> (Vec<Q>, (Vec<G>, Vec<BitId>, bool)) {
    assert_eq!(x.len(), 256);
    assert_eq!(y_dirty.len(), 256 - Q640_E_WALK);

    let prev_allow = b.allow_rec_free;
    let prev_stage = b.stage_words;
    let prev_cmp = b.staged_cmp_bits;
    let prev_peak = b.peak;
    let prev_q = lehmer_q_cap();
    let prev_o = lehmer_outer_q_cap();

    // Shift virtual `b.live` by `+Q640_E_WALK` (+10) under `cap = 650` so every `cap` heuristic
    // inside `lehmer_pl` (stream_digits, zero_lzt, extra_pool) matches `sub100m_inv_sched(650)`
    // bit-for-bit while physical `real_live = b.live - 10` stays strictly `<= 640`!
    let eff_cap = Q640_CAP + Q640_E_WALK;
    set_lehmer_outer_q_cap(eff_cap);
    set_lehmer_q_cap(eff_cap);
    b.live += Q640_E_WALK as u64;
    b.peak = b.live;

    b.allow_rec_free = true;
    b.stage_words = true;
    b.staged_cmp_bits = 48;

    b.begin();
    inverse_reflection(b, x, sign, true);
    inverse_reflection(b, x, sign, false);
    let mut q = Vec::with_capacity(128);
    for cs in sched {
        q.extend(b.alloc_n(cs.b_step));
        if cs.tprev == 0 {
            b.x(q[0]);
        }
        h_col_256(b, x, &q, cs, sign, y_dirty);
        if b.peak > eff_cap as u64 {
            eprintln!("  [WALK OVER] tprev={} b_step={} ti={} q0={} live={} peak={} (eff_cap={})",
                cs.tprev, cs.b_step, cs.ti, cs.q0_bits, b.live, b.peak, eff_cap);
        }
    }
    b.stage_words = false;
    let pair = b.play_product_pair(false, y_dirty);

    let real_walk_peak = b.peak - Q640_E_WALK as u64;
    b.live -= Q640_E_WALK as u64;
    b.peak = prev_peak.max(real_walk_peak);
    set_lehmer_q_cap(prev_q);
    set_lehmer_outer_q_cap(prev_o);
    b.allow_rec_free = prev_allow;
    b.stage_words = prev_stage;
    b.staged_cmp_bits = prev_cmp;
    (q, pair)
}

/// Complete `Q = 640` reversible secp256k1 point-addition circuit `(x1, y1) + (ox, oy) -> (x3, y3)`.
/// Optionally poisons 1 Hmr phase bit when `poison_phase` is true (unit-test negative control).
pub fn point_add_q640_inner(b: &mut B, poison_phase: bool) -> (Vec<Q>, Vec<Q>) {
    let old_q = lehmer_q_cap();
    let old_o = lehmer_outer_q_cap();

    // Compute schedule at Q_eff = 640 + 10 = 650 (uses 256-wire dummy y inside DP)
    let sched = sub100m_inv_sched(Q640_CAP + Q640_E_WALK);

    // Set physical cap = 640 (real b.live already reflects freed y[0..10]), outer cap = 650!
    set_lehmer_outer_q_cap(Q640_CAP + Q640_E_WALK);
    set_lehmer_q_cap(Q640_CAP);

    let prof = std::env::var("Q640_PROF").is_ok();
    let mut last_t = b.tof;
    let mut log_st = |b: &B, name: &str| {
        if prof {
            STAGE_MARKS.with(|m| m.borrow_mut().push((name.to_string(), b.ops.len())));
            eprintln!(
                "  [Q640 {:16}] delta_tof={:9} cum_tof={:10} live={:3} peak={:3}",
                name,
                b.tof - last_t,
                b.tof,
                b.live,
                b.peak
            );
        }
        last_t = b.tof;
    };

    // Declare I/O registers: x = Q(0..256), y = Q(256..512), ox = classical 2, oy = classical 3
    let x = b.alloc_n(256);
    let y_init = b.alloc_n(256);
    b.declare_qubits(0, &x);
    b.declare_qubits(1, &y_init);
    let ox: Vec<BitId> = b.declare_bits(2, 256);
    let oy: Vec<BitId> = b.declare_bits(3, 256);

    let cl_rns = Rns10ClCache::build(b, &ox, &oy, 104);
    let cl_p = ClModPCache::build(b, &ox, &oy);

    // Stage 0: dx = x1 - ox, dy = y1 - oy
    {
        let cl_tmp = b.alloc_n(69);
        modadd_cl_narrow(b, &x, &ox, true, &cl_tmp, &y_init);
        modadd_cl_narrow(b, &y_init, &oy, true, &cl_tmp, &x);
        b.free_n(&cl_tmp);
    }
    log_st(b, "S0_cl_sub");

    // ======================== PAIR 1: dy -> lam = dy / dx ========================
    // Hmr-erase dy[0..10] -> m_dy, freeing y_init[0..10] for Walk 1!
    let mut m_dy = b.fresh_bits(Q640_E_WALK);
    for i in 0..Q640_E_WALK {
        b.hmr_to(y_init[i], m_dy[i]);
    }
    if poison_phase {
        m_dy[0] = b.fresh_bits(1)[0]; // deliberate 1-bit phase poison
    }
    b.free_n(&y_init[0..Q640_E_WALK]);
    let y_hi_1: Vec<Q> = y_init[Q640_E_WALK..256].to_vec(); // 246 wires
    let sign1 = b.alloc(); // b.live = 503

    // Walk 1 (Q_eff = 650, physical peak <= 640)
    let (q1, pair1) = run_walk_q640(b, &x, &y_hi_1, sign1, &sched);
    log_st(b, "S1_walk1");
    assert_eq!(b.live as usize, 631);
    assert!(b.peak as usize <= Q640_CAP, "Walk 1 exceeded Q=640: peak={}", b.peak);

    // Allocate 9 extra clean wires (b.live = 640!) and erase tprev1 = rev(x[128..256])!
    let extra9_1 = b.alloc_n(9);
    let tprev1_rev: Vec<Q> = (0..128).map(|k| x[255 - k]).collect();
    erase_tprev_128(b, &x[0..128], &tprev1_rev, &q1, &extra9_1, &y_hi_1);
    log_st(b, "S2_erase_tp1");

    // Now x[128..256] (128) + extra9_1 (9) = 137 clean wires!
    // Assign dy_lo = [extra9_1[0..9], x[128]] (10 wires), clean127 = x[129..256] (127 wires)!
    let mut dy_lo: Vec<Q> = Vec::with_capacity(Q640_E_WALK);
    dy_lo.extend_from_slice(&extra9_1);
    dy_lo.push(x[128]);
    let clean127_1: Vec<Q> = x[129..256].to_vec();

    // ScanB (e = 10): recover dy[0..10] into dy_lo + repay Z_if(dy_lo, m_dy)!
    {
        let mut dirty_sb = Vec::with_capacity(246 + 256);
        dirty_sb.extend_from_slice(&y_hi_1);
        dirty_sb.extend_from_slice(&x[0..128]);
        dirty_sb.extend_from_slice(&q1);
        let inp = ScanInputs {
            kind: ScanKind::ScanB,
            e: Q640_E_WALK,
            r: Some(&x[0..128]),
            t: Some(&q1),
            x: None,
            y: &y_hi_1,
            sign: Some(sign1),
            ox: &ox,
            oy: &oy,
        };
        chli_pruefer_scan(b, &inp, &dy_lo, &m_dy, &cl_rns, &cl_p, &clean127_1, &dirty_sb);
    }
    log_st(b, "S3_ScanB");

    let mut y_full_1: Vec<Q> = Vec::with_capacity(256);
    y_full_1.extend_from_slice(&dy_lo);
    y_full_1.extend_from_slice(&y_hi_1);

    // MUL_128(t1, dy -> ym1) via Bruchphasli (`mul_128_tight_hmr`: 0.12M vs 9.99M!)
    // Phase (-1)^{m_dy_mul . dy[0..128]} is repaid right after S10_ScanI via repay_mul_phase_128 (0.65M)!
    let m_r1 = b.fresh_bits(Q640_E_MID);
    for i in 0..Q640_E_MID {
        b.hmr_to(x[i], m_r1[i]);
    }
    let m_dy_mul = b.fresh_bits(128);
    {
        let mut clean_130 = Vec::with_capacity(130);
        clean_130.extend_from_slice(&x[0..Q640_E_MID]);
        clean_130.extend_from_slice(&clean127_1[0..126]);
        let mut pass_125 = Vec::with_capacity(125);
        pass_125.extend_from_slice(&x[Q640_E_MID..128]);
        pass_125.push(sign1);
        mul_128_tight_hmr(b, &q1, &y_full_1, &clean_130, &pass_125, &m_dy_mul);
    }
    log_st(b, "S4_MUL1");

    // E1 (e = 4): recover r1[0..4] + repay Z_if(x[0..4], m_r1)!
    {
        let mut dirty_e1 = Vec::with_capacity(256 + 124);
        dirty_e1.extend_from_slice(&y_full_1);
        dirty_e1.extend_from_slice(&x[Q640_E_MID..128]);
        let inp = ScanInputs {
            kind: ScanKind::E1,
            e: Q640_E_MID,
            r: Some(&x[Q640_E_MID..128]),
            t: Some(&q1),
            x: None,
            y: &y_full_1,
            sign: Some(sign1),
            ox: &ox,
            oy: &oy,
        };
        chli_pruefer_scan(b, &inp, &x[0..Q640_E_MID], &m_r1, &cl_rns, &cl_p, &clean127_1, &dirty_e1);
    }
    log_st(b, "S5_E1");

    // DIV_128(r1, ym1 -> s1 * lam) + ctrl_neg_nm(y, Some(sign1)) -> y = lam!
    let m_t1 = b.fresh_bits(Q640_E_MID);
    for i in 0..Q640_E_MID {
        b.hmr_to(q1[i], m_t1[i]);
    }
    {
        let mut clean_131 = Vec::with_capacity(131);
        clean_131.extend_from_slice(&q1[0..Q640_E_MID]);
        clean_131.extend_from_slice(&clean127_1);
        let mut pass_125 = Vec::with_capacity(125);
        pass_125.extend_from_slice(&q1[Q640_E_MID..128]);
        pass_125.push(sign1);
        div_128_mod_p(b, &x[0..128], &y_full_1, &clean_131, &pass_125);
    }
    ctrl_neg_nm(b, &y_full_1, Some(sign1), &x[0..128]);
    log_st(b, "S6_DIV1");

    // F18 (e = 4): recover t1[0..4] + repay Z_if(q1[0..4], m_t1)!
    {
        let mut dirty_f18 = Vec::with_capacity(256 + 128);
        dirty_f18.extend_from_slice(&y_full_1);
        dirty_f18.extend_from_slice(&x[0..128]);
        let inp = ScanInputs {
            kind: ScanKind::F18,
            e: Q640_E_MID,
            r: Some(&x[0..128]),
            t: Some(&q1[Q640_E_MID..128]),
            x: None,
            y: &y_full_1,
            sign: Some(sign1),
            ox: &ox,
            oy: &oy,
        };
        chli_pruefer_scan(b, &inp, &q1[0..Q640_E_MID], &m_t1, &cl_rns, &cl_p, &clean127_1, &dirty_f18);
    }
    log_st(b, "S7_F18");

    // Hmr-erase lam[0..10] (= dy_lo = [extra9_1, x[128]]) -> m_lam1!
    let m_lam1 = b.fresh_bits(Q640_E_WALK);
    for i in 0..Q640_E_WALK {
        b.hmr_to(dy_lo[i], m_lam1[i]);
    }
    // Now x[128..256] (128) and extra9_1 (9) are all |0>! Restore tprev1!
    restore_tprev_128(b, &x[0..128], &tprev1_rev, &q1, &extra9_1, &y_hi_1);
    b.free_n(&extra9_1); // b.live = 631 (EXACT exit state of Walk 1!)
    log_st(b, "S8_restore_tp1");

    // Walk 2: exact adjoint of Walk 1 (restores x = dx, q1 = 0^128, sign1 = 0)!
    b.undo_staged_pair(pair1);
    b.free_n(&q1);
    b.free(sign1);
    log_st(b, "S9_walk2");
    assert_eq!(b.live as usize, 502);

    // ScanI (e = 10): recover lam[0..10] into lam_lo + repay Z_if(lam_lo, m_lam1)!
    let lam_lo = b.alloc_n(Q640_E_WALK);
    {
        let clean128 = b.alloc_n(128);
        let mut dirty_si = Vec::with_capacity(246 + 256);
        dirty_si.extend_from_slice(&y_hi_1);
        dirty_si.extend_from_slice(&x);
        let inp = ScanInputs {
            kind: ScanKind::ScanI,
            e: Q640_E_WALK,
            r: None,
            t: None,
            x: Some(&x),
            y: &y_hi_1,
            sign: None,
            ox: &ox,
            oy: &oy,
        };
        chli_pruefer_scan(b, &inp, &lam_lo, &m_lam1, &cl_rns, &cl_p, &clean128, &dirty_si);
        b.free_n(&clean128);
    }
    log_st(b, "S10_ScanI");

    let mut y_lam: Vec<Q> = Vec::with_capacity(256);
    y_lam.extend_from_slice(&lam_lo);
    y_lam.extend_from_slice(&y_hi_1);
    assert_eq!(b.live as usize, 512);

    // Repay Bruchphasli phase (-1)^{m_dy_mul . ((lam * dx) mod p)[0..128]} in 109 clean wires (~0.65M T)!
    {
        let clean109 = b.alloc_n(109);
        repay_mul_phase_128(b, &x, &y_lam, &m_dy_mul, &clean109);
        b.free_n(&clean109);
    }
    log_st(b, "S10b_repay_mul1");

    // ======================== STAGE 2: dx' = lam^2 - dx - 3*ox ========================
    {
        let d_sq = b.alloc();
        sq_horner(b, &x, &y_lam, d_sq);
        b.free(d_sq);
        let cl_tmp = b.alloc_n(69);
        for _ in 0..3 {
            modadd_cl_narrow(b, &x, &ox, true, &cl_tmp, &y_lam);
        }
        b.free_n(&cl_tmp);
    }
    log_st(b, "S11_sq_3ox");

    // ======================== PAIR 2: lam -> ndy = lam * dx' ========================
    let m_lam2 = b.fresh_bits(Q640_E_WALK);
    for i in 0..Q640_E_WALK {
        b.hmr_to(y_lam[i], m_lam2[i]);
    }
    b.free_n(&y_lam[0..Q640_E_WALK]);
    let y_hi_2: Vec<Q> = y_lam[Q640_E_WALK..256].to_vec(); // 246 wires
    let sign2 = b.alloc(); // b.live = 503

    // Walk 3 (Q_eff = 650, physical peak <= 640)
    let (q2, pair3) = run_walk_q640(b, &x, &y_hi_2, sign2, &sched);
    log_st(b, "S12_walk3");
    assert_eq!(b.live as usize, 631);
    assert!(b.peak as usize <= Q640_CAP, "Walk 3 exceeded Q=640: peak={}", b.peak);

    let extra9_2 = b.alloc_n(9);
    let tprev2_rev: Vec<Q> = (0..128).map(|k| x[255 - k]).collect();
    erase_tprev_128(b, &x[0..128], &tprev2_rev, &q2, &extra9_2, &y_hi_2);
    log_st(b, "S13_erase_tp2");

    let mut lam2_lo: Vec<Q> = Vec::with_capacity(Q640_E_WALK);
    lam2_lo.extend_from_slice(&extra9_2);
    lam2_lo.push(x[128]);
    let clean127_2: Vec<Q> = x[129..256].to_vec();

    // ScanBp (e = 10): recover lam[0..10] into lam2_lo + repay Z_if(lam2_lo, m_lam2)!
    {
        let mut dirty_sbp = Vec::with_capacity(246 + 256);
        dirty_sbp.extend_from_slice(&y_hi_2);
        dirty_sbp.extend_from_slice(&x[0..128]);
        dirty_sbp.extend_from_slice(&q2);
        let inp = ScanInputs {
            kind: ScanKind::ScanBp,
            e: Q640_E_WALK,
            r: Some(&x[0..128]),
            t: Some(&q2),
            x: None,
            y: &y_hi_2,
            sign: Some(sign2),
            ox: &ox,
            oy: &oy,
        };
        chli_pruefer_scan(b, &inp, &lam2_lo, &m_lam2, &cl_rns, &cl_p, &clean127_2, &dirty_sbp);
    }
    log_st(b, "S14_ScanBp");

    let mut y_full_2: Vec<Q> = Vec::with_capacity(256);
    y_full_2.extend_from_slice(&lam2_lo);
    y_full_2.extend_from_slice(&y_hi_2);

    // MUL_128(r2, lam -> ym2) with e_mid = 4 -> 131 clean wires (n_cache = 2!)
    let m_t2 = b.fresh_bits(Q640_E_MID);
    for i in 0..Q640_E_MID {
        b.hmr_to(q2[i], m_t2[i]);
    }
    {
        let mut clean_131 = Vec::with_capacity(131);
        clean_131.extend_from_slice(&q2[0..Q640_E_MID]);
        clean_131.extend_from_slice(&clean127_2);
        let mut pass_125 = Vec::with_capacity(125);
        pass_125.extend_from_slice(&q2[Q640_E_MID..128]);
        pass_125.push(sign2);
        mul_128_mod_p(b, &x[0..128], &y_full_2, &clean_131, &pass_125);
    }
    log_st(b, "S15_MUL2");

    // Fp17 (e = 4): recover t2[0..4] + repay Z_if(q2[0..4], m_t2)!
    {
        let mut dirty_fp = Vec::with_capacity(256 + 128);
        dirty_fp.extend_from_slice(&y_full_2);
        dirty_fp.extend_from_slice(&x[0..128]);
        let inp = ScanInputs {
            kind: ScanKind::Fp17,
            e: Q640_E_MID,
            r: Some(&x[0..128]),
            t: Some(&q2[Q640_E_MID..128]),
            x: None,
            y: &y_full_2,
            sign: Some(sign2),
            ox: &ox,
            oy: &oy,
        };
        chli_pruefer_scan(b, &inp, &q2[0..Q640_E_MID], &m_t2, &cl_rns, &cl_p, &clean127_2, &dirty_fp);
    }
    log_st(b, "S16_Fp17");

    // DIV_128(t2, ym2 -> s2 * ndy) + ctrl_neg_nm(y, Some(sign2)) -> y = ndy!
    let m_r2 = b.fresh_bits(Q640_E_MID);
    for i in 0..Q640_E_MID {
        b.hmr_to(x[i], m_r2[i]);
    }
    {
        let mut clean_131 = Vec::with_capacity(131);
        clean_131.extend_from_slice(&x[0..Q640_E_MID]);
        clean_131.extend_from_slice(&clean127_2);
        let mut pass_125 = Vec::with_capacity(125);
        pass_125.extend_from_slice(&x[Q640_E_MID..128]);
        pass_125.push(sign2);
        div_128_mod_p(b, &q2, &y_full_2, &clean_131, &pass_125);
    }
    ctrl_neg_nm(b, &y_full_2, Some(sign2), &q2);
    log_st(b, "S17_DIV2");

    // E5 (e = 4): recover r2[0..4] + repay Z_if(x[0..4], m_r2)!
    {
        let mut dirty_e5 = Vec::with_capacity(256 + 124);
        dirty_e5.extend_from_slice(&y_full_2);
        dirty_e5.extend_from_slice(&x[Q640_E_MID..128]);
        let inp = ScanInputs {
            kind: ScanKind::E5,
            e: Q640_E_MID,
            r: Some(&x[Q640_E_MID..128]),
            t: Some(&q2),
            x: None,
            y: &y_full_2,
            sign: Some(sign2),
            ox: &ox,
            oy: &oy,
        };
        chli_pruefer_scan(b, &inp, &x[0..Q640_E_MID], &m_r2, &cl_rns, &cl_p, &clean127_2, &dirty_e5);
    }
    log_st(b, "S18_E5");

    // Hmr-erase ndy[0..24] -> m_ndy (note y_full_2[0..10] = [extra9_2, x[128]], y_full_2[10..24] = y_hi_2[0..14] -> |0>!)
    let m_ndy = b.fresh_bits(Q640_E_IP);
    for i in 0..Q640_E_IP {
        b.hmr_to(y_full_2[i], m_ndy[i]);
    }
    restore_tprev_128(b, &x[0..128], &tprev2_rev, &q2, &extra9_2, &y_hi_2[Q640_E_IP - Q640_E_WALK..]);
    b.free_n(&extra9_2); // b.live = 631 (EXACT exit state of Walk 3!)
    log_st(b, "S19_restore_tp2");

    // Walk 4: exact adjoint of Walk 3 (y_hi_2[0..14] stay |0> as valid dirty wires!)
    b.undo_staged_pair(pair3);
    b.free_n(&q2);
    b.free(sign2);
    log_st(b, "S20_walk4");
    assert_eq!(b.live as usize, 502);

    // ScanIp (e = 24): recover ndy[0..24] into [ndy_lo10, y_hi_2[0..14]] + repay Z_if(m_ndy)!
    let ndy_lo10 = b.alloc_n(Q640_E_WALK);
    let mut ndy_lo24: Vec<Q> = Vec::with_capacity(Q640_E_IP);
    ndy_lo24.extend_from_slice(&ndy_lo10);
    ndy_lo24.extend_from_slice(&y_hi_2[0..Q640_E_IP - Q640_E_WALK]);
    let ndy_hi232 = &y_hi_2[Q640_E_IP - Q640_E_WALK..]; // 232 wires
    {
        let clean128 = b.alloc_n(128);
        scan_ip_linear(b, &x, ndy_hi232, &ndy_lo24, &m_ndy, &ox, &oy, &cl_rns, &clean128);
        b.free_n(&clean128);
    }
    log_st(b, "S21_ScanIp");

    let mut y_final: Vec<Q> = Vec::with_capacity(256);
    y_final.extend_from_slice(&ndy_lo24);
    y_final.extend_from_slice(ndy_hi232);
    assert_eq!(b.live as usize, 512);

    // ======================== FINAL STAGE: x3 = dx' + ox, y3 = -ndy - oy ========================
    {
        let cl_tmp = b.alloc_n(69);
        modadd_cl_narrow(b, &x, &ox, false, &cl_tmp, &y_final);
        ctrl_neg_nm(b, &y_final, None, &x);
        modadd_cl_narrow(b, &y_final, &oy, true, &cl_tmp, &x);
        b.free_n(&cl_tmp);
    }
    // Move y_final back onto the declared y_init physical qubits Q(256..512) with 0 Toffolis!
    move_reg_to_target(b, &y_final, &y_init);
    log_st(b, "S22_final");

    // Legacy 2-op tail barrier (stripped and replaced by canonical 96-op NONCE_U64 tail in mod.rs)
    b.x_barrier(Q(super::NONCE as u64));
    b.x_barrier(Q(super::NONCE as u64));

    assert!(b.peak as usize <= Q640_CAP, "point_add_q640 exceeded Q=640: peak={}", b.peak);
    set_lehmer_q_cap(old_q);
    set_lehmer_outer_q_cap(old_o);
    (x, y_init)
}

thread_local! {
    /// Stage boundaries `(name, ops.len())` recorded by `point_add_q640_inner` under `Q640_PROF`
    /// (test support: lets a simulation stop at every stage and inspect the registers).
    pub(crate) static STAGE_MARKS: std::cell::RefCell<Vec<(String, usize)>> = std::cell::RefCell::new(Vec::new());
}

pub fn point_add_q640(b: &mut B) -> (Vec<Q>, Vec<Q>) {
    point_add_q640_inner(b, false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::Op;
    use crate::point_add::frogdrop_sched::{p, N};

    fn put_n(w: &mut [u64], reg: &[Q], lane: usize, val: N) {
        for (i, q) in reg.iter().enumerate() {
            if val.bit(i) {
                w[q.0 as usize] |= 1u64 << lane;
            } else {
                w[q.0 as usize] &= !(1u64 << lane);
            }
        }
    }
    fn get_n(w: &[u64], reg: &[Q], lane: usize) -> N {
        let mut v = N::ZERO;
        for (i, q) in reg.iter().enumerate() {
            if (w[q.0 as usize] >> lane) & 1 != 0 {
                v |= N::from(1u64) << i;
            }
        }
        v
    }
    fn mul_p(a: N, b: N) -> N {
        let pp = p();
        let mut acc = N::ZERO;
        let mut cur = a % pp;
        for i in 0..256 {
            if b.bit(i) { acc = (acc + cur) % pp; }
            cur = (cur + cur) % pp;
        }
        acc
    }
    fn sub_p(a: N, b: N) -> N {
        let pp = p();
        if a >= b { a - b } else { pp - (b - a) }
    }
    fn add_p(a: N, b: N) -> N {
        let pp = p();
        let s = a + b;
        if s >= pp { s - pp } else { s }
    }
    fn inv_p(a: N) -> N {
        let pp = p();
        let exp = pp - N::from(2u64);
        let mut res = N::from(1u64);
        let mut base = a % pp;
        for i in 0..256 {
            if exp.bit(i) { res = mul_p(res, base); }
            base = mul_p(base, base);
        }
        res
    }
    fn ec_add(p1: (N, N), p2: (N, N)) -> (N, N) {
        let lam = if p1.0 == p2.0 {
            mul_p(mul_p(N::from(3u64), mul_p(p1.0, p1.0)), inv_p(add_p(p1.1, p1.1)))
        } else {
            mul_p(sub_p(p2.1, p1.1), inv_p(sub_p(p2.0, p1.0)))
        };
        let x3 = sub_p(sub_p(mul_p(lam, lam), p1.0), p2.0);
        let y3 = sub_p(mul_p(lam, sub_p(p1.0, x3)), p1.1);
        (x3, y3)
    }

    struct Sim64 {
        q: Vec<u64>,
        phase: u64,
        tof: u64,
    }

    fn run_sim64(
        ops: &[Op],
        nq: usize,
        init_q: &dyn Fn(&mut Vec<u64>),
        init_b: &dyn Fn(&mut Vec<u64>),
    ) -> Sim64 {
        use crate::circuit::analyze_ops;
        use crate::sim::Simulator;
        use sha3::digest::{ExtendableOutput, Update};
        let (aq, nb, _, _) = analyze_ops(ops.iter());
        let nq = nq.max(aq as usize);
        let mut h = sha3::Shake256::default();
        h.update(b"q640-full-sim-test");
        let mut xof = h.finalize_xof();
        let mut s = Simulator::new(nq, (nb as usize).max(1), &mut xof);
        init_q(&mut s.qubits);
        init_b(&mut s.bits);
        s.apply_iter(ops.iter());
        Sim64 {
            q: s.qubits.clone(),
            phase: s.phase,
            tof: s.stats.toffoli_gates,
        }
    }

    #[test]
    fn test_modadd_cl_narrow_64() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let mut pt = o;
        for _ in 0..19 { pt = ec_add(pt, (gx, gy)); }
        let (ox_val, oy_val) = o;
        let mut xs = Vec::with_capacity(64);
        let mut ys = Vec::with_capacity(64);
        for _ in 0..64 {
            xs.push(pt.0);
            ys.push(pt.1);
            pt = ec_add(pt, (gx, gy));
        }

        for sub in [false, true] {
            let mut b = B::new();
            let z = b.alloc_n(256);
            let dirty = b.alloc_n(256);
            let clean = b.alloc_n(69);
            let c_bits = b.declare_bits(2, 256);
            modadd_cl_narrow(&mut b, &z, &c_bits, sub, &clean, &dirty);
            b.flush_dependency();
            let mut init_q = vec![0u64; b.width() as usize];
            for lane in 0..64 {
                put_n(&mut init_q, &z, lane, xs[lane]);
                put_n(&mut init_q, &dirty, lane, ys[lane]);
            }
            let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init_q), &|bits| {
                for (i, &bid) in c_bits.iter().enumerate() {
                    if ox_val.bit(i) { bits[bid.0 as usize] = u64::MAX; }
                }
            });
            let mut bad = 0usize;
            for lane in 0..64 {
                let got = get_n(&sim.q, &z, lane);
                let want = if sub { sub_p(xs[lane], ox_val) } else { add_p(xs[lane], ox_val) };
                if got != want { bad += 1; }
            }
            let cln_bad = clean.iter().fold(0u64, |a, &q| a | sim.q[q.0 as usize]);
            let d_bad = dirty.iter().fold(0u64, |a, &q| a | (sim.q[q.0 as usize] ^ init_q[q.0 as usize]));
            eprintln!("[M] modadd_cl_narrow sub={sub}: peak={} tof={} bad={bad}/64 cln={cln_bad:#x} dirty={d_bad:#x} phase={:#x}", b.peak, b.tof, sim.phase);
            assert_eq!((bad, cln_bad, d_bad, sim.phase), (0, 0, 0, 0));
        }
        let _ = oy_val;
    }

    #[test]
    fn test_point_add_q640_full_64() {
        std::env::set_var("Q640_PROF", "1");
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let mut pt = o;
        for _ in 0..19 { pt = ec_add(pt, (gx, gy)); }
        let (ox_val, oy_val) = o;
        let mut ins = Vec::with_capacity(64);
        let mut outs = Vec::with_capacity(64);
        for _ in 0..64 {
            ins.push(pt);
            outs.push(ec_add(pt, o));
            pt = ec_add(pt, (gx, gy));
        }

        let mut b = B::new();
        let (xq, yq) = point_add_q640_inner(&mut b, false);
        b.flush_dependency();
        let st_tof = b.tof;
        let pk = b.peak;
        let w = b.width();
        assert_eq!(pk as usize, Q640_CAP, "peak={pk} != 640");
        assert_eq!(w as usize, Q640_CAP, "width={w} != 640");

        let mut init_q = vec![0u64; Q640_CAP];
        for lane in 0..64 {
            put_n(&mut init_q, &xq, lane, ins[lane].0);
            put_n(&mut init_q, &yq, lane, ins[lane].1);
        }
        let run_eval = |ops: &[Op]| {
            run_sim64(ops, Q640_CAP, &|q| q.copy_from_slice(&init_q), &|bits| {
                // declare_bits(reg, 256) assigns BitId(1 + reg * 1000 + i): ox = 2001..2257, oy = 3001..3257!
                for i in 0..256 {
                    if ox_val.bit(i) { bits[2001 + i] = u64::MAX; }
                    if oy_val.bit(i) { bits[3001 + i] = u64::MAX; }
                }
            })
        };
        let sim = run_eval(&b.ops);
        let mut bad_x = 0usize;
        let mut bad_y = 0usize;
        for lane in 0..64 {
            if get_n(&sim.q, &xq, lane) != outs[lane].0 { bad_x += 1; }
            if get_n(&sim.q, &yq, lane) != outs[lane].1 { bad_y += 1; }
        }
        let anc_bad = (512..Q640_CAP).fold(0u64, |acc, idx| acc | sim.q[idx]);
        eprintln!(
            "[M] POINT_ADD_Q640 FULL 64/64: Q={pk} width={w} ops={} static_tof={st_tof} exec_tof={} bad_x={bad_x}/64 bad_y={bad_y}/64 anc={anc_bad:#x} phase={:#x}",
            b.ops.len(), sim.tof / 64, sim.phase
        );
        assert_eq!((anc_bad, sim.phase), (0, 0), "Q640 ancilla or phase error!");
        assert!(bad_x <= 2 && bad_y <= 2, "Q640 too many bad lanes: x={bad_x}, y={bad_y}");

        // 1-bit phase-poison negative control: drop one conditional Z phase-repayment op in-place!
        let z_idx = b.ops.iter().position(|op| {
            op.kind == crate::circuit::OperationType::Z && op.c_condition != crate::circuit::NO_BIT
        }).expect("no conditional Z op found");
        b.ops[z_idx].c_condition = crate::circuit::BitId(0);
        let sim_p = run_eval(&b.ops);
        eprintln!("[M] POINT_ADD_Q640 MUTANT (dropped 1 Z_if @ op {z_idx}): anc={:#x} phase={:#x} (MUST BE NONZERO!)",
            (512..Q640_CAP).fold(0u64, |acc, idx| acc | sim_p.q[idx]), sim_p.phase);
        assert_ne!(sim_p.phase, 0, "Q640 phase-poison mutant NOT caught!");
    }

    fn euclid_tstop(dx: N) -> (N, N, bool) {
        let pp = p();
        let half = (pp + N::from(1u64)) >> 1;
        let mut sig = dx >= half;
        let xr = if sig { pp - dx } else { dx };
        let (mut r0, mut r1) = (pp, xr);
        let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
        let lim = N::from(1u64) << 128;
        loop {
            let q = r0 / r1;
            let r2 = r0 - q * r1;
            let t2 = q * t1 + t0;
            if t2 >= lim { break; }
            r0 = r1; r1 = r2;
            t0 = t1; t1 = t2;
            sig = !sig;
        }
        (r1, t1, sig)
    }

    #[test]
    fn test_q640_bisect_512() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let (ox_val, oy_val) = o;
        let mut pt = o;
        for _ in 0..31 { pt = ec_add(pt, (gx, gy)); }

        // BISECT_NB batches of 64 (default 8 = 512 shots).
        #[allow(non_snake_case)]
        let NB: usize = std::env::var("BISECT_NB").ok().and_then(|v| v.parse().ok()).unwrap_or(8);
        #[allow(non_snake_case)]
        let NS: usize = NB * 64;
        struct Case {
            ox: N, oy: N,
            dx: N, dy: N, r1: N, t1: N, s1: bool, ym1: N, lam: N,
            dx2: N, r2: N, t2: N, s2: bool, ym2: N, ndy: N,
        }
        // RAND_O=1: a different second point on every lane (7G stride), as the official evaluator draws it.
        let rand_o = std::env::var("RAND_O").map(|v| v != "0").unwrap_or(false);
        let mut g7 = (gx, gy);
        for _ in 0..6 { g7 = ec_add(g7, (gx, gy)); }
        let mut o_cur = o;
        if rand_o { for _ in 0..1000 { o_cur = ec_add(o_cur, g7); } }
        // BISECT_CASES=<file>: explicit shots, lines "tx ty ox oy" (hex); padded to whole batches by repetition.
        let explicit: Option<Vec<((N, N), (N, N))>> = std::env::var("BISECT_CASES").ok().map(|path| {
            std::fs::read_to_string(&path).expect("read BISECT_CASES").lines().filter_map(|l| {
                let f: Vec<&str> = l.split_whitespace().collect();
                if f.len() < 4 { return None; }
                let h = |x: &str| N::from_str_radix(x, 16).unwrap();
                Some(((h(f[0]), h(f[1])), (h(f[2]), h(f[3]))))
            }).collect()
        });
        #[allow(non_snake_case)]
        let NS: usize = if let Some(e) = &explicit { ((e.len() + 63) / 64) * 64 } else { NS };
        #[allow(non_snake_case)]
        let NB: usize = NS / 64;
        if let Some(e) = &explicit { eprintln!("[BISECT] explicit cases: {} (padded to {NS})", e.len()); }
        let mut cases = Vec::with_capacity(NS);
        for ci in 0..NS {
            let (mut ox_val, mut oy_val) = if rand_o { o_cur } else { (ox_val, oy_val) };
            if rand_o { o_cur = ec_add(o_cur, g7); }
            if let Some(e) = &explicit { let (tp, op) = e[ci % e.len()]; pt = tp; ox_val = op.0; oy_val = op.1; }
            let dx = sub_p(pt.0, ox_val);
            let dy = sub_p(pt.1, oy_val);
            let (r1, t1, s1) = euclid_tstop(dx);
            let ym1 = mul_p(t1, dy);
            let lam = mul_p(dy, inv_p(dx));
            let dx2 = sub_p(sub_p(mul_p(lam, lam), dx), mul_p(N::from(3u64), ox_val));
            let (r2, t2, s2) = euclid_tstop(dx2);
            let ym2 = mul_p(r2, lam);
            let ndy = mul_p(lam, dx2);
            cases.push(Case { ox: ox_val, oy: oy_val, dx, dy, r1, t1, s1, ym1, lam, dx2, r2, t2, s2, ym2, ndy });
            pt = ec_add(pt, (gx, gy));
        }
        let o_bits = |bits: &mut Vec<u64>, ox_b: &[BitId], oy_b: &[BitId], bi: usize| {
            for lane in 0..64 {
                let c = &cases[bi * 64 + lane];
                for (i, &bid) in ox_b.iter().enumerate() { if c.ox.bit(i) { bits[bid.0 as usize] |= 1u64 << lane; } }
                for (i, &bid) in oy_b.iter().enumerate() { if c.oy.bit(i) { bits[bid.0 as usize] |= 1u64 << lane; } }
            }
        };
        if rand_o { eprintln!("[BISECT] RAND_O=1: per-lane second point"); }
        // BISECT_ONLY="Walk1,DIV1,..." restricts the stages; BISECT_PRINT=1 prints every failing case.
        let only: Vec<String> = std::env::var("BISECT_ONLY").ok().map(|v| v.split(',').map(|x| x.trim().to_string()).filter(|x| !x.is_empty()).collect()).unwrap_or_default();
        let run = |name: &str| only.is_empty() || only.iter().any(|o| o == name);
        let print_fail = std::env::var("BISECT_PRINT").map(|v| v != "0").unwrap_or(false);

        // 0. Print sub100m_inv_sched(650)
        let sched = sub100m_inv_sched(Q640_CAP + Q640_E_WALK);
        eprintln!("=== sub100m_inv_sched(650): {} cols ===", sched.len());
        for cs in &sched {
            eprintln!("  tprev={:3} -> ti={:3} b_step={:2} w={:2} q0={:2} emax={:2} tail={:2}",
                cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, cs.tail);
        }

        // 1. Walk 1 (run_walk_q640) on 512 shots
        if run("Walk1") {
            let mut b = B::new();
            let x = b.alloc_n(256);
            let y_hi = b.alloc_n(256 - Q640_E_WALK);
            let sign = b.alloc();
            let (q1, _pair1) = run_walk_q640(&mut b, &x, &y_hi, sign, &sched);
            b.flush_dependency();
            let mut bad = 0usize;
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    put_n(&mut init, &x, lane, c.dx);
                    put_n(&mut init, &y_hi, lane, c.dy >> Q640_E_WALK);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    let gr = get_n(&sim.q, &x[0..128], lane);
                    let gt = get_n(&sim.q, &q1, lane);
                    let gs = ((sim.q[sign.0 as usize] >> lane) & 1) != 0;
                    if gr != c.r1 || gt != c.t1 || gs != c.s1 {
                        bad += 1;
                        if print_fail {
                            eprintln!("  [FAIL Walk1 shot {}] dx={:x} dy={:x} ox={:x} oy={:x} r1={:x} t1={:x} s1={} got_r={:x} got_t={:x} got_s={}",
                                bi * 64 + lane, c.dx, c.dy, c.ox, c.oy, c.r1, c.t1, c.s1, gr, gt, gs);
                        }
                    }
                }
            }
            eprintln!("[BISECT] Walk1 ({NS}): bad={bad}/{NS} (est/9024={:.1})", bad as f64 * 9024.0 / NS as f64);
        }

        // 1b. Erase1 / Restore1 / Walk2 (S2_erase_tp1, S8_restore_tp1, S9_walk2) and Walk3 / Walk4
        //     (S12_walk3, S13_erase_tp2, S19_restore_tp2, S20_walk4) as component round trips on the
        //     canonical inputs. Each stage reports its own bad count and the bad count among lanes
        //     whose forward walk was exact ("|walk_ok"), so a walk failure is not counted twice.
        //     Erase<k>: walk + erase_tprev_128 -> x[0..128]=r, x[128..256]=0, q=t, sign=s, extra=0.
        //     Restore<k>: walk + erase + restore + undo(walk) -> x=dx, q=0, sign=0, extra=0, y_hi intact, phase 0.
        // mode 2 ("Walk1Undo" / "Walk3Undo"): walk + its adjoint only (no erase/restore).
        for &(which, label_e, label_r, label_u) in &[(1usize, "Erase1", "Restore1", "Walk1Undo"), (2usize, "Walk3", "Walk4", "Walk3Undo")] {
            let want_e = run(label_e); let want_r = run(label_r); let want_u = run(label_u);
            if !want_e && !want_r && !want_u { continue; }
            for mode in 0..3usize {
                if mode == 0 && !want_e { continue; }
                if mode == 1 && !want_r { continue; }
                if mode == 2 && !want_u { continue; }
                let mut b = B::new();
                let x = b.alloc_n(256);
                let y_init = b.alloc_n(256);
                b.free_n(&y_init[0..Q640_E_WALK]);
                let y_hi: Vec<Q> = y_init[Q640_E_WALK..256].to_vec();
                let sign = b.alloc();
                let (q1, pair) = run_walk_q640(&mut b, &x, &y_hi, sign, &sched);
                let n_walk_ops = b.ops.len();
                let extra9 = b.alloc_n(9);
                let tprev_rev: Vec<Q> = (0..128).map(|k| x[255 - k]).collect();
                let dirty: Vec<Q> = if which == 1 { y_hi.clone() } else { y_hi[Q640_E_IP - Q640_E_WALK..].to_vec() };
                if mode < 2 { erase_tprev_128(&mut b, &x[0..128], &tprev_rev, &q1, &extra9, &dirty); }
                if mode == 1 {
                    restore_tprev_128(&mut b, &x[0..128], &tprev_rev, &q1, &extra9, &dirty);
                }
                if mode >= 1 {
                    b.free_n(&extra9);
                    b.undo_staged_pair(pair);
                }
                b.flush_dependency();
                let mut bad = 0usize; let mut bad_walk_ok = 0usize; let mut walk_bad = 0usize;
                let mut ph_bad = 0usize;
                // tprev sign class after the forward walk: tprev == +p*r^-1 mod t (plus), == t - that (minus), other.
                let (mut tp_plus, mut tp_minus, mut tp_other) = (0usize, 0usize, 0usize);
                let inv_mod = |a: N, m: N| -> N {
                    let (mut g0, mut g1) = (m, a % m);
                    let (mut s0, mut s1) = (N::ZERO, N::from(1u64));
                    while !g1.is_zero() {
                        let q = g0 / g1; let r2 = g0 % g1; g0 = g1; g1 = r2;
                        let s2 = (s0 + m - (q * s1) % m) % m; s0 = s1; s1 = s2;
                    }
                    s0
                };
                for bi in 0..NB {
                    let mut init = vec![0u64; b.width() as usize];
                    for lane in 0..64 {
                        let c = &cases[bi * 64 + lane];
                        let (dxv, yv) = if which == 1 { (c.dx, c.dy) } else { (c.dx2, c.lam) };
                        put_n(&mut init, &x, lane, dxv);
                        put_n(&mut init, &y_hi, lane, yv >> Q640_E_WALK);
                    }
                    // Forward walk alone (ops prefix) to know which lanes the walk itself got right.
                    let simw = run_sim64(&b.ops[..n_walk_ops], b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                    let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                    for lane in 0..64 {
                        let c = &cases[bi * 64 + lane];
                        let (dxv, yv, rr, tt, ss) = if which == 1 { (c.dx, c.dy, c.r1, c.t1, c.s1) } else { (c.dx2, c.lam, c.r2, c.t2, c.s2) };
                        let wr = get_n(&simw.q, &x[0..128], lane); let wt = get_n(&simw.q, &q1, lane);
                        let ws = ((simw.q[sign.0 as usize] >> lane) & 1) != 0;
                        let walk_ok = wr == rr && wt == tt && ws == ss;
                        if !walk_ok { walk_bad += 1; }
                        let w_tp = get_n(&simw.q, &tprev_rev, lane);
                        let tp_p = if tt.is_zero() { N::ZERO } else { ((p() % tt) * inv_mod(rr, tt)) % tt };
                        let tp_m = if tt.is_zero() { N::ZERO } else { (tt - tp_p) % tt };
                        if w_tp == tp_p { tp_plus += 1; } else if w_tp == tp_m { tp_minus += 1; } else { tp_other += 1; }
                        if walk_ok && w_tp != tp_p && print_fail {
                            eprintln!("  [TPREV-SIGN {} shot {}] class={} r={:x} t={:x} s={} tprev={:x}", if mode == 0 { label_e } else if mode == 1 { label_r } else { label_u }, bi * 64 + lane,
                                if w_tp == tp_m { "minus" } else { "other" }, rr, tt, ss, w_tp);
                        }
                        let gx_lo = get_n(&sim.q, &x[0..128], lane); let gx_hi = get_n(&sim.q, &x[128..256], lane);
                        let gt = get_n(&sim.q, &q1, lane); let gs = ((sim.q[sign.0 as usize] >> lane) & 1) != 0;
                        let ge = get_n(&sim.q, &extra9, lane);
                        let gy = get_n(&sim.q, &y_hi, lane);
                        let ph = (sim.phase >> lane) & 1 != 0;
                        let ok = if mode == 0 {
                            gx_lo == rr && gx_hi == N::ZERO && gt == tt && gs == ss && ge == N::ZERO && gy == (yv >> Q640_E_WALK) // phase is pending until the walk's adjoint repays it
                        } else {
                            gx_lo == (dxv & ((N::from(1u64) << 128) - N::from(1u64))) && gx_hi == (dxv >> 128)
                                && gt == N::ZERO && !gs && ge == N::ZERO && gy == (yv >> Q640_E_WALK) && !ph
                        };
                        if ph { ph_bad += 1; }
                        if !ok {
                            bad += 1;
                            if walk_ok { bad_walk_ok += 1; }
                            if print_fail {
                                eprintln!("  [FAIL {} shot {}] walk_ok={} dx={:x} y={:x} r={:x} t={:x} s={} | got x_lo={:x} x_hi={:x} t={:x} s={} extra={:x} y_ok={} phase={}",
                                    if mode == 0 { label_e } else if mode == 1 { label_r } else { label_u }, bi * 64 + lane, walk_ok, dxv, yv, rr, tt, ss,
                                    gx_lo, gx_hi, gt, gs, ge, gy == (yv >> Q640_E_WALK), ph);
                            }
                        }
                    }
                }
                let lab = if mode == 0 { label_e } else if mode == 1 { label_r } else { label_u };
                eprintln!("[BISECT] {lab} ({NS}): bad={bad}/{NS} (est/9024={:.1}) walk_bad={walk_bad} bad|walk_ok={bad_walk_ok} phase_bad={ph_bad} tprev_sign plus={tp_plus} minus={tp_minus} other={tp_other}",
                    bad as f64 * 9024.0 / NS as f64);
            }
        }

        // 2. DIV1 (div_128_mod_p) and MUL2 (mul_128_mod_p) on 512 shots
        if run("DIV1") {
            let mut b = B::new();
            let r_q = b.alloc_n(128);
            let y_q = b.alloc_n(256);
            let cln = b.alloc_n(131);
            let pass = b.alloc_n(125);
            div_128_mod_p(&mut b, &r_q, &y_q, &cln, &pass);
            b.flush_dependency();
            let mut bad = 0usize;
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    put_n(&mut init, &r_q, lane, c.r1);
                    put_n(&mut init, &y_q, lane, c.ym1);
                    put_n(&mut init, &pass, lane, c.t1 >> 4);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    let gy = get_n(&sim.q, &y_q, lane);
                    let want = if c.s1 { sub_p(N::ZERO, c.lam) } else { c.lam };
                    if gy != want {
                        bad += 1;
                        if print_fail {
                            eprintln!("  [FAIL DIV1 shot {}] r1={:x} t1={:x} s1={} ym1={:x} dx={:x} dy={:x} want={:x} got={:x} diff_p={:x}",
                                bi * 64 + lane, c.r1, c.t1, c.s1, c.ym1, c.dx, c.dy, want, gy, sub_p(want, gy));
                        }
                    }
                }
            }
            eprintln!("[BISECT] DIV1 ({NS}): bad={bad}/{NS} (est/9024={:.1})", bad as f64 * 9024.0 / NS as f64);
        }
        if run("MUL2") {
            let mut b = B::new();
            let r_q = b.alloc_n(128);
            let y_q = b.alloc_n(256);
            let cln = b.alloc_n(131);
            let pass = b.alloc_n(125);
            mul_128_mod_p(&mut b, &r_q, &y_q, &cln, &pass);
            b.flush_dependency();
            let mut bad = 0usize;
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    put_n(&mut init, &r_q, lane, c.r2);
                    put_n(&mut init, &y_q, lane, c.lam);
                    put_n(&mut init, &pass, lane, c.t2 >> 4);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    let gy = get_n(&sim.q, &y_q, lane);
                    if gy != c.ym2 {
                        bad += 1;
                        if print_fail {
                            eprintln!("  [FAIL MUL2 shot {}] r2={:x} t2={:x} s2={} lam={:x} dx2={:x} want={:x} got={:x} diff_p={:x}",
                                bi * 64 + lane, c.r2, c.t2, c.s2, c.lam, c.dx2, c.ym2, gy, sub_p(c.ym2, gy));
                        }
                    }
                }
            }
            eprintln!("[BISECT] MUL2 ({NS}): bad={bad}/{NS} (est/9024={:.1})", bad as f64 * 9024.0 / NS as f64);
        }

        // 3. All 7 Chli-Pruefer scans on 512 shots
        let scan_specs: &[(ScanKind, usize, &str)] = &[
            (ScanKind::ScanB,  10, "ScanB"),
            (ScanKind::E1,      4, "E1"),
            (ScanKind::F18,     4, "F18"),
            (ScanKind::ScanI,  10, "ScanI"),
            (ScanKind::ScanBp, 10, "ScanBp"),
            (ScanKind::Fp17,    4, "Fp17"),
            (ScanKind::E5,      4, "E5"),
        ];
        for &(kind, e, label) in scan_specs {
            if !run(label) { continue; }
            let mut b = B::new();
            let ox_b = b.declare_bits(2, 256);
            let oy_b = b.declare_bits(3, 256);
            let cl_rns = Rns10ClCache::build(&mut b, &ox_b, &oy_b, 104);
            let cl_p = ClModPCache::build(&mut b, &ox_b, &oy_b);
            let r_q = if kind == ScanKind::ScanI { vec![] } else { b.alloc_n(if matches!(kind, ScanKind::E1 | ScanKind::E5) { 128 - e } else { 128 }) };
            let t_q = if kind == ScanKind::ScanI { vec![] } else { b.alloc_n(if matches!(kind, ScanKind::F18 | ScanKind::Fp17) { 128 - e } else { 128 }) };
            let x_q = if kind == ScanKind::ScanI { b.alloc_n(256) } else { vec![] };
            let y_q = b.alloc_n(if matches!(kind, ScanKind::ScanI | ScanKind::ScanBp | ScanKind::ScanB) { 256 - e } else { 256 });
            let sg_q = if kind == ScanKind::ScanI { None } else { Some(b.alloc()) };
            let dst = b.alloc_n(e);
            let cln_n = if kind == ScanKind::ScanI { 128 } else { 127 };
            let cln = b.alloc_n(cln_n);
            let m_bits = b.fresh_bits(e);
            let mut dirty = Vec::new();
            dirty.extend_from_slice(&y_q);
            dirty.extend_from_slice(&x_q);
            dirty.extend_from_slice(&r_q);
            dirty.extend_from_slice(&t_q);
            let inp = ScanInputs {
                kind, e,
                r: if r_q.is_empty() { None } else { Some(&r_q) },
                t: if t_q.is_empty() { None } else { Some(&t_q) },
                x: if x_q.is_empty() { None } else { Some(&x_q) },
                y: &y_q, sign: sg_q, ox: &ox_b, oy: &oy_b,
            };
            chli_pruefer_scan(&mut b, &inp, &dst, &m_bits, &cl_rns, &cl_p, &cln, &dirty);
            b.flush_dependency();

            let mut bad = 0usize;
            let mask_e = (N::from(1u64) << e) - N::from(1u64);
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    match kind {
                        ScanKind::ScanB => {
                            put_n(&mut init, &r_q, lane, c.r1);
                            put_n(&mut init, &t_q, lane, c.t1);
                            put_n(&mut init, &y_q, lane, c.dy >> e);
                            if c.s1 { init[sg_q.unwrap().0 as usize] |= 1u64 << lane; }
                        }
                        ScanKind::E1 => {
                            put_n(&mut init, &r_q, lane, c.r1 >> e);
                            put_n(&mut init, &t_q, lane, c.t1);
                            put_n(&mut init, &y_q, lane, c.ym1);
                            if c.s1 { init[sg_q.unwrap().0 as usize] |= 1u64 << lane; }
                        }
                        ScanKind::F18 => {
                            put_n(&mut init, &r_q, lane, c.r1);
                            put_n(&mut init, &t_q, lane, c.t1 >> e);
                            put_n(&mut init, &y_q, lane, c.lam);
                            if c.s1 { init[sg_q.unwrap().0 as usize] |= 1u64 << lane; }
                        }
                        ScanKind::ScanI => {
                            put_n(&mut init, &x_q, lane, c.dx);
                            put_n(&mut init, &y_q, lane, c.lam >> e);
                        }
                        ScanKind::ScanBp => {
                            put_n(&mut init, &r_q, lane, c.r2);
                            put_n(&mut init, &t_q, lane, c.t2);
                            put_n(&mut init, &y_q, lane, c.lam >> e);
                            if c.s2 { init[sg_q.unwrap().0 as usize] |= 1u64 << lane; }
                        }
                        ScanKind::Fp17 => {
                            put_n(&mut init, &r_q, lane, c.r2);
                            put_n(&mut init, &t_q, lane, c.t2 >> e);
                            put_n(&mut init, &y_q, lane, c.ym2);
                            if c.s2 { init[sg_q.unwrap().0 as usize] |= 1u64 << lane; }
                        }
                        ScanKind::E5 => {
                            put_n(&mut init, &r_q, lane, c.r2 >> e);
                            put_n(&mut init, &t_q, lane, c.t2);
                            put_n(&mut init, &y_q, lane, c.ndy);
                            if c.s2 { init[sg_q.unwrap().0 as usize] |= 1u64 << lane; }
                        }
                        _ => unreachable!(),
                    }
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|bits| o_bits(bits, &ox_b, &oy_b, bi));
                if std::env::var("NC90_SCAN_STOP").map(|v| v == "1").unwrap_or(false) {
                    // Diagnostic dump of the loop inputs (v, d1, f2) per lane; the loop is replayed classically.
                    let (wv, d1lo, d1w, f2lo, f2w) = match kind {
                        ScanKind::ScanI => (32usize, 32usize, 44usize, usize::MAX, 44usize),
                        ScanKind::ScanBp | ScanKind::ScanB => (31, 38, 43, 81, 43),
                        _ => (29, 36, 44, 80, 32),
                    };
                    for lane in 0..64 {
                        let c = &cases[bi * 64 + lane];
                        let want = match kind { ScanKind::ScanB => c.dy & mask_e, ScanKind::ScanI | ScanKind::ScanBp => c.lam & mask_e,
                            ScanKind::E1 => c.r1 & mask_e, ScanKind::F18 => c.t1 & mask_e, ScanKind::Fp17 => c.t2 & mask_e, _ => c.r2 & mask_e };
                        let v = get_n(&sim.q, &cln[0..wv], lane);
                        let d1 = get_n(&sim.q, &cln[d1lo..d1lo + d1w], lane);
                        let f2 = if f2lo == usize::MAX { get_n(&sim.q, &x_q[256 - f2w..256], lane) } else { get_n(&sim.q, &cln[f2lo..f2lo + f2w], lane) };
                        let (lo_a, lo_w) = match kind { ScanKind::ScanI => (79usize, 20usize), ScanKind::ScanBp | ScanKind::ScanB => (31, 7), _ => (0, 0) };
                        let vlo = if lo_w > 0 { get_n(&sim.q, &cln[lo_a..lo_a + lo_w], lane) } else { N::ZERO };
                        eprintln!("  [SCANDUMP {label} shot {}] want={:x} v={:x} d1={:x} f2={:x} vlo={:x}", bi * 64 + lane, want, v, d1, f2, vlo);
                    }
                    continue;
                }
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    let want = match kind {
                        ScanKind::ScanB => c.dy & mask_e,
                        ScanKind::E1 => c.r1 & mask_e,
                        ScanKind::F18 => c.t1 & mask_e,
                        ScanKind::ScanI => c.lam & mask_e,
                        ScanKind::ScanBp => c.lam & mask_e,
                        ScanKind::Fp17 => c.t2 & mask_e,
                        ScanKind::E5 => c.r2 & mask_e,
                        _ => unreachable!(),
                    };
                    let got = get_n(&sim.q, &dst, lane);
                    if got != want {
                        bad += 1;
                        if print_fail {
                            eprintln!("  [FAIL {label} shot {}] dx={:x} dy={:x} ox={:x} oy={:x} r1={:x} t1={:x} s1={} lam={:x} r2={:x} t2={:x} s2={} ym1={:x} ym2={:x} ndy={:x} want={:x} got={:x}",
                                bi * 64 + lane, c.dx, c.dy, c.ox, c.oy, c.r1, c.t1, c.s1, c.lam, c.r2, c.t2, c.s2, c.ym1, c.ym2, c.ndy, want, got);
                        }
                    }
                }
            }
            eprintln!("[BISECT] {:6} ({NS}): bad={bad}/{NS} (est/9024={:.1})", label, bad as f64 * 9024.0 / NS as f64);
        }

        // 4. ScanIp (e = 24) on 512 shots
        if run("ScanIp") {
            let mut b = B::new();
            let ox_b = b.declare_bits(2, 256);
            let oy_b = b.declare_bits(3, 256);
            let cl_rns = Rns10ClCache::build(&mut b, &ox_b, &oy_b, 104);
            let x_q = b.alloc_n(256);
            let y_hi = b.alloc_n(256 - Q640_E_IP);
            let dst = b.alloc_n(Q640_E_IP);
            let cln = b.alloc_n(128);
            let m_bits = b.fresh_bits(Q640_E_IP);
            scan_ip_linear(&mut b, &x_q, &y_hi, &dst, &m_bits, &ox_b, &oy_b, &cl_rns, &cln);
            b.flush_dependency();
            let mut bad = 0usize;
            let mask24 = (N::from(1u64) << Q640_E_IP) - N::from(1u64);
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    put_n(&mut init, &x_q, lane, c.dx2);
                    put_n(&mut init, &y_hi, lane, c.ndy >> Q640_E_IP);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|bits| o_bits(bits, &ox_b, &oy_b, bi));
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    if get_n(&sim.q, &dst, lane) != (c.ndy & mask24) { bad += 1; }
                }
            }
            eprintln!("[BISECT] ScanIp ({NS}): bad={bad}/{NS} (est/9024={:.1})", bad as f64 * 9024.0 / NS as f64);
        }
    }

    #[test]
    fn test_q640_bisect_detail() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let (ox_val, oy_val) = o;
        let mut pt = o;
        for _ in 0..31 { pt = ec_add(pt, (gx, gy)); }

        const NB: usize = 8; // 512 shots
        const NS: usize = NB * 64;
        struct Case {
            dx: N, dy: N, r1: N, t1: N, t0_1: N, s1: bool, ym1: N, lam: N,
            dx2: N, r2: N, t2: N, s2: bool, ndy: N,
        }
        let euclid_full = |dx: N| -> (N, N, N, bool) {
            let pp = p();
            let half = (pp + N::from(1u64)) >> 1;
            let mut sig = dx >= half;
            let xr = if sig { pp - dx } else { dx };
            let (mut r0, mut r1) = (pp, xr);
            let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
            let lim = N::from(1u64) << 128;
            loop {
                let q = r0 / r1;
                let r2 = r0 - q * r1;
                let t2 = q * t1 + t0;
                if t2 >= lim { break; }
                r0 = r1; r1 = r2;
                t0 = t1; t1 = t2;
                sig = !sig;
            }
            (r1, t1, t0, sig)
        };
        let mut cases = Vec::with_capacity(NS);
        for _ in 0..NS {
            let dx = sub_p(pt.0, ox_val);
            let dy = sub_p(pt.1, oy_val);
            let (r1, t1, t0_1, s1) = euclid_full(dx);
            let ym1 = mul_p(t1, dy);
            let lam = mul_p(dy, inv_p(dx));
            let dx2 = sub_p(sub_p(mul_p(lam, lam), dx), mul_p(N::from(3u64), ox_val));
            let (r2, t2, _, s2) = euclid_full(dx2);
            let ndy = mul_p(lam, dx2);
            cases.push(Case { dx, dy, r1, t1, t0_1, s1, ym1, lam, dx2, r2, t2, s2, ndy });
            pt = ec_add(pt, (gx, gy));
        }

        // A. erase_tprev_128 + restore_tprev_128 on 512 shots!
        {
            let mut b = B::new();
            let r_q = b.alloc_n(128);
            let tp_q = b.alloc_n(128);
            let t_q = b.alloc_n(128);
            let ex9 = b.alloc_n(9);
            let dirty = b.alloc_n(246);
            erase_tprev_128(&mut b, &r_q, &tp_q, &t_q, &ex9, &dirty);
            restore_tprev_128(&mut b, &r_q, &tp_q, &t_q, &ex9, &dirty);
            b.flush_dependency();
            let (mut bad, mut ph_b) = (0usize, 0usize);
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    put_n(&mut init, &r_q, lane, c.r1);
                    put_n(&mut init, &tp_q, lane, c.t0_1);
                    put_n(&mut init, &t_q, lane, c.t1);
                    put_n(&mut init, &dirty, lane, c.dy >> 10);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                if sim.phase != 0 { ph_b += 1; }
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    if get_n(&sim.q, &tp_q, lane) != c.t0_1 || get_n(&sim.q, &r_q, lane) != c.r1 || get_n(&sim.q, &t_q, lane) != c.t1 {
                        bad += 1;
                    }
                }
            }
            eprintln!("[DETAIL] erase+restore_tprev (512): bad={bad}/512 ph_b={ph_b}/8 (est/9024={:.1})", bad as f64 * 9024.0 / 512.0);
        }

        // B. Bruchphasli (mul_128_tight_hmr + repay_mul_phase_128) on 512 shots!
        {
            let mut b = B::new();
            let dx_q = b.alloc_n(256);
            let lam_q = b.alloc_n(256);
            let t1_q = b.alloc_n(128);
            let y_q = b.alloc_n(256);
            let cln = b.alloc_n(130);
            let m_dy = b.fresh_bits(128);
            mul_128_tight_hmr(&mut b, &t1_q, &y_q, &cln, &dx_q[0..125], &m_dy);
            repay_mul_phase_128(&mut b, &dx_q, &lam_q, &m_dy, &cln[0..109]);
            b.flush_dependency();
            let (mut bad, mut ph_b) = (0usize, 0usize);
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    put_n(&mut init, &dx_q, lane, c.dx);
                    put_n(&mut init, &lam_q, lane, c.lam);
                    put_n(&mut init, &t1_q, lane, c.t1);
                    put_n(&mut init, &y_q, lane, c.dy);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                if sim.phase != 0 { ph_b += 1; }
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    if get_n(&sim.q, &y_q, lane) != c.ym1 { bad += 1; }
                }
            }
            eprintln!("[DETAIL] Bruchphasli (512): bad={bad}/512 ph_b={ph_b}/8 (est/9024={:.1})", bad as f64 * 9024.0 / 512.0);
        }

        // C. Inspect EXACT failure mode on ScanB, ScanBp, DIV1, Walk1, and ScanIp(e=24 vs e=12)!
        for &(kind, e, label) in &[(ScanKind::ScanB, 10usize, "ScanB"), (ScanKind::ScanBp, 10usize, "ScanBp")] {
            let mut b = B::new();
            let ox_b = b.declare_bits(2, 256);
            let oy_b = b.declare_bits(3, 256);
            let cl_rns = Rns10ClCache::build(&mut b, &ox_b, &oy_b, 104);
            let cl_p = ClModPCache::build(&mut b, &ox_b, &oy_b);
            let r_q = b.alloc_n(128);
            let t_q = b.alloc_n(128);
            let y_q = b.alloc_n(256 - e);
            let sg_q = b.alloc();
            let dst = b.alloc_n(e);
            let cln = b.alloc_n(127);
            let m_bits = b.fresh_bits(e);
            let mut dirty = Vec::new();
            dirty.extend_from_slice(&y_q); dirty.extend_from_slice(&r_q); dirty.extend_from_slice(&t_q);
            let inp = ScanInputs { kind, e, r: Some(&r_q), t: Some(&t_q), x: None, y: &y_q, sign: Some(sg_q), ox: &ox_b, oy: &oy_b };
            chli_pruefer_scan(&mut b, &inp, &dst, &m_bits, &cl_rns, &cl_p, &cln, &dirty);
            b.flush_dependency();
            let mask_e = (N::from(1u64) << e) - N::from(1u64);
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    let (rv, tv, yv, sv) = if kind == ScanKind::ScanB { (c.r1, c.t1, c.dy, c.s1) } else { (c.r2, c.t2, c.lam, c.s2) };
                    put_n(&mut init, &r_q, lane, rv); put_n(&mut init, &t_q, lane, tv); put_n(&mut init, &y_q, lane, yv >> e);
                    if sv { init[sg_q.0 as usize] |= 1u64 << lane; }
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|bits| {
                    for (i, &bid) in ox_b.iter().enumerate() { if ox_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                    for (i, &bid) in oy_b.iter().enumerate() { if oy_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                });
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    let want = (if kind == ScanKind::ScanB { c.dy } else { c.lam }) & mask_e;
                    let got = get_n(&sim.q, &dst, lane);
                    if got != want {
                        eprintln!("  [{label} FAIL] shot={} got={} want={} ({})",
                            bi * 64 + lane, got, want, if got.is_zero() { "TRUE_ROOT_MISS" } else { "FALSE_POSITIVE_XOR" });
                    }
                }
            }
        }

        // D. Inspect DIV1 failing shot: check bitlen(r1) and gcd(r1, ym1)!
        {
            let mut b = B::new();
            let r_q = b.alloc_n(128);
            let y_q = b.alloc_n(256);
            let cln = b.alloc_n(131);
            let pass = b.alloc_n(125);
            div_128_mod_p(&mut b, &r_q, &y_q, &cln, &pass);
            b.flush_dependency();
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    put_n(&mut init, &r_q, lane, c.r1);
                    put_n(&mut init, &y_q, lane, c.ym1);
                    put_n(&mut init, &pass, lane, c.t1 >> 4);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    let gy = get_n(&sim.q, &y_q, lane);
                    let want = if c.s1 { sub_p(N::ZERO, c.lam) } else { c.lam };
                    if gy != want {
                        let r_bl = (0..128).rev().find(|&k| c.r1.bit(k)).map(|k| k + 1).unwrap_or(0);
                        eprintln!("  [DIV1 FAIL] shot={} bl(r1)={r_bl} r1_ctz={}",
                            bi * 64 + lane, (0..128).find(|&k| c.r1.bit(k)).unwrap_or(128));
                    }
                }
            }
        }

        // E. Test ScanIp at e = 12 (vs e = 24) on 512 shots!
        for e_ip in [12usize, 16usize] {
            let mut b = B::new();
            let ox_b = b.declare_bits(2, 256);
            let oy_b = b.declare_bits(3, 256);
            let cl_rns = Rns10ClCache::build(&mut b, &ox_b, &oy_b, 104);
            let x_q = b.alloc_n(256);
            let y_hi = b.alloc_n(256 - e_ip);
            let dst = b.alloc_n(e_ip);
            let cln = b.alloc_n(128);
            let m_bits = b.fresh_bits(e_ip);
            scan_ip_linear(&mut b, &x_q, &y_hi, &dst, &m_bits, &ox_b, &oy_b, &cl_rns, &cln);
            b.flush_dependency();
            let mut bad = 0usize;
            let mask_e = (N::from(1u64) << e_ip) - N::from(1u64);
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    put_n(&mut init, &x_q, lane, c.dx2);
                    put_n(&mut init, &y_hi, lane, c.ndy >> e_ip);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|bits| {
                    for (i, &bid) in ox_b.iter().enumerate() { if ox_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                    for (i, &bid) in oy_b.iter().enumerate() { if oy_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                });
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    if get_n(&sim.q, &dst, lane) != (c.ndy & mask_e) { bad += 1; }
                }
            }
            eprintln!("[DETAIL] ScanIp e={e_ip} (512): tof={} bad={bad}/512 (est/9024={:.1})", b.tof, bad as f64 * 9024.0 / 512.0);
        }

        // F. Inspect Walk 1 failing shot!
        {
            let sched = sub100m_inv_sched(Q640_CAP + Q640_E_WALK);
            let mut b = B::new();
            let x = b.alloc_n(256);
            let y_hi = b.alloc_n(256 - Q640_E_WALK);
            let sign = b.alloc();
            let (q1, _pair1) = run_walk_q640(&mut b, &x, &y_hi, sign, &sched);
            b.flush_dependency();
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    put_n(&mut init, &x, lane, c.dx);
                    put_n(&mut init, &y_hi, lane, c.dy >> Q640_E_WALK);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    let gr = get_n(&sim.q, &x[0..128], lane);
                    let gt = get_n(&sim.q, &q1, lane);
                    let gs = ((sim.q[sign.0 as usize] >> lane) & 1) != 0;
                    if gr != c.r1 || gt != c.t1 || gs != c.s1 {
                        // Compute max Euclid quotient along dx!
                        let pp = p();
                        let half = (pp + N::from(1u64)) >> 1;
                        let xr = if c.dx >= half { pp - c.dx } else { c.dx };
                        let (mut r0, mut r1) = (pp, xr);
                        let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
                        let lim = N::from(1u64) << 128;
                        let mut max_q = N::ZERO;
                        let mut max_q_tbl = 0usize;
                        loop {
                            let q = r0 / r1;
                            let r2 = r0 - q * r1;
                            let t2 = q * t1 + t0;
                            if q > max_q {
                                max_q = q;
                                max_q_tbl = (0..128).rev().find(|&k| t1.bit(k)).map(|k| k + 1).unwrap_or(0);
                            }
                            if t2 >= lim { break; }
                            r0 = r1; r1 = r2; t0 = t1; t1 = t2;
                        }
                        let q_bl = (0..256).rev().find(|&k| max_q.bit(k)).map(|k| k + 1).unwrap_or(0);
                        let t1_bl = (0..128).rev().find(|&k| c.t1.bit(k)).map(|k| k + 1).unwrap_or(0);
                        eprintln!("  [Walk1 FAIL] shot={} max_q_bits={q_bl} (at t1_bl={max_q_tbl}) final_t1_bl={t1_bl} sign_ok={}",
                            bi * 64 + lane, gs == c.s1);
                    }
                }
            }
        }
    }

    #[test]
    fn test_q640_diag_div_scanip() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let (ox_val, oy_val) = o;
        let mut pt = o;
        for _ in 0..31 { pt = ec_add(pt, (gx, gy)); }
        const NS: usize = 512;
        struct Case { dx: N, dy: N, r1: N, t1: N, s1: bool, ym1: N, lam: N, dx2: N, ndy: N }
        let mut cases = Vec::with_capacity(NS);
        for _ in 0..NS {
            let dx = sub_p(pt.0, ox_val);
            let dy = sub_p(pt.1, oy_val);
            let (r1, t1, s1) = euclid_tstop(dx);
            let ym1 = mul_p(t1, dy);
            let lam = mul_p(dy, inv_p(dx));
            let dx2 = sub_p(sub_p(mul_p(lam, lam), dx), mul_p(N::from(3u64), ox_val));
            let ndy = mul_p(lam, dx2);
            cases.push(Case { dx, dy, r1, t1, s1, ym1, lam, dx2, ndy });
            pt = ec_add(pt, (gx, gy));
        }

        // 1. Diagnose DIV1 shot 466 under TRIM={116, 0} x SCAP={20, 0}!
        {
            let c = &cases[466];
            // Compute gcd(r1, ym1 % r1) and z_exact = ym1 % r1!
            let z_rem = c.ym1 % c.r1;
            let mut a = c.r1;
            let mut bb = z_rem;
            while !bb.is_zero() { let t = a % bb; a = bb; bb = t; }
            let g_val = a;
            let z_bl = (0..128).rev().find(|&k| z_rem.bit(k)).map(|k| k + 1).unwrap_or(0);
            let r_bl = (0..128).rev().find(|&k| c.r1.bit(k)).map(|k| k + 1).unwrap_or(0);
            let g_bl = (0..128).rev().find(|&k| g_val.bit(k)).map(|k| k + 1).unwrap_or(0);
            // Also check k = quot = (ym1 / r1) and Euclid max_q of (r1, z_rem)!
            let mut ea = c.r1; let mut eb = z_rem; let mut emax_q = N::ZERO;
            while !eb.is_zero() { let q = ea / eb; if q > emax_q { emax_q = q; } let t = ea - q * eb; ea = eb; eb = t; }
            let q_bl = (0..128).rev().find(|&k| emax_q.bit(k)).map(|k| k + 1).unwrap_or(0);
            eprintln!("[DIV1 shot=466] bl(r1)={r_bl} bl(z_rem)={z_bl} gcd={g_val} (bl={g_bl}) euclid_max_q_bits={q_bl} r1%2={} ym1%r1==0?{}",
                c.r1.bit(0) as u8, z_rem.is_zero());

            let scap_list: Vec<(usize, usize)> = std::env::var("DIV_SCAPS").ok()
                .map(|v| v.split(',').filter_map(|t| t.trim().parse().ok()).map(|c| (0usize, c)).collect())
                .unwrap_or_else(|| vec![(116usize, 20usize), (0, 20), (116, 0), (0, 0)]);
            for &(trim, scap) in &scap_list {
                std::env::set_var("SUB100M_DIV_TRIM", trim.to_string());
                std::env::set_var("RELAY_S_CAP", scap.to_string());
                let mut b = B::new();
                let r_q = b.alloc_n(128);
                let y_q = b.alloc_n(256);
                let cln = b.alloc_n(131);
                let pass = b.alloc_n(125);
                div_128_mod_p(&mut b, &r_q, &y_q, &cln, &pass);
                b.flush_dependency();
                let mut init = vec![0u64; b.width() as usize];
                put_n(&mut init, &r_q, 0, c.r1);
                put_n(&mut init, &y_q, 0, c.ym1);
                put_n(&mut init, &pass, 0, c.t1 >> 4);
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                let gy = get_n(&sim.q, &y_q, 0);
                let want = if c.s1 { sub_p(N::ZERO, c.lam) } else { c.lam };
                eprintln!("  DIV1(trim={trim:3}, scap={scap:2}): tof={:9} ok={} anc={:#x} phase={:#x}",
                    b.tof, gy == want, cln.iter().fold(0u64, |acc, &q| acc | sim.q[q.0 as usize]), sim.phase);
            }
            std::env::remove_var("SUB100M_DIV_TRIM");
            std::env::remove_var("RELAY_S_CAP");
        }

        // 2. Diagnose ScanIp (e = 12) failing shots in detail!
        {
            let e_ip = 12usize;
            let mut b = B::new();
            let ox_b = b.declare_bits(2, 256);
            let oy_b = b.declare_bits(3, 256);
            let cl_rns = Rns10ClCache::build(&mut b, &ox_b, &oy_b, 104);
            let x_q = b.alloc_n(256);
            let y_hi = b.alloc_n(256 - e_ip);
            let dst = b.alloc_n(e_ip);
            let cln = b.alloc_n(128);
            let m_bits = b.fresh_bits(e_ip);
            scan_ip_linear(&mut b, &x_q, &y_hi, &dst, &m_bits, &ox_b, &oy_b, &cl_rns, &cln);
            b.flush_dependency();
            let mask_e = (N::from(1u64) << e_ip) - N::from(1u64);
            let pp = p();
            for bi in 0..8 {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    put_n(&mut init, &x_q, lane, c.dx2);
                    put_n(&mut init, &y_hi, lane, c.ndy >> e_ip);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|bits| {
                    for (i, &bid) in ox_b.iter().enumerate() { if ox_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                    for (i, &bid) in oy_b.iter().enumerate() { if oy_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                });
                for lane in 0..64 {
                    let c = &cases[bi * 64 + lane];
                    let got = get_n(&sim.q, &dst, lane);
                    let want = c.ndy & mask_e;
                    if got != want {
                        // Compute exact Euclid on B = 2*(N0 + oy) mod P!
                        let n0 = (c.ndy >> e_ip) << e_ip;
                        let b_val = add_p(add_p(n0, oy_val), add_p(n0, oy_val));
                        let b_hi = b_val >> (256 - (2 * e_ip + 4)); // w = 28
                        let w = 2 * e_ip + 4;
                        let two_w = 1u128 << w;
                        let mut a_in = b_hi.as_limbs()[0] as u128;
                        if a_in >= (1u128 << (w - 1)) { a_in = two_w - a_in; }
                        let (mut r0, mut r1) = (two_w, a_in);
                        let (mut t0, mut t1) = (0u128, 1u128);
                        let b_lim = e_ip + 1;
                        let mut max_q = 0u128;
                        while r1 > 0 {
                            let q = r0 / r1;
                            if q > max_q { max_q = q; }
                            let t2 = q * t1 + t0;
                            if t2 >= (1u128 << b_lim) {
                                // final partial q=1 check
                                break;
                            }
                            let r2 = r0 - q * r1;
                            r0 = r1; r1 = r2; t0 = t1; t1 = t2;
                        }
                        let g64 = got.as_limbs()[0];
                        let w64 = want.as_limbs()[0];
                        let diff = g64 as i64 - w64 as i64;
                        let carry_n0_oy = (n0 + oy_val) >= pp;
                        let low_carry_bit = (((n0 + oy_val) >> (255 - w)) & N::from(1u64)) != ((((n0 >> (255 - w)) + (oy_val >> (255 - w))) & N::from(1u64)));
                        eprintln!("  [ScanIp e=12 FAIL] shot={} got={g64} want={w64} diff={diff} t1={t1} r1={r1} (bl_r1={}) max_q={max_q} carry_p={carry_n0_oy} low_c={low_carry_bit}",
                            bi * 64 + lane, 128 - r1.leading_zeros());
                    }
                }
            }
        }
    }

    #[test]
    fn test_walk1_2048_and_scanb() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let (ox_val, oy_val) = o;
        let mut pt = o;
        for _ in 0..31 { pt = ec_add(pt, (gx, gy)); }

        const NB: usize = 32; // 2048 shots!
        const NS: usize = NB * 64;
        let mut dxs = Vec::with_capacity(NS);
        let mut dys = Vec::with_capacity(NS);
        let mut refs = Vec::with_capacity(NS);
        for _ in 0..NS {
            let dx = sub_p(pt.0, ox_val);
            let dy = sub_p(pt.1, oy_val);
            dxs.push(dx);
            dys.push(dy);
            refs.push(euclid_tstop(dx));
            pt = ec_add(pt, (gx, gy));
        }

        // 1. Walk 1 across 2048 shots!
        let sched = sub100m_inv_sched(Q640_CAP + Q640_E_WALK);
        {
            let mut b = B::new();
            let x = b.alloc_n(256);
            let y_hi = b.alloc_n(256 - Q640_E_WALK);
            let sign = b.alloc();
            let (q1, _pair1) = run_walk_q640(&mut b, &x, &y_hi, sign, &sched);
            b.flush_dependency();
            let mut bad = 0usize;
            for bi in 0..NB {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let idx = bi * 64 + lane;
                    put_n(&mut init, &x, lane, dxs[idx]);
                    put_n(&mut init, &y_hi, lane, dys[idx] >> Q640_E_WALK);
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                for lane in 0..64 {
                    let idx = bi * 64 + lane;
                    let (wr, wt, ws) = refs[idx];
                    let gr = get_n(&sim.q, &x[0..128], lane);
                    let gt = get_n(&sim.q, &q1, lane);
                    let gs = ((sim.q[sign.0 as usize] >> lane) & 1) != 0;
                    if gr != wr || gt != wt || gs != ws {
                        bad += 1;
                        let pp = p();
                        let half = (pp + N::from(1u64)) >> 1;
                        let xr = if dxs[idx] >= half { pp - dxs[idx] } else { dxs[idx] };
                        let (mut r0, mut r1) = (pp, xr);
                        let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
                        let lim = N::from(1u64) << 128;
                        let mut big_qs = Vec::new();
                        loop {
                            let q = r0 / r1;
                            let r2 = r0 - q * r1;
                            let t2 = q * t1 + t0;
                            let q_bl = (0..256).rev().find(|&k| q.bit(k)).map(|k| k + 1).unwrap_or(0);
                            if q_bl >= 9 {
                                let t1_bl = (0..128).rev().find(|&k| t1.bit(k)).map(|k| k + 1).unwrap_or(0);
                                let t2_bl = (0..256).rev().find(|&k| t2.bit(k)).map(|k| k + 1).unwrap_or(0);
                                big_qs.push((t1_bl, q_bl, t2_bl));
                            }
                            if t2 >= lim { break; }
                            r0 = r1; r1 = r2; t0 = t1; t1 = t2;
                        }
                        if bad <= 10 {
                            eprintln!("  [Walk1 FAIL #{bad}] shot={idx} big_qs(t1_bl,q_bl,t2_bl)={big_qs:?}");
                        }
                    }
                }
            }
            eprintln!("[M] Walk1 (2048 shots): bad={bad}/2048 (est/9024={:.2}, x2_walks={:.2})",
                bad as f64 * 9024.0 / 2048.0, bad as f64 * 2.0 * 9024.0 / 2048.0);
        }

        // 2. ScanB (k_check=21) across 512 shots (8 batches)!
        {
            let e = 10usize;
            let mut b = B::new();
            let ox_b = b.declare_bits(2, 256);
            let oy_b = b.declare_bits(3, 256);
            let cl_rns = Rns10ClCache::build(&mut b, &ox_b, &oy_b, 104);
            let cl_p = ClModPCache::build(&mut b, &ox_b, &oy_b);
            let r_q = b.alloc_n(128);
            let t_q = b.alloc_n(128);
            let y_q = b.alloc_n(256 - e);
            let sg_q = b.alloc();
            let dst = b.alloc_n(e);
            let cln = b.alloc_n(127);
            let m_bits = b.fresh_bits(e);
            let mut dirty = Vec::new();
            dirty.extend_from_slice(&y_q); dirty.extend_from_slice(&r_q); dirty.extend_from_slice(&t_q);
            let inp = ScanInputs { kind: ScanKind::ScanB, e, r: Some(&r_q), t: Some(&t_q), x: None, y: &y_q, sign: Some(sg_q), ox: &ox_b, oy: &oy_b };
            chli_pruefer_scan(&mut b, &inp, &dst, &m_bits, &cl_rns, &cl_p, &cln, &dirty);
            b.flush_dependency();
            let mut bad = 0usize;
            let mut misses = 0usize;
            let mut fps = 0usize;
            let mask_e = (N::from(1u64) << e) - N::from(1u64);
            for bi in 0..8 {
                let mut init = vec![0u64; b.width() as usize];
                for lane in 0..64 {
                    let idx = bi * 64 + lane;
                    let (rv, tv, sv) = refs[idx];
                    put_n(&mut init, &r_q, lane, rv);
                    put_n(&mut init, &t_q, lane, tv);
                    put_n(&mut init, &y_q, lane, dys[idx] >> e);
                    if sv { init[sg_q.0 as usize] |= 1u64 << lane; }
                }
                let sim = run_sim64(&b.ops, b.width() as usize, &|q| q.copy_from_slice(&init), &|bits| {
                    for (i, &bid) in ox_b.iter().enumerate() { if ox_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                    for (i, &bid) in oy_b.iter().enumerate() { if oy_val.bit(i) { bits[bid.0 as usize] = u64::MAX; } }
                });
                for lane in 0..64 {
                    let idx = bi * 64 + lane;
                    let want = dys[idx] & mask_e;
                    let got = get_n(&sim.q, &dst, lane);
                    if got != want {
                        bad += 1;
                        if got.is_zero() { misses += 1; } else { fps += 1; }
                    }
                }
            }
            eprintln!("[M] ScanB k_check=21 (512 shots): tof={} bad={bad}/512 (misses={misses}, fps={fps}, est/9024={:.2})",
                b.tof, bad as f64 * 9024.0 / 512.0);
        }
    }

    #[test]
    fn test_walk1_bisect_3shots() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let (ox_val, oy_val) = o;
        let mut pt = o;
        for _ in 0..31 { pt = ec_add(pt, (gx, gy)); }
        let targets = [469usize, 1639, 1726];
        let mut dxs = [N::ZERO; 3];
        let mut dys = [N::ZERO; 3];
        for i in 0..=1726 {
            if let Some(pos) = targets.iter().position(|&t| t == i) {
                dxs[pos] = sub_p(pt.0, ox_val);
                dys[pos] = sub_p(pt.1, oy_val);
            }
            pt = ec_add(pt, (gx, gy));
        }

        let sched = sub100m_inv_sched(Q640_CAP + Q640_E_WALK);
        // Compute exact Euclid (r, t_prev, t, sign) at each boundary `ti`!
        let euclid_at_ti = |dx: N, ti: usize| -> (N, N, N, bool) {
            let pp = p();
            let half = (pp + N::from(1u64)) >> 1;
            let mut sig = dx >= half;
            let xr = if sig { pp - dx } else { dx };
            let (mut r0, mut r1) = (pp, xr);
            let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
            let lim = N::from(1u64) << ti;
            loop {
                let q = r0 / r1;
                let r2 = r0 - q * r1;
                let t2 = q * t1 + t0;
                if t2 >= lim { break; }
                r0 = r1; r1 = r2; t0 = t1; t1 = t2; sig = !sig;
            }
            (r1, t0, t1, sig)
        };

        // Run prefix sched[0..=k] for k in 0..sched.len() (using binary search for each of 3 lanes?
        // Even simpler: 1 forward run recording snapshots? No, just test 10 evenly spaced k + binary search!)
        let test_prefix = |k_len: usize, cap_eff: usize, cmp_bits: usize| -> [bool; 3] {
            let mut b = B::new();
            let x = b.alloc_n(256);
            let y_hi = b.alloc_n(256 - Q640_E_WALK);
            let sign = b.alloc();
            let prev_q = lehmer_q_cap();
            let prev_o = lehmer_outer_q_cap();
            set_lehmer_outer_q_cap(cap_eff);
            set_lehmer_q_cap(cap_eff);
            b.live += Q640_E_WALK as u64;
            b.allow_rec_free = true;
            b.stage_words = true;
            b.staged_cmp_bits = cmp_bits;
            b.begin();
            inverse_reflection(&mut b, &x, sign, true);
            inverse_reflection(&mut b, &x, sign, false);
            let mut q = Vec::with_capacity(128);
            for cs in &sched[..k_len] {
                q.extend(b.alloc_n(cs.b_step));
                if cs.tprev == 0 { b.x(q[0]); }
                h_col_256(&mut b, &x, &q, cs, sign, &y_hi);
            }
            b.stage_words = false;
            let _pair = b.play_product_pair(false, &y_hi);
            b.live -= Q640_E_WALK as u64;
            set_lehmer_q_cap(prev_q);
            set_lehmer_outer_q_cap(prev_o);
            b.flush_dependency();

            let ti = sched[k_len - 1].ti;
            let mut init = vec![0u64; b.width() as usize];
            for lane in 0..3 {
                put_n(&mut init, &x, lane, dxs[lane]);
                put_n(&mut init, &y_hi, lane, dys[lane] >> Q640_E_WALK);
            }
            let sim = run_sim64(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init), &|_| {});
            let mut ok = [false; 3];
            for lane in 0..3 {
                let (wr, _wtp, wt, ws) = euclid_at_ti(dxs[lane], ti);
                let gr = get_n(&sim.q, &x[0..256 - ti], lane);
                let gt = get_n(&sim.q, &q, lane);
                let gs = ((sim.q[sign.0 as usize] >> lane) & 1) != 0;
                ok[lane] = gr == wr && gt == wt && gs == ws;
            }
            ok
        };

        // Binary search the exact first failing column for each of the 3 shots!
        for lane in 0..3 {
            let (mut lo, mut hi) = (1usize, sched.len());
            while lo < hi {
                let mid = (lo + hi) / 2;
                if test_prefix(mid, 650, 48)[lane] { lo = mid + 1; } else { hi = mid; }
            }
            let cs = &sched[lo - 1];
            let (r_pre, tp_pre, t_pre, _) = euclid_at_ti(dxs[lane], cs.tprev);
            let (r_post, _, t_post, _) = euclid_at_ti(dxs[lane], cs.ti);
            let ok_cmp0 = test_prefix(lo, 650, 0)[lane];
            let ok_cap720 = test_prefix(lo, 720, 48)[lane];
            eprintln!(
                "[WALK1 BISECT] shot={} FIRST FAIL col {}/{} (tprev={}->ti={} b_step={} w={} q0={}) ok_cmp0={ok_cmp0} ok_cap720={ok_cap720} bl(t_pre)={} bl(t_post)={} bl(r_pre)={} bl(r_post)={} bl(tp_pre)={}",
                targets[lane], lo, sched.len(), cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits,
                (0..128).rev().find(|&k| t_pre.bit(k)).map(|k| k + 1).unwrap_or(0),
                (0..128).rev().find(|&k| t_post.bit(k)).map(|k| k + 1).unwrap_or(0),
                (0..256).rev().find(|&k| r_pre.bit(k)).map(|k| k + 1).unwrap_or(0),
                (0..256).rev().find(|&k| r_post.bit(k)).map(|k| k + 1).unwrap_or(0),
                (0..128).rev().find(|&k| tp_pre.bit(k)).map(|k| k + 1).unwrap_or(0),
            );
        }
    }

    /// Full circuit with a different second point `(ox, oy)` on every lane, as the official
    /// evaluator draws it (the other full tests fix `o = 8G` for all lanes). `RAND_NB` batches of 64
    /// (default 8). Every failing lane is reported with its error pattern; under `RAND_STAGES=1` the
    /// simulation stops at every stage boundary and reports, for each failing lane, which classical
    /// value the `x` / `y` registers hold and which wires outside `x`/`y` are dirty on that lane only.
    #[test]
    fn test_q640_full_rand_o() {
        std::env::set_var("Q640_PROF", "1");
        let mut nb: usize = std::env::var("RAND_NB").ok().and_then(|v| v.parse().ok()).unwrap_or(8);
        let stages = std::env::var("RAND_STAGES").map(|v| v != "0").unwrap_or(false);
        // RAND_FIXED_O=1: keep o = 8G on every lane (control: is the failure class o-dependent at all?)
        let fixed_o = std::env::var("RAND_FIXED_O").map(|v| v != "0").unwrap_or(false);
        // RAND_WALK_ALONE=1: re-run Walk 1 standalone on each failing lane's dx (context check).
        let walk_alone = std::env::var("RAND_WALK_ALONE").map(|v| v != "0").unwrap_or(false);
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let g = (gx, gy);
        // Two independent-looking sequences: t_i = (27 + i) G, o_i = (1000003 + 7 i) G via a 7G stride.
        let mut t = g;
        for _ in 0..26 { t = ec_add(t, g); }
        let mut g7 = g;
        for _ in 0..6 { g7 = ec_add(g7, g); }
        let mut o = g;
        if fixed_o {
            for _ in 0..7 { o = ec_add(o, g); }
        } else {
            for _ in 0..1000 { o = ec_add(o, g7); }
        }
        let mut ns = nb * 64;
        let mut ts = Vec::with_capacity(ns);
        let mut os = Vec::with_capacity(ns);
        let mut es = Vec::with_capacity(ns);
        for _ in 0..ns {
            ts.push(t);
            os.push(o);
            es.push(ec_add(t, o));
            t = ec_add(t, g);
            if !fixed_o { o = ec_add(o, g7); }
        }
        // RAND_CASES=<file>: explicit shots, lines "tx ty ox oy" (hex), padded to whole batches by repetition.
        if let Ok(path) = std::env::var("RAND_CASES") {
            let e: Vec<((N, N), (N, N))> = std::fs::read_to_string(&path).expect("read RAND_CASES").lines().filter_map(|l| {
                let f: Vec<&str> = l.split_whitespace().collect();
                if f.len() < 4 { return None; }
                let h = |x: &str| N::from_str_radix(x, 16).unwrap();
                Some(((h(f[0]), h(f[1])), (h(f[2]), h(f[3]))))
            }).collect();
            ns = ((e.len() + 63) / 64) * 64;
            nb = ns / 64;
            ts.clear(); os.clear(); es.clear();
            for i in 0..ns {
                let (tp, op) = e[i % e.len()];
                ts.push(tp); os.push(op); es.push(ec_add(tp, op));
            }
            eprintln!("[RAND] explicit cases: {} (padded to {ns})", e.len());
        }
        eprintln!("[RAND] nb={nb} fixed_o={fixed_o} stages={stages} walk_alone={walk_alone}");

        STAGE_MARKS.with(|m| m.borrow_mut().clear());
        let mut b = B::new();
        let (xq, yq) = point_add_q640_inner(&mut b, false);
        b.flush_dependency();
        let marks = STAGE_MARKS.with(|m| m.borrow().clone());
        let nq = Q640_CAP;

        let mut bad = 0usize;
        // First-divergence histogram: stage name -> count (x/y low-128 naming vs the reference lane, or
        // a wire dirty on the failing lane only).
        let mut first_div: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
        for bi in 0..nb {
            let mut init_q = vec![0u64; nq];
            let mut ox_m = vec![0u64; 256];
            let mut oy_m = vec![0u64; 256];
            for lane in 0..64 {
                let i = bi * 64 + lane;
                put_n(&mut init_q, &xq, lane, ts[i].0);
                put_n(&mut init_q, &yq, lane, ts[i].1);
                for k in 0..256 {
                    if os[i].0.bit(k) { ox_m[k] |= 1 << lane; }
                    if os[i].1.bit(k) { oy_m[k] |= 1 << lane; }
                }
            }
            let init_b = |bits: &mut Vec<u64>| {
                for k in 0..256 {
                    bits[2001 + k] = ox_m[k];
                    bits[3001 + k] = oy_m[k];
                }
            };
            // Simulate in stage segments on one simulator; snapshot the qubits at every boundary.
            use crate::circuit::analyze_ops;
            use crate::sim::Simulator;
            use sha3::digest::{ExtendableOutput, Update};
            let (aq, nbits, _, _) = analyze_ops(b.ops.iter());
            let mut h = sha3::Shake256::default();
            h.update(b"q640-full-rand-o");
            let mut xof = h.finalize_xof();
            let mut s = Simulator::new(nq.max(aq as usize), (nbits as usize).max(1), &mut xof);
            s.qubits.copy_from_slice(&init_q);
            init_b(&mut s.bits);
            let mut snaps: Vec<(String, Vec<u64>)> = Vec::new();
            let mut cur = 0usize;
            if stages {
                for (name, end) in &marks {
                    s.apply_iter(b.ops[cur..*end].iter());
                    cur = *end;
                    snaps.push((name.clone(), s.qubits.clone()));
                }
            }
            s.apply_iter(b.ops[cur..].iter());
            let anc_all = (512..nq).fold(0u64, |a, i| a | s.qubits[i]);
            let mut fail_mask = 0u64;
            for lane in 0..64 {
                let i = bi * 64 + lane;
                let gxv = get_n(&s.qubits, &xq, lane);
                let gyv = get_n(&s.qubits, &yq, lane);
                if gxv != es[i].0 || gyv != es[i].1 || (anc_all >> lane) & 1 != 0 {
                    fail_mask |= 1 << lane;
                }
            }
            let nfail = fail_mask.count_ones() as usize;
            bad += nfail;
            eprintln!("[RAND batch {bi}] fail_lanes={nfail}/64 mask={fail_mask:#018x} phase={:#x} anc_any={:#x}", s.phase, anc_all);
            for lane in 0..64 {
                if (fail_mask >> lane) & 1 == 0 { continue; }
                let i = bi * 64 + lane;
                let (x1, y1) = ts[i];
                let (oxv, oyv) = os[i];
                let (ex, ey) = es[i];
                let gxv = get_n(&s.qubits, &xq, lane);
                let gyv = get_n(&s.qubits, &yq, lane);
                let pp = p();
                let ydiff = sub_p(ey, gyv);
                let ydiff_bits = (0..256).rev().find(|&k| ydiff.bit(k)).map(|k| k + 1).unwrap_or(0);
                let ydiff_neg = sub_p(gyv, ey);
                let ydiff_neg_bits = (0..256).rev().find(|&k| ydiff_neg.bit(k)).map(|k| k + 1).unwrap_or(0);
                eprintln!("  [RAND FAIL lane {lane}] shot {i}: x_ok={} y_ok={} x_xor_bits={} (ey-gy) bits={} (gy-ey) bits={}",
                    gxv == ex, gyv == ey,
                    (0..256).rev().find(|&k| (gxv ^ ex).bit(k)).map(|k| k + 1).unwrap_or(0),
                    ydiff_bits, ydiff_neg_bits);
                eprintln!("    x1={x1:x}\n    y1={y1:x}\n    ox={oxv:x}\n    oy={oyv:x}\n    got_x={gxv:x}\n    exp_x={ex:x}\n    got_y={gyv:x}\n    exp_y={ey:x}");
                let _ = pp;
                if walk_alone {
                    // Walk 1 alone on this lane's dx (all 64 lanes identical), same register shape as the circuit.
                    let dxv = sub_p(x1, oxv);
                    let dyv = sub_p(y1, oyv);
                    let (r1, t1, s1) = euclid_tstop(dxv);
                    let sched = sub100m_inv_sched(Q640_CAP + Q640_E_WALK);
                    let mut wb = B::new();
                    let wx = wb.alloc_n(256);
                    let wy = wb.alloc_n(256);
                    wb.free_n(&wy[0..Q640_E_WALK]);
                    let wsign = wb.alloc();
                    let wy_hi: Vec<Q> = wy[Q640_E_WALK..256].to_vec();
                    let live_entry = wb.live;
                    let (wq, _pair) = run_walk_q640(&mut wb, &wx, &wy_hi, wsign, &sched);
                    wb.flush_dependency();
                    let mut init = vec![0u64; wb.width() as usize];
                    for l in 0..64 {
                        put_n(&mut init, &wx, l, dxv);
                        put_n(&mut init, &wy_hi, l, dyv >> Q640_E_WALK);
                    }
                    let sim = run_sim64(&wb.ops, wb.width() as usize, &|q| q.copy_from_slice(&init), &|_| {});
                    let gr = get_n(&sim.q, &wx[0..128], 0);
                    let gt = get_n(&sim.q, &wq, 0);
                    let gs = (sim.q[wsign.0 as usize] & 1) != 0;
                    let mut dirty = Vec::new();
                    let mut keep: Vec<usize> = Vec::new();
                    keep.extend(wx.iter().map(|q| q.0 as usize));
                    keep.extend(wy_hi.iter().map(|q| q.0 as usize));
                    keep.extend(wq.iter().map(|q| q.0 as usize));
                    keep.push(wsign.0 as usize);
                    for w in 0..wb.width() as usize {
                        if !keep.contains(&w) && sim.q[w] & 1 != 0 { dirty.push(w); }
                    }
                    eprintln!("    [WALK ALONE] live_entry={live_entry} r_ok={} t_ok={} s_ok={} dirty={:?} phase={:#x}",
                        gr == r1, gt == t1, gs == s1, dirty, sim.phase);
                }
                if !stages { continue; }
                // Classical candidates for the register contents at the stage boundaries.
                let dx = sub_p(x1, oxv);
                let dy = sub_p(y1, oyv);
                let (r1, t1, s1) = euclid_tstop(dx);
                let lam = mul_p(dy, inv_p(dx));
                let x3 = ex;
                let dx2 = sub_p(x3, oxv);
                let (r2, t2, s2) = euclid_tstop(dx2);
                let ym1 = mul_p(t1, dy);
                let ym2 = mul_p(r2, lam);
                let ndy = mul_p(lam, dx2);
                let ndy_n = sub_p(N::ZERO, ndy);
                let y3 = ey;
                let cands: Vec<(&str, N)> = vec![
                    ("x1", x1), ("y1", y1), ("dx", dx), ("dy", dy), ("r1", r1), ("t1", t1), ("lam", lam),
                    ("x3", x3), ("dx2", dx2), ("r2", r2), ("t2", t2), ("ym1", ym1), ("ym2", ym2),
                    ("ndy", ndy), ("-ndy", ndy_n), ("y3", y3), ("-dy", sub_p(N::ZERO, dy)),
                    ("-lam", sub_p(N::ZERO, lam)), ("-y3", sub_p(N::ZERO, y3)), ("-y1", sub_p(N::ZERO, y1)),
                    ("-dx", sub_p(N::ZERO, dx)), ("-dx2", sub_p(N::ZERO, dx2)), ("0", N::ZERO),
                ];
                let _ = (s1, s2);
                let name_of = |v: N, lo128: bool| -> String {
                    let mut names: Vec<&str> = Vec::new();
                    for (n, c) in &cands {
                        let cv = if lo128 { *c & ((N::from(1u64) << 128) - N::from(1u64)) } else { *c };
                        if cv == v { names.push(n); }
                    }
                    if names.is_empty() { "?".to_string() } else { names.join("|") }
                };
                // A passing lane in the same batch, for the "dirty on this lane only" comparison and as the
                // reference for what the registers normally hold at each boundary.
                let ok_lanes = !fail_mask;
                let ref_lane = (0..64).find(|l| (ok_lanes >> l) & 1 != 0).unwrap_or(lane);
                let rj = bi * 64 + ref_lane;
                let r_cands: Vec<(&str, N)> = {
                    let (x1, y1) = ts[rj]; let (oxv, oyv) = os[rj]; let (ex, ey) = es[rj];
                    let dx = sub_p(x1, oxv); let dy = sub_p(y1, oyv);
                    let (r1, t1, _) = euclid_tstop(dx);
                    let lam = mul_p(dy, inv_p(dx));
                    let dx2 = sub_p(ex, oxv);
                    let (r2, t2, _) = euclid_tstop(dx2);
                    let ndy = mul_p(lam, dx2);
                    vec![("x1", x1), ("y1", y1), ("dx", dx), ("dy", dy), ("r1", r1), ("t1", t1), ("lam", lam),
                         ("x3", ex), ("dx2", dx2), ("r2", r2), ("t2", t2), ("ym1", mul_p(t1, dy)), ("ym2", mul_p(r2, lam)),
                         ("ndy", ndy), ("-ndy", sub_p(N::ZERO, ndy)), ("y3", ey), ("-dy", sub_p(N::ZERO, dy)),
                         ("-lam", sub_p(N::ZERO, lam)), ("-y3", sub_p(N::ZERO, ey)), ("-y1", sub_p(N::ZERO, y1)),
                         ("-dx", sub_p(N::ZERO, dx)), ("-dx2", sub_p(N::ZERO, dx2)), ("0", N::ZERO)]
                };
                let r_name_of = |v: N, lo128: bool| -> String {
                    let mut names: Vec<&str> = Vec::new();
                    for (n, c) in &r_cands {
                        let cv = if lo128 { *c & ((N::from(1u64) << 128) - N::from(1u64)) } else { *c };
                        if cv == v { names.push(n); }
                    }
                    if names.is_empty() { "?".to_string() } else { names.join("|") }
                };
                let mut first_div_name: Option<String> = None;
                for (name, qs) in &snaps {
                    let rx = r_name_of(get_n(qs, &xq, ref_lane), false);
                    let rxlo = r_name_of(get_n(qs, &xq[0..128], ref_lane), true);
                    let ry = r_name_of(get_n(qs, &yq, ref_lane), false);
                    let rylo = r_name_of(get_n(qs, &yq[0..128], ref_lane), true);
                    let xv = get_n(qs, &xq, lane);
                    let yv = get_n(qs, &yq, lane);
                    let xlo = get_n(qs, &xq[0..128], lane);
                    let xhi = get_n(qs, &xq[128..256], lane);
                    let ylo = get_n(qs, &yq[0..128], lane);
                    let yhi = get_n(qs, &yq[128..256], lane);
                    let mut dirty_only = Vec::new();
                    let mut dirty_all = 0usize;
                    for w in 512..nq {
                        let v = qs[w];
                        if (v >> lane) & 1 != 0 {
                            dirty_all += 1;
                            if v & ok_lanes == 0 { dirty_only.push(w); }
                        }
                    }
                    let fx = name_of(xv, false); let fxlo = name_of(xlo, true);
                    let fy = name_of(yv, false); let fylo = name_of(ylo, true);
                    let diverged = fx != rx || fxlo != rxlo || fy != ry || fylo != rylo || !dirty_only.is_empty();
                    let diverged_lo = fxlo != rxlo || fylo != rylo || !dirty_only.is_empty();
                    if diverged_lo && first_div_name.is_none() {
                        first_div_name = Some(name.clone());
                        if std::env::var("RAND_DIV_HEX").is_ok() {
                            eprintln!("    [DIV_HEX shot {i} {name}] x={xv:x} y={yv:x} ref_x={:x} ref_y={:x} dirty_all={dirty_all}",
                                get_n(qs, &xq, ref_lane), get_n(qs, &yq, ref_lane));
                        }
                    }
                    eprintln!("    [{name:16}]{} x={} (lo128={} hi128={}) y={} (lo128={} hi128={}) | ref x={rx} (lo128={rxlo}) y={ry} (lo128={rylo}) | anc_dirty_lane={dirty_all} only_this_lane={:?}",
                        if diverged { " DIVERGED" } else { "" },
                        fx, fxlo, name_of(xhi, true), fy, fylo, name_of(yhi, true),
                        if dirty_only.len() > 12 { dirty_only[..12].to_vec() } else { dirty_only });
                }
                if stages {
                    let n = first_div_name.unwrap_or_else(|| "none(final only)".to_string());
                    eprintln!("    [FIRST_DIV shot {i}] {n}");
                    *first_div.entry(n).or_insert(0) += 1;
                }
            }
        }
        if stages {
            eprintln!("[M] FIRST_DIV histogram over {bad} failing lanes:");
            for (k, v) in &first_div { eprintln!("    {k:20} {v}"); }
        }
        eprintln!("[M] Q640 FULL RAND-O: bad={bad}/{ns} (est/9024={:.1})", bad as f64 * 9024.0 / ns as f64);
    }

    /// Walk-1 prefix scan over arbitrary cases: `WALK_CASES=<file>` with lines `shot dx_hex dy_hex`
    /// (up to 64). Builds the column prefix `sched[..k]` for every `k` (or `WALK_K=a..b`), simulates all
    /// cases at once and reports, per case, the first prefix whose `(r, t, sign)` is not the exact
    /// Isolated probe of the b=1 second-step flag (`b1_step_flag_ex`) at the Walk-1 room budget:
    /// `B1_TPREV` column (default 127), `B1_LIVE` live count at the call (default 641), lanes are
    /// synthetic (r_j, D, C) with r_j = floor(2p·(1+m)/(D+2C)) for a grid of margins m, plus the
    /// cases of `B1_CASES` (lines "rj D C" hex). Prints the flag per lane against the exact predicate.
    #[test]
    fn test_b1_flag_probe() {
        use super::super::lehmer_pl::b1_step_flag_ex;
        let tprev: usize = std::env::var("B1_TPREV").ok().and_then(|v| v.parse().ok()).unwrap_or(127);
        let live_at_call: u64 = std::env::var("B1_LIVE").ok().and_then(|v| v.parse().ok()).unwrap_or(641);
        let lean: usize = std::env::var("B1_LEAN_W").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
        let ti = tprev + 1;
        let pp = p();
        let two_p = pp << 1;
        // Synthetic lanes: D with bl in {117..124}, C with top bit set and D + C < 2^ti.
        let mut lanes: Vec<(N, N, N)> = Vec::new();
        let margins: [i64; 10] = [-5000, -1000, -100, -10, 10, 100, 1000, 3000, 5000, 10000]; // 1e-5 units
        let mut seed: u64 = 0x9e3779b97f4a7c15;
        let mut rnd = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
        while lanes.len() + margins.len() <= 54 {
            let dbl = 117 + (rnd() % 8) as usize;
            let mut d = N::ZERO; let mut c = N::ZERO;
            for i in 0..dbl { if rnd() & 1 == 1 || i == dbl - 1 { d = d | (N::from(1u64) << i); } }
            for i in 0..tprev { if rnd() & 1 == 1 { c = c | (N::from(1u64) << i); } }
            c = c | (N::from(1u64) << tprev);
            if d + c >= (N::from(1u64) << ti) { continue; }
            let den = d + (c << 1);
            for &m in &margins {
                // r = floor(2p * (100000 + m) / 100000 / den)
                let num = two_p / N::from(100000u64) * N::from((100000i64 + m) as u64);
                let r: N = num / den;
                if r.bit_len() as usize > 256 - tprev { continue; }
                lanes.push((r, d, c));
            }
        }
        if let Ok(path) = std::env::var("B1_CASES") {
            for line in std::fs::read_to_string(path).unwrap().lines() {
                let f: Vec<&str> = line.split_whitespace().collect();
                if f.len() >= 3 { lanes.push((N::from_str_radix(f[0], 16).unwrap(), N::from_str_radix(f[1], 16).unwrap(), N::from_str_radix(f[2], 16).unwrap())); }
            }
        }
        lanes.truncate(64);
        let nl = lanes.len();
        let mut b = B::new();
        let prev_q = lehmer_q_cap(); let prev_o = lehmer_outer_q_cap();
        set_lehmer_outer_q_cap(Q640_CAP + Q640_E_WALK);
        set_lehmer_q_cap(Q640_CAP + Q640_E_WALK);
        b.stage_words = true;
        b.allow_rec_free = true;
        b.staged_cmp_bits = 48;
        let r = b.alloc_n(256 - tprev);
        let y = b.alloc_n(tprev);
        let q = b.alloc_n(ti);
        let dirty = b.alloc_n(std::env::var("B1_DIRTY").ok().and_then(|v| v.parse().ok()).unwrap_or(240));
        let m_p = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let pad_n = live_at_call.saturating_sub(b.live) as usize;
        let pad = b.alloc_n(pad_n);
        eprintln!("[B1PROBE] tprev={tprev} live={} cap={} lean_w_override={lean} lanes={nl}", b.live, lehmer_q_cap());
        b.begin(); // outer recording, closed by play_product_pair (as in the walk tests)
        b.begin();
        let h_arg = if std::env::var("B1_H_IS_C0").map(|v| v == "1").unwrap_or(false) { c0 } else { h };
        b1_step_flag_ex(&mut b, &r, &y, &q, q[tprev], m_p, None, c0, h_arg, &dirty);
        let rec = b.end_fresh_word(&[m_p]);
        b.play(&rec, false);
        b.stage_words = false;
        let _ = b.play_product_pair(false, &[]);
        b.flush_dependency();
        set_lehmer_q_cap(prev_q); set_lehmer_outer_q_cap(prev_o);
        let mut init = vec![0u64; b.width() as usize];
        for (lane, (rj, d, c)) in lanes.iter().enumerate() {
            put_n(&mut init, &r, lane, *rj);
            put_n(&mut init, &y, lane, *d);
            put_n(&mut init, &q, lane, *c);
        }
        for (i, w) in dirty.iter().enumerate() { init[w.0 as usize] = 0x5555aaaa33cc0ff0u64.rotate_left(i as u32 % 64); }
        let _ = pad;
        let sim = run_sim64(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init), &|_| {});
        let mut n_wrong = 0usize;
        for (lane, (rj, d, c)) in lanes.iter().enumerate() {
            let got = ((sim.q[m_p.0 as usize] >> lane) & 1) != 0;
            let fits = *d + *c < (N::from(1u64) << ti);
            let prod = *rj * (*d + (*c << 1));
            let want = fits && prod < two_p;
            let ratio = if prod >= two_p { (prod - two_p) } else { two_p - prod };
            let rel = (ratio << 20) / two_p; // in 2^-20 units
            let dirty_ok = dirty.iter().enumerate().all(|(i, w)| ((sim.q[w.0 as usize] >> lane) & 1) == ((0x5555aaaa33cc0ff0u64.rotate_left(i as u32 % 64) >> lane) & 1));
            let anc = [c0, h].iter().filter(|w| (sim.q[w.0 as usize] >> lane) & 1 != 0).count();
            if got != want { n_wrong += 1; }
            eprintln!("  lane {lane:2}: bl(r)={} bl(D)={} fits={} prod/2p-1={}{}·2^-20 want={} got={} {} dirty_ok={dirty_ok} anc={anc}",
                rj.bit_len(), d.bit_len(), fits as u8, if prod >= two_p { "+" } else { "-" }, rel, want as u8, got as u8, if got == want { "ok" } else { "WRONG" });
        }
        eprintln!("[M] B1PROBE tprev={tprev} wrong={n_wrong}/{nl} tof={}", b.tof);
    }

    /// Euclid state at that column's `ti`, with the column's signature and the quotient-digit analysis.
    #[test]
    fn test_walk1_scan_cases() {
        let path = std::env::var("WALK_CASES").expect("WALK_CASES=<file>");
        let txt = std::fs::read_to_string(&path).expect("read WALK_CASES");
        let mut shots: Vec<String> = Vec::new();
        let mut dxs: Vec<N> = Vec::new();
        let mut dys: Vec<N> = Vec::new();
        for line in txt.lines() {
            let f: Vec<&str> = line.split_whitespace().collect();
            if f.len() < 3 { continue; }
            shots.push(f[0].to_string());
            dxs.push(N::from_str_radix(f[1], 16).unwrap());
            dys.push(N::from_str_radix(f[2], 16).unwrap());
            if shots.len() == 64 { break; }
        }
        let nl = shots.len();
        assert!(nl > 0);
        let bl = |v: N| (0..256).rev().find(|&k| v.bit(k)).map(|k| k + 1).unwrap_or(0);
        let sched = sub100m_inv_sched(Q640_CAP + Q640_E_WALK);
        let (k_lo, k_hi): (usize, usize) = std::env::var("WALK_K").ok().and_then(|v| {
            let (a, b) = v.split_once("..")?; Some((a.parse().ok()?, b.parse().ok()?))
        }).unwrap_or((1, sched.len()));
        let euclid_at_ti = |dx: N, ti: usize| -> (N, N, N, bool) {
            let pp = p();
            let half = (pp + N::from(1u64)) >> 1;
            let mut sig = dx >= half;
            let xr = if sig { pp - dx } else { dx };
            let (mut r0, mut r1) = (pp, xr);
            let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
            let lim = N::from(1u64) << ti;
            loop {
                let q = r0 / r1;
                let r2 = r0 - q * r1;
                let t2 = q * t1 + t0;
                if t2 >= lim { break; }
                r0 = r1; r1 = r2; t0 = t1; t1 = t2; sig = !sig;
            }
            (r1, t0, t1, sig)
        };
        let mut first_bad: Vec<Option<usize>> = vec![None; nl];
        for k_len in k_lo..=k_hi {
            let mut b = B::new();
            let x = b.alloc_n(256);
            let y_hi = b.alloc_n(256 - Q640_E_WALK);
            let sign = b.alloc();
            let prev_q = lehmer_q_cap();
            let prev_o = lehmer_outer_q_cap();
            set_lehmer_outer_q_cap(Q640_CAP + Q640_E_WALK);
            set_lehmer_q_cap(Q640_CAP + Q640_E_WALK);
            b.live += Q640_E_WALK as u64;
            b.allow_rec_free = true;
            b.stage_words = true;
            b.staged_cmp_bits = 48;
            b.begin();
            inverse_reflection(&mut b, &x, sign, true);
            inverse_reflection(&mut b, &x, sign, false);
            let mut q = Vec::with_capacity(128);
            let mut live_entry = 0u64;
            for (ci, cs) in sched[..k_len].iter().enumerate() {
                q.extend(b.alloc_n(cs.b_step));
                if cs.tprev == 0 { b.x(q[0]); }
                if ci + 1 == k_len { live_entry = b.live; }
                h_col_256(&mut b, &x, &q, cs, sign, &y_hi);
            }
            let sig: Vec<u64> = b.col_sig.0.clone();
            let sig1: Vec<u64> = b.col_sig.1.clone();
            b.stage_words = false;
            let pair = b.play_product_pair(false, &y_hi);
            // WALK_UNDO=1: append the exact adjoint (undo_staged_pair) and check the round trip instead.
            let undo = std::env::var("WALK_UNDO").map(|v| v != "0").unwrap_or(false);
            if undo { b.undo_staged_pair(pair); }
            b.live -= Q640_E_WALK as u64;
            set_lehmer_q_cap(prev_q);
            set_lehmer_outer_q_cap(prev_o);
            b.flush_dependency();
            let cs = &sched[k_len - 1];
            let mut init = vec![0u64; b.width() as usize];
            for lane in 0..nl {
                put_n(&mut init, &x, lane, dxs[lane]);
                put_n(&mut init, &y_hi, lane, dys[lane] >> Q640_E_WALK);
            }
            let sim = run_sim64(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init), &|_| {});
            let mut is_reg = vec![false; b.width() as usize];
            for v in x.iter().chain(y_hi.iter()).chain(q.iter()).chain(std::iter::once(&sign)) { is_reg[v.0 as usize] = true; }
            let mut n_bad = 0usize;
            for lane in 0..nl {
                let (wr, _wtp, wt, ws) = euclid_at_ti(dxs[lane], cs.ti);
                let gr = get_n(&sim.q, &x[0..256 - cs.ti], lane);
                let gt = get_n(&sim.q, &q, lane);
                let gs = ((sim.q[sign.0 as usize] >> lane) & 1) != 0;
                let mut anc = 0usize;
                for w in 0..is_reg.len() { if !is_reg[w] && (sim.q[w] >> lane) & 1 != 0 { anc += 1; } }
                let ok = if undo {
                    // Round trip: x = dx, y intact, q = 0, sign = 0, no dirt, no phase on this lane.
                    get_n(&sim.q, &x, lane) == dxs[lane] && get_n(&sim.q, &y_hi, lane) == (dys[lane] >> Q640_E_WALK)
                        && gt.is_zero() && !gs && anc == 0 && (sim.phase >> lane) & 1 == 0
                } else { gr == wr && gt == wt && gs == ws && anc == 0 };
                if !ok {
                    n_bad += 1;
                    if first_bad[lane].is_none() {
                        first_bad[lane] = Some(k_len);
                        let (pr, ptp, pt_, _ps) = euclid_at_ti(dxs[lane], cs.tprev);
                        let pp = p();
                        let (dd, y_old, rj) = (pt_, ptp, pr);
                        let q_true = if wt >= y_old && dd > N::ZERO { (wt - y_old) / dd } else { N::ZERO };
                        let q_got = if gt >= y_old && dd > N::ZERO { (gt - y_old) / dd } else { N::ZERO };
                        let r_prev = if dd > N::ZERO && pp >= rj * y_old { (pp - rj * y_old) / dd } else { N::ZERO };
                        // Second Euclid step inside this column (double step)?
                        let (r_after1, t_after1) = (if r_prev >= q_true * rj { r_prev - q_true * rj } else { N::ZERO }, wt);
                        let _ = t_after1;
                        eprintln!("[WALKSCAN shot {}] FIRST BAD prefix={k_len} col tprev={}->ti={} b={} w={} q0={} emax={} live_entry={live_entry} sig={:?}|{:?}",
                            shots[lane], cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, sig, sig1);
                        eprintln!("    r_ok={} t_ok={} s_ok={} anc_dirty={anc} | bl: r_got={} r_want={} t_got={} t_want={} | q_true={} (bl {}) q_got={} | v2(t_new)={} v2(D)={} v2(r_new)={} | bl(r_j)={} bl(t_{{j-1}})={} bl(r_after)={}",
                            gr == wr, gt == wt, gs == ws, bl(gr), bl(wr), bl(gt), bl(wt), q_true, bl(q_true), q_got,
                            (0..256).find(|&i| wt.bit(i)).unwrap_or(0), (0..256).find(|&i| dd.bit(i)).unwrap_or(0), (0..256).find(|&i| wr.bit(i)).unwrap_or(0),
                            bl(rj), bl(ptp), bl(r_after1));
                        eprintln!("    r_got={gr:x} t_got={gt:x} s_got={} | r_want={wr:x} t_want={wt:x} s_want={} | r_j={rj:x} D={dd:x} Y={y_old:x}", gs as u8, ws as u8);
                        let dirty_ids: Vec<u32> = (0..is_reg.len()).filter(|&w| !is_reg[w] && (sim.q[w] >> lane) & 1 != 0).map(|w| w as u32).collect();
                        let yh = get_n(&sim.q, &y_hi, lane);
                        let ring: Vec<u8> = (0..8).map(|i| { let w = x[255 - cs.tprev + i].0 as usize; ((sim.q[w] >> lane) & 1) as u8 }).collect();
                        let mut y_ring = N::ZERO;
                        for k in 0..cs.tprev { if (sim.q[x[255 - k].0 as usize] >> lane) & 1 != 0 { y_ring = y_ring | (N::from(1u64) << k); } }
                        eprintln!("    y_ring(x[255-k], k<tprev)={y_ring:x} ==D:{} ==Y:{} ==C mod 2^tprev:{}", y_ring == dd, y_ring == y_old, y_ring == (wt & ((N::from(1u64) << cs.tprev) - N::from(1u64))));
                        eprintln!("    dirty_ids={dirty_ids:?} y_hi={yh:x} (want tprev-t={_wtp:x} shifted>>{}? y_hi==t_prev:{}) ring[255-tprev..+8]={ring:?} x_hi_nonzero_bits={}",
                            Q640_E_WALK, yh == _wtp, (256 - cs.ti..256).filter(|&i| (sim.q[x[i].0 as usize] >> lane) & 1 != 0).count());
                    }
                }
            }
            eprintln!("[WALKSCAN] prefix={k_len} (tprev={}->ti={} b={} w={} emax={}) bad_lanes={n_bad}/{nl}", cs.tprev, cs.ti, cs.b_step, cs.w, cs.emax);
        }
        eprintln!("[M] WALKSCAN first-bad prefixes: {:?}", shots.iter().zip(&first_bad).map(|(s, k)| format!("{s}:{}", k.map(|k| k.to_string()).unwrap_or_else(|| "ok".into()))).collect::<Vec<_>>());
    }

    /// Walk-1 column diagnostic for the three formerly failing shots (469, 1639, 1726): builds a
    /// column prefix (default: each shot's first failing column, or `DIAG_PREFIX=k`) under env-knob
    /// variants (`DIAG_VARIANTS="name:K=V,K=V;..."`, special keys `__CAP`, `__CMP`), prints the
    /// column signature, entry room and whole-prefix T, checks that every wire outside the data
    /// registers is clean on every lane, and compares r/t/sign plus the implied quotient digit
    /// against the exact Euclid state.
    #[test]
    fn test_walk1_diag_3shots() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let (ox_val, oy_val) = o;
        let mut pt = o;
        for _ in 0..31 { pt = ec_add(pt, (gx, gy)); }
        let targets = [469usize, 1639, 1726];
        let fail_cols = [53usize, 55, 43];
        let mut dxs = [N::ZERO; 3];
        let mut dys = [N::ZERO; 3];
        for i in 0..=1726 {
            if let Some(pos) = targets.iter().position(|&t| t == i) {
                dxs[pos] = sub_p(pt.0, ox_val);
                dys[pos] = sub_p(pt.1, oy_val);
            }
            pt = ec_add(pt, (gx, gy));
        }
        let bl = |v: N| (0..256).rev().find(|&k| v.bit(k)).map(|k| k + 1).unwrap_or(0);

        let sched = sub100m_inv_sched(Q640_CAP + Q640_E_WALK);
        for (i, cs) in sched.iter().enumerate() {
            eprintln!("[SCHED] col {:2} tprev={:3} ti={:3} b={:2} w={:2} q0={:2} emax={:2} m_lim={}", i + 1, cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, cs.m_lim);
        }
        let euclid_at_ti = |dx: N, ti: usize| -> (N, N, N, bool) {
            let pp = p();
            let half = (pp + N::from(1u64)) >> 1;
            let mut sig = dx >= half;
            let xr = if sig { pp - dx } else { dx };
            let (mut r0, mut r1) = (pp, xr);
            let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
            let lim = N::from(1u64) << ti;
            loop {
                let q = r0 / r1;
                let r2 = r0 - q * r1;
                let t2 = q * t1 + t0;
                if t2 >= lim { break; }
                r0 = r1; r1 = r2; t0 = t1; t1 = t2; sig = !sig;
            }
            (r1, t0, t1, sig)
        };

        // Build the prefix sched[..k_len] at cap_eff; report entry live/room, col_sig and T of the LAST column,
        // and per-lane (got vs want vs pre) for r, t, sign.
        let run_prefix = |k_len: usize, cap_eff: usize, cmp_bits: usize| {
            let mut b = B::new();
            let x = b.alloc_n(256);
            let y_hi = b.alloc_n(256 - Q640_E_WALK);
            let sign = b.alloc();
            let prev_q = lehmer_q_cap();
            let prev_o = lehmer_outer_q_cap();
            set_lehmer_outer_q_cap(cap_eff);
            set_lehmer_q_cap(cap_eff);
            b.live += Q640_E_WALK as u64;
            b.allow_rec_free = true;
            b.stage_words = true;
            b.staged_cmp_bits = cmp_bits;
            b.begin();
            inverse_reflection(&mut b, &x, sign, true);
            inverse_reflection(&mut b, &x, sign, false);
            let mut q = Vec::with_capacity(128);
            let (mut live_entry, mut tof_from) = (0u64, 0u64);
            for (ci, cs) in sched[..k_len].iter().enumerate() {
                q.extend(b.alloc_n(cs.b_step));
                if cs.tprev == 0 { b.x(q[0]); }
                if ci + 1 == k_len { live_entry = b.live; tof_from = b.tof; }
                h_col_256(&mut b, &x, &q, cs, sign, &y_hi);
            }
            // col_sig is reset at the top of every column, so after the loop it is the LAST column's signature.
            let sig: Vec<u64> = b.col_sig.0.clone();
            let sig1: Vec<u64> = b.col_sig.1.clone();
            b.stage_words = false;
            let _pair = b.play_product_pair(false, &y_hi);
            let dtof = b.tof - tof_from;
            let sig = [sig, vec![u64::MAX], sig1].concat();
            b.live -= Q640_E_WALK as u64;
            set_lehmer_q_cap(prev_q);
            set_lehmer_outer_q_cap(prev_o);
            b.flush_dependency();

            let cs = &sched[k_len - 1];
            let mut init = vec![0u64; b.width() as usize];
            for lane in 0..3 {
                put_n(&mut init, &x, lane, dxs[lane]);
                put_n(&mut init, &y_hi, lane, dys[lane] >> Q640_E_WALK);
            }
            let sim = run_sim64(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init), &|_| {});
            // Ancilla hygiene: every wire outside x / y_hi / sign / q must be |0> on every lane.
            let mut is_reg = vec![false; b.width() as usize];
            for v in x.iter().chain(y_hi.iter()).chain(q.iter()).chain(std::iter::once(&sign)) { is_reg[v.0 as usize] = true; }
            for lane in 0..3 {
                let mut cnt = 0usize; let mut first: Vec<usize> = Vec::new();
                for w in 0..is_reg.len() {
                    if !is_reg[w] && (sim.q[w] >> lane) & 1 != 0 { cnt += 1; if first.len() < 8 { first.push(w); } }
                }
                eprintln!("        [ANC lane{lane}] prefix={k_len} nonzero_ancillas={cnt} first={first:?} width={} live_end={}", b.width(), b.live);
            }
            let mut out = Vec::new();
            for lane in 0..3 {
                let (wr, _wtp, wt, ws) = euclid_at_ti(dxs[lane], cs.ti);
                let (pr, ptp, pt_, ps) = euclid_at_ti(dxs[lane], cs.tprev);
                let gr = get_n(&sim.q, &x[0..256 - cs.ti], lane);
                let gt = get_n(&sim.q, &q, lane);
                let gs = ((sim.q[sign.0 as usize] >> lane) & 1) != 0;
                let ok = gr == wr && gt == wt && gs == ws;
                let eq_pre = gr == pr && gt == pt_ && gs == ps;
                // Delta analysis: D = t_j (pt_), Y_old = t_{j-1} (ptp), r_j = pr; r_{j-1} = (p - r_j*Y_old)/D.
                let pp = p();
                let (dd, y_old, rj) = (pt_, ptp, pr);
                let q_true = if wt >= y_old && dd > N::ZERO { (wt - y_old) / dd } else { N::ZERO };
                let (q_got, rem_bl) = if gt >= y_old && dd > N::ZERO { let df = gt - y_old; (df / dd, bl(df - (df / dd) * dd)) } else { (N::ZERO, 999) };
                let r_prev = if dd > N::ZERO && pp >= rj * y_old { (pp - rj * y_old) / dd } else { N::ZERO };
                let r_from_qgot = if r_prev >= q_got * rj { r_prev - q_got * rj } else { N::ZERO };
                let prod = rj * wt;
                let gap_bits = bl(if prod >= pp { prod - pp } else { pp - prod });
                out.push(format!(
                    "lane{lane}(shot {}): ok={ok} eq_pre={eq_pre} r:{}/{} t:{}/{} s:{}/{} [got bl r={} t={} s={}] | q_true={} (bl {}) q_got={} rem_bl={} q_xor={:#b} r_got==r_prev-q_got*rj:{} (bl r_prev={} r_got={} r_want={}) prod_gap_bits={gap_bits}",
                    targets[lane], gr == wr, bl(gr), gt == wt, bl(gt), gs == ws, gs as u8, bl(gr), bl(gt), gs as u8,
                    q_true, bl(q_true), q_got, rem_bl, q_true ^ q_got, gr == r_from_qgot, bl(r_prev), bl(gr), bl(wr)
                ));
                out.push(format!("        [HEX lane{lane}] r_got={gr:x} t_got={gt:x} s_got={} | r_want={wr:x} t_want={wt:x} | pre: r_j={rj:x} D={dd:x} Y={y_old:x}", gs as u8));
            }
            (live_entry, cap_eff as u64 - live_entry, sig, dtof + (b.tof << 32), out)
        };

        // Variants come from DIAG_VARIANTS="name:K=V,K=V;name2:K=V;..." (special keys __CAP, __CMP).
        // Lanes from DIAG_LANES="0,1,2" (default all three).
        let spec = std::env::var("DIAG_VARIANTS").unwrap_or_else(|_| "base:;cmp0:__CMP=0;cap651:__CAP=651;cap655:__CAP=655".to_string());
        let variants: Vec<(String, Vec<(String, String)>)> = spec.split(';').filter(|s| !s.trim().is_empty()).map(|v| {
            let (name, kvs) = v.split_once(':').unwrap_or((v, ""));
            let envs = kvs.split(',').filter(|s| s.contains('=')).map(|kv| {
                let (k, val) = kv.split_once('=').unwrap();
                (k.trim().to_string(), val.trim().to_string())
            }).collect::<Vec<_>>();
            (name.trim().to_string(), envs)
        }).collect();
        let lanes: Vec<usize> = std::env::var("DIAG_LANES").ok()
            .map(|s| s.split(',').filter_map(|x| x.trim().parse().ok()).collect())
            .unwrap_or_else(|| vec![0, 1, 2]);
        let prefix_override: Option<usize> = std::env::var("DIAG_PREFIX").ok().and_then(|v| v.parse().ok());
        for &lane in &lanes {
            let kl = prefix_override.unwrap_or(fail_cols[lane]);
            let cs = &sched[kl - 1];
            for (name, envs) in &variants {
                let mut cap = 650usize;
                let mut cmp = 48usize;
                for (k, v) in envs {
                    match k.as_str() {
                        "__CAP" => cap = v.parse().unwrap(),
                        "__CMP" => cmp = v.parse().unwrap(),
                        _ => std::env::set_var(k, v),
                    }
                }
                let (live, room, sig, dtof, out) = run_prefix(kl, cap, cmp);
                for (k, _) in envs { if !k.starts_with("__") { std::env::remove_var(k); } }
                eprintln!("[DIAG] shot={} col={} (tprev={}->ti={} b={} w={} q0={}) variant={name} cap={cap} cmp={cmp}: live_entry={live} room={room} col_sig={sig:?} dtof={} tof_total={}",
                    targets[lane], kl, cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, dtof & 0xffff_ffff, dtof >> 32);
                eprintln!("        {}", out[2 * lane]);
                eprintln!("{}", out[2 * lane + 1]);
            }
        }
    }
}
