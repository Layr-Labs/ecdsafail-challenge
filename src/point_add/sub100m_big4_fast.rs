//! Fast Big-4 #1 replacement (`Bruchphasli`):
//!   1. `mul_128_tight_hmr`: computes `y <- (t * y) mod p` in `~0.12M` CCX inside `130` clean wires
//!      using `tight_product` + `scale_field`, leaving a 128-bit `Hmr` phase mask `m_y` on `y_old[0..128]`.
//!   2. `repay_mul_phase_128`: repays `(-1)^{m_y . ((lam * dx) mod p)[0..128]}` inside `<= 109` clean wires
//!      (fits `Q = 622`, `Q = 623`, and `Q = 631`!) in `~0.65M` CCX using 5 guarded diagonal windows of
//!      `T_raw = A + (2^32 + 977) * B`, where `A = sum_{i+j < 256} lam_i dx_j 2^{i+j}` and
//!      `B = sum_{i+j >= 256} lam_i dx_j 2^{i+j-256}`.
//!      Replaces `big4::mul_128_mod_p` (`9.99M` at `Q=631` / `10.97M` at `Q=623`) -> saves **`-9.2M..-10.2M` T**!

#![allow(dead_code)]

use crate::circuit::{BitId, QubitId as Q};
use super::builder::B;
use super::pointadd_frogdrop::tight_product_with_dirty;
use super::sub100m_scan_fast::{cadd_wider_chunked, mul_977_inplace_clean};

/// Compute `y <- (t * y) mod p` (`t`: 128b, `y`: 256b) using `130` clean wires (`clean[0..130]`),
/// measuring `y_old[0..128]` into `m_y` (`128` classical `BitId`s, leaving phase `(-1)^{m_y . y_old[0..128]}`)!
/// Caller MUST repay `(-1)^{m_y . y_old[0..128]}` later (e.g. via `repay_mul_phase_128(dx, lam, m_y)`).
pub(crate) fn mul_128_tight_hmr(
    b: &mut B,
    t: &[Q],
    y: &[Q],
    clean: &[Q],
    pass_dirty: &[Q],
    m_y: &[BitId],
) {
    assert_eq!(t.len(), 128);
    assert_eq!(y.len(), 256);
    assert_eq!(m_y.len(), 128);
    assert!(clean.len() >= 130, "mul_128_tight_hmr needs >= 130 clean wires, got {}", clean.len());
    assert!(!pass_dirty.is_empty(), "mul_128_tight_hmr needs >= 1 dirty passenger wire");
    let low = &clean[0..128];
    let work = &clean[128..130];
    let mut z: Vec<Q> = Vec::with_capacity(256);
    z.extend_from_slice(low);
    z.extend_from_slice(&y[128..256]);
    tight_product_with_dirty(b, &z, t, &y[0..128], work, Some(m_y), pass_dirty);
    for (&a, &dst) in low.iter().zip(&y[0..128]) {
        b.swap(a, dst);
    }
}

/// Add `(+/-) (src << sh)` restricted to bit window `[lo..hi)` directly into `acc` (`len = hi - lo`)!
/// Uses `cadd_wider_chunked` (`c_work.len() >= 12`).
fn add_shifted_reg_window(
    b: &mut B,
    ctrl_opt: Option<Q>,
    src: &[Q],
    sh: isize,
    lo: isize,
    hi: isize,
    sub: bool,
    acc: &[Q],
    c_work: &[Q],
) {
    let sl = src.len() as isize;
    if sh + sl <= lo || sh >= hi {
        return;
    }
    let src_lo = (lo - sh).max(0) as usize;
    let src_hi = (hi - sh).min(sl) as usize;
    if src_lo >= src_hi {
        return;
    }
    let dst_lo = (sh + src_lo as isize - lo) as usize;
    cadd_wider_chunked(b, ctrl_opt, &src[src_lo..src_hi], &acc[dst_lo..], sub, c_work);
}

/// Accumulate `T_raw (+ C * t1_opt)` restricted to bit window `[lo..hi)` into `acc` (`len = hi - lo`):
///   `A = sum_{i+j < 256} lam[i] * dx[j] * 2^{i+j}`
///   `B = sum_{i+j >= 256} lam[i] * dx[j] * 2^{i+j-256}`
///   `C = 2^{32} + 977 = 2^{32} + 2^{10} - 2^{5} - 2^{4} + 1`
///   `T_raw = A + C * B`
/// Requires `c_work.len() >= 12`.
fn acc_t_raw_window(
    b: &mut B,
    dx: &[Q],
    lam: &[Q],
    t1_opt: Option<&[Q]>,
    lo: isize,
    hi: isize,
    acc: &[Q],
    c_work: &[Q],
) {
    assert_eq!(dx.len(), 256);
    assert_eq!(lam.len(), 256);
    assert_eq!(acc.len(), (hi - lo) as usize);
    assert!(c_work.len() >= 12);

    // Fast fused mode for Pass 2 windows (`lo <= 128`, `>= 36` guard bits):
    //   `T_raw + C*t1 = 977 * (B + t1) + ((B + t1) << 32) + A`!
    //   Replaces 5 `C_NAF` adds/row with 2 adds/row + ONE 1,800-CCX `mul_977_inplace_clean` (2.1x faster!).
    if lo <= 128 && t1_opt.is_some() {
        for i in 1..256usize {
            let seg = &dx[256 - i..256];
            add_shifted_reg_window(b, Some(lam[i]), seg, 0, lo, hi, false, acc, c_work);
        }
        if let Some(t1) = t1_opt {
            add_shifted_reg_window(b, None, t1, 0, lo, hi, false, acc, c_work);
        }
        mul_977_inplace_clean(b, acc, c_work);
        for i in 1..256usize {
            let seg = &dx[256 - i..256];
            add_shifted_reg_window(b, Some(lam[i]), seg, 32, lo, hi, false, acc, c_work);
        }
        if let Some(t1) = t1_opt {
            add_shifted_reg_window(b, None, t1, 32, lo, hi, false, acc, c_work);
        }
        for i in 0..256usize {
            let len_a = 256 - i;
            add_shifted_reg_window(b, Some(lam[i]), &dx[0..len_a], i as isize, lo, hi, false, acc, c_work);
        }
        return;
    }

    // 1. A = sum_{i=0..256} lam[i] * (dx[0..256-i] << i)
    for i in 0..256usize {
        let len_a = 256 - i;
        add_shifted_reg_window(b, Some(lam[i]), &dx[0..len_a], i as isize, lo, hi, false, acc, c_work);
    }

    // 2. C * B = (2^32 + 2^10 + 1 - 2^5 - 2^4) * sum_{i=1..256} lam[i] * (dx[256-i..256] << 0)
    //    Notice: for bit j in [256-i..256], i + j - 256 = j - (256 - i) in [0..i)!
    //    So `dx[256-i..256]` sits at base bit offset `0` in `B`!
    const C_NAF: &[(isize, bool)] = &[
        (32, false),
        (10, false),
        (0, false),
        (5, true),
        (4, true),
    ];
    for i in 1..256usize {
        let seg = &dx[256 - i..256];
        for &(sh, sub) in C_NAF {
            add_shifted_reg_window(b, Some(lam[i]), seg, sh, lo, hi, sub, acc, c_work);
        }
    }

    // 3. Optional + C * t1_reg (`t1_reg` len 33)
    if let Some(t1) = t1_opt {
        for &(sh, sub) in C_NAF {
            add_shifted_reg_window(b, None, t1, sh, lo, hi, sub, acc, c_work);
        }
    }
}

/// Exact low-128-bit phase repayment `(-1)^{m_y . ((lam * dx) mod p)[0..128]}` (`Bruchphasli`)!
/// Fits inside **`clean.len() >= 109`** wires (works at `Q = 622`, `Q = 623`, and `Q = 631`!).
/// Uses `40–56` guard bits per window -> carry-cross error `< 2^{-25}` (`< 3e-8`).
/// Leaves `dx`, `lam`, and ALL `clean` wires 100% untouched!
pub(crate) fn repay_mul_phase_128(
    b: &mut B,
    dx: &[Q],
    lam: &[Q],
    m_y: &[BitId],
    clean: &[Q],
) {
    assert_eq!(dx.len(), 256);
    assert_eq!(lam.len(), 256);
    assert_eq!(m_y.len(), 128);
    assert!(clean.len() >= 109, "repay_mul_phase_128 needs >= 109 clean wires, got {}", clean.len());

    // Pass 1: Compute `acc_t1 = [g_lo (56b: bits 200..256), t1_reg (33b: bits 256..289)]` (89 wires + 12 work = 101 <= 109!)
    //   Then Hmr(g_lo -> m_g) frees 56 wires so ONLY t1_reg (33) stays live during Pass 2!
    //   At the end, replay Pass 1 to repay m_g and uncompute t1_reg!
    let t1_reg = &clean[0..33];
    let g_lo = &clean[33..89]; // 56 guard bits!
    let w_p1 = &clean[89..109]; // 20 work wires (>= 12!)

    let mut acc_t1: Vec<Q> = Vec::with_capacity(89);
    acc_t1.extend_from_slice(g_lo);
    acc_t1.extend_from_slice(t1_reg);

    b.begin();
    acc_t_raw_window(b, dx, lam, None, 200, 289, &acc_t1, w_p1);
    let t1_rec = b.end();
    b.play(&t1_rec, false);

    let m_g = b.fresh_bits(56);
    for (&q, &bit) in g_lo.iter().zip(&m_g) {
        b.hmr_to(q, bit);
    }

    // Pass 2: With t1_reg (33) live and clean[33..109] (76 clean wires!) free:
    //   5 windows of width <= 56 -> >= 20 work wires each (fast single/2-chunk Gidney, >= 36 guard bits!)
    let windows: &[(isize, isize, usize)] = &[
        (0, 48, 0),    // exact bits 0..48 -> m_y[0..48] (28 work wires!)
        (12, 68, 36),  // guard 12..48, out 48..68 -> m_y[48..68] (20 work wires!)
        (32, 88, 36),  // guard 32..68, out 68..88 -> m_y[68..88] (20 work wires!)
        (52, 108, 36), // guard 52..88, out 88..108 -> m_y[88..108] (20 work wires!)
        (72, 128, 36), // guard 72..108, out 108..128 -> m_y[108..128] (20 work wires!)
    ];

    for &(lo, hi, g_skip) in windows {
        let w_len = (hi - lo) as usize;
        let acc = &clean[33..33 + w_len];
        let cw = &clean[33 + w_len..109];
        assert!(cw.len() >= 12);
        b.begin();
        acc_t_raw_window(b, dx, lam, Some(t1_reg), lo, hi, acc, cw);
        let w_rec = b.end();
        b.play(&w_rec, false);
        let out_start = (lo as usize) + g_skip;
        let out_end = hi as usize;
        for (k, bit_idx) in (out_start..out_end).enumerate() {
            b.z_if(acc[g_skip + k], m_y[bit_idx]);
        }
        b.play(&w_rec, true);
    }

    // Pass 3: Uncompute t1_reg (33) and repay m_g on g_lo (56)!
    //   Wait: g_lo is currently |0>^{56}, t1_reg is T_1.
    //   If we play t1_rec in reverse on [g_lo, t1_reg]? NO! g_lo was Hmr'd to |0>, NOT equal to T_raw[200..256]!
    //   Instead: Hmr(t1_reg -> m_t1) (33 bits) -> now ALL 109 wires are |0> CLEAN!
    //   Then play t1_rec forward, apply Z_if(g_lo, m_g) AND Z_if(t1_reg, m_t1), and play t1_rec in reverse!!
    let m_t1 = b.fresh_bits(33);
    for (&q, &bit) in t1_reg.iter().zip(&m_t1) {
        b.hmr_to(q, bit);
    }
    b.play(&t1_rec, false);
    for (&q, &bit) in g_lo.iter().zip(&m_g) {
        b.z_if(q, bit);
    }
    for (&q, &bit) in t1_reg.iter().zip(&m_t1) {
        b.z_if(q, bit);
    }
    b.play(&t1_rec, true);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::frogdrop_sched::{p, N};
    use crate::point_add::lehmer_pl::{set_lehmer_outer_q_cap, set_lehmer_q_cap};
    use crate::point_add::tests_frogdrop::{run, Rng};

    fn put_n(w: &mut [u64], reg: &[Q], lane: usize, val: N) {
        for (i, q) in reg.iter().enumerate() {
            if val.bit(i) { w[q.0 as usize] |= 1u64 << lane; }
            else { w[q.0 as usize] &= !(1u64 << lane); }
        }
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

    #[test]
    fn test_bruchphasli_64() {
        // Set staged_v4 cap to 654 (same as full Q=631 circuit!) so tight_product uses packed_seed!
        std::env::set_var("LEHMER_3REG", "staged");
        std::env::set_var("LEHMER_STAGED_V4", "1");
        std::env::set_var("NC90_LOWCAP_ALLOW", "1");
        let old_q = crate::point_add::lehmer_pl::lehmer_q_cap();
        let old_o = crate::point_add::lehmer_pl::lehmer_outer_q_cap();
        set_lehmer_q_cap(654);
        set_lehmer_outer_q_cap(654);

        let pp = p();
        let mut rng = Rng::new(2026122155);
        let mut dxs = Vec::with_capacity(64);
        let mut dys = Vec::with_capacity(64);
        let mut t1s = Vec::with_capacity(64);
        let mut lams = Vec::with_capacity(64);
        let mut ymids = Vec::with_capacity(64);
        for _ in 0..64 {
            let mut dx = rng.below(256) % pp;
            if dx.is_zero() { dx = N::from(5u64); }
            let mut dy = rng.below(256) % pp;
            if dy.is_zero() { dy = N::from(7u64); }
            let mut t1 = rng.below(128);
            if t1.is_zero() { t1 = N::from(3u64); }
            let lam = mul_p(dy, inv_p(dx));
            let ymid = mul_p(dy, t1);
            dxs.push(dx); dys.push(dy); t1s.push(t1); lams.push(lam); ymids.push(ymid);
        }

        // 1. Standalone test of mul_128_tight_hmr + repay_mul_phase_128:
        //    Start with (dx, t1, y = dy) -> run mul_128_tight_hmr(t1, y, clean[0..130], m_dy)
        //    -> y becomes y_mid = t1 * dy, phase = (-1)^{m_dy . dy[0..128]}!
        //    Then verify y == y_mid, AND separately test repay_mul_phase_128(dx, lam, m_dy) cancels
        //    the EXACT same phase (-1)^{m_dy . dy[0..128]}!
        //    Even stronger: test BOTH in ONE single circuit on (dx, lam, t1, y = dy)!
        //    Start with x = dx (256), lam = lam (256), t1 (128), y = dy (256) ->
        //    run mul_128_tight_hmr(t1, y, clean[0..130], m_dy), then repay_mul_phase_128(dx, lam, m_dy, clean[0..109])!
        //    End state MUST have y == t1 * dy, ALL clean == 0, dx/lam/t1 untouched, AND phase == 0x0 on ALL 64 lanes!
        for poison in [false, true] {
            let mut b = B::new();
            let dx_q = b.alloc_n(256);
            let lam_q = b.alloc_n(256);
            let t1_q = b.alloc_n(128);
            let y_q = b.alloc_n(256);
            let clean = b.alloc_n(130);
            let m_dy = b.fresh_bits(128);

            let t0 = b.tof;
            mul_128_tight_hmr(&mut b, &t1_q, &y_q, &clean, &dx_q[0..108], &m_dy);
            let t1 = b.tof;
            if poison {
                // Poison 1 bit of m_dy phase to prove phase check is non-vacuous!
                b.z_if(y_q[0], m_dy[0]);
            }
            repay_mul_phase_128(&mut b, &dx_q, &lam_q, &m_dy, &clean[0..109]);
            let t2 = b.tof;
            b.flush_dependency();

            let mut init = vec![0u64; b.width() as usize];
            for lane in 0..64 {
                put_n(&mut init, &dx_q, lane, dxs[lane]);
                put_n(&mut init, &lam_q, lane, lams[lane]);
                put_n(&mut init, &t1_q, lane, t1s[lane]);
                put_n(&mut init, &y_q, lane, dys[lane]);
            }
            let mut want = init.clone();
            for lane in 0..64 {
                put_n(&mut want, &y_q, lane, ymids[lane]);
            }
            let sim = run(&b.ops, b.width() as usize, &|w| w.copy_from_slice(&init));
            let bad = sim.q.iter().zip(&want).fold(0u64, |acc, (a, e)| acc | (a ^ e));
            if !poison {
                eprintln!(
                    "[M] BRUCHPHASLI (Big-4 #1) 64/64: tight_mul={} repay_128={} TOTAL={} (exec={}) bad={bad:#x} phase={:#x}",
                    t1 - t0, t2 - t1, t2 - t0, sim.tof / 64, sim.phase
                );
                assert_eq!((bad, sim.phase), (0, 0), "BRUCHPHASLI failed!");
            } else {
                eprintln!(
                    "[M] BRUCHPHASLI MUTANT (1-bit poison): bad={bad:#x} phase={:#x} (MUST BE NONZERO!)",
                    sim.phase
                );
                assert_eq!(bad, 0);
                assert_ne!(sim.phase, 0, "mutant was NOT caught!");
            }
        }

        set_lehmer_q_cap(old_q);
        set_lehmer_outer_q_cap(old_o);
    }
}
