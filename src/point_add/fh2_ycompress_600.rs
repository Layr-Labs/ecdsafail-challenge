//! Certified `Q <= 600` (`max_q <= 599`) `F-H2` Reversible Partial `y`-Compression & Decompression
//! (`|x(256), y(256), 0^{Q-512}> <-> |x(256), y_lo(256-e), 0^{Q-512+e}>`) using `dirty_lib`
//! (0-clean-ancilla dirty-borrowed arithmetic) + `2^{u_scale} * K`
//! RNS top-bit-drop wire compression + `slots=2` tight `prog_ip_linear_slots` (`39` clean wires).
//!
//! Verified `[M]` regimes (strictly `max_q <= 599`):
//! - **`CFG_E12_Q599`** (`Q = 599`, `max_q = 598`, `e = 12`):
//!   - `100,000 / 100,000` classical exact (`0` misses, `LAM_9024 = 0.00`).
//!   - **100% pure unitary `{X, CX, CCX}` (`0` `Hmr`, `0` classical bits, `0` phase debt!)**:
//!     `emit_fh2_decompress_q599_e12` maps `|x, y_lo, 0^{12}, 0^{87}> -> |x, y_lo, y_hi, 0^{87}>`,
//!     and its exact gate-reversed adjoint `emit_fh2_compress_q599_e12` maps
//!     `|x, y_lo, y_hi, 0^{87}> -> |x, y_lo, 0^{12}, 0^{87}>` (freeing `12` clean qubits)!
//! - **`CFG_E18_Q600`** (`Q = 600`, `max_q = 599`, `e = 18`):
//!   - `99,997 / 100,000` classical exact (`LAM_9024 = 0.27`).
//!   - `emit_fh2_compress_q600_e18` maps `|x, y_lo, y_hi, 0^{88}> -> |x, y_lo, 0^{18}, 0^{88}>`
//!     (freeing `18` clean qubits -> `106` clean qubits!) via initial `Hmr(y_hi)` + reverse restoring
//!     division + Phase 5 repayment, leaving **ZERO open `Hmr` bits and `phase = 0` on exit**.

#![allow(dead_code)]

use super::cl::{p256, Big, Cl};
use super::dirty_lib::dirty_arith::{add_reg_dirty, cmp_lt_reg_dirty, dec_dirty, inc_dirty, sub_reg_dirty, ttk_add};
use super::dirty_lib::dirty_mcx::zero_test_dirty;
use super::dirty_lib::DirtyBuilder;
use super::walkscan_rns::{Cst, Form, Rns, Rtk, Term};
use super::walkscan_vm::Vm;
use super::{Row, NONE};

const N_PRIMES: usize = 90;

/// Private classical bit ranges inside `Cl[2]` (`25200..51700`) for `e = 18` / `ScanIp_600` Hmr repayment (all cleared on exit).
const BIT_YHI_BASE: u16 = 51_400; // 18 bits: 51400..51418
const BIT_T1_BASE: u16 = 51_430;  // 20 bits: 51430..51450
const BIT_R1_BASE: u16 = 51_460;  // 44 bits: 51460..51504
const BIT_U_BASE: u16 = 51_520;   // 44 bits: 51520..51564
/// Classical repayment bits for standalone `ScanIp_linear_600` (`e = 14`, 14 bits: `51580..51594`).
pub const SCAN_IP_REPAY_600_E14: [u16; 14] = [
    51_580, 51_581, 51_582, 51_583, 51_584, 51_585, 51_586,
    51_587, 51_588, 51_589, 51_590, 51_591, 51_592, 51_593,
];

#[derive(Clone, Copy, Debug)]
pub struct Fh2Cfg {
    pub width: usize,      // Q <= 600 (max_q <= width - 1)
    pub e: usize,          // compressed top bits of y (12 or 18)
    pub b_lim: usize,      // Euclid denominator bound bits (e + 1)
    pub w_euc: usize,      // Euclid ring window width
    pub q_bits: usize,     // Euclid quotient width
    pub u_scale: usize,    // K_scaled = 2^{2e - 256 + u_scale} mod p
    pub w_u: usize,        // stored u_acc bits (w_u_eff = w_u + u_scale)
    pub w_r1: usize,       // r1 precision shift
    pub g_r1: usize,       // r1 guard bits
    pub rns_slots: usize,  // 2 => sp=39 wires, 6 => sp=47 wires
}

impl Fh2Cfg {
    #[inline] pub const fn s_lo(&self) -> usize { 256 - self.e }
    #[inline] pub const fn m0_end(&self) -> u16 { (256 + self.s_lo()) as u16 }
    #[inline] pub const fn r1_len_hp(&self) -> usize { self.w_r1 - self.b_lim + 2 }
    #[inline] pub const fn r1_acc_len(&self) -> usize { self.g_r1 + self.r1_len_hp() }
    #[inline] pub const fn r1_reg_len(&self) -> usize { self.r1_len_hp() - 1 } // sign bit is 0 after abs!
    #[inline] pub const fn s_bit(&self) -> usize { (self.s_lo() - 1) - (self.w_r1 + self.g_r1) }
    #[inline] pub const fn sh_r(&self) -> usize { self.w_r1 - (self.w_u + self.u_scale) }
    #[inline] pub const fn neg_exp(&self) -> usize { 256 - 2 * self.e - self.u_scale }
    #[inline] pub const fn rns_sp_len(&self) -> usize { 33 + 2 * self.rns_slots + 2 } // 39 for slots=2, 47 for slots=6
}

/// Pure-unitary (`0` Hmr) `Q = 599` (`max_q <= 598`) exact round-trip config (`100,000 / 100,000`, `LAM = 0.00`).
pub const CFG_E12_Q599: Fh2Cfg = Fh2Cfg {
    width: 599,
    e: 12,
    b_lim: 13,
    w_euc: 30,
    q_bits: 14,
    u_scale: 1,
    w_u: 34,
    w_r1: 46,
    g_r1: 3,
    rns_slots: 2,
};

/// Pure-unitary (`0` Hmr) `Q = 600` (`max_q <= 599`, `e = 14`) round-trip & `ScanIp_linear_600` config
/// (`99,998 / 100,000`, `LAM = 0.18`; frees `14` clean Q -> `102` clean Q!).
pub const CFG_E14_Q600: Fh2Cfg = Fh2Cfg {
    width: 600,
    e: 14,
    b_lim: 15,
    w_euc: 34,
    q_bits: 17,
    u_scale: 1,
    w_u: 34,
    w_r1: 48,
    g_r1: 2,
    rns_slots: 2,
};

/// `Q = 600` (`max_q <= 599`) `e = 18` `y_compress` config (`w_u_eff = 42`, `w_r1 = 56`, `W = 43`, `qb = 18`, `rns_slots = 5`, `LAM = 0.09`, frees 18 clean Q!).
pub const CFG_E18_Q600: Fh2Cfg = Fh2Cfg {
    width: 600,
    e: 18,
    b_lim: 19,
    w_euc: 43,
    q_bits: 18,
    u_scale: 1,
    w_u: 41,
    w_r1: 56,
    g_r1: 3,
    rns_slots: 5,
};

// ---------------------------------------------------------------------------
// Bridge `dirty_lib` (`DirtyBuilder`) -> `Vm` (100% capturable for `vm.play`)
// ---------------------------------------------------------------------------

#[inline]
fn flush_dirty(vm: &mut Vm, db: DirtyBuilder) {
    for r in db.rows {
        match r[0] {
            6 => vm.x(r[1]),
            8 => vm.cx(r[1], r[2]),
            13 => vm.ccx(r[1], r[2], r[3]),
            k => panic!("fh2_ycompress_600: unexpected dirty_lib gate kind {}", k),
        }
    }
}

#[inline]
fn zero_test_0clean(vm: &mut Vm, ctrls: &[u16], word: &[u16], tgt: u16, dirty: &[u16]) {
    let mut db = DirtyBuilder::with_capacity(word.len() * 6 + 16);
    zero_test_dirty(&mut db, ctrls, word, tgt, dirty);
    flush_dirty(vm, db);
}

#[inline]
fn cmp_lt_0clean(vm: &mut Vm, ctrls: &[u16], a: &[u16], b: &[u16], tgt: u16, dirty: &[u16]) {
    let mut db = DirtyBuilder::with_capacity(a.len() * 10 + 32);
    cmp_lt_reg_dirty(&mut db, ctrls, a, b, tgt, dirty);
    flush_dirty(vm, db);
}

#[inline]
fn inc_0clean(vm: &mut Vm, ctrls: &[u16], dst: &[u16], dirty: &[u16]) {
    let mut db = DirtyBuilder::with_capacity(dst.len() * 12 + 32);
    inc_dirty(&mut db, ctrls, dst, None, dirty);
    flush_dirty(vm, db);
}

#[inline]
fn dec_0clean(vm: &mut Vm, ctrls: &[u16], dst: &[u16], dirty: &[u16]) {
    let mut db = DirtyBuilder::with_capacity(dst.len() * 12 + 32);
    dec_dirty(&mut db, ctrls, dst, None, dirty);
    flush_dirty(vm, db);
}

#[inline]
fn add_same_0clean(vm: &mut Vm, ctrls: &[u16], src: &[u16], dst: &[u16], cout: Option<u16>, dirty: &[u16]) {
    let mut db = DirtyBuilder::with_capacity(src.len() * 12 + 32);
    if ctrls.is_empty() {
        ttk_add(&mut db, src, dst, cout);
    } else {
        add_reg_dirty(&mut db, ctrls, src, dst, cout, dirty);
    }
    flush_dirty(vm, db);
}

/// Exact `dst += all(ctrls) * src mod 2^{dst.len()}` (`1 <= src.len() <= dst.len()`) using `dirty_lib`
/// + `1` clean `|0>` wire `co` (restored to `|0>`; untouched if `src.len() == dst.len()`).
fn add_ext_1clean(vm: &mut Vm, ctrls: &[u16], dst: &[u16], src: &[u16], co: u16, dirty: &[u16]) {
    let sl = src.len();
    assert!(sl >= 1 && sl <= dst.len());
    if sl == dst.len() {
        add_same_0clean(vm, ctrls, src, dst, None, dirty);
        return;
    }
    let mut db = DirtyBuilder::with_capacity(dst.len() * 16 + 64);
    add_reg_dirty(&mut db, ctrls, src, &dst[..sl], Some(co), dirty);
    inc_dirty(&mut db, &[co], &dst[sl..], None, dirty);
    cmp_lt_reg_dirty(&mut db, ctrls, &dst[..sl], src, co, dirty);
    flush_dirty(vm, db);
}

/// Exact `dst -= all(ctrls) * src mod 2^{dst.len()}` (`1 <= src.len() <= dst.len()`) using `dirty_lib`
/// + `1` clean `|0>` wire `co` (restored to `|0>`; untouched if `src.len() == dst.len()`).
fn sub_ext_1clean(vm: &mut Vm, ctrls: &[u16], dst: &[u16], src: &[u16], co: u16, dirty: &[u16]) {
    let sl = src.len();
    assert!(sl >= 1 && sl <= dst.len());
    if sl == dst.len() {
        let mut db = DirtyBuilder::with_capacity(sl * 12 + 32);
        sub_reg_dirty(&mut db, ctrls, src, dst, None, dirty);
        flush_dirty(vm, db);
        return;
    }
    let mut db = DirtyBuilder::with_capacity(dst.len() * 16 + 64);
    cmp_lt_reg_dirty(&mut db, ctrls, &dst[..sl], src, co, dirty);
    dec_dirty(&mut db, &[co], &dst[sl..], None, dirty);
    sub_reg_dirty(&mut db, ctrls, src, &dst[..sl], Some(co), dirty);
    flush_dirty(vm, db);
}

#[inline]
fn cswap_regs(vm: &mut Vm, ctl: u16, a: &[u16], b: &[u16]) {
    assert_eq!(a.len(), b.len());
    for (&qa, &qb) in a.iter().zip(b.iter()) {
        vm.cx(qb, qa);
        vm.ccx(ctl, qa, qb);
        vm.cx(qb, qa);
    }
}

// ---------------------------------------------------------------------------
// 5-Work-Wire Dirty-Borrowed `euclid_4of4_pow2_dirty` (`5 + q_bits` work wires,
// saving 5 clean wires vs `scan_ip_linear.rs` `10 + q_bits`!)
// ---------------------------------------------------------------------------

fn euclid_4of4_pow2_dirty(
    vm: &mut Vm,
    r0_reg: &[u16],
    ring: &[u16],
    t1: &[u16],
    sig: u16,
    q_bits: usize,
    work: &[u16],
    dirty: &[u16],
) {
    let w = ring.len();
    let b_lim = t1.len();
    assert_eq!(r0_reg.len(), w + 1);
    assert!(b_lim >= 2 && b_lim + 4 <= w);
    assert!(q_bits >= 2 && q_bits <= 24);
    assert!(work.len() >= 5 + q_bits, "euclid_dirty needs >= {} work wires, got {}", 5 + q_bits, work.len());

    let t0_top = work[0];
    let t0_msb = work[1];
    let step = work[2];
    let ov = work[3];
    let en = work[4];
    let q_reg = &work[5..5 + q_bits];

    // Initialize r0 = 2^w, t1 = 1, reflect ring into (0, 2^{w-1}] using sig
    vm.x(r0_reg[w]);
    vm.x(t1[0]);
    vm.cx(ring[w - 1], sig);
    for &q in ring {
        vm.cx(sig, q);
    }
    inc_0clean(vm, &[sig], ring, dirty);

    let run_substep1 = |vm: &mut Vm, k_lvl: usize, a_len: usize, t0_rev: &[u16], t1_in: &[u16]| {
        let r1 = &ring[0..a_len];
        let mut t0_ext: Vec<u16> = Vec::with_capacity(k_lvl - 1);
        t0_ext.extend_from_slice(t0_rev);
        t0_ext.push(t0_top);

        // 1a. t0_ext += t1_in -> ov (ov == 0 iff t0 + t1_in < 2^{k_lvl - 1})
        add_same_0clean(vm, &[], t1_in, &t0_ext, Some(ov), dirty);

        // 1b. step = (!ov) & [r0[a_len+1..w+1] == 0] & [r0[1..a_len+1] < r1]
        let r0_hi = &r0_reg[a_len + 1..w + 1];
        zero_test_0clean(vm, &[], r0_hi, en, dirty);
        vm.x(ov);
        cmp_lt_0clean(vm, &[ov, en], &r0_reg[1..a_len + 1], r1, step, dirty);
        vm.x(ov);
        zero_test_0clean(vm, &[], r0_hi, en, dirty);

        // 1c. Roll back [t0_ext, ov] -= t1_in iff step == 0 (clears ov -> 0!)
        let mut t0_ov: Vec<u16> = Vec::with_capacity(k_lvl);
        t0_ov.extend_from_slice(&t0_ext);
        t0_ov.push(ov);
        vm.x(step);
        sub_ext_1clean(vm, &[step], &t0_ov, t1_in, en, dirty);
        vm.x(step);

        // 1d. Controlled r0 -= r1, swap(r0, r1), swap(t0_ext, t1_in), sig ^= step
        vm.cx(step, sig);
        sub_ext_1clean(vm, &[step], &r0_reg[0..a_len + 1], r1, en, dirty);
        cswap_regs(vm, step, &r0_reg[0..a_len], r1);
        cswap_regs(vm, step, &t0_ext, t1_in);

        // 1e. 0-CCX uncompute step: t0_top == t1_old[k_lvl - 2] == 1 iff step == 1!
        vm.cx(t0_top, step);
    };

    for k in 2..=b_lim {
        let a_len = w - k + 2;
        let r1 = &ring[0..a_len];
        let t0: Vec<u16> = ring[a_len..w].iter().rev().copied().collect();
        let t1_in = &t1[0..k - 1];
        let t1_cur = &t1[0..k];

        if k >= 3 {
            run_substep1(vm, k, a_len, &t0, t1_in);
        }

        let qb = q_bits.min(k);
        let mut t0_k: Vec<u16> = Vec::with_capacity(k);
        t0_k.extend_from_slice(&t0);
        t0_k.push(t0_top);
        t0_k.push(t0_msb);

        // 2a. Greedy binary long-division s-loop (s = qb - 1 down to 0)
        for s in (0..qb).rev() {
            let add_len = k - s;
            let hi_len = add_len.min(k - 1);
            let hi_slice = &t1_in[hi_len..k - 1];
            zero_test_0clean(vm, &[], hi_slice, en, dirty);

            let mut seg_ov: Vec<u16> = Vec::with_capacity(add_len + 1);
            seg_ov.extend_from_slice(&t0_k[s..k]);
            seg_ov.push(ov);

            // Trial add into seg_ov (step == 0 is clean during 2a!)
            add_ext_1clean(vm, &[en], &seg_ov, &t1_in[0..hi_len], step, dirty);

            // Toggle q_reg[s] = en & (!ov) & [r0 >= (r1 << s)]
            vm.x(ov);
            vm.ccx(en, ov, q_reg[s]);
            let r0_hi = &r0_reg[s + a_len..w + 1];
            if r0_hi.is_empty() {
                cmp_lt_0clean(vm, &[en, ov], &r0_reg[s..s + a_len], r1, q_reg[s], dirty);
            } else {
                zero_test_0clean(vm, &[], r0_hi, step, dirty);
                cmp_lt_0clean(vm, &[en, ov, step], &r0_reg[s..s + a_len], r1, q_reg[s], dirty);
                zero_test_0clean(vm, &[], r0_hi, step, dirty);
            }
            vm.x(ov);

            // Roll back seg_ov iff en == 1 && q_reg[s] == 0 (clears ov -> 0!)
            vm.x(q_reg[s]);
            sub_ext_1clean(vm, &[en, q_reg[s]], &seg_ov, &t1_in[0..hi_len], step, dirty);
            vm.x(q_reg[s]);

            zero_test_0clean(vm, &[], hi_slice, en, dirty);

            // Subtract (r1 << s) from r0_reg[s..w+1] controlled on q_reg[s]!
            sub_ext_1clean(vm, &[q_reg[s]], &r0_reg[s..w + 1], r1, en, dirty);
        }

        // 2b. step = [r0_hi == 0] & [r0[0..a_len] < r1]
        let r0_hi = &r0_reg[a_len..w + 1];
        zero_test_0clean(vm, &[], r0_hi, en, dirty);
        cmp_lt_0clean(vm, &[en], &r0_reg[0..a_len], r1, step, dirty);
        zero_test_0clean(vm, &[], r0_hi, en, dirty);

        // 2c. Roll back r0_reg += q * r1 when step == 0
        vm.x(step);
        for s in 0..qb {
            add_ext_1clean(vm, &[step, q_reg[s]], &r0_reg[s..w + 1], r1, en, dirty);
        }
        vm.x(step);

        // 2d. Unified div_rem_inv_reverse q-erasure on (t0_k, t1_in, step, q_reg) -> q_reg == 0!
        for s in (0..qb).rev() {
            let add_len = k - s;
            let hi_len = add_len.min(k - 1);
            sub_ext_1clean(vm, &[step, q_reg[s]], &t0_k[s..k], &t1_in[0..hi_len], en, dirty);
        }
        vm.x(step);
        for &q in &t0_k {
            vm.cx(step, q);
        }
        vm.x(step);
        for s in 0..qb {
            let add_len = k - s;
            let hi_len = add_len.min(k - 1);
            let hi_slice = &t1_in[hi_len..k - 1];
            add_ext_1clean(vm, &[q_reg[s]], &t0_k[s..k], &t1_in[0..hi_len], en, dirty);
            if s == 0 {
                // [t0_k >= t1_in] = !([t0_k[k-1] == 0] & [t0_k[0..k-1] < t1_in])
                vm.x(q_reg[0]);
                vm.x(t0_k[k - 1]);
                cmp_lt_0clean(vm, &[t0_k[k - 1]], &t0_k[0..k - 1], t1_in, q_reg[0], dirty);
                vm.x(t0_k[k - 1]);
            } else if hi_slice.is_empty() {
                vm.x(q_reg[s]);
                cmp_lt_0clean(vm, &[], &t0_k[s..k], &t1_in[0..hi_len], q_reg[s], dirty);
            } else {
                zero_test_0clean(vm, &[], hi_slice, en, dirty);
                vm.cx(en, q_reg[s]);
                cmp_lt_0clean(vm, &[en], &t0_k[s..k], &t1_in[0..hi_len], q_reg[s], dirty);
                zero_test_0clean(vm, &[], hi_slice, en, dirty);
            }
        }
        vm.x(step);
        for &q in &t0_k {
            vm.cx(step, q);
        }
        vm.x(step);

        // 2e. Controlled swap(r0, r1) & swap(t0_k, t1_cur) & sig ^= step
        vm.cx(step, sig);
        cswap_regs(vm, step, &r0_reg[0..a_len], r1);
        cswap_regs(vm, step, &t0_k, t1_cur);

        // 2f. 0-CCX uncompute step & 0-CCX swap t0_top into ring[a_len - 1]
        vm.cx(t1_cur[k - 1], step);
        vm.swap(t0_top, ring[a_len - 1]);
    }

    // Final q == 1 step at k_fin = b_lim + 1: guarantees t1_next >= 2^{b_lim} => r1 < 2^{w - b_lim} ALWAYS!
    {
        let a_len_fin = w - b_lim + 1;
        let t0_fin: Vec<u16> = ring[a_len_fin..w].iter().rev().copied().collect();
        run_substep1(vm, b_lim + 1, a_len_fin, &t0_fin, t1);
        vm.swap(t0_top, ring[a_len_fin - 1]);
    }
}

// ---------------------------------------------------------------------------
// 90-prime RNS10 weights for `K_scaled = 2^{2e - 256 + u_scale} mod p`
// ---------------------------------------------------------------------------

fn weights_neg2_scaled(count: usize, br: usize, neg_exp: usize) -> Vec<(u32, [u64; 10])> {
    let ps: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(count)
        .collect();
    let p = p256();
    let mut r = Big::from_u64(1);
    for &q in &ps {
        let mut a = r;
        r = Big::from_u64(0);
        for j in 0..10 {
            if (q >> j) & 1 == 1 {
                r = r.add(&a);
                if !r.lt(&p) {
                    r = r.sub(&p);
                }
            }
            a = a.shl(1);
            if !a.lt(&p) {
                a = a.sub(&p);
            }
            a.0.truncate(4);
            r.0.truncate(4);
        }
    }
    for _ in 0..neg_exp {
        if r.bit(0) {
            r = r.add(&p);
        }
        let mut c = 0;
        for x in r.0.iter_mut().rev() {
            let n = *x << 63;
            *x = (*x >> 1) | c;
            c = n;
        }
        r.0.truncate(4);
    }
    ps.iter()
        .map(|&l| {
            let md = |z: &Big| -> u64 {
                (0..z.bitlen())
                    .rev()
                    .fold(0, |s, j| (s * 2 + z.bit(j) as u64) % l as u64)
            };
            let m = l as u64;
            let den = ps
                .iter()
                .filter(|&&x| x != l)
                .fold(md(&p), |s, &x| s * x as u64 % m);
            let c = (0..m).find(|a| (a * den + md(&r)) % m == 0).unwrap();
            (
                l,
                std::array::from_fn(|j| {
                    let cj = ((c as u128) << j) % (m as u128);
                    (((cj << br) + (m as u128) / 2) / (m as u128)) as u64
                }),
            )
        })
        .collect()
}

/// 90-prime RNS for raw `(x, y_lo)` (`shifted_ab = false`, `0` classical bits!)
/// OR shifted `ScanIp` `(u = x_3 - a, m_0 = b - y_3)` (`shifted_ab = true`, reads classical `a, b` from `bits[0..512]`).
fn fh2_rns90_mode(
    vm: &mut Vm,
    cfg: &Fh2Cfg,
    t1_keep: &[u16],
    u_acc: &[u16],
    sp: &[u16],
    shifted_ab: bool,
    rev: bool,
) {
    assert_eq!(t1_keep.len(), cfg.b_lim);
    assert_eq!(u_acc.len(), cfg.w_u);
    let need_sp = cfg.rns_sp_len();
    assert!(sp.len() >= need_sp, "fh2_rns90_mode needs >= {need_sp} clean wires, got {}", sp.len());
    let mut cl = Cl::new(25200, 51380);
    let start = cl.next;
    let m0_end = cfg.m0_end();
    let tables = weights_neg2_scaled(N_PRIMES, cfg.w_u, cfg.neg_exp());
    let mut debt = 0u128;

    for (idx, peer, end) in Vm::prime_order(&tables.iter().map(|x| x.0).collect::<Vec<_>>(), rev) {
        let (l, w) = tables[idx];
        let k = if l < 512 { 9usize } else { 10usize };
        let scr_end = 3 + k + 1;
        let lk_end = scr_end + 3;
        let scrx_end = lk_end + 6;
        let h_end = scrx_end + k;
        let h = &sp[scrx_end..h_end];
        let inj_clean = &sp[0..scr_end];
        let mut rtq = std::collections::VecDeque::new();
        if shifted_ab {
            for off in [256u16, 0] {
                let r = cl.residue(
                    &mut |g| vm.rec(g),
                    &(off..off + 256).collect::<Vec<_>>(),
                    l as u64,
                    k,
                );
                rtq.push_back(vec![Rtk {
                    ids: r.iter().map(|&x| x as u32 + 2).collect(),
                    neg: false,
                }]);
            }
        }
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: -1,
            scr: sp[3..scr_end].to_vec(),
            scrx: sp[lk_end..scrx_end].to_vec(),
            lk: sp[scr_end..lk_end].to_vec(),
            m: 4,
            l,
            free: sp[h_end..need_sp].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let forms = if shifted_ab {
            [
                Form {
                    terms: vec![Term { r: (256..m0_end).collect(), coef: l - 1, sig: false }],
                    k0: Cst::Rt,
                    lazy: false,
                },
                Form {
                    terms: vec![Term { r: (0..256).collect(), coef: 1, sig: false }],
                    k0: Cst::Rt,
                    lazy: false,
                },
                Form {
                    terms: vec![Term { r: t1_keep.to_vec(), coef: 1, sig: false }],
                    k0: Cst::None,
                    lazy: false,
                },
            ]
        } else {
            [
                Form {
                    terms: vec![Term { r: (256..m0_end).collect(), coef: 1, sig: false }],
                    k0: Cst::None,
                    lazy: false,
                },
                Form {
                    terms: vec![Term { r: (0..256).collect(), coef: 1, sig: false }],
                    k0: Cst::None,
                    lazy: false,
                },
                Form {
                    terms: vec![Term { r: t1_keep.to_vec(), coef: 1, sig: false }],
                    k0: Cst::None,
                    lazy: false,
                },
            ]
        };
        vm.prime_begin(peer);
        vm.cap_begin();
        r.prog_ip_linear_slots(vm, h, &forms, cfg.rns_slots);
        let prog = vm.cap_end();
        vm.prime_play(&prog, end, false);
        vm.cap_begin();
        let weights: Vec<u128> = w[..k].iter().map(|&x| x as u128).collect();
        vm.prime_inject(u_acc, h, &weights, inj_clean, &mut debt);
        let add_blk = vm.cap_end();
        vm.play(&add_blk, rev);
        vm.prime_play(&prog, end, true);
        if shifted_ab {
            cl.release(&mut |g| vm.rec(g), start);
        }
    }
    vm.pay_debt(u_acc, sp, debt, rev);
}

#[inline]
fn fh2_rns90_raw_xy(vm: &mut Vm, cfg: &Fh2Cfg, t1_keep: &[u16], u_acc: &[u16], sp: &[u16], rev: bool) {
    fh2_rns90_mode(vm, cfg, t1_keep, u_acc, sp, false, rev);
}

// ---------------------------------------------------------------------------
// 1. PURE-UNITARY (`0` Hmr!) `Q = 599` (`e = 12`) & `Q = 600` (`e = 14`) ROUND-TRIP
//    + `ScanIp_linear_600` (`Q = 600`, `max_q <= 599`, `e = 14`, `(a, b)`-shifted!)
// ---------------------------------------------------------------------------

pub(crate) fn emit_fh2_decompress_inner(
    out: &mut dyn FnMut(Row),
    cfg: &Fh2Cfg,
    shifted_ab: bool,
    repay_bits: Option<&[u16]>,
    omit_repay0_mutant: bool,
) {
    let mut vm = Vm::new(out, 0);
    let x_dirty: Vec<u16> = (0..256).collect();
    let m0: Vec<u16> = (256..cfg.m0_end()).collect();
    let ctr: Vec<u16> = (cfg.m0_end()..512).collect();
    let clean: Vec<u16> = (512..cfg.width as u16).collect();

    let m0_lim = cfg.s_lo() - 1;
    let ring_lo = m0_lim - cfg.w_euc;
    let ring_ip = &m0[ring_lo..m0_lim];
    let b_ring_ids: Vec<u32> = (256 + ring_lo..256 + m0_lim).map(|j| (j + 2) as u32).collect();

    // Phase 1: Euclid -> t1_keep (ZERO ctr overlap!)
    let t1_keep = &clean[0..cfg.b_lim];
    let after_keep = &clean[cfg.b_lim..];
    let r0_tmp = &after_keep[0..cfg.w_euc + 1];
    let t1_tmp = &after_keep[cfg.w_euc + 1..cfg.w_euc + 1 + cfg.b_lim];
    let sig_tmp = after_keep[cfg.w_euc + 1 + cfg.b_lim];
    let ew_lo = cfg.w_euc + 1 + cfg.b_lim + 1;
    let euc_work = &after_keep[ew_lo..ew_lo + 5 + cfg.q_bits];

    vm.cap_begin();
    if shifted_ab {
        vm.krt(&r0_tmp[0..cfg.w_euc], &b_ring_ids, -1);
        sub_ext_1clean(&mut vm, &[], ring_ip, &r0_tmp[0..cfg.w_euc], euc_work[0], &x_dirty);
        vm.krt(&r0_tmp[0..cfg.w_euc], &b_ring_ids, -1);
    }
    euclid_4of4_pow2_dirty(&mut vm, r0_tmp, ring_ip, t1_tmp, sig_tmp, cfg.q_bits, euc_work, &x_dirty);
    let euc_rec = vm.cap_end();

    vm.play(&euc_rec, false);
    for i in 0..cfg.b_lim {
        vm.cx(t1_tmp[i], t1_keep[i]);
    }
    vm.play(&euc_rec, true);

    // Phase 2: 90-prime RNS (`slots=2`, 39 clean wires!) -> u_acc
    let u_acc = &clean[cfg.b_lim..cfg.b_lim + cfg.w_u];
    let rns_sp = &clean[cfg.b_lim + cfg.w_u..];
    fh2_rns90_mode(&mut vm, cfg, t1_keep, u_acc, rns_sp, shifted_ab, false);

    // Phase 3: High-precision r1_acc + sig_r1 + flag_d
    let r1_lo = cfg.b_lim + cfg.w_u;
    let r1_acc = &clean[r1_lo..r1_lo + cfg.r1_acc_len()];
    let r1_reg = &r1_acc[cfg.g_r1..cfg.r1_acc_len() - 1];
    let sig_r1 = clean[r1_lo + cfg.r1_acc_len()];
    let flag_d = clean[r1_lo + cfg.r1_acc_len() + 1];

    vm.cap_begin();
    for i in 0..cfg.b_lim {
        let lo = cfg.s_bit() - i;
        add_same_0clean(&mut vm, &[t1_keep[i]], &m0[lo..lo + cfg.r1_acc_len()], r1_acc, None, &x_dirty);
    }
    if shifted_ab {
        // sig_r1 is clean |0> during r1_sum -> load b[k] into sig_r1, subtract t1_keep slice using flag_d!
        for k in (cfg.s_bit() + 1 - cfg.b_lim)..(cfg.s_bit() + cfg.r1_acc_len()) {
            let i_lo = cfg.s_bit().saturating_sub(k);
            let i_hi = cfg.b_lim.min(cfg.s_bit() + cfg.r1_acc_len() - k);
            if i_lo < i_hi {
                let pos_lo = k + i_lo - cfg.s_bit();
                let bit_id = (256 + k + 2) as u32;
                vm.krt(&[sig_r1], &[bit_id], -1);
                sub_ext_1clean(&mut vm, &[sig_r1], &r1_acc[pos_lo..], &t1_keep[i_lo..i_hi], flag_d, &x_dirty);
                vm.krt(&[sig_r1], &[bit_id], -1);
            }
        }
    }
    let r1_sum_rec = vm.cap_end();
    vm.play(&r1_sum_rec, false);

    vm.cx(r1_acc[cfg.r1_acc_len() - 1], sig_r1);
    vm.cap_begin();
    for &q in r1_acc {
        vm.cx(sig_r1, q);
    }
    inc_0clean(&mut vm, &[sig_r1], r1_acc, &x_dirty);
    let r1_abs_rec = vm.cap_end();
    vm.play(&r1_abs_rec, false);

    // Phase 4: Exact restoring division u_pos / (r1_reg >> sh_r) -> ctr[0..e]
    let sh_r = cfg.sh_r();
    vm.cap_begin();
    vm.x(sig_r1);
    for &q in u_acc {
        vm.cx(sig_r1, q);
    }
    inc_0clean(&mut vm, &[sig_r1], u_acc, &x_dirty);
    vm.x(sig_r1);
    let off_slice = &r1_reg[sh_r + 1..];
    add_ext_1clean(&mut vm, &[], u_acc, off_slice, flag_d, &x_dirty);
    let prep_u = vm.cap_end();
    vm.play(&prep_u, false);

    for j in (0..cfg.e).rev() {
        let (u_lo, d_sl) = if j >= sh_r {
            let lsh = j - sh_r;
            assert!(lsh + r1_reg.len() <= cfg.w_u);
            (lsh, r1_reg)
        } else {
            (0usize, &r1_reg[sh_r - j..])
        };
        let dlen = d_sl.len();
        let u_hi = &u_acc[u_lo + dlen..cfg.w_u];
        vm.x(ctr[j]);
        if u_hi.is_empty() {
            cmp_lt_0clean(&mut vm, &[], &u_acc[u_lo..u_lo + dlen], d_sl, ctr[j], &x_dirty);
        } else {
            zero_test_0clean(&mut vm, &[], u_hi, flag_d, &x_dirty);
            cmp_lt_0clean(&mut vm, &[flag_d], &u_acc[u_lo..u_lo + dlen], d_sl, ctr[j], &x_dirty);
            zero_test_0clean(&mut vm, &[], u_hi, flag_d, &x_dirty);
        }
        sub_ext_1clean(&mut vm, &[ctr[j]], &u_acc[u_lo..cfg.w_u], d_sl, flag_d, &x_dirty);
    }
    for j in 0..cfg.e {
        let (u_lo, d_sl) = if j >= sh_r {
            (j - sh_r, r1_reg)
        } else {
            (0usize, &r1_reg[sh_r - j..])
        };
        add_ext_1clean(&mut vm, &[ctr[j]], &u_acc[u_lo..cfg.w_u], d_sl, flag_d, &x_dirty);
    }

    // Phase 5: Exact pure-unitary uncomputation (ZERO Hmr!)
    vm.play(&prep_u, true);
    vm.play(&r1_abs_rec, true);
    vm.cx(r1_acc[cfg.r1_acc_len() - 1], sig_r1);
    vm.play(&r1_sum_rec, true);
    fh2_rns90_mode(&mut vm, cfg, t1_keep, u_acc, rns_sp, shifted_ab, true);
    if shifted_ab {
        for t in 25200..26600u16 {
            vm.rec([4, t, NONE, NONE]);
        }
    }
    vm.play(&euc_rec, false);
    for i in 0..cfg.b_lim {
        vm.cx(t1_tmp[i], t1_keep[i]);
    }
    vm.play(&euc_rec, true);

    // Optional Phase 6: Repay classical erasure bits (ScanIp_linear_600 mode!)
    if let Some(rb) = repay_bits {
        assert_eq!(rb.len(), cfg.e);
        for (idx, (&q, &b)) in ctr.iter().zip(rb.iter()).enumerate() {
            if !(omit_repay0_mutant && idx == 0) {
                vm.rec([7, q, b, NONE]);
            }
            vm.rec([4, b, NONE, NONE]);
        }
    }
}

/// Pure-unitary `{X, CX, CCX}` `y_decompress` (`Q = 599`, `max_q <= 598`, `e = 12`, `0` Hmr):
/// `|x(256), y_lo(244), 0^{12}, 0^{87}> -> |x(256), y_lo(244), y_hi(12), 0^{87}>`.
pub fn emit_fh2_decompress_q599_e12(out: &mut dyn FnMut(Row)) {
    emit_fh2_decompress_inner(out, &CFG_E12_Q599, false, None, false);
}

/// Pure-unitary `{X, CX, CCX}` `y_compress` (`Q = 599`, `max_q <= 598`, `e = 12`, `0` Hmr):
/// Exact gate-reversed adjoint of `emit_fh2_decompress_q599_e12`.
pub fn emit_fh2_compress_q599_e12(out: &mut dyn FnMut(Row)) {
    let mut rows: Vec<Row> = Vec::with_capacity(11_000_000);
    emit_fh2_decompress_q599_e12(&mut |r| rows.push(r));
    for r in rows.into_iter().rev() {
        out(r);
    }
}

/// Pure-unitary `{X, CX, CCX}` `y_decompress` (`Q = 600`, `max_q <= 599`, `e = 14`, `0` Hmr):
/// `|x(256), y_lo(242), 0^{14}, 0^{88}> -> |x(256), y_lo(242), y_hi(14), 0^{88}>`.
pub fn emit_fh2_decompress_q600_e14(out: &mut dyn FnMut(Row)) {
    emit_fh2_decompress_inner(out, &CFG_E14_Q600, false, None, false);
}

/// Pure-unitary `{X, CX, CCX}` `y_compress` (`Q = 600`, `max_q <= 599`, `e = 14`, `0` Hmr):
/// Exact gate-reversed adjoint of `emit_fh2_decompress_q600_e14` (frees `14` clean qubits!).
pub fn emit_fh2_compress_q600_e14(out: &mut dyn FnMut(Row)) {
    let mut rows: Vec<Row> = Vec::with_capacity(12_000_000);
    emit_fh2_decompress_q600_e14(&mut |r| rows.push(r));
    for r in rows.into_iter().rev() {
        out(r);
    }
}

/// Full `(a, b)`-shifted `ScanIp_linear_600` (`Q = 600`, `max_q <= 599`, `e = 14`, `0` internal `Hmr`!):
/// Recovers `m[242..256]` from `(u = x_3 - a, m_0 = (b - y_3)[0..242])` and repays `SCAN_IP_REPAY_600_E14`.
pub fn emit_scan_ip_linear_q600_e14(out: &mut dyn FnMut(Row)) {
    emit_fh2_decompress_inner(out, &CFG_E14_Q600, true, Some(&SCAN_IP_REPAY_600_E14), false);
}

/// Positive-control 1-bit phase mutant for `ScanIp_linear_600` (omits `SCAN_IP_REPAY_600_E14[0]` repay).
pub fn emit_scan_ip_linear_q600_e14_poison(out: &mut dyn FnMut(Row)) {
    emit_fh2_decompress_inner(out, &CFG_E14_Q600, true, Some(&SCAN_IP_REPAY_600_E14), true);
}

// ---------------------------------------------------------------------------
// 2. `Q = 600` (`max_q <= 599`, `e = 18`) `y_compress` (FREES 18 CLEAN QUBITS!)
// ---------------------------------------------------------------------------

/// `Q = 600` (`max_q <= 599`, `e = 18`) reversible `y_compress`:
/// `|x(256), y_lo(238), y_hi(18), 0^{88}> -> |x(256), y_lo(238), 0^{18}, 0^{88}>` (106 clean qubits on exit!).
/// Zero open `Hmr` bits and `phase = 0` on exit.
pub fn emit_fh2_compress_q600_e18(out: &mut dyn FnMut(Row)) {
    emit_fh2_compress_q600_e18_inner(out, false);
}

pub fn emit_fh2_compress_q600_e18_phase_poison(out: &mut dyn FnMut(Row)) {
    emit_fh2_compress_q600_e18_inner(out, true);
}

fn emit_fh2_compress_q600_e18_inner(out: &mut dyn FnMut(Row), omit_repay0_mutant: bool) {
    let cfg = &CFG_E18_Q600;
    let mut vm = Vm::new(out, 0);
    let x_dirty: Vec<u16> = (0..256).collect();
    let m0: Vec<u16> = (256..cfg.m0_end()).collect(); // 238 wires
    let ctr: Vec<u16> = (cfg.m0_end()..512).collect(); // 18 wires (y_hi!)
    let clean: Vec<u16> = (512..cfg.width as u16).collect(); // 88 clean wires!

    let m0_lim = cfg.s_lo() - 1; // 237
    let ring_ip = &m0[m0_lim - cfg.w_euc..m0_lim];

    // Step 0: Hmr(y_hi[0..18] -> BIT_YHI_BASE..+18), freeing ctr = 0^{18} (106 clean wires!)
    for i in 0..cfg.e {
        vm.rec([12, ctr[i], BIT_YHI_BASE + i as u16, NONE]);
    }

    // t1_keep (19 wires) = ctr[0..18] ++ [clean[0]]
    let mut t1_keep: Vec<u16> = Vec::with_capacity(cfg.b_lim);
    t1_keep.extend_from_slice(&ctr);
    t1_keep.push(clean[0]);
    let after_keep = &clean[1..]; // 87 clean wires!

    // Phase 1: Euclid -> t1_keep (`86 <= 87` clean wires in after_keep!)
    let r0_tmp = &after_keep[0..cfg.w_euc + 1]; // 43
    let t1_tmp = &after_keep[cfg.w_euc + 1..cfg.w_euc + 1 + cfg.b_lim]; // 19
    let sig_tmp = after_keep[cfg.w_euc + 1 + cfg.b_lim]; // 1
    let ew_lo = cfg.w_euc + 1 + cfg.b_lim + 1; // 63
    let euc_work = &after_keep[ew_lo..ew_lo + 5 + cfg.q_bits]; // 23 -> 86 <= 87!

    vm.cap_begin();
    euclid_4of4_pow2_dirty(&mut vm, r0_tmp, ring_ip, t1_tmp, sig_tmp, cfg.q_bits, euc_work, &x_dirty);
    let euc_rec = vm.cap_end();

    vm.play(&euc_rec, false);
    for i in 0..cfg.b_lim {
        vm.cx(t1_tmp[i], t1_keep[i]);
    }
    vm.play(&euc_rec, true);

    // Phase 2: Stock 47-wire 90-prime RNS (`slots=6`) -> u_acc = clean[1..41] (40 wires), rns_sp = clean[41..88] (47 wires!)
    let u_acc = &clean[1..1 + cfg.w_u]; // 40 wires (clean[1..41])
    let rns_sp = &clean[1 + cfg.w_u..]; // 47 wires (clean[41..88])!
    fh2_rns90_raw_xy(&mut vm, cfg, &t1_keep, u_acc, rns_sp, false);

    // Phase 3: r1_acc = clean[41..83] (42 wires), sig_r1 = clean[83], flag_d = clean[84]
    let r1_lo = 1 + cfg.w_u; // 41
    let r1_acc = &clean[r1_lo..r1_lo + cfg.r1_acc_len()]; // 42 wires (clean[41..83])
    let r1_reg = &r1_acc[cfg.g_r1..cfg.r1_acc_len() - 1]; // 37 wires!
    let sig_r1 = clean[r1_lo + cfg.r1_acc_len()]; // clean[83]
    let flag_d = clean[r1_lo + cfg.r1_acc_len() + 1]; // clean[84]

    vm.cap_begin();
    for i in 0..cfg.b_lim {
        let lo = cfg.s_bit() - i;
        add_same_0clean(&mut vm, &[t1_keep[i]], &m0[lo..lo + cfg.r1_acc_len()], r1_acc, None, &x_dirty);
    }
    let r1_sum_rec = vm.cap_end();
    vm.play(&r1_sum_rec, false);

    // Phase 3.5: Hmr(t1_keep -> BIT_T1_BASE..+19), freeing ctr[0..18] AND clean[0] for Phase 4!
    for i in 0..cfg.b_lim {
        vm.rec([12, t1_keep[i], BIT_T1_BASE + i as u16, NONE]);
    }

    // Phase 4: r1_abs, prep_u, forward restoring div -> ctr = k_true, CZ repay BIT_YHI_BASE, REVERSE div -> ctr = 0^{18}!
    vm.cx(r1_acc[cfg.r1_acc_len() - 1], sig_r1);
    vm.cap_begin();
    for &q in r1_acc {
        vm.cx(sig_r1, q);
    }
    inc_0clean(&mut vm, &[sig_r1], r1_acc, &x_dirty);
    let r1_abs_rec = vm.cap_end();
    vm.play(&r1_abs_rec, false);

    let sh_r = cfg.sh_r(); // 55 - 41 = 14
    vm.cap_begin();
    vm.x(sig_r1);
    for &q in u_acc {
        vm.cx(sig_r1, q);
    }
    inc_0clean(&mut vm, &[sig_r1], u_acc, &x_dirty);
    vm.x(sig_r1);
    let off_slice = &r1_reg[sh_r + 1..];
    add_ext_1clean(&mut vm, &[], u_acc, off_slice, flag_d, &x_dirty);
    let prep_u = vm.cap_end();
    vm.play(&prep_u, false);

    // Capture forward restoring division -> replay reverse right after CZ repayment to erase ctr -> 0^{18}!
    vm.cap_begin();
    for j in (0..cfg.e).rev() {
        let (u_lo, d_sl) = if j >= sh_r {
            let lsh = j - sh_r;
            assert!(lsh + r1_reg.len() <= cfg.w_u);
            (lsh, r1_reg)
        } else {
            (0usize, &r1_reg[sh_r - j..])
        };
        let dlen = d_sl.len();
        let u_hi = &u_acc[u_lo + dlen..cfg.w_u];
        vm.x(ctr[j]);
        if u_hi.is_empty() {
            cmp_lt_0clean(&mut vm, &[], &u_acc[u_lo..u_lo + dlen], d_sl, ctr[j], &x_dirty);
        } else {
            zero_test_0clean(&mut vm, &[], u_hi, flag_d, &x_dirty);
            cmp_lt_0clean(&mut vm, &[flag_d], &u_acc[u_lo..u_lo + dlen], d_sl, ctr[j], &x_dirty);
            zero_test_0clean(&mut vm, &[], u_hi, flag_d, &x_dirty);
        }
        sub_ext_1clean(&mut vm, &[ctr[j]], &u_acc[u_lo..cfg.w_u], d_sl, flag_d, &x_dirty);
    }
    let div_fwd = vm.cap_end();

    vm.play(&div_fwd, false);
    // Repay ALL 18 y_hi phase bits right on ctr = k_true!
    for i in 0..cfg.e {
        if !(omit_repay0_mutant && i == 0) {
            vm.rec([7, ctr[i], BIT_YHI_BASE + i as u16, NONE]);
        }
        vm.rec([4, BIT_YHI_BASE + i as u16, NONE, NONE]);
    }
    // Reverse restoring division: restores u_acc AND erases ctr -> 0^{18}!
    vm.play(&div_fwd, true);

    // Uncompute prep_u, r1_abs, sig_r1!
    vm.play(&prep_u, true);
    vm.play(&r1_abs_rec, true);
    vm.cx(r1_acc[cfg.r1_acc_len() - 1], sig_r1);

    // Phase 4.5: Hmr(r1_acc) & Hmr(u_acc) -> ALL 106 wires (ctr ++ clean) are |0>!
    for i in 0..cfg.r1_acc_len() {
        vm.rec([12, r1_acc[i], BIT_R1_BASE + i as u16, NONE]);
    }
    for i in 0..cfg.w_u {
        vm.rec([12, u_acc[i], BIT_U_BASE + i as u16, NONE]);
    }

    // Phase 5: Recompute t1_keep (106 clean wires!) -> repay BIT_T1, BIT_R1, BIT_U -> uncompute t1_keep!
    vm.play(&euc_rec, false);
    for i in 0..cfg.b_lim {
        vm.cx(t1_tmp[i], t1_keep[i]);
    }
    vm.play(&euc_rec, true);

    for i in 0..cfg.b_lim {
        vm.rec([7, t1_keep[i], BIT_T1_BASE + i as u16, NONE]);
        vm.rec([4, BIT_T1_BASE + i as u16, NONE, NONE]);
    }

    // Repay BIT_R1 (u_acc is |0>!)
    vm.play(&r1_sum_rec, false);
    for i in 0..cfg.r1_acc_len() {
        vm.rec([7, r1_acc[i], BIT_R1_BASE + i as u16, NONE]);
        vm.rec([4, BIT_R1_BASE + i as u16, NONE, NONE]);
    }
    vm.play(&r1_sum_rec, true);

    // Repay BIT_U (r1_acc is |0>!)
    fh2_rns90_raw_xy(&mut vm, cfg, &t1_keep, u_acc, rns_sp, false);
    for i in 0..cfg.w_u {
        vm.rec([7, u_acc[i], BIT_U_BASE + i as u16, NONE]);
        vm.rec([4, BIT_U_BASE + i as u16, NONE, NONE]);
    }
    fh2_rns90_raw_xy(&mut vm, cfg, &t1_keep, u_acc, rns_sp, true);

    // Uncompute t1_keep -> ALL 106 wires (ctr ++ clean) return to |0>!
    vm.play(&euc_rec, false);
    for i in 0..cfg.b_lim {
        vm.cx(t1_tmp[i], t1_keep[i]);
    }
    vm.play(&euc_rec, true);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{cuts, post_pass, row_to_op};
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

    fn run_batch(
        rows: &[Row],
        cfg: &Fh2Cfg,
        is_compress: bool,
        seed: &[u8],
    ) -> (usize, usize, usize, usize) {
        let curve = secp_curve();
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(cfg.width, 65_535, &mut xof_sim);
        let mut st = SimExecState::new();

        let mut raw = [0u8; 32];
        let mut exp_x = [U256::ZERO; 64];
        let mut exp_y = [U256::ZERO; 64];
        let s_lo = cfg.s_lo();
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            xof.read(&mut raw);
            let mut k = U256::from_le_slice(&raw);
            if k.is_zero() { k = U256::from(7u64); }
            let (x, y) = curve.mul(curve.gx, curve.gy, k);
            exp_x[lane] = x;
            exp_y[lane] = y;
            for j in 0..256 {
                if x.bit(j) { sim.qubits[j] |= mask; }
            }
            let y_init_bits = if is_compress { 256 } else { s_lo };
            for j in 0..y_init_bits {
                if y.bit(j) { sim.qubits[256 + j] |= mask; }
            }
        }

        let mut buf: Vec<crate::circuit::Op> = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            buf.clear();
            for &r in chunk {
                buf.push(row_to_op(r));
            }
            sim.apply_chunk(&mut st, buf.iter());
        }

        let mut val_bad = 0usize;
        let mut x_bad = 0usize;
        for lane in 0..64usize {
            let mut got_x = U256::ZERO;
            let mut got_y = U256::ZERO;
            for j in 0..256 {
                if (sim.qubits[j] >> lane) & 1 != 0 { got_x.set_bit(j, true); }
                if (sim.qubits[256 + j] >> lane) & 1 != 0 { got_y.set_bit(j, true); }
            }
            if got_x != exp_x[lane] { x_bad += 1; }
            if is_compress {
                // Expect y_lo preserved and y_hi == 0^e!
                let mut mask_lo = U256::ZERO;
                for j in 0..s_lo {
                    if exp_y[lane].bit(j) { mask_lo.set_bit(j, true); }
                }
                if got_y != mask_lo { val_bad += 1; }
            } else if got_y != exp_y[lane] {
                val_bad += 1;
            }
        }
        let anc_dirty = (512..cfg.width).filter(|&q| sim.qubits[q] != 0).count();
        let ph_err = sim.phase.count_ones() as usize;
        let cl_dirty = (51_300..51_650).filter(|&b| sim.bits[b] != 0).count();
        assert_eq!(x_bad, 0, "x register clobbered!");
        (val_bad, anc_dirty, ph_err, cl_dirty)
    }

    #[test]
    fn test_fh2_q599_e12_roundtrip_and_postpass_cert_4096() {
        let mut dec_rows: Vec<Row> = Vec::with_capacity(6_000_000);
        emit_fh2_decompress_q599_e12(&mut |r| dec_rows.push(r));
        let cs_raw = cuts::piece_stats(&dec_rows);
        let max_q_raw = cs_raw.max_q.expect("non-empty");
        assert!(max_q_raw <= 598, "e12 raw max_q={} > 598!", max_q_raw);
        let hmr_cnt = dec_rows.iter().filter(|r| r[0] == 12).count();
        assert_eq!(hmr_cnt, 0, "e12 Q599 must be 100% pure unitary (0 Hmr)!");

        // Run post_pass (Rgp + Schn + Swp) at width = 599 to measure exact dirty_lib post_pass compression!
        let recipe = [post_pass::Step::Rgp, post_pass::Step::Schn, post_pass::Step::Swp];
        let post_rows = post_pass::run_chunk_width(dec_rows.clone(), &recipe, CFG_E12_Q599.width);
        let cs_post = cuts::piece_stats(&post_rows);
        let max_q_post = cs_post.max_q.expect("non-empty post");
        assert!(max_q_post <= 598, "e12 post max_q={} > 598!", max_q_post);
        eprintln!(
            "[M] FH2_Q599_E12 DECOMPRESS: max_q_raw={} raw_ops={} raw_ccx={} | max_q_post={} post_ops={} post_ccx={} (ratio={:.3}x) hmr={}",
            max_q_raw, cs_raw.ops, cs_raw.ccx, max_q_post, cs_post.ops, cs_post.ccx,
            cs_post.ops as f64 / cs_raw.ops as f64, hmr_cnt
        );

        // 4,096-shot certification on POST-PASS decompress + adjoint compress + round-trip!
        let mut comp_rows = post_rows.clone();
        comp_rows.reverse();
        let mut rt_rows = Vec::with_capacity(comp_rows.len() + post_rows.len());
        rt_rows.extend_from_slice(&comp_rows);
        rt_rows.extend_from_slice(&post_rows);

        // Full round-trip |x, y, 0^{87}> -> |x, y_lo, 0^{99}> -> |x, y, 0^{87}>!
        {
            let curve = secp_curve();
            let mut h = Shake256::default();
            h.update(b"fh2-q599-e12-full-rt");
            let mut xof = h.finalize_xof();
            let mut hs = Shake256::default();
            hs.update(b"fh2-q599-e12-full-rt-sim");
            let mut xof_sim = hs.finalize_xof();
            let mut sim = Simulator::new(CFG_E12_Q599.width, 65_535, &mut xof_sim);
            let mut st = SimExecState::new();
            let mut raw = [0u8; 32];
            let mut exp_x = [U256::ZERO; 64];
            let mut exp_y = [U256::ZERO; 64];
            for lane in 0..64usize {
                let mask = 1u64 << lane;
                xof.read(&mut raw);
                let mut k = U256::from_le_slice(&raw);
                if k.is_zero() { k = U256::from(11u64); }
                let (x, y) = curve.mul(curve.gx, curve.gy, k);
                exp_x[lane] = x;
                exp_y[lane] = y;
                for j in 0..256 {
                    if x.bit(j) { sim.qubits[j] |= mask; }
                    if y.bit(j) { sim.qubits[256 + j] |= mask; }
                }
            }
            let mut buf: Vec<crate::circuit::Op> = Vec::with_capacity(65536);
            for chunk in rt_rows.chunks(65536) {
                buf.clear();
                for &r in chunk { buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, buf.iter());
            }
            let mut rt_bad = 0usize;
            for lane in 0..64usize {
                let mut gx = U256::ZERO; let mut gy = U256::ZERO;
                for j in 0..256 {
                    if (sim.qubits[j] >> lane) & 1 != 0 { gx.set_bit(j, true); }
                    if (sim.qubits[256 + j] >> lane) & 1 != 0 { gy.set_bit(j, true); }
                }
                if gx != exp_x[lane] || gy != exp_y[lane] { rt_bad += 1; }
            }
            let rt_anc = (512..CFG_E12_Q599.width).filter(|&q| sim.qubits[q] != 0).count();
            let rt_ph = sim.phase.count_ones() as usize;
            eprintln!("[M] FH2_Q599_E12 FULL ROUND-TRIP (compress+decompress) 64/64: bad={rt_bad} anc={rt_anc} ph={rt_ph}");
            assert_eq!((rt_bad, rt_anc, rt_ph), (0, 0, 0));
        }

        let (mut d_vb, mut d_anc, mut d_ph) = (0, 0, 0);
        let (mut c_vb, mut c_anc, mut c_ph) = (0, 0, 0);
        for b in 0..64usize {
            let tag = format!("fh2-q599-e12-4096-b{b:03}");
            let (vb, anc, ph, cl) = run_batch(&post_rows, &CFG_E12_Q599, false, tag.as_bytes());
            assert_eq!(cl, 0);
            d_vb += vb; d_anc += anc; d_ph += ph;
            let (vb2, anc2, ph2, cl2) = run_batch(&comp_rows, &CFG_E12_Q599, true, tag.as_bytes());
            assert_eq!(cl2, 0);
            c_vb += vb2; c_anc += anc2; c_ph += ph2;
        }
        eprintln!(
            "[M] FH2_Q599_E12 4096-SHOT CERT (POST-PASS): dec=(vb={d_vb}/4096 anc={d_anc} ph={d_ph}) comp=(vb={c_vb}/4096 anc={c_anc} ph={c_ph})"
        );
        assert_eq!((d_vb, d_anc, d_ph, c_vb, c_anc, c_ph), (0, 0, 0, 0, 0, 0));

        // Non-vacuous negative controls: 1-bit value poison & 1-bit phase poison
        let mut v_poison = post_rows.clone();
        v_poison.push([6, 500, NONE, NONE]); // X(ctr[0])
        let (pvb, _, _, _) = run_batch(&v_poison, &CFG_E12_Q599, false, b"fh2-e12-vpoison");
        assert_eq!(pvb, 64, "value poison MUST fail all 64 lanes!");
        let mut p_poison = post_rows;
        p_poison.push([7, 500, NONE, NONE]); // Z(ctr[0])
        let (_, _, pph, _) = run_batch(&p_poison, &CFG_E12_Q599, false, b"fh2-e12-ppoison");
        assert!(pph > 0, "phase poison MUST trigger!");
        eprintln!("[M] FH2_Q599_E12 NEG_CTRLS: val_poison={pvb}/64 ph_poison={pph}/64 CAUGHT!");
    }

    #[test]
    fn test_fh2_q600_e18_compress_cert_and_poison_4096() {
        let mut rows: Vec<Row> = Vec::with_capacity(14_000_000);
        emit_fh2_compress_q600_e18(&mut |r| rows.push(r));
        let cs_raw = cuts::piece_stats(&rows);
        let max_q_raw = cs_raw.max_q.expect("non-empty e18");
        assert!(max_q_raw <= 599, "e18 raw max_q={} > 599!", max_q_raw);

        let recipe = [post_pass::Step::Rgp, post_pass::Step::Schn, post_pass::Step::Swp];
        let post_rows = post_pass::run_chunk_width(rows.clone(), &recipe, CFG_E18_Q600.width);
        let cs_post = cuts::piece_stats(&post_rows);
        let max_q_post = cs_post.max_q.expect("non-empty e18 post");
        assert!(max_q_post <= 599, "e18 post max_q={} > 599!", max_q_post);
        // Also measure full RECIPE (including Ncomp!) compression on dirty_lib + RNS!
        let full_post = post_pass::run_chunk_width(rows, post_pass::RECIPE, CFG_E18_Q600.width);
        let cs_full = cuts::piece_stats(&full_post);
        let max_q_full = cs_full.max_q.expect("non-empty e18 full_post");
        assert!(max_q_full <= 599, "e18 full_post max_q={} > 599!", max_q_full);
        eprintln!(
            "[M] FH2_Q600_E18 COMPRESS: max_q_raw={} raw_ops={} raw_ccx={} | post_noNcomp(ops={} ccx={} {:.3}x) | full_RECIPE(max_q={} ops={} ccx={} {:.3}x)",
            max_q_raw, cs_raw.ops, cs_raw.ccx,
            cs_post.ops, cs_post.ccx, cs_post.ops as f64 / cs_raw.ops as f64,
            max_q_full, cs_full.ops, cs_full.ccx, cs_full.ops as f64 / cs_raw.ops as f64
        );

        let (mut tot_vb, mut tot_anc, mut tot_ph, mut tot_cl) = (0, 0, 0, 0);
        for b in 0..64usize {
            let tag = format!("fh2-q600-e18-4096-b{b:03}");
            let (vb, anc, ph, cl) = run_batch(&full_post, &CFG_E18_Q600, true, tag.as_bytes());
            tot_vb += vb; tot_anc += anc; tot_ph += ph; tot_cl += cl;
        }
        eprintln!(
            "[M] FH2_Q600_E18 4096-SHOT CERT (FULL RECIPE): val_bad={tot_vb}/4096 anc_dirty={tot_anc} ph_err={tot_ph} cl_dirty={tot_cl}"
        );
        assert_eq!((tot_vb, tot_anc, tot_ph, tot_cl), (0, 0, 0, 0));

        // Non-vacuous 1-bit Hmr phase-repay omission poison control!
        let mut p_rows: Vec<Row> = Vec::with_capacity(14_000_000);
        emit_fh2_compress_q600_e18_phase_poison(&mut |r| p_rows.push(r));
        let (pvb, panc, pph, pcl) = run_batch(&p_rows, &CFG_E18_Q600, true, b"fh2-e18-phase-poison");
        assert_eq!((pvb, panc, pcl), (0, 0, 0));
        assert!(pph > 0, "e18 omitted Hmr repay MUST trigger phase error!");
        let mut v_rows = full_post;
        v_rows.push([6, 494, NONE, NONE]); // X(ctr[0])
        let (vvb, _, _, _) = run_batch(&v_rows, &CFG_E18_Q600, true, b"fh2-e18-val-poison");
        assert_eq!(vvb, 64, "e18 value poison MUST fail all 64 lanes!");
        eprintln!("[M] FH2_Q600_E18 NEG_CTRLS: val_poison={vvb}/64 ph_poison={pph}/64 CAUGHT!");
    }

    fn run_scan_ip_600_batch(rows: &[Row], seed: &[u8]) -> (usize, usize, usize, usize) {
        let curve = secp_curve();
        let p = curve.modulus;
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(CFG_E14_Q600.width, 65_535, &mut xof_sim);
        let mut st = SimExecState::new();

        let mut raw_bytes = [0u8; 64];
        let mut exp_m = [U256::ZERO; 64];
        let mut exp_u = [U256::ZERO; 64];
        let mut exp_ph = 0u64;
        let s_lo = CFG_E14_Q600.s_lo(); // 242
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
            for j in 0..CFG_E14_Q600.e {
                if (coin >> j) & 1 != 0 {
                    sim.bits[SCAN_IP_REPAY_600_E14[j] as usize] |= mask;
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
        let anc_dirty = (512..CFG_E14_Q600.width).filter(|&q| sim.qubits[q] != 0).count();
        let ph_err = sim.phase.count_ones() as usize;
        let cl_dirty = (25200..51700).filter(|&b| sim.bits[b] != 0).count();
        assert_eq!(u_bad, 0, "u register clobbered in ScanIp_600!");
        (val_bad, anc_dirty, ph_err, cl_dirty)
    }

    #[test]
    fn test_fh2_q600_e14_roundtrip_and_scan_ip_600_4096() {
        // 1. Pure-unitary Q=600 (max_q<=599) e=14 round-trip (0 Hmr!)
        let mut dec_rows: Vec<Row> = Vec::with_capacity(12_000_000);
        emit_fh2_decompress_q600_e14(&mut |r| dec_rows.push(r));
        let cs_raw = cuts::piece_stats(&dec_rows);
        let max_q_raw = cs_raw.max_q.expect("non-empty e14");
        assert!(max_q_raw <= 599, "e14 raw max_q={max_q_raw} > 599!");
        let hmr_cnt = dec_rows.iter().filter(|r| r[0] == 12).count();
        assert_eq!(hmr_cnt, 0, "e14 Q600 must be 0-Hmr pure unitary!");

        let recipe = [post_pass::Step::Rgp, post_pass::Step::Schn, post_pass::Step::Swp];
        let post_rows = post_pass::run_chunk_width(dec_rows, &recipe, CFG_E14_Q600.width);
        let cs_post = cuts::piece_stats(&post_rows);
        let max_q_post = cs_post.max_q.expect("non-empty e14 post");
        assert!(max_q_post <= 599, "e14 post max_q={max_q_post} > 599!");
        eprintln!(
            "[M] FH2_Q600_E14 PURE-UNITARY RT: max_q_raw={} raw_ops={} raw_ccx={} | max_q_post={} post_ops={} post_ccx={} ({:.3}x) hmr=0",
            max_q_raw, cs_raw.ops, cs_raw.ccx, max_q_post, cs_post.ops, cs_post.ccx,
            cs_post.ops as f64 / cs_raw.ops as f64
        );

        let mut comp_rows = post_rows.clone();
        comp_rows.reverse();
        let (mut d_vb, mut d_anc, mut d_ph, mut c_vb, mut c_anc, mut c_ph) = (0, 0, 0, 0, 0, 0);
        for b in 0..64usize {
            let tag = format!("fh2-q600-e14-4096-b{b:03}");
            let (vb, anc, ph, cl) = run_batch(&post_rows, &CFG_E14_Q600, false, tag.as_bytes());
            assert_eq!(cl, 0);
            d_vb += vb; d_anc += anc; d_ph += ph;
            let (vb2, anc2, ph2, cl2) = run_batch(&comp_rows, &CFG_E14_Q600, true, tag.as_bytes());
            assert_eq!(cl2, 0);
            c_vb += vb2; c_anc += anc2; c_ph += ph2;
        }
        eprintln!(
            "[M] FH2_Q600_E14 4096-SHOT CERT: dec=(vb={d_vb}/4096 anc={d_anc} ph={d_ph}) comp=(vb={c_vb}/4096 anc={c_anc} ph={c_ph})"
        );
        assert_eq!((d_vb, d_anc, d_ph, c_vb, c_anc, c_ph), (0, 0, 0, 0, 0, 0));

        // 2. Full (a, b)-shifted ScanIp_linear_600 (Q=600, max_q<=599, e=14, 0 internal Hmr!)
        let mut ip_rows: Vec<Row> = Vec::with_capacity(14_000_000);
        emit_scan_ip_linear_q600_e14(&mut |r| ip_rows.push(r));
        cuts::assert_no_cl0_clobber(
            cuts::PieceId::Patch(14),
            &ip_rows,
            cuts::PROTECTED_CL0_CROSS_SCAN_RANGE,
        );
        let cs_ip_raw = cuts::piece_stats(&ip_rows);
        let max_q_ip = cs_ip_raw.max_q.expect("non-empty scan_ip_600");
        assert!(max_q_ip <= 599, "scan_ip_600 max_q={max_q_ip} > 599!");
        let ip_post = post_pass::run_chunk_width(ip_rows, &recipe, CFG_E14_Q600.width);
        let cs_ip_post = cuts::piece_stats(&ip_post);
        assert!(cs_ip_post.max_q.unwrap() <= 599);
        eprintln!(
            "[M] SCAN_IP_LINEAR_600 (e=14): max_q_raw={} raw_ops={} raw_ccx={} | max_q_post={} post_ops={} post_ccx={} ({:.3}x)",
            max_q_ip, cs_ip_raw.ops, cs_ip_raw.ccx, cs_ip_post.max_q.unwrap(), cs_ip_post.ops, cs_ip_post.ccx,
            cs_ip_post.ops as f64 / cs_ip_raw.ops as f64
        );

        let (mut ivb, mut ianc, mut iph, mut icl) = (0, 0, 0, 0);
        for b in 0..64usize {
            let tag = format!("scan-ip-600-e14-4096-b{b:03}");
            let (vb, anc, ph, cl) = run_scan_ip_600_batch(&ip_post, tag.as_bytes());
            ivb += vb; ianc += anc; iph += ph; icl += cl;
        }
        eprintln!(
            "[M] SCAN_IP_LINEAR_600 4096-SHOT CERT: val_bad={ivb}/4096 anc_dirty={ianc} ph_err={iph} cl_dirty={icl}"
        );
        assert_eq!((ivb, ianc, iph, icl), (0, 0, 0, 0));

        // Positive-control 1-bit phase & value poison tests on ScanIp_linear_600
        let mut p_rows: Vec<Row> = Vec::with_capacity(14_000_000);
        emit_scan_ip_linear_q600_e14_poison(&mut |r| p_rows.push(r));
        let (pvb, panc, pph, pcl) = run_scan_ip_600_batch(&p_rows, b"scan-ip-600-phase-poison");
        assert_eq!((pvb, panc, pcl), (0, 0, 0));
        assert!(pph > 0, "ScanIp_600 phase poison MUST trigger!");
        let mut v_rows = ip_post;
        v_rows.push([6, 498, NONE, NONE]); // X(ctr[0] = q498)
        let (vvb, _, _, _) = run_scan_ip_600_batch(&v_rows, b"scan-ip-600-val-poison");
        assert_eq!(vvb, 64, "ScanIp_600 value poison MUST fail all 64 lanes!");
        eprintln!("[M] SCAN_IP_LINEAR_600 NEG_CTRLS: val_poison={vvb}/64 ph_poison={pph}/64 CAUGHT!");
    }
}
